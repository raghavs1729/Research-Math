#!/usr/bin/env python3
"""Build Lean targets in dependency order from the package root.

    python3 build.py -j 3 P.Main
    python3 build.py --print P.Main

The second command prints a shell script with a separate command for every
module. The first uses a single Lake environment and skips a module only
when the previous build succeeded and its source and import hashes match.
Both expect the dependencies in lake-manifest.json to be built already.
"""
import sys, os, re, hashlib, subprocess, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

args = sys.argv[1:]
jobs = 3
printonly = False
if args and args[0] == "--print":
    printonly = True; args = args[1:]
if args and args[0] == "-j":
    jobs = int(args[1]); args = args[2:]
OUT = ".lake/build/lib/lean/"
src = lambda m: m.replace(".", "/") + ".lean"
deps, order = {}, []

def visit(m, stack=()):
    if m in deps:
        return
    if m in stack:
        sys.exit("import cycle at " + m)
    text = open(src(m), encoding="utf-8").read()
    ds = [d for d in re.findall(r"^(?:public )?import (\S+)", text, re.M) if d == "P" or d.startswith("P.") or d.startswith("LowDensity")]
    for d in ds:
        visit(d, stack + (m,))
    deps[m] = ds
    order.append(m)

for a in args:
    visit(a)
stamp = {}
pins = open("lean-toolchain", "rb").read() + open("lake-manifest.json", "rb").read()
for m in order:
    h = hashlib.sha256(open(src(m), "rb").read())
    h.update(pins)
    for d in deps[m]:
        h.update(stamp[d].encode())
    stamp[m] = h.hexdigest()

def fresh(m):
    o = OUT + m.replace(".", "/")
    try:
        return open(o + ".stamp").read() == stamp[m] and os.path.exists(o + ".olean")
    except OSError:
        return False

def compile_(m):
    o = OUT + m.replace(".", "/")
    os.makedirs(os.path.dirname(o), exist_ok=True)
    if os.path.exists(o + ".stamp"):
        os.remove(o + ".stamp")
    t = time.time()
    r = subprocess.run(["lean", "-o", o + ".olean", "-i", o + ".ilean", src(m)], capture_output=True, text=True)
    if r.returncode == 0:
        open(o + ".stamp", "w").write(stamp[m])
    return m, r, time.time() - t

if printonly:
    # the plain command sequence, in import order, for a fresh tree (no stamps, no lake build)
    print("set -e")
    dirs = sorted({os.path.dirname(OUT + m.replace(".", "/")) for m in order})
    print("mkdir -p " + " ".join(dirs))
    for m in order:
        o = OUT + m.replace(".", "/")
        print(f"echo {m}; lake env lean -o {o}.olean -i {o}.ilean {src(m)} > .lake/last.log 2>&1 || {{ cat .lake/last.log; exit 1; }}")
    sys.exit(0)

if not os.environ.get("LEAN_PATH"):
    os.execvp("lake", ["lake", "env", sys.executable] + sys.argv)

done = {m for m in order if fresh(m)}
todo = [m for m in order if m not in done]
print(f"{len(order)} modules, {len(todo)} to compile", flush=True)
bad, running = set(), {}
with ThreadPoolExecutor(jobs) as ex:
    while todo or running:
        for m in list(todo):
            if any(d in bad for d in deps[m]):
                todo.remove(m); bad.add(m); print("skipped (import failed):", m, flush=True)
            elif len(running) < jobs and all(d in done for d in deps[m]):
                todo.remove(m); running[ex.submit(compile_, m)] = m
        if not running:
            continue
        for f in wait(running, return_when=FIRST_COMPLETED)[0]:
            del running[f]
            m, r, dt = f.result()
            keep = [l for l in (r.stdout + r.stderr).splitlines()]
            if r.returncode == 0:
                done.add(m)
                print(f"ok   {m}  {dt:.0f}s", flush=True)
                if m in args:
                    print("\n".join(l[:400] for l in keep if "module system" not in l)[:6000], flush=True)
            else:
                bad.add(m)
                print(f"FAIL {m} (exit {r.returncode})  {dt:.0f}s\n" + "\n".join(keep)[:6000], flush=True)
sys.exit(1 if bad else 0)
