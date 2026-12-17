import os as _os
ROOT = _os.path.normpath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '../../..'))  # the folder largeprime/
"""Build lean/LowDensity/LargePrime/Bands/B{k}.lean with `lake build`, at most MAXJ at a time, starting a new
build only while MemAvailable >= MINFREE GB and at least GAP seconds after the previous start, and only once
the generated file exists (written by gen_band.py at least 10 s earlier).
One JSON line per module in <logdir>/builds.jsonl; the full lake output in <logdir>/build_B{k}.log.
usage: python3 build_bands.py <logdir> <MAXJ> <MINFREE> <GAP> k1 k2 ..."""
import subprocess, time, sys, os, json
LD = (ROOT + '/../lean')

def src(k):
    return os.path.join(LD, 'LowDensity', 'LargePrime', 'Bands', f'B{k}.lean')

def memavail_gb():
    for l in open('/proc/meminfo'):
        if l.startswith('MemAvailable:'): return int(l.split()[1]) / 1e6
    return 0.0

def main():
    logdir, maxj, minfree, gap = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
    ks = [int(a) for a in sys.argv[5:]]
    env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.environ.get('PATH', ''))
    running = {}; last = 0.0; minmem = 1e9
    log = open(os.path.join(logdir, 'builds.jsonl'), 'a')
    while ks or running:
        minmem = min(minmem, memavail_gb())
        for k, (p, t0, f) in list(running.items()):
            if p.poll() is not None:
                f.close()
                txt = open(f.name).read()
                bad = [l for l in txt.splitlines() if ('error' in l.lower() or 'sorry' in l.lower())
                       and not l.startswith('warning: LowDensity/')]
                ok = p.returncode == 0 and not bad and 'Build completed successfully' in txt
                log.write(json.dumps(dict(k=k, ok=ok, rc=p.returncode, secs=round(time.time() - t0),
                                          minmem_GB=round(minmem, 2), errs=bad[:5])) + '\n'); log.flush()
                del running[k]; minmem = 1e9
        ready = [k for k in ks if os.path.exists(src(k)) and time.time() - os.path.getmtime(src(k)) > 10]
        if ready and len(running) < maxj and memavail_gb() >= minfree and time.time() - last >= gap:
            k = ready[0]; ks.remove(k); f = open(os.path.join(logdir, f'build_B{k}.log'), 'w')
            p = subprocess.Popen(['lake', 'build', f'LowDensity.LargePrime.Bands.B{k}'], cwd=LD, stdout=f,
                                 stderr=subprocess.STDOUT, env=env)
            running[k] = (p, time.time(), f); last = time.time()
        time.sleep(3)

if __name__ == '__main__':
    main()
