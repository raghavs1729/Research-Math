"""Canonical forms of Q-pairs, for comparing the outputs of different search programs.

Reads lines `Q p r a b A=x,... B=y,...` (other lines are ignored) and prints the sorted set of
canonical forms, one per line. The canonical form of (A, B) is the least (sorted A', sorted B')
over the symmetries under which Q and Solved are invariant and which keep the normalisation:
A' = eA - x0 with e = +-1 and x0 a run start of eA (x0 in eA, x0 - 1 not in eA), and
B' = eB - y0 with y0 in eB.

usage: python3 canon.py < dump.txt > canon.txt
"""
import sys


def canon(p, A, B):
    best = None
    for e in (1, -1):
        EA = sorted((e * x) % p for x in A)
        EB = sorted((e * y) % p for y in B)
        sA = set(EA)
        starts = [x for x in EA if (x - 1) % p not in sA]
        Bforms = [tuple(sorted((y - y0) % p for y in EB)) for y0 in EB]
        bB = min(Bforms)
        for x0 in starts:
            cand = (tuple(sorted((x - x0) % p for x in EA)), bB)
            if best is None or cand < best:
                best = cand
    return best


def main():
    out = set()
    for line in sys.stdin:
        if not line.startswith('Q '):
            continue
        parts = line.split()
        p, r, a, b = map(int, parts[1:5])
        A = [int(x) for x in parts[5][2:].split(',')]
        B = [int(y) for y in parts[6][2:].split(',')]
        cA, cB = canon(p, A, B)
        out.add('%d %d %d %d A=%s B=%s' % (p, r, a, b, ','.join(map(str, cA)), ','.join(map(str, cB))))
    for line in sorted(out):
        print(line)


if __name__ == '__main__':
    main()
