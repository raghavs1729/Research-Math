import numpy as np
from multiprocessing import Pool
from ccu import certify
d0 = 1/3000
def T(args):
    name, (L, M, la, lb, Smax, OP) = args
    ok, y, t = certify(L, M, la, lb, Smax, OP); return name, ok, t
lam, mu = 1.0, 1.15
tests = [('own', (lam, mu, mu - 3*d0, lam - 3*d0, lam + mu + 1, [(lam, mu)]))]
for dl in (0.002, 0.005, 0.02, 0.05):
    tests.append((f'F: L+{dl}', (lam + dl, mu, mu - 3*d0, lam - 3*d0, lam + mu + 1, [(lam, mu)])))
for dm in (0.002, 0.005, 0.02, 0.05):
    tests.append((f'F: M+{dm}', (lam, mu + dm, mu - 3*d0, lam - 3*d0, lam + mu + 1, [(lam, mu)])))
for dm in (0.005, 0.02, 0.05):
    tests.append((f'P: la-{dm}', (lam, mu, mu - dm - 3*d0, lam - 3*d0, lam + mu + 1, [(lam, mu)])))
for dl in (0.005, 0.02, 0.05):
    tests.append((f'P: lb-{dl}', (lam, mu, mu - 3*d0, lam - dl - 3*d0, lam + mu + 1, [(lam, mu)])))
tests.append(('P: Smax+0.05', (lam, mu, mu - 3*d0, lam - 3*d0, lam + mu + 1.05, [(lam, mu)])))
with Pool(4) as pool:
    for name, ok, t in pool.imap(T, tests): print(f'(1,1.15) {name:15s} ok={ok} t={t:.4f}', flush=True)
