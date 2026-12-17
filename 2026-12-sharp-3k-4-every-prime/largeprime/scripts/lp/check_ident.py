import numpy as np, random
def data(p, A, B):
    S = sorted({(a+b) % p for a in A for b in B})
    def ovl(X):
        Xs = set(X); return np.array([sum(1 for x in X if (x - t) % p in Xs) for t in range(p)], dtype=float)
    def hat(X):
        k = np.arange(p)[:, None]; return np.exp(2j*np.pi*k*np.array(X)[None, :]/p).sum(axis=1)
    return S, ovl(A), ovl(B), ovl(S), hat(A), hat(B), hat(S)
random.seed(1)
for trial in range(5):
    p = random.choice([101, 103, 107, 109, 113])
    A = random.sample(range(p), random.randint(5, 30)); B = random.sample(range(p), random.randint(5, 30))
    S, al, be, sg, Ah, Bh, Sh = data(p, A, B)
    a, b, s = len(A), len(B), len(S)
    x, z, sk = abs(Ah), abs(Bh), abs(Sh)
    w = (Ah*Bh*np.conj(Sh)).real
    errs = [
        (sk**4).sum() - p*(sg**2).sum(), (sk**2*x**2).sum() - p*(sg*al).sum(), (sk**2*z**2).sum() - p*(sg*be).sum(),
        (x**4).sum() - p*(al**2).sum(), (z**4).sum() - p*(be**2).sum(), (x**2*z**2).sum() - p*(al*be).sum(),
        w.sum() - p*a*b, (sk**2).sum() - p*s, (x**2).sum() - p*a, (z**2).sum() - p*b,
        al.sum() - a*a, sg.sum() - s*s, al[0] - a, sg[0] - s]
    print(p, a, b, s, 'max |identity error| =', max(abs(e) for e in errs))
