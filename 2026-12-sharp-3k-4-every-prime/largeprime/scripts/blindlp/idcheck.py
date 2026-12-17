# Check Lemma 6 identities (normalisations) on random sets in Z/p.
import numpy as np
rng = np.random.default_rng(1)
def rho(X, p):
    ind = np.zeros(p); ind[list(X)] = 1
    # rho(t) = #{(x,x'): x - x' = t}
    return np.array([np.dot(ind, np.roll(ind, t)) for t in range(p)])
def hat(X, p):
    ks = np.arange(p)
    return np.array([np.exp(2j*np.pi*k*np.array(sorted(X))/p).sum() for k in ks])
for trial in range(5):
    p = int(rng.choice([31, 37, 41, 43, 53]))
    A = set(rng.choice(p, size=rng.integers(3, 10), replace=False).tolist())
    B = set(rng.choice(p, size=rng.integers(3, 10), replace=False).tolist())
    S = {(x+y) % p for x in A for y in B}
    a, b, s = len(A), len(B), len(S)
    Ah, Bh, Sh = hat(A,p), hat(B,p), hat(S,p)
    rA, rB, rS = rho(A,p), rho(B,p), rho(S,p)
    errs = []
    for (Xh, rX) in [(Ah, rA), (Bh, rB), (Sh, rS)]:
        for (Yh, rY) in [(Ah, rA), (Bh, rB), (Sh, rS)]:
            lhs = np.sum(np.abs(Xh)**2*np.abs(Yh)**2); rhs = p*np.dot(rX, rY)
            errs.append(abs(lhs-rhs)/rhs)
    t1 = np.sum((Ah*Bh*np.conj(Sh)).real); 
    errs.append(abs(t1 - p*a*b)/(p*a*b))
    errs.append(abs(np.sum(np.abs(Sh)**2) - p*s)/(p*s))
    errs.append(abs(rA.sum() - a*a)); errs.append(abs(rA[0]-a))
    # rho_X(t) = |X ∩ (X+t)| check
    t = 5; errs.append(abs(rA[t] - len(A & {(x+t)%p for x in A})))
    print(p, a, b, s, "max rel err", max(errs))
