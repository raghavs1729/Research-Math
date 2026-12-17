# Cross-check exact QP minima against random sampling + local optimisation (float, sanity only)
import numpy as np, sympy as sp, itertools
from scipy.optimize import minimize
from phys import *
_, cells = load_cells()
rng = np.random.default_rng(0)
worst_gap = 0
for ci in [42, 40, 41, 3, 8, 10, 0, 29, 36, 6]:
    cell = cells[ci]; l1,l2,m1,m2 = [float(v) for v in cell['box']]; e = 0.001
    m = lambda k: mult(cell, k, lam, mu)
    for (iA, iB) in ((0,0),(1,0),(0,1),(1,1)):
        Bd = m('yc')*sig + m('z0') + m('zA')*(1-4*iA) + m('zB')*(1-4*iB) + m('zD')*(1-4*max(iA,iB))
        gens=[lam,mu,sig]; A_=al if iA else 0; B_=be if iB else 0
        if iA: Bd += m('ya')*al; gens.append(al)
        if iB: Bd += m('yb')*be; gens.append(be)
        D = Bd - phi(cell, sig, A_, B_)
        f = sp.lambdify(gens, D, 'numpy')
        # exact
        H,g,c = quad_data(D, gens)
        rows=[];rhs=[]
        # rebuild same constraints as phys.check_cell (direct)
        n=len(gens)
        def cons(v):
            L,M,S = v[0],v[1],v[2]; k=3; out=[L-l1, l2-L, M-m1, m2-M, S, L+M+1-S]
            if iA: a=v[k]; k+=1; out += [a, 1-a, S-(M-e+2*a)]
            if iB: b=v[k]; out += [b, 1-b, S-(L-e+2*b)]
            return np.array(out)
        exact = check_cell(cell, 'direct', verbose=False)
        ex = [it for it in exact['items'] if it[0]=='pattern iA=%d iB=%d'%(iA,iB)][0][2]
        # sampling
        N=200000
        L = rng.uniform(l1,l2,N); M = rng.uniform(m1,m2,N)
        vs=[L,M]
        a = rng.uniform(0,1,N) if iA else np.zeros(N)
        b = rng.uniform(0,1,N) if iB else np.zeros(N)
        lo = np.maximum.reduce([np.zeros(N), (M-e+2*a) if iA else np.zeros(N), (L-e+2*b) if iB else np.zeros(N)])
        hi = L+M+1
        ok = lo<=hi
        S = lo + rng.uniform(0,1,N)*(hi-lo)
        args=[L,M,S]+([a] if iA else [])+([b] if iB else [])
        vals = f(*args); vals = np.where(ok, vals, np.inf)
        smin = vals.min()
        # local opt from best samples
        best = smin
        for j in np.argsort(vals)[:20]:
            x0 = np.array([arr[j] for arr in args])
            r = minimize(lambda v: f(*v), x0, method='SLSQP', constraints=[{'type':'ineq','fun':cons}], options={'ftol':1e-14,'maxiter':500})
            if r.success and (cons(r.x) >= -1e-12).all(): best = min(best, r.fun)
        gap = best - float(ex)
        worst_gap = min(worst_gap, gap)
        flag = 'MISMATCH' if gap < -1e-9 else ''
        print('cell %2d pat (%d,%d): exact %.9g  sampled %.9g  localopt %.9g %s' % (ci, iA, iB, float(ex), smin, best, flag))
print('most negative (numeric - exact) =', worst_gap)
