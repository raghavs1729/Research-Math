# End-to-end random test at the Lean level (unscaled theta_L), exact rationals.
import random
from gmpy2 import mpq
from core import load_cells
from coverage import omega_clip
_, cells = load_cells()
random.seed(7)
def thetaL(c, lam, mu, R):
    F = lambda k: c['F'][k][0] + c['F'][k][1]*mu
    P = lambda k: c['P'][k][0] + c['P'][k][1]*lam + c['P'][k][2]*mu
    T = dict(c['Q'])
    T.update(Ps=R*R*F('Ps'), Px=R*R*F('Px'), Pz=R*R*F('Pz'), w=R*F('w'),
             ya=R*P('ya'), yb=R*P('yb'), yc=R*P('yc'), z0=R*R*P('z0'), zA=R*R*P('zA'), zB=R*R*P('zB'), zD=R*R*P('zD'))
    return T
def fourier(T, s, x, z, w):
    return (T['Ps']*s**2 + T['Px']*x**2 + T['Pz']*z**2 + T['s4']*s**4 + T['s2x2']*s**2*x**2 + T['s2z2']*s**2*z**2
            + T['x4']*x**4 + T['z4']*z**4 + T['x2z2']*x**2*z**2 + T['w']*w)
def phys(T, sg, a, b): return T['s4']*sg**2 + T['s2x2']*sg*a + T['s2z2']*sg*b + T['x4']*a**2 + T['z4']*b**2 + T['x2z2']*a*b
def physBound(T, sg, a, b, iS, iA, iB):
    return T['ya']*a + T['yb']*b + T['yc']*sg + T['z0'] + T['zA']*(iS-4*iA) + T['zB']*(iS-4*iB) + T['zD']*(iS-4*max(iA,iB))
def objective(T, a, b, r, p):
    S = a+b+r
    return (T['Ps']*(p*S-S**2) + T['Px']*(p*a-a**2) + T['Pz']*(p*b-b**2)
            + p*(phys(T,S,a,b) + T['ya']*(a**2-a) + T['yb']*(b**2-b) + T['yc']*(S**2-S) + T['z0']*(p-1)
                 + (T['zA']+T['zB']+T['zD'])*(3*(b-a+r)+3))
            - (T['s4']*S**4 + T['s2x2']*S**2*a**2 + T['s2z2']*S**2*b**2 + T['x4']*a**4 + T['z4']*b**4 + T['x2z2']*a**2*b**2)
            + T['w']*(p*a*b - a*b*S))
nF = nP = nO = 0; bad = []
for trial in range(400):
    c = random.choice(cells); g = c['grid']
    R = random.choice([3000, 3001, 4567, 10**5, 10**7])
    # random integer a, b with (a/R, b/R) in grid cell ∩ Omega
    for _ in range(1000):
        a = random.randint(int(g[0]*R), int(g[1]*R)); b = random.randint(int(g[2]*R), int(g[3]*R))
        lam, mu = mpq(a, R), mpq(b, R)
        if g[0] <= lam <= g[1] and g[2] <= mu <= g[3] and 1 <= lam <= mu <= min(2*lam, 3) and b < 3*R: break
    else: continue
    r = R - 3; T = thetaL(c, lam, mu, R)
    # hF points (random reals in the Lean domain, w = +-sxz extreme)
    for _ in range(30):
        x = mpq(random.randint(0, 10**6), 10**6)*a; z = mpq(random.randint(0, 10**6), 10**6)*b
        if random.random() < 0.5: smax = b + r - x
        else: smax = a + r - z
        if smax < 0: continue
        s = mpq(random.randint(0, 10**6), 10**6)*smax
        for w in (s*x*z, -s*x*z):
            nF += 1
            if fourier(T, s, x, z, w) < 0: bad.append(('F', c['idx'], R, a, b, s, x, z, w))
    # hP points (naturals)
    for _ in range(30):
        al = random.choice([0, random.randint(1, R)]); be = random.choice([0, random.randint(1, R)])
        lo = 0
        if al > 0: lo = max(lo, b - 3 + 2*al)
        if be > 0: lo = max(lo, a - 3 + 2*be)
        hi = a + b + r
        if (al > 0 or be > 0) and lo == 0: lo = 1
        if lo > hi: continue
        sg = random.randint(lo, hi) if random.random() < 0.7 else lo
        if sg == 0 and (al or be): continue
        nP += 1
        if phys(T, sg, al, be) > physBound(T, sg, al, be, int(sg > 0), int(al > 0), int(be > 0)):
            bad.append(('P', c['idx'], R, a, b, sg, al, be))
    # objective for p in [63R/4, 230R)
    for p in (-(-63*R//4), 230*R - 1, random.randint(-(-63*R//4), 230*R - 1)):
        nO += 1
        if objective(T, a, b, r, p) >= 0: bad.append(('O', c['idx'], R, a, b, p))
print('hF points', nF, 'hP points', nP, 'objective points', nO, 'violations', len(bad), bad[:5])
