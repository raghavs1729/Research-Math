import copy, random
from gmpy2 import mpq
import sympy as sp
from fourier import *
_, cells = load_cells()
c = cells[42]
# (a) Px slightly negative -> G(0,x,0) < 0 for small x
c1 = copy.deepcopy(c); c1['F']['Px'] = (mpq(-1, 10**6), mpq(0))
print('(a) Px<0:', check_cell(c1, verbose=False)['ok'])
# (b) lower Ps by 1/100 -> corner s=l2+1, z=0 goes negative
c2 = copy.deepcopy(c); c2['F']['Ps'] = (c['F']['Ps'][0] - mpq(1,100), c['F']['Ps'][1])
r = check_cell(c2, verbose=False); print('(b) Ps-0.01:', r['ok'], [ (p[0],p[-1].get('point'),p[-1].get('value')) for p in r['parts'] if not p[-1]['ok']])
# (c) lower Ps by 1/2000 (G min ~0.0012, d G = 0.0005*4.04 = 0.002) -> should fail
c3 = copy.deepcopy(c); c3['F']['Ps'] = (c['F']['Ps'][0] - mpq(1,2000), c['F']['Ps'][1])
r = check_cell(c3, verbose=False); print('(c) Ps-0.0005:', r['ok'], [ (p[0],p[-1].get('point'),float(p[-1].get('value',0))) for p in r['parts'] if not p[-1]['ok']])
# (d) lower Ps by 1/10000 -> dG = 0.0004 < 0.0012: should pass
c4 = copy.deepcopy(c); c4['F']['Ps'] = (c['F']['Ps'][0] - mpq(1,10000), c['F']['Ps'][1])
print('(d) Ps-0.0001:', check_cell(c4, verbose=False)['ok'])
# (e) scale |w| up by 1.5 -> should fail somewhere in the interior
c5 = copy.deepcopy(c); c5['F']['w'] = (c['F']['w'][0]*mpq(3,2), c['F']['w'][1]*mpq(3,2))
r = check_cell(c5, verbose=False); print('(e) w*1.5:', r['ok'], [ (p[0],[float(v) for v in p[-1].get('point',())],float(p[-1].get('value',0))) for p in r['parts'] if not p[-1]['ok']])
# (f) chart polynomial vs direct evaluation at random points
l1,l2,m1,m2 = c['box']
random.seed(1)
def Gdirect(mu, s, x, z):
    F=c['F']; Q=c['Q']; aff=lambda k: F[k][0]+F[k][1]*mu
    return (aff('Ps')*s**2+aff('Px')*x**2+aff('Pz')*z**2+Q['s4']*s**4+Q['s2x2']*s**2*x**2+Q['s2z2']*s**2*z**2
            +Q['x4']*x**4+Q['z4']*z**4+Q['x2z2']*x**2*z**2-abs(aff('w'))*s*x*z)
from core import poly_terms, eval_terms
for (ma,mb,eps) in mu_pieces(c):
    GB = poly_terms(G_expr(c, eps, (mu_+1-x_)*tau_, x_, mu_*zeta_, mu_), (mu_,tau_,x_,zeta_))
    for _ in range(200):
        mu = ma + (mb-ma)*mpq(random.randint(0,1000),1000); tau=mpq(random.randint(0,1000),1000); x=l2*mpq(random.randint(0,1000),1000); ze=mpq(random.randint(0,1000),1000)
        assert eval_terms(GB,(mu,tau,x,ze)) == Gdirect(mu,(mu+1-x)*tau,x,mu*ze)
print('(f) chart B matches direct G at 200 random points')
