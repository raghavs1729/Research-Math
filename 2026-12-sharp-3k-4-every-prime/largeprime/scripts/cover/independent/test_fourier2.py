import copy
from gmpy2 import mpq
from fourier import *
_, cells = load_cells()
def rep(r): return [(p[0], p[1], [float(v) for v in p[-1].get('point',())], float(p[-1].get('value',0))) for p in r['parts'] if not p[-1]['ok']]
c = cells[20]
# (g) x2z2 much more negative -> G(0,x,z)<0 inside the near cube
c1 = copy.deepcopy(c); c1['Q']['x2z2'] = c['Q']['x2z2'] - 60
r = check_cell(c1, verbose=False); print('(g) x2z2-60:', r['ok'], rep(r)[:3])
# (h) s4 -> s4 - 1/100: only large s affected
c2 = copy.deepcopy(c); c2['Q']['s4'] = c['Q']['s4'] - mpq(1,100)
r = check_cell(c2, verbose=False); print('(h) s4-0.01:', r['ok'], rep(r)[:3])
# (i) synthetic sign change of w inside [m1,m2]: w(mu) = k*(mu - mid); valid certificate? check splitting runs
c3 = copy.deepcopy(c); l1,l2,m1,m2 = c['box']; mid=(m1+m2)/2
c3['F']['w'] = (-mid*mpq(1,10), mpq(1,10))
print('(i) pieces:', [(str(a),str(b),e) for a,b,e in mu_pieces(c3)])
r = check_cell(c3, verbose=False); print('(i) small sign-changing w:', r['ok'])
c4 = copy.deepcopy(c); c4['F']['w'] = (-mid*200, mpq(200))   # huge |w| near endpoints, zero at mid
print('(j) pieces:', [(str(a),str(b),e) for a,b,e in mu_pieces(c4)])
r = check_cell(c4, verbose=False); print('(j) huge sign-changing w:', r['ok'], rep(r)[:2])
