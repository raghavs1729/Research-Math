import sympy as sp, numpy as np
from gmpy2 import mpq
from core import *
x,y,z = sp.symbols('x y z')
e = 3*x**4 - 2*x**2*y*z + sp.Rational(5,7)*y**3 - z**2*x + 1
T = poly_terms(e, (x,y,z))
box = ((mpq(-1),mpq(2)), (mpq(1,3),mpq(1)), (mpq(0),mpq(5,2)))
degs = degrees(T,3)
C = to_bernstein(T, box, degs)
for ax in range(3):
    L,R = split(C, ax)
    mid = (box[ax][0]+box[ax][1])/2
    bl = list(box); bl[ax]=(box[ax][0],mid); br=list(box); br[ax]=(mid,box[ax][1])
    assert (L == to_bernstein(T, bl, degs)).all() and (R == to_bernstein(T, br, degs)).all(), ax
# corner values equal evaluation
for pt,val in corners(C, box):
    assert val == eval_terms(T, pt)
print('split/corner tests OK')
# negative test: (x-3/10)^2+(y-7/10)^2 - 1/1000 has negative values
T2 = poly_terms((x-sp.Rational(3,10))**2+(y-sp.Rational(7,10))**2-sp.Rational(1,1000), (x,y))
print(bnb(T2, ((mpq(0),mpq(1)),(mpq(0),mpq(1))), 'ge0'))
T3 = poly_terms((x-sp.Rational(3,10))**2+(y-sp.Rational(7,10))**2+sp.Rational(1,1000), (x,y))
print(bnb(T3, ((mpq(0),mpq(1)),(mpq(0),mpq(1))), 'ge0'))
# lt0 test
print(bnb(poly_terms(-((x-sp.Rational(3,10))**2+(y-sp.Rational(7,10))**2+sp.Rational(1,1000)),(x,y)), ((mpq(0),mpq(1)),(mpq(0),mpq(1))), 'lt0'))
print(mpq(0)**0)
# exact solve test
M=[[mpq(2),mpq(1)],[mpq(1),mpq(3)]]; print(solve_exact(M,[mpq(1),mpq(2)]), rank_exact([[1,2,3],[2,4,6],[1,0,1]]))
