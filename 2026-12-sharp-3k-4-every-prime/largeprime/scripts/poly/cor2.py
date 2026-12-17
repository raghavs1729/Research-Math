import sympy as sp
a,b,r,R,x,y,d,u,v = sp.symbols('a b r R x y d u v')
s = a+b+r
lam = s**2 - 2*a**2 - 2*b**2 + 2*(a-3)/3*(s**2 - s) + 10*(a-3)/3*(a**2 - a + b**2 - b) - (a-3)**2/3*(b - a + r + 1) + 2*s*(a+b) - 4*a**2 - 4*b**2 - 3*(a-b)**2
K = lam + sp.Rational(13,2)*a*b**2 - (sp.Rational(9,2) - sp.Rational(1,50))*b**2*s
Q = s**4 + 2*s**2*(a**2+b**2) - 6*(a**4+b**4) - 3*(a**2-b**2)**2 + sp.Rational(13,2)*a*b**2*s - sp.Rational(9,2)*b**2*s**2
F = sp.Rational(63,4)*R*K - Q - sp.Rational(1,50)*b**2*s**2
sub = {a: R*(1+x), b: R*(1+y), r: R-3}
Kx = sp.expand(K.subs(sub))
Fx = sp.expand(F.subs(sub))
# divide by R^3, R^4 and replace 1/R by d
k = sp.expand(sp.expand(Kx/R**3).subs(R, 1/d))
f = sp.expand(sp.expand(Fx/R**4).subs(R, 1/d))
print("k =", k)
print("f =", f)
print("k const:", k.subs({x:0,y:0,d:0}), " f const:", f.subs({x:0,y:0,d:0}))
pk = sp.Poly(k, x, y, d); pf = sp.Poly(f, x, y, d)
eps = sp.Rational(1,3000)
def crude(p):
    c0 = p.coeff_monomial(1)
    neg = sum(-c*eps**sum(m) for m,c in p.terms() if c < 0 and sum(m)>0)
    allabs = sum(abs(c)*eps**sum(m) for m,c in p.terms() if sum(m)>0)
    negcrude = sum(-c for m,c in p.terms() if c < 0 and sum(m)>0)
    return c0, float(neg), float(allabs), float(negcrude)
print("k:", crude(pk), len(pk.terms()))
print("f:", crude(pf), len(pf.terms()))
