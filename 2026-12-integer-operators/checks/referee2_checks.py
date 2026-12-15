# Scratch checks for referee report (integer-operators paper)
import itertools, random
from fractions import Fraction as Fr
import sympy as sp

# 1. Lemma affine + Theorem scalar kernel count with Gamma trivial
def affine_checks(q, B):
    r=q-1; d=B.shape[0]; m=r//d
    Q=[(al,be) for al in range(1,q) for be in range(q)]
    idx={g:i for i,g in enumerate(Q)}
    def comp(g,h): # g∘h
        return ((g[0]*h[0])%q,(g[0]*h[1]+g[1])%q)
    def act(g,t): return (g[0]*t+g[1])%q
    # J_ij as dict
    def J(i,j): return [s for s in Q if act(s,j)==i]
    # permutation rep check
    for i in range(1,r+1):
        for j in range(1,r+1):
            for l in range(1,r+1):
                v=[0]*q
                for s in J(i,j): v[act(s,l)]+=1; v[act(s,0)]-=1
                for s in J(0,j): v[act(s,l)]-=1; v[act(s,0)]+=1
                w=[0]*q
                if j==l: w[i]+=q; w[0]-=q
                assert v==w,(i,j,l)
    # B' and Z ; left regular rep of Z in Z[Q]
    Bp=sp.eye(r)
    for c in range(m): Bp[c*d:(c+1)*d,c*d:(c+1)*d]=B
    n=len(Q); L=sp.zeros(n,n)
    def addelt(coef,s):
        for g in Q: L[idx[comp(s,g)],idx[g]]+=coef
    addelt(q,(1,0))
    for i in range(1,r+1):
        for j in range(1,r+1):
            c=(Bp-sp.eye(r))[i-1,j-1]
            if c:
                for s in J(i,j): addelt(c,s)
                for s in J(0,j): addelt(-c,s)
    import numpy as _np; nul=n-_np.linalg.matrix_rank(_np.array(L.tolist(),dtype=float)); kB=d-B.rank()
    return nul, r*m*kB, Fr(nul,n), Fr(m*kB,q)
print("affine q=5,B=[[1,1],[1,1]]:",affine_checks(5,sp.Matrix([[1,1],[1,1]])))
print("affine q=7,B=[[1,2],[2,4]]:",affine_checks(7,sp.Matrix([[1,2],[2,4]])))
print("affine q=7,B=[[3,1],[1,1]] (≡I mod2? no) :",affine_checks(7,sp.Matrix([[3,1],[1,1]])))

# 2. Higman column identity in a faithful rep of BS(1,2): u: x->2x, v: x->x+1
def mul(g,h): # affine maps (a,b): x->a x + b ; compose g∘h
    return (g[0]*h[0], g[0]*h[1]+g[1])
def gr_mul(X,Y):
    Z={}
    for g,c in X.items():
        for h,e in Y.items():
            k=mul(g,h); Z[k]=Z.get(k,0)+c*e
    return {k:v for k,v in Z.items() if v}
def gr_add(*Xs):
    Z={}
    for X in Xs:
        for k,v in X.items(): Z[k]=Z.get(k,0)+v
    return {k:v for k,v in Z.items() if v}
one={(Fr(1),Fr(0)):1}
u={(Fr(2),Fr(0)):1}; v={(Fr(1),Fr(1)):1}
neg=lambda X:{k:-c for k,c in X.items()}
assert gr_mul(gr_mul(u,v),{(Fr(1,2),Fr(0)):1})==gr_mul(v,v)
col=gr_add(gr_mul(gr_add(u,neg(one)),gr_add(one,neg(v))),
           gr_mul(gr_add(v,neg(one)),gr_add(gr_mul(gr_add(one,v),u),neg(one))))
print("beta D_J column:",col)

# 3. Packing identity C a^i b^j C = delta C with unilateral shift (finite-support sequences)
def a_op(x): return {n-1:c for n,c in x.items() if n>=1}
def b_op(x): return {n+1:c for n,c in x.items()}
def C_op(x): return {0:x[0]} if 0 in x and x[0]%2 else {}
def pw(f,k,x):
    for _ in range(k): x=f(x)
    return x
for i in range(5):
    for j in range(5):
        for n in range(8):
            x={n:1}
            y=C_op(pw(a_op,i,pw(b_op,j,C_op(x))))
            assert y==(C_op(x) if i==j else {}),(i,j,n)
print("packing identity ok")

# 4. Lemma roots bound sanity: random monic integer polys
import numpy as np
for trial in range(2000):
    n=random.randint(1,8)
    c=[random.randint(-3,3) for _ in range(n)]+[1]
    roots=np.roots(c[::-1])
    lam=max(abs(roots)); R=1+2*lam
    assert abs(np.prod(1-2*roots))>=1-1e-6
print("odd product >=1 ok")

# 5. Vandermonde/x^M argument numeric: L, r, M values
import math
for L in range(1,6):
    r=L*(L+1)//2; t=max(1,math.ceil(math.log2(r))); print("L",L,"r",r,"t",t,"M",2**t*math.factorial(L))
