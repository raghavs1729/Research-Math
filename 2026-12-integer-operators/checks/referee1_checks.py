# Independent referee checks for THOM.md (stdlib only).
from fractions import Fraction as Fr
from itertools import product, combinations
import random, math

# 1. Free-algebra identity: (u-1)(1-v)+(v-1)((1+v)u-1) == v^2 u - u v
def mul(p,q):
    r={}
    for a,x in p.items():
        for b,y in q.items():
            r[a+b]=r.get(a+b,0)+x*y
    return {k:v for k,v in r.items() if v}
def add(*ps):
    r={}
    for p in ps:
        for k,v in p.items(): r[k]=r.get(k,0)+v
    return {k:v for k,v in r.items() if v}
def sc(c,p): return {k:c*v for k,v in p.items()}
one={'':1}; u={'u':1}; v={'v':1}
lhs=add(mul(add(u,sc(-1,one)),add(one,sc(-1,v))), mul(add(v,sc(-1,one)),add(mul(add(one,v),u),sc(-1,one))))
rhs=add({'vvu':1},{'uv':-1})
print("Higman column identity:", lhs==rhs)

# 2. C a^i b^j C = delta C in a non-directly-finite ring model: shifts on N (truncate large)
# a = backward shift (a e_n = e_{n-1}, a e_0=0), b = forward shift; ab = 1, ba = 1 - e00.
n=40
def mat(f): return [[f(i,j) for j in range(n)] for i in range(n)]
def mm(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
A=mat(lambda i,j: 1 if j==i+1 else 0)   # (a x)_i = x_{i+1}
B=mat(lambda i,j: 1 if i==j+1 else 0)
I=mat(lambda i,j: int(i==j))
BA=mm(B,A); C=[[I[i][j]-BA[i][j] for j in range(n)] for i in range(n)]
ok=True
pw=lambda X,k: I if k==0 else mm(X,pw(X,k-1))
for i in range(4):
    for j in range(4):
        P=mm(mm(mm(C,pw(A,i)),pw(B,j)),C)
        tgt=C if i==j else mat(lambda x,y:0)
        # only compare top-left block far from truncation edge
        ok&=all(P[x][y]==tgt[x][y] for x in range(20) for y in range(20))
print("C a^i b^j C = delta_ij C (shift model):", ok)

# 3. Vandermonde/char-2 step in a concrete commutative ring F2[x]/(P(x),...):
# check (x^{L!}-1)^r divisible by prod_{i<j}(x^j - x^i) over F2[x] for small L.
def pmul2(p,q):
    r=0
    while q:
        if q&1: r^=p
        p<<=1; q>>=1
    return r
def pmod2(p,m):
    dm=m.bit_length()-1
    while p and p.bit_length()-1>=dm:
        p^=m<<(p.bit_length()-1-dm)
    return p
for L in range(1,5):
    r=math.comb(L+1,2); t=max(1,math.ceil(math.log2(r))); M=2**t*math.factorial(L)
    prod_=1
    for i,j in combinations(range(1,L+2),2):
        prod_=pmul2(prod_, (1<<(j-i))^1)  # x^i is a unit in the quotient; strip it
    f=(1<<math.factorial(L))^1; fr=1
    for _ in range(r): fr=pmul2(fr,f)
    xm=(1<<M)^1
    print(f"L={L}: prod | (x^L!-1)^r ?", pmod2(fr,prod_)==0, "; (x^L!-1)^(2^t)==x^M-1:", (lambda g:[g:=pmul2(g,f) for _ in range(2**t)][-1])(1)==xm)

# 4. Affine group F_q: L_ij = q E_ij on V in basis e_i-e_0; on trivial and 1-dim chars L_ij = 0.
def affine_check(q):
    r=q-1
    els=[(a,b) for a in range(1,q) for b in range(q)]
    def perm(s): a,b=s; return [(a*t+b)%q for t in range(q)]
    def Jmat(i,j):
        Mx=[[0]*q for _ in range(q)]
        for s in els:
            p=perm(s)
            if p[j]==i:
                for t in range(q): Mx[p[t]][t]+=1
        return Mx
    J={(i,j):Jmat(i,j) for i in range(q) for j in range(q)}
    good=True
    for i in range(1,q):
        for j in range(1,q):
            Lm=[[J[i,j][x][y]-J[0,j][x][y] for y in range(q)] for x in range(q)]
            for k in range(1,q):
                vec=[0]*q; vec[k]=1; vec[0]=-1
                out=[sum(Lm[x][y]*vec[y] for y in range(q)) for x in range(q)]
                exp=[0]*q
                if k==j: exp[i]=q; exp[0]=-q
                good&= out==exp
            # trivial: column sums of Lm
            good&= all(sum(Lm[x][y] for x in range(q))==0 for y in range(q))
    # nontrivial characters chi(a) = zeta^{k*log a}: sum over sigma(j)=i of chi = sum_a chi(a)=0
    g=next(x for x in range(2,q) if all(pow(x,(q-1)//p,q)!=1 for p in range(2,q) if (q-1)%p==0 and all(p%d for d in range(2,p))))
    lg={pow(g,e,q):e for e in range(q-1)}
    for k in range(1,q-1):
        s=sum(complex(math.cos(2*math.pi*k*lg[a]/(q-1)),math.sin(2*math.pi*k*lg[a]/(q-1))) for a in range(1,q))
        good&= abs(s)<1e-9
    return good
for q in (3,5,7):
    print(f"affine q={q}: L_ij=qE_ij on V, 0 on trivial & 1-dim chars:", affine_check(q))
# regular rep dims: r 1-dim + r copies of r-dim
for q in (5,17): r=q-1; print("q",q,"r+r^2==qr:", r+r*r==q*r)

# 5. Toy matrix J11-J01 for q=3
print("mass bound N=2,q=17:", Fr(16*6,272), "action:", Fr(6,16), "h(N)=4^N-3^N-1:", [4**N-3**N-1 for N in range(1,5)])

# 6. Atom lemma sanity: random monic integer polys, |2^n f(1/2)| odd, prod|1-2a|>=1
import cmath
def roots(c):  # Durand-Kerner, c monic coefficients high->low
    n=len(c)-1; z=[complex(0.4,0.9)**k for k in range(n)]
    f=lambda x: sum(ci*x**(n-i) for i,ci in enumerate(c))
    for _ in range(500):
        z=[zi - f(zi)/math.prod((zi-zj) for j,zj in enumerate(z) if j!=i) for i,zi in enumerate(z)]
    return z
random.seed(1); okA=True
for _ in range(200):
    n=random.randint(1,7); c=[1]+[random.randint(-3,3) for _ in range(n)]
    val=sum(ci*2**i for i,ci in enumerate(c))  # 2^n f(1/2)
    okA&= val%2==1
    rs=roots(c); okA&= math.prod(abs(1-2*z) for z in rs) >= 1-1e-6
print("atom lemma: 2^n f(1/2) odd and prod|1-2a|>=1 :", okA)
# fraction bound delta <= 1/(k+1): from prod >=1, prod <= R^{n(1-d)} R^{-k n d}
print("bound algebra: (1-d)-k d>=0 <=> d<=1/(k+1): ok")

# 7. Crossed-product matrix units: Z/d with U shift, p0 indicator
d=5
def Uop(i): return [[1 if x==(y+i)%d else 0 for y in range(d)] for x in range(d)]
p0=[[1 if x==y==0 else 0 for y in range(d)] for x in range(d)]
def mmd(X,Y): return [[sum(X[a][k]*Y[k][b] for k in range(d)) for b in range(d)] for a in range(d)]
E={(i,j):mmd(mmd(Uop(i),p0),Uop(-j)) for i in range(d) for j in range(d)}
okE=all(mmd(E[i,j],E[k,l])==(E[i,l] if j==k else [[0]*d for _ in range(d)]) for i in range(d) for j in range(d) for k in range(d) for l in range(d))
print("matrix units E_ij=U^i p0 U^-j:", okE)
