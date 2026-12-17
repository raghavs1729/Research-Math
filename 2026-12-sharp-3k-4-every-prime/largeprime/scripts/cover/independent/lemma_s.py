# Independent symbolic check of Lemma S (scaling identities), transcribed from Adaptive.lean.
import sympy as sp

R, lam, mu, dl, N = sp.symbols('R lam mu delta N', positive=True)
s, x, z, w = sp.symbols('s x z w', real=True)
sig, al, be = sp.symbols('sigma alpha beta', real=True)
iS, iA, iB = sp.symbols('iS iA iB', real=True)
# certificate (scaled) data: quartic constants, F affine in mu, P affine in (lam, mu)
s4, s2x2, s2z2, x4, z4, x2z2 = sp.symbols('s4 s2x2 s2z2 x4 z4 x2z2')
Ps, Px, Pz, W = sp.symbols('Ps Px Pz W')            # values at the actual mu
ya, yb, yc, z0, zA, zB, zD = sp.symbols('ya yb yc z0 zA zB zD')  # values at actual (lam,mu)

# --- Lean definitions (verbatim transcription) ---
def fourier(T, s, x, z, w):
    return (T['Ps']*s**2 + T['Px']*x**2 + T['Pz']*z**2 + T['s4']*s**4 + T['s2x2']*s**2*x**2
            + T['s2z2']*s**2*z**2 + T['x4']*x**4 + T['z4']*z**4 + T['x2z2']*x**2*z**2 + T['w']*w)
def phys(T, sg, a, b):
    return T['s4']*sg**2 + T['s2x2']*sg*a + T['s2z2']*sg*b + T['x4']*a**2 + T['z4']*b**2 + T['x2z2']*a*b
def physBound(T, sg, a, b, iS, iA, iB):
    return (T['ya']*a + T['yb']*b + T['yc']*sg + T['z0'] + T['zA']*(iS - 4*iA) + T['zB']*(iS - 4*iB)
            + T['zD']*(iS - 4*sp.Max(iA, iB)))
def objective(T, a, b, r, p):
    S = a + b + r
    return (T['Ps']*(p*S - S**2) + T['Px']*(p*a - a**2) + T['Pz']*(p*b - b**2)
            + p*(phys(T, S, a, b) + T['ya']*(a**2 - a) + T['yb']*(b**2 - b)
                 + T['yc']*(S**2 - S) + T['z0']*(p - 1)
                 + (T['zA'] + T['zB'] + T['zD'])*(3*(b - a + r) + 3))
            - (T['s4']*S**4 + T['s2x2']*S**2*a**2 + T['s2z2']*S**2*b**2
               + T['x4']*a**4 + T['z4']*b**4 + T['x2z2']*a**2*b**2)
            + T['w']*(p*a*b - a*b*S))

# theta_L as defined in EFFECTIVE.md Sec. 2
TL = dict(s4=s4, s2x2=s2x2, s2z2=s2z2, x4=x4, z4=z4, x2z2=x2z2,
          Ps=R**2*Ps, Px=R**2*Px, Pz=R**2*Pz, w=R*W,
          ya=R*ya, yb=R*yb, yc=R*yc, z0=R**2*z0, zA=R**2*zA, zB=R**2*zB, zD=R**2*zD)

# (1)
lhs = fourier(TL, R*s, R*x, R*z, R**3*w)
Q4 = lambda s, x, z: s4*s**4 + s2x2*s**2*x**2 + s2z2*s**2*z**2 + x4*x**4 + z4*z**4 + x2z2*x**2*z**2
rhs = R**4*(Ps*s**2 + Px*x**2 + Pz*z**2 + Q4(s, x, z) + W*w)
print('S(1):', sp.expand(lhs - rhs) == 0)
# (2)
Phi = lambda sg, a, b: s4*sg**2 + s2x2*sg*a + s2z2*sg*b + x4*a**2 + z4*b**2 + x2z2*a*b
print('S(2a):', sp.expand(phys(TL, R*sig, R*al, R*be) - R**2*Phi(sig, al, be)) == 0)
for (i1, i2, i3) in [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1)]:
    Bd = ya*al + yb*be + yc*sig + z0 + zA*(i1 - 4*i2) + zB*(i1 - 4*i3) + zD*(i1 - 4*max(i2, i3))
    print('S(2b) pattern', (i1, i2, i3), sp.expand(physBound(TL, R*sig, R*al, R*be, i1, i2, i3) - R**2*Bd) == 0)
# (3): a = lam R, b = mu R, r = R - 3 (so rho = 1 - 3 delta, delta = 1/R), p = N R
rho = 1 - 3*dl
S = lam + mu + rho
obj = (N*(ya*(lam**2 - dl*lam) + yb*(mu**2 - dl*mu) + yc*(S**2 - dl*S) + z0*(N - dl)
          + (zA + zB + zD)*(3*(mu - lam + rho) + 3*dl))
       + Ps*(N*S - S**2) + Px*(N*lam - lam**2) + Pz*(N*mu - mu**2) + dl*N*Phi(S, lam, mu)
       - Q4(S, lam, mu) + W*(N*lam*mu - lam*mu*S))
lean = objective(TL, lam*R, mu*R, R - 3, N*R)
diff = sp.expand((lean - R**4*obj).subs(dl, 1/R))
print('S(3):', sp.simplify(diff) == 0)
# leading coefficient of obj in N
print('obj N^2 coefficient:', sp.factor(sp.Poly(sp.expand(obj), N).coeff_monomial(N**2)))
print('obj degree in N:', sp.Poly(sp.expand(obj), N).degree())
