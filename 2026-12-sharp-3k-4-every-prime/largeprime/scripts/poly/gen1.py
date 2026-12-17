import sys
sys.path.insert(0, '.')
from cert import build, bern_2d
from fractions import Fraction as F
from math import comb

Pc, co = build(F(1,50))

def q(f):
    f = F(f)
    if f.denominator == 1:
        return f"({f.numerator}:ℝ)" if f.numerator >= 0 else f"(({f.numerator}):ℝ)"
    return f"({f.numerator}/{f.denominator}:ℝ)"

def box_identity(x0, x1, z0, z1):
    B = bern_2d(co, x0, x1, z0, z1)
    dx = x1 - x0; dz = z1 - z0
    terms = []
    for i in range(5):
        for j in range(5):
            g = B[i][j]*comb(4,i)*comb(4,j)/(dx**4*dz**4)
            assert g >= 0
            if g == 0: continue
            parts = [q(g)]
            if i > 0: parts.append(f"(x - {q(x0)})^{i}" if i>1 else f"(x - {q(x0)})")
            if 4-i > 0: parts.append(f"({q(x1)} - x)^{4-i}" if 4-i>1 else f"({q(x1)} - x)")
            if j > 0: parts.append(f"(z - {q(z0)})^{j}" if j>1 else f"(z - {q(z0)})")
            if 4-j > 0: parts.append(f"({q(z1)} - z)^{4-j}" if 4-j>1 else f"({q(z1)} - z)")
            terms.append(" * ".join(parts))
    return " +\n    ".join(terms)

PC = "12*x^4 + 32*x^3 - 16*x^2*z^2 + 13*x^2*z - 1376/25*x^2 + 16*x*z^2 - 26*x*z + 704/25*x + 18*z^4 - 16*z^2 + 96/25"
x0,x1,z0,z1 = F(81,128),F(41,64),F(95,128),F(3,4)
print("import Mathlib")
print("set_option maxHeartbeats 4000000 in")
print("example (x z : ℝ) : (" + PC + " : ℝ) =\n    " + box_identity(x0,x1,z0,z1) + " := by ring")
