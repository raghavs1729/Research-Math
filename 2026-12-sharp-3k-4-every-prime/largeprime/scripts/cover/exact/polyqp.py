"""Exact min of a quadratic over a polytope {v : A v + b >= 0} by face enumeration (small dimension)."""
from fractions import Fraction as Fr
import itertools
from mpoly import solve_lin

def qp_min_polytope(Q, c, c0, A, b):
    """min v^T Q v + c.v + c0  s.t.  A v + b >= 0.  Q symmetric n x n (Fractions).  Returns (val, v)."""
    n = len(c); m = len(A); best = None
    for k in range(0, n + 1):
        for act in itertools.combinations(range(m), k):
            # unknowns: v (n), mu (k).  2Qv + c = sum mu_i A_i ;  A_i v + b_i = 0
            M = []; rhs = []
            for r in range(n):
                M.append([2*Q[r][j] for j in range(n)] + [-A[i][r] for i in act]); rhs.append(-c[r])
            for i in act:
                M.append(list(A[i]) + [Fr(0)]*k); rhs.append(-b[i])
            sol = solve_lin(M, rhs)
            if sol is None: continue
            v = sol[:n]
            if any(sum(A[i][j]*v[j] for j in range(n)) + b[i] < 0 for i in range(m)): continue
            val = c0 + sum(c[j]*v[j] for j in range(n)) + sum(Q[i][j]*v[i]*v[j] for i in range(n) for j in range(n))
            if best is None or val < best[0]: best = (val, v)
    return best
