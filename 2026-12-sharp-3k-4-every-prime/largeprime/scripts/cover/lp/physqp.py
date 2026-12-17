"""Float face-enumeration minimisers for the physical pieces (used as cutting planes in the LP)."""
import numpy as np, itertools

def qpmin(Q, c, c0, A, b):
    n = len(c); m = len(A); best = (np.inf, None)
    for k in range(n + 1):
        for act in itertools.combinations(range(m), k):
            M = np.zeros((n + k, n + k)); rhs = np.zeros(n + k)
            M[:n, :n] = 2*Q; rhs[:n] = -c
            for t, i in enumerate(act): M[:n, n + t] = -A[i]; M[n + t, :n] = A[i]; rhs[n + t] = -b[i]
            try: sol = np.linalg.solve(M, rhs)
            except np.linalg.LinAlgError: continue
            v = sol[:n]
            if np.any(A @ v + b < -1e-10): continue
            val = c0 + c @ v + v @ Q @ v
            if val < best[0]: best = (val, v)
    return best

def phys_minimisers(y, la, lb, Smax):
    """returns sample rows (sigma, alpha, beta, IA, IB) at the exact minimisers of each physical piece."""
    ya, yb, yc, z0, zA, zB = y[:6]; s4, s2x2, s2z2, x4, z4, x2z2 = y[9:15]; zD = y[16]
    out = []
    v = qpmin(np.array([[-s4]]), np.array([yc]), z0 + zA + zB + zD, np.array([[1.0], [-1.0]]), np.array([0.0, Smax]))
    if v[1] is not None: out.append([max(v[1][0], 1e-12), 0, 0, 0, 0])
    A2 = np.array([[0, 1.0], [0, -1.0], [-1.0, 0], [1.0, -2.0]])
    v = qpmin(np.array([[-s4, -s2x2/2], [-s2x2/2, -x4]]), np.array([yc, ya]), z0 - 3*zA + zB - 3*zD, A2, np.array([0, 1.0, Smax, -la]))
    if v[1] is not None: out.append([v[1][0], v[1][1], 0, 1, 0])
    v = qpmin(np.array([[-s4, -s2z2/2], [-s2z2/2, -z4]]), np.array([yc, yb]), z0 + zA - 3*zB - 3*zD, A2, np.array([0, 1.0, Smax, -lb]))
    if v[1] is not None: out.append([v[1][0], 0, v[1][1], 0, 1])
    Q = np.array([[-s4, -s2x2/2, -s2z2/2], [-s2x2/2, -x4, -x2z2/2], [-s2z2/2, -x2z2/2, -z4]])
    A3 = np.array([[0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1], [-1, 0, 0], [1, -2, 0], [1, 0, -2]], dtype=float)
    v = qpmin(Q, np.array([yc, ya, yb]), z0 - 3*zA - 3*zB - 3*zD, A3, np.array([0, 1, 0, 1, Smax, -la, -lb]))
    if v[1] is not None: out.append([v[1][0], v[1][1], v[1][2], 1, 1])
    return np.array(out)
