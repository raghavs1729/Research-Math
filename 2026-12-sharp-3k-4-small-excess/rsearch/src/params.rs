//! Constants of the proposition FP r (FP.lean): the threshold table T(r,a,b),
//! primality, and, for each admissible size b, the constants used by the
//! necessary conditions on A (see `BPar`).

/// `thrTable` of FP.lean, copied verbatim: entries (r, a, b, T).
pub const THR_TABLE: [(usize, usize, usize, usize); 48] = [
    (0, 3, 3, 119), (0, 3, 4, 114), (0, 3, 5, 122), (0, 4, 4, 89), (0, 4, 5, 92),
    (1, 4, 4, 288), (1, 4, 5, 253), (1, 4, 6, 245), (1, 4, 7, 246), (1, 5, 5, 195),
    (1, 5, 6, 187), (1, 5, 7, 188), (1, 6, 6, 161), (1, 6, 7, 160),
    (2, 5, 5, 459), (2, 5, 6, 402), (2, 5, 7, 379), (2, 5, 8, 374), (2, 5, 9, 382),
    (2, 6, 6, 318), (2, 6, 7, 298), (2, 6, 8, 291), (2, 6, 9, 295), (2, 7, 7, 256),
    (2, 7, 8, 248), (2, 7, 9, 249), (2, 8, 8, 223), (2, 8, 9, 222),
    (3, 6, 6, 622), (3, 6, 7, 550), (3, 6, 8, 520), (3, 6, 9, 514), (3, 6, 10, 518),
    (3, 6, 11, 533), (3, 7, 7, 447), (3, 7, 8, 417), (3, 7, 9, 407), (3, 7, 10, 410),
    (3, 7, 11, 417), (3, 8, 8, 361), (3, 8, 9, 348), (3, 8, 10, 346), (3, 8, 11, 352),
    (3, 9, 9, 313), (3, 9, 10, 308), (3, 9, 11, 310), (3, 10, 10, 284), (3, 10, 11, 283)
];

/// `thr r a b`: T(r,a,b) from the table, 0 for sizes not in the table.
pub fn thr(r: usize, a: usize, b: usize) -> usize {
    for &(rr, aa, bb, t) in THR_TABLE.iter() {
        if rr == r && aa == a && bb == b {
            return t;
        }
    }
    0
}

pub fn is_prime(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

/// Largest T(r,a,b) over b: every prime of a job (r, a) lies below it.
pub fn pmax(r: usize, a: usize) -> usize {
    (a..=2 * r + 5).map(|b| thr(r, a, b)).max().unwrap_or(0)
}

/// Size of the overlap-value arrays (overlaps of A are at most r+2 <= 5; a
/// single insertion raises an overlap by at most 2, so 7 is the largest index).
pub const NJ: usize = 8;

/// Constants attached to one size b (with r, a fixed).  With j = ov_A(t) and
/// x = ov_B(t) for t != 0, Q implies (items 4 and 8):
///   x <= cap_b;  j >= 1  ->  x >= lo[j]   (8a);   x >= 1  ->  j >= g(x)  (8b),
/// where g(x) = x + a - b + 1 - max(e, R - x) is nondecreasing, so x <= hi[j].
/// Moreover sum_{t != 0} x_t = b(b-1) = w and (identity sum_z rep(z)^2 =
/// sum_t ov_A(t) ov_B(t), plus convexity of the squares of the ab
/// representations spread over the a+b+r sums)  sum_{t != 0} j_t x_t >= need.
#[derive(Clone, Debug)]
pub struct BPar {
    pub b: usize,
    pub cap_b: i64,
    pub w: i64,
    pub need: i64,
    pub lo: [i64; NJ],
    pub hi: [i64; NJ],
    /// some x in [lo[j], cap_b] satisfies 8a and 8b
    pub feas: [bool; NJ],
    /// for lambda = 1, 2, 3: a convex majorant of
    /// psi_l(j) = max_{x in [lo[j], hi[j]]} (j - l) x  (psi_l(0) = 0)
    pub psit: [[i64; NJ]; 3],
    /// b = a: item 10 applies
    pub sq: bool,
}

impl BPar {
    pub fn new(r: usize, a: usize, b: usize) -> BPar {
        let (ri, ai, bi) = (r as i64, a as i64, b as i64);
        let rr = ri + 3;
        let e = if a == b { 0 } else { 1 };
        let cap_b = if a == b { rr - 1 } else { rr };
        let g = |x: i64| x + ai - bi + 1 - e.max(rr - x);
        let mut lo = [0i64; NJ];
        let mut hi = [0i64; NJ];
        let mut feas = [false; NJ];
        for j in 0..NJ {
            let ji = j as i64;
            lo[j] = if j >= 1 { (ji + bi - ai + 1 - (rr - ji).max(0)).max(0) } else { 0 };
            let mut h = 0;
            for x in 1..=cap_b {
                if g(x) <= ji {
                    h = h.max(x);
                }
            }
            hi[j] = h;
            feas[j] = lo[j] == 0 || (lo[j]..=cap_b).any(|x| g(x) <= ji);
        }
        let s = ai + bi + ri;
        let ab = ai * bi;
        let (q, rem) = (ab / s, ab % s);
        let need = rem * (q + 1) * (q + 1) + (s - rem) * q * q - ab;
        let mut psit = [[0i64; NJ]; 3];
        for l in 1..=3i64 {
            let mut psi = [0i64; NJ];
            for j in 1..NJ {
                let c = j as i64 - l;
                psi[j] = if c >= 0 { c * hi[j] } else { c * lo[j] };
            }
            // running maximum of the increments: psit >= psi, psit convex, psit[0] = 0
            let pt = &mut psit[(l - 1) as usize];
            let mut dm = i64::MIN;
            for j in 0..NJ - 1 {
                dm = dm.max(psi[j + 1] - psi[j]);
                pt[j + 1] = pt[j] + dm;
            }
        }
        BPar { b, cap_b, w: bi * (bi - 1), need, lo, hi, feas, psit, sq: a == b }
    }

    /// Largest admissible final overlap value <= m.
    pub fn top(&self, m: usize) -> usize {
        (0..=m.min(NJ - 1)).filter(|&j| self.feas[j]).max().unwrap_or(0)
    }

    /// Monotone necessary conditions for a partial set X of size s (A ⊇ X,
    /// |A| = a, every final overlap <= m); hist[v] = #{t != 0 : ov_X(t) = v}.
    pub fn partial_ok(&self, hist: &[u32; NJ], s: usize, a: usize, m: usize) -> bool {
        let mt = self.top(m);
        if (mt + 1..NJ).any(|v| hist[v] > 0) {
            return false;
        }
        // lo is nondecreasing, ov_X <= ov_A: sum lo(ov_X) <= sum lo(ov_A) <= w
        let sumlo: i64 = (1..=mt).map(|v| hist[v] as i64 * self.lo[v]).sum();
        if sumlo > self.w {
            return false;
        }
        self.ub_ok(hist, s, a, mt)
    }

    /// Lagrangian bounds: for every l >= 0, need <= sum j x = l w + sum_t (j_t - l) x_t
    /// <= l w + sum_t max_{x in [lo, hi]} (j_t - l) x <= l w + sum_t psit_l(j_t)
    /// (the t with j_t = 0 give 0).  If b = a, also (Cauchy-Schwarz and item 10)
    /// need <= sum j x <= sqrt(sum j^2 sum x^2) <= sum_{t!=0} j_t^2.
    fn ub_ok(&self, hist: &[u32; NJ], s: usize, a: usize, m: usize) -> bool {
        let sqr: [i64; NJ] = std::array::from_fn(|j| (j * j) as i64);
        (1..=3).all(|l| ub_conv(hist, s, a, m, &self.psit[l - 1], self.need - l as i64 * self.w))
            && (!self.sq || ub_conv(hist, s, a, m, &sqr, self.need))
    }

    /// Exact necessary condition for a complete A (nd = |(A-A) \ {0}|):
    /// some x_t in [lo, hi] with sum x_t = w has sum j_t x_t >= need.
    pub fn full_ok(&self, hist: &[u32; NJ], nd: usize, p: usize) -> bool {
        if (1..NJ).any(|v| hist[v] > 0 && !self.feas[v]) {
            return false;
        }
        let sumlo: i64 = (1..NJ).map(|v| hist[v] as i64 * self.lo[v]).sum();
        let sumhi: i64 = (1..NJ).map(|v| hist[v] as i64 * self.hi[v]).sum::<i64>()
            + (p - 1 - nd) as i64 * self.hi[0];
        if sumlo > self.w || sumhi < self.w {
            return false;
        }
        let mut g: i64 = (1..NJ).map(|v| hist[v] as i64 * v as i64 * self.lo[v]).sum();
        let mut bud = self.w - sumlo;
        for v in (1..NJ).rev() {
            let take = (hist[v] as i64 * (self.hi[v] - self.lo[v])).min(bud);
            g += v as i64 * take;
            bud -= take;
        }
        let e2: i64 = (1..NJ).map(|v| hist[v] as i64 * (v * v) as i64).sum();
        g >= self.need && (!self.sq || e2 >= self.need)
    }
}

/// Can sum_{t != 0} psi(ov_A(t)) reach `target` for some A ⊇ X?  X has size s and
/// overlap histogram hist; psi is convex with psi(0) = 0, the final overlaps are
/// <= m and exceed those of X by a total of e = a(a-1) - s(s-1).  For convex psi
/// the gain of raising one overlap from v to at most m is at most proportional
/// to the raise along the chord, so a fractional knapsack filling the largest v
/// first bounds the total gain.
pub fn ub_conv(hist: &[u32; NJ], s: usize, a: usize, m: usize, psi: &[i64; NJ], target: i64) -> bool {
    let mut cur: i64 = (1..=m).map(|v| hist[v] as i64 * psi[v]).sum();
    if cur >= target {
        return true;
    }
    if m == 0 {
        return false;
    }
    let mut e = (a * (a - 1) - s * (s - 1)) as i64;
    let pm = psi[m];
    for v in (0..m).rev() {
        let cost = (m - v) as i64;
        let gain = pm - psi[v];
        let n = if v == 0 { i64::MAX / 4 } else { hist[v] as i64 };
        let k = n.min(e / cost);
        cur += k * gain;
        e -= k * cost;
        if k < n {
            // fractional remainder of one more item
            return (cur - target) * cost + gain * e >= 0;
        }
        if cur >= target {
            return true;
        }
    }
    cur >= target
}

/// All constants of a job (r, a, p): the sizes b allowed by item 1
/// (a <= b <= 2r+5, p < T(r,a,b), b <= c = p - a - b - r).
pub struct Par {
    pub r: usize,
    pub a: usize,
    pub p: usize,
    pub bs: Vec<BPar>,
}

impl Par {
    pub fn new(r: usize, a: usize, p: usize) -> Par {
        let bs = (a..=2 * r + 5)
            .filter(|&b| p < thr(r, a, b) && a + 2 * b + r <= p)
            .map(|b| BPar::new(r, a, b))
            .collect();
        Par { r, a, p, bs }
    }
}
