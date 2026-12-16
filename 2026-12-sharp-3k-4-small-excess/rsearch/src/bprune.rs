//! Look-ahead tests of the B-search at a node X.
//!  * `child_mask`: the sizes b for which X ∪ {y} still passes the size, cap,
//!    item-10 and energy tests (bbound.rs).  These tests are monotone in the set,
//!    so if no size of the node survives, no B ⊇ X ∪ {y} in the subtree satisfies
//!    Q and y may be forbidden in the whole subtree of X.
//!  * `rep2_mask`: for a size b where every sum needs two representations
//!    (item 6: a >= R+1 or b >= R+2; item 11 with a = R, b = R+1 when
//!    |A + A| > |S|: a sum with one representation x+y forces B \ {y} = A + t,
//!    hence A + A + t ⊆ S), every z in A + X with one representation needs some
//!    y in (z - A) \ X in B, so some candidate in z - A must be viable for b.
//!    Counting: the b - |X| new elements give a(b - |X|) new representations,
//!    which must cover one per such z and two per sum of S \ (A + X).
use crate::bsearch::BSearch;
use crate::cover::cover_merged;

impl<'p> BSearch<'p> {
    /// xsorted, ssorted: X and A + X sorted (cached by the caller); the covers of
    /// X ∪ {y} and A + (X ∪ {y}) (cover.rs) give lower bounds for b as in `admissible`.
    pub(crate) fn child_mask(&mut self, y: usize, ns: usize, mask: u32, xsorted: &[usize], ssorted: &[usize]) -> u32 {
        let p = self.p;
        let n = self.xs.len();
        let ar = self.a + self.r;
        let mut breq = (n + 1).max((self.ssize + ns).saturating_sub(ar));
        if self.opts.cover {
            let mut newz = [0usize; 16];
            let mut c = 0;
            for &x in &self.al {
                let z = (x + y) % p;
                if self.rep[z] == 0 && !newz[..c].contains(&z) {
                    newz[c] = z;
                    c += 1;
                }
            }
            newz[..c].sort_unstable();
            breq = breq.max(cover_merged(p, xsorted, &[y], self.kk, &mut self.gbuf));
            let cs = cover_merged(p, ssorted, &newz[..c], self.kk, &mut self.gbuf);
            breq = breq.max(cs.saturating_sub(ar));
        }
        let mut m = 0u32;
        for (i, b) in self.bb.iter().enumerate() {
            if mask >> i & 1 == 1 && b.b >= breq {
                m |= 1 << i;
            }
        }
        if m == 0 {
            self.st.pkill[0] += 1;
            return 0;
        }
        for i in 0..n {
            let t = (y + p - self.xs[i]) % p;
            self.ovinc(t);
            self.ovinc(p - t);
        }
        for (i, b) in self.bb.iter().enumerate() {
            if m >> i & 1 == 1
                && ((self.opts.ovcap && b.nviol > 0)
                    || (self.opts.sq && b.sq && self.sq > self.eaq)
                    || (self.opts.energy && !b.energy_ok()))
            {
                m &= !(1 << i);
            }
        }
        for i in (0..n).rev() {
            let t = (y + p - self.xs[i]) % p;
            self.ovdec(p - t);
            self.ovdec(t);
        }
        if m == 0 {
            self.st.pkill[1] += 1;
        }
        m
    }

    /// `mask` without the sizes refuted by the two-representation tests; self.vm[y]
    /// holds the sizes for which the candidate y is viable (0 otherwise).
    pub(crate) fn rep2_mask(&self, mask: u32) -> u32 {
        let mut need = 0u32;
        for (i, b) in self.bb.iter().enumerate() {
            if mask >> i & 1 == 1 && b.rep2 {
                need |= 1 << i;
            }
        }
        if need == 0 || !self.opts.rep2 {
            return mask;
        }
        let p = self.p;
        let mut out = mask;
        let mut single = 0usize;
        for w in 0..self.sbits.len() {
            let mut bits = self.sbits[w];
            while bits != 0 {
                let z = w * 64 + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if self.rep[z] != 1 {
                    continue;
                }
                single += 1;
                let mut ok = 0u32;
                for &x in &self.al {
                    ok |= self.vm[(z + p - x) % p];
                }
                out &= !(need & !ok);
            }
        }
        let n = self.xs.len();
        for (i, b) in self.bb.iter().enumerate() {
            if ((need & out) >> i) & 1 == 1 {
                let newsums = self.a + b.b + self.r - self.ssize;
                if self.a * (b.b - n) < single + 2 * newsums {
                    out &= !(1 << i);
                }
            }
        }
        out
    }
}
