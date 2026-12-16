//! Pruning helpers of the A-enumeration (aenum.rs): the canonicity tests used
//! with the symmetry reduction, and the special positions of the next element.
use crate::aenum::AEnum;

impl<'p> AEnum<'p> {
    /// With `longest`: once the run at 0 is complete (k >= 2), no later run may be
    /// longer.  The run at 0 is xs[0..l0], l0 = first index with runlen 1.
    pub(crate) fn run_ok(&self) -> bool {
        if !self.longest || self.k < 2 {
            return true;
        }
        let l0 = (1..self.runlen.len()).find(|&i| self.runlen[i] == 1).unwrap();
        *self.runlen.last().unwrap() <= l0
    }

    /// With `longest`: can a complete A ⊇ X (sorted prefix X) still be the least
    /// member of its orbit {e A - x0} (canon.rs)?  For a run start x_j of A (final:
    /// x_j - 1 is decided), sorted(A - x_j) begins with x_j..x_s shifted by -x_j
    /// (later elements of A give larger values, wrapped ones larger still).  For a
    /// run end e = x_j of A that is final (x_{j+1} > e + 1), the reflection e - A
    /// (a normalised image of -A) begins with e - x_j, e - x_{j-1}, .., e - x_1.
    /// If such a known beginning is lexicographically below A's, A is not least.
    pub(crate) fn prefix_canonical(&self) -> bool {
        if !self.longest {
            return true;
        }
        let x = &self.xs;
        let s = x.len();
        for j in 1..s {
            if x[j] != x[j - 1] + 1 {
                for i in 0..s - j {
                    let t = x[j + i] - x[j];
                    if t != x[i] {
                        if t < x[i] {
                            return false;
                        }
                        break;
                    }
                }
            }
        }
        for j in 0..s - 1 {
            if x[j + 1] > x[j] + 1 {
                for i in 0..=j {
                    let t = x[j] - x[j - i];
                    if t != x[i] {
                        if t < x[i] {
                            return false;
                        }
                        break;
                    }
                }
            }
        }
        true
    }

    /// The z in [lo, hi] with z - x in (X - X) \ {0} for some x in X, or 2z in X + X.
    pub(crate) fn special(&self, lo: usize, hi: usize, v: &mut Vec<usize>) {
        let p = self.p;
        v.clear();
        for &x in &self.xs {
            for &t in &self.dlist {
                let z = (x + t) % p;
                if z >= lo && z <= hi {
                    v.push(z);
                }
            }
        }
        let n = self.xs.len();
        for i in 0..n {
            for j in i + 1..n {
                let z = (self.xs[i] + self.xs[j]) * self.inv2 % p;
                if z >= lo && z <= hi {
                    v.push(z);
                }
            }
        }
        v.sort_unstable();
        v.dedup();
    }
}
