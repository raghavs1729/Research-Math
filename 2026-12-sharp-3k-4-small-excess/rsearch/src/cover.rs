//! Least total length of k intervals of Z/p covering a set: p minus the k
//! largest gaps (a gap = maximal run of non-elements between two elements,
//! cyclically).  If the set has at most k runs this is its size.  The quantity
//! is monotone: a cover of a set also covers its subsets.

/// Sum of the k largest entries.
pub fn topk_sum(gaps: &[usize], k: usize) -> usize {
    if gaps.len() <= k {
        return gaps.iter().sum();
    }
    let mut best = [0usize; 32];
    for &g in gaps {
        if g <= best[k - 1] {
            continue;
        }
        let mut i = k - 1;
        while i > 0 && best[i - 1] < g {
            best[i] = best[i - 1];
            i -= 1;
        }
        best[i] = g;
    }
    best[..k].iter().sum()
}

/// Cover of the distinct residues xs (any order), using gbuf as scratch.
pub fn cover_list(p: usize, xs: &[usize], k: usize, gbuf: &mut Vec<usize>) -> usize {
    let n = xs.len();
    if n <= k {
        return n;
    }
    let mut v = [0usize; 64];
    v[..n].copy_from_slice(xs);
    v[..n].sort_unstable();
    gbuf.clear();
    for i in 1..n {
        if v[i] > v[i - 1] + 1 {
            gbuf.push(v[i] - v[i - 1] - 1);
        }
    }
    gbuf.push(v[0] + p - v[n - 1] - 1);
    p - topk_sum(gbuf, k)
}

/// Cover of the set given by a bitset over [0, p) with `size` elements.
pub fn cover_bits(p: usize, bits: &[u64], size: usize, k: usize, gbuf: &mut Vec<usize>) -> usize {
    if size <= k {
        return size;
    }
    gbuf.clear();
    let (mut first, mut prev) = (usize::MAX, 0);
    for (w, &word) in bits.iter().enumerate() {
        let mut x = word;
        while x != 0 {
            let z = w * 64 + x.trailing_zeros() as usize;
            x &= x - 1;
            if first == usize::MAX {
                first = z;
            } else if z > prev + 1 {
                gbuf.push(z - prev - 1);
            }
            prev = z;
        }
    }
    gbuf.push(first + p - prev - 1);
    p - topk_sum(gbuf, k)
}

/// Cover of the union of two disjoint sorted lists of residues.
pub fn cover_merged(p: usize, base: &[usize], extra: &[usize], k: usize, gbuf: &mut Vec<usize>) -> usize {
    let n = base.len() + extra.len();
    if n <= k {
        return n;
    }
    gbuf.clear();
    let (mut i, mut j) = (0, 0);
    let (mut first, mut prev) = (usize::MAX, 0);
    while i < base.len() || j < extra.len() {
        let z = if j >= extra.len() || (i < base.len() && base[i] < extra[j]) {
            i += 1;
            base[i - 1]
        } else {
            j += 1;
            extra[j - 1]
        };
        if first == usize::MAX {
            first = z;
        } else if z > prev + 1 {
            gbuf.push(z - prev - 1);
        }
        prev = z;
    }
    gbuf.push(first + p - prev - 1);
    p - topk_sum(gbuf, k)
}
