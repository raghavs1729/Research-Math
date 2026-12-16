//! Slow checker of `Q r A B` and `Solved`, written literally from the Lean
//! definitions (Statement.lean, Trio.lean, SmallExcess/Defs.lean, FP.lean).
//! It shares no code with the search except the threshold table (params::thr,
//! itself extracted from FP.lean; `selftest` re-reads FP.lean and compares).
//! Sets are indicator vectors over ZMod p; nothing is precomputed.
use crate::params::thr;

type Set = Vec<bool>;

fn from(p: usize, xs: &[usize]) -> Set {
    let mut s = vec![false; p];
    for &x in xs {
        s[x % p] = true;
    }
    s
}
fn card(s: &Set) -> usize {
    s.iter().filter(|&&v| v).count()
}
fn elems(s: &Set) -> Vec<usize> {
    (0..s.len()).filter(|&i| s[i]).collect()
}
/// X.image (fun x => x + t)
fn image_add(s: &Set, t: usize) -> Set {
    let p = s.len();
    let mut out = vec![false; p];
    for x in elems(s) {
        out[(x + t) % p] = true;
    }
    out
}
fn inter(s: &Set, t: &Set) -> Set {
    s.iter().zip(t).map(|(&u, &v)| u && v).collect()
}
fn sdiff(s: &Set, t: &Set) -> Set {
    s.iter().zip(t).map(|(&u, &v)| u && !v).collect()
}
/// pointwise A + B
fn sumset(a: &Set, b: &Set) -> Set {
    let p = a.len();
    let mut out = vec![false; p];
    for x in elems(a) {
        for y in elems(b) {
            out[(x + y) % p] = true;
        }
    }
    out
}
/// ((A + B)ᶜ).image (fun x => -x)
fn neg_compl(a: &Set, b: &Set) -> Set {
    let p = a.len();
    let s = sumset(a, b);
    let mut out = vec![false; p];
    for z in 0..p {
        if !s[z] {
            out[(p - z) % p] = true;
        }
    }
    out
}
/// ov X t = |X ∩ X.image (· + t)|
fn ov(x: &Set, t: usize) -> usize {
    card(&inter(x, &image_add(x, t)))
}
/// runs X d = |X.image (· + d) \ X|
fn runs(x: &Set, d: usize) -> usize {
    card(&sdiff(&image_add(x, d), x))
}
/// rep A B z = #{(x, y) ∈ A × B : x + y = z}
fn rep(a: &Set, b: &Set, z: usize) -> usize {
    let p = a.len();
    let mut n = 0;
    for x in elems(a) {
        for y in elems(b) {
            if (x + y) % p == z {
                n += 1;
            }
        }
    }
    n
}
/// IsTranslate X Y: X = Y.image (· + t) for some t
fn is_translate(x: &Set, y: &Set) -> bool {
    (0..x.len()).any(|t| *x == image_add(y, t))
}
fn delta(r: i64, x: &Set, y: &Set, z: &Set) -> i64 {
    let c1 = 0 <= r && (is_translate(x, y) || is_translate(x, z));
    let c2 = 2 <= r && is_translate(y, z) && card(y) as i64 == r + 4 && card(z) as i64 == r + 4;
    if c1 || c2 { 1 } else { 0 }
}
fn trio_r(a: &Set, b: &Set, c: &Set) -> i64 {
    a.len() as i64 - card(a) as i64 - card(b) as i64 - card(c) as i64
}
fn admissible(a: &Set, b: &Set, c: &Set) -> bool {
    let p = a.len();
    let mut avoids = true;
    for x in elems(a) {
        for y in elems(b) {
            for z in elems(c) {
                if (x + y + z) % p == 0 {
                    avoids = false;
                }
            }
        }
    }
    let t = trio_r(a, b, c);
    card(a) >= 1 && card(b) >= 1 && card(c) >= 1 && avoids
        && card(a) as i64 >= t + 3 + delta(t, a, b, c)
        && card(b) as i64 >= t + 3 + delta(t, b, a, c)
        && card(c) as i64 >= t + 3 + delta(t, c, a, b)
}
/// CoveredBy d L X: X ⊆ {a0 + i d : i < n} for some a0 and some n <= L.  The
/// progression grows with n, so n = min(L, p) is the only case to try (none if
/// L < 0).  Every u is a0 + i d for exactly one i in [0, p), namely
/// i = (u - a0) / d, so u is in the progression iff that i is < n.  If X is
/// covered, it is also covered starting from its first element met along the
/// progression, so a0 may be taken in X.
fn covered_by(d: usize, l: i64, x: &Set) -> bool {
    let p = x.len();
    if l < 0 {
        return false;
    }
    let n = (l as usize).min(p);
    let dinv = (1..p).find(|&e| d * e % p == 1).unwrap();
    let xs = elems(x);
    if xs.is_empty() {
        return true;
    }
    xs.iter().any(|&a0| xs.iter().all(|&u| (u + p - a0) % p * dinv % p < n))
}
fn solved(r: i64, a: &Set, b: &Set, c: &Set) -> bool {
    let p = a.len();
    (1..p).any(|d| {
        covered_by(d, card(a) as i64 + r + 1, a)
            && covered_by(d, card(b) as i64 + r + 1, b)
            && covered_by(d, card(c) as i64 + r + 1, c)
    })
}

/// Solved r A B (negCompl A B).
pub fn solved_pair(p: usize, r: usize, av: &[usize], bv: &[usize]) -> bool {
    let (a, b) = (from(p, av), from(p, bv));
    solved(r as i64, &a, &b, &neg_compl(&a, &b))
}

/// The items of `Q r A B` that fail (empty: Q holds).
pub fn q_fails(p: usize, r: usize, av: &[usize], bv: &[usize]) -> Vec<&'static str> {
    let (a, b) = (from(p, av), from(p, bv));
    let c = neg_compl(&a, &b);
    let s = sumset(&a, &b);
    let (ca, cb, cc) = (card(&a), card(&b), card(&c));
    let ri = r as i64;
    let nz: Vec<usize> = (1..p).collect();
    let ova: Vec<usize> = (0..p).map(|t| ov(&a, t)).collect();
    let ovb: Vec<usize> = (0..p).map(|t| ov(&b, t)).collect();
    let mut f = Vec::new();
    let mut need = |ok: bool, name: &'static str| {
        if !ok {
            f.push(name)
        }
    };
    need(r + 3 <= ca, "size_a");
    need(ca <= cb, "size_ab");
    need(cb <= cc, "size_bc");
    need(card(&s) == ca + cb + r, "card_sum");
    need(ca <= 2 * r + 4, "a_le");
    need(cb <= 2 * r + 5, "b_le");
    need(p < thr(r, ca, cb), "p_lt");
    need((0..p).all(|x| !elems(&b).iter().all(|&y| s[(x + y) % p]) || a[x]), "sat_A");
    need((0..p).all(|y| !elems(&a).iter().all(|&x| s[(x + y) % p]) || b[y]), "sat_B");
    need(admissible(&a, &b, &c), "adm");
    need(nz.iter().all(|&t| ova[t] <= r + 2), "cap_A");
    need(nz.iter().all(|&t| ovb[t] <= r + 3), "cap_B");
    need(ca != cb || nz.iter().all(|&t| ovb[t] <= r + 2), "cap_B_eq");
    need(a[0], "zero_A");
    need(!a[p - 1], "neg_one_A");
    need(runs(&a, 1) <= r + 2, "runs_A");
    need(nz.iter().all(|&t| ova[t] <= ova[1]), "ov_max");
    need(b[0], "zero_B");
    let rep_ok = elems(&s).iter().all(|&z| rep(&a, &b, z) >= 2);
    need(!(r + 4 <= ca || r + 5 <= cb) || rep_ok, "rep_two");
    let kk = runs(&a, 1) as i64 - 1 + 0i64.max(ri + 3 - ova[1] as i64);
    need(runs(&b, 1) as i64 <= kk, "runs_B1");
    need(runs(&c, 1) as i64 <= kk, "runs_C1");
    let (ai, bi) = (ca as i64, cb as i64);
    need(nz.iter().all(|&t| ova[t] < 1
        || ovb[t] as i64 >= ova[t] as i64 + bi - ai + 1 - 0i64.max(ri + 3 - ova[t] as i64)), "couple_AB");
    let e = if ca == cb { 0 } else { 1 };
    need(nz.iter().all(|&t| ovb[t] < 1
        || ova[t] as i64 >= ovb[t] as i64 + ai - bi + 1 - e.max(ri + 3 - ovb[t] as i64)), "couple_BA");
    // conn: from every y, the ReflTransGen closure of R u v := u,v ∈ B ∧ u - v ∈ A - A
    let mut adiff = vec![false; p];
    for x in elems(&a) {
        for x2 in elems(&a) {
            adiff[(x + p - x2) % p] = true;
        }
    }
    let conn = elems(&b).iter().all(|&y| {
        let mut reach = vec![false; p];
        reach[y] = true;
        let mut grew = true;
        while grew {
            grew = false;
            for u in elems(&b) {
                for v in elems(&b) {
                    if reach[u] && !reach[v] && adiff[(u + p - v) % p] {
                        reach[v] = true;
                        grew = true;
                    }
                }
            }
        }
        elems(&b).iter().all(|&v| reach[v])
    });
    need(conn, "conn");
    let sqa: usize = nz.iter().map(|&t| ova[t] * ova[t]).sum();
    let sqb: usize = nz.iter().map(|&t| ovb[t] * ovb[t]).sum();
    need(ca != cb || sqb <= sqa, "sq_label");
    let mut bnd = true;
    if ca == r + 3 && cb == r + 4 {
        for x in elems(&a) {
            for y in elems(&b) {
                if rep(&a, &b, (x + y) % p) <= 1 {
                    let mut be = b.clone();
                    be[y] = false;
                    if !is_translate(&be, &a) {
                        bnd = false;
                    }
                }
            }
        }
    }
    need(bnd, "boundary");
    f
}
