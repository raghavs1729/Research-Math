//! One job (r, a, p): every pair satisfying Q r with |A| = a at the prime p.
use crate::aenum::AEnum;
use crate::bsearch::{BOpts, BSearch};
use crate::canon::{a_orbit, longest_run_at_zero, pair_canon, q_line, signed};
use crate::naive;
use crate::params::Par;
use crate::qcheck::solved;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug)]
pub struct JobOpts {
    /// energy-type rules on A (params.rs, aenum.rs)
    pub energy: bool,
    /// B-search only for the least A of each symmetry orbit
    pub sym: bool,
    pub bopts: BOpts,
    /// keep the dump lines of all pairs
    pub dump: bool,
    /// re-check every pair found with the slow checker (naive.rs)
    pub naive: bool,
}

impl JobOpts {
    pub fn standard() -> JobOpts {
        JobOpts {
            energy: true,
            sym: true,
            bopts: BOpts { closure: true, cover: true, ovcap: true, sq: true, energy: true, rep2: true, runstart: true },
            dump: false,
            naive: false,
        }
    }
}

#[derive(Default, Debug, Clone)]
pub struct JobRes {
    pub pairs: u64,
    pub classes: u64,
    pub unsolved: u64,
    pub a_nodes: u64,
    pub a_passed: u64,
    pub a_searched: u64,
    pub b_nodes: u64,
    pub b_checks: u64,
    /// pairs re-checked by the slow checker / disagreements (Q or Solved)
    pub naive_checked: u64,
    pub naive_bad: u64,
    pub lines: Vec<String>,
    /// canonical classes (canon.py forms) with their Solved status
    pub class_lines: Vec<String>,
    /// all pairs, when dump is set
    pub pair_list: Vec<(Vec<usize>, Vec<usize>)>,
}

pub fn run_job(r: usize, a: usize, p: usize, o: JobOpts) -> JobRes {
    let par = Par::new(r, a, p);
    let mut res = JobRes::default();
    if par.bs.is_empty() {
        return res;
    }
    let mut bs = BSearch::new(&par, o.bopts);
    let mut ae = AEnum::new(&par, o.energy, o.sym);
    let mut classes: HashMap<(Vec<usize>, Vec<usize>), bool> = HashMap::new();
    let prof = std::env::var("RSEARCH_PROFILE").is_ok();
    let mut btime = 0f64;
    let mut costly: Vec<(u64, Vec<usize>, u32)> = Vec::new();
    let mut bnodes_k = [0u64; 8];
    let mut ahist = [[0u64; 8]; 8];
    // experiments only: stop B-searches after this many A (results then incomplete)
    let alimit: u64 = std::env::var("RSEARCH_ALIMIT").ok().and_then(|v| v.parse().ok()).unwrap_or(u64::MAX);
    let askip: u64 = std::env::var("RSEARCH_ASKIP").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
    let mut acount: u64 = 0;
    let bonly: Option<usize> = std::env::var("RSEARCH_BONLY").ok().and_then(|v| v.parse().ok());
    ae.run(&mut |ae: &AEnum, mask: u32| {
        let av = &ae.xs;
        if o.sym && !longest_run_at_zero(p, av) {
            return;
        }
        let (least, orbit) = a_orbit(p, av);
        if prof && ae.k == 4 && ahist[4][0] % 200000 == 7 {
            eprintln!("  sample 4-run A={:?} hist={:?} mask={:b}", ae.xs, ae.hist, mask);
        }
        if prof {
            let k = ae.k.min(7);
            ahist[k][mask.trailing_zeros().min(7) as usize] += 1;
        }
        if (o.sym && !least) || res.a_searched >= alimit {
            return;
        }
        acount += 1;
        if acount % askip != 0 {
            return;
        }
        res.a_searched += 1;
        let mask = if let Some(bo) = bonly {
            mask & par.bs.iter().enumerate().filter(|(_, bp)| bp.b == bo).fold(0u32, |m, (i, _)| m | 1 << i)
        } else {
            mask
        };
        if mask == 0 {
            return;
        }
        let tb = std::time::Instant::now();
        let n0 = bs.st.nodes;
        bs.search(av, &ae.cnt, ae.k, mask);
        btime += tb.elapsed().as_secs_f64();
        if prof {
            let dn = bs.st.nodes - n0;
            costly.push((dn, av.clone(), mask));
            costly.sort_by(|x, y| y.0.cmp(&x.0));
            costly.truncate(8);
            bnodes_k[ae.k.min(7)] += dn;
        }
        let mult = if o.sym { orbit.len() as u64 } else { 1 };
        for bv in bs.found.iter() {
            let ok = solved(p, r, av, bv);
            res.pairs += mult;
            if !ok {
                res.unsolved += mult;
            }
            classes.insert(pair_canon(p, av, bv), ok);
            // the pairs represented: (A', e B) for each member A' = e A - x0 of the orbit
            let members: Vec<(bool, Vec<usize>)> =
                if o.sym { orbit.clone() } else { vec![(false, av.clone())] };
            for (neg, ap) in members.iter() {
                let bp = signed(p, bv, *neg);
                if o.naive {
                    res.naive_checked += 1;
                    let nq = naive::q_fails(p, r, ap, &bp);
                    let ns = naive::solved_pair(p, r, ap, &bp);
                    if !nq.is_empty() || ns != ok {
                        res.naive_bad += 1;
                        res.lines.push(format!("NAIVE-MISMATCH {} fails={:?} solved={}", q_line(p, r, ap, &bp), nq, ns));
                    }
                }
                if o.dump {
                    res.lines.push(q_line(p, r, ap, &bp));
                    res.pair_list.push((ap.clone(), bp.clone()));
                }
                if !ok {
                    res.lines.push(format!("UNSOLVED {}", q_line(p, r, ap, &bp)));
                }
            }
        }
    });
    res.classes = classes.len() as u64;
    let mut cl: Vec<String> = classes
        .iter()
        .map(|((ca, cb), &ok)| format!("{} {}", q_line(p, r, ca, cb), if ok { "solved" } else { "UNSOLVED" }))
        .collect();
    cl.sort();
    res.class_lines = cl;
    res.a_nodes = ae.st.nodes;
    res.a_passed = ae.st.passed;
    res.b_nodes = bs.st.nodes;
    res.b_checks = bs.st.checks;
    if std::env::var("RSEARCH_PROFILE").is_ok() {
        eprintln!("profile r={} a={} p={} B-nodes by |X|: {:?} cand {:?} kill {:?} pkill {:?} btime {:.2}", r, a, p, bs.st.by_size, bs.st.cand, bs.st.kill, bs.st.pkill, btime);
        eprintln!("  A-nodes by level: {:?}", ae.st.by_level);
        eprintln!("  B-nodes by runs of A: {:?}", bnodes_k);
        for (n, av, m) in &costly {
            eprintln!("  costly A={:?} mask={:b} bnodes={}", av, m, n);
        }
        eprintln!("  A-evals by level: {:?}", ae.st.evals);
        for k in 1..8 {
            if ahist[k].iter().sum::<u64>() > 0 {
                eprintln!("  passed A with {} runs, by index of least allowed b: {:?}", k, ahist[k]);
            }
        }
    }
    res
}
