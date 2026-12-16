//! Resumable full run over all jobs (r, a, p), and a self-test of the table.
//! Results: <out>/r<r>.tsv (one summary line per finished job; a job is done
//! iff its line is there), <out>/classes_r<r>.txt (canonical classes found),
//! <out>/notes_r<r>.txt (UNSOLVED and NAIVE-MISMATCH lines, if any).
use crate::cputime::thread_cpu;
use crate::job::{run_job, JobOpts};
use crate::params::{is_prime, pmax, thr, BPar, THR_TABLE};
use crate::{summary, SUMMARY_HEADER};
use std::collections::HashSet;
use std::fs::OpenOptions;
use std::io::Write;
use std::sync::{Arc, Mutex};

/// Every job: r, |A| = a in [r+3, 2r+4], primes 29 < p < max_b T(r, a, b).
pub fn jobs(rs: &[usize]) -> Vec<(usize, usize, usize)> {
    let mut v = Vec::new();
    for &r in rs {
        for a in r + 3..=2 * r + 4 {
            for p in 30..pmax(r, a) {
                if is_prime(p) {
                    v.push((r, a, p));
                }
            }
        }
    }
    v
}

fn done_jobs(path: &str) -> HashSet<(usize, usize, usize)> {
    let mut s = HashSet::new();
    if let Ok(txt) = std::fs::read_to_string(path) {
        for l in txt.lines().filter(|l| !l.starts_with('#')) {
            let f: Vec<usize> = l.split_whitespace().take(3).filter_map(|x| x.parse().ok()).collect();
            if f.len() == 3 {
                s.insert((f[0], f[1], f[2]));
            }
        }
    }
    s
}

fn append(path: &str, lines: &[String]) {
    if lines.is_empty() {
        return;
    }
    let mut f = OpenOptions::new().create(true).append(true).open(path).expect("open results file");
    for l in lines {
        writeln!(f, "{}", l).unwrap();
    }
    f.flush().unwrap();
}

pub fn full(named: &[(String, String)], o: JobOpts) {
    let get = |k: &str| named.iter().find(|(n, _)| n == k).map(|(_, v)| v.clone());
    let rs: Vec<usize> = get("--rs")
        .map(|s| s.split(',').map(|x| x.parse().expect("--rs")).collect())
        .unwrap_or_else(|| vec![0, 1, 2, 3]);
    let threads: usize = get("--threads").map(|s| s.parse().expect("--threads")).unwrap_or(2).clamp(1, 4);
    let out = get("--out").unwrap_or_else(|| "results".to_string());
    std::fs::create_dir_all(&out).expect("create output dir");
    let mut todo = Vec::new();
    for &r in &rs {
        let path = format!("{}/r{}.tsv", out, r);
        if !std::path::Path::new(&path).exists() {
            append(&path, &[format!("# {}", SUMMARY_HEADER)]);
        }
        let done = done_jobs(&path);
        todo.extend(jobs(&[r]).into_iter().filter(|j| !done.contains(j)));
    }
    // workers pop from the end: smaller r first; within one r the largest p first
    todo.sort_by_key(|&(r, a, p)| (std::cmp::Reverse(r), p, std::cmp::Reverse(a)));
    eprintln!("{} jobs to do", todo.len());
    let queue = Arc::new(Mutex::new(todo));
    let io = Arc::new(Mutex::new(()));
    let mut hs = Vec::new();
    for _ in 0..threads {
        let (queue, io, out) = (queue.clone(), io.clone(), out.clone());
        hs.push(std::thread::spawn(move || loop {
            let job = queue.lock().unwrap().pop();
            let Some((r, a, p)) = job else { break };
            let t0 = thread_cpu();
            let res = run_job(r, a, p, o);
            let cpu = thread_cpu() - t0;
            let _g = io.lock().unwrap();
            append(&format!("{}/classes_r{}.txt", out, r), &res.class_lines);
            append(&format!("{}/notes_r{}.txt", out, r), &res.lines);
            append(&format!("{}/r{}.tsv", out, r), &[summary(r, a, p, &res, cpu)]);
        }));
    }
    for h in hs {
        h.join().unwrap();
    }
}

/// Re-reads thrTable from FP.lean and compares it with params::THR_TABLE; checks
/// that the table covers exactly the sizes r+3 <= a <= b, a <= 2r+4, b <= 2r+5,
/// and that the per-b caps used by the B-search grow with b.
pub fn selftest() {
    let path = "../lean/LowDensity/SmallExcess/FP.lean";
    let txt = std::fs::read_to_string(path).expect("run from the folder rsearch/");
    let def = txt.find("def thrTable").expect("thrTable");
    let start = def + txt[def..].find(":= [").expect("table start");
    let body = &txt[start..start + txt[start..].find(']').unwrap()];
    let mut ents = Vec::new();
    for chunk in body.split('(').skip(1) {
        let inner = &chunk[..chunk.find(')').unwrap()];
        let f: Vec<usize> = inner.split(',').map(|x| x.trim().parse().unwrap()).collect();
        ents.push((f[0], f[1], f[2], f[3]));
    }
    assert_eq!(ents.as_slice(), &THR_TABLE[..], "table differs from FP.lean");
    let mut n = 0;
    for r in 0..4 {
        for a in 0..20 {
            for b in 0..20 {
                let inside = r + 3 <= a && a <= b && a <= 2 * r + 4 && b <= 2 * r + 5;
                assert_eq!(inside, thr(r, a, b) > 0, "table domain at {} {} {}", r, a, b);
                n += inside as usize;
            }
        }
        for a in r + 3..=2 * r + 4 {
            for b in a..2 * r + 5 {
                let (x, y) = (BPar::new(r, a, b), BPar::new(r, a, b + 1));
                for j in 0..crate::params::NJ {
                    assert!(x.cap_b.min(x.hi[j]) <= y.cap_b.min(y.hi[j]), "caps not monotone");
                }
            }
        }
    }
    println!("selftest ok: {} table entries equal to FP.lean, domain {} triples", ents.len(), n);
}

/// Debugging aid: the B-search for one given A (comma-separated residues).
pub fn one_a(r: usize, p: usize, aset: &str, o: JobOpts) {
    use crate::bsearch::BSearch;
    use crate::params::{Par, NJ};
    let av: Vec<usize> = aset.split(',').map(|x| x.parse().unwrap()).collect();
    let par = Par::new(r, av.len(), p);
    let mut cnt = vec![0u8; p];
    for &x in &av {
        for &y in &av {
            if x != y {
                cnt[(x + p - y) % p] += 1;
            }
        }
    }
    let mut hist = [0u32; NJ];
    for t in 1..p {
        if cnt[t] > 0 {
            hist[cnt[t] as usize] += 1;
        }
    }
    let nd = (1..p).filter(|&t| cnt[t] > 0).count();
    let k = av.iter().filter(|&&x| !av.contains(&((x + p - 1) % p))).count();
    let mut mask = 0u32;
    for (i, bp) in par.bs.iter().enumerate() {
        let ok = bp.full_ok(&hist, nd, p);
        println!("b={} full_ok={}", bp.b, ok);
        if ok {
            mask |= 1 << i;
        }
    }
    let mut bs = BSearch::new(&par, o.bopts);
    for (i, bp) in par.bs.iter().enumerate() {
        if mask >> i & 1 == 1 {
            bs.st = Default::default();
            bs.search(&av, &cnt, k, 1 << i);
            println!("b={} nodes={} by_size={:?} found={}", bp.b, bs.st.nodes, bs.st.by_size, bs.found.len());
        }
    }
}
