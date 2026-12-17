# Lean for Theorem S2 (the bands 16 ≤ R ≤ 2999) and the every-prime assembly

Python 3 (`fractions`, numpy, scipy), reusing `../../cover/leangen` (the Theorem E cell generators) and
`../../cover/qp` (exact QP certificates). The Python checks are planning aids only. Every fact is proved again in
Lean, by `ring`/`positivity`/`linarith` and by the kernel-checked Bernstein verifier `BernZ.lean`
(`decide +kernel`, no `native_decide`).

1. `python3 select_records.py` writes `records.json`. It holds the ok records of `../bands/*.jsonl`, deduplicated,
   minus the ones that coverage does not need. All 185 are needed.
2. `python3 gen_band.py records.json <dir> [k ...]` writes `<dir>/B{k}.lean`, which proves `band{k}_false`
   through `Extremal.cellband_false` (`CellBand.lean`), with d0 = 1/R1 and da = 1/R2. A file takes 10–30 s to
   generate. Differences from the Theorem E cells:
   - Physical facts: α, β ≥ da; the cuts σ ≥ μ′ − α and σ ≥ λ′ − β; extra corners μ′ = σ + α and λ′ = σ + β;
     Smax = l2 + m2 + 1 − 3da.
   - Fourier boundary facts: they use ρ = 1 − 3da.
   - Objective facts: they hold on δ ∈ [da, d0].
   - Inner facts: the AM-GM parameter κ is chosen by a float search, and each piece is then certified exactly.
3. `python3 build_bands.py <logdir> MAXJ MINFREE GAP k ...` runs `lake build LowDensity.LargePrime.Bands.B{k}`.
   - At most MAXJ builds run at once. A new one starts only while MemAvailable ≥ MINFREE GB, and at least GAP seconds after the previous start.
   - A file takes 4–5 minutes and peaks at about 7 GB RSS. About 4 GB of that is shared, mapped `.olean` pages, so 3 builds
     at once fit in 15 GB (`3 5.5 90`).
4. `python3 gen_assembly.py records.json <out.lean>` writes `LargePrime/EveryPrime.lean`:
   - `Extremal.bands_I{j}`: one per R-interval between consecutive band endpoints (21 of them). Each is a
     decision tree of case splits on |A| ≤ xR and |B| ≤ yR at cell breakpoints. Each leaf either misses
     Ω = {1 ≤ λ ≤ μ ≤ min(2λ, 3)} (`linarith`) or lies in an active record's cell (`band{k}_false`). The leaf
     test is exact: every vertex of the closed polygon rectangle ∩ Ω is in the cell.
   - `Extremal.bands_false`: 13 ≤ r ≤ 2996.
   - `trio_EP63_of_small` and `conjecture12_EP63_of_small`: the every-prime theorem at 63/4, with the case
     r ≤ 12 (R ≤ 15) as a hypothesis.
