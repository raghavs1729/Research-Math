import P.Curve.OnePoleK

/-!
# Curve/OnePoleKProof — proofs of two frozen statements of `Curve/OnePoleK`

* **`floorShiftCount : FloorShiftCount`** (w3-norm.tex l.191–194): a bad `k` (the floors `⌊−k n/Q⌋`, `⌊(k_Q − k) n/Q⌋`
  differ) has `jQ < k n ≤ jQ + k_Q n` for some `j < n` (`floorShift_mem_window`), i.e. lies in one of `n` windows
  `(jQ/n, jQ/n + k_Q]` of `k_Q` integers; so at most `n k_Q ≤ (n + 1)(k_Q + 1)` bad `k`.
* `CurveFunctionField.power_coverK` and **`powerCoverK : PowerCoverKStmt`** (l.191–199): the `f_k` with `k` bad at
  some pole of `z` are replaced by `0`; the others satisfy the circle's inequality (`floor_shift_eq`); at most
  `Σ_{n_P<0} (|n_P| + 1)(k_Q + 1) ≤ 2d(k_Q + 1)` were removed (`sum_neg_natAbs`: `Σ_{n_P<0} |n_P| = d`), and more than
  `3Q/4` were nonzero (`count_of_run`); for large `Q` more than `(1 − a')Q` remain, `a' = 3/8 + dε < 1/2`
  (`8dε < 1`), and B4.13 in the curve model (`CurveFunctionField.power_cover`, P/Poly/PowerCover) applies.
-/

open Finset


namespace CirclePlan.Curve

theorem floorShift_mem_window {Q n kQ k : ℕ} (hQ : 0 < Q) (hk : kQ * n < Q) (hkQ : k < Q)
    (hbad : (-((k : ℤ) * n)) / (Q : ℤ) ≠ (((kQ : ℤ) - k) * n) / (Q : ℤ)) :
    ∃ j < n, j * Q < k * n ∧ k * n ≤ j * Q + kQ * n := by
  set A : ℤ := -((k : ℤ) * n) with hA
  set B : ℤ := ((kQ : ℤ) - k) * n with hB
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hAB : A ≤ B := by
    have : (0 : ℤ) ≤ (kQ : ℤ) * n := by positivity
    rw [hA, hB]; nlinarith
  set m : ℤ := B / Q with hm
  have hmB : m * Q ≤ B := Int.ediv_mul_le B hQz.ne'
  have hAm : A < m * Q := by
    by_contra hc
    push Not at hc
    have h1 : m ≤ A / Q := Int.le_ediv_of_mul_le hQz hc
    have h2 : A / Q ≤ m := Int.ediv_le_ediv hQz hAB
    exact hbad (le_antisymm h2 h1)
  have hk' : (kQ : ℤ) * n < Q := by exact_mod_cast hk
  have hkn : (0 : ℤ) ≤ (k : ℤ) * n := by positivity
  have hm0 : m ≤ 0 := by
    by_contra hc
    push Not at hc
    have : (Q : ℤ) ≤ m * Q := by nlinarith
    rw [hB] at hmB
    nlinarith
  have hmn : -(n : ℤ) < m := by
    have hkQz : (k : ℤ) < Q := by exact_mod_cast hkQ
    have hn0 : (0 : ℤ) ≤ n := by positivity
    by_contra hc
    push Not at hc
    have : m * Q ≤ -(n : ℤ) * Q := by nlinarith
    rw [hA] at hAm
    nlinarith
  refine ⟨(-m).toNat, ?_, ?_, ?_⟩
  · omega
  · have e : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have : ((((-m).toNat * Q : ℕ)) : ℤ) < ((k * n : ℕ) : ℤ) := by
      push_cast; rw [e]; rw [hA] at hAm; linarith
    exact_mod_cast this
  · have e : (((-m).toNat : ℕ) : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have : ((k * n : ℕ) : ℤ) ≤ ((((-m).toNat * Q + kQ * n : ℕ)) : ℤ) := by
      push_cast; rw [e]; rw [hB] at hmB; linarith
    exact_mod_cast this

theorem floorShiftCount : FloorShiftCount := by
  intro Q n kQ hQ hk
  classical
  have hsub : floorShiftBad Q n kQ ⊆
      (Finset.range n).biUnion fun j => Finset.Ioc (j * Q / n) (j * Q / n + kQ) := by
    intro k hk'
    obtain ⟨hkQ, hbad⟩ := Finset.mem_filter.1 hk'
    obtain ⟨j, hj, h1, h2⟩ := floorShift_mem_window hQ hk (Finset.mem_range.1 hkQ) hbad
    have hn : 0 < n := by omega
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_Ioc.2 ⟨?_, ?_⟩⟩
    · exact (Nat.div_lt_iff_lt_mul hn).2 h1
    · have : k ≤ (j * Q + kQ * n) / n := (Nat.le_div_iff_mul_le hn).2 h2
      rwa [Nat.add_mul_div_right _ _ hn] at this
  calc (floorShiftBad Q n kQ).card
      ≤ ((Finset.range n).biUnion fun j => Finset.Ioc (j * Q / n) (j * Q / n + kQ)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range n, (Finset.Ioc (j * Q / n) (j * Q / n + kQ)).card := Finset.card_biUnion_le
    _ = n * kQ := by simp
    _ ≤ (n + 1) * (kQ + 1) := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ kQ)

end CirclePlan.Curve



namespace CirclePlan.Poly.CurveFunctionField

variable {F Pt : Type*} [Field F] [Algebra ℂ F] [DecidableEq F] [DecidableEq Pt] (C : CurveFunctionField F Pt)

theorem floor_shift_eq {Q kQ k : ℕ} {n : ℤ} (hn : n < 0)
    (h : (-((k : ℤ) * n.natAbs)) / (Q : ℤ) = (((kQ : ℤ) - k) * n.natAbs) / (Q : ℤ)) :
    ⌊((k : ℝ) - kQ) / Q * n⌋ = ⌊(k : ℝ) / Q * n⌋ := by
  have hn' : (n : ℝ) = -((n.natAbs : ℤ) : ℝ) := by
    have : (n.natAbs : ℤ) = -n := by omega
    rw [this]; push_cast; ring
  have e1 : (k : ℝ) / Q * n = ((-((k : ℤ) * n.natAbs) : ℤ) : ℝ) / (Q : ℝ) := by
    rw [hn']; push_cast; ring
  have e2 : ((k : ℝ) - kQ) / Q * n = (((((kQ : ℤ) - k) * n.natAbs) : ℤ) : ℝ) / (Q : ℝ) := by
    rw [hn']; push_cast; ring
  rw [e1, e2, Int.floor_div_natCast, Int.floor_div_natCast, Int.floor_intCast, Int.floor_intCast, h]

omit [DecidableEq F] [DecidableEq Pt] in
/-- `Σ_{n_P < 0} |n_P| = d` -/
theorem sum_neg_natAbs {z : F} (hz0 : z ≠ 0) :
    ∑ P ∈ (C.divisor z).support.filter (fun P => C.divisor z P < 0), (C.divisor z P).natAbs =
      (C.divisor z).sum fun _ n => n.toNat := by
  classical
  set D := C.divisor z
  have h0 : ∑ P ∈ D.support, D P = 0 := C.sum_divisor_eq_zero hz0 subset_rfl
  have hsplit : ∀ P, D P = ((D P).toNat : ℤ) - ((-D P).toNat : ℤ) := fun P => by omega
  have h1 : ∑ P ∈ D.support, ((D P).toNat : ℤ) = ∑ P ∈ D.support, ((-D P).toNat : ℤ) := by
    have := h0
    rw [Finset.sum_congr rfl fun P _ => hsplit P, Finset.sum_sub_distrib] at this
    linarith
  have h2 : ∑ P ∈ D.support.filter (fun P => D P < 0), (D P).natAbs = ∑ P ∈ D.support, (-D P).toNat := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with h <;> omega
  rw [h2, Finsupp.sum]
  exact_mod_cast h1.symm

/-- **the endpoint fibres at the quarter** in the curve model -/
theorem power_coverK {z : F} (hz : ∀ c : ℂ, z ≠ algebraMap ℂ F c) (Ps : Pt)
    (hPs : 0 < C.divisor (z - 1) Ps) (ε : ℝ) (Cc : ℕ) (hε : 0 < ε)
    (h8 : 8 * (((C.divisor z).sum fun _ n => n.toNat : ℕ) : ℝ) * ε < 1)
    (hfam : ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ ∃ kQ : ℕ, (kQ : ℝ) ≤ ε * Q + Cc ∧ ∃ f : ℕ → F,
      (∀ k < Q, f k ≠ 0 → ∀ P, 0 ≤ C.divisor (f k) P + (if P = Ps then 1 else 0) +
        ⌊(if C.divisor z P < 0 then (k : ℝ) - kQ else k) / Q * C.divisor z P⌋) ∧
      ∃ R : Polynomial ℂ, R ≠ 0 ∧ (∀ k ∈ R.support, k < Q) ∧ (∀ k ∈ R.support, f k ≠ 0) ∧
        ∃ s₀ N : ℕ, (1 - 1 / 4 : ℝ) * Q ≤ N ∧
          ∀ s < N, R.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0) :
    ∃ w : F, IntermediateField.adjoin ℂ {w} = ⊤ ∧
      z = w ^ ((C.divisor z).sum fun _ n => n.toNat) ∧ 0 < C.divisor (w - 1) Ps := by
  classical
  have hz0 : z ≠ 0 := fun h => hz 0 (by simp [h])
  set D := C.divisor z with hD
  set d : ℕ := D.sum fun _ n => n.toNat with hd
  set Sneg := D.support.filter (fun P => D P < 0) with hSneg
  have hsumneg : ∑ P ∈ Sneg, (D P).natAbs = d := C.sum_neg_natAbs hz0
  have hcardneg : Sneg.card ≤ d := by
    rw [← hsumneg, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun P hP => ?_
    have := (Finset.mem_filter.1 hP).2
    omega
  have hle : ∀ P ∈ Sneg, (D P).natAbs ≤ d := fun P hP => by
    rw [← hsumneg]; exact Finset.single_le_sum (f := fun P => (D P).natAbs) (fun _ _ => Nat.zero_le _) hP
  have hdε : (d : ℝ) * ε < 1 / 8 := by linarith
  set a' : ℝ := 3 / 8 + d * ε with ha'def
  have ha' : a' < 1 / 2 := by rw [ha'def]; linarith
  refine C.power_cover hz Ps hPs ha' fun Q₀ => ?_
  -- a large `Q`
  have hη : 0 < 1 / 8 - (d : ℝ) * ε := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * d * (Cc + 1) + 1 + 8 * d * Cc) / (1 / 8 - (d : ℝ) * ε))
  obtain ⟨Q, hQ, hQ0, kQ, hkQ, f, hineq, R, hR, hRQ, hRf, s₀, N, hN, hvan⟩ := hfam (max Q₀ M)
  have hMQ : (M : ℝ) ≤ Q := by exact_mod_cast (le_max_right Q₀ M).trans hQ
  have hQbig : 2 * d * (Cc + 1) + 1 + 8 * d * Cc < (1 / 8 - (d : ℝ) * ε) * Q := by
    have := (div_lt_iff₀ hη).1 hM
    nlinarith
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- `k_Q |n_P| < Q`
  have hkn : ∀ P ∈ Sneg, kQ * (D P).natAbs < Q := by
    intro P hP
    have h1 : ((D P).natAbs : ℝ) ≤ d := by exact_mod_cast hle P hP
    have h2 : (kQ : ℝ) * (D P).natAbs ≤ (ε * Q + Cc) * d := by
      apply mul_le_mul hkQ h1 (Nat.cast_nonneg _); positivity
    have h3 : (ε * Q + Cc) * d < Q := by nlinarith
    exact_mod_cast lt_of_le_of_lt h2 h3
  set Bad := Sneg.biUnion fun P => CirclePlan.Curve.floorShiftBad Q (D P).natAbs kQ with hBad
  have hBadcard : (Bad.card : ℝ) ≤ 2 * d * (kQ + 1) := by
    have h1 : Bad.card ≤ ∑ P ∈ Sneg, ((D P).natAbs + 1) * (kQ + 1) :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun P hP =>
        CirclePlan.Curve.floorShiftCount Q _ kQ hQ0 (hkn P hP))
    have h2 : ∑ P ∈ Sneg, ((D P).natAbs + 1) * (kQ + 1) ≤ 2 * d * (kQ + 1) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hsumneg, Finset.sum_const, smul_eq_mul, mul_one]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h1.trans h2
  refine ⟨Q, (le_max_left Q₀ M).trans hQ, fun k => if k ∈ Bad then 0 else f k, ?_, ?_⟩
  · intro k hk hfk P
    have hkB : k ∉ Bad := fun h => hfk (by simp [h])
    have hfk' : f k ≠ 0 := fun h => hfk (by simp [hkB, h])
    dsimp only
    rw [if_neg hkB]
    have h := hineq k hk hfk' P
    by_cases hP : D P < 0
    · rw [if_pos hP] at h
      have hPS : P ∈ Sneg := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hP.ne, hP⟩
      have hnb : k ∉ CirclePlan.Curve.floorShiftBad Q (D P).natAbs kQ := fun hb =>
        hkB (Finset.mem_biUnion.2 ⟨P, hPS, hb⟩)
      have heq : (-((k : ℤ) * (D P).natAbs)) / (Q : ℤ) = (((kQ : ℤ) - k) * (D P).natAbs) / (Q : ℤ) := by
        by_contra hc
        exact hnb (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hc⟩)
      rw [floor_shift_eq hP heq] at h
      exact h
    · rw [if_neg hP] at h
      exact h
  · have hrun := count_of_run hQ0 f R hR hRQ hRf s₀ N hvan
    have hsub : (range Q).filter (fun k => f k ≠ 0) ⊆
        (range Q).filter (fun k => (if k ∈ Bad then 0 else f k) ≠ 0) ∪ Bad := by
      intro k hk
      by_cases hkB : k ∈ Bad
      · exact Finset.mem_union_right _ hkB
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hk).1, ?_⟩)
        simpa [hkB] using (Finset.mem_filter.1 hk).2
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((range Q).filter (fun k => f k ≠ 0)).card : ℝ) ≤
        (((range Q).filter (fun k => (if k ∈ Bad then 0 else f k) ≠ 0)).card : ℝ) + Bad.card := by
      exact_mod_cast hc
    have hrun' : (N : ℝ) < (((range Q).filter (fun k => f k ≠ 0)).card : ℝ) := by exact_mod_cast hrun
    have hk2 : 2 * (d : ℝ) * (kQ + 1) ≤ 2 * d * (ε * Q + Cc + 1) := by
      have := hkQ; nlinarith
    rw [ha'def]
    nlinarith

end CirclePlan.Poly.CurveFunctionField

namespace CirclePlan.Curve

/-- **`PowerCoverKStmt`, proved** -/
theorem powerCoverK : PowerCoverKStmt := by
  intro F _ _ z hz _ _ _ Ps hPs ε C hε h8 hfam
  have hz' : ∀ c : ℂ, z ≠ algebraMap ℂ F c := fun c h => hz (h ▸ isAlgebraic_algebraMap c)
  exact (curveFunctionField hz).power_coverK hz' Ps hPs ε C hε h8 hfam

end CirclePlan.Curve
