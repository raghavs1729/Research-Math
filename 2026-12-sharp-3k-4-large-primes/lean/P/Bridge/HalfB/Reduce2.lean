import P.Bridge.HalfB.TipsOne
import P.Bridge.HalfB.NoProg

/-!
# Block `HalfB`: `no_halfTurn` without HIGHINTERVAL

Lemma w8b-tips step one is proved at a fixed prime (`tips_one`, TipsOne.lean) for every clean cut with
`k ≥ 16`, `q ≥ 1` and `r ≥ 2`. The finite statements `QoneFinite` (`q = 1`) and `QgeTwoFinite` (`q ≥ 2`)
are applied at an index where these hold, so the sequence statement `HighIntervalStmt` is no longer
needed: step `≥ 2` is HIGHSPARSE (first half), step one is `tips_one`.

* `CleanCut.mono`: a clean cut for `k'` is one for every `k ≤ k'`.
* `noCommonProg2`: no common step `≥ 2` along a clean cut (from `HighSparseStmt`, as in `noCommonProg`).
* `no_halfTurn_reduced2`: `no_halfTurn` from the first half's two statements and `QuarterTransferStmt`,
  `SeamFinite`, `QoneFinite`, `QgeTwoFinite`.
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity HalfAI

theorem CleanCut.mono {p : ℕ} {K : Config p} {k k' : ℕ} (hkk : k ≤ k') {N : ℤ}
    (h : CleanCut k' K N) : CleanCut k K N := by
  obtain ⟨hN, hkN, hW, hL, hcore, hmid⟩ := h
  have e : (k : ℤ) ≤ k' := by exact_mod_cast hkk
  have k0 : (0 : ℤ) ≤ k := by positivity
  refine ⟨hN, le_trans (mul_le_mul_of_nonneg_right e hN.le) hkN,
    le_trans (mul_le_mul_of_nonneg_right e K.W_pos.le) hW,
    fun i => le_trans (mul_le_mul_of_nonneg_right e (abs_nonneg _)) (hL i), fun i s hs => ?_,
    fun i s h1 h2 => ?_⟩
  · have hb := K.sub i hs
    rw [Finset.mem_Icc] at hb
    rcases hcore i s hs with h | h
    · left
      by_cases hs4 : 4 * s - p ≤ 0
      · have := mul_le_mul_of_nonneg_left hs4 k0
        linarith
      · have := mul_le_mul_of_nonneg_right e (by linarith : (0 : ℤ) ≤ 4 * s - p)
        linarith
    · right
      have := mul_le_mul_of_nonneg_right e (by linarith : (0 : ℤ) ≤ K.L i - s)
      linarith
  · apply hmid i s
    · have hs0 : 0 < s := by
        by_contra hneg; push Not at hneg
        have := mul_le_mul_of_nonneg_left hneg k0
        linarith
      have := mul_le_mul_of_nonneg_right e hs0.le
      linarith
    · have hp4 : 0 ≤ (p : ℤ) - 4 * s := by
        by_contra hneg; push Not at hneg
        have := mul_le_mul_of_nonneg_left hneg.le k0
        linarith
      have := mul_le_mul_of_nonneg_right e hp4
      linarith

/-- No common step `≥ 2` along a clean cut (HIGHSPARSE, first half's statement). -/
theorem noCommonProg2 (hHS : HighSparseStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hQ : QInput F c) (N : ℕ → ℤ) (hcut : ∀ k : ℕ, ∀ᶠ n in Uf, CleanCut k (c n).toConfig (N n))
    (h2 : ∀ᶠ n in Uf, ∃ g ≥ 2, CommonProg (c n).toConfig (N n) g) : False := by
  -- step at least two: HIGHSPARSE
  classical
  let d : ℕ → ℕ := fun n =>
    if hh : ∃ g ≥ 2, CommonProg (c n).toConfig (N n) g then (Classical.choose hh).toNat else 2
  have hd : ∀ᶠ n in Uf, 2 ≤ d n ∧ CommonProg (c n).toConfig (N n) (d n) := by
    filter_upwards [h2] with n hn
    simp only [d, dif_pos hn]
    have hs := Classical.choose_spec hn
    obtain ⟨hg, hcp⟩ := hs
    rw [Int.toNat_of_nonneg (by omega)]
    exact ⟨by omega, hcp⟩
  apply hHS F c hQ.1 ⟨((2 ^ (10 ^ 12) : ℤ) : ℝ), ?_⟩ (fun n => (N n).toNat) d ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hQ.2.1] with n ⟨_, hq⟩
    have h1 : (c n).q ≤ |(c n).q| := le_abs_self _
    have h2 := (Int.cast_le (R := ℝ)).2 (h1.trans hq)
    rw [Int.cast_mul] at h2
    exact h2
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    filter_upwards [hcut k] with n ⟨hN, hkN, _⟩
    have hp : (0 : ℝ) < F.p n := by have := (F.fact n).out.pos; exact_mod_cast this
    have e : ((N n).toNat : ℝ) = (N n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN.le
    rw [e]
    have hkN' : (k : ℝ) * (N n : ℝ) ≤ F.p n := by exact_mod_cast hkN
    have hN' : (0 : ℝ) < N n := by exact_mod_cast hN
    rw [div_lt_iff₀ hε] at hk
    have a1 := mul_lt_mul_of_pos_right hk hN'
    have a2 := mul_le_mul_of_nonneg_left hkN' hε.le
    ring_nf at a1 a2 ⊢
    linarith
  · intro M
    obtain ⟨k, hk⟩ := exists_nat_gt M
    filter_upwards [hcut k] with n ⟨hN, _, hW, _⟩
    rw [LiftCfg.W_toConfig] at hW
    have hW0 : (0 : ℝ) < (c n).W := by
      have := (c n).toConfig.W_pos; rw [LiftCfg.W_toConfig] at this; exact_mod_cast this
    have : ((N n).toNat : ℝ) = (N n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN.le
    rw [this]
    have hW' : (k : ℝ) * (c n).W ≤ N n := by exact_mod_cast hW
    have a1 := mul_le_mul_of_nonneg_right hk.le hW0.le
    linarith
  · filter_upwards [hd] with n hn using hn.1
  · filter_upwards [hd, hcut 1] with n ⟨_, hcp⟩ ⟨hN, _⟩ i v hv
    rw [Int.toNat_of_nonneg hN.le] at hv
    simp only [LiftCfg.defic, mem_filter, mem_image] at hv
    obtain ⟨⟨s, hs, rfl⟩, h0, hle⟩ := hv
    have : (c n).L i - s ∈ (c n).toConfig.H (N n) i := by
      simp only [Config.H, Config.dfc, LiftCfg.toConfig, mem_filter, mem_image]
      exact ⟨⟨s, hs, rfl⟩, hle⟩
    exact ((hcp i _).1 this).2.1
  · intro ε hε
    filter_upwards [hcut 8] with n hc
    have hN := hc.1
    rw [Int.toNat_of_nonneg hN.le]
    have hW0 : (0 : ℝ) < (c n).W := by
      have := (c n).toConfig.W_pos; rw [LiftCfg.W_toConfig] at this; exact_mod_cast this
    have : ∀ i, ((c n).defic i (N n / 2 + 1) (N n)).card = 0 := fun i => by
      rw [annulus_empty (c n) 8 le_rfl (N n) hc i, card_empty]
    simp only [this, Finset.sum_const_zero, Nat.cast_zero]
    positivity

theorem eventually_noProg2 (hHS : HighSparseStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hQ : QInput F c) (N : ℕ → ℤ) (hcut : ∀ k : ℕ, ∀ᶠ n in Uf, CleanCut k (c n).toConfig (N n)) :
    ∀ᶠ n in Uf, ¬ ∃ g ≥ 2, CommonProg (c n).toConfig (N n) g := by
  rcases Ultrafilter.em (f := hyperfilter ℕ) (fun n => ∃ g ≥ 2, CommonProg (c n).toConfig (N n) g)
    with h' | h'
  · exact absurd h' (fun h => noCommonProg2 hHS F c hQ N hcut h)
  · exact h'

/-- At one index: from "no step `≥ 2`" to "no step `≥ 1`", by `tips_one`. -/
theorem noProg_of [PlanHyps] {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 2 ≤ trioR A B C) (c : LiftCfg p) (hl : c.IsLiftOf (side A B C)) {k : ℕ} (hk : 16 ≤ k)
    {N : ℤ} (hcut : CleanCut k c.toConfig N) (hq1 : 1 ≤ c.q)
    (h2 : ¬ ∃ g ≥ 2, CommonProg c.toConfig N g) : ∀ g ≥ 1, ¬ CommonProg c.toConfig N g := by
  intro g hg hcp
  rcases eq_or_lt_of_le hg with e | e
  · subst e; exact tips_one h hr c hl hk hcut hq1 hcp
  · exact h2 ⟨g, e, hcp⟩

theorem qoneStmt_of_finite2 [PlanHyps] (h : QoneFinite) (hHS : HighSparseStmt) : QoneStmt := by
  rintro F c hQ ⟨N, hcut, hlow⟩ h1
  obtain ⟨k, r₀, h⟩ := h
  have hnot := eventually_noProg2 hHS F c hQ N hcut
  obtain ⟨n, ⟨⟨⟨hc, hlo⟩, hnc⟩, hq⟩, hl, hr⟩ :=
    exists_index F c hQ (max (r₀ : ℤ) 2) _ ((((hcut (max k 16)).and hlow).and hnot).and h1)
  have := F.fact n
  exact h _ _ _ _ _ (N n) (F.extremal n) hl (le_trans (le_max_left _ _) hr)
    (CleanCut.mono (le_max_left _ _) hc) hlo
    (noProg_of (F.extremal n) (le_trans (le_max_right _ _) hr) _ hl (le_max_right _ _) hc
      (by rw [hq]) hnc) hq

theorem qgeTwoStmt_of_finite2 [PlanHyps] (h : QgeTwoFinite) (hHS : HighSparseStmt) : QgeTwoStmt := by
  rintro F c hQ ⟨N, hcut, hlow⟩ h2
  obtain ⟨k, r₀, h⟩ := h
  have hnot := eventually_noProg2 hHS F c hQ N hcut
  obtain ⟨n, ⟨⟨⟨hc, hlo⟩, hnc⟩, hq⟩, hl, hr⟩ :=
    exists_index F c hQ (max (r₀ : ℤ) 2) _ ((((hcut (max k 16)).and hlow).and hnot).and h2)
  have := F.fact n
  exact h _ _ _ _ _ (N n) (F.extremal n) hl (le_trans (le_max_left _ _) hr)
    (CleanCut.mono (le_max_left _ _) hc) hlo
    (noProg_of (F.extremal n) (le_trans (le_max_right _ _) hr) _ hl (le_max_right _ _) hc
      (by omega) hnc) hq

/-- **2.0, reduction without HIGHINTERVAL.** `no_halfTurn` from the first half's `LimitFormsStmt` and
`HighSparseStmt`, and this half's `QuarterTransferStmt`, `SeamFinite`, `QoneFinite`, `QgeTwoFinite`. -/
theorem no_halfTurn_reduced2 [PlanHyps] (hA : LimitFormsStmt) (hHS : HighSparseStmt)
    (hQT : QuarterTransferStmt) (hS : SeamFinite) (hQ1 : QoneFinite) (hQ2 : QgeTwoFinite)
    (F : FailSeq) : ¬ HalfTurn F :=
  no_halfTurn' hA hQT (seamStmt_of_finite hS) (qoneStmt_of_finite2 hQ1 hHS)
    (qgeTwoStmt_of_finite2 hQ2 hHS) F

end BridgePlan.HalfB
