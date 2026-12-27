import P.Bridge.HalfB.Endgame

/-!
# Block `HalfB`: no common-step progression tips (HIGHINTERVAL + HIGHSPARSE)

`NoCommonProgStmt` from HIGHINTERVAL (step one; this half, `HighIntervalStmt`) and the first half's
`HighSparseStmt` (step `≥ 2`). On a clean cut the annulus `(N/2, N]` holds no upper deficit at all, so
HIGHSPARSE's sparse-annulus hypothesis holds trivially.
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity HalfAI

/-- **HIGHINTERVAL** (HIGHINTERVAL l.7–9; this half): along a clean cut, the high-deficit sets
are not all initial intervals (common step one). -/
def HighIntervalStmt : Prop :=
  ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), QInput F c → ∀ N : ℕ → ℤ,
    (∀ k : ℕ, ∀ᶠ n in Uf, CleanCut k (c n).toConfig (N n)) →
    ¬ ∀ᶠ n in Uf, CommonProg (c n).toConfig (N n) 1

theorem LiftCfg.W_toConfig {p : ℕ} (c : LiftCfg p) : c.toConfig.W = c.W := by
  simp only [Config.W, LiftCfg.W, Config.E, LiftCfg.E, Config.x, LiftCfg.sz, Config.r, LiftCfg.r,
    LiftCfg.toConfig]
  congr 3 <;> ring_nf

theorem Config.W_pos {p : ℕ} (K : Config p) : 0 < K.W := by
  unfold Config.W; positivity

/-- On a clean cut with `k ≥ 8` no upper deficit lies in `(N/2, N]`. -/
theorem annulus_empty {p : ℕ} (c : LiftCfg p) (k : ℕ) (hk : 8 ≤ k) (N : ℤ)
    (h : CleanCut k c.toConfig N) (i : Fin 3) : c.defic i (N / 2 + 1) N = ∅ := by
  obtain ⟨hN, hkN, -, hL, hcore, -⟩ := h
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [LiftCfg.defic, mem_filter, mem_image] at hv
  obtain ⟨⟨s, hs, rfl⟩, h1, h2⟩ := hv
  have hLi := hL i
  rcases hcore i s hs with hc | hc
  · simp only [LiftCfg.toConfig] at hc hLi
    have hk' : (8 : ℤ) ≤ k := by exact_mod_cast hk
    have hab : (p : ℤ) - 2 * c.L i ≤ |2 * c.L i - p| := by rw [abs_sub_comm]; exact le_abs_self _
    have h3 : (k : ℤ) * (p - 2 * c.L i) ≤ N :=
      le_trans (mul_le_mul_of_nonneg_left hab (by positivity)) hLi
    have h4 : (k : ℤ) * (k * N) ≤ k * p := mul_le_mul_of_nonneg_left hkN (by positivity)
    have h5 : (k : ℤ) * (c.L i - s) ≤ k * N := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 : (k : ℤ) * k * N ≤ 3 * N + 4 * k * N := by
      ring_nf at h3 h4 h5 hc ⊢; linarith
    have h7 : (k : ℤ) * k ≤ 3 + 4 * k := by
      by_contra hcon; push Not at hcon
      have : (3 + 4 * (k : ℤ)) * N < k * k * N := mul_lt_mul_of_pos_right hcon hN
      ring_nf at this h6; linarith
    have h8 : 8 * (k : ℤ) ≤ k * k := mul_le_mul_of_nonneg_right hk' (by positivity)
    linarith
  · simp only [LiftCfg.toConfig] at hc
    have hk' : (8 : ℤ) ≤ k := by exact_mod_cast hk
    have h8 : 8 * (c.L i - s) ≤ k * (c.L i - s) :=
      mul_le_mul_of_nonneg_right hk' (by omega)
    omega

theorem noCommonProg (hHI : HighIntervalStmt) (hHS : HighSparseStmt) : NoCommonProgStmt := by
  intro F c hQ N hcut hprog
  have hsplit : ∀ᶠ n in Uf, CommonProg (c n).toConfig (N n) 1 ∨
      ∃ g ≥ 2, CommonProg (c n).toConfig (N n) g := by
    filter_upwards [hprog] with n ⟨g, hg, hcp⟩
    rcases eq_or_lt_of_le hg with h | h
    · exact Or.inl (h ▸ hcp)
    · exact Or.inr ⟨g, h, hcp⟩
  rcases Ultrafilter.eventually_or.1 hsplit with h1 | h2
  · exact hHI F c hQ N hcut h1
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

/-- **2.0, final reduction.** `no_halfTurn` from the first half's `LimitFormsStmt` and `HighSparseStmt`,
and the statements of this half: QUARTERTRANSFER, HIGHINTERVAL, and the finite SEAM, QONE and `q ≥ 2`
endgame. -/
theorem no_halfTurn_reduced [PlanHyps] (hA : LimitFormsStmt) (hHS : HighSparseStmt)
    (hQT : QuarterTransferStmt) (hHI : HighIntervalStmt)
    (hS : SeamFinite) (hQ1 : QoneFinite) (hQ2 : QgeTwoFinite) (F : FailSeq) : ¬ HalfTurn F :=
  no_halfTurn_of_finite hA hQT (noCommonProg hHI hHS) hS hQ1 hQ2 F

end BridgePlan.HalfB
