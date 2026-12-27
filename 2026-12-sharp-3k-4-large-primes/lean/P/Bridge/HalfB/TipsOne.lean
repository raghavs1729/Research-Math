import P.Bridge.HalfB.TipsIdent

/-!
# Block `HalfB`: **Lemma w8b-tips, step one**, at a fixed prime

On a lift of an extremal failure with `r ≥ 2`, a clean cut `CleanCut k` (`k ≥ 16`) and a positive lift
`q ≥ 1`, the three high-deficit sets are not all initial intervals `[0, h_X − 1]` (`CommonProg … 1`).
Paper w8b-s4.tex, proof of Lemma w8b-tips after "So we may assume `g = 1`": all long (`tips_allLong`,
with `d_ge` from a contact), or some short (`short_side`, casework `Ar.casework`, identification
`good_eq`, then `ident_false`). Inputs through statements only: B2 `rigid_rational` (contact), B1
`diam_pair` (`D_X ≥ 0`); admissibility of the extremal failure.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Config

variable {p : ℕ} [Fact p.Prime]

theorem sumD_odd (K : Config p) (hp2 : 3 ≤ p) : (K.D 0 + K.D 1 + K.D 2) % 2 = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with h | ⟨t, ht⟩
  · omega
  · simp only [D, j3, k3, Fin.isValue, Fin.reduceAdd]
    have : (p : ℤ) = 2 * t + 1 := by exact_mod_cast ht
    omega

theorem sideOK_of {K : Config p} {n : ℤ} (hc : K.CutHyp n) (hp : CommonProg K n 1) (i : Fin 3) :
    SideOK K.q (K.D i) (K.h n (j3 i) + K.h n (k3 i) - 1) (K.sg (j3 i) + K.sg (k3 i)) (K.Pp n i) := by
  rcases lt_or_gt_of_ne (D_ne_q hc.n_nn i) with h | h
  · exact Or.inl ⟨h, short_side hc hp i h⟩
  · right; have := m_ge_of_prog hc hp i h; simp only [m] at this; omega

theorem goodRow_of {K : Config p} {n : ℤ} {i : Fin 3}
    (g : Good K.q (K.D i) (K.h n (j3 i) + K.h n (k3 i) - 1) (K.sg (j3 i) + K.sg (k3 i)) (K.Pp n i)
      (K.beta n i)) : GoodRow K n i :=
  ⟨g.1, g.2.1, g.2.2.2.1, g.2.2.2.2⟩

/-- **Lemma w8b-tips, step one.** -/
theorem tips_one [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 2 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {k : ℕ} (hk : 16 ≤ k) {N : ℤ}
    (hcut : CleanCut k c.toConfig N) (hq1 : 1 ≤ c.q) (hp : CommonProg c.toConfig N 1) : False := by
  set K := c.toConfig with hK
  have hf := cutFacts hk hcut
  have hqN := clean_q hk hcut
  have hqa : |c.q| = c.q := abs_of_nonneg (by omega)
  have hc : K.CutHyp N := cutHyp_of_facts c hf (D_nonneg h c hl) (by omega)
    (by have : K.q = c.q := rfl; rw [this, hqa] at hqN; exact hqN)
  have he : ∀ l, 0 ≤ K.e l := e_nonneg h c hl
  have hq1' : 1 ≤ K.q := hq1
  by_cases hall : ∀ i, K.q < K.D i
  · apply tips_allLong hc hq1' hp hall _ he
    intro i
    have mY := m_ge_of_prog hc hp (j3 i) (hall _)
    have mZ := m_ge_of_prog hc hp (k3 i) (hall _)
    rw [j3_k3, k3_j3] at mY
    rw [j3_k3', k3_k3] at mZ
    simp only [m] at mY mZ
    have hY : K.q + K.h N i + K.h N (k3 i) - 1 ≤ K.D (j3 i) := by omega
    have hZ : K.q + K.h N i + K.h N (j3 i) - 1 ≤ K.D (k3 i) := by omega
    exact d_ge c hf hp i (contact h (by omega) c hl hf (j3 i) (k3 i) (by fin_cases i <;> decide))
      hY hZ
  push Not at hall
  obtain ⟨i0, hi0⟩ := hall
  have hp3 : 3 ≤ p := by have := hf.Np; have := hf.N_pos; omega
  have hshort : K.D 0 < K.q ∨ K.D 1 < K.q ∨ K.D 2 < K.q := by
    have := D_ne_q (K := K) hc.n_nn i0
    fin_cases i0 <;> simp at hi0 this ⊢ <;> omega
  have hAr : Ar K.q (K.h N 0) (K.h N 1) (K.h N 2) (K.D 0) (K.D 1) (K.D 2) (K.sg 0) (K.sg 1) (K.sg 2)
      (K.Pp N 0) (K.Pp N 1) (K.Pp N 2) (K.beta N 0) (K.beta N 1) (K.beta N 2) := by
    have hb : ∀ l, 0 ≤ K.beta N l := fun l => by
      have := d_nonneg (K := K) N (j3 l); have := d_nonneg (K := K) N (k3 l); have := he l
      simp only [beta]; omega
    have d0 := D_identity hc 0; have d1 := D_identity hc 1; have d2 := D_identity hc 2
    simp only [U, Ap, j3, k3, Fin.isValue, Fin.reduceAdd] at d0 d1 d2
    exact
      { hq := hq1'
        hX1 := one_le_h hc.n_nn 0
        hY1 := one_le_h hc.n_nn 1
        hZ1 := one_le_h hc.n_nn 2
        sX0 := sg_nonneg hc 0
        sY0 := sg_nonneg hc 1
        sZ0 := sg_nonneg hc 2
        sXq := sg_le hc 0
        sYq := sg_le hc 1
        sZq := sg_le hc 2
        PX0 := Pp_nonneg N 0
        PY0 := Pp_nonneg N 1
        PZ0 := Pp_nonneg N 2
        bX0 := hb 0
        bY0 := hb 1
        bZ0 := hb 2
        DX0 := hc.D_nn 0
        DY0 := hc.D_nn 1
        DZ0 := hc.D_nn 2
        eX := by linarith
        eY := by linarith
        eZ := by linarith
        odd := sumD_odd K hp3
        cX := sideOK_of hc hp 0
        cY := sideOK_of hc hp 1
        cZ := sideOK_of hc hp 2 }
  -- the identification
  have finish : ∀ i : Fin 3, K.h N i = K.h N (j3 i) →
      Good K.q (K.D i) (K.h N (j3 i) + K.h N (k3 i) - 1) (K.sg (j3 i) + K.sg (k3 i)) (K.Pp N i)
        (K.beta N i) →
      Good K.q (K.D (j3 i)) (K.h N (j3 (j3 i)) + K.h N (k3 (j3 i)) - 1)
        (K.sg (j3 (j3 i)) + K.sg (k3 (j3 i))) (K.Pp N (j3 i)) (K.beta N (j3 i)) → False := by
    intro i hh gX gY
    have heq := good_eq hc hp i (goodRow_of gX) (goodRow_of gY) hh gX.2.2.1 gY.2.2.1 he
    have he0 : K.e i = 0 := by
      have b0 := gX.2.2.1
      have := d_nonneg (K := K) N (j3 i); have := d_nonneg (K := K) N (k3 i); have := he i
      simp only [beta] at b0; omega
    apply ident_false h hr c hl (i := i) (j := j3 i) (by fin_cases i <;> decide) heq
    left
    rw [trioR_lift c hl]
    have : K.x i = K.r + 3 := by simp only [e] at he0; omega
    exact this
  rcases hAr.casework hshort with ⟨hh, g0, g1⟩ | ⟨hh, g1, g2⟩ | ⟨hh, g2, g0⟩
  · exact finish 0 hh g0 g1
  · exact finish 1 hh g1 g2
  · exact finish 2 hh g2 g0

end BridgePlan.HalfB
