import P.Bridge.Finite.Th1
import P.Bridge.Finite.MG4
import P.Bridge.Finite.SpEq
import P.Bridge.Finite.SpUneq

/-!
# THRESHOLD: `thm:minimum`(a), unequal diameters (`d = 0`)

For a normalized lift of loss `e ≥ 2` with `l < m`, rigid (no heights), `|A| ≤ r + e + 1`
(`SE.lt_false`: `|A| ≥ r + e + 2` is impossible). Step 1: the WRAP core with `E = r + e`
(`WD.aper`, `WD.per_false`) gives `|D| = m − 1`, `a = r + e + 2`, no extras. Step 2: `m = a + b − 1`,
`l = m − 1`, `c = b`, `p = 2m − e`; so `e` is odd, `e ≥ 3`; the windows put the classes
`0, …, e − 1` and `m − e, …, m − 1` in `D`, so `e ≤ q ≤ m − e − 1`. Steps 3–4 (`MG`): all inner
contradicts `diam_pair`, mixed choices and outer choices on both sides give a critical pair,
outer choices on one side contradict `a ≤ b`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

namespace SE

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {l m e : ℤ}

set_option maxHeartbeats 1600000 in
/-- **`thm:minimum`(a).** -/
theorem lt_false (hK : KneserRes) (hKem : KempermanHyp) (hDP : DiamPairHyp p)
    (h : SE X Y Z A B l m e) (hlt : l < m) (he2 : 2 ≤ e)
    (hR : trioR X Y Z + e + 2 ≤ X.card) (hRig : Rigid A B) : False := by
  have hsz := h.sizes
  have hT := h.T_le
  have hr := h.hr
  have hp := h.hp
  have hel := h.e_le (by omega)
  have hpo := h.p_odd
  have hZY := h.hZY; have hZX := h.hZX
  have hcA : (A.card : ℤ) = X.card := by rw [h.cA]
  have hcB : (B.card : ℤ) = Y.card := by rw [h.cB]
  have hl3 : 3 ≤ l := by
    have hsub : A ⊆ Icc 0 l := fun x hx => mem_Icc.2 (h.bA x hx)
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  have wd : WD m l X.card Y.card (trioR X Y Z + e) A B := by
    refine ⟨by omega, hlt, h.bA, h.bB, h.h0A, h.hlA, h.h0B, h.hmB, hcA, hcB, by omega, by omega,
      by omega, by omega, by omega, gen_of_gcd h.hgcd, fun k hk hH => ?_⟩
    exact lemmaNoHeight m B A k (by omega) h.h0B h.hmB hk (rigid_swap hRig) (hasHeightMod_swapQ hH)
  by_cases hap : Aper m (resid (A + B) m)
  swap
  · exact wd.per_false hK (quotLemma_proof hK) hap
  obtain ⟨hD, haE, hβ⟩ := wd.aper hK hKem (quotLemma_proof hK) hap
  have hcnt := wd.count
  have hmE := wd.hmE
  rw [hβ] at hcnt
  have hmab : m = X.card + Y.card - 1 := by omega
  have hl : l = m - 1 := by omega
  have hpm : (p : ℤ) = 2 * m - e := by omega
  have hcb : (Z.card : ℤ) = Y.card := by omega
  have heo : e % 2 = 1 := by omega
  have heq : e = (m - 1) + m - p + 1 := by omega
  have h2p : (m - 1) + m < 2 * p := by omega
  subst hl
  have mg : MG X Y Z A B m X.card (trioR X Y Z + e) :=
    ⟨wd, h.ext, fun x hx => by rw [← h.hA.1]; exact mem_image_of_mem _ hx, h.hB, by omega, hmab,
      hD, haE, hβ, fun t ht0 ht1 htT => h.hole_not heq h2p ht0 (by omega) htT⟩
  obtain ⟨q, hq0, hqm, hqD, hDall⟩ := wd.missing hD
  -- the windows
  have hwin : ∀ u, (p : ℤ) ≤ u → u ≤ 2 * m - 1 → u ∈ A + B ∧ u - p ∈ A + B := fun u h1 h2 =>
    h.windows heq h2p h1 (by omega)
  have hqe : e ≤ q := by
    by_contra hc
    apply hqD
    have := (hwin (q + p) (by omega) (by omega)).2
    rw [show q + p - p = q by ring] at this
    exact mem_resid.2 ⟨q, this, Int.emod_eq_of_lt hq0 hqm⟩
  have hqe' : q + e + 1 ≤ m := by
    by_contra hc
    apply hqD
    have := (hwin (q + m) (by omega) (by omega)).1
    exact mem_resid.2 ⟨q + m, this, by rw [Int.add_emod_right, Int.emod_eq_of_lt hq0 hqm]⟩
  by_cases hall_in : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∈ A + B
  · exact mg.inner_false0 hDP (fun x hx => by rw [← h.hA.1] at hx; exact mem_image.1 hx)
      (k := e) hpm hqe (by omega) hq0 hqm hqD hDall hall_in
  by_cases hall_out : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∉ A + B
  · by_cases hlo : ∃ y1 ∈ resid B m, 1 ≤ y1 ∧ y1 < q
    · by_cases hhi : ∃ y2 ∈ resid B m, q < y2
      · obtain ⟨y1, hy1, hy11, hy1q⟩ := hlo
        obtain ⟨y2, hy2, hy2q⟩ := hhi
        exact mg.outer_split_false hK hKem hq0 hqm hqD hDall hall_out hy1 hy11 hy1q hy2 hy2q
      · push Not at hhi
        refine mg.onesided_false (by omega) hq0 hqm hqD (by omega) (by omega) hall_out
          (Or.inl fun y hy => ?_)
        rcases lt_or_eq_of_le (hhi y hy) with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ mg.Q_sub_D hy) hqD
    · push Not at hlo
      refine mg.onesided_false (by omega) hq0 hqm hqD (by omega) (by omega) hall_out
        (Or.inr fun y hy hy0 => ?_)
      have hyb := resid_bd mg.mpos hy
      have := hlo y hy (by omega)
      rcases lt_or_eq_of_le this with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ mg.Q_sub_D hy) hqD
  push Not at hall_in hall_out
  obtain ⟨y1, hy1, h1, hy1o⟩ := hall_in
  obtain ⟨y2, hy2, h2, hy2i⟩ := hall_out
  exact mg.mixed_false hK hKem (quotLemma_proof hK) hq0 hqm hqD hDall ⟨y1, hy1, h1, hy1o⟩
    ⟨y2, hy2, h2, hy2i⟩

end SE

end BridgePlan.Finite
