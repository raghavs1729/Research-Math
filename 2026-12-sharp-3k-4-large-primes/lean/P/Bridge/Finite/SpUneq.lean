import P.Bridge.Finite.MC6
import P.Bridge.Finite.SpEq

/-!
# SPLIT, unequal diameters (w4.tex l.1018–1034)

`MC.false`: the missing class is impossible (all inner, all outer, mixed).
`SD.lt_false`: with `l < m` the WRAP core applies (`E = r + 1`; rigidity excludes heights modulo
divisors of `m` through `lemmaNoHeight`); a periodic sum is impossible, an aperiodic one gives the
missing class with `a = R`, `m = a + b − 1`, hence `p = 2m − 1`, `l = m − 1`, `c = b` (the setting of
`lem:wrapchoice`), excluded by `MC.false`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem rigid_swap {A B : Finset ℤ} (h : Rigid A B) : Rigid B A := by
  intro f g hfg
  obtain ⟨c, μ, ν, h1, h2⟩ := h g f (fun x hx x' hx' y hy y' hy' e => by
    have := hfg y hy y' hy' x hx x' hx' (by linarith)
    linarith)
  exact ⟨c, ν, μ, h2, h1⟩

namespace MC

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m : ℤ} (h : MC X Y Z A B m)
include h

/-- **The missing class is impossible.** -/
theorem false_of (hK : KneserRes) (hKem : KempermanHyp) (hN : NoIntIsoHyp p) (hI : IntDiamHyp)
    (hF : FourRunsHyp p) (hDP : DiamPairHyp p) : False := by
  obtain ⟨q, hq0, hqm, hqD, hDall⟩ := h.wd.missing h.hD
  by_cases hall_in : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∈ A + B
  · exact h.inner_false hDP hq0 hqm hqD hDall hall_in
  by_cases hall_out : ∀ y ∈ resid B m, 1 ≤ y → q - y + m ∉ A + B
  · exact h.outer_false hN hI hF hq0 hqm hqD hDall hall_out
  push Not at hall_in hall_out
  obtain ⟨y1, hy1, h1, hy1o⟩ := hall_in
  obtain ⟨y2, hy2, h2, hy2i⟩ := hall_out
  exact h.mixed_false hK hKem (quotLemma_proof hK) hq0 hqm hqD hDall ⟨y1, hy1, h1, hy1o⟩
    ⟨y2, hy2, h2, hy2i⟩

end MC

namespace SD

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {l m : ℤ}

/-- **Unequal diameters are impossible.** -/
theorem lt_false (hK : KneserRes) (hKem : KempermanHyp) (hN : NoIntIsoHyp p) (hI : IntDiamHyp)
    (hF : FourRunsHyp p) (hDP : DiamPairHyp p) (h : SD X Y Z A B l m) (hlt : l < m)
    (hRig : Rigid A B) : False := by
  have hsz := h.sizes
  have hT := h.T_le
  have hm2 := h.two_m
  have hr := h.hr
  have hpl := h.p_le
  have hp := h.hp
  have hcA : (A.card : ℤ) = X.card := by rw [h.cA]
  have hcB : (B.card : ℤ) = Y.card := by rw [h.cB]
  have hl3 : 3 ≤ l := by
    have hsub : A ⊆ Icc 0 l := fun x hx => mem_Icc.2 (h.bA x hx)
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  have wd : WD m l X.card Y.card (trioR X Y Z + 1) A B := by
    refine ⟨by omega, hlt, h.bA, h.bB, h.h0A, h.hlA, h.h0B, h.hmB, hcA, hcB, by omega, by omega,
      by omega, by omega, by omega, gen_of_gcd h.hgcd, fun k hk hH => ?_⟩
    exact lemmaNoHeight m B A k (by omega) h.h0B h.hmB hk (rigid_swap hRig) (hasHeightMod_swapQ hH)
  by_cases hap : Aper m (resid (A + B) m)
  · obtain ⟨hD, haE, hβ⟩ := wd.aper hK hKem (quotLemma_proof hK) hap
    have hcnt := wd.count
    have hmE := wd.hmE
    rw [hβ] at hcnt
    have hmab : m = X.card + Y.card - 1 := by omega
    have hZX := h.hZY
    have hl : l = m - 1 := by omega
    have hpm : (p : ℤ) = 2 * m - 1 := by omega
    have hZc : Z.card = Y.card := by
      have : (Z.card : ℤ) = Y.card := by omega
      exact_mod_cast this
    subst hl
    exact (MC.false_of (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (m := m)
      ⟨wd, h.ext, h.hr, h.hA, h.hB, hpm, hZc, hD, by omega, hβ⟩) hK hKem hN hI hF hDP
  · exact wd.per_false hK (quotLemma_proof hK) hap

end SD

end BridgePlan.Finite
