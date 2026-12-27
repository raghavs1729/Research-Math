import P.Bridge.Finite.Th7
import P.Bridge.Finite.SH7
import P.Bridge.Finite.TC22
import P.Bridge.Finite.TC16

/-!
# THRESHOLD: the identical-lift case (w4.tex `lem:thconf` and the threshold lemmas)

`identHyp_proof`: a rigid normalized lift `A = B ⊆ [0, m]` of loss `e ≥ 2` of two sets of size
`a = r + e + 2` is impossible. `lem:thconf`: `0, m ∈ A`, `gcd A = 1`, `|2A| ≤ 3a − 2`
(`SE.T_le`), additive functions on `A` are affine (rigidity), `2m ≥ p + e − 1 ≥ 4a − 3`
(`SE.e_le`), so `m ≥ 2a − 1`. For `m ≥ 2a`, `intCons_of` (Lemmas `thperiodic`, `thcrit`, `th2u`,
`th2uend`, `thlast`) gives `m = 2a` and a direction `d ≤ m` with at most three integer runs, so `X`
has at most three runs in direction `d` (`runs_image_le`), against four runs. For `m = 2a − 1`,
`lem:thshort` (`short_false`), whose loss input is the exact pair count (`loss_eq_pairs`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

/-- **The loss counts the colliding pairs exactly** (for `T ⊆ [0, 2p)`). -/
theorem loss_eq_pairs (T : Finset ℤ) (p : ℤ) (hp : 0 < p) (hT : ∀ t ∈ T, 0 ≤ t ∧ t < 2 * p) :
    (T.card : ℤ) = (T.image (· % p)).card + (T.filter (fun t => p ≤ t ∧ t - p ∈ T)).card := by
  have h1 := loss_le_pairs T p hp hT
  set F := T.filter (fun t => p ≤ t ∧ t - p ∈ T) with hF
  have himg : T.image (· % p) ⊆ (T \ F).image (· % p) := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
    by_cases htF : t ∈ F
    · obtain ⟨-, hpt, htp⟩ := mem_filter.1 htF
      have htb := hT t ht
      refine mem_image.2 ⟨t - p, mem_sdiff.2 ⟨htp, fun h' => ?_⟩, ?_⟩
      · have := (mem_filter.1 h').2.1; omega
      · rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ (dvd_refl p)]
    · exact mem_image.2 ⟨t, mem_sdiff.2 ⟨ht, htF⟩, rfl⟩
  have h2 := card_le_card himg
  have h3 := card_image_le (s := T \ F) (f := (· % p))
  have h4 : (T \ F).card + F.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

set_option maxHeartbeats 3200000 in
/-- **The identical-lift case of THRESHOLD.** -/
theorem identHyp_proof (hK : KneserRes) (hKem : KempermanHyp) (hAP : IntegerAP) (hGry : Gry41Hyp)
    (hF : FourRunsHyp p) : IdentHyp p := by
  intro X Y Z h hr A m e se hRig he2 hXc
  have hcA : (A.card : ℤ) = X.card := by rw [se.cA]
  have hcY : (Y.card : ℤ) = X.card := by rw [← se.cB, se.cA]
  have hT := se.T_le
  have hel := se.e_le (by omega)
  have hp := se.hp
  have hZX := se.hZX
  have hpo := se.p_odd
  set a : ℤ := (X.card : ℤ) with ha
  have ha14 : 14 ≤ a := by omega
  have hm0 : 0 < m := by
    have hsub : A ⊆ Icc 0 m := fun x hx => mem_Icc.2 (se.bA x hx)
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  have hm2 : 2 * a - 1 ≤ m := by omega
  have hgcd : A.gcd id = 1 := by have := se.hgcd; rwa [union_self] at this
  have hA2 : ((A + A).card : ℤ) ≤ 3 * a - 2 := by omega
  have hFa : ∀ f : ℤ → ℚ, (∀ x ∈ A, ∀ y ∈ A, ∀ x' ∈ A, ∀ y' ∈ A, x + y = x' + y' →
      f x + f y = f x' + f y') → ∃ c μ : ℚ, ∀ x ∈ A, f x = c * x + μ := by
    intro f hf
    obtain ⟨c, ν, μ, h1, -⟩ := hRig f f (fun x hx x' hx' y hy y' hy' e =>
      hf x hx y hy x' hx' y' hy' e)
    exact ⟨c, ν, h1⟩
  -- runs of `A` from four runs of `X`
  have hruns : ∀ d : ℤ, 1 ≤ d → d < p → 4 ≤ zruns A d := by
    intro d h1 h2
    have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hdvd; have := Int.le_of_dvd (by omega) hdvd; omega
    have h4 := (hF X Y Z h (d : ZMod p) hd0).1
    have hle := runs_image_le (p := p) A d
    rw [se.hA.1] at hle
    omega
  rcases lt_or_eq_of_le hm2 with hlt | heq
  · -- `m ≥ 2a`: the integer consequence
    have hint := intCons_of hK hKem hAP (th2u_of hK hKem hGry (th2uend_proof hK hKem)) A m
      (by have : (14 : ℤ) ≤ A.card := by omega
          exact_mod_cast this) se.bA se.h0A se.hlA hgcd (by rw [hcA]; exact hA2) hFa
    obtain ⟨hm2a, hrun⟩ := hint
    rw [hcA] at hm2a hrun
    have hm' : m = 2 * a := by omega
    obtain ⟨d, hd1, hd3⟩ := hrun hm'
    by_cases hdm : d ≤ m
    · have := hruns d hd1 (by omega)
      omega
    · -- `d > m`: every point of `A` starts a run
      have : zruns A d = A.card := by
        unfold zruns
        rw [filter_true_of_mem]
        intro x hx hxd
        have := se.bA x hx; have := se.bA (x - d) hxd
        omega
      omega
  · -- `m = 2a − 1`: `lem:thshort`
    have htc : W.TC m a A := ⟨ha14, se.bA, se.h0A, se.hlA, hcA, hgcd, hA2, hFa, by omega⟩
    have hpp : (0 : ℤ) < p := by omega
    have hcoll := loss_eq_pairs (A + A) p hpp (fun t ht => by
      have := se.T_bd ht; constructor <;> omega)
    have hcm := se.card_mod
    have hloss := se.hloss
    exact short_false hK htc heq.symm hpo (by omega) (by omega) he2 (by omega)
      (fun d h1 h2 => hruns d h1 (by omega))

end BridgePlan.Finite
