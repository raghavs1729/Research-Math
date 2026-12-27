import P.Bridge.Finite.TC13

/-!
# THRESHOLD, `lem:th2u`, case (c) with `S` aperiodic: tools (w4.tex l.1597–1609)

`TC.star2`: the step (∗) when the fibres off `κ` have at least `h − 1` points and `h ≥ 4` (two fibres
then have `2h − 3 > h` integer sums). `Th2uEndHyp`: the configuration of `lem:th2uend` (stated here,
proved later): `α = β ∉ P`, `ᾱ ≠ κ`, `h ∈ {2, 3}`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The configuration of `lem:th2uend`. -/
def Th2uEndHyp : Prop :=
  ∀ (m a k κ α : ℤ) (A : Finset ℤ), TC m a A → ((resid (A + A) m).card : ℤ) = 2 * a - 2 →
    2 * a + 1 ≤ m → Aper m (resid (A + A) m) → 2 ≤ k → k < m → k ∣ m → (m / k = 2 ∨ m / k = 3) →
    κ ∈ resid A k → 0 ≤ α → α < m → α ∉ resid A m → α % k ∈ resid A k → α % k ≠ κ →
    (∀ x ∈ insert α (resid A m), x % k ≠ κ → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k →
      x' ∈ insert α (resid A m)) →
    ((resid (resid A k + resid A k) k).card : ℤ) + 1 = 2 * (resid A k).card →
    UniqRep k (resid A k) (resid A k) κ κ →
    ((resid (insert α (resid A m) + insert α (resid A m)) m).card : ℤ) = 2 * a - 1 →
    Aper m (resid (insert α (resid A m) + insert α (resid A m)) m) → False

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

/-- The step (∗) with one possible hole off `κ`, for `h ≥ 4`. -/
theorem star2 (hQL : QuotLemmaHyp) (hβ0 : betaR (A + A) m (resid A m) = 0) {k κ : ℤ}
    (hk2 : 2 ≤ k) (hkm : k < m) (hkd : k ∣ m) (hκ : κ ∈ resid A k) (h4 : 4 ≤ m / k)
    (hfib : ∀ X ∈ resid A k, X ≠ κ → m / k - 1 ≤ (((resid A m).filter (fun x => x % k = X)).card : ℤ))
    (hcr : ((resid (resid A k + resid A k) k).card : ℤ) + 1 = 2 * (resid A k).card)
    (huq : UniqRep k (resid A k) (resid A k) κ κ) : False := by
  have hk0 : 0 < k := by omega
  have hm0 := h.mpos
  have hcl : ∀ X ∈ resid A k, X ≠ κ → ∀ Y ∈ resid A k, Y ≠ κ → (X + Y) % k ∈ resid A k := by
    intro X hX hXκ Y hY hYκ
    by_contra hc
    have b1 := betaOne (A := A) (B := A) hm0 hk0 hkd (Int.emod_nonneg (X + Y) hk0.ne')
      (Int.emod_lt_of_pos _ hk0) hc hc
    rw [union_self, hβ0] at b1
    have f1 := fibreT (A := A) (B := A) (n := m) hkd hX hY
    have := hfib X hX hXκ; have := hfib Y hY hYκ
    omega
  have h0U : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h.h0, by simp⟩
  have hU2 : 2 ≤ (resid A k).card := by
    by_contra hc; push Not at hc
    have hz := le_one_zero h0U (by omega)
    have : k ∣ A.gcd id := Finset.dvd_gcd (fun x hx =>
      Int.dvd_of_emod_eq_zero (hz (x % k) (mem_resid.2 ⟨x, hx, rfl⟩)))
    rw [h.hgcd] at this
    have := Int.le_of_dvd one_pos this; omega
  exact h.noRes hk0 hkd (hQL k (resid A k) (resid A k) hk0 (fun x hx => resid_bd hk0 hx)
    (fun x hx => resid_bd hk0 hx) hU2 (card_pos.2 ⟨0, h0U⟩) h0U (by push_cast; omega)
    (Or.inr (Or.inr ⟨κ, hκ, κ, hκ, huq, hcl⟩)))

end TC

end BridgePlan.Finite
