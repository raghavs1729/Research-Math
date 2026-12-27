import P.Bridge.Finite.TC18

/-!
# THRESHOLD, `lem:th2uend`: the case `|2K| = k`, closure and easy cases

`TC.end_close`: with `h = 3`, two fibres of `P` off `κ` add into `K` unless both lie over `ᾱ`.
`TC.end_QL`: if moreover `2ᾱ ∈ K`, the quotient lemma gives a height. `TC.end_tiny`: `|K| ≤ 3`
(`k ∈ {3, 5}`) gives a height by `small_height`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

theorem end_close (hβ0 : betaR (A + A) m (resid A m) = 0) {k κ α' : ℤ} (hk0 : 0 < k) (hkd : k ∣ m)
    (hh3 : m / k = 3)
    (hfib : ∀ X ∈ resid A k, X ≠ κ → X ≠ α' → (((resid A m).filter (fun x => x % k = X)).card : ℤ) = 3)
    (hfα : (((resid A m).filter (fun x => x % k = α')).card : ℤ) = 2)
    {X Y : ℤ} (hX : X ∈ resid A k) (hXκ : X ≠ κ) (hY : Y ∈ resid A k) (hYκ : Y ≠ κ)
    (hXY : ¬ (X = α' ∧ Y = α')) : (X + Y) % k ∈ resid A k := by
  by_contra hc
  have b1 := betaOne (A := A) (B := A) h.mpos hk0 hkd (Int.emod_nonneg (X + Y) hk0.ne')
    (Int.emod_lt_of_pos _ hk0) hc hc
  rw [union_self, hβ0, hh3] at b1
  have f1 := fibreT (A := A) (B := A) (n := m) hkd hX hY
  have gX : 2 ≤ (((resid A m).filter (fun x => x % k = X)).card : ℤ) := by
    by_cases e : X = α'
    · rw [e, hfα]
    · rw [hfib X hX hXκ e]; norm_num
  have gY : 2 ≤ (((resid A m).filter (fun x => x % k = Y)).card : ℤ) := by
    by_cases e : Y = α'
    · rw [e, hfα]
    · rw [hfib Y hY hYκ e]; norm_num
  have : 5 ≤ (((resid A m).filter (fun x => x % k = X)).card : ℤ) +
      ((resid A m).filter (fun x => x % k = Y)).card := by
    by_cases eX : X = α'
    · have eY : Y ≠ α' := fun e => hXY ⟨eX, e⟩
      rw [hfib Y hY hYκ eY]; omega
    · rw [hfib X hX hXκ eX]; omega
  omega

theorem K2 {k : ℤ} (hk0 : 0 < k) (hkd : k ∣ m) (hk2 : 2 ≤ k) : 2 ≤ (resid A k).card := by
  have h0U : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h.h0, by simp⟩
  by_contra hc; push Not at hc
  have hz := le_one_zero h0U (by omega)
  have : k ∣ A.gcd id := Finset.dvd_gcd (fun x hx =>
    Int.dvd_of_emod_eq_zero (hz (x % k) (mem_resid.2 ⟨x, hx, rfl⟩)))
  rw [h.hgcd] at this
  have := Int.le_of_dvd one_pos this; omega

theorem end_QL (hQL : QuotLemmaHyp) {k κ α' : ℤ} (hk2 : 2 ≤ k) (hkd : k ∣ m) (hκ : κ ∈ resid A k)
    (hcr : ((resid (resid A k + resid A k) k).card : ℤ) + 1 = 2 * (resid A k).card)
    (huq : UniqRep k (resid A k) (resid A k) κ κ)
    (hcl : ∀ X ∈ resid A k, X ≠ κ → ∀ Y ∈ resid A k, Y ≠ κ → ¬ (X = α' ∧ Y = α') →
      (X + Y) % k ∈ resid A k) (h2α : (α' + α') % k ∈ resid A k) : False := by
  have hk0 : 0 < k := by omega
  have h0U : (0 : ℤ) ∈ resid A k := mem_resid.2 ⟨0, h.h0, by simp⟩
  exact h.noRes hk0 hkd (hQL k (resid A k) (resid A k) hk0 (fun x hx => resid_bd hk0 hx)
    (fun x hx => resid_bd hk0 hx) (h.K2 hk0 hkd hk2) (card_pos.2 ⟨0, h0U⟩) h0U
    (by push_cast; omega)
    (Or.inr (Or.inr ⟨κ, hκ, κ, hκ, huq, fun X hX hXκ Y hY hYκ => by
      by_cases e : X = α' ∧ Y = α'
      · rw [e.1, e.2]; exact h2α
      · exact hcl X hX hXκ Y hY hYκ e⟩)))

theorem end_tiny {k : ℤ} (hk2 : 2 ≤ k) (hkd : k ∣ m)
    (hk : k = 2 * ((resid A k).card : ℤ) - 1)
    (hfull : ((resid (resid A k + resid A k) k).card : ℤ) = k) (h3 : (resid A k).card ≤ 3) :
    False := by
  have hk0 : 0 < k := by omega
  have hU2 := h.K2 hk0 hkd hk2
  have hp := card_pairs (resid A k)
  exact h.noRes hk0 hkd (small_height hk0 (fun x hx => resid_bd hk0 hx) (by
    have hn : (resid A k).card = 2 ∨ (resid A k).card = 3 := by omega
    rcases hn with hn | hn <;> rw [hn] at hp hk <;> push_cast at hfull hk <;> omega))

end TC

end BridgePlan.Finite
