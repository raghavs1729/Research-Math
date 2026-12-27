import P.Bridge.Finite.TC8

/-!
# THRESHOLD, `lem:th2u`: Grynkiewicz's Theorem 4.1 (named) and the step (∗)

`Gry41Hyp`: Grynkiewicz, arXiv 0710.1041, Theorem 4.1 (pp. 12–13), residue form, weakened to what
w4.tex uses: for `P, Q ⊆ ℤ/n` with `|P|, |Q| ≥ 4`, `|P + Q| = |P| + |Q|` and `P + Q` aperiodic, either
one point can be added to each set with a critical sum (eq. (16)), or there are quasi-periodic
decompositions with a common proper quasi-period, critical images and a uniquely represented sum of the
exceptional classes (types (V)–(VIII) of (iii) force a proper quasi-period when `|P|, |Q| ≥ 4` in a
cyclic group, which has no subgroup `ℤ/2 × ℤ/2`). `TC.star`: the step (∗) of w4.tex: if `β = 0`, `P`
is full outside one class `κ` modulo `k`, the image `K` is critical and `2κ` is uniquely represented,
then two full classes add into `K` and the quotient lemma gives a height: impossible.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- **Grynkiewicz, Theorem 4.1** (residue form, cyclic group, sizes `≥ 4`). -/
def Gry41Hyp : Prop :=
  ∀ (n : ℤ) (P Q : Finset ℤ), 0 < n → (∀ x ∈ P, 0 ≤ x ∧ x < n) → (∀ y ∈ Q, 0 ≤ y ∧ y < n) →
    4 ≤ P.card → 4 ≤ Q.card → ((resid (P + Q) n).card : ℤ) = P.card + Q.card →
    Aper n (resid (P + Q) n) →
    (∃ α β : ℤ, 0 ≤ α ∧ α < n ∧ 0 ≤ β ∧ β < n ∧
      ((resid (insert α P + insert β Q) n).card : ℤ) + 1 = (insert α P).card + (insert β Q).card) ∨
    ∃ k : ℤ, 2 ≤ k ∧ k < n ∧ k ∣ n ∧ ∃ x0 ∈ P, ∃ y0 ∈ Q,
      (∀ x ∈ P, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < n → x' % k = x % k → x' ∈ P) ∧
      (∀ y ∈ Q, y % k ≠ y0 % k → ∀ y', 0 ≤ y' → y' < n → y' % k = y % k → y' ∈ Q) ∧
      ((resid (resid P k + resid Q k) k).card : ℤ) + 1 = (resid P k).card + (resid Q k).card ∧
      (∀ x ∈ P, ∀ y ∈ Q, (x + y) % k = (x0 + y0) % k → x % k = x0 % k ∧ y % k = y0 % k)

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

/-- The step (∗). -/
theorem star (hQL : QuotLemmaHyp) (hβ0 : betaR (A + A) m (resid A m) = 0) {k κ : ℤ}
    (hk2 : 2 ≤ k) (hkm : k < m) (hkd : k ∣ m) (hκ : κ ∈ resid A k)
    (hfull : ∀ x ∈ resid A m, x % k ≠ κ → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k → x' ∈ resid A m)
    (hcr : ((resid (resid A k + resid A k) k).card : ℤ) + 1 = 2 * (resid A k).card)
    (huq : UniqRep k (resid A k) (resid A k) κ κ) : False := by
  have hk0 : 0 < k := by omega
  have hm0 := h.mpos
  have hκb := resid_bd hk0 hκ
  have hκk : κ % k = κ := Int.emod_eq_of_lt hκb.1 hκb.2
  have hh2 : 2 ≤ m / k := by
    have hnk : m = (m / k) * k := (Int.ediv_mul_cancel hkd).symm
    by_contra hc; push Not at hc
    have : (m / k) * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by omega) hk0.le
    omega
  have hfullX : ∀ X ∈ resid A k, X ≠ κ →
      (((resid A m).filter (fun x => x % k = X)).card : ℤ) = m / k := by
    intro X hX hXκ
    have h1 := full_def hm0 hk0 hkd (x0 := κ) (fun x hx hxκ => hfull x hx (by rwa [hκk] at hxκ))
      (X := X) (by rw [resid_resid A hkd]; exact hX) (by rwa [hκk])
    have h2 := class_le hk0 hkd hm0 (fun x hx => resid_bd hm0 hx)
      (Xs := resid A m) (resid_bd hk0 hX).1 (resid_bd hk0 hX).2
    omega
  have hcl : ∀ X ∈ resid A k, X ≠ κ → ∀ Y ∈ resid A k, Y ≠ κ → (X + Y) % k ∈ resid A k := by
    intro X hX hXκ Y hY hYκ
    by_contra hc
    have b1 := betaOne (A := A) (B := A) hm0 hk0 hkd (Int.emod_nonneg (X + Y) hk0.ne')
      (Int.emod_lt_of_pos _ hk0) hc hc
    rw [union_self, hβ0] at b1
    have f1 := fibreT (A := A) (B := A) (n := m) hkd hX hY
    rw [hfullX X hX hXκ, hfullX Y hY hYκ] at f1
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
