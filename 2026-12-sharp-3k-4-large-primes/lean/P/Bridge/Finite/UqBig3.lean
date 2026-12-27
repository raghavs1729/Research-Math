import P.Bridge.Finite.UqBig2
import P.Bridge.Finite.TC9

/-!
# UNEQUAL: Lemma `lem:uneqbig` (`|D| = a + b − 1 ⇒ m ≤ a + b + 1`), assembled

`W4cConf`: the configuration of Lemma `w4c:main` (case (c), `S'` aperiodic, the pair `(P', Q')` not
elementary, quasi-period of order `2` or `3`) does not occur; stated here with the data of Kemperman's
theorem for `(P', Q')` (conditions (H1)–(H3) of w4c are derived from them in `quasi_ext`).

`big_false`: Theorem 4.1 of Grynkiewicz for `(P, Q)`: a quasi-period gives the quotient-lemma step (case (a));
an extension `(α, β)` gives case (b) (one new point: `quasi_ext`, positions by `elem_sub`) or case (c)
(two new points: `cper_false` if `S'` is periodic; Kemperman for `(P', Q')` otherwise, with type (IV) giving
`m = a + b + 1`, `quasi_ext` for `h ≥ 4`, and `W4cConf` for `h ∈ {2, 3}`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

/-- The configuration of Lemma `w4c:main` does not occur. -/
def W4cConf : Prop :=
  ∀ (m l a b : ℤ) (A B : Finset ℤ), UD m l a b A B →
    ((resid (A + B) m).card : ℤ) = a + b - 1 → a + b + 2 ≤ m → betaR (A + B) m A = 0 →
    Aper m (resid (A + B) m) →
    ∀ α β k x0 y0 : ℤ, 0 ≤ α → α < m → α ∉ A → 0 ≤ β → β < m → β ∉ resid B m →
      ((resid ((A ∪ {α}) + (resid B m ∪ {β})) m).card : ℤ) = a + b →
      2 ≤ k → k < m → k ∣ m → (m / k = 2 ∨ m / k = 3) →
      x0 ∈ A ∪ {α} → y0 ∈ resid B m ∪ {β} →
      (∀ x ∈ A ∪ {α}, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k → x' ∈ A ∪ {α}) →
      (∀ y ∈ resid B m ∪ {β}, y % k ≠ y0 % k → ∀ y', 0 ≤ y' → y' < m → y' % k = y % k →
        y' ∈ resid B m ∪ {β}) →
      ((resid (resid (A ∪ {α}) k + resid (resid B m ∪ {β}) k) k).card : ℤ) + 1 =
        (resid (A ∪ {α}) k).card + (resid (resid B m ∪ {β}) k).card →
      (∀ x ∈ A ∪ {α}, ∀ y ∈ resid B m ∪ {β}, (x + y) % k = (x0 + y0) % k →
        x % k = x0 % k ∧ y % k = y0 % k) →
      False

namespace UD

variable {m l a b : ℤ} {A B : Finset ℤ} (h : UD m l a b A B)
include h

/-- A critical extended pair with aperiodic sum and a non-elementary structure is excluded, or
falls under `W4cConf`; elementary extended pairs give positions. -/
theorem ext_false (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hW : W4cConf)
    (hap : Aper m (resid (A + B) m)) (hb0 : betaR (A + B) m A = 0)
    (hD : ((resid (A + B) m).card : ℤ) = a + b - 1) (hmb : a + b + 2 ≤ m)
    (eA eQ : Finset ℤ) (heA : eA.card ≤ 1) (heQ : eQ.card ≤ 1)
    (hdA : ∀ z ∈ eA, 0 ≤ z ∧ z < m ∧ z ∉ A) (hdQ : ∀ z ∈ eQ, 0 ≤ z ∧ z < m ∧ z ∉ resid B m)
    (he : 1 ≤ eA.card + eQ.card)
    (hW2 : eA.card = 1 → eQ.card = 1 → ∃ α β, eA = {α} ∧ eQ = {β})
    (hcrit : ((resid ((A ∪ eA) + (resid B m ∪ eQ)) m).card : ℤ) + 1 =
      (A ∪ eA).card + (resid B m ∪ eQ).card)
    (hS'le : ((resid ((A ∪ eA) + (resid B m ∪ eQ)) m).card : ℤ) + 2 ≤ m)
    (hS'ap : Aper m (resid ((A ∪ eA) + (resid B m ∪ eQ)) m)) : False := by
  classical
  have hm := h.mpos
  have hP'b : ∀ x ∈ A ∪ eA, 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact h.Ab x hx
    · exact ⟨(hdA x hx).1, (hdA x hx).2.1⟩
  have hQ'b : ∀ x ∈ resid B m ∪ eQ, 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact h.Qb x hx
    · exact ⟨(hdQ x hx).1, (hdQ x hx).2.1⟩
  have hcA := h.cA; have hcQ := h.cQ; have ha := h.ha; have hab := h.hab
  rcases hKem m (A ∪ eA) (resid B m ∪ eQ) hm hP'b hQ'b ⟨0, mem_union_left _ h.h0A⟩
      ⟨0, mem_union_left _ h.h0Q⟩ hcrit (Or.inl hS'ap) with hE | ⟨k, hk2, hkm', hkm, x0, hx0, y0, hy0,
        fP, fQ, hcr, huq⟩
  · have hA2 : 2 ≤ A.card := by omega
    have hU'2 : 2 ≤ (A ∪ eA).card := le_trans hA2 (card_le_card subset_union_left)
    have hV'2 : 2 ≤ (resid B m ∪ eQ).card := le_trans (by omega) (card_le_card subset_union_left)
    refine h.noheight hm (dvd_refl m) ?_
    rw [h.residA]
    exact elem_sub hm hP'b hQ'b subset_union_left subset_union_left h.h0A h.h0Q hA2 hU'2 hV'2
      (by have := h.gen_mod hm (dvd_refl m); rwa [h.residA] at this) hcrit (by omega)
      (fun hIV => by omega) hE
  obtain ⟨hres, h1, h2⟩ := h.quasi_ext hKem hQL eA eQ heA heQ (fun z hz => ⟨(hdA z hz).1, (hdA z hz).2.1⟩)
    (fun z hz => ⟨(hdQ z hz).1, (hdQ z hz).2.1⟩) hap hb0 hS'le hk2 hkm' hkm hx0 hy0 fP fQ hcr huq
  have hk0 : 0 < k := by omega
  have hh2 : 2 ≤ m / k := by
    have hkk : m = (m / k) * k := (Int.ediv_mul_cancel hkm).symm
    by_contra hc
    have : m / k ≤ 1 := by omega
    have : (m / k) * k ≤ 1 * k := mul_le_mul_of_nonneg_right this hk0.le
    omega
  by_cases hbig : (eA.card : ℤ) + eQ.card + 2 ≤ m / k
  · exact h1 hbig
  by_cases he1 : (eA.card : ℤ) + eQ.card ≤ 1
  · exact h2 he1 (by omega)
  have hc1 : eA.card = 1 := by omega
  have hc2 : eQ.card = 1 := by omega
  obtain ⟨α, β, rfl, rfl⟩ := hW2 hc1 hc2
  have hcP : ((A ∪ {α}).card : ℤ) = a + 1 := by
    rw [card_union_of_disjoint (disjoint_singleton_right.2 (hdA α (mem_singleton_self _)).2.2)]
    simp; omega
  have hcQ' : ((resid B m ∪ {β}).card : ℤ) = b := by
    rw [card_union_of_disjoint (disjoint_singleton_right.2 (hdQ β (mem_singleton_self _)).2.2)]
    simp; omega
  exact hW m l a b A B h hD hmb hb0 hap α β k x0 y0 (hdA α (mem_singleton_self _)).1
    (hdA α (mem_singleton_self _)).2.1 (hdA α (mem_singleton_self _)).2.2
    (hdQ β (mem_singleton_self _)).1 (hdQ β (mem_singleton_self _)).2.1
    (hdQ β (mem_singleton_self _)).2.2 (by omega) hk2 hkm' hkm (by omega) hx0 hy0 fP fQ hcr huq

/-- **Lemma `lem:uneqbig`.** -/
theorem big_false (hKn : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (hGry : Gry41Hyp)
    (hW : W4cConf) (hap : Aper m (resid (A + B) m))
    (hD : ((resid (A + B) m).card : ℤ) = a + b - 1) (hmb : a + b + 2 ≤ m) : False := by
  classical
  have hm := h.mpos
  have hbud := h.budget
  have hb00 := h.beta_nonneg
  have hb0 : betaR (A + B) m A = 0 := by omega
  have hcA := h.cA; have hcQ := h.cQ; have ha := h.ha; have hab := h.hab
  rcases hGry m A (resid B m) hm h.Ab h.Qb (by omega) (by omega) (by rw [h.resid_AQ]; omega)
      (by rw [h.resid_AQ]; exact hap) with ⟨α, β, hα0, hα1, hβ0, hβ1, hext⟩ |
      ⟨k, hk2, hkm', hkm, x0, hx0, y0, hy0, fP, fQ, hcr, huq⟩
  swap
  · -- case (a)
    have hk0 : 0 < k := by omega
    have hrQ := h.resid_Q hkm
    have hh2 : 2 ≤ m / k := by
      have hkk : m = (m / k) * k := (Int.ediv_mul_cancel hkm).symm
      by_contra hc
      have : m / k ≤ 1 := by omega
      have : (m / k) * k ≤ 1 * k := mul_le_mul_of_nonneg_right this hk0.le
      omega
    refine h.engine hQL hk2 hkm (by rw [← hrQ]; exact hcr) (mem_resid.2 ⟨x0, hx0, rfl⟩)
      (by rw [← hrQ]; exact mem_resid.2 ⟨y0, hy0, rfl⟩)
      (huqK (A := A) (B := B) (n := m) (K := k) hkm (by rw [h.residA]; exact huq))
      (fun x hx hxa y hy hyb => ?_)
    have := full_def hm hk0 hkm fP hx hxa
    have := full_def hm hk0 hkm fQ (by rw [hrQ]; exact hy) hyb
    omega
  -- the extension `(α, β)`
  have hins : ∀ (X : Finset ℤ) (z : ℤ), insert z X = X ∪ {z} := fun X z => by
    rw [insert_eq, union_comm]
  rw [hins, hins] at hext
  by_cases hαA : α ∈ A <;> by_cases hβQ : β ∈ resid B m
  · -- nothing new
    rw [show A ∪ {α} = A from union_eq_left.2 (singleton_subset_iff.2 hαA),
      show resid B m ∪ {β} = resid B m from union_eq_left.2 (singleton_subset_iff.2 hβQ),
      h.resid_AQ] at hext
    omega
  · -- case (b), new point on the `Q` side
    rw [show A ∪ {α} = A from union_eq_left.2 (singleton_subset_iff.2 hαA)] at hext
    have hcard : ((resid B m ∪ {β}).card : ℤ) = b := by
      rw [card_union_of_disjoint (disjoint_singleton_right.2 hβQ)]; simp; omega
    have hsub : resid (A + B) m ⊆ resid (A + (resid B m ∪ {β})) m := by
      rw [← h.resid_AQ]; intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_resid.1 hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
      exact mem_resid.2 ⟨x + y, add_mem_add hx (mem_union_left _ hy), rfl⟩
    have heq := eq_of_subset_of_card_le hsub (by omega)
    refine h.ext_false hKem hQL hW hap hb0 hD hmb ∅ {β} (by simp) (by simp) (by simp)
      (by simp; exact ⟨hβ0, hβ1, hβQ⟩) (by simp) (by simp) (by rw [union_empty]; omega)
      (by rw [union_empty, ← heq]; omega) (by rw [union_empty, ← heq]; exact hap)
  · -- case (b), new point on the `A` side
    rw [show resid B m ∪ {β} = resid B m from union_eq_left.2 (singleton_subset_iff.2 hβQ)] at hext
    have hcard : ((A ∪ {α}).card : ℤ) = a + 1 := by
      rw [card_union_of_disjoint (disjoint_singleton_right.2 hαA)]; simp; omega
    have hsub : resid (A + B) m ⊆ resid ((A ∪ {α}) + resid B m) m := by
      rw [← h.resid_AQ]; intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_resid.1 hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
      exact mem_resid.2 ⟨x + y, add_mem_add (mem_union_left _ hx) hy, rfl⟩
    have heq := eq_of_subset_of_card_le hsub (by omega)
    refine h.ext_false hKem hQL hW hap hb0 hD hmb {α} ∅ (by simp) (by simp)
      (by simp; exact ⟨hα0, hα1, hαA⟩) (by simp) (by simp) (by simp) (by rw [union_empty]; omega)
      (by rw [union_empty, ← heq]; omega) (by rw [union_empty, ← heq]; exact hap)
  · -- case (c)
    have hcP : ((A ∪ {α}).card : ℤ) = a + 1 := by
      rw [card_union_of_disjoint (disjoint_singleton_right.2 hαA)]; simp; omega
    have hcQ' : ((resid B m ∪ {β}).card : ℤ) = b := by
      rw [card_union_of_disjoint (disjoint_singleton_right.2 hβQ)]; simp; omega
    have hS' : ((resid ((A ∪ {α}) + (resid B m ∪ {β})) m).card : ℤ) = a + b := by omega
    by_cases hap' : Aper m (resid ((A ∪ {α}) + (resid B m ∪ {β})) m)
    · exact h.ext_false hKem hQL hW hap hb0 hD hmb {α} {β} (by simp) (by simp)
        (by simp; exact ⟨hα0, hα1, hαA⟩) (by simp; exact ⟨hβ0, hβ1, hβQ⟩) (by simp)
        (fun _ _ => ⟨α, β, rfl, rfl⟩) hext (by omega) hap'
    · refine h.cper_false hKn hKem hQL hap hb0 hD hmb ⟨hα0, hα1⟩ hαA ⟨hβ0, hβ1⟩ hβQ ?_ ?_
      · rw [hins, hins]; exact hS'
      · rw [hins, hins]; exact hap'

end UD

end Uq

end BridgePlan.Finite
