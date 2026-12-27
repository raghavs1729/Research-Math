import P.Bridge.HalfB.TwoG

/-!
# Block `HalfB`: Lemma w8b-twosides, case (d): tools

* `V_disj`: the forbidden-sum disjointness `w ∈ V_a → Qs − w ∉ V_b` (`a ≠ b`).
* `eq_sides`: equal tops, no low holes, equal interiors and equal high deficits give equal sides
  (the `q < 0` form of `eq_of_parts`).
* `interval_of_card`, `eq_of_sub_eq`: `|A − [0, k]| ≤ |A| + k` (`k ≥ 1`) makes `A` an interval, and two
  such sets with the same `A − [0, k]` are equal.
* `FF_lt_m`: with `P_V = 0`, every `s ∈ F_V` is `< m_V`.
* `interval_or`: `H_V = [0, h_V − 1]` or `H_V` has an element `≥ h_V`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

theorem V_disj {n : ℤ} {a b : Fin 3} (hab : a ≠ b) {w : ℤ} (hw : w ∈ K.V n a) :
    K.Qs - w ∉ K.V n b := by
  intro hw'
  obtain ⟨i, hia, hib⟩ := third3 a b
  have hL := K.sub i (K.L_mem i); simp only [mem_Icc] at hL
  have h0 : (0 : ℤ) ∈ K.dfc i := K.mem_dfc.2 ⟨by simpa using K.L_mem i, le_refl _, hL.1⟩
  exact K.forbid hia hab hib (K.mem_V'.1 hw).1 (K.mem_V'.1 hw').1 h0 (by ring)

/-- Equal sides from equal parts, with no low holes (any sign of `q`). -/
theorem eq_sides {n : ℤ} {i j : Fin 3} (hL : K.L i = K.L j)
    (hPi : K.P n i = 0) (hPj : K.P n j = 0)
    (hV : ∀ w ∈ K.J n, w ∈ K.V n i ↔ w ∈ K.V n j)
    (hH : ∀ v, v ∈ K.H n i ↔ v ∈ K.H n j) : K.S i = K.S j := by
  have hQ := K.L_sub_Qs i
  have hQ' := K.L_sub_Qs j
  have full : ∀ l : Fin 3, K.P n l = 0 → ∀ s, 0 ≤ s → s ≤ n - K.m l → s ∈ K.S l := by
    intro l hP s h1 h2; by_contra hs
    have : s ∈ (Icc 0 (n - K.m l)) \ K.S l := mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hs⟩
    unfold P at hP
    have := card_pos.2 ⟨_, this⟩; omega
  ext s
  by_cases hs0 : 0 ≤ s ∧ s ≤ K.L i
  swap
  · constructor
    · intro h; have := K.sub i h; simp only [mem_Icc] at this; exact absurd this hs0
    · intro h; have := K.sub _ h; simp only [mem_Icc] at this; exact absurd ⟨this.1, by omega⟩ hs0
  obtain ⟨s0, sL⟩ := hs0
  by_cases c3 : s ≤ n - K.m i
  · exact ⟨fun _ => full _ hPj s s0 (by omega), fun _ => full _ hPi s s0 c3⟩
  by_cases c4 : s ≤ K.L i - n - 1
  · have hJ : K.L i - s ∈ K.J n := by simp only [J, mem_Icc]; omega
    rw [← mem_V_iff s0 sL hJ, ← mem_V_iff (n := n) (i := j) s0 (by omega) (by rw [← hL]; exact hJ), ← hL]
    exact hV _ hJ
  · have hn : K.L i - s ≤ n := by omega
    rw [← mem_H_iff' (n := n) s0 sL hn, ← mem_H_iff' (n := n) (i := j) s0 (by omega) (by omega), ← hL]
    exact hH _

/-- `|A + [−k, 0]| ≤ |A| + k` with `k ≥ 1`: `A` is an interval. -/
theorem interval_of_card {A : Finset ℤ} (hA : A.Nonempty) {k : ℤ} (hk : 1 ≤ k)
    (hc : ((A + Icc (-k) 0).card : ℤ) ≤ A.card + k) {x : ℤ} (h1 : A.min' hA ≤ x)
    (h2 : x ≤ A.max' hA) : x ∈ A := by
  classical
  set a0 := A.min' hA
  have hsub : A ∪ Ico (a0 - k) a0 ⊆ A + Icc (-k) 0 := by
    intro u hu
    rcases mem_union.1 hu with hu | hu
    · exact mem_add.2 ⟨u, hu, 0, mem_Icc.2 ⟨by omega, le_refl _⟩, by ring⟩
    · rw [mem_Ico] at hu
      exact mem_add.2 ⟨a0, A.min'_mem hA, u - a0, mem_Icc.2 ⟨by omega, by omega⟩, by ring⟩
  have hdisj : Disjoint A (Ico (a0 - k) a0) := by
    rw [disjoint_left]; intro u hu hu'
    have := A.min'_le u hu; rw [mem_Ico] at hu'; omega
  have hcu : ((A ∪ Ico (a0 - k) a0).card : ℤ) = A.card + k := by
    rw [card_union_of_disjoint hdisj, Int.card_Ico]; push_cast
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have heq : A + Icc (-k) 0 = A ∪ Ico (a0 - k) a0 := by
    symm; apply eq_of_subset_of_card_le hsub
    have : ((A + Icc (-k) 0).card : ℤ) ≤ (A ∪ Ico (a0 - k) a0).card := by omega
    exact_mod_cast this
  -- downward closure above the minimum
  have hdown : ∀ a ∈ A, a0 < a → a - 1 ∈ A := by
    intro a ha hlt
    have : a - 1 ∈ A + Icc (-k) 0 := mem_add.2 ⟨a, ha, -1, mem_Icc.2 ⟨by omega, by omega⟩, by ring⟩
    rw [heq] at this
    rcases mem_union.1 this with h | h
    · exact h
    · rw [mem_Ico] at h; omega
  have key : ∀ j : ℕ, a0 ≤ A.max' hA - j → A.max' hA - j ∈ A := by
    intro j
    induction j with
    | zero => intro _; simpa using A.max'_mem hA
    | succ j ih =>
      intro hj
      have := hdown _ (ih (by push_cast at hj; omega)) (by push_cast at hj; omega)
      push_cast; rwa [show A.max' hA - ((j : ℤ) + 1) = A.max' hA - j - 1 by ring]
  have := key (A.max' hA - x).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at this

/-- Two sets with `|· + [−k, 0]|` minimal and the same `· + [−k, 0]` are equal. -/
theorem eq_of_sub_eq {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) {k : ℤ} (hk : 1 ≤ k)
    (hAc : ((A + Icc (-k) 0).card : ℤ) ≤ A.card + k) (hBc : ((B + Icc (-k) 0).card : ℤ) ≤ B.card + k)
    (heq : A + Icc (-k) 0 = B + Icc (-k) 0) : A = B := by
  have mx : ∀ {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty), A + Icc (-k) 0 = B + Icc (-k) 0 →
      A.max' hA ≤ B.max' hB ∧ B.min' hB ≤ A.min' hA := by
    intro A B hA hB he
    constructor
    · have : A.max' hA ∈ B + Icc (-k) 0 := by
        rw [← he]; exact mem_add.2 ⟨_, A.max'_mem hA, 0, mem_Icc.2 ⟨by omega, le_refl _⟩, by ring⟩
      obtain ⟨b, hb, t, ht, e⟩ := mem_add.1 this
      have := B.le_max' b hb; rw [mem_Icc] at ht; omega
    · have : A.min' hA - k ∈ B + Icc (-k) 0 := by
        rw [← he]; exact mem_add.2 ⟨_, A.min'_mem hA, -k, mem_Icc.2 ⟨le_refl _, by omega⟩, by ring⟩
      obtain ⟨b, hb, t, ht, e⟩ := mem_add.1 this
      have := B.min'_le b hb; rw [mem_Icc] at ht; omega
  obtain ⟨a1, a2⟩ := mx hA hB heq
  obtain ⟨b1, b2⟩ := mx hB hA heq.symm
  ext x
  constructor
  · intro hx
    exact interval_of_card hB hk hBc (by have := A.min'_le x hx; omega) (by have := A.le_max' x hx; omega)
  · intro hx
    exact interval_of_card hA hk hAc (by have := B.min'_le x hx; omega) (by have := B.le_max' x hx; omega)

/-- With `P_V = 0`, every `s ∈ F_V` (all `≤ n`) is `< m_V`. -/
theorem FF_lt_m {n : ℤ} {V : Fin 3} (hP : K.P n V = 0) (hF : ∀ s ∈ K.FF n V, s ≤ n) {s : ℤ}
    (hs : s ∈ K.FF n V) : s < K.m V := by
  by_contra hc; push_neg at hc
  have hh := FF_hole hs
  have : s - K.m V ∈ (Icc 0 (n - K.m V)) \ K.S V :=
    mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by have := hF s hs; omega⟩, hh⟩
  unfold P at hP; have := card_pos.2 ⟨_, this⟩; omega

/-- `H_V = [0, h_V − 1]`, or `H_V` has an element `≥ h_V`. -/
theorem interval_or {n : ℤ} (i : Fin 3) :
    (∀ v, v ∈ K.H n i ↔ 0 ≤ v ∧ v ≤ K.h n i - 1) ∨ ∃ v ∈ K.H n i, K.h n i ≤ v := by
  by_cases hc : ∃ v ∈ K.H n i, K.h n i ≤ v
  · exact Or.inr hc
  · left
    push_neg at hc
    have hsub : K.H n i ⊆ Icc 0 (K.h n i - 1) := fun v hv =>
      mem_Icc.2 ⟨H_nonneg hv, by have := hc v hv; omega⟩
    have hcard : (Icc 0 (K.h n i - 1)).card ≤ (K.H n i).card := by
      have e : ((Icc 0 (K.h n i - 1)).card : ℤ) = K.h n i := by
        have : (0:ℤ) ≤ K.h n i := by unfold h; positivity
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
      have : ((Icc 0 (K.h n i - 1)).card : ℤ) ≤ (K.H n i).card := by rw [e]; rfl
      exact_mod_cast this
    have heq := eq_of_subset_of_card_le hsub hcard
    intro v; rw [heq, mem_Icc]

end BridgePlan.HalfB.Config
