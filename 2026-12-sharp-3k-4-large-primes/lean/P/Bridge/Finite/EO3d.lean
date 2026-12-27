import P.Bridge.Finite.EO3c
import P.Bridge.Finite.E3MixQuot

/-!
# Prop E0 (b), odd case, two missing residues: the quotient cases and the contradiction

`F` the full classes (`f = |F|`, `g₀ = 2f + 1`), `F + F ⊆ F ∪ {α}`. `f ≥ 3`: Kneser on `F + F` in
`ℤ/g₀` (`|F + F| ∈ {f, f + 1}`, a period divides `g₀` and `|F + F|`, impossible). `f = 1`: in `ℤ/3`
the sums of a two-point set are distinct, so the indicator of `α` is a height. `f = 2`: positions in
`ℤ/5` (`pos5`). The full classes meet both `P` and `Q`, the class `α` meets one of them (its point
`s ∈ W = A ∪ B`), so the height is nonconstant on `(P, Q)`: `lemmaNoHeight` (`EO.two_false`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Two points of `W` in a set: one of them lies in `A` when `|W ∖ A| ≤ 1`. -/
theorem mem_of_two {A W S : Finset ℤ} (hA1 : (W \ A).card ≤ 1) (hS : S ⊆ W)
    (h2 : 2 ≤ S.card) : ∃ p ∈ S, p ∈ A := by
  by_contra hno; push Not at hno
  have := card_le_card (show S ⊆ W \ A from fun p hp => mem_sdiff.2 ⟨hS hp, hno p hp⟩)
  omega

namespace EO

variable {m a b : ℤ} {A B : Finset ℤ} (h : EO m a b A B)
include h

/-- A class of `Λ` with at least two points meets `P` and `Q`. -/
theorem cls_PQ {g0 X : ℤ} (h2 : 2 ≤ ((resid (A ∪ B) m).filter (fun x => x % g0 = X)).card) :
    X ∈ resid A g0 ∧ X ∈ resid B g0 := by
  have hS : (resid (A ∪ B) m).filter (fun x => x % g0 = X) ⊆ A ∪ B := fun x hx =>
    ((h.memΛ).1 (mem_filter.1 hx).1).1
  obtain ⟨p, hp, hpA⟩ := mem_of_two h.hA1 hS h2
  obtain ⟨p', hp', hp'B⟩ := mem_of_two (A := B) h.hB1 hS h2
  exact ⟨mem_resid.2 ⟨p, hpA, (mem_filter.1 hp).2⟩, mem_resid.2 ⟨p', hp'B, (mem_filter.1 hp').2⟩⟩

/-- Every element of `resid A g₀` or `resid B g₀` is a class of `Λ`. -/
theorem PU {g0 : ℤ} : resid A g0 ⊆ resid (A ∪ B) g0 := image_subset_image subset_union_left

theorem QU {g0 : ℤ} : resid B g0 ⊆ resid (A ∪ B) g0 := image_subset_image subset_union_right

/-- The case `f = 1`: the indicator of `α` modulo `3`. -/
theorem f1_false {g0 : ℤ} (hg : g0 = 3) (h3m : g0 ∣ m) {X α : ℤ}
    (hU : resid (A ∪ B) g0 = {X, α}) (hXα : X ≠ α)
    (hXA : X ∈ resid A g0) (hXB : X ∈ resid B g0) (hα : α ∈ resid A g0 ∨ α ∈ resid B g0) :
    False := by
  subst hg
  have hb : ∀ z ∈ resid (A ∪ B) 3, 0 ≤ z ∧ z < 3 := fun z hz => resid_bd (by norm_num) hz
  have hXb := hb X (by rw [hU]; simp); have hαb := hb α (by rw [hU]; simp)
  have hmem : ∀ z ∈ resid (A ∪ B) 3, z = X ∨ z = α := by
    intro z hz; rw [hU] at hz; simpa using hz
  set φ : ℤ → ℚ := fun z => if z = α then 1 else 0 with hφ
  have hadd : ∀ x x' y y', x ∈ resid (A ∪ B) 3 → x' ∈ resid (A ∪ B) 3 → y ∈ resid (A ∪ B) 3 →
      y' ∈ resid (A ∪ B) 3 → (x + y) % 3 = (x' + y') % 3 → φ x + φ y = φ x' + φ y' := by
    intro x x' y y' hx hx' hy hy' e
    rcases hmem x hx with h1 | h1 <;> rcases hmem x' hx' with h2 | h2 <;>
      rcases hmem y hy with h3 | h3 <;> rcases hmem y' hy' with h4 | h4 <;>
      rw [h1, h2, h3, h4] at e ⊢ <;> (try simp [hφ, hXα]) <;> omega
  have hR : ResHeight 3 (resid A 3) (resid B 3) := by
    refine ⟨φ, φ, fun x hx x' hx' y hy y' hy' e => hadd x x' y y' (h.PU hx) (h.PU hx')
      (h.QU hy) (h.QU hy') e, ?_⟩
    rcases hα with hα | hα
    · exact Or.inl ⟨X, hXA, α, hα, by simp [hφ, hXα]⟩
    · exact Or.inr ⟨X, hXB, α, hα, by simp [hφ, hXα]⟩
  exact h.noRes (by norm_num) h3m hR

/-- The case `f = 2`: positions modulo `5`. -/
theorem f2_false {g0 : ℤ} (hg : g0 = 5) (h5m : g0 ∣ m) {X1 X2 α : ℤ}
    (hU : resid (A ∪ B) g0 = {X1, X2, α}) (h12 : X1 ≠ X2) (h1α : X1 ≠ α) (h2α : X2 ≠ α)
    (s11 : (X1 + X1) % g0 ∈ resid (A ∪ B) g0) (s12 : (X1 + X2) % g0 ∈ resid (A ∪ B) g0)
    (s22 : (X2 + X2) % g0 ∈ resid (A ∪ B) g0)
    (hX1A : X1 ∈ resid A g0) (hX2A : X2 ∈ resid A g0) : False := by
  subst hg
  have hb : ∀ z ∈ resid (A ∪ B) 5, 0 ≤ z ∧ z < 5 := fun z hz => resid_bd (by norm_num) hz
  have hX1b := hb X1 (by rw [hU]; simp); have hX2b := hb X2 (by rw [hU]; simp)
  have hαb := hb α (by rw [hU]; simp)
  have hmem : ∀ z ∈ resid (A ∪ B) 5, z % 5 = α ∨ z % 5 = X1 ∨ z % 5 = X2 := by
    intro z hz
    have hzb := hb z hz
    rw [Int.emod_eq_of_lt hzb.1 hzb.2]
    rw [hU] at hz; simp only [mem_insert, mem_singleton] at hz; tauto
  have hs : ∀ z, z ∈ resid (A ∪ B) 5 → z = α ∨ z = X1 ∨ z = X2 := by
    intro z hz; rw [hU] at hz; simp only [mem_insert, mem_singleton] at hz; tauto
  obtain ⟨hbd, hne⟩ := pos5 X1 X2 α hX1b hX2b hαb h12 h1α h2α
    (by rcases hs _ s11 with e | e | e <;> simp [e]) (by rcases hs _ s12 with e | e | e <;> simp [e])
    (by rcases hs _ s22 with e | e | e <;> simp [e])
  set p : ℤ → ℤ := fun z => ((z - 2 * X1) * (X2 - X1) ^ 3) % 5
  have hR : ResHeight 5 (resid A 5) (resid B 5) := by
    refine ⟨fun z => ((p z : ℤ) : ℚ), fun z => ((p z : ℤ) : ℚ), ?_, ?_⟩
    · intro x hx x' hx' y hy y' hy' e
      have := pos5_add X1 X2 x y x' y' (hbd x (hmem x (h.PU hx))) (hbd y (hmem y (h.QU hy)))
        (hbd x' (hmem x' (h.PU hx'))) (hbd y' (hmem y' (h.QU hy'))) e
      simp only [p]; exact_mod_cast this
    · exact Or.inl ⟨X1, hX1A, X2, hX2A, fun e => hne (by simp only [p] at e; exact_mod_cast e)⟩
  exact h.noRes (by norm_num) h5m hR

end EO

/-- The case `f ≥ 3`: Kneser on `F + F` in `ℤ/(2f + 1)`. -/
theorem fbig_false (hK : KneserRes) {g0 α : ℤ} {F : Finset ℤ} (hg : g0 = 2 * F.card + 1)
    (hF3 : 3 ≤ F.card) (hFb : ∀ x ∈ F, 0 ≤ x ∧ x < g0)
    (hFF : ∀ X ∈ F, ∀ Y ∈ F, (X + Y) % g0 ∈ insert α F) : False := by
  have hg0 : 0 < g0 := by omega
  obtain ⟨x0, hx0⟩ : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨hk, hk0, hkd, hkS, -, hkb⟩ := hK g0 F F hg0 ⟨x0, hx0⟩ ⟨x0, hx0⟩ hFb hFb
  set S := (F + F).image (· % g0)
  have hS1 : S ⊆ insert α F := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    exact hFF x hx y hy
  have hS2 : F.image (fun x => (x + x0) % g0) ⊆ S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact mem_image.2 ⟨x + x0, add_mem_add hx hx0, rfl⟩
  have hinj : Set.InjOn (fun x => (x + x0) % g0) (F : Set ℤ) := by
    intro x hx y hy e
    have hxb := hFb x hx; have hyb := hFb y hy
    have e' : x + x0 ≡ y + x0 [ZMOD g0] := e
    have : x % g0 = y % g0 := Int.ModEq.add_right_cancel' x0 e'
    rwa [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt hyb.1 hyb.2] at this
  have c1 := (card_le_card hS1).trans (card_insert_le _ _)
  have c2 := card_le_card hS2
  rw [card_image_of_injOn hinj] at c2
  have c1' : (S.card : ℤ) ≤ F.card + 1 := by exact_mod_cast c1
  have c2' : (F.card : ℤ) ≤ S.card := by exact_mod_cast c2
  have hk2 : 2 ≤ hk := by omega
  rcases (show (S.card : ℤ) = F.card ∨ (S.card : ℤ) = F.card + 1 by omega) with e | e
  · rw [e] at hkS
    have : hk ∣ g0 - 2 * F.card := dvd_sub hkd (dvd_mul_of_dvd_right hkS 2)
    rw [show g0 - 2 * (F.card : ℤ) = 1 by omega] at this
    have := Int.le_of_dvd one_pos this; omega
  · rw [e] at hkS
    have : hk ∣ 2 * (F.card + 1) - g0 := dvd_sub (dvd_mul_of_dvd_right hkS 2) hkd
    rw [show 2 * ((F.card : ℤ) + 1) - g0 = 1 by omega] at this
    have := Int.le_of_dvd one_pos this; omega

end BridgePlan.Finite
