import P.Bridge.Extremal.Port
import P.Bridge.Extremal.Rigid

/-!
# B1 item 1.5(b): no isomorphic integer sumset (G Prop 2.11, (5) ⇒ (1)), reduced to rigidity

`no_integer_iso'` rules out integer isomorphisms using `Prop211 p`, `IntThreeKFour`
(both lowdensity) and the named hypothesis `PairRigid` below (proved in `Rigid.lean`).

`PairRigid` is a statement about two finite sets of nonnegative integers only: if they satisfy the
hypotheses of the integer 3k−4 theorem and all their pair sums lie below `p`, every pair of maps
`F, G : ℤ → ZMod p` that respects equal pair sums (`x + y = x' + y' → F x + G y = F x' + G y'`) is
affine with one common slope. Checked by computer: exact rank of the relation system,
for all pairs inside `[0, 11]` and the primes 2, 3, 5, 7 and the first prime above the largest sum.

Route of the reduction: the images `f(B), g(C)` have the sizes of `B, C`
and a sumset of the size of `B + C ≤ p − |A|`; an integer translate pulls back to a translate mod `p`;
so the integer theorem gives progressions of common difference `g₀` and lengths `≤ |X| + r + 1`.
Rescale the isomorphism to positions in these progressions; `PairRigid` applied to the inverse maps
puts `B, C` into progressions mod `p` of the same lengths with one difference `δ ≠ 0`, total length
`≤ p − 1`; `Prop211` then solves the trio, a contradiction.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Pointwise

namespace BridgePlan

open LowDensity

section Iso

variable {p : ℕ} [Fact p.Prime]

/-- `f, g` form an integer isomorphism of the pair `(X, Y)`. -/
def IsoPair (X Y : Finset (ZMod p)) (f g : ZMod p → ℤ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, (x + y = x' + y' ↔ f x + g y = f x' + g y')

theorem sumset_image (X Y : Finset (ZMod p)) (f g : ZMod p → ℤ) :
    X.image f + Y.image g = (X ×ˢ Y).image (fun q => f q.1 + g q.2) := by
  ext z
  simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

theorem sumset_zmod (X Y : Finset (ZMod p)) :
    X + Y = (X ×ˢ Y).image (fun q => q.1 + q.2) := by
  ext z
  simp only [Finset.mem_add, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩

theorem IsoPair.card_sum {X Y : Finset (ZMod p)} {f g : ZMod p → ℤ} (h : IsoPair X Y f g) :
    (X.image f + Y.image g).card = (X + Y).card := by
  rw [sumset_image, sumset_zmod]
  refine card_image_eq_of_iff _ _ _ ?_
  rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq'
  rw [Finset.mem_product] at hq hq'
  exact (h x hq.1 x' hq'.1 y hq.2 y' hq'.2).symm

/-- An integer translate between the images pulls back to a translate mod `p`. -/
theorem IsoPair.isTranslate {X Y : Finset (ZMod p)} {f g : ZMod p → ℤ} (h : IsoPair X Y f g)
    (hX : X.Nonempty) {t : ℤ} (ht : X.image f = (Y.image g).image (fun z => z + t)) :
    IsTranslate X Y := by
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨z₀, hz₀, e₀⟩ :=
    Finset.mem_image.mp (ht ▸ Finset.mem_image_of_mem f hx₀ : f x₀ ∈ (Y.image g).image _)
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hz₀
  refine ⟨x₀ - y₀, ?_⟩
  ext x
  simp only [Finset.mem_image]
  constructor
  · intro hx
    obtain ⟨z, hz, e⟩ :=
      Finset.mem_image.mp (ht ▸ Finset.mem_image_of_mem f hx : f x ∈ (Y.image g).image _)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have := (h x hx x₀ hx₀ y₀ hy₀ y hy).mpr (by omega)
    exact ⟨y, hy, by linear_combination -this⟩
  · rintro ⟨y, hy, rfl⟩
    have hm : g y + t ∈ X.image f := ht ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem g hy)
    obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hm
    have := (h x hx x₀ hx₀ y₀ hy₀ y hy).mpr (by omega)
    rw [show y + (x₀ - y₀) = x by linear_combination -this]
    exact hx

/-- The core: an integer isomorphism in the 3k−4 range gives progression covers mod `p` with a
common difference and lengths `≤ |X| + e + 1`, `≤ |Y| + e + 1`. -/
theorem IsoPair.covers (hI : IntThreeKFour) (hR : PairRigid) {X Y : Finset (ZMod p)}
    {f g : ZMod p → ℤ} (h : IsoPair X Y f g) (hf : Set.InjOn f X) (hg : Set.InjOn g Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hle : Y.card ≤ X.card) (e : ℤ) (_he0 : 0 ≤ e)
    (he : ((X + Y).card : ℤ) ≤ X.card + Y.card + e) (hY3 : e + 3 ≤ Y.card)
    (hYt : IsTranslate X Y → e + 4 ≤ Y.card) (hp : (X.card : ℤ) + Y.card + 2 * e + 2 ≤ p + 1)
    (hY4 : 4 ≤ Y.card) (hS : (X + Y).card + 2 ≤ p) :
    ∃ δ : ZMod p, δ ≠ 0 ∧ ∃ (a b : ZMod p) (n m : ℕ), n + m ≤ p + 1 ∧
      X ⊆ (Finset.range n).image (fun i : ℕ => a + (i : ZMod p) * δ) ∧
      Y ⊆ (Finset.range m).image (fun i : ℕ => b + (i : ZMod p) * δ) := by
  classical
  have cX : (X.image f).card = X.card := Finset.card_image_of_injOn hf
  have cY : (Y.image g).card = Y.card := Finset.card_image_of_injOn hg
  have cS := h.card_sum
  -- the integer theorem on the images
  obtain ⟨g₀, a₀, b₀, -, nA, nB, -, hg₀, hnA, hnB, -, hXs, hYs, -⟩ :=
    hI (X.image f) (Y.image g) (hX.image f) (hY.image g) (by omega)
      (((X.image f + Y.image g).card : ℤ) - (X.image f).card - (Y.image g).card) (by ring) (by
        split_ifs with ht
        · obtain ⟨t, ht⟩ := ht
          have := hYt (h.isTranslate hX ht); omega
        · omega)
  rw [cX, cY, cS] at hnA hnB
  -- positions in the progressions
  have posX : ∀ x ∈ X, ∃ i : ℕ, i < nA ∧ f x = a₀ + i * g₀ := fun x hx => by
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp (hXs (Finset.mem_image_of_mem f hx))
    exact ⟨i, Finset.mem_range.mp hi, e.symm⟩
  have posY : ∀ y ∈ Y, ∃ j : ℕ, j < nB ∧ g y = b₀ + j * g₀ := fun y hy => by
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp (hYs (Finset.mem_image_of_mem g hy))
    exact ⟨j, Finset.mem_range.mp hj, e.symm⟩
  set f' : ZMod p → ℤ := fun x => (f x - a₀) / g₀ with hf'
  set g' : ZMod p → ℤ := fun y => (g y - b₀) / g₀ with hg'
  have ef : ∀ x ∈ X, f x = a₀ + f' x * g₀ := fun x hx => by
    obtain ⟨i, -, e⟩ := posX x hx
    simp only [hf', e, add_sub_cancel_left, Int.mul_ediv_cancel _ hg₀.ne']
  have eg : ∀ y ∈ Y, g y = b₀ + g' y * g₀ := fun y hy => by
    obtain ⟨j, -, e⟩ := posY y hy
    simp only [hg', e, add_sub_cancel_left, Int.mul_ediv_cancel _ hg₀.ne']
  have rf : ∀ x ∈ X, 0 ≤ f' x ∧ f' x < nA := fun x hx => by
    obtain ⟨i, hi, e⟩ := posX x hx
    simp only [hf', e, add_sub_cancel_left, Int.mul_ediv_cancel _ hg₀.ne']; omega
  have rg : ∀ y ∈ Y, 0 ≤ g' y ∧ g' y < nB := fun y hy => by
    obtain ⟨j, hj, e⟩ := posY y hy
    simp only [hg', e, add_sub_cancel_left, Int.mul_ediv_cancel _ hg₀.ne']; omega
  have h' : IsoPair X Y f' g' := by
    intro x hx x' hx' y hy y' hy'
    rw [h x hx x' hx' y hy y' hy', ef x hx, ef x' hx', eg y hy, eg y' hy']
    constructor
    · intro e; have : (f' x + g' y) * g₀ = (f' x' + g' y') * g₀ := by linarith
      exact mul_right_cancel₀ hg₀.ne' this
    · intro e; rw [show a₀ + f' x * g₀ + (b₀ + g' y * g₀) = a₀ + b₀ + (f' x + g' y) * g₀ by ring,
        e]; ring
  have hf'i : Set.InjOn f' X := fun x hx x' hx' e => hf hx hx' (by rw [ef x hx, ef x' hx', e])
  have hg'i : Set.InjOn g' Y := fun y hy y' hy' e => hg hy hy' (by rw [eg y hy, eg y' hy', e])
  have cX' : (X.image f').card = X.card := Finset.card_image_of_injOn hf'i
  have cY' : (Y.image g').card = Y.card := Finset.card_image_of_injOn hg'i
  have cS' := h'.card_sum
  -- the inverse maps
  set F : ℤ → ZMod p := Function.invFunOn f' X
  set G : ℤ → ZMod p := Function.invFunOn g' Y
  have FX : ∀ x ∈ X, F (f' x) = x := fun x hx => hf'i.leftInvOn_invFunOn hx
  have GY : ∀ y ∈ Y, G (g' y) = y := fun y hy => hg'i.leftInvOn_invFunOn hy
  obtain ⟨β, γ, δ, hβ, hγ⟩ := hR p (X.image f') (Y.image g') (hX.image f') (hY.image g')
    (fun z hz => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact (rf x hx).1)
    (fun z hz => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz; exact (rg y hy).1)
    (fun z hz w hw => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      have := (rf x hx).2; have := (rg y hy).2; omega)
    (by omega) (by omega) (by omega)
    (Rigid.exists_unit_step _ nA
      (fun z hz => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact rf x hx)
      (by rw [cX']; omega))
    (by
      rw [cX', cY', cS']
      split_ifs with ht
      · obtain ⟨t, ht⟩ := ht
        have := hYt (h'.isTranslate hX ht); omega
      · omega)
    F G (fun z hz z' hz' w hw w' hw' e => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hz'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hw'
      rw [FX x hx, FX x' hx', GY y hy, GY y' hy']
      exact (h' x hx x' hx' y hy y' hy').mpr e)
  have hxβ : ∀ x ∈ X, x = β + ((f' x).toNat : ZMod p) * δ := fun x hx => by
    have := hβ (f' x) (Finset.mem_image_of_mem _ hx)
    rw [FX x hx] at this
    have e : (((f' x).toNat : ℕ) : ZMod p) = ((f' x : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (rf x hx).1]
    rw [e]; exact this
  have hyγ : ∀ y ∈ Y, y = γ + ((g' y).toNat : ZMod p) * δ := fun y hy => by
    have := hγ (g' y) (Finset.mem_image_of_mem _ hy)
    rw [GY y hy] at this
    have e : (((g' y).toNat : ℕ) : ZMod p) = ((g' y : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (rg y hy).1]
    rw [e]; exact this
  have hδ : δ ≠ 0 := by
    rintro rfl
    have h2 : 1 < X.card := by omega
    obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp h2
    exact hne (by rw [hxβ x hx, hxβ x' hx']; simp)
  refine ⟨δ, hδ, β, γ, nA, nB, by omega, fun x hx => ?_, fun y hy => ?_⟩
  · refine Finset.mem_image.mpr ⟨(f' x).toNat, Finset.mem_range.mpr ?_, (hxβ x hx).symm⟩
    have := rf x hx; omega
  · refine Finset.mem_image.mpr ⟨(g' y).toNat, Finset.mem_range.mpr ?_, (hyγ y hy).symm⟩
    have := rg y hy; omega

/-- 1.5(b) under `Prop211 p`, `IntThreeKFour` and `PairRigid`. -/
theorem no_integer_iso' (P : Prop211 p) (hI : IntThreeKFour) (hR : PairRigid)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (f g : ZMod p → ℤ) (hf : Set.InjOn f B) (hg : Set.InjOn g C) :
    ¬ (∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, (x + y = x' + y' ↔ f x + g y = f x' + g y')) := by
  intro hiso
  obtain ⟨⟨hA, hB, hC, hav, cA, cB, cC⟩, hns⟩ := h.bad
  set r := trioR A B C with hrdef
  have hr' : r = (p : ℤ) - A.card - B.card - C.card := rfl
  have dA := Port.delta_nonneg r A B C
  have dB := Port.delta_nonneg r B A C
  have dC := Port.delta_nonneg r C A B
  -- `B + C` misses `-A`
  have hAv : (B + C).card + A.card ≤ p := by
    have hdisj : Disjoint (B + C) (A.image (fun x => -x)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hx'
      exact hav w hw y hy z hz (by linear_combination -hwe)
    have h1 := Finset.card_union_of_disjoint hdisj
    have h2 := Finset.card_le_univ ((B + C) ∪ A.image (fun x => -x))
    rw [ZMod.card, h1, Finset.card_image_of_injective _ neg_injective] at h2
    exact h2
  have tB : IsTranslate B C → r + 4 ≤ B.card := fun t => by
    have := Port.delta_eq_one (r := r) (X := B) (Y := A) (Z := C) (Or.inl ⟨by omega, Or.inr t⟩)
    omega
  have tC : IsTranslate C B → r + 4 ≤ C.card := fun t => by
    have := Port.delta_eq_one (r := r) (X := C) (Y := A) (Z := B) (Or.inl ⟨by omega, Or.inr t⟩)
    omega
  apply hns
  apply P A B C ⟨hA, hB, hC, hav, cA, cB, cC⟩
  rcases le_total C.card B.card with hle | hle
  · obtain ⟨δ, hδ, a, b, n, m, hnm, hBs, hCs⟩ := IsoPair.covers hI hR hiso hf hg hB hC hle r
      (by omega) (by omega) (by omega) (fun t => tC (Port.isTranslate_symm t)) (by omega) (by omega) (by omega)
    exact ⟨δ, hδ, a, b, n, m, hnm, hBs, hCs⟩
  · have hiso' : IsoPair C B g f := fun y hy y' hy' x hx x' hx' => by
      rw [add_comm y x, add_comm y' x', add_comm (g y), add_comm (g y')]
      exact hiso x hx x' hx' y hy y' hy'
    obtain ⟨δ, hδ, a, b, n, m, hnm, hCs, hBs⟩ := IsoPair.covers hI hR hiso' hg hf hC hB hle r
      (by omega) (by rw [add_comm]; omega) (by omega) (fun t => tB (Port.isTranslate_symm t))
      (by omega) (by omega) (by rw [add_comm C B]; omega)
    exact ⟨δ, hδ, b, a, m, n, by omega, hBs, hCs⟩


/-- 1.5(b) with the rigidity proved (`Rigid.lean`): only lowdensity theorems remain as hypotheses. -/
theorem no_integer_iso'' (P : Prop211 p) (hI : IntThreeKFour) (hV : VosperHyp)
    {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (f g : ZMod p → ℤ) (hf : Set.InjOn f B) (hg : Set.InjOn g C) :
    ¬ (∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, (x + y = x' + y' ↔ f x + g y = f x' + g y')) :=
  no_integer_iso' P hI (pairRigid_of hI hV) h hr f g hf hg

end Iso

end BridgePlan

#print axioms BridgePlan.no_integer_iso'
#print axioms BridgePlan.no_integer_iso''
