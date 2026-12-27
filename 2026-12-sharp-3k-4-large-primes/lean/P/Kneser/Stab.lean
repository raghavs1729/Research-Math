import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# The stabilizer of a finset in an additive commutative group, as a finset

`Finset.addStab s = {g | g +ᵥ s = s}`, computed inside `s - s`; for nonempty `s` it is the
stabilizer `AddAction.stabilizer G s` (`Finset.coe_addStab`), and for `s = ∅` it is `∅` (so that it
is always a finset, also in infinite groups).

Basic facts used by Kneser's theorem (`P/Kneser/Kneser.lean`): membership, the subgroup
properties, periodicity `s + s.addStab = s`, cosets `x +ᵥ H` of `H = s.addStab`, and the counting
lemma `#(X + H) = #H * #(image of X in G ⧸ H)` (so `#H ∣ #(X + H)`).
-/

open scoped Pointwise

namespace Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {s t X : Finset G} {g x y : G}

/-- The stabilizer of a finset, as a finset (empty for `s = ∅`). -/
def addStab (s : Finset G) : Finset G := (s - s).filter fun g => g +ᵥ s = s

lemma addStab_subset_sub : s.addStab ⊆ s - s := filter_subset _ _

@[simp] lemma addStab_empty : (∅ : Finset G).addStab = ∅ := by simp [addStab]

lemma vadd_finset_eq_iff_subset : g +ᵥ s = s ↔ g +ᵥ s ⊆ s :=
  ⟨fun h => h.le, fun h => eq_of_subset_of_card_le h (by rw [card_vadd_finset])⟩

lemma mem_addStab (hs : s.Nonempty) : g ∈ s.addStab ↔ g +ᵥ s = s := by
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨x, hx⟩ := hs
  have : g + x ∈ s := by rw [← h]; exact vadd_mem_vadd_finset hx
  exact mem_sub.2 ⟨g + x, this, x, hx, by abel⟩

lemma mem_addStab' (hs : s.Nonempty) : g ∈ s.addStab ↔ ∀ x ∈ s, g + x ∈ s := by
  rw [mem_addStab hs, vadd_finset_eq_iff_subset]
  constructor
  · intro h x hx; exact h (vadd_mem_vadd_finset hx)
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := mem_vadd_finset.1 hz
    exact h x hx

lemma zero_mem_addStab (hs : s.Nonempty) : (0 : G) ∈ s.addStab := by
  rw [mem_addStab hs]; simp

lemma add_mem_addStab (hs : s.Nonempty) (hg : g ∈ s.addStab) (hx : x ∈ s.addStab) :
    g + x ∈ s.addStab := by
  rw [mem_addStab hs] at *; rw [add_vadd, hx, hg]

lemma neg_mem_addStab (hs : s.Nonempty) (hg : g ∈ s.addStab) : -g ∈ s.addStab := by
  rw [mem_addStab hs] at *
  conv_lhs => rw [← hg]
  rw [vadd_vadd, neg_add_cancel, zero_vadd]

lemma sub_mem_addStab (hs : s.Nonempty) (hg : g ∈ s.addStab) (hx : x ∈ s.addStab) :
    g - x ∈ s.addStab := by
  rw [sub_eq_add_neg]; exact add_mem_addStab hs hg (neg_mem_addStab hs hx)

lemma addStab_nonempty (hs : s.Nonempty) : s.addStab.Nonempty := ⟨0, zero_mem_addStab hs⟩

/-- The stabilizer as an additive subgroup (for nonempty `s`). -/
def addStabSubgroup (s : Finset G) (hs : s.Nonempty) : AddSubgroup G where
  carrier := s.addStab
  zero_mem' := zero_mem_addStab hs
  add_mem' := add_mem_addStab hs
  neg_mem' := neg_mem_addStab hs

@[simp] lemma mem_addStabSubgroup (hs : s.Nonempty) : g ∈ s.addStabSubgroup hs ↔ g ∈ s.addStab :=
  Iff.rfl

lemma coe_addStab (hs : s.Nonempty) :
    (s.addStab : Set G) = AddAction.stabilizer G s := by
  ext g; simp [mem_addStab hs]

/-- `s` is periodic under its stabilizer. -/
@[simp] lemma add_addStab (s : Finset G) : s + s.addStab = s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  refine subset_antisymm ?_ ?_
  · intro z hz
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_add.1 hz
    rw [add_comm]; exact (mem_addStab' hs).1 hg x hx
  · intro x hx
    exact mem_add.2 ⟨x, hx, 0, zero_mem_addStab hs, add_zero x⟩

lemma addStab_add_addStab (hs : s.Nonempty) : s.addStab + s.addStab = s.addStab := by
  refine subset_antisymm ?_ ?_
  · intro z hz
    obtain ⟨x, hx, g, hg, rfl⟩ := mem_add.1 hz
    exact add_mem_addStab hs hx hg
  · intro x hx
    exact mem_add.2 ⟨x, hx, 0, zero_mem_addStab hs, add_zero x⟩

lemma subset_add_addStab (hs : s.Nonempty) : X ⊆ X + s.addStab := by
  intro x hx; exact mem_add.2 ⟨x, hx, 0, zero_mem_addStab hs, add_zero x⟩

/-- Membership in a coset of the stabilizer. -/
lemma mem_vadd_addStab : y ∈ x +ᵥ s.addStab ↔ y - x ∈ s.addStab := by
  rw [mem_vadd_finset]
  constructor
  · rintro ⟨g, hg, rfl⟩; simpa using hg
  · intro h; exact ⟨y - x, h, by simp⟩

lemma vadd_addStab_eq (hs : s.Nonempty) (h : y ∈ x +ᵥ s.addStab) :
    y +ᵥ s.addStab = x +ᵥ s.addStab := by
  rw [mem_vadd_addStab] at h
  ext z
  rw [mem_vadd_addStab, mem_vadd_addStab]
  constructor
  · intro hz
    have := add_mem_addStab hs hz h
    rwa [show z - y + (y - x) = z - x by abel] at this
  · intro hz
    have := sub_mem_addStab hs hz h
    rwa [show z - x - (y - x) = z - y by abel] at this

lemma self_mem_vadd_addStab (hs : s.Nonempty) : x ∈ x +ᵥ s.addStab := by
  rw [mem_vadd_addStab, sub_self]; exact zero_mem_addStab hs

lemma card_vadd_addStab : #(x +ᵥ s.addStab) = #s.addStab := card_vadd_finset _ _

/-- A coset meeting a set periodic under the stabilizer lies in it. -/
lemma vadd_addStab_subset_of_mem (hX : X + s.addStab = X) (hx : x ∈ X) :
    x +ᵥ s.addStab ⊆ X := by
  rw [← hX]; exact vadd_finset_subset_add hx

/-- `g ∈ stab s` as soon as `g +ᵥ s ⊆ s`. -/
lemma mem_addStab_of_vadd_subset (hs : s.Nonempty) (h : g +ᵥ s ⊆ s) : g ∈ s.addStab :=
  (mem_addStab hs).2 (vadd_finset_eq_iff_subset.2 h)

/-- Translating a set translates nothing in its stabilizer. -/
lemma addStab_vadd (a : G) (s : Finset G) : (a +ᵥ s).addStab = s.addStab := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have has : (a +ᵥ s).Nonempty := hs.vadd_finset
  ext g
  rw [mem_addStab has, mem_addStab hs, vadd_comm g a s]
  constructor
  · intro h
    have := congrArg (fun t => -a +ᵥ t) h
    simpa [vadd_vadd] using this
  · intro h; rw [h]

/-! ### Counting cosets -/

section Quotient

variable (K : AddSubgroup G) {H : Finset G}

/-- If the finset `H` is the subgroup `K`, then `#(X + H) = #H * #(X mod K)`. -/
lemma card_add_eq_mul_card_image [DecidableEq (G ⧸ K)] (hH : (H : Set G) = K) (X : Finset G) :
    #(X + H) = #H * #(X.image (QuotientAddGroup.mk' K)) := by
  set φ := QuotientAddGroup.mk' K
  have himg : (X + H).image φ = X.image φ := by
    ext q
    simp only [mem_image, mem_add]
    constructor
    · rintro ⟨_, ⟨x, hx, h, hh, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have : h ∈ K := by rw [← SetLike.mem_coe, ← hH]; exact hh
      simp [φ, this]
    · rintro ⟨x, hx, rfl⟩
      have h0 : (0 : G) ∈ H := by rw [← mem_coe, hH]; exact K.zero_mem
      exact ⟨x, ⟨x, hx, 0, h0, add_zero x⟩, rfl⟩
  have hmaps : ((X + H : Finset G) : Set G).MapsTo φ (X.image φ) := by
    intro z hz; rw [← himg]; exact mem_image_of_mem φ hz
  rw [card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
  have h0 : (0 : G) ∈ H := by rw [← mem_coe, hH]; exact K.zero_mem
  have : (X + H).filter (fun z => φ z = φ x) = x +ᵥ H := by
    ext z
    simp only [mem_filter, mem_add, mem_vadd_finset]
    constructor
    · rintro ⟨-, hz⟩
      refine ⟨z - x, ?_, by rw [vadd_eq_add]; abel⟩
      rw [← mem_coe, hH]
      have := (QuotientAddGroup.eq (s := K)).1 hz.symm
      simpa [sub_eq_neg_add] using this
    · rintro ⟨h, hh, rfl⟩
      have hK : h ∈ K := by rw [← SetLike.mem_coe, ← hH]; exact hh
      exact ⟨⟨x, hx, h, hh, rfl⟩, by simp [φ, hK]⟩
  rw [this, card_vadd_finset]

lemma card_dvd_card_add (hH : (H : Set G) = K) (X : Finset G) : #H ∣ #(X + H) := by
  classical
  exact ⟨_, card_add_eq_mul_card_image K hH X⟩

end Quotient

lemma card_addStab_dvd (hs : s.Nonempty) (X : Finset G) : #s.addStab ∣ #(X + s.addStab) :=
  card_dvd_card_add (s.addStabSubgroup hs) rfl X

end Finset
