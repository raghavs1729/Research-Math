import P.Circle.Defs
import Mathlib.Data.Fin.Tuple.Sort

/-!
# QB/ArcSort — pairwise disjoint arcs of `𝕋` as an `ArcList` (standing data SD1, bridge Q40)

Given `m` pairwise disjoint closed arcs `[c i, c i + ℓ i]` of `𝕋 = ℝ/ℤ` with `0 < ℓ i < 1`, reduce the
starts into `[0, 1)` and sort them (`Tuple.sort`): the result is an `ArcList m` whose arcs are the given
ones, up to a permutation `σ` and integer shifts of the lifts. This is the "choose lifts with starts in
`[0,1)`, keep the cyclic order" step of QUARTER.md l.23–26.
-/

open Set

noncomputable section

namespace Circle.QB

/-- an integer shift does not move a point of `𝕋` -/
lemma coe_add_int (x : ℝ) (k : ℤ) : ((x + k : ℝ) : 𝕋) = (x : 𝕋) := by
  rw [AddCircle.coe_add]
  have : ((k : ℝ) : 𝕋) = 0 := (AddCircle.coe_eq_zero_iff (1:ℝ)).2 ⟨k, by simp⟩
  rw [this, add_zero]

/-- the closed arc of `𝕋` from `c` of length `ℓ` -/
def tarc (c ℓ : ℝ) : Set 𝕋 := ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ)

/-- the open arc of `𝕋` from `c` of length `ℓ` -/
def tarcO (c ℓ : ℝ) : Set 𝕋 := ((↑) : ℝ → 𝕋) '' Ioo c (c + ℓ)

lemma tarc_shift (c ℓ : ℝ) (k : ℤ) :
    ((↑) : ℝ → 𝕋) '' Icc (c + k) (c + ℓ + k) = tarc c ℓ := by
  ext y; constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x - k, ⟨by linarith, by linarith⟩, by
      rw [← coe_add_int (x - k) k]; ring_nf⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x + k, ⟨by linarith, by linarith⟩, coe_add_int x k⟩

lemma tarcO_shift (c ℓ : ℝ) (k : ℤ) :
    ((↑) : ℝ → 𝕋) '' Ioo (c + k) (c + ℓ + k) = tarcO c ℓ := by
  ext y; constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x - k, ⟨by linarith, by linarith⟩, by
      rw [← coe_add_int (x - k) k]; ring_nf⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x + k, ⟨by linarith, by linarith⟩, coe_add_int x k⟩

/-- **Sorting.** Pairwise disjoint closed arcs of length in `(0,1)` form an `ArcList`. -/
theorem exists_arcList {m : ℕ} (c ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) (hℓ1 : ∀ i, ℓ i < 1)
    (hdisj : Pairwise fun i j => Disjoint (tarc (c i) (ℓ i)) (tarc (c j) (ℓ j))) :
    ∃ (X : ArcList m) (σ : Equiv.Perm (Fin m)) (k : Fin m → ℤ),
      (∀ i, X.b i = c (σ i) + k i) ∧ (∀ i, X.e i = c (σ i) + ℓ (σ i) + k i) ∧
      (∀ i, 0 ≤ X.b i ∧ X.b i < 1) := by
  set f : Fin m → ℝ := fun i => Int.fract (c i) with hf
  set σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  -- the arc `σ i`, lifted at `f (σ i)`
  have hmem : ∀ i, ∀ x ∈ Icc (f (σ i)) (f (σ i) + ℓ (σ i)), (x : 𝕋) ∈ tarc (c (σ i)) (ℓ (σ i)) := by
    intro i x hx
    rw [← tarc_shift _ _ (-⌊c (σ i)⌋)]
    refine ⟨x, ?_, rfl⟩
    simp only [hf, Int.fract, Int.cast_neg] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have hf01 : ∀ i, 0 ≤ f i ∧ f i < 1 := fun i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  -- a common point of two arcs forces equal indices
  have hsame : ∀ i j, ∀ x : ℝ, (x : 𝕋) ∈ tarc (c (σ i)) (ℓ (σ i)) →
      (x : 𝕋) ∈ tarc (c (σ j)) (ℓ (σ j)) → i = j := by
    intro i j x hi hj
    by_contra hne
    have : σ i ≠ σ j := fun h => hne (σ.injective h)
    exact Set.disjoint_left.1 (hdisj this) hi hj
  refine ⟨⟨fun i => f (σ i), fun i => f (σ i) + ℓ (σ i), fun i => by simp [hℓ], ?_, ?_⟩,
    σ, fun i => -⌊c (σ i)⌋, fun i => ?_, fun i => ?_, fun i => hf01 (σ i)⟩
  · intro i j hij
    by_contra hle
    push Not at hle
    have hb : f (σ i) ≤ f (σ j) := hmono hij.le
    have h1 := hmem i (f (σ j)) ⟨hb, hle⟩
    have h2 := hmem j (f (σ j)) ⟨le_rfl, by linarith [hℓ (σ j)]⟩
    exact absurd (hsame i j _ h1 h2) hij.ne
  · intro i j
    by_contra hle
    push Not at hle
    have h1 : ((f (σ i) + 1 : ℝ) : 𝕋) ∈ tarc (c (σ j)) (ℓ (σ j)) :=
      hmem j _ ⟨by linarith [(hf01 (σ j)).2, (hf01 (σ i)).1], hle⟩
    have h2 : ((f (σ i) + 1 : ℝ) : 𝕋) ∈ tarc (c (σ i)) (ℓ (σ i)) := by
      have := coe_add_int (f (σ i)) 1
      push_cast at this
      rw [this]
      exact hmem i _ ⟨le_rfl, by linarith [hℓ (σ i)]⟩
    have hij := hsame i j _ h2 h1
    subst hij
    linarith [hℓ1 (σ i)]
  · simp only [hf, Int.fract, Int.cast_neg]; ring
  · simp only [hf, Int.fract, Int.cast_neg]; ring

section transfer

variable {m : ℕ} {c ℓ : Fin m → ℝ} (X : ArcList m) (σ : Equiv.Perm (Fin m)) (k : Fin m → ℤ)
  (hb : ∀ i, X.b i = c (σ i) + k i) (he : ∀ i, X.e i = c (σ i) + ℓ (σ i) + k i)
include hb he

lemma toSet_eq_of : X.toSet = ⋃ i, tarc (c i) (ℓ i) := by
  have : ∀ i, ((↑) : ℝ → 𝕋) '' Icc (X.b i) (X.e i) = tarc (c (σ i)) (ℓ (σ i)) := fun i => by
    rw [hb, he, tarc_shift]
  simp only [ArcList.toSet, this]
  exact σ.surjective.iUnion_comp (fun j => tarc (c j) (ℓ j))

lemma interiorSet_eq_of : X.interiorSet = ⋃ i, tarcO (c i) (ℓ i) := by
  have : ∀ i, ((↑) : ℝ → 𝕋) '' Ioo (X.b i) (X.e i) = tarcO (c (σ i)) (ℓ (σ i)) := fun i => by
    rw [hb, he, tarcO_shift]
  simp only [ArcList.interiorSet, this]
  exact σ.surjective.iUnion_comp (fun j => tarcO (c j) (ℓ j))

lemma mass_eq_of : X.mass = ∑ i, ℓ i := by
  have : ∀ i, X.e i - X.b i = ℓ (σ i) := fun i => by rw [hb, he]; ring
  simp only [ArcList.mass, this]
  exact Equiv.sum_comp σ ℓ

end transfer

end Circle.QB
