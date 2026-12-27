import P.Reduction.Basic
import P.Reduction.Merge
import P.Reduction.Components
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Arcs of `𝕋` unrolled into a window `(x₀, x₀ + 1)` (used by B1.2)
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Reduction

open Circle

/-- a uniform positive margin below finitely many positive quantities -/
lemma exists_pos_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (hf : ∀ i, P i → 0 < f i) : ∃ γ > 0, ∀ i, P i → γ < f i := by
  classical
  set S := insert (1 : ℝ) ((Finset.univ.filter P).image f)
  have hpos : 0 < S.min' (Finset.insert_nonempty _ _) := by
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ S, x = S.min' (Finset.insert_nonempty _ _) :=
      ⟨_, Finset.min'_mem _ _, rfl⟩
    rw [← hxe]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact hf i (Finset.mem_filter.1 hi).2
  refine ⟨S.min' (Finset.insert_nonempty _ _) / 2, by positivity, fun i hi => ?_⟩
  have : S.min' (Finset.insert_nonempty _ _) ≤ f i :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  linarith

lemma coe_injOn_Ioc (x₀ : ℝ) : InjOn ((↑) : ℝ → 𝕋) (Ioc x₀ (x₀ + 1)) := by
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := coe_eq_coe_iff_int.1 hst
  have h1 : (k : ℝ) < 1 := by rw [← hk]; linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < k := by rw [← hk]; linarith [hs.1, ht.2]
  have : k = 0 := by
    have : k < 1 := by exact_mod_cast h1
    have : -1 < k := by exact_mod_cast h2
    omega
  rw [this, Int.cast_zero] at hk
  linarith

lemma image_Icc_add_int (p q : ℝ) (k : ℤ) :
    ((↑) : ℝ → 𝕋) '' Icc (p + k) (q + k) = ((↑) : ℝ → 𝕋) '' Icc p q := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - k, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      coe_eq_coe_iff_int.2 ⟨-k, by push_cast; ring⟩⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + k, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      coe_eq_coe_iff_int.2 ⟨k, by push_cast; ring⟩⟩

/-- an arc missing `↑x₀` lifts into the window `(x₀, x₀ + 1)` -/
lemma exists_lift {p q x₀ : ℝ}
    (hx₀ : ((x₀ : ℝ) : 𝕋) ∉ ((↑) : ℝ → 𝕋) '' Icc p q) :
    ∃ k : ℤ, x₀ < p + k ∧ q + k < x₀ + 1 := by
  set k := ⌊x₀ - p⌋ + 1
  have hk1 : x₀ < p + k := by
    have := Int.lt_floor_add_one (x₀ - p); simp only [k]; push_cast; linarith
  have hk2 : p + k ≤ x₀ + 1 := by
    have := Int.floor_le (x₀ - p); simp only [k]; push_cast; linarith
  refine ⟨k, hk1, ?_⟩
  by_contra hc
  push Not at hc
  apply hx₀
  refine ⟨x₀ + 1 - k, ⟨by linarith, by linarith⟩, coe_eq_coe_iff_int.2 ⟨-k + 1, by push_cast; ring⟩⟩

lemma image_add_image_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ((↑) : ℝ → 𝕋) '' Icc a b + ((↑) : ℝ → 𝕋) '' Icc c d = ((↑) : ℝ → 𝕋) '' Icc (a + c) (b + d) := by
  rw [← Set.Icc_add_Icc hab hcd]
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by push_cast; rfl⟩

/-- the sum of two finite unions of arcs is the union of the pair sums -/
lemma iUnion_add_iUnion {m n : ℕ} (b e : Fin m → ℝ) (b' e' : Fin n → ℝ) (h : ∀ i, b i ≤ e i)
    (h' : ∀ j, b' j ≤ e' j) :
    (⋃ i, ((↑) : ℝ → 𝕋) '' Icc (b i) (e i)) + (⋃ j, ((↑) : ℝ → 𝕋) '' Icc (b' j) (e' j)) =
      ⋃ i, ⋃ j, ((↑) : ℝ → 𝕋) '' Icc (b i + b' j) (e i + e' j) := by
  rw [Set.iUnion_add]
  refine iUnion_congr fun i => ?_
  rw [Set.add_iUnion]
  exact iUnion_congr fun j => image_add_image_Icc (h i) (h' j)

/-- the image of a separated family of intervals in a window: disjoint arcs -/
lemma disjoint_image_of_sep {x₀ : ℝ} {x y : ℝ × ℝ}
    (hx : x₀ < x.1 ∧ x.2 < x₀ + 1) (hy : x₀ < y.1 ∧ y.2 < x₀ + 1) (hsep : x.2 < y.1 ∨ y.2 < x.1) :
    Disjoint (((↑) : ℝ → 𝕋) '' Icc x.1 x.2) (((↑) : ℝ → 𝕋) '' Icc y.1 y.2) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
  have := coe_injOn_Ioc x₀ ⟨by linarith [ht.1, hy.1], by linarith [ht.2, hy.2]⟩
    ⟨by linarith [hs.1, hx.1], by linarith [hs.2, hx.2]⟩ hts
  subst this
  rcases hsep with h | h <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- volume of the image of a separated family of intervals in a window -/
lemma volume_biUnion_image {x₀ : ℝ} (R : Finset (ℝ × ℝ)) (hle : ∀ x ∈ R, x.1 ≤ x.2)
    (hwin : ∀ x ∈ R, x₀ < x.1 ∧ x.2 < x₀ + 1)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → x.2 < y.1 ∨ y.2 < x.1) :
    volume (⋃ x ∈ R, ((↑) : ℝ → 𝕋) '' Icc x.1 x.2) = ENNReal.ofReal (∑ x ∈ R, (x.2 - x.1)) := by
  rw [measure_biUnion_finset (fun x hx y hy hxy => disjoint_image_of_sep (hwin x hx) (hwin y hy)
    (hsep x hx y hy hxy)) (fun x _ => (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet),
    ENNReal.ofReal_sum_of_nonneg (fun x hx => sub_nonneg.2 (hle x hx))]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := CirclePlan.volume_arc (N := 1) x.1 (x.2 - x.1) (sub_nonneg.2 (hle x hx))
    (by linarith [hwin x hx])
  simpa [CirclePlan.arc] using this

end Reduction
