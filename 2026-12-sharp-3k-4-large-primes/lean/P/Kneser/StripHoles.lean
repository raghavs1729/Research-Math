import P.Kneser.StripMult
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Holes over intervals (for finite/strip.md l.103–154)

`holes X J = Σ_e μ(J \ X_e)` (raw units). Facts: union/intersection identity, monotonicity, the
value on a strip containing `X`, Lipschitz continuity in the endpoints, and the reflection
inequality: if `(x, e) ∉ A + B` then for an interval `J = [b, b + ℓ]`,
`|F|·ℓ ≤ holes A (x − J) + holes B J`.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

open scoped Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

/-- the hole mass of `X` over `J` -/
def holes (X : Set (ℝ × F)) (J : Set ℝ) : ℝ := ∑ e, (volume (J \ stripSlice X e)).toReal

omit [AddCommGroup F] [DecidableEq F] in
lemma holes_nonneg (X : Set (ℝ × F)) (J : Set ℝ) : 0 ≤ holes X J :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

omit [AddCommGroup F] [DecidableEq F] in
lemma holes_mono (X : Set (ℝ × F)) {J J' : Set ℝ} (h : J ⊆ J') (hJ' : volume J' ≠ ⊤) :
    holes X J ≤ holes X J' :=
  Finset.sum_le_sum fun _ _ => ENNReal.toReal_mono (ne_top_of_le_ne_top hJ' (measure_mono sdiff_subset))
    (measure_mono (sdiff_subset_sdiff_left h))

omit [AddCommGroup F] [DecidableEq F] in
lemma holes_union_add_inter {X : Set (ℝ × F)} (hX : ∀ e, MeasurableSet (stripSlice X e))
    {J₁ J₂ : Set ℝ} (h₂ : MeasurableSet J₂) (hf₁ : volume J₁ ≠ ⊤) (hf₂ : volume J₂ ≠ ⊤) :
    holes X (J₁ ∪ J₂) + holes X (J₁ ∩ J₂) = holes X J₁ + holes X J₂ := by
  unfold holes
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have f1 : volume (J₁ \ stripSlice X e) ≠ ⊤ := ne_top_of_le_ne_top hf₁ (measure_mono sdiff_subset)
  have f2 : volume (J₂ \ stripSlice X e) ≠ ⊤ := ne_top_of_le_ne_top hf₂ (measure_mono sdiff_subset)
  have fu : volume ((J₁ ∪ J₂) \ stripSlice X e) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_union_le _ _ |>.trans_lt
      (ENNReal.add_lt_top.2 ⟨hf₁.lt_top, hf₂.lt_top⟩)).ne (measure_mono sdiff_subset)
  have fi : volume ((J₁ ∩ J₂) \ stripSlice X e) ≠ ⊤ :=
    ne_top_of_le_ne_top hf₁ (measure_mono (sdiff_subset.trans inter_subset_left))
  have hi : (J₁ ∩ J₂) \ stripSlice X e = (J₁ \ stripSlice X e) ∩ (J₂ \ stripSlice X e) := by
    ext y; simp only [mem_sdiff, mem_inter_iff]; tauto
  rw [← ENNReal.toReal_add fu fi, ← ENNReal.toReal_add f1 f2, union_diff_distrib, hi,
    measure_union_add_inter _ (h₂.diff (hX e))]

omit [AddCommGroup F] [DecidableEq F] in
/-- on a strip `[a, b]` containing `X`, the holes are the complement of the mass -/
lemma holes_Icc_eq {X : Set (ℝ × F)} (hX : ∀ e, MeasurableSet (stripSlice X e)) {a b : ℝ}
    (hab : a ≤ b) (hXI : ∀ e, stripSlice X e ⊆ Icc a b) :
    holes X (Icc a b) = Fintype.card F * (b - a) - rawMass X := by
  unfold holes rawMass
  have : ∀ e, (volume (Icc a b \ stripSlice X e)).toReal = (b - a) - (volume (stripSlice X e)).toReal := by
    intro e
    rw [measure_sdiff (hXI e) (hX e).nullMeasurableSet
      (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono (hXI e))),
      ENNReal.toReal_sub_of_le (measure_mono (hXI e)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top),
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

omit [AddCommGroup F] [DecidableEq F] in
/-- holes over a null set vanish; holes over sets differing by a null set agree -/
lemma holes_le_of_subset_union_null (X : Set (ℝ × F)) {J J' Z : Set ℝ} (h : J ⊆ J' ∪ Z)
    (hZ : volume Z = 0) (hJ' : volume J' ≠ ⊤) : holes X J ≤ holes X J' := by
  refine Finset.sum_le_sum fun e _ => ?_
  have hfin : volume (J' \ stripSlice X e) ≠ ⊤ := ne_top_of_le_ne_top hJ' (measure_mono sdiff_subset)
  refine ENNReal.toReal_mono hfin ?_
  calc volume (J \ stripSlice X e) ≤ volume ((J' \ stripSlice X e) ∪ Z) := by
        refine measure_mono fun x hx => ?_
        rcases h hx.1 with h1 | h1
        · exact Or.inl ⟨h1, hx.2⟩
        · exact Or.inr h1
    _ ≤ volume (J' \ stripSlice X e) + volume Z := measure_union_le _ _
    _ = volume (J' \ stripSlice X e) := by rw [hZ, add_zero]

/-! ### Continuity -/

lemma toReal_volume_Icc_diff_le (S : Set ℝ) {a b b' : ℝ} (hb : b ≤ b') :
    (volume (Icc a b' \ S)).toReal ≤ (volume (Icc a b \ S)).toReal + (b' - b) := by
  have h : Icc a b' \ S ⊆ (Icc a b \ S) ∪ Ioc b b' := by
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    by_cases hxb : x ≤ b
    · exact Or.inl ⟨⟨hx1, hxb⟩, hx3⟩
    · exact Or.inr ⟨not_le.1 hxb, hx2⟩
  have f1 : volume (Icc a b \ S) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, measure_Ioc_lt_top.ne⟩)
    ((measure_mono h).trans (measure_union_le _ _))
  rwa [ENNReal.toReal_add f1 measure_Ioc_lt_top.ne, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by linarith)] at this

lemma toReal_volume_Icc_diff_le' (S : Set ℝ) {a a' b : ℝ} (ha : a' ≤ a) :
    (volume (Icc a' b \ S)).toReal ≤ (volume (Icc a b \ S)).toReal + (a - a') := by
  have h : Icc a' b \ S ⊆ (Icc a b \ S) ∪ Ico a' a := by
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    by_cases hxa : a ≤ x
    · exact Or.inl ⟨⟨hxa, hx2⟩, hx3⟩
    · exact Or.inr ⟨hx1, not_le.1 hxa⟩
  have f1 : volume (Icc a b \ S) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, measure_Ico_lt_top.ne⟩)
    ((measure_mono h).trans (measure_union_le _ _))
  rwa [ENNReal.toReal_add f1 measure_Ico_lt_top.ne, Real.volume_Ico,
    ENNReal.toReal_ofReal (by linarith)] at this

lemma toReal_volume_Icc_diff_mono (S : Set ℝ) {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (volume (Icc a b \ S)).toReal ≤ (volume (Icc a' b' \ S)).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono sdiff_subset)) (measure_mono (sdiff_subset_sdiff_left (Icc_subset_Icc ha hb)))

omit [AddCommGroup F] [DecidableEq F] in
lemma continuous_holes_right (X : Set (ℝ × F)) (a : ℝ) :
    Continuous fun t => holes X (Icc a t) := by
  unfold holes
  refine continuous_finsetSum _ fun e _ => ?_
  refine (LipschitzWith.of_le_add fun t t' => ?_).continuous
  rcases le_total t t' with h | h
  · exact (toReal_volume_Icc_diff_mono _ le_rfl h).trans (le_add_of_nonneg_right dist_nonneg)
  · have := toReal_volume_Icc_diff_le (a := a) (stripSlice X e) h
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    exact this

omit [AddCommGroup F] [DecidableEq F] in
lemma continuous_holes_left (X : Set (ℝ × F)) (b : ℝ) :
    Continuous fun t => holes X (Icc t b) := by
  unfold holes
  refine continuous_finsetSum _ fun e _ => ?_
  refine (LipschitzWith.of_le_add fun t t' => ?_).continuous
  rcases le_total t t' with h | h
  · have := toReal_volume_Icc_diff_le' (b := b) (stripSlice X e) h
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  · exact (toReal_volume_Icc_diff_mono _ h le_rfl).trans (le_add_of_nonneg_right dist_nonneg)

/-! ### The reflection inequality -/

/-- At a point `(x, e)` missing from `A + B`, the pairs over `x − J` and `J` must use a hole. -/
theorem hole_reflection {A B : Set (ℝ × F)} (hAm : ∀ e, MeasurableSet (stripSlice A e))
    (hBm : ∀ e, MeasurableSet (stripSlice B e)) {x : ℝ} {e : F} (hx : (x, e) ∉ A + B)
    (b ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    Fintype.card F * ℓ ≤ holes A (Icc (x - b - ℓ) (x - b)) + holes B (Icc b (b + ℓ)) := by
  have hg : ∀ g : F, ℓ ≤ (volume (Icc (x - b - ℓ) (x - b) \ stripSlice A (e - g))).toReal +
      (volume (Icc b (b + ℓ) \ stripSlice B g)).toReal := by
    intro g
    set P := Icc (x - b - ℓ) (x - b) ∩ stripSlice A (e - g)
    set Q := x +ᵥ -(Icc b (b + ℓ) ∩ stripSlice B g)
    have hQsub : Q ⊆ Icc (x - b - ℓ) (x - b) := by
      rintro _ ⟨y, ⟨⟨hy1, hy2⟩, -⟩, rfl⟩
      simp only [vadd_eq_add]
      constructor <;> linarith
    have hdisj : Disjoint P Q := by
      refine Set.disjoint_left.2 fun z hzP hzQ => hx ?_
      obtain ⟨y, ⟨-, hy⟩, rfl⟩ := hzQ
      refine ⟨(x +ᵥ y, e - g), hzP.2, (-y, g), hy, ?_⟩
      show (x +ᵥ y, e - g) + (-y, g) = (x, e)
      rw [Prod.mk_add_mk, vadd_eq_add, add_neg_cancel_right, sub_add_cancel]
    have hQvol : volume Q = volume (Icc b (b + ℓ) ∩ stripSlice B g) := by
      rw [measure_vadd, Measure.measure_neg]
    have hPm : MeasurableSet P := measurableSet_Icc.inter (hAm _)
    have hfinI : ∀ c d : ℝ, volume (Icc c d) ≠ ⊤ := fun c d => by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hsum : (volume P).toReal + (volume (Icc b (b + ℓ) ∩ stripSlice B g)).toReal ≤ ℓ := by
      rw [← hQvol, ← ENNReal.toReal_add (ne_top_of_le_ne_top (hfinI _ _) (measure_mono inter_subset_left))
        (ne_top_of_le_ne_top (hfinI _ _) (measure_mono hQsub)), ← measure_union' hdisj hPm]
      have hPQ : P ∪ Q ⊆ Icc (x - b - ℓ) (x - b) := union_subset inter_subset_left hQsub
      have := ENNReal.toReal_mono (hfinI (x - b - ℓ) (x - b)) (measure_mono hPQ)
      rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), show x - b - (x - b - ℓ) = ℓ by ring]
        at this
    -- complements inside the intervals
    have hcA : (volume (Icc (x - b - ℓ) (x - b) \ stripSlice A (e - g))).toReal =
        ℓ - (volume P).toReal := by
      have := measure_sdiff_add_inter (μ := volume) (Icc (x - b - ℓ) (x - b)) (hAm (e - g))
      have h1 := congrArg ENNReal.toReal this
      rw [ENNReal.toReal_add (ne_top_of_le_ne_top (hfinI _ _) (measure_mono sdiff_subset))
        (ne_top_of_le_ne_top (hfinI _ _) (measure_mono inter_subset_left)), Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), show x - b - (x - b - ℓ) = ℓ by ring] at h1
      linarith
    have hcB : (volume (Icc b (b + ℓ) \ stripSlice B g)).toReal =
        ℓ - (volume (Icc b (b + ℓ) ∩ stripSlice B g)).toReal := by
      have := measure_sdiff_add_inter (μ := volume) (Icc b (b + ℓ)) (hBm g)
      have h1 := congrArg ENNReal.toReal this
      rw [ENNReal.toReal_add (ne_top_of_le_ne_top (hfinI _ _) (measure_mono sdiff_subset))
        (ne_top_of_le_ne_top (hfinI _ _) (measure_mono inter_subset_left)), Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), show b + ℓ - b = ℓ by ring] at h1
      linarith
    rw [hcA, hcB]
    linarith
  have hs := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hg g
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib] at hs
  have hre : ∑ g, (volume (Icc (x - b - ℓ) (x - b) \ stripSlice A (e - g))).toReal =
      holes A (Icc (x - b - ℓ) (x - b)) :=
    Fintype.sum_equiv (Equiv.subLeft e) _ _ (fun _ => rfl)
  rw [← hre]
  simp only [holes]
  linarith

end CirclePlan
