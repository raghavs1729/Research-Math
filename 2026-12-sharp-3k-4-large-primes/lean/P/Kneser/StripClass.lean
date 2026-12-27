import P.Kneser.StripMult
import P.Kneser.StripCount

/-!
# Classes of sheets, and images as sheet unions of arcs

* `class_sum_ge`: for a homomorphism `c : F →+ G'` and classes `i, j` occupied by `A`, `B`,
  `Σ_{c e = i} μ(A_e) + Σ_{c e = j} μ(B_e) ≤ Σ_{c e = i + j} μ((A+B)_e)` (finite/strip.md l.59–69,
  proved with the sheet of largest mass instead of the random choice).
* `isSheetArcUnion_image`, `sheets_image`: the image of a sheet union of intervals under
  `stripQuot` is a sheet union of arcs, with the image sheets.
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

open scoped Classical Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

/-- the mass of the sheets of `X` in the class `i` of `c` -/
def classMass {G' : Type*} [AddCommGroup G'] (c : F →+ G') (X : Set (ℝ × F)) (i : G') : ℝ :=
  ∑ e ∈ (Finset.univ.filter fun e => c e = i), (volume (stripSlice X e)).toReal

omit [AddCommGroup F] [Fintype F] [DecidableEq F] in
lemma volume_stripSlice_ne_top {X : Set (ℝ × F)} (hX : IsStripArcUnion X) (e : F) :
    volume (stripSlice X e) ≠ ⊤ :=
  (isCompact_stripSlice_of hX e).measure_lt_top.ne

omit [DecidableEq F] in
/-- the sumset inequality for one class pair -/
theorem class_sum_ge {G' : Type*} [AddCommGroup G'] (c : F →+ G') {A B : Set (ℝ × F)}
    (hA : IsStripArcUnion A) (hB : IsStripArcUnion B) {i j : G'}
    (hi : ∃ e, c e = i ∧ (stripSlice A e).Nonempty)
    (hj : ∃ g, c g = j ∧ (stripSlice B g).Nonempty) :
    classMass c A i + classMass c B j ≤ classMass c (A + B) (i + j) := by
  set Ei := Finset.univ.filter fun e => c e = i ∧ (stripSlice A e).Nonempty
  set Gj := Finset.univ.filter fun g => c g = j ∧ (stripSlice B g).Nonempty
  have hEi : Ei.Nonempty := by
    obtain ⟨e, he⟩ := hi; exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  have hGj : Gj.Nonempty := by
    obtain ⟨g, hg⟩ := hj; exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩⟩
  -- empty sheets do not count
  have hAi : classMass c A i = ∑ e ∈ Ei, (volume (stripSlice A e)).toReal := by
    unfold classMass
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : (stripSlice A e).Nonempty
    · simp [he]
    · rw [not_nonempty_iff_eq_empty] at he
      simp [he]
  have hBj : classMass c B j = ∑ g ∈ Gj, (volume (stripSlice B g)).toReal := by
    unfold classMass
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : (stripSlice B g).Nonempty
    · simp [hg]
    · rw [not_nonempty_iff_eq_empty] at hg
      simp [hg]
  -- one sheet pair
  have hpair : ∀ e ∈ Ei, ∀ g ∈ Gj, (volume (stripSlice A e)).toReal +
      (volume (stripSlice B g)).toReal ≤ (volume (stripSlice (A + B) (e + g))).toReal := by
    intro e he g hg
    have he' := (Finset.mem_filter.1 he).2.2
    have hg' := (Finset.mem_filter.1 hg).2.2
    have hsub : stripSlice A e + stripSlice B g ⊆ stripSlice (A + B) (e + g) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Set.add_mem_add (show (x, e) ∈ A from hx) (show (y, g) ∈ B from hy)
    have h1 := volume_add_ge_real (isCompact_stripSlice_of hA e) (isCompact_stripSlice_of hB g) he' hg'
    rw [← ENNReal.toReal_add (volume_stripSlice_ne_top hA e) (volume_stripSlice_ne_top hB g)]
    exact ENNReal.toReal_mono ((isCompact_stripSlice_add hA hB _).measure_lt_top.ne)
      (h1.trans (measure_mono hsub))
  have hT0 : ∀ e', 0 ≤ (volume (stripSlice (A + B) e')).toReal := fun _ => ENNReal.toReal_nonneg
  rw [hAi, hBj]
  rcases le_total #Gj #Ei with hle | hle
  · -- a heaviest sheet of `B`
    obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image Gj (fun g => (volume (stripSlice B g)).toReal) hGj
    have hBle : ∑ g' ∈ Gj, (volume (stripSlice B g')).toReal ≤
        #Ei * (volume (stripSlice B g)).toReal := by
      calc ∑ g' ∈ Gj, (volume (stripSlice B g')).toReal
          ≤ ∑ g' ∈ Gj, (volume (stripSlice B g)).toReal := Finset.sum_le_sum fun g' hg' => hmax g' hg'
        _ = #Gj * (volume (stripSlice B g)).toReal := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ #Ei * (volume (stripSlice B g)).toReal :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle) ENNReal.toReal_nonneg
    have himg : Ei.image (· + g) ⊆ Finset.univ.filter fun e' => c e' = i + j := by
      intro e' he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, (Finset.mem_filter.1 he).2.1, (Finset.mem_filter.1 hg).2.1]
    calc ∑ e ∈ Ei, (volume (stripSlice A e)).toReal + ∑ g' ∈ Gj, (volume (stripSlice B g')).toReal
        ≤ ∑ e ∈ Ei, ((volume (stripSlice A e)).toReal + (volume (stripSlice B g)).toReal) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          linarith
      _ ≤ ∑ e ∈ Ei, (volume (stripSlice (A + B) (e + g))).toReal :=
          Finset.sum_le_sum fun e he => hpair e he g hg
      _ = ∑ e' ∈ Ei.image (· + g), (volume (stripSlice (A + B) e')).toReal :=
          by rw [Finset.sum_image fun _ _ _ _ h => add_right_cancel h]
      _ ≤ classMass c (A + B) (i + j) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun e' _ _ => hT0 e'
  · -- a heaviest sheet of `A`
    obtain ⟨e, he, hmax⟩ := Finset.exists_max_image Ei (fun e => (volume (stripSlice A e)).toReal) hEi
    have hAle : ∑ e' ∈ Ei, (volume (stripSlice A e')).toReal ≤
        #Gj * (volume (stripSlice A e)).toReal := by
      calc ∑ e' ∈ Ei, (volume (stripSlice A e')).toReal
          ≤ ∑ e' ∈ Ei, (volume (stripSlice A e)).toReal := Finset.sum_le_sum fun e' he' => hmax e' he'
        _ = #Ei * (volume (stripSlice A e)).toReal := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ #Gj * (volume (stripSlice A e)).toReal :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle) ENNReal.toReal_nonneg
    have himg : Gj.image (e + ·) ⊆ Finset.univ.filter fun e' => c e' = i + j := by
      intro e' he'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 he'
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, (Finset.mem_filter.1 he).2.1, (Finset.mem_filter.1 hg).2.1]
    calc ∑ e' ∈ Ei, (volume (stripSlice A e')).toReal + ∑ g ∈ Gj, (volume (stripSlice B g)).toReal
        ≤ ∑ g ∈ Gj, ((volume (stripSlice A e)).toReal + (volume (stripSlice B g)).toReal) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          linarith
      _ ≤ ∑ g ∈ Gj, (volume (stripSlice (A + B) (e + g))).toReal :=
          Finset.sum_le_sum fun g hg => hpair e he g hg
      _ = ∑ e' ∈ Gj.image (e + ·), (volume (stripSlice (A + B) e')).toReal :=
          by rw [Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
      _ ≤ classMass c (A + B) (i + j) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun e' _ _ => hT0 e'

omit [DecidableEq F] in
/-- the image of a sheet union of intervals is a sheet union of arcs -/
theorem isSheetArcUnion_image {L : ℝ} {A : Set (ℝ × F)} (hA : IsStripArcUnion A)
    (χ : F →+ AddCircle L) (N : AddSubgroup F) : IsSheetArcUnion L (stripQuot χ N '' A) := by
  intro q
  choose m c ℓ hℓ hA' using hA
  choose c' hc' using fun e => QuotientAddGroup.mk_surjective (χ e)
  let ι := Σ e : {e : F // (e : F ⧸ N) = q}, Fin (m e)
  let eqv := Fintype.equivFin ι
  let g : ι → Set (AddCircle L) := fun z => arc L (c' z.1 + c z.1 z.2) (ℓ z.1 z.2)
  refine ⟨Fintype.card ι, fun k => c' (eqv.symm k).1 + c (eqv.symm k).1 (eqv.symm k).2,
    fun k => ℓ _ (eqv.symm k).2, fun k => hℓ _ _, ?_⟩
  rw [show (⋃ k, arc L (c' (eqv.symm k).1 + c (eqv.symm k).1 (eqv.symm k).2)
      (ℓ _ (eqv.symm k).2)) = ⋃ z, g z from eqv.symm.iSup_comp (g := g), slice_image_stripQuot]
  ext y
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨e, he, _, ⟨x, hx, rfl⟩, rfl⟩
    rw [hA' e, mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨⟨⟨e, he⟩, i⟩, c' e + x, ⟨by linarith [hi.1], by linarith [hi.2]⟩, ?_⟩
    simp only [vadd_eq_add, AddCircle.coe_add, hc']
  · rintro ⟨⟨⟨e, he⟩, i⟩, x, hx, rfl⟩
    refine ⟨e, he, _, ⟨x - c' e, ?_, rfl⟩, ?_⟩
    · rw [hA' e, mem_iUnion]
      exact ⟨i, by linarith [hx.1], by linarith [hx.2]⟩
    · simp only [vadd_eq_add, ← hc', ← AddCircle.coe_add]
      congr 1
      ring

omit [DecidableEq F] in
lemma sheets_image {L : ℝ} (χ : F →+ AddCircle L) (N : AddSubgroup F) (A : Set (ℝ × F)) :
    sheets (stripQuot χ N '' A) =
      (Finset.univ.filter fun e => (stripSlice A e).Nonempty).image
        (QuotientAddGroup.mk : F → F ⧸ N) := by
  ext q
  rw [mem_sheets, slice_image_stripQuot]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy⟩
    simp only [mem_iUnion, exists_prop] at hy
    obtain ⟨e, he, _, ⟨x, hx, rfl⟩, -⟩ := hy
    exact ⟨e, ⟨x, hx⟩, he⟩
  · rintro ⟨e, ⟨x, hx⟩, he⟩
    refine ⟨χ e + (x : AddCircle L), ?_⟩
    simp only [mem_iUnion, exists_prop]
    exact ⟨e, he, _, ⟨x, hx, rfl⟩, rfl⟩

end CirclePlan
