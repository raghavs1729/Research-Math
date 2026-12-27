import P.Kneser.StripHoles

/-!
# The middle columns and the injection of holes (finite/strip.md l.105–125)

Setting: `A ⊆ [0, M] × F` with `(0, f₀), (M, f₁) ∈ A`, `B ⊆ [0, N] × F`, `N ≤ M`, and
`|F|·M < μA + μB` (raw units).

* `middle_full`: every column `x ∈ [N, M]` lies in `A + B`.
* `holes_off_LR_le`: with `L` (resp. `R`) the abscissae `x ∈ [0, N]` with a sheet missing from
  `A + B` at `x` (resp. at `M + x`), if `L ∩ R = ∅` then the holes of `B` over `[0, N] \ (L ∪ R)`
  have mass at most `μ(A + B) − μB − |F|·M` (each hole of the sum strip is a translate of a hole of
  `B` over `L` or over `R`).
-/

open MeasureTheory Set Pointwise

noncomputable section

namespace CirclePlan

open scoped Finset

variable {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
lemma stripSlice_add_subset {A B : Set (ℝ × F)} {M N : ℝ} (hAI : ∀ e, stripSlice A e ⊆ Icc 0 M)
    (hBI : ∀ e, stripSlice B e ⊆ Icc 0 N) (e : F) : stripSlice (A + B) e ⊆ Icc 0 (M + N) := by
  rw [stripSlice_add]
  refine iUnion_subset fun g => ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h1 := hAI g hx
  have h2 := hBI _ hy
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- the columns over `[N, M]` are full -/
theorem middle_full {A B : Set (ℝ × F)} (hA : IsStripArcUnion A) (hB : IsStripArcUnion B)
    {M N : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (hAI : ∀ e, stripSlice A e ⊆ Icc 0 M)
    (hBI : ∀ e, stripSlice B e ⊆ Icc 0 N)
    (hM : (Fintype.card F : ℝ) * M < rawMass A + rawMass B) {x : ℝ} (hx : x ∈ Icc N M) (e : F) :
    (x, e) ∈ A + B := by
  have hAm : ∀ e, MeasurableSet (stripSlice A e) :=
    fun e => (isCompact_stripSlice_of hA e).isClosed.measurableSet
  have hBm : ∀ e, MeasurableSet (stripSlice B e) :=
    fun e => (isCompact_stripSlice_of hB e).isClosed.measurableSet
  by_contra hxe
  have h := hole_reflection hAm hBm hxe 0 N hN
  have h1 : holes A (Icc (x - 0 - N) (x - 0)) ≤ holes A (Icc 0 M) :=
    holes_mono A (Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2]))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [holes_Icc_eq hAm (by linarith) hAI] at h1
  rw [zero_add, holes_Icc_eq hBm hN hBI] at h
  linarith

/-- the abscissae with a missing sheet, on the left -/
def leftMissing (T : Set (ℝ × F)) (N : ℝ) : Set ℝ := {x ∈ Icc 0 N | ∃ e, (x, e) ∉ T}

/-- the abscissae `y` with a missing sheet at `M + y`, on the right -/
def rightMissing (T : Set (ℝ × F)) (M N : ℝ) : Set ℝ := {y ∈ Icc 0 N | ∃ e, (M + y, e) ∉ T}

omit [AddCommGroup F] [DecidableEq F] in
lemma measurableSet_leftMissing {T : Set (ℝ × F)} (hT : ∀ e, MeasurableSet (stripSlice T e))
    (N : ℝ) : MeasurableSet (leftMissing T N) := by
  have : leftMissing T N = Icc 0 N ∩ ⋃ e, (stripSlice T e)ᶜ := by
    ext x; simp [leftMissing, stripSlice]
  rw [this]
  exact measurableSet_Icc.inter (MeasurableSet.iUnion fun e => (hT e).compl)

omit [AddCommGroup F] [DecidableEq F] in
lemma measurableSet_rightMissing {T : Set (ℝ × F)} (hT : ∀ e, MeasurableSet (stripSlice T e))
    (M N : ℝ) : MeasurableSet (rightMissing T M N) := by
  have : rightMissing T M N = Icc 0 N ∩ ⋃ e, ((fun y => M + y) ⁻¹' stripSlice T e)ᶜ := by
    ext x; simp [rightMissing, stripSlice]
  rw [this]
  exact measurableSet_Icc.inter (MeasurableSet.iUnion fun e =>
    ((hT e).preimage (measurable_const_add M)).compl)

lemma toReal_volume_split {H L R : Set ℝ} (hHm : MeasurableSet H) (hL : MeasurableSet L)
    (hR : MeasurableSet R) (hLR : Disjoint L R) (hH : volume H ≠ ⊤) :
    (volume H).toReal = (volume (H ∩ L)).toReal + (volume (H ∩ R)).toReal +
      (volume (H \ (L ∪ R))).toReal := by
  have f : ∀ S ⊆ H, volume S ≠ ⊤ := fun S hS => ne_top_of_le_ne_top hH (measure_mono hS)
  have e1 : H = (H ∩ L) ∪ ((H ∩ R) ∪ (H \ (L ∪ R))) := by
    ext x; by_cases h1 : x ∈ L <;> by_cases h2 : x ∈ R <;> simp [h1, h2]
  have d1 : Disjoint (H ∩ L) ((H ∩ R) ∪ (H \ (L ∪ R))) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx' with h | h
    · exact Set.disjoint_left.1 hLR hx.2 h.2
    · exact h.2 (Or.inl hx.2)
  have d2 : Disjoint (H ∩ R) (H \ (L ∪ R)) :=
    Set.disjoint_left.2 fun x hx hx' => hx'.2 (Or.inr hx.2)
  conv_lhs => rw [e1]
  rw [measure_union' d1 (hHm.inter hL), measure_union' d2 (hHm.inter hR),
    ENNReal.toReal_add (f _ inter_subset_left) (ENNReal.add_ne_top.2
      ⟨f _ inter_subset_left, f _ sdiff_subset⟩),
    ENNReal.toReal_add (f _ inter_subset_left) (f _ sdiff_subset)]
  ring

/-- **Injection of holes**: the holes of `B` off `L ∪ R` have mass at most `s − b − |F|M`. -/
theorem holes_off_LR_le {A B : Set (ℝ × F)} (hA : IsStripArcUnion A) (hB : IsStripArcUnion B)
    {M N : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) {f₀ f₁ : F} (h0 : ((0 : ℝ), f₀) ∈ A) (h1 : (M, f₁) ∈ A)
    (hAI : ∀ e, stripSlice A e ⊆ Icc 0 M) (hBI : ∀ e, stripSlice B e ⊆ Icc 0 N)
    (hM : (Fintype.card F : ℝ) * M < rawMass A + rawMass B)
    (hLR : Disjoint (leftMissing (A + B) N) (rightMissing (A + B) M N)) :
    ∑ g, (volume ((Icc 0 N \ stripSlice B g) \
      (leftMissing (A + B) N ∪ rightMissing (A + B) M N))).toReal ≤
      rawMass (A + B) - rawMass B - Fintype.card F * M := by
  set T := A + B
  set L := leftMissing T N
  set R := rightMissing T M N
  have hTm : ∀ e, MeasurableSet (stripSlice T e) :=
    fun e => (isCompact_stripSlice_add hA hB e).isClosed.measurableSet
  have hBm : ∀ e, MeasurableSet (stripSlice B e) :=
    fun e => (isCompact_stripSlice_of hB e).isClosed.measurableSet
  have hLm : MeasurableSet L := measurableSet_leftMissing hTm N
  have hRm : MeasurableSet R := measurableSet_rightMissing hTm M N
  have hfin : ∀ (S : Set ℝ) (a b : ℝ), S ⊆ Icc a b → volume S ≠ ⊤ := fun S a b h =>
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono h)
  set H : F → Set ℝ := fun g => Icc 0 N \ stripSlice B g
  have hHsub : ∀ g, H g ⊆ Icc 0 N := fun g => sdiff_subset
  -- each hole of the sum strip comes from a hole of `B` over `L` or over `R`
  have hper : ∀ e, (volume (Icc 0 (M + N) \ stripSlice T e)).toReal ≤
      (volume (H (e - f₀) ∩ L)).toReal + (volume (H (e - f₁) ∩ R)).toReal := by
    intro e
    have hsub : Icc 0 (M + N) \ stripSlice T e ⊆ (H (e - f₀) ∩ L) ∪ (M +ᵥ (H (e - f₁) ∩ R)) := by
      rintro x ⟨⟨hx0, hx1⟩, hxT⟩
      by_cases hxN : x ≤ N
      · refine Or.inl ⟨⟨⟨hx0, hxN⟩, fun hB' => hxT ?_⟩, ⟨hx0, hxN⟩, e, hxT⟩
        have := Set.add_mem_add h0 hB'
        simpa [stripSlice, T] using this
      · by_cases hxM : x ≤ M
        · exact absurd (middle_full hA hB hN hNM hAI hBI hM ⟨(not_le.1 hxN).le, hxM⟩ e) hxT
        · refine Or.inr ⟨x - M, ⟨⟨⟨by linarith, by linarith⟩, fun hB' => hxT ?_⟩,
            ⟨by linarith, by linarith⟩, e, ?_⟩, by simp [vadd_eq_add]⟩
          · have := Set.add_mem_add h1 hB'
            simpa [stripSlice, T] using this
          · simpa [stripSlice] using hxT
    have f1 : volume (H (e - f₀) ∩ L) ≠ ⊤ :=
      hfin _ 0 N (fun x hx => hHsub (e - f₀) hx.1)
    have f2 : volume (H (e - f₁) ∩ R) ≠ ⊤ :=
      hfin _ 0 N (fun x hx => hHsub (e - f₁) hx.1)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f1, f2⟩)
      ((measure_mono hsub).trans ((measure_union_le _ _).trans
        (le_of_eq (by rw [show volume (M +ᵥ (H (e - f₁) ∩ R)) = volume (H (e - f₁) ∩ R) from
          measure_vadd _ _ _]))))
    rwa [ENNReal.toReal_add f1 f2] at this
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hper e
  rw [Finset.sum_add_distrib] at hsum
  have r0 : ∑ e, (volume (H (e - f₀) ∩ L)).toReal = ∑ g, (volume (H g ∩ L)).toReal :=
    Fintype.sum_equiv (Equiv.subRight f₀) _ _ (fun _ => rfl)
  have r1 : ∑ e, (volume (H (e - f₁) ∩ R)).toReal = ∑ g, (volume (H g ∩ R)).toReal :=
    Fintype.sum_equiv (Equiv.subRight f₁) _ _ (fun _ => rfl)
  rw [r0, r1] at hsum
  have hT : (∑ e, (volume (Icc 0 (M + N) \ stripSlice T e)).toReal) =
      Fintype.card F * (M + N - 0) - rawMass T :=
    holes_Icc_eq hTm (by linarith) (stripSlice_add_subset hAI hBI)
  have hBh : (∑ g, (volume (H g)).toReal) = Fintype.card F * (N - 0) - rawMass B :=
    holes_Icc_eq hBm hN hBI
  have hsplit : ∀ g, (volume (H g)).toReal = (volume (H g ∩ L)).toReal +
      (volume (H g ∩ R)).toReal + (volume (H g \ (L ∪ R))).toReal := fun g =>
    toReal_volume_split (measurableSet_Icc.diff (hBm g)) hLm hRm hLR (hfin _ 0 N (hHsub g))
  rw [Finset.sum_congr rfl fun g _ => hsplit g, Finset.sum_add_distrib, Finset.sum_add_distrib]
    at hBh
  rw [hT] at hsum
  linarith

end CirclePlan
