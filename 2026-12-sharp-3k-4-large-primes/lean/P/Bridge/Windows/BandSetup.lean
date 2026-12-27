import P.Bridge.Windows.FullBandGrid

/-!
# Bands of a surjective character on the limit group (set-up for 4.2, 4.4–4.6; w5 Step C4 at four)

For the limit group `G` (Haar probability `μ`) and a character `χ` mapping `G` onto `𝕋`:

* `measure_open_pos`: `μ` charges every open set meeting `G`;
* `chi_image_mem_nhds`: `χ` is open on `G` (`χ (V ∩ G)` is a neighbourhood of `χ x`; Baire on `𝕋`);
* `measure_band`: `μ (χ⁻¹ S) = volume S`;
* `band_subset_of_ae`: a closed set containing almost all of an open band contains the closed band;
* `measure_pos_of_regular`: a point of a regular closed `P ⊆ G` in an open set `O` gives `μ (P ∩ O) > 0`
  (w5: "a point of `A` inside an open band has positive mass of `A` in that band").
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

lemma cont_add_c (g : Amb) : Continuous fun x : Amb => x + g := continuous_id.add continuous_const

lemma measure_preimage_add_G (hG : GoodLimit F) {g : Amb} (hg : g ∈ hG.L.G) {S : Set Amb}
    (hS : MeasurableSet S) :
    (hG.L.μ : Measure Amb) ((fun x => x + g) ⁻¹' S) = (hG.L.μ : Measure Amb) S := by
  rw [← Measure.map_apply (measurable_add_const g) hS, hG.L.invariant g hg]

/-- **Haar measure charges open sets meeting `G`.** -/
theorem measure_open_pos (hG : GoodLimit F) {U : Set Amb} (hU : IsOpen U)
    (hne : (U ∩ hG.L.G).Nonempty) : 0 < (hG.L.μ : Measure Amb) U := by
  set μ : Measure Amb := (hG.L.μ : Measure Amb)
  obtain ⟨g₀, hU₀, hG₀⟩ := hne
  set V := (fun x => x + g₀) ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage (cont_add_c g₀)
  have hV0 : (0 : Amb) ∈ V := by simp [hV, hU₀]
  set W : hG.L.G → Set Amb := fun g => (fun x => x + -(g : Amb)) ⁻¹' V
  have hWo : ∀ g, IsOpen (W g) := fun g => hVo.preimage (cont_add_c _)
  have hcov : (hG.L.G : Set Amb) ⊆ ⋃ g, W g := by
    intro x hx; exact mem_iUnion.2 ⟨⟨x, hx⟩, by simp [W, hV0]⟩
  obtain ⟨t, ht⟩ := hG.L.closed.isCompact.elim_finite_subcover W hWo hcov
  have hμV : μ V = μ U := measure_preimage_add_G hG hG₀ hU.measurableSet
  have hμW : ∀ g, μ (W g) = μ U := fun g => by
    rw [← hμV]; exact measure_preimage_add_G hG (hG.L.G.neg_mem g.2) hVo.measurableSet
  have hGμ : μ (hG.L.G : Set Amb) = 1 := by
    rw [measure_congr (ae_eq_univ.2 hG.L.carried), measure_univ]
  by_contra h0
  push Not at h0
  have hU0 : μ U = 0 := le_antisymm h0 bot_le
  have : μ (hG.L.G : Set Amb) ≤ 0 := by
    calc μ (hG.L.G : Set Amb) ≤ μ (⋃ g ∈ t, W g) := measure_mono ht
      _ ≤ ∑ g ∈ t, μ (W g) := measure_biUnion_finset_le t W
      _ = 0 := by simp [hμW, hU0]
  rw [hGμ] at this
  exact absurd this (by norm_num)

/-- **`χ` is open on `G`**: the image of a neighbourhood of `x ∈ G`, cut with `G`, is a neighbourhood
of `χ x`. -/
theorem chi_image_mem_nhds (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {x : Amb} (hx : x ∈ hG.L.G) {V : Set Amb}
    (hV : V ∈ 𝓝 x) : χ '' (V ∩ hG.L.G) ∈ 𝓝 (χ x) := by
  -- a closed neighbourhood `W'` of `0` with `W' − W' ⊆ (· + x)⁻¹ V`
  have hW : (fun z => z + x) ⁻¹' V ∈ 𝓝 (0 : Amb) :=
    (cont_add_c x).continuousAt.preimage_mem_nhds (by simpa using hV)
  have hsub : Tendsto (fun p : Amb × Amb => p.1 - p.2) (𝓝 (0, 0)) (𝓝 0) :=
    continuous_sub.tendsto' ((0 : Amb), (0 : Amb)) 0 (by simp)
  obtain ⟨W₂, hW₂, W₃, hW₃, hW23⟩ := mem_nhds_prod_iff.1 (hsub hW)
  obtain ⟨W', ⟨hW', hW'c⟩, hW'sub⟩ := (closed_nhds_basis (0 : Amb)).mem_iff.1
    (inter_mem hW₂ hW₃)
  have hdiff : ∀ a ∈ W', ∀ b ∈ W', a - b + x ∈ V := by
    intro a ha b hb
    have := hW23 (mk_mem_prod (hW'sub ha).1 (hW'sub hb).2)
    simpa using this
  -- finitely many translates of `int W'` cover `G`
  set T : hG.L.G → Set Amb := fun g => (fun z => z + -(g : Amb)) ⁻¹' interior W'
  have hTo : ∀ g, IsOpen (T g) := fun g => isOpen_interior.preimage (cont_add_c _)
  have hcov : (hG.L.G : Set Amb) ⊆ ⋃ g, T g := by
    intro z hz
    exact mem_iUnion.2 ⟨⟨z, hz⟩, by simpa [T] using mem_interior_iff_mem_nhds.2 hW'⟩
  obtain ⟨t, ht⟩ := hG.L.closed.isCompact.elim_finite_subcover T hTo hcov
  -- the closed images cover `𝕋`; one has an interior point (Baire)
  set f : t → Set 𝕋 := fun g =>
    χ '' (hG.L.G ∩ (fun z => z + -((g : hG.L.G) : Amb)) ⁻¹' W')
  have hfc : ∀ g, IsClosed (f g) := fun g =>
    ((hG.L.closed.inter (hW'c.preimage (cont_add_c _))).isCompact.image
      χ.continuous).isClosed
  have hfu : ⋃ g, f g = univ := by
    apply eq_univ_of_forall
    intro s
    obtain ⟨z, hz, rfl⟩ := hsurj s
    obtain ⟨g, hg, hzg⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion.2 ⟨⟨g, hg⟩, z, ⟨hz, show z + -(g : Amb) ∈ W' from
      interior_subset (show z + -(g : Amb) ∈ interior W' from hzg)⟩, rfl⟩
  have : Nonempty t := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hfu ▸ mem_univ (0 : 𝕋)
    obtain ⟨g, -⟩ := mem_iUnion.1 this
    exact h.elim g
  obtain ⟨g, s, hs⟩ := nonempty_interior_of_iUnion_of_closed hfc hfu
  obtain ⟨y, ⟨hyG, hyW⟩, rfl⟩ := interior_subset hs
  -- translate the interior point to `χ x`
  have hN : (fun u => u - (χ x - χ y)) ⁻¹' interior (f g) ∈ 𝓝 (χ x) :=
    (isOpen_interior.preimage (continuous_sub_right _)).mem_nhds (by simpa using hs)
  refine mem_of_superset hN ?_
  intro u hu
  obtain ⟨z, ⟨hzG, hzW⟩, hz⟩ := interior_subset hu
  refine ⟨x - y + z, ⟨?_, ?_⟩, ?_⟩
  · have := hdiff _ hzW _ hyW
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  · exact hG.L.G.add_mem (hG.L.G.sub_mem hx hyG) hzG
  · simp only [map_add, map_sub, hz]; abel

/-- **Measure of a band.** -/
theorem measure_band (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {S : Set 𝕋} (hS : MeasurableSet S) :
    (hG.L.μ : Measure Amb) (χ ⁻¹' S) = volume S := by
  rw [← map_eq_volume hG χ hsurj, Measure.map_apply (show Measurable (χ : Amb → 𝕋) from χ.continuous.measurable) hS]

/-- A closed set containing almost all of an open set contains its points in `G`. -/
theorem subset_of_ae (hG : GoodLimit F) {P O : Set Amb} (hP : IsClosed P) (hO : IsOpen O)
    (h : (hG.L.μ : Measure Amb) (O \ P) = 0) : O ∩ hG.L.G ⊆ P := by
  intro x ⟨hxO, hxG⟩
  by_contra hxP
  have := measure_open_pos hG (hO.inter hP.isOpen_compl) ⟨x, ⟨hxO, hxP⟩, hxG⟩
  rw [← sdiff_eq] at this
  exact absurd h this.ne'

/-- Closures of bands: `G ∩ χ⁻¹ (closure J) ⊆ closure (G ∩ χ⁻¹ J)`. -/
theorem band_closure (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (J : Set 𝕋) :
    (hG.L.G : Set Amb) ∩ χ ⁻¹' closure J ⊆ closure ((hG.L.G : Set Amb) ∩ χ ⁻¹' J) := by
  rintro x ⟨hxG, hxJ⟩
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨_, ⟨z, ⟨hzV, hzG⟩, rfl⟩, hzJ⟩ :=
    mem_closure_iff_nhds.1 hxJ _ (chi_image_mem_nhds hG χ hsurj hxG hV)
  exact ⟨z, hzV, hzG, hzJ⟩

/-- **A closed set containing almost all of an open band contains the closed band** (w5). -/
theorem band_subset_of_ae (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hP : IsClosed P) {J : Set 𝕋}
    (hJ : IsOpen J) (h : (hG.L.μ : Measure Amb) (χ ⁻¹' J \ P) = 0) :
    (hG.L.G : Set Amb) ∩ χ ⁻¹' closure J ⊆ P := by
  refine (band_closure hG χ hsurj J).trans (closure_minimal ?_ hP)
  rw [inter_comm]
  exact subset_of_ae hG hP (hJ.preimage χ.continuous) h

/-- **A point of a regular closed `P ⊆ G` in an open set `O` gives positive mass to `P ∩ O`.** -/
theorem measure_pos_of_regular (hG : GoodLimit F) {P : Set Amb}
    (hreg : IsRegularClosed (rel hG.L.G P)) (hPG : P ⊆ hG.L.G) {O : Set Amb} (hO : IsOpen O)
    {x : Amb} (hx : x ∈ P ∩ O) : 0 < (hG.L.μ : Measure Amb) (P ∩ O) := by
  set μ : Measure Amb := (hG.L.μ : Measure Amb)
  have hx' : (⟨x, hPG hx.1⟩ : hG.L.G) ∈ closure (interior (rel hG.L.G P)) := by
    rw [hreg]; exact hx.1
  obtain ⟨⟨y, hyG⟩, hyO, hyI⟩ := mem_closure_iff_nhds.1 hx' _
    ((hO.preimage continuous_subtypeVal).mem_nhds hx.2)
  have hIo : IsOpen (interior (rel hG.L.G P) ∩ Subtype.val ⁻¹' O) :=
    isOpen_interior.inter (hO.preimage continuous_subtypeVal)
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hIo
  have hsub : U ∩ hG.L.G ⊆ P ∩ O := by
    rintro z ⟨hzU, hzG⟩
    have : (⟨z, hzG⟩ : hG.L.G) ∈ interior (rel hG.L.G P) ∩ Subtype.val ⁻¹' O := by
      rw [← hUeq]; exact hzU
    exact ⟨(interior_subset this.1 : (⟨z, hzG⟩ : hG.L.G) ∈ rel hG.L.G P), this.2⟩
  have hyU : y ∈ U := by
    have : (⟨y, hyG⟩ : hG.L.G) ∈ interior (rel hG.L.G P) ∩ Subtype.val ⁻¹' O := ⟨hyI, hyO⟩
    rw [← hUeq] at this; exact this
  have hpos := measure_open_pos hG hU ⟨y, hyU, hyG⟩
  have hGc : μ (hG.L.G : Set Amb)ᶜ = 0 := hG.L.carried
  calc 0 < μ U := hpos
    _ = μ (U ∩ hG.L.G) := (measure_inter_conull' (measure_mono_null (fun z hz => hz.2) hGc)).symm
    _ ≤ μ (P ∩ O) := measure_mono hsub

end BridgePlan.Windows
