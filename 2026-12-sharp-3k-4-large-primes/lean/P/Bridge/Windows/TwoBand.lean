import P.Bridge.Windows.NoTight

/-!
# The two-band case of "no tight side" (w5 at four), part 1

Two translated cores `X' = Y' = G ∩ θ⁻¹ D₀`, `D₀ = [0,τ] ∪ [τ',L]`, `μ(X+Y) = 3/4`:
`band_sum` (`X' + Y' = G ∩ θ⁻¹ (D₀ + D₀)`), `two_band_ineq` (`τ + L - τ' = 1/4`, `2τ ≤ τ'`,
`τ + L ≤ 2τ'`), `trace_sub_sum` (`K_i + core j = core i + core j`), `gap_arc` (the phases outside
`D₀ + D₀` lie in an arc of the length of the cover of the third core), `three_points`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

variable {F : FailSeq} (hG : GoodLimit F) {χ : ContinuousAddMonoidHom Amb 𝕋}

lemma measureReal_G_inter (S : Set Amb) :
    Measure.real (hG.L.μ : Measure Amb) ((hG.L.G : Set Amb) ∩ S) =
      Measure.real (hG.L.μ : Measure Amb) S := by
  rw [measureReal_def, measureReal_def, inter_comm, measure_inter_G hG]

/-- Phases of sums: `θ (x + y) = θ x + θ y` or `θ x + θ y - 1`. -/
lemma theta_add' (x y : Amb) :
    (theta χ x + theta χ y < 1 ∧ theta χ (x + y) = theta χ x + theta χ y) ∨
      (1 ≤ theta χ x + theta χ y ∧ theta χ (x + y) = theta χ x + theta χ y - 1) := by
  by_cases h : theta χ x + theta χ y < 1
  · exact Or.inl ⟨h, theta_add χ h⟩
  · push_neg at h
    refine Or.inr ⟨h, ?_⟩
    apply theta_eq_of_chi χ (by linarith) (by linarith [theta_lt_one χ x, theta_lt_one χ y])
    rw [map_add, chi_eq_theta χ x, chi_eq_theta χ y, AddCircle.coe_sub,
      show ((1:ℝ) : 𝕋) = 0 from AddCircle.coe_period (p := (1:ℝ)), sub_zero, AddCircle.coe_add]

/-- **Sums of bands.** -/
lemma band_sum (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {E₁ E₂ : Set ℝ} {N : ℝ} (hN : 2 * N < 1)
    (h₁ : E₁ ⊆ Icc 0 N) (h₂ : E₂ ⊆ Icc 0 N) :
    ((hG.L.G : Set Amb) ∩ theta χ ⁻¹' E₁) + ((hG.L.G : Set Amb) ∩ theta χ ⁻¹' E₂) =
      (hG.L.G : Set Amb) ∩ theta χ ⁻¹' (E₁ + E₂) := by
  ext z; constructor
  · rintro ⟨x, ⟨hxG, hx⟩, y, ⟨hyG, hy⟩, rfl⟩
    refine ⟨hG.L.G.add_mem hxG hyG, ?_⟩
    have := h₁ hx; have := h₂ hy
    show theta χ (x + y) ∈ E₁ + E₂
    rw [theta_add χ (by linarith [(h₁ hx).2, (h₂ hy).2])]
    exact ⟨_, hx, _, hy, rfl⟩
  · rintro ⟨hzG, d₁, hd₁, d₂, hd₂, hd⟩
    obtain ⟨x, hxG, hx⟩ := hsurj ((d₁ : ℝ) : 𝕋)
    have hb₁ := h₁ hd₁; have hb₂ := h₂ hd₂
    have hxθ : theta χ x = d₁ := theta_eq_of_chi χ hb₁.1 (by linarith [hb₁.2]) hx
    refine ⟨x, ⟨hxG, by rw [mem_preimage, hxθ]; exact hd₁⟩, z - x,
      ⟨hG.L.G.sub_mem hzG hxG, ?_⟩, by abel⟩
    have hd' : theta χ z = d₁ + d₂ := hd.symm
    rw [mem_preimage, theta_sub χ (by rw [hxθ, hd']; linarith [hb₂.1]), hxθ, hd']
    simpa using hd₂

/-- The sum set `D₀ + D₀`. -/
def SS (L τ τ' : ℝ) : Set ℝ := Icc 0 (2 * τ) ∪ Icc τ' (τ + L) ∪ Icc (2 * τ') (2 * L)

lemma D0_add (L τ τ' : ℝ) (h0 : 0 < τ) (h1 : τ < τ') (h2 : τ' < L) :
    (Icc 0 τ ∪ Icc τ' L) + (Icc 0 τ ∪ Icc τ' L) = SS L τ τ' := by
  rw [Set.union_add, Set.add_union, Set.add_union, Icc_add_Icc h0.le h0.le,
    Icc_add_Icc h0.le h2.le, Icc_add_Icc h2.le h0.le, Icc_add_Icc h2.le h2.le, SS]
  ext t; simp only [mem_union, mem_Icc]
  constructor
  · rintro ((h | h) | (h | h))
    · left; left; constructor <;> linarith [h.1, h.2]
    · left; right; constructor <;> linarith [h.1, h.2]
    · left; right; constructor <;> linarith [h.1, h.2]
    · right; constructor <;> linarith [h.1, h.2]
  · rintro ((h | h) | h)
    · left; left; constructor <;> linarith [h.1, h.2]
    · left; right; constructor <;> linarith [h.1, h.2]
    · right; right; constructor <;> linarith [h.1, h.2]

variable {i j k : Fin 3} {gi gj : Amb} {L τ τ' : ℝ}

/-- The measure count (w5 "the arcs have disjoint interiors"). -/
theorem two_band_ineq (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
    (hgi : gi ∈ hG.L.G) (hgj : gj ∈ hG.L.G) (h0 : 0 < τ) (h1 : τ < τ') (h2 : τ' < L)
    (hL : L < 1 / 2)
    (hX : TwoBand hG χ (hG.Cr.core i) gi L τ τ') (hY : TwoBand hG χ (hG.Cr.core j) gj L τ τ')
    (hsum : Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j) = 3 / 4) :
    τ + L - τ' = 1 / 4 ∧ 2 * τ ≤ τ' ∧ τ + L ≤ 2 * τ' := by
  have hmass : Measure.real (hG.L.μ : Measure Amb) ((fun x => x + gi) ⁻¹' hG.Cr.core i) = 1 / 4 := by
    rw [measureReal_translate hG (core_closed hG i).measurableSet hgi, core_mass hG hα i]
  rw [hX, measureReal_G_inter,
    measureReal_theta hG hsurj (measurableSet_Icc.union measurableSet_Icc),
    inter_eq_left.2 (show Icc 0 τ ∪ Icc τ' L ⊆ Ico (0:ℝ) 1 from
      union_subset (fun t (ht : t ∈ Icc 0 τ) => ⟨ht.1, by linarith [ht.2]⟩)
      (fun t (ht : t ∈ Icc τ' L) => ⟨by linarith [ht.1], by linarith [ht.2]⟩))] at hmass
  have hd : Disjoint (Icc 0 τ) (Icc τ' L) := by
    rw [Set.disjoint_left]; rintro t ht ht'; linarith [ht.2, ht'.1]
  rw [measureReal_union hd measurableSet_Icc, Real.volume_real_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith), max_eq_left (by linarith)] at hmass
  have hS : (fun x => x + gi) ⁻¹' hG.Cr.core i + (fun x => x + gj) ⁻¹' hG.Cr.core j =
      (hG.L.G : Set Amb) ∩ theta χ ⁻¹' SS L τ τ' := by
    rw [hX, hY, band_sum hG hsurj (N := L) (by linarith)
      (union_subset (fun t (ht : t ∈ Icc 0 τ) => ⟨ht.1, by linarith [ht.2]⟩)
        (fun t (ht : t ∈ Icc τ' L) => ⟨by linarith [ht.1], ht.2⟩))
      (union_subset (fun t (ht : t ∈ Icc 0 τ) => ⟨ht.1, by linarith [ht.2]⟩)
        (fun t (ht : t ∈ Icc τ' L) => ⟨by linarith [ht.1], ht.2⟩)),
      D0_add L τ τ' h0 h1 h2]
  have hmeasS : MeasurableSet (hG.Cr.core i + hG.Cr.core j) :=
    ((core_closed hG i).isCompact.add (core_closed hG j).isCompact).isClosed.measurableSet
  rw [add_translate] at hS
  have hSS : volume.real (SS L τ τ') = 3 / 4 := by
    rw [← hsum, ← measureReal_translate hG hmeasS (hG.L.G.add_mem hgi hgj), hS, measureReal_G_inter,
      measureReal_theta hG hsurj (by unfold SS; measurability), inter_eq_left.2]
    unfold SS
    refine union_subset (union_subset ?_ ?_) ?_ <;> intro t ht <;>
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the three intervals have disjoint interiors
  set I₁ := Icc (0:ℝ) (2 * τ)
  set I₂ := Icc τ' (τ + L)
  set I₃ := Icc (2 * τ') (2 * L)
  have v1 : volume.real I₁ = 2 * τ := by rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring
  have v2 : volume.real I₂ = τ + L - τ' := by rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  have v3 : volume.real I₃ = 2 * L - 2 * τ' := by rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  have u12 := measureReal_union_add_inter (μ := (volume : Measure ℝ)) (s := I₁) (t := I₂)
    measurableSet_Icc
  have u23 := measureReal_union_add_inter (μ := (volume : Measure ℝ)) (s := I₂) (t := I₃)
    measurableSet_Icc
  have le1 : volume.real (SS L τ τ') ≤ volume.real (I₁ ∪ I₂) + volume.real I₃ :=
    measureReal_union_le _ _
  have le2 : volume.real (SS L τ τ') ≤ volume.real I₁ + volume.real (I₂ ∪ I₃) := by
    rw [SS, union_assoc]; exact measureReal_union_le _ _
  have i12 : volume.real (I₁ ∩ I₂) = max (min (2 * τ) (τ + L) - max 0 τ') 0 := by
    rw [Icc_inter_Icc, Real.volume_real_Icc]
  have i23 : volume.real (I₂ ∩ I₃) = max (min (τ + L) (2 * L) - max τ' (2 * τ')) 0 := by
    rw [Icc_inter_Icc, Real.volume_real_Icc]
  rw [min_eq_left (by linarith : 2 * τ ≤ τ + L), max_eq_right (by linarith : (0:ℝ) ≤ τ')] at i12
  rw [min_eq_left (by linarith : τ + L ≤ 2 * L), max_eq_right (by linarith : τ' ≤ 2 * τ')] at i23
  have n12 := le_max_left (2 * τ - τ') 0
  have n23 := le_max_left (τ + L - 2 * τ') 0
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The translated sum of the two cores. -/
lemma sum_shape (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
    (h0 : 0 < τ) (h1 : τ < τ') (h2 : τ' < L) (hL : L < 1 / 2)
    (hX : TwoBand hG χ (hG.Cr.core i) gi L τ τ') (hY : TwoBand hG χ (hG.Cr.core j) gj L τ τ') :
    (fun x => x + (gi + gj)) ⁻¹' (hG.Cr.core i + hG.Cr.core j) =
      (hG.L.G : Set Amb) ∩ theta χ ⁻¹' SS L τ τ' := by
  rw [← add_translate, hX, hY, band_sum hG hsurj (N := L) (by linarith)
    (union_subset (fun t (ht : t ∈ Icc 0 τ) => ⟨ht.1, by linarith [ht.2]⟩)
      (fun t (ht : t ∈ Icc τ' L) => ⟨by linarith [ht.1], ht.2⟩))
    (union_subset (fun t (ht : t ∈ Icc 0 τ) => ⟨ht.1, by linarith [ht.2]⟩)
      (fun t (ht : t ∈ Icc τ' L) => ⟨by linarith [ht.1], ht.2⟩)),
    D0_add L τ τ' h0 h1 h2]

lemma R_mass (hα : hG.α = 1 / 4) (k : Fin 3) :
    Measure.real (hG.L.μ : Measure Amb) ((hG.L.G : Set Amb) \ -(hG.Cr.openCore k)) = 3 / 4 := by
  have hm : MeasurableSet (hG.Cr.openCore k) := by
    rw [← gint_core]; exact measurableSet_gint hG.L.closed
  have hOG : -(hG.Cr.openCore k) ⊆ (hG.L.G : Set Amb) := by
    intro x hx
    have : -x ∈ hG.L.G := by rw [← gint_core] at hx; exact gint_subset_G hx
    simpa using hG.L.G.neg_mem this
  rw [measureReal_sdiff hOG hm.neg]
  have hG1 : Measure.real (hG.L.μ : Measure Amb) (hG.L.G : Set Amb) = 1 := by
    rw [measureReal_def, show (hG.L.μ : Measure Amb) (hG.L.G : Set Amb) =
      (hG.L.μ : Measure Amb) univ from by rw [← measure_inter_G hG univ, univ_inter]]
    simp
  have hneg : Measure.real (hG.L.μ : Measure Amb) (-(hG.Cr.openCore k)) =
      Measure.real (hG.L.μ : Measure Amb) (hG.Cr.openCore k) := by
    rw [measureReal_def, measureReal_def, measure_neg hG hm]
  rw [hG1, hneg, openCore_mass hG hα k]; norm_num

/-- **`K_i + core j = core i + core j`** when `μ (core i + core j) = 3/4`. -/
theorem trace_sub_sum (hα : hG.α = 1 / 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hsum : Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j) = 3 / 4) :
    ∀ w ∈ hG.Cr.K i, ∀ y ∈ hG.Cr.core j, w + y ∈ hG.Cr.core i + hG.Cr.core j := by
  intro w hw y hy
  by_contra hp
  set C := hG.Cr.core i + hG.Cr.core j
  set R := (hG.L.G : Set Amb) \ -(hG.Cr.openCore k)
  have hCc : IsClosed C := ((core_closed hG i).isCompact.add (core_closed hG j).isCompact).isClosed
  have hpR : w + y ∈ R := by
    simp only [R]; rw [← hG.traceEq i j k hij hjk hik]; exact ⟨w, hw, y, hy, rfl⟩
  have hCR : C ⊆ R := by
    simp only [R, C]; rw [← hG.traceEq i j k hij hjk hik]; exact add_subset_add_right (hG.coreSubTrace i)
  -- an open set of points of `R` outside `C`
  set U := (fun x : Amb => -x) ⁻¹' Cᶜ
  have hU : IsOpen U := hCc.isOpen_compl.preimage continuous_neg
  have hmU : -(w + y) ∈ U := by simpa [U] using hp
  have hnot : ¬ (U ∩ hG.L.G ⊆ hG.Cr.core k) := by
    intro hsub
    have hmem : -(w + y) ∈ gint hG.L.G (hG.Cr.core k) :=
      ⟨by simpa using hG.L.G.neg_mem hpR.1, U, hU, hmU, hsub⟩
    rw [gint_core] at hmem
    exact hpR.2 (by simpa using hmem)
  obtain ⟨q, ⟨hqU, hqG⟩, hqk⟩ := not_subset.1 hnot
  set V := U ∩ (hG.Cr.core k)ᶜ
  have hV : IsOpen V := hU.inter (core_closed hG k).isOpen_compl
  have hVpos := measure_open_pos hG hV ⟨q, ⟨hqU, hqk⟩, hqG⟩
  have hsubR : -V ∩ hG.L.G ⊆ R \ C := by
    rintro x ⟨hxV, hxG⟩
    have hx' : -x ∈ V := hxV
    refine ⟨⟨hxG, fun hxO => hx'.2 ?_⟩, fun hxC => hx'.1 (by simpa [U] using hxC)⟩
    have : -x ∈ hG.Cr.openCore k := by simpa using hxO
    rw [← gint_core] at this; exact gint_subset this
  have hm1 : Measure.real (hG.L.μ : Measure Amb) (-V ∩ hG.L.G) > 0 := by
    rw [measureReal_def, measure_inter_G hG, measure_neg hG hV.measurableSet]
    exact ENNReal.toReal_pos hVpos.ne' (measure_ne_top _ _)
  have hdisj : Disjoint C (-V ∩ hG.L.G) := by
    rw [Set.disjoint_left]; intro x hxC hx; exact (hsubR hx).2 hxC
  have hle : Measure.real (hG.L.μ : Measure Amb) (C ∪ (-V ∩ hG.L.G)) ≤
      Measure.real (hG.L.μ : Measure Amb) R :=
    measureReal_mono (union_subset hCR fun x hx => (hsubR hx).1) (measure_ne_top _ _)
  rw [measureReal_union hdisj (hV.measurableSet.neg.inter hG.L.closed.measurableSet),
    R_mass hG hα k, hsum] at hle
  linarith

/-- The phases outside `D₀ + D₀` lie in an arc of the length of the cover of the third core. -/
lemma gap_arc (hα : hG.α = 1 / 4) (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hgi : gi ∈ hG.L.G) (hgj : gj ∈ hG.L.G)
    (h0 : 0 < τ) (h1 : τ < τ') (h2 : τ' < L) (hL : L < 1 / 2)
    (hX : TwoBand hG χ (hG.Cr.core i) gi L τ τ') (hY : TwoBand hG χ (hG.Cr.core j) gj L τ τ')
    (hsum : Measure.real (hG.L.μ : Measure Amb) (hG.Cr.core i + hG.Cr.core j) = 3 / 4)
    {c Lk : ℝ} (hcov : χ '' hG.Cr.core k ⊆ arc c Lk) :
    ∃ c' : ℝ, ∀ φ : ℝ, 0 ≤ φ → φ < 1 → φ ∉ SS L τ τ' → ((φ : ℝ) : 𝕋) ∈ arc c' Lk := by
  set g := gi + gj
  have hgG : g ∈ hG.L.G := hG.L.G.add_mem hgi hgj
  have hshape := sum_shape hG hsurj h0 h1 h2 hL hX hY
  refine ⟨-c - Lk - theta χ g, fun φ hφ0 hφ1 hφ => ?_⟩
  obtain ⟨z, hzG, hz⟩ := hsurj ((φ : ℝ) : 𝕋)
  have hzθ : theta χ z = φ := theta_eq_of_chi χ hφ0 hφ1 hz
  have hzC : z + g ∉ hG.Cr.core i + hG.Cr.core j := by
    intro h
    have : z ∈ (fun x => x + g) ⁻¹' (hG.Cr.core i + hG.Cr.core j) := h
    rw [hshape] at this
    exact hφ (hzθ ▸ this.2)
  have hzR : z + g ∉ (hG.L.G : Set Amb) \ -(hG.Cr.openCore k) := by
    intro h
    rw [← hG.traceEq i j k hij hjk hik] at h
    obtain ⟨w, hw, y, hy, hwy⟩ := h
    exact hzC (hwy ▸ trace_sub_sum hG hα hij hjk hik hsum w hw y hy)
  have hmem : -(z + g) ∈ hG.Cr.core k := by
    have : z + g ∈ -(hG.Cr.openCore k) := by
      by_contra h; exact hzR ⟨hG.L.G.add_mem hzG hgG, h⟩
    have h' : -(z + g) ∈ hG.Cr.openCore k := by simpa using this
    rw [← gint_core] at h'; exact gint_subset h'
  obtain ⟨s, hs, hse⟩ := hcov ⟨_, hmem, rfl⟩
  refine ⟨-s - theta χ g, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  have e1 : χ (-(z + g)) = -((φ : ℝ) : 𝕋) - ((theta χ g : ℝ) : 𝕋) := by
    rw [map_neg, map_add, hz, chi_eq_theta χ g]; abel
  rw [AddCircle.coe_sub, AddCircle.coe_neg, hse, e1]; abel

/-- **Three points in a short arc**: one cyclic spacing is at least `1 - ℓ`. -/
lemma three_points {c ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ < 1 / 2) {p₁ p₂ p₃ : ℝ} (h12 : p₁ < p₂)
    (h23 : p₂ < p₃) (h31 : p₃ < p₁ + 1) (m₁ : ((p₁ : ℝ) : 𝕋) ∈ arc c ℓ)
    (m₂ : ((p₂ : ℝ) : 𝕋) ∈ arc c ℓ) (m₃ : ((p₃ : ℝ) : 𝕋) ∈ arc c ℓ) :
    1 - ℓ ≤ p₂ - p₁ ∨ 1 - ℓ ≤ p₃ - p₂ ∨ 1 - ℓ ≤ p₁ + 1 - p₃ := by
  have q₁ := (mem_arc_iff hℓ0).1 m₁
  have q₂ := (mem_arc_iff hℓ0).1 m₂
  have q₃ := (mem_arc_iff hℓ0).1 m₃
  have f₁ := Int.floor_add_fract (p₁ - c)
  have f₂ := Int.floor_add_fract (p₂ - c)
  have f₃ := Int.floor_add_fract (p₃ - c)
  have n₁ := Int.fract_nonneg (p₁ - c)
  have n₂ := Int.fract_nonneg (p₂ - c)
  have n₃ := Int.fract_nonneg (p₃ - c)
  set d₁ : ℤ := ⌊p₂ - c⌋ - ⌊p₁ - c⌋
  set d₂ : ℤ := ⌊p₃ - c⌋ - ⌊p₂ - c⌋
  have e₁ : (d₁ : ℝ) = (p₂ - p₁) - (Int.fract (p₂ - c) - Int.fract (p₁ - c)) := by
    simp only [d₁]; push_cast; linarith
  have e₂ : (d₂ : ℝ) = (p₃ - p₂) - (Int.fract (p₃ - c) - Int.fract (p₂ - c)) := by
    simp only [d₂]; push_cast; linarith
  have e₃ : ((1 - d₁ - d₂ : ℤ) : ℝ) = (p₁ + 1 - p₃) - (Int.fract (p₁ - c) - Int.fract (p₃ - c)) := by
    push_cast; rw [e₁, e₂]; ring
  have b₁ : (-1 : ℝ) < d₁ ∧ (d₁ : ℝ) < 2 := by constructor <;> linarith
  have b₂ : (-1 : ℝ) < d₂ ∧ (d₂ : ℝ) < 2 := by constructor <;> linarith
  have b₃ : (-1 : ℝ) < ((1 - d₁ - d₂ : ℤ) : ℝ) ∧ ((1 - d₁ - d₂ : ℤ) : ℝ) < 2 := by
    constructor <;> linarith
  have c₁ : -1 < d₁ ∧ d₁ < 2 := ⟨by exact_mod_cast b₁.1, by exact_mod_cast b₁.2⟩
  have c₂ : -1 < d₂ ∧ d₂ < 2 := ⟨by exact_mod_cast b₂.1, by exact_mod_cast b₂.2⟩
  have c₃ : -1 < 1 - d₁ - d₂ ∧ 1 - d₁ - d₂ < 2 := ⟨by exact_mod_cast b₃.1, by exact_mod_cast b₃.2⟩
  rcases (by omega : d₁ = 1 ∨ d₂ = 1 ∨ 1 - d₁ - d₂ = 1) with h | h | h
  · left; rw [h] at e₁; push_cast at e₁; linarith
  · right; left; rw [h] at e₂; push_cast at e₂; linarith
  · right; right; rw [h] at e₃; push_cast at e₃; linarith

/-- **Both inner gaps open**: impossible when the gaps lie in an arc shorter than `1/2`. -/
lemma both_gaps_contra (h0 : 0 < τ) (h1 : τ < τ') (h2 : τ' < L) (hL : L < 1 / 2)
    (hm : τ + L - τ' = 1 / 4) (hg1 : 2 * τ < τ') (hg2 : τ + L < 2 * τ') {c' ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ < 1 / 2)
    (hgap : ∀ φ : ℝ, 0 ≤ φ → φ < 1 → φ ∉ SS L τ τ' → ((φ : ℝ) : 𝕋) ∈ arc c' ℓ) : False := by
  set ε := min (min (τ' - 2 * τ) (2 * τ' - (τ + L))) (min (1 - 2 * L) (1 / 8)) / 2
  have hε0 : 0 < ε := by
    simp only [ε]; apply div_pos _ two_pos
    apply lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by norm_num))
  have hεa : ε < τ' - 2 * τ := by
    have := min_le_left (min (τ' - 2 * τ) (2 * τ' - (τ + L))) (min (1 - 2 * L) (1 / 8))
    have := min_le_left (τ' - 2 * τ) (2 * τ' - (τ + L)); simp only [ε]; linarith
  have hεb : ε < 2 * τ' - (τ + L) := by
    have := min_le_left (min (τ' - 2 * τ) (2 * τ' - (τ + L))) (min (1 - 2 * L) (1 / 8))
    have := min_le_right (τ' - 2 * τ) (2 * τ' - (τ + L)); simp only [ε]; linarith
  have hεc : ε < 1 - 2 * L := by
    have := min_le_right (min (τ' - 2 * τ) (2 * τ' - (τ + L))) (min (1 - 2 * L) (1 / 8))
    have := min_le_left (1 - 2 * L) (1 / 8); simp only [ε]; linarith
  have hεd : ε ≤ 1 / 16 := by
    have := min_le_right (min (τ' - 2 * τ) (2 * τ' - (τ + L))) (min (1 - 2 * L) (1 / 8))
    have := min_le_right (1 - 2 * L) (1 / 8); simp only [ε]; linarith
  have hnot : ∀ φ, (2 * τ < φ ∧ φ < τ') ∨ (τ + L < φ ∧ φ < 2 * τ') ∨ 2 * L < φ → φ ∉ SS L τ τ' := by
    rintro φ hφ ((h | h) | h) <;> rcases hφ with hφ | hφ | hφ <;>
      first | linarith [h.1, h.2, hφ.1, hφ.2] | linarith [h.1, h.2, hφ]
  have m₁ := hgap (τ' - ε) (by linarith) (by linarith) (hnot _ (Or.inl ⟨by linarith, by linarith⟩))
  have m₂ := hgap (τ + L + ε) (by linarith) (by linarith)
    (hnot _ (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
  have m₃ := hgap (1 - ε) (by linarith) (by linarith) (hnot _ (Or.inr (Or.inr (by linarith))))
  rcases three_points hℓ0 hℓ (by linarith) (by linarith) (by linarith) m₁ m₂ m₃ with h | h | h <;>
    linarith

end BridgePlan.Windows
