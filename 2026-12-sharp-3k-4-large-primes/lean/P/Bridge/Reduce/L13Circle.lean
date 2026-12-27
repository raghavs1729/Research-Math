import P.Bridge.Reduce.L12Lines

/-!
# Block `Reduce`, layer `L13Circle`: items 5.7–5.8, the limit torus is a circle

`limit_is_circle'`: under `NoCoreWindows hG`, some character of `𝕋^ℕ` is a bijection from `G` onto
`𝕋`. Proof (paper w5,
Prop. `prop:circle`): by 5.5 (`limit_is_torus'`), `Φ = (χ_1, …, χ_d)` maps `G` bijectively onto
`𝕋^d`; it is a homeomorphism carrying `μ` to Haar measure, the open cores to open sets
(`circData`). If `d ≥ 2`: infinitely many carrier lines give a character putting the constrained
cores into windows of length `2α` (`windows_of_infinite`), against `NoCoreWindows`; finitely many
give a nonzero period of `D_0` (`period_of_finite_lines`), against `GoodLimit.aperiodic`.
So `d = 1`.

The theorem `circleModel_exists'` then gives the circle model of §5.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace BridgePlan.Circ

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} (hG : GoodLimit F) {d : ℕ} (χs : Fin d → ContinuousAddMonoidHom Amb 𝕋)

local notation "μH" => (hG.L.μ : Measure Amb)

/-- `Φ x = (χ_l x)_l`. -/
def Phi : ContinuousAddMonoidHom Amb (Td d) where
  toFun x i := χs i x
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp
  continuous_toFun := continuous_pi fun i => (χs i).continuous

lemma Phi_apply (x : Amb) (i : Fin d) : Phi χs x i = χs i x := rfl

variable {χs} (hbij : BijOn (fun x i => χs i x) hG.L.G univ)

include hbij

lemma Phi_bij : BijOn (Phi χs) hG.L.G univ := hbij

instance instCompactG : CompactSpace hG.L.G := isCompact_iff_compactSpace.1 hG.L.closed.isCompact

/-- `Φ` restricted to `G`, as a homeomorphism onto `𝕋^d`. -/
noncomputable def Phihomeo : hG.L.G ≃ₜ Td d :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective (fun x : hG.L.G => Phi χs x)
      ⟨fun a b h => Subtype.ext ((Phi_bij hG hbij).injOn a.2 b.2 h),
       fun y => by
        obtain ⟨x, hx, hxy⟩ := (Phi_bij hG hbij).surjOn (mem_univ y); exact ⟨⟨x, hx⟩, hxy⟩⟩)
    ((map_continuous (Phi χs)).comp continuous_subtypeVal)

lemma Phihomeo_apply (x : hG.L.G) : Phihomeo hG hbij x = Phi χs x := rfl

lemma Phi_image_eq {S : Set Amb} (hS : S ⊆ hG.L.G) :
    Phi χs '' S = Phihomeo hG hbij '' rel hG.L.G S := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

lemma map_Phi_isAddLeftInvariant : (Measure.map (Phi χs) μH).IsAddLeftInvariant := by
  constructor
  intro t
  obtain ⟨g, hgG, rfl⟩ := (Phi_bij hG hbij).surjOn (mem_univ t)
  rw [Measure.map_map (measurable_const_add _) (map_continuous (Phi χs)).measurable]
  have e : (fun x => Phi χs g + x) ∘ Phi χs = Phi χs ∘ (fun x => x + g) := by
    funext x; simp [add_comm]
  rw [e, ← Measure.map_map (map_continuous (Phi χs)).measurable (measurable_add_const g),
    hG.L.invariant g hgG]

/-- `Φ` carries Haar measure on `G` to Haar measure on `𝕋^d`. -/
theorem map_Phi_eq_volume : Measure.map (Phi χs) μH = volume := by
  have := map_Phi_isAddLeftInvariant hG hbij
  have : IsFiniteMeasure (Measure.map (Phi χs) μH) := inferInstance
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace (Measure.map (Phi χs) μH)
    (volume : Measure (Td d))
  have h1 : (Measure.map (Phi χs) μH) univ = 1 := by
    rw [Measure.map_apply (map_continuous (Phi χs)).measurable MeasurableSet.univ, preimage_univ,
      measure_univ]
  rw [h] at h1 ⊢
  rw [Measure.smul_apply, measure_univ] at h1
  have hc : (Measure.map (Phi χs) μH).addHaarScalarFactor volume = 1 := by
    rw [ENNReal.smul_def, smul_eq_mul, mul_one] at h1; exact_mod_cast h1
  rw [hc, one_smul]

theorem volume_Phi_image {S : Set Amb} (hSm : MeasurableSet S) (hS : S ⊆ hG.L.G) :
    volume (Phi χs '' S) = μH S := by
  have hmeas : MeasurableSet (Phi χs '' S) := by
    rw [Phi_image_eq hG hbij hS]
    exact (Phihomeo hG hbij).toMeasurableEquiv.measurableSet_image.2 (measurable_subtypeVal hSm)
  rw [← map_Phi_eq_volume hG hbij, Measure.map_apply (map_continuous (Phi χs)).measurable hmeas]
  apply measure_congr
  have hpre : Phi χs ⁻¹' (Phi χs '' S) ∩ hG.L.G = S := by
    ext x; constructor
    · rintro ⟨⟨x', hx'S, hx'⟩, hxG⟩; exact (Phi_bij hG hbij).injOn (hS hx'S) hxG hx' ▸ hx'S
    · intro hx; exact ⟨⟨x, hx, rfl⟩, hS hx⟩
  calc Phi χs ⁻¹' (Phi χs '' S) =ᵐ[μH] Phi χs ⁻¹' (Phi χs '' S) ∩ hG.L.G :=
        (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hG.L.carried)).symm
    _ = S := hpre

lemma mem_Phi_image_iff {S : Set Amb} (hS : S ⊆ hG.L.G) {x : Amb} (hx : x ∈ hG.L.G) :
    Phi χs x ∈ Phi χs '' S ↔ x ∈ S :=
  ⟨fun ⟨x', hx'S, hx'⟩ => (Phi_bij hG hbij).injOn (hS hx'S) hx hx' ▸ hx'S, fun h => ⟨x, h, rfl⟩⟩

local instance FailSeq.instFactCircle (F : FailSeq) (n : ℕ) : Fact (F.p n).Prime := F.fact n

/-- **The data of the circle argument**, from the limit and `Φ`. -/
noncomputable def circData : CircData F d where
  O i := Phi χs '' hG.Cr.openCore i
  isOpen i := by
    obtain ⟨W, hW, he⟩ := openCore_eq_inter hG i
    rw [Phi_image_eq hG hbij (openCore_subset_G hG i)]
    apply (Phihomeo hG hbij).isOpenMap
    have : rel hG.L.G (hG.Cr.openCore i) = Subtype.val ⁻¹' W := by
      ext x; simp [rel, he]
    rw [this]; exact hW.preimage continuous_subtypeVal
  nullFr i := by
    apply le_antisymm _ (measure_mono subset_closure)
    have hcl : closure (Phi χs '' hG.Cr.openCore i) ⊆ Phi χs '' hG.Cr.core i :=
      closure_minimal (image_mono (openCore_sub_core hG i))
        ((isCompact_core hG i).image (map_continuous (Phi χs))).isClosed
    calc volume (closure (Phi χs '' hG.Cr.openCore i)) ≤ volume (Phi χs '' hG.Cr.core i) :=
          measure_mono hcl
      _ = μH (hG.Cr.core i) := volume_Phi_image hG hbij (isClosed_core hG i).measurableSet
          (core_subset_G hG i)
      _ = μH (hG.Cr.openCore i) := (measure_openCore hG i).symm
      _ = volume (Phi χs '' hG.Cr.openCore i) := (volume_Phi_image hG hbij
          (measurableSet_openCore hG i) (openCore_subset_G hG i)).symm
  avoid := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ h
    rw [← map_add, ← map_add] at h
    have hG' := add_mem (add_mem (openCore_subset_G hG 0 ha) (openCore_subset_G hG 1 hb))
      (openCore_subset_G hG 2 hc)
    have h0 : a + b + c = 0 := (Phi_bij hG hbij).injOn hG' hG.L.G.zero_mem (by rw [h, map_zero])
    exact openCore_avoid hG (by decide) (by decide) (by decide) ha hb hc h0
  α := hG.α
  α_range := hG.α_range
  mass0 := by
    rw [volume_Phi_image hG hbij (measurableSet_openCore hG 0) (openCore_subset_G hG 0),
      measure_openCore]; exact (mass_core hG).1
  mass1 := by
    rw [volume_Phi_image hG hbij (measurableSet_openCore hG 1) (openCore_subset_G hG 1),
      measure_openCore]; exact (mass_core hG).2.1
  mass2 := by
    rw [volume_Phi_image hG hbij (measurableSet_openCore hG 2) (openCore_subset_G hG 2),
      measure_openCore]; exact (mass_core hG).2.2
  ψ n := (Phi χs : Amb →+ Td d).comp (hG.L.φ n)
  equi f := by
    have := hG.L.equidist (f.comp ⟨Phi χs, (map_continuous (Phi χs))⟩)
    have e : ∫ x, (f.comp ⟨Phi χs, (map_continuous (Phi χs))⟩) x ∂μH = ∫ y, f y := by
      show ∫ x, f (Phi χs x) ∂μH = _
      rw [← integral_map (map_continuous (Phi χs)).measurable.aemeasurable
        f.continuous.aestronglyMeasurable, map_Phi_eq_volume hG hbij]
    rw [e] at this
    exact this
  ratio := tendsto_r_div hG

lemma circData_O (i : Fin 3) : (circData hG hbij).O i = Phi χs '' hG.Cr.openCore i := rfl

/-- **5.7–5.8 for `d ≥ 2`**: impossible. -/
theorem not_two_le (hW : NoCoreWindows hG) (hd : 2 ≤ d) : False := by
  set D := circData hG hbij
  have hα := hG.α_range
  by_cases hinf : D.Carriers.Infinite
  · obtain ⟨w, hw0, hwin⟩ := D.windows_of_infinite hinf
    let χw : ContinuousAddMonoidHom Amb 𝕋 := (dot w).comp (Phi χs)
    obtain ⟨y, hy⟩ := exists_dot_ne hw0
    obtain ⟨g, hg, hgy⟩ := (Phi_bij hG hbij).surjOn (mem_univ y)
    refine hW ⟨χw, g, hg, ?_⟩ fun i hi => ?_
    · show dot w (Phi χs g) ≠ 0
      rw [hgy, hy]; exact half_ne_zero
    · obtain ⟨c, hc⟩ := hwin i hi
      refine ⟨c, fun z hz => hc ?_⟩
      obtain ⟨x, hx, rfl⟩ := hz
      refine ⟨Phi χs x, ?_, rfl⟩
      have h1 := core_subset_closure_openCore hG i hx
      exact image_closure_subset_closure_image (map_continuous (Phi χs)) ⟨x, h1, rfl⟩
  · rw [Set.not_infinite] at hinf
    have hβ : (volume (D.O 0)).toReal = hG.α := D.mass0
    obtain ⟨h, hh0, hper⟩ := period_of_finite_lines (D.isOpen 0).measurableSet
      (by rw [hβ]; linarith) (by rw [hβ]; linarith) hinf hd
    obtain ⟨g, hg, hgh⟩ := (Phi_bij hG hbij).surjOn (mem_univ h)
    apply hh0
    rw [← hgh]
    have hg0 : g = 0 := by
      apply hG.aperiodic 0 g hg
      -- transport the period
      have hmp : ∀ᵐ x ∂μH, (Phi χs x ∈ D.O 0 ↔ Phi χs x + h ∈ D.O 0) := by
        have hset : MeasurableSet {y : Td d | y ∈ D.O 0 ↔ y + h ∈ D.O 0} :=
          ((D.isOpen 0).measurableSet).iff ((D.isOpen 0).measurableSet.preimage
            (measurable_add_const h))
        rw [← map_Phi_eq_volume hG hbij] at hper
        exact (ae_map_iff (map_continuous (Phi χs)).measurable.aemeasurable hset).1 hper
      have hGae : ∀ᵐ x ∂μH, x ∈ hG.L.G := G_mem_ae hG
      have hDO : ∀ᵐ x ∂μH, (x ∈ hG.Cr.D 0 ↔ x ∈ hG.Cr.openCore 0) := by
        have h1 := hG.aeD 0
        have h2 : hG.Cr.core 0 =ᵐ[μH] hG.Cr.openCore 0 := by
          refine (ae_eq_set.2 ⟨measure_core_diff hG 0, ?_⟩).symm |>.symm
          rw [sdiff_eq_empty.2 (openCore_sub_core hG 0), measure_empty]
        filter_upwards [h1.trans h2] with x hx
        exact hx
      have hDO' : ∀ᵐ x ∂μH, (x + g ∈ hG.Cr.D 0 ↔ x + g ∈ hG.Cr.openCore 0) := by
        rw [← hG.L.invariant g hg] at hDO
        exact (ae_map_iff (measurable_add_const g).aemeasurable
          ((hG.Cr.measD 0).iff (measurableSet_openCore hG 0))).1 hDO
      filter_upwards [hmp, hGae, hDO, hDO'] with x h1 h2 h3 h4
      rw [h3, h4, ← mem_Phi_image_iff hG hbij (openCore_subset_G hG 0) h2,
        ← mem_Phi_image_iff hG hbij (openCore_subset_G hG 0) (add_mem h2 hg), map_add, hgh]
      exact h1
    rw [hg0, map_zero]

end BridgePlan.Circ

namespace BridgePlan

open Circ LowDensity

variable {F : FailSeq}

/-- **5.7–5.8: the limit torus is a circle.** -/
theorem limit_is_circle' (hG : GoodLimit F) (hW : NoCoreWindows hG) :
    ∃ χ : ContinuousAddMonoidHom Amb UnitAddCircle, Set.BijOn χ hG.L.G Set.univ := by
  obtain ⟨d, hd1, χs, hbij⟩ := limit_is_torus' hG hW
  by_cases hd : 2 ≤ d
  · exact (not_two_le hG hbij hW hd).elim
  · have hd' : d = 1 := by omega
    subst hd'
    refine ⟨χs 0, fun _ _ => mem_univ _, fun x hx y hy h => hbij.injOn hx hy ?_, fun t _ => ?_⟩
    · funext i; rw [Subsingleton.elim i 0]; exact h
    · obtain ⟨x, hx, hxt⟩ := hbij.surjOn (mem_univ (fun _ : Fin 1 => t))
      exact ⟨x, hx, congrFun hxt 0⟩

/-- **The §5 output** under `NoCoreWindows` alone. -/
theorem circleModel_exists' (hG : GoodLimit F) (hW : NoCoreWindows hG) :
    ∃ M : CircleModel F, M.toGoodLimit = hG :=
  circleModel_exists_of₁ hG hW (limit_is_circle' hG hW)

/-! ### The input statements, with exactly types -/

/-- 5.1, exclusion of windows on late grids. -/
theorem no_grid_windows' (hG : GoodLimit F) (hW : NoCoreWindows hG)
    (k : (n : ℕ) → ZMod (F.p n)) (hk : ∀ᶠ n in Uf, k n ≠ 0) :
    ¬ ∀ ε > 0, ∀ᶠ n in Uf, ∀ i : Fin 3, Constrained hG.α i →
      ∃ Y ⊆ F.X i n, ((F.X i n \ Y).card : ℝ) ≤ ε * F.p n ∧
        CoveredBy (k n) ⌊(2 * hG.α + ε) * F.p n⌋ Y :=
  noGridWindows_of_noCoreWindows hG hW k hk

end BridgePlan
