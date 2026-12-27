import P.Bridge.Windows.Masses
import P.Bridge.Windows.Bands

/-!
# The circle chart of a limit group (step 1 of the route for 4.3; NOTES §3)

If a character `χ` is injective on `G` and maps `G` onto `𝕋` (e.g. after `ker_trivial_of_band` and
`surj_of_connected`), then `χ|_G` is a homeomorphism, and the limit identities transport to `𝕋`:

* `chart_interior`: `χ '' openCore k = interior (χ '' core k)`;
* `chart_traceEq`: `χ '' K i + χ '' core j = (-(interior (χ '' core k)))ᶜ` for every permutation;
* `chart_volume_core`: `volume (χ '' core i) = μ(core i)`.
-/

open MeasureTheory Topology Set
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

/-- `χ` restricted to `G`, as a homeomorphism onto `𝕋`. -/
noncomputable def chartHomeo (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (hinj : ∀ g ∈ hG.L.G, χ g = 0 → g = 0) :
    hG.L.G ≃ₜ 𝕋 :=
  haveI : CompactSpace hG.L.G := isCompact_iff_compactSpace.1 hG.L.closed.isCompact
  (χ.continuous.comp continuous_subtypeVal).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun g : hG.L.G => χ g)
      ⟨fun a b hab => Subtype.ext (sub_eq_zero.1 (hinj _ (hG.L.G.sub_mem a.2 b.2)
          (by simp only at hab; rw [map_sub, hab, sub_self]))),
       fun y => by obtain ⟨g, hg, rfl⟩ := hsurj y; exact ⟨⟨g, hg⟩, rfl⟩⟩)

lemma chartHomeo_apply (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (hsurj) (hinj)
    (g : hG.L.G) : chartHomeo hG χ hsurj hinj g = χ g := rfl

/-- Images of subsets of `G` through the chart. -/
lemma image_val_eq (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋) (hsurj) (hinj)
    (S : Set hG.L.G) : χ '' (Subtype.val '' S) = chartHomeo hG χ hsurj hinj '' S := by
  rw [image_image]; rfl

/-- **Open cores go to interiors.** -/
theorem chart_interior (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (hinj : ∀ g ∈ hG.L.G, χ g = 0 → g = 0) (k : Fin 3) :
    χ '' hG.Cr.openCore k = interior (χ '' hG.Cr.core k) := by
  have hsub : hG.Cr.core k ⊆ hG.L.G :=
    Measure.support_subset_of_isClosed hG.L.closed (mem_ae_iff.2 (le_antisymm
      ((Measure.restrict_apply_le _ _).trans_eq hG.L.carried) (zero_le)))
  rw [← hG.openCore_eq k, image_val_eq hG χ hsurj hinj, Homeomorph.image_interior,
    ← image_val_eq hG χ hsurj hinj]
  have : Subtype.val '' rel hG.L.G (hG.Cr.core k) = hG.Cr.core k := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  rw [this]

lemma injOn_G (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hinj : ∀ g ∈ hG.L.G, χ g = 0 → g = 0) : InjOn χ (hG.L.G : Set Amb) := fun a ha b hb hab =>
  sub_eq_zero.1 (hinj _ (hG.L.G.sub_mem ha hb) (by rw [map_sub, hab, sub_self]))

/-- **The trace identities on the circle.** -/
theorem chart_traceEq (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (hinj : ∀ g ∈ hG.L.G, χ g = 0 → g = 0)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    χ '' hG.Cr.K i + χ '' hG.Cr.core j = (-(interior (χ '' hG.Cr.core k)))ᶜ := by
  have h : χ '' (hG.Cr.K i + hG.Cr.core j) = χ '' ((hG.L.G : Set Amb) \ -(hG.Cr.openCore k)) := by
    rw [hG.traceEq i j k hij hjk hik]
  rw [Set.image_add] at h
  rw [h, ← chart_interior hG χ hsurj hinj k]
  have hO : -(hG.Cr.openCore k) ⊆ (hG.L.G : Set Amb) := by
    intro x hx
    have : -x ∈ hG.L.G := (sdiff_subset hx : -x ∈ (hG.L.G : Set Amb))
    simpa using hG.L.G.neg_mem this
  rw [(injOn_G hG χ hinj).image_sdiff_subset hO]
  have huniv : χ '' (hG.L.G : Set Amb) = univ := by
    ext y; simp only [mem_image, mem_univ, iff_true]
    obtain ⟨g, hg, rfl⟩ := hsurj y; exact ⟨g, hg, rfl⟩
  have hneg : χ '' (-(hG.Cr.openCore k)) = -(χ '' hG.Cr.openCore k) := by
    ext y
    simp only [mem_image, Set.mem_neg]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hx, by simp⟩
    · rintro ⟨x, hx, hxy⟩; exact ⟨-x, by simpa using hx, by rw [map_neg, hxy, neg_neg]⟩
  rw [huniv, hneg, compl_eq_univ_sdiff]

/-- **Masses on the circle.** -/
theorem chart_volume_core (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (hinj : ∀ g ∈ hG.L.G, χ g = 0 → g = 0) (i : Fin 3) :
    (volume (χ '' hG.Cr.core i)).toReal = sizeLim hG.α i := by
  have hsub : hG.Cr.core i ⊆ hG.L.G :=
    Measure.support_subset_of_isClosed hG.L.closed (mem_ae_iff.2 (le_antisymm
      ((Measure.restrict_apply_le _ _).trans_eq hG.L.carried) (zero_le)))
  rw [volume_image hG χ hsurj hinj (hG.Cr.core i) Measure.isClosed_support hsub]
  exact measure_core hG i

end BridgePlan.Windows
