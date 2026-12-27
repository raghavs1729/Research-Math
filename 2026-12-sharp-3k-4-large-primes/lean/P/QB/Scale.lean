import P.QB.ArcSort
import P.QB.Components

/-!
# QB/Scale — translate by `s` and divide by four: `ℝ/4ℤ → ℝ/ℤ` (bridge Q40)

`gmap s y = (y + s) / 4`, an injective map `AddCircle 4 → 𝕋` (an additive equivalence followed by a
translation). It carries arcs to arcs, open arcs to open arcs, commutes with translations, dilations and
"lies in a closed arc", which is what QUARTER.md l.25–27 and l.216–218 ("make the given translations and
divide all lengths by four"; "undoing the translations only moves the individual covers, and rescaling to
circumference four gives the required arcs") use.
-/

open Set Pointwise

noncomputable section

namespace Circle.QB

/-- the rescaling `ℝ/4ℤ ≃+ ℝ/ℤ` -/
def φ : AddCircle (4 : ℝ) ≃+ 𝕋 := AddCircle.equivAddCircle (4 : ℝ) 1 four_ne_zero one_ne_zero

/-- translate by `s`, then rescale -/
def gmap (s : ℝ) (y : AddCircle (4 : ℝ)) : 𝕋 := φ (y + (s : AddCircle (4 : ℝ)))

lemma φ_coe (x : ℝ) : φ (x : AddCircle (4 : ℝ)) = ((x / 4 : ℝ) : 𝕋) := by
  simp only [φ, AddCircle.equivAddCircle_apply_mk]; ring_nf

lemma φ_symm_coe (x : ℝ) : φ.symm (x : 𝕋) = ((4 * x : ℝ) : AddCircle (4 : ℝ)) := by
  simp only [φ, AddCircle.equivAddCircle_symm_apply_mk]; ring_nf

lemma gmap_coe (s x : ℝ) : gmap s (x : AddCircle (4 : ℝ)) = (((x + s) / 4 : ℝ) : 𝕋) := by
  rw [gmap, ← AddCircle.coe_add, φ_coe]

lemma gmap_injective (s : ℝ) : Function.Injective (gmap s) :=
  fun _ _ h => add_right_cancel (φ.injective h)

lemma image_arc (s c ℓ : ℝ) :
    gmap s '' CirclePlan.arc 4 c ℓ = tarc ((c + s) / 4) (ℓ / 4) := by
  ext y; constructor
  · rintro ⟨_, ⟨x, ⟨h1, h2⟩, rfl⟩, rfl⟩
    exact ⟨(x + s) / 4, ⟨by linarith, by linarith⟩, (gmap_coe s x).symm⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨((4 * x - s : ℝ) : AddCircle (4 : ℝ)), ⟨4 * x - s, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [gmap_coe]; ring_nf

lemma image_openArc (s c ℓ : ℝ) :
    gmap s '' (((↑) : ℝ → AddCircle (4 : ℝ)) '' Ioo c (c + ℓ)) = tarcO ((c + s) / 4) (ℓ / 4) := by
  ext y; constructor
  · rintro ⟨_, ⟨x, ⟨h1, h2⟩, rfl⟩, rfl⟩
    exact ⟨(x + s) / 4, ⟨by linarith, by linarith⟩, (gmap_coe s x).symm⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨((4 * x - s : ℝ) : AddCircle (4 : ℝ)), ⟨4 * x - s, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [gmap_coe]; ring_nf

lemma vadd_image (s : ℝ) (t : 𝕋) (S : Set (AddCircle (4 : ℝ))) :
    t +ᵥ gmap s '' S = gmap s '' (φ.symm t +ᵥ S) := by
  rw [← Set.image_vadd, ← Set.image_vadd, Set.image_image, Set.image_image]
  refine Set.image_congr fun y _ => ?_
  simp only [gmap, vadd_eq_add, map_add, AddEquiv.apply_symm_apply]
  abel

lemma image_change (s₁ s₂ : ℝ) (S : Set (AddCircle (4 : ℝ))) :
    gmap s₂ '' S = gmap s₁ '' (((s₂ - s₁ : ℝ) : AddCircle (4 : ℝ)) +ᵥ S) := by
  rw [← Set.image_vadd, Set.image_image]
  refine Set.image_congr fun y _ => ?_
  simp only [gmap, vadd_eq_add, AddCircle.coe_sub]
  congr 1; abel

lemma dil_image (d : ℕ) (s : ℝ) (S : Set (AddCircle (4 : ℝ))) :
    dil d (gmap s '' S) = gmap (d * s) '' CirclePlan.dil d S := by
  simp only [dil, CirclePlan.dil, Set.image_image]
  refine Set.image_congr fun y _ => ?_
  simp only [gmap, ← map_nsmul, nsmul_add]
  congr 2
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- "lies in a closed arc" pulls back along `gmap`, with the length multiplied by four -/
lemma inArc_of_image (u : ℝ) (S : Set (AddCircle (4 : ℝ))) (ℓ : ℝ) (h : InArc (gmap u '' S) ℓ) :
    CirclePlan.InArc 4 S (4 * ℓ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨4 * c - u, ?_⟩
  have : ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ) = gmap u '' CirclePlan.arc 4 (4 * c - u) (4 * ℓ) := by
    rw [image_arc]; unfold tarc; ring_nf
  rw [this, Set.image_subset_image_iff (gmap_injective u)] at hc
  exact hc

end Circle.QB
