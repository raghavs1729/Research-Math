import P.Reduction.Enlarge

/-!
# From `ℝ/Nℤ` to the unit circle (used by B1.12)

`scale N : AddCircle N ≃ₜ 𝕋`, `x ↦ x/N`: additive, divides volumes by `N` (`volume_scale`), maps
arcs to arcs (`scale_image_arc`). `exists_warcList`: pairwise disjoint closed arcs whose union misses
a point form a weak arc list (sorted lifts in one window).
-/

open Set Pointwise MeasureTheory

noncomputable section

namespace Reduction

open Circle

/-- the rescaling `ℝ/Nℤ → ℝ/ℤ` -/
def scale (N : ℝ) [hN : Fact (0 < N)] : AddCircle N ≃ₜ 𝕋 :=
  AddCircle.homeomorphAddCircle N 1 hN.out.ne' one_ne_zero

variable {N : ℝ} [hN : Fact (0 < N)]

lemma scale_coe (x : ℝ) : scale N (x : AddCircle N) = ((x / N : ℝ) : 𝕋) := by
  show (((x * (N⁻¹ * 1) : ℝ)) : 𝕋) = _
  congr 1; ring

lemma scale_symm_coe (x : ℝ) : (scale N).symm (x : 𝕋) = ((x * N : ℝ) : AddCircle N) := by
  show (((x * (1⁻¹ * N) : ℝ)) : AddCircle N) = _
  congr 1; ring

lemma scale_add (x y : AddCircle N) : scale N (x + y) = scale N x + scale N y :=
  map_add (AddCircle.equivAddCircle N 1 hN.out.ne' one_ne_zero) x y

lemma scale_nsmul (h : ℕ) (x : AddCircle N) : scale N (h • x) = h • scale N x :=
  map_nsmul (AddCircle.equivAddCircle N 1 hN.out.ne' one_ne_zero) h x

lemma scale_image_add (X Y : Set (AddCircle N)) : scale N '' (X + Y) = scale N '' X + scale N '' Y :=
  Set.image_add (AddCircle.equivAddCircle N 1 hN.out.ne' one_ne_zero)

lemma scale_image_dil (h : ℕ) (X : Set (AddCircle N)) :
    scale N '' CirclePlan.dil h X = Circle.dil h (scale N '' X) := by
  simp only [CirclePlan.dil, Circle.dil, image_image, scale_nsmul]

lemma scale_image_arc (c ℓ : ℝ) :
    scale N '' CirclePlan.arc N c ℓ = ((↑) : ℝ → 𝕋) '' Icc (c / N) (c / N + ℓ / N) := by
  have hN0 := hN.out
  ext w
  simp only [CirclePlan.arc, image_image, scale_coe, mem_image, mem_Icc]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨x / N, ⟨div_le_div_of_nonneg_right h1 hN0.le, ?_⟩, rfl⟩
    rw [← add_div]; exact div_le_div_of_nonneg_right h2 hN0.le
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨x * N, ⟨?_, ?_⟩, by rw [mul_div_cancel_right₀ _ hN0.ne']⟩
    · rwa [div_le_iff₀ hN0] at h1
    · rw [← add_div, le_div_iff₀ hN0] at h2; linarith

lemma scale_symm_image_arc (c ℓ : ℝ) :
    (scale N).symm '' (((↑) : ℝ → 𝕋) '' Icc c (c + ℓ)) = CirclePlan.arc N (c * N) (ℓ * N) := by
  have hN0 := hN.out
  ext w
  simp only [CirclePlan.arc, image_image, scale_symm_coe, mem_image, mem_Icc]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x * N, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨x / N, ⟨?_, ?_⟩, by rw [div_mul_cancel₀ _ hN0.ne']⟩
    · rw [le_div_iff₀ hN0]; exact h1
    · rw [div_le_iff₀ hN0]; linarith

lemma volume_scale (S : Set (AddCircle N)) (hS : MeasurableSet S) :
    volume (scale N '' S) = ENNReal.ofReal (1 / N) * volume S := by
  have hN0 := hN.out
  have hS' : MeasurableSet (scale N '' S) :=
    (scale N).toMeasurableEquiv.measurableSet_image.2 hS
  rw [AddCircle.add_projection_respects_measure 1 0 hS',
    AddCircle.add_projection_respects_measure N 0 hS]
  have hset : QuotientAddGroup.mk ⁻¹' (scale N '' S) ∩ Ioc 0 (0 + 1) =
      (· * N) ⁻¹' (QuotientAddGroup.mk ⁻¹' S ∩ Ioc 0 (0 + N)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, zero_add, mem_image]
    constructor
    · rintro ⟨⟨s, hs, hsx⟩, h1, h2⟩
      have : s = ((x * N : ℝ) : AddCircle N) := by
        rw [← scale_symm_coe, ← hsx]; simp
      exact ⟨this ▸ hs, by positivity, by nlinarith⟩
    · rintro ⟨hx, h1, h2⟩
      refine ⟨⟨_, hx, by rw [scale_coe, mul_div_cancel_right₀ _ hN0.ne']⟩, ?_, ?_⟩
      · exact pos_of_mul_pos_left h1 hN0.le
      · nlinarith
  rw [hset, Real.volume_preimage_mul_right hN0.ne', abs_inv, abs_of_pos hN0, one_div]

/-- pairwise disjoint arcs missing a point form a weak arc list -/
theorem exists_warcList {m : ℕ} (hm : 0 < m) (c ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i)
    (hdis : Pairwise fun i j => Disjoint (((↑) : ℝ → 𝕋) '' Icc (c i) (c i + ℓ i))
      (((↑) : ℝ → 𝕋) '' Icc (c j) (c j + ℓ j)))
    (hne : ∃ x : 𝕋, x ∉ ⋃ i, ((↑) : ℝ → 𝕋) '' Icc (c i) (c i + ℓ i)) :
    ∃ X : WArcList m, X.toSet = (⋃ i, ((↑) : ℝ → 𝕋) '' Icc (c i) (c i + ℓ i)) ∧
      X.mass = ∑ i, ℓ i := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hk : ∀ i, ∃ k : ℤ, x₀ < c i + k ∧ c i + ℓ i + k < x₀ + 1 := fun i =>
    exists_lift fun h => hx (mem_iUnion.2 ⟨i, h⟩)
  choose k hk using hk
  set y : Fin m → ℝ × ℝ := fun i => (c i + k i, c i + ℓ i + k i)
  have hyle : ∀ i, (y i).1 ≤ (y i).2 := fun i => by simp only [y]; linarith [hℓ i]
  have hyimg : ∀ i, ((↑) : ℝ → 𝕋) '' Icc (y i).1 (y i).2 = ((↑) : ℝ → 𝕋) '' Icc (c i) (c i + ℓ i) :=
    fun i => image_Icc_add_int _ _ (k i)
  have hysep : ∀ i j, i ≠ j → (y i).2 < (y j).1 ∨ (y j).2 < (y i).1 := by
    intro i j hij
    by_contra hc
    push Not at hc
    set t := max (y i).1 (y j).1
    have hti : t ∈ Icc (y i).1 (y i).2 := ⟨le_max_left _ _, max_le (hyle i) hc.1⟩
    have htj : t ∈ Icc (y j).1 (y j).2 := ⟨le_max_right _ _, max_le hc.2 (hyle j)⟩
    have h1 : ((t : ℝ) : 𝕋) ∈ ((↑) : ℝ → 𝕋) '' Icc (c i) (c i + ℓ i) := hyimg i ▸ ⟨t, hti, rfl⟩
    have h2 : ((t : ℝ) : 𝕋) ∈ ((↑) : ℝ → 𝕋) '' Icc (c j) (c j + ℓ j) := hyimg j ▸ ⟨t, htj, rfl⟩
    exact Set.disjoint_left.1 (hdis hij) h1 h2
  have hyinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    rcases hysep i j hne with h | h
    · rw [hij] at h; linarith [hyle j]
    · rw [hij] at h; linarith [hyle j]
  set R := Finset.univ.image y
  have hRcard : R.card = m := by
    rw [Finset.card_image_of_injective _ hyinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_pos_le (ι := Fin m × Fin m)
    (fun z => if (y z.1).2 < (y z.2).1 then (y z.2).1 - (y z.1).2 else (y z.1).1 - (y z.2).2)
    (fun z => z.1 ≠ z.2) (by
      intro z hz
      split_ifs with h
      · linarith
      · rcases hysep _ _ hz with h' | h'
        · exact absurd h' h
        · linarith)
  have hRsep : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → a.2 + δ₁ < b.1 ∨ b.2 + δ₁ < a.1 := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    have hij : i ≠ j := fun h => hab (h ▸ rfl)
    have := hδ₁' (i, j) hij
    simp only at this
    split_ifs at this with h
    · left; linarith
    · right; linarith
  have hRle : ∀ a ∈ R, a.1 ≤ a.2 := by
    intro a ha; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact hyle i
  have hRne : R.Nonempty := ⟨y ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨l, E, hE⟩ := exists_sorted R hRne δ₁ hRle hRsep hδ₁
  have hlm : l + 1 = m := by
    rw [← hRcard, ← Fintype.card_coe, ← Fintype.card_congr E, Fintype.card_fin]
  subst hlm
  have hwin : ∀ a ∈ R, x₀ < a.1 ∧ a.2 < x₀ + 1 := by
    intro a ha; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact ⟨(hk i).1, (hk i).2⟩
  refine ⟨⟨fun q => (E q).1.1, fun q => (E q).1.2, fun q => hRle _ (E q).2,
    fun q q' h => by linarith [hE q q' h], fun q q' => by
      linarith [(hwin _ (E q).2).1, (hwin _ (E q').2).2]⟩, ?_, ?_⟩
  · show (⋃ q, ((↑) : ℝ → 𝕋) '' Icc (E q).1.1 (E q).1.2) = _
    rw [E.surjective.iUnion_comp (fun a : R => ((↑) : ℝ → 𝕋) '' Icc a.1.1 a.1.2)]
    ext w
    simp only [mem_iUnion, Subtype.exists, exists_prop, R, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, hw⟩; exact ⟨i, (hyimg i) ▸ hw⟩
    · rintro ⟨i, hw⟩; exact ⟨y i, ⟨i, rfl⟩, (hyimg i).symm ▸ hw⟩
  · show ∑ q, ((E q).1.2 - (E q).1.1) = _
    rw [Fintype.sum_equiv E (fun q => (E q).1.2 - (E q).1.1) (fun a : R => a.1.2 - a.1.1)
      (fun q => rfl), Finset.sum_coe_sort R (fun a => a.2 - a.1),
      Finset.sum_image (fun i _ j _ h => hyinj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [y]; ring

end Reduction
