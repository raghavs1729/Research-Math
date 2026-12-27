import P.Bridge.Defs
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Extension of characters from a closed subgroup of `𝕋^ℕ`

`extend_char`: for a closed subgroup `H ≤ Amb = 𝕋^ℕ`, every continuous character `ε : H → 𝕋` is the
restriction of a continuous character of `Amb`.

Proof: the restrictions `e ∘ χ|_H` (`e = toCircle`) of the characters `χ` of `Amb` span
a star subalgebra of `C(H, ℂ)` that separates points (coordinates), hence is dense (Stone–Weierstrass).
Approximate `e ∘ ε` within `1/2` by an element `a` of the span. If no restriction equals `ε`, the
functional `L a = ∫ conj (e ∘ ε) · a dm_H` (Haar probability of `H`) kills every restriction (integral of
a nontrivial character is `0` by invariance), hence `a`; but `L (e ∘ ε) = 1` and `|L (e∘ε) − L a| < 1/2`.
-/

open MeasureTheory Topology Set ComplexConjugate

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

/-- The exponential `𝕋 → ℂ`. -/
noncomputable def ex (y : 𝕋) : ℂ := (AddCircle.toCircle y : ℂ)

lemma continuous_ex : Continuous ex := continuous_subtypeVal.comp AddCircle.continuous_toCircle

lemma ex_add (x y : 𝕋) : ex (x + y) = ex x * ex y := by
  simp [ex, AddCircle.toCircle_add]

lemma ex_zero : ex 0 = 1 := by simp [ex, AddCircle.toCircle_zero]

lemma norm_ex (x : 𝕋) : ‖ex x‖ = 1 := by simp [ex]

lemma ex_neg (x : 𝕋) : ex (-x) = conj (ex x) := by
  have h1 : ex (-x) * ex x = 1 := by rw [← ex_add, neg_add_cancel, ex_zero]
  have h2 : conj (ex x) * ex x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ex]; simp
  exact mul_right_cancel₀ (by intro h; simpa [h] using norm_ex x) (h1.trans h2.symm)

lemma ex_injective : Function.Injective ex := by
  intro x y h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

variable (H : AddSubgroup Amb)

/-- Restriction to `H` of a character of `Amb`, composed with `ex`. -/
noncomputable def resChar (χ : ContinuousAddMonoidHom Amb 𝕋) : C(H, ℂ) :=
  ⟨fun h => ex (χ h), continuous_ex.comp (χ.continuous.comp continuous_subtypeVal)⟩

lemma resChar_add (χ₁ χ₂ : ContinuousAddMonoidHom Amb 𝕋) :
    resChar H (χ₁ + χ₂) = resChar H χ₁ * resChar H χ₂ := by
  ext h; simp [resChar, ex_add]

lemma resChar_zero : resChar H 0 = 1 := by
  ext h; simp [resChar, ex_zero]

lemma star_resChar (χ : ContinuousAddMonoidHom Amb 𝕋) : star (resChar H χ) = resChar H (-χ) := by
  ext h; simp [resChar, ex_neg]

/-- The span of the restricted characters, as a star subalgebra of `C(H, ℂ)`. -/
noncomputable def charAlg : StarSubalgebra ℂ C(H, ℂ) where
  carrier := (Submodule.span ℂ (range (resChar H)) : Set C(H, ℂ))
  mul_mem' := by
    intro a b ha hb
    have : a * b ∈ Submodule.span ℂ (range (resChar H)) * Submodule.span ℂ (range (resChar H)) :=
      Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨χ₁, rfl⟩, _, ⟨χ₂, rfl⟩, rfl⟩
    exact ⟨χ₁ + χ₂, resChar_add H χ₁ χ₂⟩
  one_mem' := Submodule.subset_span ⟨0, resChar_zero H⟩
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, resChar_zero H⟩)
  star_mem' := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [star_resChar]
      exact Submodule.subset_span ⟨-χ, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

/-- The coordinate projections as characters. -/
noncomputable def coordChar (j : ℕ) : ContinuousAddMonoidHom Amb 𝕋 :=
  ⟨Pi.evalAddMonoidHom (fun _ : ℕ => 𝕋) j, continuous_apply j⟩

lemma charAlg_separatesPoints : (charAlg H).SeparatesPoints := by
  intro x y hxy
  have : (x : Amb) ≠ y := fun h => hxy (Subtype.ext h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 this
  refine ⟨_, ⟨resChar H (coordChar j), Submodule.subset_span ⟨coordChar j, rfl⟩, rfl⟩, ?_⟩
  intro h
  exact hj (ex_injective h)

/-- The Haar probability of a compact subgroup. -/
noncomputable def haarH [CompactSpace H] : Measure H :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)

instance [CompactSpace H] : (haarH H).IsAddLeftInvariant := by
  unfold haarH; infer_instance

instance [CompactSpace H] : IsFiniteMeasureOnCompacts (haarH H) := by
  unfold haarH; infer_instance

instance [CompactSpace H] : IsFiniteMeasure (haarH H) := by
  unfold haarH; infer_instance

lemma haarH_univ [CompactSpace H] : haarH H univ = 1 := by
  have := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at this

/-- The integral of a nontrivial character vanishes. -/
lemma integral_char_eq_zero [CompactSpace H] (φ : ContinuousAddMonoidHom H 𝕋) (x₀ : H)
    (hx₀ : φ x₀ ≠ 0) : ∫ h, ex (φ h) ∂(haarH H) = 0 := by
  have h1 := integral_add_left_eq_self (μ := haarH H) (fun h => ex (φ h)) x₀
  simp only [map_add, ex_add] at h1
  rw [integral_const_mul] at h1
  have hne : ex (φ x₀) ≠ 1 := by
    intro h; apply hx₀; apply ex_injective; rw [h, ex_zero]
  have : (ex (φ x₀) - 1) * ∫ h, ex (φ h) ∂(haarH H) = 0 := by rw [sub_mul, h1]; ring
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

/-- **G10: characters of a closed subgroup of `𝕋^ℕ` extend.** -/
theorem extend_char (hH : IsClosed (H : Set Amb)) (ε : ContinuousAddMonoidHom H 𝕋) :
    ∃ χ : ContinuousAddMonoidHom Amb 𝕋, ∀ h : H, χ h = ε h := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  set m := haarH H
  have hm : m univ = 1 := haarH_univ H
  have hmr : m.real univ = 1 := by simp [Measure.real, hm]
  set f : C(H, ℂ) := ⟨fun h => ex (ε h), continuous_ex.comp ε.continuous⟩ with hf
  by_contra hno
  push Not at hno
  -- the functional
  let L : C(H, ℂ) → ℂ := fun a => ∫ h, conj (f h) * a h ∂m
  have hint : ∀ a : C(H, ℂ), Integrable (fun h => conj (f h) * a h) m := fun a =>
    ((Complex.continuous_conj.comp f.continuous).mul a.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLchar : ∀ χ, L (resChar H χ) = 0 := by
    intro χ
    obtain ⟨h₀, hh₀⟩ := hno χ
    let φ : ContinuousAddMonoidHom H 𝕋 :=
      ⟨(χ : Amb →+ 𝕋).comp H.subtype - (ε : H →+ 𝕋),
        (χ.continuous.comp continuous_subtypeVal).sub ε.continuous⟩
    have hφ : φ h₀ ≠ 0 := by
      change χ h₀ - ε h₀ ≠ 0; exact sub_ne_zero.2 hh₀
    have := integral_char_eq_zero H φ h₀ hφ
    refine Eq.trans ?_ this
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    change conj (ex (ε h)) * ex (χ h) = ex (χ h - ε h)
    rw [sub_eq_add_neg, ex_add, ex_neg, mul_comm]
  have hLspan : ∀ a ∈ Submodule.span ℂ (range (resChar H)), L a = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨χ, rfl⟩ := hx; exact hLchar χ
    | zero => simp [L]
    | add x y _ _ hx hy =>
      change ∫ h, conj (f h) * (x h + y h) ∂m = 0
      simp only [mul_add]
      rw [integral_add (hint x) (hint y)]
      change L x + L y = 0
      rw [hx, hy, add_zero]
    | smul c x _ hx =>
      change ∫ h, conj (f h) * (c * x h) ∂m = 0
      have : (fun h => conj (f h) * (c * x h)) = fun h => c * (conj (f h) * x h) := by
        funext h; ring
      rw [this, integral_const_mul]
      change c * L x = 0
      rw [hx, mul_zero]
  -- density
  have hdense : f ∈ (charAlg H).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (charAlg_separatesPoints H)]
    trivial
  have hdense' : f ∈ closure (charAlg H : Set C(H, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe]; exact hdense
  rw [Metric.mem_closure_iff] at hdense'
  obtain ⟨a, ha, hfa⟩ := hdense' (1 / 2) (by norm_num)
  have hLa : L a = 0 := hLspan a ha
  have hLf : L f = 1 := by
    have : (fun h => conj (f h) * f h) = fun _ => (1 : ℂ) := by
      funext h
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [hf, norm_ex]
    change ∫ h, conj (f h) * f h ∂m = 1
    rw [this, integral_const, hmr, one_smul]
  have hdiff : ‖L f - L a‖ ≤ 1 / 2 := by
    have : L f - L a = ∫ h, conj (f h) * (f h - a h) ∂m := by
      change ∫ h, conj (f h) * f h ∂m - ∫ h, conj (f h) * a h ∂m = _
      rw [← integral_sub (hint f) (hint a)]
      congr 1; funext h; ring
    rw [this]
    have hb : ∀ h, ‖conj (f h) * (f h - a h)‖ ≤ 1 / 2 := by
      intro h
      rw [norm_mul, Complex.norm_conj]
      have h1 : ‖f h‖ = 1 := by simp [hf, norm_ex]
      rw [h1, one_mul]
      have h2 : ‖f h - a h‖ ≤ ‖f - a‖ := (f - a).norm_coe_le_norm h
      have h3 : ‖f - a‖ = dist f a := (dist_eq_norm f a).symm
      linarith [hfa.le]
    have := norm_integral_le_of_norm_le_const (μ := m) (Filter.Eventually.of_forall hb)
    rwa [hmr, mul_one] at this
  rw [hLf, hLa, sub_zero, norm_one] at hdiff
  norm_num at hdiff

end BridgePlan.Windows
