import P.Bridge.Reduce.L5Contacts
import Mathlib.Analysis.Fourier.AddCircle
import P.Bridge.Defs
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import P.Bridge.Interfaces

/-!
# Block `Reduce`, layer `L6Characters`

The parts `Torus.CircleChar`, `Torus.CharAmb`, `Torus.ExtendChar`, `Torus.Gamma`, `Torus.Double`, `Torus.Free`, `Torus.Unique`, `Torus.Surj`, `Torus.Torus`, one `section` each.
Each section treats one step of the reduction.
-/

/-! ## Part `Torus.CircleChar` -/

section

/-!
# Block `Reduce`, 5.5 (T5): the continuous characters of the circle are `t ↦ n • t`

`char_circle`: a continuous additive endomorphism of `𝕋 = ℝ/ℤ` is `t ↦ n • t` for some `n : ℤ`.
Proof: `f = e ∘ φ` has a nonzero Fourier coefficient `c_n` (otherwise its Fourier series, summable,
sums to `f = 0`); computing the coefficient of `f(· + s) = f(s) f` in two ways gives
`c_n f(s) = c_n e(ns)`.
-/

open MeasureTheory
open AddCircle (toCircle toCircle_add toCircle_zero continuous_toCircle injective_toCircle haarAddCircle)

namespace BridgePlan.Torus

local notation "𝕋" => UnitAddCircle

lemma fourier_add_pt (n : ℤ) (x y : 𝕋) : AddCircle.fourier n (x + y) = AddCircle.fourier n x * AddCircle.fourier n y := by
  simp only [AddCircle.fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

theorem char_circle (φ : ContinuousAddMonoidHom 𝕋 𝕋) : ∃ n : ℤ, ∀ t, φ t = n • t := by
  set f : C(𝕋, ℂ) := ⟨fun t => (toCircle (φ t) : ℂ),
    continuous_subtypeVal.comp (continuous_toCircle.comp φ.continuous)⟩ with hf
  have hfadd : ∀ s t, f (t + s) = f s * f t := fun s t => by
    simp only [hf, ContinuousMap.coe_mk, map_add, toCircle_add, Circle.coe_mul, mul_comm]
  obtain ⟨n, hn⟩ : ∃ n, AddCircle.fourierCoeff f n ≠ 0 := by
    by_contra h
    push Not at h
    have hs : Summable (AddCircle.fourierCoeff f) := by
      rw [show AddCircle.fourierCoeff f = fun _ => 0 from funext h]; exact summable_zero
    have h0 := AddCircle.hasSum_fourier_series_apply_of_summable hs 0
    simp only [h, zero_smul] at h0
    have h1 : f 0 = 0 := (hasSum_zero.unique h0).symm
    simp [hf, toCircle_zero] at h1
  refine ⟨n, fun s => ?_⟩
  -- the coefficient of the translate, in two ways
  have h1 : ∫ t, AddCircle.fourier (-n) t • f (t + s) ∂haarAddCircle = f s * AddCircle.fourierCoeff f n := by
    simp_rw [hfadd s, smul_eq_mul]
    rw [AddCircle.fourierCoeff, ← integral_const_mul]
    congr 1; funext t; simp only [smul_eq_mul]; ring
  have h2 : ∫ t, AddCircle.fourier (-n) t • f (t + s) ∂haarAddCircle = AddCircle.fourier n s * AddCircle.fourierCoeff f n := by
    have := integral_add_right_eq_self (μ := haarAddCircle) (fun t => AddCircle.fourier (-n) (t - s) • f t) s
    simp only [add_sub_cancel_right] at this
    rw [this, AddCircle.fourierCoeff, ← integral_const_mul]
    congr 1; funext t
    have hneg : AddCircle.fourier (-n) (-s) = AddCircle.fourier n s := by
      simp only [AddCircle.fourier_apply, smul_neg, neg_smul, neg_neg]
    rw [sub_eq_add_neg, fourier_add_pt, hneg, smul_eq_mul, smul_eq_mul]
    ring
  have h3 : AddCircle.fourierCoeff f n * (f s - AddCircle.fourier n s) = 0 := by rw [mul_sub, mul_comm, ← h1, mul_comm, ← h2, sub_self]
  have h4 : f s = AddCircle.fourier n s := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hn)
  simp only [hf, ContinuousMap.coe_mk, AddCircle.fourier_apply] at h4
  exact injective_toCircle one_ne_zero (Subtype.ext h4)

end BridgePlan.Torus

end

/-! ## Part `Torus.CharAmb` -/

section

/-!
# Block `Reduce`, 5.5 (T5): the continuous characters of `Amb = 𝕋^ℕ`

`char_amb`: every continuous character of `𝕋^ℕ` is `x ↦ Σ_{k<N} c_k • x_k` for some `N` and
integers `c_k`. Proof: by continuity it is small, hence zero, on `{x : x_k = 0 for k < N}` (no
nontrivial subgroup of `𝕋` lies in the ball of radius `1/4`), so it is the sum of its restrictions to
the first `N` axes, which are characters of `𝕋` (`char_circle`).
-/

open Set Topology

namespace BridgePlan.Torus

local notation "𝕋" => UnitAddCircle

/-- No nontrivial subgroup of `𝕋` lies in the ball of radius `1/4`. -/
lemma eq_zero_of_forall_nsmul_norm_lt (a : 𝕋) (h : ∀ m : ℕ, ‖m • a‖ < 1 / 4) : a = 0 := by
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective a
  set r := r₀ - round r₀
  have hr : ((r : ℝ) : 𝕋) = (r₀ : 𝕋) := by
    simp only [r]
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round r₀, by simp⟩
  have hra : |r| ≤ 1 / 2 := by simpa [r] using abs_sub_round r₀
  change ((r₀ : ℝ) : 𝕋) = 0
  rw [← hr]
  have hnorm : ∀ x : ℝ, |x| ≤ 1 / 2 → ‖(x : 𝕋)‖ = |x| := fun x hx =>
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using hx)
  have h1 := h 1
  rw [one_smul, ← hr, hnorm r hra] at h1
  by_contra hne
  have hr0 : r ≠ 0 := fun h0 => hne (by rw [h0]; simp)
  have hpos : 0 < |r| := abs_pos.2 hr0
  set m := ⌈1 / (4 * |r|)⌉₊
  have hm1 : 1 / (4 * |r|) ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < 1 / (4 * |r|) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hlow : 1 / 4 ≤ m * |r| := by
    rw [div_le_iff₀ (by positivity)] at hm1; nlinarith
  have hup : (m : ℝ) * |r| < 1 / 2 := by
    have : (m : ℝ) * |r| < (1 / (4 * |r|) + 1) * |r| := mul_lt_mul_of_pos_right hm2 hpos
    rw [add_mul, div_mul_eq_mul_div, one_mul, mul_comm 4 |r|, ← div_div, div_self hpos.ne'] at this
    linarith
  have hm := h m
  rw [← hr, ← AddCircle.coe_nsmul, nsmul_eq_mul, hnorm _ (by rw [abs_mul, Nat.abs_cast]; linarith),
    abs_mul, Nat.abs_cast] at hm
  linarith

/-- The `k`-th axis of `𝕋^ℕ`. -/
def axisHom (k : ℕ) : ContinuousAddMonoidHom 𝕋 Amb :=
  ⟨AddMonoidHom.single (fun _ : ℕ => 𝕋) k, by exact continuous_single (A := fun _ : ℕ => 𝕋) k⟩

lemma axisHom_apply (k : ℕ) (t : 𝕋) : axisHom k t = Pi.single k t := rfl

/-- **Characters of `𝕋^ℕ` are finite integer combinations of the coordinates.** -/
theorem char_amb (χ : ContinuousAddMonoidHom Amb 𝕋) :
    ∃ N : ℕ, ∃ c : ℕ → ℤ, ∀ x : Amb, χ x = ∑ k ∈ Finset.range N, c k • x k := by
  -- `χ` vanishes on the points with first `N` coordinates zero
  have hV : IsOpen (χ ⁻¹' Metric.ball 0 (1 / 4)) := Metric.isOpen_ball.preimage χ.continuous
  have h0 : (0 : Amb) ∈ χ ⁻¹' Metric.ball 0 (1 / 4) := by simp
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hV 0 h0
  set N := I.sup id + 1
  have hK : ∀ x : Amb, (∀ k < N, x k = 0) → χ x = 0 := by
    intro x hx
    apply eq_zero_of_forall_nsmul_norm_lt
    intro m
    have hmem : m • x ∈ (I : Set ℕ).pi u := by
      intro k hk
      have hkN : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      simp only [Pi.smul_apply, hx k hkN, smul_zero]
      exact (hu k hk).2
    have := hsub hmem
    simpa [mem_preimage, Metric.mem_ball, dist_zero_right, map_nsmul] using this
  -- the axes
  have hc : ∀ k, ∃ n : ℤ, ∀ t, χ (axisHom k t) = n • t := fun k =>
    char_circle (χ.comp (axisHom k))
  choose c hcc using hc
  refine ⟨N, c, fun x => ?_⟩
  set y := x - ∑ k ∈ Finset.range N, axisHom k (x k)
  have hy : ∀ k < N, y k = 0 := by
    intro k hk
    simp only [y, Pi.sub_apply, Finset.sum_apply, axisHom_apply, Pi.single_apply]
    rw [Finset.sum_ite_eq (Finset.range N) k, if_pos (Finset.mem_range.2 hk), sub_self]
  have hx : x = y + ∑ k ∈ Finset.range N, axisHom k (x k) := by simp [y]
  rw [hx, map_add, hK y hy, zero_add, map_sum]
  apply Finset.sum_congr rfl fun k _ => ?_
  rw [hcc k]
  congr 1
  simp only [y, sub_add_cancel]

end BridgePlan.Torus

end

/-! ## Part `Torus.ExtendChar` -/

section

/-!
# Block `Reduce`, 5.5 (T5): extension of characters from a closed subgroup of `𝕋^ℕ`

Same proof as the Windows block (`P/Bridge/Windows/ExtendChar.lean`), reproduced here so that this
block compiles on its own.

`extend_char`: for a closed subgroup `H ≤ Amb = 𝕋^ℕ`, every continuous character `ε : H → 𝕋` is the
restriction of a continuous character of `Amb`.

Proof: the restrictions `e ∘ χ|_H` (`e = toCircle`) of the characters `χ` of `Amb` span
a star subalgebra of `C(H, ℂ)` that separates points (coordinates), hence is dense (Stone–Weierstrass).
Approximate `e ∘ ε` within `1/2` by an element `a` of the span. If no restriction equals `ε`, the
functional `L a = ∫ conj (e ∘ ε) · a dm_H` (Haar probability of `H`) kills every restriction (integral of
a nontrivial character is `0` by invariance), hence `a`; but `L (e ∘ ε) = 1` and `|L (e∘ε) − L a| < 1/2`.
-/

open MeasureTheory Topology Set ComplexConjugate

namespace BridgePlan.Torus.G10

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

end BridgePlan.Torus.G10

end

/-! ## Part `Torus.Gamma` -/

section

/-!
# Block `Reduce`, 5.5 (T5): the character group `Γ` of the limit group

`Γ` is the `ℤ`-module of functions `G → 𝕋` that are integer combinations of the coordinates
(`charMap`), i.e. the restrictions of the characters of `𝕋^ℕ` (`char_amb`).

* `Γ_mem_of_char`: the restriction of any character of `𝕋^ℕ` lies in `Γ`.
* `Γ_torsionFree`: `Γ` is torsion free (`G` is connected).
-/

open Set Topology

namespace BridgePlan.Torus

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} (hG : GoodLimit F)

local notation "GG" => (hG.L.G : Set Amb)

/-- Integer combinations of coordinates, as functions on `G`. -/
noncomputable def charMap : (ℕ →₀ ℤ) →ₗ[ℤ] (hG.L.G → 𝕋) :=
  Finsupp.linearCombination ℤ fun k (x : hG.L.G) => (x : Amb) k

/-- The character group of `G`. -/
noncomputable def Γ : Submodule ℤ (hG.L.G → 𝕋) := LinearMap.range (charMap hG)

lemma charMap_apply (c : ℕ →₀ ℤ) (x : hG.L.G) :
    charMap hG c x = c.sum fun k n => n • (x : Amb) k := by
  simp only [charMap, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]

lemma charMap_add (c : ℕ →₀ ℤ) (x y : hG.L.G) : charMap hG c (x + y) = charMap hG c x + charMap hG c y := by
  simp only [charMap_apply, AddSubgroup.coe_add, Pi.add_apply, smul_add, Finsupp.sum, Finset.sum_add_distrib]

lemma continuous_charMap (c : ℕ →₀ ℤ) : Continuous (charMap hG c) := by
  have : charMap hG c = fun x : hG.L.G => c.sum fun k n => n • (x : Amb) k := funext (charMap_apply hG c)
  rw [this]
  exact continuous_finsetSum _ fun k _ =>
    (continuous_zsmul _).comp ((continuous_apply k).comp continuous_subtypeVal)

/-- The restriction of a character of `𝕋^ℕ` lies in `Γ`. -/
lemma Γ_mem_of_char (χ : ContinuousAddMonoidHom Amb 𝕋) : (fun x : hG.L.G => χ x) ∈ Γ hG := by
  obtain ⟨N, c, hc⟩ := char_amb χ
  refine ⟨∑ k ∈ Finset.range N, Finsupp.single k (c k), funext fun x => ?_⟩
  rw [map_sum, hc, Finset.sum_apply]
  apply Finset.sum_congr rfl fun k _ => ?_
  simp [charMap_apply, Finsupp.sum_single_index]

/-- A point of `𝕋` killed by `n ≠ 0` and of norm `< 1/(2|n|)` is zero. -/
lemma eq_zero_of_zsmul_small {n : ℤ} (hn : n ≠ 0) {t : 𝕋} (ht : n • t = 0)
    (hsmall : ‖t‖ < 1 / (2 * |n|)) : t = 0 := by
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  set r := r₀ - round r₀
  have hr : ((r : ℝ) : 𝕋) = (r₀ : 𝕋) := by
    simp only [r]
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round r₀, by simp⟩
  have hra : |r| ≤ 1 / 2 := by simpa [r] using abs_sub_round r₀
  have hnorm : ∀ x : ℝ, |x| ≤ 1 / 2 → ‖(x : 𝕋)‖ = |x| := fun x hx =>
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using hx)
  change ((r₀ : ℝ) : 𝕋) = 0
  rw [← hr] at hsmall ht ⊢
  rw [hnorm r hra] at hsmall
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have hnr : |(n : ℝ) * r| < 1 / 2 := by
    rw [abs_mul]
    calc |(n : ℝ)| * |r| < |(n : ℝ)| * (1 / (2 * |(n : ℝ)|)) := by
          apply mul_lt_mul_of_pos_left _ (by linarith)
          simpa [Int.cast_abs] using hsmall
      _ = 1 / 2 := by field_simp
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul] at ht
  have := hnorm _ hnr.le
  rw [ht, norm_zero] at this
  have h0 : (n : ℝ) * r = 0 := abs_eq_zero.1 this.symm
  have hr0 : r = 0 := (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hn)
  rw [hr0]; simp

/-- **`Γ` is torsion free.** -/
lemma Γ_torsionFree {f : hG.L.G → 𝕋} (hf : f ∈ Γ hG) {n : ℤ} (hn : n ≠ 0) (h : n • f = 0) :
    f = 0 := by
  obtain ⟨c, rfl⟩ := hf
  have : ConnectedSpace hG.L.G := isConnected_iff_connectedSpace.1 hG.L.connected
  set ε : ℝ := 1 / (2 * |n|)
  have hK : {x | charMap hG c x = 0} = charMap hG c ⁻¹' Metric.ball 0 ε := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_zero_right]
    constructor
    · intro hx; rw [hx, norm_zero]; positivity
    · intro hx
      exact eq_zero_of_zsmul_small hn (by simpa using congrFun h x) (by simpa [ε] using hx)
  have hclopen : IsClopen {x | charMap hG c x = 0} := by
    refine ⟨isClosed_eq (continuous_charMap hG c) continuous_const, ?_⟩
    rw [hK]; exact Metric.isOpen_ball.preimage (continuous_charMap hG c)
  have hne : ({x | charMap hG c x = 0} : Set hG.L.G).Nonempty := by
    refine ⟨0, ?_⟩
    have := charMap_add hG c 0 0
    simp only [add_zero, mem_ofPred_eq] at this ⊢
    exact (add_eq_left.1 this.symm)
  have huniv := hclopen.eq_univ hne
  funext x
  have : x ∈ {x | charMap hG c x = 0} := huniv ▸ mem_univ x
  exact this

end BridgePlan.Torus

end

/-! ## Part `Torus.Double` -/

section

/-!
# Block `Reduce`, 5.5 (T5): `2Γ ⊆ Γ_n` (paper w5, proof of Prop. `prop:torus`)

If `2H_n = 0`, then for every `f ∈ Γ` the character `2f` vanishes on `H_n`, so it factors through
the truncation `Y = q(G)` to the coordinates `≤ n`; the factor is a character of the closed subgroup
`Y ≤ 𝕋^ℕ`, which extends (G10) and is an integer combination of coordinates (`char_amb`). Hence
`2f` is an integer combination of the coordinates `≤ n`.
-/

open Set Topology

namespace BridgePlan.Torus

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} (hG : GoodLimit F)

/-- Truncation to the coordinates `≤ n`. -/
def truncHom (n : ℕ) : ContinuousAddMonoidHom Amb Amb where
  toFun x k := if k ≤ n then x k else 0
  map_zero' := by funext k; simp
  map_add' x y := by funext k; by_cases hk : k ≤ n <;> simp [hk]
  continuous_toFun := continuous_pi fun k => by
    by_cases hk : k ≤ n
    · simp only [hk, if_true]; exact continuous_apply k
    · simp only [hk, if_false]; exact continuous_const

lemma truncHom_apply (n : ℕ) (x : Amb) (k : ℕ) : truncHom n x k = if k ≤ n then x k else 0 := rfl

/-- The span of the coordinates `≤ n`, as functions on `G`. -/
noncomputable def Γ₀ (n : ℕ) : Submodule ℤ (hG.L.G → 𝕋) :=
  Submodule.span ℤ ((fun k (x : hG.L.G) => (x : Amb) k) '' Iic n)

lemma Γ₀_fg (n : ℕ) : (Γ₀ hG n).FG :=
  Submodule.fg_span ((finite_Iic n).image _)

/-- **`2Γ ⊆ Γ_n`.** -/
theorem two_smul_mem_Γ₀ {n : ℕ} (hn : ∀ g ∈ Hn hG n, g + g = 0) {f : hG.L.G → 𝕋} (hf : f ∈ Γ hG) :
    (2 : ℤ) • f ∈ Γ₀ hG n := by
  obtain ⟨c, rfl⟩ := hf
  set f := charMap hG c
  have hfadd : ∀ x y, f (x + y) = f x + f y := charMap_add hG c
  have hf0 : f 0 = 0 := by have := hfadd 0 0; simp only [add_zero] at this; exact add_eq_left.1 this.symm
  have hfsub : ∀ x y, f (x - y) = f x - f y := fun x y => by
    have := hfadd (x - y) y; rw [sub_add_cancel] at this; rw [this]; abel
  have hcomp : CompactSpace hG.L.G := isCompact_iff_compactSpace.1 hG.L.closed.isCompact
  -- the truncated group
  set q := truncHom n
  set Y : AddSubgroup Amb := hG.L.G.map (q : Amb →+ Amb)
  have hYc : IsClosed (Y : Set Amb) := by
    have : (Y : Set Amb) = q '' (hG.L.G : Set Amb) := by simp [Y, AddSubgroup.coe_map]
    rw [this]; exact (hG.L.closed.isCompact.image q.continuous).isClosed
  set qG : hG.L.G → Y := fun x => ⟨q x, AddSubgroup.mem_map_of_mem _ x.2⟩
  have hqG : Continuous qG := (q.continuous.comp continuous_subtypeVal).subtype_mk _
  have hsurj : Function.Surjective qG := by
    rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hquot : IsQuotientMap qG := IsClosedMap.isQuotientMap hqG.isClosedMap hqG hsurj
  -- well defined
  have hwd : ∀ x x', qG x = qG x' → (2 : ℤ) • f x = (2 : ℤ) • f x' := by
    intro x x' he
    have hd : ((x : Amb) - x') ∈ Hn hG n := by
      refine ⟨hG.L.G.sub_mem x.2 x'.2, fun k hk => ?_⟩
      have := congrFun (congrArg Subtype.val he) k
      simp only [qG, q, truncHom_apply, hk, if_true] at this
      simp [this]
    have h2 := hn _ hd
    have : (2 : ℤ) • f (x - x') = 0 := by
      rw [two_zsmul, ← hfadd]
      have : x - x' + (x - x') = 0 := Subtype.ext (by simpa using h2)
      rw [this, hf0]
    rw [hfsub, smul_sub, sub_eq_zero] at this; exact this
  set inv := Function.surjInv hsurj
  set ψ : Y → 𝕋 := fun y => (2 : ℤ) • f (inv y)
  have hψ : ∀ x, ψ (qG x) = (2 : ℤ) • f x := fun x =>
    hwd _ _ (Function.surjInv_eq hsurj (qG x))
  have hψc : Continuous ψ := by
    rw [hquot.continuous_iff]
    have : ψ ∘ qG = fun x => (2 : ℤ) • f x := funext hψ
    rw [this]; exact (continuous_zsmul 2).comp (continuous_charMap hG c)
  have hψadd : ∀ y y', ψ (y + y') = ψ y + ψ y' := by
    intro y y'
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨x', rfl⟩ := hsurj y'
    have : qG x + qG x' = qG (x + x') := Subtype.ext (by simp [qG])
    rw [this, hψ, hψ, hψ, hfadd, smul_add]
  set ψC : ContinuousAddMonoidHom Y 𝕋 :=
    ⟨⟨⟨ψ, by have := hψadd 0 0; simp only [add_zero] at this; exact add_eq_left.1 this.symm⟩, hψadd⟩, hψc⟩
  obtain ⟨χ', hχ'⟩ := G10.extend_char Y hYc ψC
  obtain ⟨N, c', hc'⟩ := char_amb χ'
  -- `2f` as a combination of coordinates `≤ n`
  have hfun : (2 : ℤ) • f = ∑ k ∈ (Finset.range N).filter (· ≤ n),
      c' k • (fun x : hG.L.G => (x : Amb) k) := by
    funext x
    have h1 : ((2 : ℤ) • f) x = χ' (q x) := by
      rw [Pi.smul_apply, ← hψ x]
      exact (hχ' (qG x)).symm
    rw [h1, hc', Finset.sum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl fun k _ => ?_
    rw [truncHom_apply]
    by_cases hk : k ≤ n <;> simp [hk]
  rw [hfun]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, (Finset.mem_filter.1 hk).2, rfl⟩)

end BridgePlan.Torus

end

/-! ## Part `Torus.Free` -/

section

/-!
# Block `Reduce`, 5.5 (T5): `Γ` is free of finite rank (paper w5, Prop. `prop:torus`)

If `2H_n = 0`, doubling embeds `Γ` into the finitely generated `Γ_n`, so `Γ` is finitely generated;
it is torsion free, hence free. A basis gives characters `χ_1, …, χ_d` of `𝕋^ℕ` that are
independent on `G` and separate the points of `G` (`exists_basis_chars`).
-/

open Set Topology

namespace BridgePlan.Torus

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} (hG : GoodLimit F)

/-- The character of `𝕋^ℕ` with integer coefficients `c`. -/
noncomputable def charOf (c : ℕ →₀ ℤ) : ContinuousAddMonoidHom Amb 𝕋 where
  toFun x := c.sum fun k n => n • x k
  map_zero' := by simp [Finsupp.sum]
  map_add' x y := by simp [Finsupp.sum, smul_add, Finset.sum_add_distrib]
  continuous_toFun := continuous_finsetSum _ fun k _ => (continuous_zsmul _).comp (continuous_apply k)

lemma charOf_eq (c : ℕ →₀ ℤ) (x : hG.L.G) : charOf c x = charMap hG c x := by
  rw [charMap_apply]; rfl

instance Γ_isTorsionFree : Module.IsTorsionFree ℤ (Γ hG) where
  isSMulRegular r hr := by
    have hr0 : r ≠ 0 := fun h => by subst h; exact not_isRegular_zero hr
    intro f g hfg
    have h : r • ((f : hG.L.G → 𝕋) - g) = 0 := by
      rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val hfg
    exact Subtype.ext (sub_eq_zero.1 (Γ_torsionFree hG (Submodule.sub_mem _ f.2 g.2) hr0 h))

lemma Γ_finite {n : ℕ} (hn : ∀ g ∈ Hn hG n, g + g = 0) : Module.Finite ℤ (Γ hG) := by
  have : IsNoetherian ℤ (Γ₀ hG n) := isNoetherian_of_fg_of_noetherian _ (Γ₀_fg hG n)
  let D : Γ hG →ₗ[ℤ] Γ₀ hG n :=
    { toFun := fun f => ⟨(2 : ℤ) • (f : hG.L.G → 𝕋), two_smul_mem_Γ₀ hG hn f.2⟩
      map_add' := fun f g => Subtype.ext (by simp [smul_add])
      map_smul' := fun r f => Subtype.ext (by simp [smul_comm (2 : ℤ) r]) }
  refine Module.Finite.of_injective D fun f g hfg => ?_
  have h : (2 : ℤ) • ((f : hG.L.G → 𝕋) - g) = 0 := by
    rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val hfg
  exact Subtype.ext (sub_eq_zero.1 (Γ_torsionFree hG (Submodule.sub_mem _ f.2 g.2) two_ne_zero h))

/-- **Basis characters.** -/
theorem exists_basis_chars {n : ℕ} (hn : ∀ g ∈ Hn hG n, g + g = 0) :
    ∃ d : ℕ, ∃ χs : Fin d → ContinuousAddMonoidHom Amb 𝕋,
      (∀ x ∈ hG.L.G, ∀ x' ∈ hG.L.G, (∀ l, χs l x = χs l x') → x = x') ∧
      (∀ k : Fin d → ℤ, (∀ x ∈ hG.L.G, ∑ l, k l • χs l x = 0) → k = 0) := by
  have := Γ_finite hG hn
  obtain ⟨d, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Γ hG)
  have hc : ∀ l, ∃ c : ℕ →₀ ℤ, charMap hG c = (b l : hG.L.G → 𝕋) := fun l => (b l).2
  choose c hc using hc
  refine ⟨d, fun l => charOf (c l), ?_, ?_⟩
  · intro x hx x' hx' h
    have hall : ∀ f : Γ hG, (f : hG.L.G → 𝕋) ⟨x, hx⟩ = (f : hG.L.G → 𝕋) ⟨x', hx'⟩ := by
      intro f
      rw [← b.sum_repr f]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_congr rfl fun l _ => ?_
      rw [← hc l, ← charOf_eq hG (c l) ⟨x, hx⟩, ← charOf_eq hG (c l) ⟨x', hx'⟩]
      exact congrArg _ (h l)
    funext k
    have hk := hall ⟨charMap hG (Finsupp.single k 1), ⟨_, rfl⟩⟩
    simpa [charMap_apply, Finsupp.sum_single_index] using hk
  · intro k hk
    have hsum : ∑ l, k l • b l = 0 := by
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        Submodule.coe_zero, Pi.zero_apply]
      rw [← hk x x.2]
      apply Finset.sum_congr rfl fun l _ => ?_
      rw [← hc l, ← charOf_eq hG (c l) x]
    exact funext fun l => (Fintype.linearIndependent_iff.1 b.linearIndependent) k hsum l

end BridgePlan.Torus

end

/-! ## Part `Torus.Unique` -/

section

/-!
# Block `Reduce`, 5.5 (T5): a probability measure on a closed subgroup of `𝕋^ℕ` with the Fourier
coefficients of Haar measure is Haar measure

`measure_eq_haar_of_char`: the restricted characters span a dense subalgebra of `C(T, ℂ)`
(Stone–Weierstrass, as in G10), so the two integrals agree on all continuous functions, and finite
measures on a metrizable space are determined by the integrals of bounded continuous functions.
-/

open MeasureTheory Set Topology ComplexConjugate

namespace BridgePlan.Torus

local notation "𝕋" => UnitAddCircle

open G10 (ex resChar charAlg charAlg_separatesPoints)

theorem measure_eq_haar_of_char (T : AddSubgroup Amb) [CompactSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν]
    (h : ∀ χ : ContinuousAddMonoidHom Amb 𝕋,
      ∫ t, resChar T χ t ∂ν = ∫ t, resChar T χ t ∂(G10.haarH T)) :
    ν = G10.haarH T := by
  have : TopologicalSpace.PseudoMetrizableSpace T :=
    TopologicalSpace.PseudoMetrizableSpace.subtype (T : Set Amb)
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric T
  haveI : IsProbabilityMeasure (G10.haarH T) := ⟨G10.haarH_univ T⟩
  set m := G10.haarH T
  have hint : ∀ (μ' : Measure T) [IsFiniteMeasure μ'] (a : C(T, ℂ)), Integrable a μ' := fun μ' _ a =>
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hspan : ∀ a ∈ Submodule.span ℂ (range (resChar T)), ∫ t, a t ∂ν = ∫ t, a t ∂m := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨χ, rfl⟩ := hx; exact h χ
    | zero => simp
    | add x y _ _ hx hy =>
      change ∫ t, (x t + y t) ∂ν = ∫ t, (x t + y t) ∂m
      rw [integral_add (hint ν x) (hint ν y), integral_add (hint m x) (hint m y), hx, hy]
    | smul c x _ hx =>
      change ∫ t, (c * x t) ∂ν = ∫ t, (c * x t) ∂m
      rw [integral_const_mul, integral_const_mul, hx]
  have hbound : ∀ (μ' : Measure T) [IsProbabilityMeasure μ'] (a : C(T, ℂ)),
      ‖∫ t, a t ∂μ'‖ ≤ ‖a‖ := fun μ' _ a => by
    have := norm_integral_le_of_norm_le_const (μ := μ') (Filter.Eventually.of_forall
      fun t => a.norm_coe_le_norm t)
    simpa using this
  -- equality on all continuous complex functions
  have hall : ∀ g : C(T, ℂ), ∫ t, g t ∂ν = ∫ t, g t ∂m := by
    intro g
    have hdense : g ∈ (charAlg T).topologicalClosure := by
      rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
        (charAlg_separatesPoints T)]
      trivial
    have hdense' : g ∈ closure (charAlg T : Set C(T, ℂ)) := by
      rw [← StarSubalgebra.topologicalClosure_coe]; exact hdense
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨a, ha, hga⟩ := Metric.mem_closure_iff.1 hdense' (ε / 2) (by positivity)
    have h1 : ∫ t, g t ∂ν - ∫ t, g t ∂m = ∫ t, (g - a) t ∂ν - ∫ t, (g - a) t ∂m := by
      have e1 : ∫ t, (g - a) t ∂ν = ∫ t, g t ∂ν - ∫ t, a t ∂ν := integral_sub (hint ν g) (hint ν a)
      have e2 : ∫ t, (g - a) t ∂m = ∫ t, g t ∂m - ∫ t, a t ∂m := integral_sub (hint m g) (hint m a)
      rw [e1, e2, hspan a ha]; ring
    rw [dist_eq_norm, h1]
    have hga' : ‖g - a‖ < ε / 2 := by rw [← dist_eq_norm]; exact hga
    calc ‖∫ t, (g - a) t ∂ν - ∫ t, (g - a) t ∂m‖
        ≤ ‖∫ t, (g - a) t ∂ν‖ + ‖∫ t, (g - a) t ∂m‖ := norm_sub_le _ _
      _ ≤ ‖g - a‖ + ‖g - a‖ := add_le_add (hbound ν _) (hbound m _)
      _ ≤ ε := by linarith
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have := hall ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  simp only [ContinuousMap.coe_mk, integral_ofReal] at this
  exact_mod_cast this

end BridgePlan.Torus

end

/-! ## Part `Torus.Surj` -/

section

/-!
# Block `Reduce`, 5.5 (T5): independent characters map `G` onto `𝕋^d`

`surj_of_independent`: if `χ_1, …, χ_d` are characters of `𝕋^ℕ` with no nontrivial integer relation
on `G`, then `x ↦ (χ_l x)_l` maps `G` onto `𝕋^d`. Proof: realize `𝕋^d` as the closed subgroup
`T = {y : y_k = 0 for k ≥ d}` of `𝕋^ℕ` and `Φ̂ x = (χ_0 x, …, χ_{d-1} x, 0, …)`. The image of `μ`
has the Fourier coefficients of the Haar measure of `T` (independence), so it is the Haar measure
of `T` (`measure_eq_haar_of_char`); it is carried by the closed set `Φ̂(G)`, so `Φ̂(G) = T`.
-/

open MeasureTheory Set Topology ComplexConjugate

namespace BridgePlan.Torus

local notation "𝕋" => UnitAddCircle

open G10 (ex ex_add ex_zero norm_ex ex_injective continuous_ex resChar integral_char_eq_zero)

variable {F : FailSeq} (hG : GoodLimit F)

local notation "μH" => (hG.L.μ : Measure Amb)

/-- The integral of a character nontrivial on `G` vanishes. -/
lemma integral_ex_eq_zero {φ : ContinuousAddMonoidHom Amb 𝕋} {g : Amb} (hg : g ∈ hG.L.G)
    (hφ : φ g ≠ 0) : ∫ x, ex (φ x) ∂μH = 0 := by
  have hinv := hG.L.invariant g hg
  have h1 : ∫ x, ex (φ (x + g)) ∂μH = ∫ x, ex (φ x) ∂μH := by
    conv_rhs => rw [← hinv]
    rw [integral_map (f := fun y => ex (φ y)) (measurable_add_const g).aemeasurable
      (continuous_ex.comp φ.continuous).aestronglyMeasurable]
  simp only [map_add, ex_add] at h1
  rw [integral_mul_const] at h1
  have hne : ex (φ g) ≠ 1 := fun h => hφ (ex_injective (by rw [h, ex_zero]))
  have : (ex (φ g) - 1) * ∫ x, ex (φ x) ∂μH = 0 := by
    rw [sub_mul, one_mul, mul_comm]; rw [h1]; ring
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

lemma integral_ex_eq_one {φ : ContinuousAddMonoidHom Amb 𝕋} (hφ : ∀ g ∈ hG.L.G, φ g = 0) :
    ∫ x, ex (φ x) ∂μH = 1 := by
  have : ∀ᵐ x ∂μH, ex (φ x) = 1 := by
    have hG' : ∀ᵐ x ∂μH, x ∈ hG.L.G :=
      measure_eq_zero_iff_ae_notMem.1 hG.L.carried |>.mono fun x hx => by simpa using hx
    filter_upwards [hG'] with x hx
    rw [hφ x hx, ex_zero]
  rw [integral_congr_ae this]; simp

variable {d : ℕ} (χs : Fin d → ContinuousAddMonoidHom Amb 𝕋)

/-- `Φ̂ x = (χ_0 x, …, χ_{d−1} x, 0, …)`. -/
noncomputable def embHom : ContinuousAddMonoidHom Amb Amb where
  toFun x k := if h : k < d then χs ⟨k, h⟩ x else 0
  map_zero' := by funext k; split_ifs <;> simp
  map_add' x y := by funext k; by_cases h : k < d <;> simp [h]
  continuous_toFun := continuous_pi fun k => by
    by_cases h : k < d
    · simp only [h, dif_pos]; exact (χs ⟨k, h⟩).continuous
    · simp only [h, dif_neg, not_false_eq_true]; exact continuous_const

lemma embHom_apply (x : Amb) (k : ℕ) :
    embHom χs x k = if h : k < d then χs ⟨k, h⟩ x else 0 := rfl

/-- `𝕋^d` inside `𝕋^ℕ`. -/
def Tsub (d : ℕ) : AddSubgroup Amb where
  carrier := {y | ∀ k, d ≤ k → y k = 0}
  add_mem' ha hb k hk := by simp [ha k hk, hb k hk]
  zero_mem' k _ := rfl
  neg_mem' ha k hk := by simp [ha k hk]

lemma isClosed_Tsub (d : ℕ) : IsClosed (Tsub d : Set Amb) := by
  have : (Tsub d : Set Amb) = ⋂ k ∈ Ici d, {y | y k = 0} := by ext y; simp [Tsub]
  rw [this]; exact isClosed_biInter fun k _ => isClosed_eq (continuous_apply k) continuous_const

instance (d : ℕ) : CompactSpace (Tsub d) :=
  isCompact_iff_compactSpace.1 (isClosed_Tsub d).isCompact

instance (d : ℕ) : (G10.haarH (Tsub d)).IsOpenPosMeasure := by unfold G10.haarH; infer_instance

lemma embHom_mem (x : Amb) : embHom χs x ∈ Tsub d := fun k hk => by
  simp [embHom_apply, not_lt.2 hk]

/-- The coefficient of a character of `𝕋^ℕ` composed with `Φ̂`. -/
lemma char_comp_embHom (χ : ContinuousAddMonoidHom Amb 𝕋) {N : ℕ} {c : ℕ → ℤ}
    (hc : ∀ x : Amb, χ x = ∑ k ∈ Finset.range N, c k • x k) (x : Amb) :
    χ (embHom χs x) = ∑ l : Fin d, (if (l : ℕ) < N then c l else 0) • χs l x := by
  rw [hc]
  set φ : ℕ → 𝕋 := fun k => embHom χs x k
  have hφ : ∀ l : Fin d, φ l = χs l x := fun l => by simp [φ, embHom_apply, l.2]
  have hφ0 : ∀ k, d ≤ k → φ k = 0 := fun k hk => by simp [φ, embHom_apply, not_lt.2 hk]
  set g : ℕ → 𝕋 := fun k => (if k < N then c k else 0) • φ k
  have hR : ∑ l : Fin d, (if (l : ℕ) < N then c l else 0) • χs l x = ∑ k ∈ Finset.range d, g k := by
    rw [← Fin.sum_univ_eq_sum_range g d]
    exact Finset.sum_congr rfl fun l _ => by simp only [g, hφ]
  have hL : ∑ k ∈ Finset.range N, c k • embHom χs x k = ∑ k ∈ Finset.range N, g k :=
    Finset.sum_congr rfl fun k hk => by simp [g, φ, Finset.mem_range.1 hk]
  rw [hR, hL]
  have h1 : ∑ k ∈ Finset.range N, g k = ∑ k ∈ Finset.range (N + d), g k :=
    Finset.sum_subset (Finset.range_mono (Nat.le_add_right N d)) fun k _ hk => by
      simp [g, not_lt.2 (Finset.mem_range.not.1 hk |> not_lt.1)]
  have h2 : ∑ k ∈ Finset.range d, g k = ∑ k ∈ Finset.range (N + d), g k :=
    Finset.sum_subset (Finset.range_mono (Nat.le_add_left d N)) fun k _ hk => by
      simp [g, hφ0 k (not_lt.1 (Finset.mem_range.not.1 hk))]
  rw [h1, h2]

/-- **Independent characters map `G` onto `𝕋^d`.** -/
theorem surj_of_independent
    (hind : ∀ k : Fin d → ℤ, (∀ x ∈ hG.L.G, ∑ l, k l • χs l x = 0) → k = 0)
    (z : Fin d → 𝕋) : ∃ x ∈ hG.L.G, ∀ l, χs l x = z l := by
  set Φ := embHom χs
  set T := Tsub d
  have hT : IsClosed (T : Set Amb) := isClosed_Tsub d
  set Y : Set Amb := Φ '' (hG.L.G : Set Amb)
  have hY : IsClosed Y := (hG.L.closed.isCompact.image (map_continuous Φ)).isClosed
  have hνA_T : ∀ᵐ y ∂(Measure.map (⇑Φ) μH), y ∈ T := by
    rw [ae_map_iff (p := fun y => y ∈ T) (map_continuous Φ).measurable.aemeasurable
      (by exact hT.measurableSet)]
    exact Filter.Eventually.of_forall fun x => embHom_mem χs x
  have hemb : MeasurableEmbedding (Subtype.val : T → Amb) :=
    MeasurableEmbedding.subtype_coe hT.measurableSet
  set νT : Measure T := (Measure.map (⇑Φ) μH).comap Subtype.val
  have hmapT : νT.map Subtype.val = (Measure.map (⇑Φ) μH) := by
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hνA_T
  haveI : IsProbabilityMeasure νT := ⟨by
    have := Measure.map_apply hemb.measurable MeasurableSet.univ (μ := νT)
    rw [preimage_univ, hmapT] at this
    rw [← this]; exact measure_univ⟩
  -- the Fourier coefficients
  have hchar : ∀ χ : ContinuousAddMonoidHom Amb 𝕋,
      ∫ t, resChar T χ t ∂νT = ∫ t, resChar T χ t ∂(G10.haarH T) := by
    intro χ
    have hL : ∫ t, resChar T χ t ∂νT = ∫ x, ex (χ (Φ x)) ∂μH := by
      change ∫ t, ex (χ (t : Amb)) ∂νT = _
      rw [← hemb.integral_map (g := fun y => ex (χ y)), hmapT,
        integral_map (f := fun y => ex (χ y)) (map_continuous Φ).measurable.aemeasurable
          (continuous_ex.comp (map_continuous χ)).aestronglyMeasurable]
    rw [hL]
    by_cases htriv : ∀ t ∈ T, χ t = 0
    · rw [show (fun x => ex (χ (Φ x))) = fun x => ex ((χ.comp Φ) x) from rfl,
        integral_ex_eq_one hG (φ := χ.comp Φ) fun g _ => htriv _ (embHom_mem χs g)]
      have : ∀ t : T, resChar T χ t = 1 := fun t => by
        simp [resChar, htriv t t.2, ex_zero]
      simp only [this, integral_const]
      simp [Measure.real, G10.haarH_univ]
    · push Not at htriv
      obtain ⟨t, ht, hχt⟩ := htriv
      obtain ⟨N, c, hc⟩ := char_amb χ
      set kv : Fin d → ℤ := fun l => if (l : ℕ) < N then c l else 0
      have hkv : kv ≠ 0 := by
        intro h0
        apply hχt
        rw [hc]
        apply Finset.sum_eq_zero fun k hk => ?_
        by_cases hkd : k < d
        · have := congrFun h0 ⟨k, hkd⟩
          simp only [kv, Finset.mem_range.1 hk, if_true, Pi.zero_apply] at this
          rw [this, zero_smul]
        · rw [ht k (not_lt.1 hkd), smul_zero]
      obtain ⟨x, hx, hxne⟩ : ∃ x ∈ hG.L.G, ∑ l, kv l • χs l x ≠ 0 := by
        by_contra hno; push Not at hno; exact hkv (hind kv hno)
      have hφ : (χ.comp Φ) x ≠ 0 := by
        change χ (Φ x) ≠ 0
        rw [char_comp_embHom χs χ hc]; exact hxne
      rw [show (fun x => ex (χ (Φ x))) = fun x => ex ((χ.comp Φ) x) from rfl,
        integral_ex_eq_zero hG hx hφ]
      symm
      exact integral_char_eq_zero T ⟨(χ : Amb →+ 𝕋).comp T.subtype, (map_continuous χ).comp continuous_subtypeVal⟩
        ⟨t, ht⟩ hχt
  have heq := measure_eq_haar_of_char T νT hchar
  -- the image is all of `T`
  have hTY : (T : Set Amb) ⊆ Y := by
    intro y hyT
    by_contra hyY
    set U : Set T := {t | (t : Amb) ∉ Y}
    have hUo : IsOpen U := hY.isOpen_compl.preimage continuous_subtypeVal
    have hpos : 0 < G10.haarH T U := hUo.measure_pos _ ⟨⟨y, hyT⟩, hyY⟩
    rw [← heq] at hpos
    have hnull : νT U = 0 := by
      rw [hemb.comap_apply]
      refine measure_mono_null (fun y hy => ?_) (show (Measure.map (⇑Φ) μH) Yᶜ = 0 from ?_)
      · obtain ⟨t, ht, rfl⟩ := hy; exact ht
      · rw [Measure.map_apply (map_continuous Φ).measurable hY.measurableSet.compl]
        exact measure_mono_null (fun x (hx : x ∈ Φ ⁻¹' Yᶜ) =>
          (show x ∈ (hG.L.G : Set Amb)ᶜ from fun hxG => hx ⟨x, hxG, rfl⟩)) hG.L.carried
    exact hpos.ne' hnull
  set zh : Amb := fun k => if h : k < d then z ⟨k, h⟩ else 0
  have hzh : zh ∈ T := fun k hk => by simp [zh, not_lt.2 hk]
  obtain ⟨x, hx, hxz⟩ := hTY hzh
  refine ⟨x, hx, fun l => ?_⟩
  have := congrFun hxz l
  simpa [Φ, embHom_apply, zh, l.2] using this

end BridgePlan.Torus

end

/-! ## Part `Torus.Torus` -/

section

/-!
# Block `Reduce`, item 5.5 FINITERANK: `G` is a finite-dimensional torus

`limit_is_torus_of_gridRadius`: from the conclusion of 5.2 (`GridRadius hG`, itself proved from 5.1),
there are `d ≥ 1` characters `χ_1, …, χ_d` of `𝕋^ℕ` such that `x ↦ (χ_l x)_l` is a bijection
`G → 𝕋^d` (paper w5, Prop. `prop:torus`).
-/

open Set MeasureTheory

namespace BridgePlan.Torus

variable {F : FailSeq} (hG : GoodLimit F)

lemma G_ne_bot : ∃ x ∈ hG.L.G, x ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨m0, m1, m2⟩ := mass_core hG
  have hα := hG.α_range
  have hne : ∀ i, (hG.Cr.openCore i).Nonempty := by
    intro i
    apply nonempty_of_measure_ne_zero (μ := (hG.L.μ : Measure Amb))
    rw [measure_openCore hG i]
    intro h0
    have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases h3 i with rfl | rfl | rfl
    · rw [h0, ENNReal.toReal_zero] at m0; linarith
    · rw [h0, ENNReal.toReal_zero] at m1; linarith
    · rw [h0, ENNReal.toReal_zero] at m2; linarith
  obtain ⟨a, ha⟩ := hne 0
  obtain ⟨b, hb⟩ := hne 1
  obtain ⟨c, hc⟩ := hne 2
  have ha0 := h a (openCore_subset_G hG 0 ha)
  have hb0 := h b (openCore_subset_G hG 1 hb)
  have hc0 := h c (openCore_subset_G hG 2 hc)
  subst ha0 hb0 hc0
  exact openCore_avoid hG (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) ha hb hc
    (by simp)

/-- **5.5 FINITERANK.** -/
theorem limit_is_torus_of_gridRadius (hR : GridRadius hG) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ χs : Fin d → ContinuousAddMonoidHom Amb UnitAddCircle,
      Set.BijOn (fun x i => χs i x) hG.L.G Set.univ := by
  obtain ⟨n, hn⟩ := two_Hn hG hR
  obtain ⟨d, χs, hinj, hind⟩ := exists_basis_chars hG hn
  refine ⟨d, ?_, χs, fun _ _ => mem_univ _, fun x hx x' hx' h => hinj x hx x' hx'
    fun l => congrFun h l, fun z _ => ?_⟩
  · by_contra hd
    push Not at hd
    have hd0 : d = 0 := by omega
    subst hd0
    obtain ⟨x, hx, hne⟩ := G_ne_bot hG
    exact hne (hinj x hx 0 hG.L.G.zero_mem fun l => l.elim0)
  · obtain ⟨x, hx, hxz⟩ := surj_of_independent hG χs hind z
    exact ⟨x, hx, funext hxz⟩

end BridgePlan.Torus

end
