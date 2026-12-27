import P.Bridge.Reduce.L7EditGap
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Block `Reduce`, layer `L8Sections`: 5.7–5.8, analysis on `𝕋^d`

Infrastructure for the proof that the limit torus is a circle (paper w5, Prop. `prop:circle`),
on `𝕋^d = UnitAddTorus (Fin d)` with its Haar probability `volume`:

* `dot v`, `emb c`: the characters `x ↦ v·x` and the one-parameter subgroups `s ↦ s c`;
* `secMap v c (t, x) = x + (t − v·x) c`, measure preserving `𝕋 × 𝕋^d → 𝕋^d` (`mp_secMap`): the
  sections `{v·y = t}` without choosing subtori; `secF` the mass of a set on a section;
* Fourier uniqueness (`ae_eq_zero_of_forall_integral_mul`), integrals of characters;
* uniform equidistribution of sections as `‖v‖ → ∞` (`sec_uniform`).
-/

open MeasureTheory Set Filter Topology ComplexConjugate
open scoped ENNReal

namespace BridgePlan.Circ

local notation "𝕋" => UnitAddCircle

/-- `𝕋^d`. -/
abbrev Td (d : ℕ) := UnitAddTorus (Fin d)

variable {d : ℕ}

/-! ### Characters and one-parameter subgroups -/

/-- The character `x ↦ v·x` of `𝕋^d`. -/
def dot (v : Fin d → ℤ) : ContinuousAddMonoidHom (Td d) 𝕋 where
  toFun x := ∑ i, v i • x i
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]
  continuous_toFun := by fun_prop

lemma dot_apply (v : Fin d → ℤ) (x : Td d) : dot v x = ∑ i, v i • x i := rfl

/-- The homomorphism `s ↦ s c` from `𝕋` to `𝕋^d`. -/
def emb (c : Fin d → ℤ) : ContinuousAddMonoidHom 𝕋 (Td d) where
  toFun s i := c i • s
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [smul_add]
  continuous_toFun := by fun_prop

lemma emb_apply (c : Fin d → ℤ) (s : 𝕋) (i : Fin d) : emb c s i = c i • s := rfl

/-- The integer dot product. -/
def idot (v c : Fin d → ℤ) : ℤ := ∑ i, v i * c i

lemma dot_emb (v c : Fin d → ℤ) (s : 𝕋) : dot v (emb c s) = idot v c • s := by
  simp only [dot_apply, emb_apply, idot, smul_smul, Finset.sum_smul]

lemma dot_add_vec (v w : Fin d → ℤ) (x : Td d) : dot (v + w) x = dot v x + dot w x := by
  simp [dot_apply, add_smul, Finset.sum_add_distrib]

lemma dot_smul_vec (n : ℤ) (v : Fin d → ℤ) (x : Td d) : dot (n • v) x = n • dot v x := by
  simp [dot_apply, mul_smul, Finset.smul_sum]

lemma dot_neg_vec (v : Fin d → ℤ) (x : Td d) : dot (-v) x = -dot v x := by
  simp [dot_apply, Finset.sum_neg_distrib]

lemma dot_zero_vec (x : Td d) : dot (0 : Fin d → ℤ) x = 0 := by simp [dot_apply]

/-- The section map `(t, x) ↦ x + (t − v·x) c`. -/
def secMap (v c : Fin d → ℤ) (p : 𝕋 × Td d) : Td d := p.2 + emb c (p.1 - dot v p.2)

lemma continuous_secMap (v c : Fin d → ℤ) : Continuous (secMap v c) := by
  unfold secMap
  exact continuous_snd.add ((emb c).continuous.comp (continuous_fst.sub
    ((dot v).continuous.comp continuous_snd)))

lemma measurable_secMap (v c : Fin d → ℤ) : Measurable (secMap v c) :=
  (continuous_secMap v c).measurable

lemma dot_secMap {v c : Fin d → ℤ} (hvc : idot v c = 1) (p : 𝕋 × Td d) :
    dot v (secMap v c p) = p.1 := by
  simp [secMap, map_add, map_sub, dot_emb, hvc]

/-! ### The section map is measure preserving -/

instance : IsProbabilityMeasure (volume : Measure (Td d)) := by infer_instance

lemma lintegral_secMap (v c : Fin d → ℤ) (φ : Td d → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ t : 𝕋, ∫⁻ x : Td d, φ (secMap v c (t, x)) = ∫⁻ x, φ x := by
  have hm : Measurable (Function.uncurry fun (t : 𝕋) (x : Td d) => φ (secMap v c (t, x))) :=
    hφ.comp (measurable_secMap v c)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h1 : ∀ x : Td d, ∫⁻ t : 𝕋, φ (secMap v c (t, x)) = ∫⁻ s : 𝕋, φ (x + emb c s) := fun x =>
    lintegral_sub_right_eq_self (fun s => φ (x + emb c s)) (dot v x)
  simp_rw [h1]
  have hm2 : Measurable (Function.uncurry fun (x : Td d) (s : 𝕋) => φ (x + emb c s)) :=
    hφ.comp (measurable_fst.add ((emb c).continuous.measurable.comp measurable_snd))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  simp_rw [lintegral_add_right_eq_self (μ := (volume : Measure (Td d))) φ]
  simp

lemma mp_secMap (v c : Fin d → ℤ) :
    MeasurePreserving (secMap v c) (volume : Measure (𝕋 × Td d)) volume := by
  refine ⟨measurable_secMap v c, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_secMap v c) hS, Measure.volume_eq_prod,
    Measure.prod_apply ((measurable_secMap v c) hS)]
  have := lintegral_secMap v c (S.indicator 1) (measurable_one.indicator hS)
  simp only [lintegral_indicator_one hS] at this
  rw [← this]
  congr 1; funext t
  rw [← lintegral_indicator_one (measurable_prodMk_left ((measurable_secMap v c) hS))]
  rfl

/-- The mass of `S` on the section `{v·y = t}`. -/
noncomputable def secF (v c : Fin d → ℤ) (S : Set (Td d)) (t : 𝕋) : ℝ :=
  (volume {x : Td d | secMap v c (t, x) ∈ S}).toReal

lemma measurable_secF (v c : Fin d → ℤ) {S : Set (Td d)} (hS : MeasurableSet S) :
    Measurable (secF v c S) := by
  have := measurable_measure_prodMk_left (ν := (volume : Measure (Td d)))
    ((measurable_secMap v c) hS)
  exact ENNReal.measurable_toReal.comp this

lemma secF_nonneg (v c : Fin d → ℤ) (S : Set (Td d)) (t : 𝕋) : 0 ≤ secF v c S t :=
  ENNReal.toReal_nonneg

lemma secF_le_one (v c : Fin d → ℤ) (S : Set (Td d)) (t : 𝕋) : secF v c S t ≤ 1 := by
  unfold secF
  have : volume {x : Td d | secMap v c (t, x) ∈ S} ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

lemma integral_secF (v c : Fin d → ℤ) {S : Set (Td d)} (hS : MeasurableSet S) :
    ∫ t, secF v c S t = (volume S).toReal := by
  unfold secF
  have hmeas := measurable_measure_prodMk_left (ν := (volume : Measure (Td d)))
    ((measurable_secMap v c) hS)
  rw [integral_toReal (f := fun t => volume {x : Td d | secMap v c (t, x) ∈ S})
    (hmeas.aemeasurable : AEMeasurable (fun t => volume {x : Td d | secMap v c (t, x) ∈ S}) _)
    (Eventually.of_forall fun _ => measure_lt_top _ _)]
  congr 1
  rw [← (mp_secMap v c).measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply ((measurable_secMap v c) hS)]
  rfl

/-- Integrals against the section map. -/
lemma integral_secMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v c : Fin d → ℤ)
    {φ : Td d → E} (hφ : Integrable φ) :
    ∫ t : 𝕋, ∫ x : Td d, φ (secMap v c (t, x)) = ∫ x, φ x := by
  have hmp := mp_secMap v c
  have hint : Integrable (fun p => φ (secMap v c p)) (volume : Measure (𝕋 × Td d)) :=
    (hmp.integrable_comp hφ.aestronglyMeasurable).2 hφ
  have h2 : ∫ p, φ (secMap v c p) ∂(volume : Measure (𝕋 × Td d)) = ∫ x, φ x := by
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hφ.aestronglyMeasurable), hmp.map_eq]
  rw [Measure.volume_eq_prod] at hint h2
  rw [← h2, integral_prod _ hint]


/-! ### Fourier uniqueness -/

section Unique

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

lemma integral_mul_cont_eq_zero {B : Set C(X, ℂ)}
    (hB : (Submodule.span ℂ B).topologicalClosure = ⊤) [CompactSpace X]
    {φ : X → ℂ} (hφ : Integrable φ ν) (h : ∀ b ∈ B, ∫ x, φ x * b x ∂ν = 0) (g : C(X, ℂ)) :
    ∫ x, φ x * g x ∂ν = 0 := by
  have hint : ∀ a : C(X, ℂ), Integrable (fun x => φ x * a x) ν := fun a =>
    hφ.mul_bdd a.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => a.norm_coe_le_norm x)
  have hspan : ∀ a ∈ Submodule.span ℂ B, ∫ x, φ x * a x ∂ν = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [FunLike.coe_add, Pi.add_apply, mul_add]
      rw [integral_add (hint x) (hint y), hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
      rw [integral_const_mul, hx, mul_zero]
  have hg : g ∈ closure (Submodule.span ℂ B : Set C(X, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, hB]; trivial
  apply eq_of_forall_dist_le
  intro ε hε
  set C := ∫ x, ‖φ x‖ ∂ν
  have hC : 0 ≤ C := integral_nonneg fun x => norm_nonneg _
  obtain ⟨a, ha, hga⟩ := Metric.mem_closure_iff.1 hg (ε / (C + 1)) (by positivity)
  have h1 : ∫ x, φ x * g x ∂ν = ∫ x, φ x * (g - a) x ∂ν := by
    simp only [FunLike.coe_sub, Pi.sub_apply, mul_sub]
    rw [integral_sub (hint g) (hint a), hspan a ha, sub_zero]
  rw [dist_zero_right, h1]
  have hga' : ‖g - a‖ ≤ ε / (C + 1) := by rw [← dist_eq_norm]; exact hga.le
  calc ‖∫ x, φ x * (g - a) x ∂ν‖ ≤ ∫ x, ‖φ x‖ * ‖g - a‖ ∂ν :=
        norm_integral_le_of_norm_le (hφ.norm.mul_const _) (Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((g - a).norm_coe_le_norm x) (norm_nonneg _))
    _ = C * ‖g - a‖ := integral_mul_const _ _
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hga' hC
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

/-- **Fourier uniqueness**: an integrable function orthogonal to a family of continuous functions
with dense span vanishes almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_mul [HasOuterApproxClosed X] {B : Set C(X, ℂ)}
    (hB : (Submodule.span ℂ B).topologicalClosure = ⊤) [CompactSpace X]
    {φ : X → ℂ} (hφ : Integrable φ ν) (h : ∀ b ∈ B, ∫ x, φ x * b x ∂ν = 0) : φ =ᵐ[ν] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hφ
  intro K hK
  let g : ℕ → C(X, ℂ) := fun k => ⟨fun x => ((hK.apprSeq k x : NNReal) : ℂ),
    by have := (hK.apprSeq k).continuous; fun_prop⟩
  have hlim : Tendsto (fun k => ∫ x, φ x * g k x ∂ν) atTop (𝓝 (∫ x in K, φ x ∂ν)) := by
    rw [← integral_indicator hK.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖)
      (fun k => (hφ.aestronglyMeasurable.mul (g k).continuous.aestronglyMeasurable)) hφ.norm
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul]
      have : ‖g k x‖ ≤ 1 := by
        simp only [g, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hK k x
      calc ‖φ x‖ * ‖g k x‖ ≤ ‖φ x‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = ‖φ x‖ := mul_one _
    · have h1 := tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hK) x
      have h2 : Tendsto (fun k => g k x) atTop
          (𝓝 (((K.indicator (fun _ => (1 : NNReal)) x : NNReal) : ℂ))) :=
        ((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp h1
      have h3 := h2.const_mul (φ x)
      convert h3 using 2
      by_cases hx : x ∈ K <;> simp [hx]
  have : ∀ k, ∫ x, φ x * g k x ∂ν = 0 := fun k => integral_mul_cont_eq_zero hB hφ h (g k)
  simp only [this] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

end Unique

/-! ### Integrals of characters -/

open BridgePlan.Torus.G10 (ex ex_add ex_zero norm_ex ex_injective continuous_ex)

lemma integral_ex_hom_eq_zero {X : Type*} [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd X]
    {ν : Measure X} [ν.IsAddRightInvariant] (χ : X →+ 𝕋) {s : X} (hs : χ s ≠ 0) :
    ∫ x, ex (χ x) ∂ν = 0 := by
  have h1 : ∫ x, ex (χ (x + s)) ∂ν = ∫ x, ex (χ x) ∂ν :=
    integral_add_right_eq_self (fun x => ex (χ x)) s
  simp only [map_add, ex_add] at h1
  rw [integral_mul_const] at h1
  have hne : ex (χ s) ≠ 1 := fun h => hs (ex_injective (by rw [h, ex_zero]))
  have : (ex (χ s) - 1) * ∫ x, ex (χ x) ∂ν = 0 := by
    rw [sub_mul, one_mul, mul_comm, h1, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

lemma coe_zsmul (n : ℤ) (x : ℝ) : n • (x : 𝕋) = ((n * x : ℝ) : 𝕋) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

lemma half_ne_zero : ((1 / 2 : ℝ) : 𝕋) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hn
  have h1 : (0 : ℝ) < n := by rw [hn]; norm_num
  have h2 : (n : ℝ) < 1 := by rw [hn]; norm_num
  have h3 : (0 : ℤ) < n := by exact_mod_cast h1
  have h4 : n < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- A nonzero integer vector gives a nontrivial character. -/
lemma exists_dot_ne {v : Fin d → ℤ} (hv : v ≠ 0) : ∃ x : Td d, dot v x = ((1 / 2 : ℝ) : 𝕋) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  refine ⟨Pi.single i ((1 / (2 * v i) : ℝ) : 𝕋), ?_⟩
  rw [dot_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp only [Pi.single_eq_same, coe_zsmul]
  congr 1
  have : (v i : ℝ) ≠ 0 := by exact_mod_cast hi
  field_simp

lemma integral_ex_dot (v : Fin d → ℤ) :
    ∫ x : Td d, ex (dot v x) = if v = 0 then 1 else 0 := by
  split_ifs with hv
  · subst hv; simp [dot_zero_vec, ex_zero]
  · obtain ⟨x, hx⟩ := exists_dot_ne hv
    exact integral_ex_hom_eq_zero (dot v).toAddMonoidHom (s := x)
      (by change dot v x ≠ 0; rw [hx]; exact half_ne_zero)

lemma integral_ex_zsmul {n : ℤ} (hn : n ≠ 0) : ∫ t : 𝕋, ex (n • t) = 0 := by
  refine integral_ex_hom_eq_zero (zsmulAddGroupHom n) (s := ((1 / (2 * n) : ℝ) : 𝕋)) ?_
  change n • (((1 / (2 * n) : ℝ)) : 𝕋) ≠ 0
  rw [coe_zsmul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [show (n : ℝ) * (1 / (2 * n)) = 1 / 2 by field_simp]
  exact half_ne_zero

lemma mFourier_eq_ex (k : Fin d → ℤ) (x : Td d) : UnitAddTorus.mFourier k x = ex (dot k x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply, dot_apply, ex]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [AddCircle.toCircle_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, AddCircle.toCircle_add,
      Circle.coe_mul, ih]

/-! ### Primitive vectors and linear algebra -/

/-- `v` is primitive: `v·c = 1` for some integer vector `c`. -/
def Prim (v : Fin d → ℤ) : Prop := ∃ c : Fin d → ℤ, idot v c = 1

lemma idot_smul (m : ℤ) (v c : Fin d → ℤ) : idot (m • v) c = m * idot v c := by
  simp [idot, Finset.mul_sum, mul_assoc]

lemma idot_neg (v c : Fin d → ℤ) : idot (-v) c = -idot v c := by
  simp [idot, Finset.sum_neg_distrib]

lemma Prim.ne_zero {v : Fin d → ℤ} (h : Prim v) : v ≠ 0 := by
  rintro rfl; obtain ⟨c, hc⟩ := h; simp [idot] at hc

lemma Prim.neg {v : Fin d → ℤ} (h : Prim v) : Prim (-v) := by
  obtain ⟨c, hc⟩ := h; exact ⟨-c, by simp [idot] at hc ⊢; exact hc⟩

/-- Every nonzero integer vector is a nonzero multiple of a primitive one. -/
lemma exists_prim {k : Fin d → ℤ} (hk : k ≠ 0) : ∃ n : ℤ, n ≠ 0 ∧ ∃ v, Prim v ∧ k = n • v := by
  set I : Ideal ℤ := Ideal.span (Set.range k)
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal I
  have hgI : g ∈ I := by rw [hg]; exact Submodule.mem_span_singleton_self g
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hgI
  have hdiv : ∀ i, g ∣ k i := fun i => by
    have : k i ∈ I := Ideal.subset_span ⟨i, rfl⟩
    rw [hg] at this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨a, by rw [← ha, smul_eq_mul, mul_comm]⟩
  choose v hv using hdiv
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hk (funext fun i => by rw [hv i, zero_mul]; rfl)
  refine ⟨g, hg0, v, ⟨c, ?_⟩, funext fun i => by simp [hv i]⟩
  have h1 : g * idot v c = g := by
    calc g * idot v c = ∑ i, c i • k i := by
          simp only [idot, Finset.mul_sum, smul_eq_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [hv i]; ring
      _ = g := hc
  have := mul_left_cancel₀ hg0 (h1.trans (mul_one g).symm)
  exact this

/-- Real linear independence of two integer vectors. -/
def Indep (a b : Fin d → ℤ) : Prop :=
  ∀ r s : ℝ, (∀ i, r * a i + s * b i = 0) → r = 0 ∧ s = 0

lemma indep_of {a b : Fin d → ℤ} (ha : Prim a) (hb : ∀ m : ℤ, b ≠ m • a) : Indep a b := by
  intro r s h
  obtain ⟨c, hc⟩ := ha
  by_cases hs : s = 0
  · subst hs
    refine ⟨?_, rfl⟩
    by_contra hr
    apply Prim.ne_zero ⟨c, hc⟩
    exact funext fun i => by
      have := h i; simp only [zero_mul, add_zero] at this
      exact_mod_cast (mul_eq_zero.1 this).resolve_left hr
  · exfalso
    set lam : ℝ := -r / s
    have hb' : ∀ i, (b i : ℝ) = lam * a i := fun i => by
      have := h i; simp only [lam]; field_simp; linarith
    have hlam : lam = (idot b c : ℝ) := by
      have : (idot b c : ℝ) = lam * idot a c := by
        simp only [idot, Int.cast_sum, Int.cast_mul, hb', Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hc]; simp
    apply hb (idot b c)
    funext i
    have := hb' i; rw [hlam] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast this

lemma prim_indep {a b : Fin d → ℤ} (ha : Prim a) (hb : Prim b) (h1 : b ≠ a) (h2 : b ≠ -a) :
    Indep a b := by
  refine indep_of ha fun m hm => ?_
  obtain ⟨c, hc⟩ := hb
  rw [hm, idot_smul] at hc
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hc with h | h
  · exact h1 (by rw [hm, h, one_smul])
  · exact h2 (by rw [hm, h, neg_one_smul])

/-- Lagrange's identity. -/
lemma lagrange (a b : Fin d → ℝ) :
    (∑ i, a i ^ 2) * (∑ i, b i ^ 2) - (∑ i, a i * b i) ^ 2 =
      (∑ i, ∑ j, (a i * b j - a j * b i) ^ 2) / 2 := by
  have e1 : ∑ i, ∑ j, (a i * b j - a j * b i) ^ 2 =
      ∑ i, ∑ j, (a i ^ 2 * b j ^ 2 + a j ^ 2 * b i ^ 2 - 2 * ((a i * b i) * (a j * b j))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

/-- Two independent integer vectors: the map `x ↦ (a·x, b·x)` from `ℝ^d` is onto `ℝ²`. -/
lemma exists_real_sol {a b : Fin d → ℤ} (h : Indep a b) (s₁ s₂ : ℝ) :
    ∃ x : Fin d → ℝ, ∑ i, (a i : ℝ) * x i = s₁ ∧ ∑ i, (b i : ℝ) * x i = s₂ := by
  set A := ∑ i, (a i : ℝ) ^ 2
  set B := ∑ i, (a i : ℝ) * b i
  set C := ∑ i, (b i : ℝ) ^ 2
  have hD : A * C - B ^ 2 ≠ 0 := by
    rw [lagrange]
    intro h0
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ j, ((a i : ℝ) * b j - a j * b i) ^ 2 :=
      fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have h0' : ∑ i, ∑ j, ((a i : ℝ) * b j - a j * b i) ^ 2 = 0 := by linarith
    have hall : ∀ i j, (a i : ℝ) * b j = a j * b i := by
      intro i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0' i (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg
        ((a i : ℝ) * b j - a j * b i)).1 h1 j (Finset.mem_univ _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      linarith
    by_cases ha : ∀ i, (a i : ℝ) = 0
    · have := h 1 0 (fun i => by simp [ha i]); norm_num at this
    · push Not at ha
      obtain ⟨i₀, hi₀⟩ := ha
      have := h (b i₀) (-(a i₀)) (fun j => by have := hall i₀ j; linarith)
      exact hi₀ (by linarith [this.2])
  refine ⟨fun i => ((s₁ * C - s₂ * B) / (A * C - B ^ 2)) * a i +
    ((s₂ * A - s₁ * B) / (A * C - B ^ 2)) * b i, ?_, ?_⟩
  · have : ∑ i, (a i : ℝ) * (((s₁ * C - s₂ * B) / (A * C - B ^ 2)) * a i +
        ((s₂ * A - s₁ * B) / (A * C - B ^ 2)) * b i) =
        ((s₁ * C - s₂ * B) / (A * C - B ^ 2)) * A + ((s₂ * A - s₁ * B) / (A * C - B ^ 2)) * B := by
      simp only [A, B, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring
  · have : ∑ i, (b i : ℝ) * (((s₁ * C - s₂ * B) / (A * C - B ^ 2)) * a i +
        ((s₂ * A - s₁ * B) / (A * C - B ^ 2)) * b i) =
        ((s₁ * C - s₂ * B) / (A * C - B ^ 2)) * B + ((s₂ * A - s₁ * B) / (A * C - B ^ 2)) * C := by
      simp only [B, C, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring

lemma dot_coe (v : Fin d → ℤ) (x : Fin d → ℝ) :
    dot v (fun i => (x i : 𝕋)) = ((∑ i, (v i : ℝ) * x i : ℝ) : 𝕋) := by
  simp only [dot_apply, coe_zsmul]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, AddCircle.coe_add]

/-- For independent `a, b` and `s₁, s₂ ∈ 𝕋` there is `h ∈ 𝕋^d` with `a·h = s₁`, `b·h = s₂`. -/
lemma exists_torus_sol {a b : Fin d → ℤ} (h : Indep a b) (s₁ s₂ : 𝕋) :
    ∃ x : Td d, dot a x = s₁ ∧ dot b x = s₂ := by
  obtain ⟨t₁, rfl⟩ := QuotientAddGroup.mk_surjective s₁
  obtain ⟨t₂, rfl⟩ := QuotientAddGroup.mk_surjective s₂
  obtain ⟨x, hx1, hx2⟩ := exists_real_sol h t₁ t₂
  exact ⟨fun i => (x i : 𝕋), by rw [dot_coe, hx1], by rw [dot_coe, hx2]⟩

/-! ### Uniform equidistribution of sections -/

lemma dot_sub_vec (v w : Fin d → ℤ) (x : Td d) : dot (v - w) x = dot v x - dot w x := by
  rw [sub_eq_add_neg, dot_add_vec, dot_neg_vec, sub_eq_add_neg]

lemma dot_secMap_gen (v c k : Fin d → ℤ) (t : 𝕋) (x : Td d) :
    dot k (secMap v c (t, x)) = dot (k - idot k c • v) x + idot k c • t := by
  simp only [secMap, map_add, map_sub, dot_emb, dot_sub_vec, dot_smul_vec]
  abel

lemma continuous_secMap_t (v c : Fin d → ℤ) (t : 𝕋) : Continuous fun x : Td d => secMap v c (t, x) :=
  (continuous_secMap v c).comp (Continuous.prodMk_right t)

lemma cint {E : Type*} [NormedAddCommGroup E] (f : C(Td d, E)) : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_ex_dot_secMap {v c k : Fin d → ℤ} (hkv : k - idot k c • v ≠ 0) (t : 𝕋) :
    ∫ x : Td d, ex (dot k (secMap v c (t, x))) = 0 := by
  simp only [dot_secMap_gen, ex_add]
  rw [integral_mul_const, integral_ex_dot, ite_eq_right_iff.2 (fun h => absurd h hkv), zero_mul]

lemma norm_integral_le_sup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Td d → E)
    {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : ‖∫ x, f x‖ ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (Td d)))
    (Eventually.of_forall h)
  simpa using this

/-- **Uniform equidistribution of sections**: for continuous `ψ` and `ε > 0`, all sections
`{v·y = t}` of a primitive `v` with a large coordinate have `ψ`-averages within `ε` of `∫ ψ`. -/
theorem sec_uniform (ψ : C(Td d, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ v c : Fin d → ℤ, idot v c = 1 → (∃ i, (R : ℤ) < |v i|) → ∀ t : 𝕋,
      |(∫ x, ψ (secMap v c (t, x))) - ∫ x, ψ x| ≤ ε := by
  set ψc : C(Td d, ℂ) := ⟨fun x => (ψ x : ℂ), by fun_prop⟩
  have hmem : ψc ∈ closure ((Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin d)))) :
      Set C(UnitAddTorus (Fin d), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  obtain ⟨P, hP, hψP⟩ := Metric.mem_closure_iff.1 hmem (ε / 2) (half_pos hε)
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hP
  set R := a.support.sup (fun k => Finset.univ.sup (fun i => (k i).natAbs))
  refine ⟨R, fun v c hvc hv t => ?_⟩
  have hkR : ∀ k ∈ a.support, ∀ i, (k i).natAbs ≤ R := fun k hk i =>
    (Finset.le_sup (f := fun i => (k i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun k : Fin d → ℤ => Finset.univ.sup (fun i => (k i).natAbs)) hk)
  set P := a.sum fun k z => z • UnitAddTorus.mFourier k
  have hPapp : ∀ y, P y = ∑ k ∈ a.support, a k * ex (dot k y) := fun y => by
    simp only [P, Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, mFourier_eq_ex]
  have hPsec : ∫ x, P (secMap v c (t, x)) = ∫ x, P x := by
    simp only [hPapp]
    rw [integral_finsetSum _ fun k _ => (by
        exact ((continuous_ex.comp ((dot k).continuous.comp (continuous_secMap_t v c t))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _),
      integral_finsetSum _ fun k _ => (by
        exact ((continuous_ex.comp (dot k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_const_mul, integral_const_mul]
    congr 1
    by_cases hk0 : k = 0
    · subst hk0; simp [dot_zero_vec]
    · rw [integral_ex_dot]; simp only [hk0, ite_false]
      apply integral_ex_dot_secMap
      intro h0
      have hkm : k = idot k c • v := sub_eq_zero.1 h0
      obtain ⟨i, hi⟩ := hv
      have hm : idot k c ≠ 0 := by
        intro hm; rw [hm, zero_smul] at hkm; exact hk0 hkm
      have h1 : |k i| = |idot k c| * |v i| := by
        rw [congrFun hkm i, Pi.smul_apply, smul_eq_mul, abs_mul]
      have h2 : (1 : ℤ) ≤ |idot k c| := Int.one_le_abs hm
      have h3 : |k i| ≤ R := by
        have := hkR k hk i; rw [Int.abs_eq_natAbs]; exact_mod_cast this
      nlinarith [abs_nonneg (v i)]
  -- the estimate
  have hψc : ∀ y, (ψ y : ℂ) = ψc y := fun y => rfl
  have hdist : ∀ y, ‖ψc y - P y‖ ≤ ε / 2 := fun y => by
    have := (ψc - P).norm_coe_le_norm y
    rw [← dist_eq_norm] at this
    exact le_trans (by simpa using this) hψP.le
  set ψs : C(Td d, ℂ) := ψc.comp ⟨_, continuous_secMap_t v c t⟩
  set Ps : C(Td d, ℂ) := P.comp ⟨_, continuous_secMap_t v c t⟩
  have key : (((∫ x, ψ (secMap v c (t, x))) - ∫ x, ψ x : ℝ) : ℂ) =
      (∫ x, (ψs x - Ps x)) - ∫ x, (ψc x - P x) := by
    rw [integral_sub (cint ψs) (cint Ps), integral_sub (cint ψc) (cint P)]
    have h1 : ∫ x, Ps x = ∫ x, P x := hPsec
    rw [h1]
    push_cast
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    simp only [ψs, ψc, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    ring
  have := congrArg norm key
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  rw [this]
  calc ‖(∫ x, (ψs x - Ps x)) - ∫ x, (ψc x - P x)‖
      ≤ ‖∫ x, (ψs x - Ps x)‖ + ‖∫ x, (ψc x - P x)‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (norm_integral_le_sup _ fun x => hdist _)
        (norm_integral_le_sup _ fun x => hdist _)
    _ = ε := by ring

/-! ### Continuous approximations of indicators -/

lemma exists_cont_above {K : Set (Td d)} (hK : IsClosed K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : C(Td d, ℝ), (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧ (∀ x ∈ K, ψ x = 1) ∧
      ∫ x, ψ x ≤ (volume K).toReal + ε := by
  have hlim := HasOuterApproxClosed.tendsto_lintegral_apprSeq hK (volume : Measure (Td d))
  have hlt : volume K < volume K + ENNReal.ofReal ε := by
    apply ENNReal.lt_add_right (measure_ne_top _ _); simpa using hε
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  refine ⟨⟨fun x => ((hK.apprSeq k x : NNReal) : ℝ),
    NNReal.continuous_coe.comp (hK.apprSeq k).continuous⟩, fun x => NNReal.coe_nonneg _,
    fun x => by simpa using HasOuterApproxClosed.apprSeq_apply_le_one hK k x,
    fun x hx => by simp [HasOuterApproxClosed.apprSeq_apply_eq_one hK k hx], ?_⟩
  have h1 : ∫ x, ((hK.apprSeq k x : NNReal) : ℝ) =
      (∫⁻ x, ((hK.apprSeq k x : NNReal) : ℝ≥0∞)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => NNReal.coe_nonneg _)
      (NNReal.continuous_coe.comp (hK.apprSeq k).continuous).aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun x => by simp
  change ∫ x, ((hK.apprSeq k x : NNReal) : ℝ) ≤ _
  rw [h1]
  calc (∫⁻ x, ((hK.apprSeq k x : NNReal) : ℝ≥0∞)).toReal
      ≤ (volume K + ENNReal.ofReal ε).toReal := ENNReal.toReal_mono (by finiteness) hk.le
    _ = (volume K).toReal + ε := by
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le]

lemma exists_cont_below {U : Set (Td d)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : C(Td d, ℝ), (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧ (∀ x ∉ U, ψ x = 0) ∧
      (volume U).toReal - ε ≤ ∫ x, ψ x := by
  obtain ⟨φ, h0, h1, hK, hint⟩ := exists_cont_above hU.isClosed_compl hε
  refine ⟨1 - φ, fun x => by simp [h1 x], fun x => by simp [h0 x],
    fun x hx => by simp [hK x hx], ?_⟩
  have hc : (volume U).toReal + (volume Uᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl hU.measurableSet, measure_univ, ENNReal.toReal_one]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_one, Pi.one_apply]
  rw [integral_sub (integrable_const _) (cint φ), integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  linarith

lemma secF_eq_integral (v c : Fin d → ℤ) {S : Set (Td d)} (hS : MeasurableSet S) (t : 𝕋) :
    secF v c S t = ∫ x, S.indicator (1 : Td d → ℝ) (secMap v c (t, x)) := by
  have hm : MeasurableSet {x : Td d | secMap v c (t, x) ∈ S} :=
    (continuous_secMap_t v c t).measurable hS
  rw [secF]
  have h := integral_indicator_one (μ := (volume : Measure (Td d))) hm
  rw [Measure.real] at h
  rw [← h]; rfl

lemma secF_ge_integral (v c : Fin d → ℤ) {S : Set (Td d)} (hS : MeasurableSet S) (t : 𝕋)
    (ψ : C(Td d, ℝ)) (h1 : ∀ x, ψ x ≤ 1) (h0 : ∀ x ∉ S, ψ x ≤ 0) :
    ∫ x, ψ (secMap v c (t, x)) ≤ secF v c S t := by
  rw [secF_eq_integral v c hS]
  refine integral_mono (cint (ψ.comp ⟨_, continuous_secMap_t v c t⟩)) ?_ fun x => ?_
  · refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun x => ?_)
    · exact (measurable_one.indicator hS).comp (continuous_secMap_t v c t).measurable
        |>.aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      by_cases hx : secMap v c (t, x) ∈ S <;> simp [hx]
  · by_cases hx : secMap v c (t, x) ∈ S
    · simp [hx, h1]
    · simp [hx, h0 _ hx]

lemma secF_le_integral (v c : Fin d → ℤ) {S : Set (Td d)} (hS : MeasurableSet S) (t : 𝕋)
    (ψ : C(Td d, ℝ)) (h0 : ∀ x, 0 ≤ ψ x) (h1 : ∀ x ∈ S, 1 ≤ ψ x) :
    secF v c S t ≤ ∫ x, ψ (secMap v c (t, x)) := by
  rw [secF_eq_integral v c hS]
  refine integral_mono ?_ (cint (ψ.comp ⟨_, continuous_secMap_t v c t⟩)) fun x => ?_
  · refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun x => ?_)
    · exact (measurable_one.indicator hS).comp (continuous_secMap_t v c t).measurable
        |>.aestronglyMeasurable
    · simp only [Real.norm_eq_abs]
      by_cases hx : secMap v c (t, x) ∈ S <;> simp [hx]
  · by_cases hx : secMap v c (t, x) ∈ S
    · simp [hx, h1 _ hx]
    · simp [hx, h0]

/-- Sections of an open set have at least its mass, up to `ε`, once `‖v‖` is large. -/
lemma secF_ge {O : Set (Td d)} (hO : IsOpen O) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ v c : Fin d → ℤ, idot v c = 1 → (∃ i, (R : ℤ) < |v i|) → ∀ t,
      (volume O).toReal - ε ≤ secF v c O t := by
  obtain ⟨ψ, h0, h1, hU, hint⟩ := exists_cont_below hO (half_pos hε)
  obtain ⟨R, hR⟩ := sec_uniform ψ (half_pos hε)
  refine ⟨R, fun v c hvc hv t => ?_⟩
  have := secF_ge_integral v c hO.measurableSet t ψ h1 fun x hx => (hU x hx).le
  have h2 := abs_le.1 (hR v c hvc hv t)
  linarith [h2.1]

/-- Sections of a closed set have at most its mass, up to `ε`, once `‖v‖` is large. -/
lemma secF_le {K : Set (Td d)} (hK : IsClosed K) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ v c : Fin d → ℤ, idot v c = 1 → (∃ i, (R : ℤ) < |v i|) → ∀ t,
      secF v c K t ≤ (volume K).toReal + ε := by
  obtain ⟨ψ, h0, h1, hK1, hint⟩ := exists_cont_above hK (half_pos hε)
  obtain ⟨R, hR⟩ := sec_uniform ψ (half_pos hε)
  refine ⟨R, fun v c hvc hv t => ?_⟩
  have := secF_le_integral v c hK.measurableSet t ψ h0 fun x hx => (hK1 x hx).ge
  have h2 := abs_le.1 (hR v c hvc hv t)
  linarith [h2.2]

lemma secF_mono (v c : Fin d → ℤ) {S T : Set (Td d)} (hST : S ⊆ T) (t : 𝕋) :
    secF v c S t ≤ secF v c T t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hx => hST hx)

/-- For an open set with null frontier, sections have its mass up to `ε` once `‖v‖` is large. -/
lemma secF_near {O : Set (Td d)} (hO : IsOpen O) (hfr : volume (closure O) = volume O) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R : ℕ, ∀ v c : Fin d → ℤ, idot v c = 1 → (∃ i, (R : ℤ) < |v i|) → ∀ t,
      |secF v c O t - (volume O).toReal| ≤ ε := by
  obtain ⟨R₁, h₁⟩ := secF_ge hO hε
  obtain ⟨R₂, h₂⟩ := secF_le isClosed_closure hε
  refine ⟨max R₁ R₂, fun v c hvc hv t => abs_le.2 ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hv
    have := h₁ v c hvc ⟨i, lt_of_le_of_lt (by exact_mod_cast le_max_left R₁ R₂) hi⟩ t
    linarith
  · obtain ⟨i, hi⟩ := hv
    have := h₂ v c hvc ⟨i, lt_of_le_of_lt (by exact_mod_cast le_max_right R₁ R₂) hi⟩ t
    have hm := secF_mono v c (subset_closure (s := O)) t
    rw [hfr] at this
    linarith

/-! ### Fourier coefficients of sections -/

/-- The Fourier coefficient `1̂_S(k) = ∫ 1_S(y) e(−k·y) dy`. -/
noncomputable def coef (S : Set (Td d)) (k : Fin d → ℤ) : ℂ :=
  ∫ y, ((S.indicator (1 : Td d → ℝ) y : ℝ) : ℂ) * ex (-(dot k y))

lemma integrable_ind_mul {S : Set (Td d)} (hS : MeasurableSet S) {g : Td d → ℂ}
    (hg : Measurable g) (hb : ∀ y, ‖g y‖ ≤ 1) :
    Integrable fun y => ((S.indicator (1 : Td d → ℝ) y : ℝ) : ℂ) * g y := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun y => ?_)
  · exact ((Complex.measurable_ofReal.comp (measurable_one.indicator hS)).mul hg).aestronglyMeasurable
  · rw [norm_mul]
    have : ‖((S.indicator (1 : Td d → ℝ) y : ℝ) : ℂ)‖ ≤ 1 := by
      by_cases hy : y ∈ S <;> simp [hy]
    calc _ ≤ 1 * 1 := mul_le_mul this (hb y) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- The Fourier coefficients of a section function are those of the set on the line `ℤ v`. -/
lemma secF_coef {v c : Fin d → ℤ} (hvc : idot v c = 1) {S : Set (Td d)} (hS : MeasurableSet S)
    (n : ℤ) : ∫ t, (secF v c S t : ℂ) * ex (-(n • t)) = coef S (n • v) := by
  unfold coef
  have hm : Measurable fun y : Td d => ex (-(dot (n • v) y)) :=
    (continuous_ex.comp (continuous_neg.comp (dot (n • v)).continuous)).measurable
  rw [← integral_secMap v c (integrable_ind_mul hS hm fun y => by rw [norm_ex])]
  congr 1; funext t
  have h1 : ∀ x, dot (n • v) (secMap v c (t, x)) = n • t := fun x => by
    rw [dot_smul_vec, dot_secMap hvc]
  simp only [h1]
  rw [integral_mul_const, secF_eq_integral v c hS, integral_complex_ofReal]

lemma ex_neg_zsmul (n : ℤ) (t : 𝕋) : ex (-(n • t)) = ex ((-n) • t) := by rw [neg_zsmul]

/-- A line carrying a nonzero coefficient gives a non-constant section function. -/
lemma secF_not_ae_const {v c : Fin d → ℤ} (hvc : idot v c = 1) {S : Set (Td d)}
    (hS : MeasurableSet S) {n : ℤ} (hn : n ≠ 0) (h : coef S (n • v) ≠ 0) (ρ : ℝ) :
    ¬ (secF v c S =ᵐ[volume] fun _ => ρ) := by
  intro hae
  apply h
  rw [← secF_coef hvc hS n]
  have : (fun t => (secF v c S t : ℂ) * ex (-(n • t))) =ᵐ[volume] fun t => (ρ : ℂ) * ex ((-n) • t) :=
    hae.mono fun t ht => by simp only [ht, ex_neg_zsmul]
  rw [integral_congr_ae this, integral_const_mul, integral_ex_zsmul (neg_ne_zero.2 hn), mul_zero]

/-- An infinite set of integer vectors has members with arbitrarily large coordinates. -/
lemma exists_large_of_infinite {S : Set (Fin d → ℤ)} (hS : S.Infinite) (R : ℕ) :
    ∃ v ∈ S, ∃ i, (R : ℤ) < |v i| := by
  by_contra h
  push Not at h
  apply hS
  refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-(R : ℤ)) R)
    fun _ => Set.finite_Icc _ _) fun v hv => ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact fun i => abs_le.1 (h v hv i)

end BridgePlan.Circ
