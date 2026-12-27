import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# S45/AlgBranchCore — holomorphic branches of finitely many algebraic functions (library)

`σ` a finite type, `A = ℂ[X_σ]`, `K` its fraction field, `L / K` algebraic, `f₁, …, f_k ∈ L`, `U ⊆ ℂ^σ`
nonempty open. `AlgBranch.branches`: there are a nonempty open `V ⊆ U` and `F_i` holomorphic on `V` such that a
polynomial relation holds between the coordinates and the `f_i` in `L` iff it holds at every point of `V`.

Proof. A primitive element `θ` of `K(f)`, scaled to be integral over `A`; `f_i = b_i / d` with `b_i ∈ B = A[θ]`,
`d ∈ A` nonzero. At a point `p ∈ U` where a nonzero multiple `a ∈ A` of `m'(θ)` in `B` does not vanish, every root of
`m_p` is simple (`m` the minimal polynomial), so the implicit function theorem gives a holomorphic root `Θ`; each
`(q, Θ(q))` is a ring homomorphism `B[1/d] → ℂ` over evaluation at `q`. A nonzero element `c` of `B[1/d]`
divides a nonzero `a ∈ A`, and `a` cannot vanish on an open set; so no connectedness of `V` is needed.
-/

open MvPolynomial Topology

noncomputable section

namespace Circle

namespace S45

namespace AlgBranch

variable {σ : Type*} [Fintype σ]

/-- a polynomial which vanishes on a nonempty open set is zero -/
theorem eq_zero_of_open {V : Set (σ → ℂ)} (hV : IsOpen V) (hne : V.Nonempty) {a : MvPolynomial σ ℂ}
    (h : ∀ q ∈ V, eval q a = 0) : a = 0 := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV p hp
  refine funext_set (fun i => Metric.ball (p i) ε) (fun i => ?_) fun x hx => ?_
  · exact infinite_of_mem_nhds (p i) (Metric.ball_mem_nhds _ hε)
  · rw [map_zero]
    refine h x (hb ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    exact fun i => hx i (Set.mem_univ i)

theorem contDiff_eval (a : MvPolynomial σ ℂ) {n : WithTop ℕ∞} :
    ContDiff ℂ n fun q : σ → ℂ => eval q a := by
  induction a using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add a b ha hb => simpa using ha.add hb
  | mul_X a i ha => simpa using ha.mul (contDiff_pi.1 contDiff_id i)

theorem contDiff_eval₂ (g : Polynomial (MvPolynomial σ ℂ)) {n : WithTop ℕ∞} :
    ContDiff ℂ n fun u : (σ → ℂ) × ℂ => g.eval₂ (eval u.1) u.2 := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact ContDiff.sum fun i _ => ((contDiff_eval _).comp contDiff_fst).mul (contDiff_snd.pow i)

theorem differentiableAt_branch (g : Polynomial (MvPolynomial σ ℂ)) (d : MvPolynomial σ ℂ)
    {Θ : (σ → ℂ) → ℂ} {q : σ → ℂ} (hΘ : DifferentiableAt ℂ Θ q) (hd : eval q d ≠ 0) :
    DifferentiableAt ℂ (fun q => g.eval₂ (eval q) (Θ q) / eval q d) q := by
  have e1 : DifferentiableAt ℂ (fun q => g.eval₂ (eval q) (Θ q)) q :=
    DifferentiableAt.comp (g := fun u : (σ → ℂ) × ℂ => g.eval₂ (eval u.1) u.2) (f := fun q => (q, Θ q)) q
      (((contDiff_eval₂ g (n := 1)).differentiable one_ne_zero) (q, Θ q))
      (differentiableAt_id.prodMk hΘ)
  have e2 : DifferentiableAt ℂ (fun q : σ → ℂ => eval q d) q :=
    ((contDiff_eval d (n := 1)).differentiable one_ne_zero) q
  simp only [div_eq_mul_inv]
  exact e1.mul ((differentiableAt_inv hd).comp q e2)

/-- a holomorphic root of `m` through a simple root at `p` -/
theorem exists_root (m : Polynomial (MvPolynomial σ ℂ)) (p : σ → ℂ) (t : ℂ)
    (h0 : m.eval₂ (eval p) t = 0) (h1 : m.derivative.eval₂ (eval p) t ≠ 0) :
    ∃ Θ : (σ → ℂ) → ℂ, ∀ᶠ q in 𝓝 p, m.eval₂ (eval q) (Θ q) = 0 ∧ DifferentiableAt ℂ Θ q := by
  have cd : ContDiffAt ℂ 1 (fun u : (σ → ℂ) × ℂ => m.eval₂ (eval u.1) u.2) (p, t) :=
    (contDiff_eval₂ m).contDiffAt
  have hd : HasDerivAt (fun s : ℂ => m.eval₂ (eval p) s) (m.derivative.eval₂ (eval p) t) t := by
    have := (m.map (eval p)).hasDerivAt t
    simpa [Polynomial.eval_map, Polynomial.derivative_map] using this
  have hc := (cd.differentiableAt one_ne_zero).hasFDerivAt.comp t (hasFDerivAt_prodMk_right p t)
  have he : fderiv ℂ (fun u : (σ → ℂ) × ℂ => m.eval₂ (eval u.1) u.2) (p, t) ∘L .inr ℂ (σ → ℂ) ℂ =
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h1) : ℂ →L[ℂ] ℂ) := by
    refine hc.unique (hd.hasFDerivAt.congr_fderiv ?_)
    ext
    simp
  have hi : (fderiv ℂ (fun u : (σ → ℂ) × ℂ => m.eval₂ (eval u.1) u.2) (p, t) ∘L
      .inr ℂ (σ → ℂ) ℂ).IsInvertible := ⟨_, he.symm⟩
  refine ⟨cd.implicitFunction one_ne_zero hi, ?_⟩
  have e1 := cd.eventually_apply_implicitFunction one_ne_zero hi
  have e2 := (cd.contDiffAt_implicitFunction one_ne_zero hi).eventually (by simp)
  filter_upwards [e1, e2] with q h1 h2
  exact ⟨by simpa [h0] using h1, h2.differentiableAt one_ne_zero⟩

variable {K L : Type*} [Field K] [Algebra (MvPolynomial σ ℂ) K] [IsFractionRing (MvPolynomial σ ℂ) K]
  [Field L] [Algebra (MvPolynomial σ ℂ) L] [Algebra K L] [IsScalarTower (MvPolynomial σ ℂ) K L]

omit [Fintype σ] in
/-- a root of the minimal polynomial at `q` is a homomorphism `A[θ] → ℂ` over evaluation at `q` -/
theorem exists_hom [Module.IsTorsionFree (MvPolynomial σ ℂ) L] {θ : L}
    (hθ : IsIntegral (MvPolynomial σ ℂ) θ) (q : σ → ℂ) (t : ℂ)
    (h : (minpoly (MvPolynomial σ ℂ) θ).eval₂ (eval q) t = 0) :
    ∃ φ : Algebra.adjoin (MvPolynomial σ ℂ) {θ} →+* ℂ, ∀ (g : Polynomial (MvPolynomial σ ℂ))
      (b : Algebra.adjoin (MvPolynomial σ ℂ) {θ}),
      (b : L) = Polynomial.aeval θ g → φ b = g.eval₂ (eval q) t := by
  refine ⟨(AdjoinRoot.lift (eval q) t h).comp (minpoly.equivAdjoin hθ).symm.toRingHom, fun g b hb => ?_⟩
  have : b = minpoly.equivAdjoin hθ (AdjoinRoot.mk _ g) := by
    apply Subtype.ext
    rw [hb]
    rw [minpoly.coe_equivAdjoin, AdjoinRoot.Minpoly.coe_toAdjoin, AdjoinRoot.liftAlgHom_mk]
    exact Polynomial.aeval_algebraMap_apply L
      (⟨θ, Algebra.self_mem_adjoin_singleton _ θ⟩ : Algebra.adjoin (MvPolynomial σ ℂ) {θ}) g
  rw [this]
  change AdjoinRoot.lift (eval q) t h ((minpoly.equivAdjoin hθ).symm (minpoly.equivAdjoin hθ _)) = _
  rw [AlgEquiv.symm_apply_apply, AdjoinRoot.lift_mk]

variable (K) in
include K in
omit [Fintype σ] in
theorem torsionFree : Module.IsTorsionFree (MvPolynomial σ ℂ) L := by
  have h : Function.Injective (algebraMap (MvPolynomial σ ℂ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial σ ℂ) K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective _ K)
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial σ ℂ) L).2 h
  infer_instance

omit [Fintype σ] in
/-- finitely many algebraic elements are `b_i / d`, `b_i ∈ A[θ]`, `θ` integral over `A` -/
theorem exists_generator [Algebra.IsAlgebraic K L] {k : ℕ} (f : Fin k → L) :
    ∃ θ : L, IsIntegral (MvPolynomial σ ℂ) θ ∧ ∃ d : MvPolynomial σ ℂ, d ≠ 0 ∧
      ∃ G : Fin k → Polynomial (MvPolynomial σ ℂ),
        ∀ i, algebraMap (MvPolynomial σ ℂ) L d * f i = Polynomial.aeval θ (G i) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial σ ℂ) K)
  have hfin : FiniteDimensional K (IntermediateField.adjoin K (Set.range f)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (IntermediateField.adjoin K (Set.range f))
  have hαi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hg : ∀ i, ∃ g : Polynomial K, f i = Polynomial.aeval (α : L) g := fun i => by
    have h1 : (⟨f i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ :
        IntermediateField.adjoin K (Set.range f)) ∈ (IntermediateField.adjoin K {α}).toSubalgebra := by
      rw [hα]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h1
    obtain ⟨g, hg⟩ := h1
    refine ⟨g, ?_⟩
    have h2 := congrArg (algebraMap (IntermediateField.adjoin K (Set.range f)) L) hg
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
    rw [← Polynomial.aeval_algebraMap_apply] at h2
    exact h2.symm
  choose g hg using hg
  have halg : IsAlgebraic (MvPolynomial σ ℂ) (α : L) :=
    (IsFractionRing.isAlgebraic_iff (MvPolynomial σ ℂ) K L).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  have hy' : algebraMap (MvPolynomial σ ℂ) K y ≠ 0 := fun h =>
    hy (IsFractionRing.injective _ K (h.trans (map_zero _).symm))
  refine ⟨y • (α : L), hint, ?_⟩
  have key : ∀ i, ∃ d : MvPolynomial σ ℂ, d ≠ 0 ∧ ∃ G : Polynomial (MvPolynomial σ ℂ),
      algebraMap (MvPolynomial σ ℂ) L d * f i = Polynomial.aeval (y • (α : L)) G := fun i => by
    obtain ⟨b, hb, hb'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial σ ℂ))
      ((g i).comp (Polynomial.C (algebraMap (MvPolynomial σ ℂ) K y)⁻¹ * Polynomial.X))
    refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial σ ℂ))
      ((g i).comp (Polynomial.C (algebraMap (MvPolynomial σ ℂ) K y)⁻¹ * Polynomial.X)), ?_⟩
    rw [← Polynomial.aeval_map_algebraMap K, hb', hg i, ← algebraMap_smul K b, map_smul,
      Polynomial.aeval_comp, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    congr 3
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← algebraMap_smul K y, Algebra.smul_def,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy', map_one, one_mul]
  choose d hd G hG using key
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ => hd i,
    fun i => Polynomial.C (∏ j ∈ Finset.univ.erase i, d j) * G i, fun i => ?_⟩
  rw [map_mul, ← hG, Polynomial.aeval_C, ← mul_assoc, ← map_mul,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

omit [Fintype σ] in
/-- the derivative of the minimal polynomial does not vanish at `θ` -/
theorem derivative_ne [Module.IsTorsionFree (MvPolynomial σ ℂ) L] {θ : L}
    (hθ : IsIntegral (MvPolynomial σ ℂ) θ) :
    Polynomial.aeval θ (minpoly (MvPolynomial σ ℂ) θ).derivative ≠ 0 := fun h => by
  have h1 := minpoly.isIntegrallyClosed_dvd hθ h
  have h2 := Polynomial.eq_zero_of_dvd_of_degree_lt h1
    (Polynomial.degree_derivative_lt (minpoly.ne_zero hθ))
  exact (minpoly.natDegree_pos hθ).ne' (Polynomial.derivative_eq_zero.1 h2)

/-- **holomorphic branches of finitely many algebraic functions** -/
theorem branches [Algebra.IsAlgebraic K L] [Algebra ℂ L] [IsScalarTower ℂ (MvPolynomial σ ℂ) L]
    {k : ℕ} (f : Fin k → L) {U : Set (σ → ℂ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∃ F : Fin k → (σ → ℂ) → ℂ,
      (∀ i, DifferentiableOn ℂ (F i) V) ∧
      ∀ P : MvPolynomial (σ ⊕ Fin k) ℂ,
        (∀ p ∈ V, eval (Sum.elim p fun i => F i p) P = 0) ↔
          aeval (Sum.elim (fun o => algebraMap (MvPolynomial σ ℂ) L (X o)) f) P = 0 := by
  have htf : Module.IsTorsionFree (MvPolynomial σ ℂ) L := torsionFree (σ := σ) (L := L) K
  have hinj : Function.Injective (algebraMap (MvPolynomial σ ℂ) L) :=
    FaithfulSMul.algebraMap_injective _ _
  obtain ⟨θ, hθ, d, hd, G, hG⟩ := exists_generator (σ := σ) (K := K) f
  set m := minpoly (MvPolynomial σ ℂ) θ with hm
  let B := Algebra.adjoin (MvPolynomial σ ℂ) {θ}
  have hBalg : ∀ b : B, b ≠ 0 → ∃ a : MvPolynomial σ ℂ, a ≠ 0 ∧ b ∣ algebraMap _ B a := fun b hb => by
    have h1 : IsAlgebraic (MvPolynomial σ ℂ) (b : L) :=
      (IsFractionRing.isAlgebraic_iff (MvPolynomial σ ℂ) K L).2 (Algebra.IsAlgebraic.isAlgebraic _)
    have h2 : IsAlgebraic (MvPolynomial σ ℂ) b :=
      (isAlgebraic_algebraMap_iff (A := L) Subtype.val_injective).1 h1
    exact h2.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hb)
  let ev : Polynomial (MvPolynomial σ ℂ) → B := fun g => ⟨Polynomial.aeval θ g,
    Polynomial.aeval_mem_adjoin_singleton _ _⟩
  obtain ⟨a, ha, w, hw⟩ := hBalg (ev m.derivative) fun h => derivative_ne hθ (congrArg Subtype.val h)
  -- the base point
  obtain ⟨p, hpU, hp⟩ : ∃ p ∈ U, eval p (a * d) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero ha hd (eq_zero_of_open hU hUne h)
  rw [map_mul] at hp
  have hC : ∀ (φ : B →+* ℂ) (q : σ → ℂ) (t : ℂ), (∀ (g : Polynomial (MvPolynomial σ ℂ)) (b : B),
      (b : L) = Polynomial.aeval θ g → φ b = g.eval₂ (eval q) t) →
      ∀ c, φ (algebraMap _ B c) = eval q c := fun φ q t h c => by
    rw [h (Polynomial.C c) _ (by simp), Polynomial.eval₂_C]
  obtain ⟨t, ht⟩ : ∃ t, m.eval₂ (eval p) t = 0 := by
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (m.map (eval p)) (by
      rw [(minpoly.monic hθ).degree_map]
      exact (Polynomial.natDegree_pos_iff_degree_pos.1 (minpoly.natDegree_pos hθ)).ne')
    exact ⟨t, by simpa [Polynomial.eval_map] using ht⟩
  have ht' : m.derivative.eval₂ (eval p) t ≠ 0 := fun h => by
    obtain ⟨φ, hφ⟩ := exists_hom hθ p t ht
    have h1 := congrArg φ hw
    rw [hC φ p t hφ, map_mul, hφ m.derivative (ev m.derivative) rfl, h, zero_mul] at h1
    exact left_ne_zero_of_mul hp h1
  obtain ⟨Θ, hΘ⟩ := exists_root m p t ht ht'
  have hdn : ∀ᶠ q in 𝓝 p, eval q d ≠ 0 :=
    ((contDiff_eval d (n := 0)).continuous.continuousAt).eventually_ne (right_ne_zero_of_mul hp)
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 ((hΘ.and hdn).and (hU.mem_nhds hpU))
  refine ⟨V, fun q hq => (hV q hq).2, hVo, ⟨p, hpV⟩,
    fun i q => (G i).eval₂ (eval q) (Θ q) / eval q d, fun i q hq => ?_, fun P => ?_⟩
  · have h1 := (hV q hq).1
    exact (differentiableAt_branch (G i) d h1.1.2 h1.2).differentiableWithinAt
  -- the localization `B[1/d]`
  let dB : B := algebraMap _ B d
  have hdB : dB ≠ 0 := fun h => hd (hinj (by simpa [dB] using congrArg Subtype.val h))
  obtain ⟨C', _, _, _⟩ : ∃ (C' : Type _) (_ : CommRing C') (_ : Algebra B C'), IsLocalization.Away dB C' :=
    ⟨Localization.Away dB, inferInstance, inferInstance, inferInstance⟩
  have hle : Submonoid.powers dB ≤ nonZeroDivisors B := powers_le_nonZeroDivisors_of_noZeroDivisors hdB
  have hCdom : IsDomain C' := IsLocalization.isDomain_of_le_nonZeroDivisors C' hle
  let ι : MvPolynomial σ ℂ →+* C' := (algebraMap B C').comp (algebraMap _ B)
  let c : Fin k → C' := fun i => IsLocalization.mk' C' (ev (G i)) ⟨dB, Submonoid.mem_powers dB⟩
  have hc : ∀ i, c i * algebraMap B C' dB = algebraMap B C' (ev (G i)) := fun i =>
    IsLocalization.mk'_spec C' (ev (G i)) ⟨dB, Submonoid.mem_powers dB⟩
  let R : C' := eval₂ (ι.comp C) (Sum.elim (fun o => ι (X o)) c) P
  -- into `L`
  have hjd : IsUnit (algebraMap B L dB) := by
    refine isUnit_iff_ne_zero.2 fun h => hdB (Subtype.val_injective h)
  let j : C' →+* L := IsLocalization.Away.lift dB hjd
  have hjB : ∀ b, j (algebraMap B C' b) = b := fun b => IsLocalization.Away.lift_eq dB hjd b
  have hjinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun x hx => ?_
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers dB) x
    have h1 := congrArg j hs
    rw [map_mul, hx, zero_mul, hjB] at h1
    have h2 : b = 0 := Subtype.val_injective h1.symm
    simp only [h2, map_zero, mul_eq_zero] at hs
    exact hs.resolve_right (IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors C' hle (hle s.2))
  have hjR : j R = aeval (Sum.elim (fun o => algebraMap (MvPolynomial σ ℂ) L (X o)) f) P := by
    rw [aeval_def, hom_eval₂]
    congr 1
    · ext z
      simp only [RingHom.comp_apply, ι, hjB]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ) L]
      rfl
    · funext o
      rcases o with o | i
      · simp only [Sum.elim_inl, ι, RingHom.comp_apply, hjB]
        rfl
      · have h1 := congrArg j (hc i)
        rw [map_mul, hjB, hjB] at h1
        have h2 : (ev (G i) : L) = (dB : L) * f i := (hG i).symm
        rw [h2, mul_comm] at h1
        exact mul_left_cancel₀ hjd.ne_zero h1
  -- into `ℂ`
  have hψ : ∀ q ∈ V, ∃ ψ : C' →+* ℂ, (∀ x, ψ (ι x) = eval q x) ∧
      ψ R = eval (Sum.elim q fun i => (G i).eval₂ (eval q) (Θ q) / eval q d) P := fun q hq => by
    obtain ⟨φ, hφ⟩ := exists_hom hθ q (Θ q) (hV q hq).1.1.1
    have hφd : φ dB = eval q d := hC φ q _ hφ d
    have hu : IsUnit (φ dB) := isUnit_iff_ne_zero.2 (hφd ▸ (hV q hq).1.2)
    have hl : ∀ b, IsLocalization.Away.lift (S := C') dB hu (algebraMap B C' b) = φ b := fun b =>
      IsLocalization.Away.lift_eq dB hu b
    have hι : ∀ x, IsLocalization.Away.lift (S := C') dB hu (ι x) = eval q x := fun x =>
      (hl _).trans (hC φ q _ hφ x)
    refine ⟨IsLocalization.Away.lift dB hu, hι, ?_⟩
    rw [hom_eval₂, ← eval₂_id]
    congr 1
    · ext z
      simp [hι]
    · funext o
      rcases o with o | i
      · simp [hι]
      · have h1 := congrArg (IsLocalization.Away.lift (S := C') dB hu) (hc i)
        rw [map_mul, hl, hl, hφ (G i) (ev (G i)) rfl, hφd] at h1
        exact (eq_div_iff (hV q hq).1.2).2 h1
  rw [← hjR, map_eq_zero_iff j hjinj]
  constructor
  · intro h
    by_contra hR
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers dB) R
    have hb : b ≠ 0 := by
      rintro rfl
      simp only [map_zero, mul_eq_zero] at hs
      exact (hs.resolve_left hR)
        |> IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors C' hle (hle s.2)
    obtain ⟨e, he, u, hu⟩ := hBalg b hb
    refine he (eq_zero_of_open hVo ⟨p, hpV⟩ fun q hq => ?_)
    obtain ⟨ψ, h1, h2⟩ := hψ q hq
    rw [← h1]
    change ψ (algebraMap B C' (algebraMap _ B e)) = 0
    rw [hu, map_mul, ← hs, map_mul, map_mul, h2, h q hq, zero_mul, zero_mul]
  · intro h q hq
    obtain ⟨ψ, -, h2⟩ := hψ q hq
    rw [← h2, h, map_zero]

end AlgBranch

end S45

end Circle
