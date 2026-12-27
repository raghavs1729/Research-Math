import P.Poly.PlaneLie
import P.Poly.LieDeriv
import P.Poly.MatrixLie
import P.Poly.UnitaryLog

/-!
# M12 Step 3: the group of two quarter reflections

For unit vectors `v, v'` spanning the plane `P` (orthonormal bases `(v, w)`, `(v', w')` with the same
projection `Pr`), `K = closure ⟨R_v, R_{v'}⟩` (`closureUV`) fixes `P^⊥` pointwise (`K_fix`) and has
`det^4 = 1` (`K_det`). `H = K ∩ {det = 1}` is a closed subgroup; its Lie algebra `lieH` lies in `su(P)` and is
invariant under conjugation by `R_v`, `R_{v'}`. If `1` is not isolated in `H`, then `lieH ≠ 0`, and
`PlaneLie.plane_generators` gives `su(P) ⊆ lieH` (`suIn_of_nonisolated`; case (I) of the plan).
-/

open Matrix Filter Topology

namespace CirclePlan.Poly

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {b : ℕ}

/-- `R_v` as a unitary -/
noncomputable def unitR (v : Fin b → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    unitary (Matrix (Fin b) (Fin b) ℂ) :=
  ⟨reflQuarter v, reflQuarter_mem_unitary v hv⟩

/-- a closed submonoid condition holds on `closureUV` once it holds on the generators -/
theorem closureUV_subset (a a' : unitary (Matrix (Fin b) (Fin b) ℂ)) (S : Submonoid (Matrix (Fin b) (Fin b) ℂ))
    (hS : IsClosed (S : Set (Matrix (Fin b) (Fin b) ℂ))) (ha : (a : Matrix (Fin b) (Fin b) ℂ) ∈ S)
    (ha' : (a' : Matrix (Fin b) (Fin b) ℂ) ∈ S) : closureUV a a' ⊆ S := by
  refine closure_minimal ?_ hS
  have : Submonoid.closure {(a : Matrix (Fin b) (Fin b) ℂ), (a' : Matrix (Fin b) (Fin b) ℂ)} ≤ S := by
    rw [Submonoid.closure_le]
    rintro x (rfl | rfl)
    · exact ha
    · exact ha'
  exact this

theorem closureUV_subset_unitary (a a' : unitary (Matrix (Fin b) (Fin b) ℂ)) :
    closureUV a a' ⊆ unitary (Matrix (Fin b) (Fin b) ℂ) :=
  closureUV_subset a a' _ Matrix.isCompact_unitary.isClosed a.2 a'.2

theorem closureUV_det (a a' : unitary (Matrix (Fin b) (Fin b) ℂ)) (m : ℕ)
    (ha : (a : Matrix (Fin b) (Fin b) ℂ).det ^ m = 1) (ha' : (a' : Matrix (Fin b) (Fin b) ℂ).det ^ m = 1) :
    ∀ g ∈ closureUV a a', g.det ^ m = 1 := by
  let S : Submonoid (Matrix (Fin b) (Fin b) ℂ) :=
    { carrier := {g | g.det ^ m = 1}
      mul_mem' := fun {x y} hx hy => by simp only [Set.mem_ofPred_eq, det_mul, mul_pow] at *; rw [hx, hy, one_mul]
      one_mem' := by simp }
  have hS : IsClosed (S : Set (Matrix (Fin b) (Fin b) ℂ)) :=
    isClosed_eq ((continuous_id.matrix_det).pow m) continuous_const
  exact closureUV_subset a a' S hS ha ha'

theorem closureUV_fix (a a' : unitary (Matrix (Fin b) (Fin b) ℂ)) (Q : Matrix (Fin b) (Fin b) ℂ)
    (ha : (a : Matrix (Fin b) (Fin b) ℂ) * Q = Q ∧ Q * a = Q)
    (ha' : (a' : Matrix (Fin b) (Fin b) ℂ) * Q = Q ∧ Q * a' = Q) :
    ∀ g ∈ closureUV a a', g * Q = Q ∧ Q * g = Q := by
  let S : Submonoid (Matrix (Fin b) (Fin b) ℂ) :=
    { carrier := {g | g * Q = Q ∧ Q * g = Q}
      mul_mem' := fun {x y} hx hy => ⟨by rw [mul_assoc, hy.1, hx.1], by rw [← mul_assoc, hx.2, hy.2]⟩
      one_mem' := ⟨one_mul Q, mul_one Q⟩ }
  have hS : IsClosed (S : Set (Matrix (Fin b) (Fin b) ℂ)) :=
    (isClosed_eq (continuous_id.mul continuous_const) continuous_const).inter
      (isClosed_eq (continuous_const.mul continuous_id) continuous_const)
  exact closureUV_subset a a' S hS ha ha'

theorem refl_fix (v w : Fin b → ℂ) (hvv : star v ⬝ᵥ v = 1) (hvw : star v ⬝ᵥ w = 0)
    (hwv : star w ⬝ᵥ v = 0) :
    reflQuarter v * (1 - prPlane v w) = 1 - prPlane v w ∧
      (1 - prPlane v w) * reflQuarter v = 1 - prPlane v w := by
  have h1 : vecMulVec v (star v) * prPlane v w = vecMulVec v (star v) := by
    simp [prPlane, mul_add, vecMulVec_mul_vecMulVec, hvv, hvw]
  have h2 : prPlane v w * vecMulVec v (star v) = vecMulVec v (star v) := by
    simp [prPlane, add_mul, vecMulVec_mul_vecMulVec, hvv, hwv]
  constructor
  · rw [reflQuarter, add_mul, one_mul, smul_mul_assoc, mul_sub, mul_one, h1, sub_self, smul_zero,
      add_zero]
  · rw [reflQuarter, mul_add, mul_one, mul_smul_comm, sub_mul, one_mul, h2, sub_self, smul_zero,
      add_zero]

section DetOne

variable (a a' : unitary (Matrix (Fin b) (Fin b) ℂ))

/-- `H = closureUV a a' ∩ {det = 1}` -/
def detOneUV : Set (Matrix (Fin b) (Fin b) ℂ) := {g | g ∈ closureUV a a' ∧ g.det = 1}

theorem isClosed_detOneUV : IsClosed (detOneUV a a') :=
  (isClosed_closureUV a a').inter (isClosed_eq continuous_id.matrix_det continuous_const)

theorem one_mem_detOneUV : (1 : Matrix (Fin b) (Fin b) ℂ) ∈ detOneUV a a' :=
  ⟨one_mem_closureUV a a', det_one⟩

theorem mul_mem_detOneUV : ∀ x ∈ detOneUV a a', ∀ y ∈ detOneUV a a', x * y ∈ detOneUV a a' :=
  fun x hx y hy => ⟨mul_mem_closureUV a a' x hx.1 y hy.1, by rw [det_mul, hx.2, hy.2, one_mul]⟩

theorem inv_mem_detOneUV : ∀ w : (Matrix (Fin b) (Fin b) ℂ)ˣ, (w : Matrix (Fin b) (Fin b) ℂ) ∈ detOneUV a a' →
    ((w⁻¹ : (Matrix (Fin b) (Fin b) ℂ)ˣ) : Matrix (Fin b) (Fin b) ℂ) ∈ detOneUV a a' := by
  intro w hw
  refine ⟨inv_mem_closureUV a a' w hw.1, ?_⟩
  have h := congrArg Matrix.det (Units.inv_mul w)
  rw [det_mul, hw.2, mul_one, det_one] at h
  exact h

theorem pow_mem_detOneUV : ∀ x ∈ detOneUV a a', ∀ n : ℕ, x ^ n ∈ detOneUV a a' := by
  intro x hx n
  induction n with
  | zero => rw [pow_zero]; exact one_mem_detOneUV a a'
  | succ n ih => rw [pow_succ]; exact mul_mem_detOneUV a a' _ ih _ hx

/-- the Lie algebra of `H` -/
noncomputable def lieDetOne : Submodule ℝ (Matrix (Fin b) (Fin b) ℂ) where
  carrier := {X | ∀ t : ℝ, NormedSpace.exp (t • X) ∈ detOneUV a a'}
  add_mem' {X Y} hX hY := add_mem_lie _ (isClosed_detOneUV a a') (one_mem_detOneUV a a')
    (mul_mem_detOneUV a a') (inv_mem_detOneUV a a') X Y hX hY
  zero_mem' t := by rw [smul_zero, NormedSpace.exp_zero]; exact one_mem_detOneUV a a'
  smul_mem' r X hX := lie_smul_mem _ X hX r

theorem lieDetOne_bracket : ∀ X ∈ lieDetOne a a', ∀ Y ∈ lieDetOne a a', X * Y - Y * X ∈ lieDetOne a a' :=
  fun X hX Y hY => lie_bracket_mem _ (isClosed_detOneUV a a') (one_mem_detOneUV a a')
    (mul_mem_detOneUV a a') (inv_mem_detOneUV a a') X Y hX hY

/-- conjugation by a unitary element of `closureUV a a'` preserves `lieDetOne` -/
theorem lieDetOne_conj {c : Matrix (Fin b) (Fin b) ℂ} (hcu : c ∈ unitary (Matrix (Fin b) (Fin b) ℂ))
    (hc : c ∈ closureUV a a') : ∀ X ∈ lieDetOne a a', c * X * star c ∈ lieDetOne a a' := by
  intro X hX t
  have hcs : star c ∈ closureUV a a' := inv_mem_closureUV a a' (unitOfUnitary c hcu) hc
  have e : NormedSpace.exp (t • (c * X * star c)) = c * NormedSpace.exp (t • X) * star c := by
    have := exp_conj (unitOfUnitary c hcu) (t • X)
    rw [show t • (c * X * star c) = c * (t • X) * star c by rw [mul_smul_comm, smul_mul_assoc]]
    exact this
  rw [e]
  refine ⟨mul_mem_closureUV a a' _ (mul_mem_closureUV a a' _ hc _ (hX t).1) _ hcs, ?_⟩
  rw [det_mul, det_mul, (hX t).2, mul_one, ← det_mul, Matrix.mem_unitaryGroup_iff.mp hcu, det_one]

theorem lieDetOne_skew (X : Matrix (Fin b) (Fin b) ℂ) (hX : X ∈ lieDetOne a a') : Xᴴ = -X := by
  have h : ∀ t : ℝ, NormedSpace.exp (t • Xᴴ) * NormedSpace.exp (t • X) = 1 := by
    intro t
    have hu := Matrix.mem_unitaryGroup_iff'.mp (closureUV_subset_unitary a a' (hX t).1)
    rwa [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial] at hu
  have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᴴ 0).mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at hd
  have hc : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Xᴴ) * NormedSpace.exp (t • X)) 0 0 := by
    simp only [h]; exact hasDerivAt_const _ _
  exact eq_neg_of_add_eq_zero_left (hd.unique hc)

theorem lieDetOne_trace (X : Matrix (Fin b) (Fin b) ℂ) (hX : X ∈ lieDetOne a a') : X.trace = 0 :=
  trace_eq_zero_of_det_exp X (lieDetOne_skew a a' X hX) fun t => (hX t).2

theorem lieDetOne_fix (Q : Matrix (Fin b) (Fin b) ℂ)
    (hfix : ∀ g ∈ closureUV a a', g * Q = Q ∧ Q * g = Q) (X : Matrix (Fin b) (Fin b) ℂ)
    (hX : X ∈ lieDetOne a a') : X * Q = 0 ∧ Q * X = 0 :=
  ⟨mul_eq_zero_of_exp_mul X Q fun t => (hfix _ (hX t).1).1,
    mul_eq_zero_of_mul_exp X Q fun t => (hfix _ (hX t).1).2⟩

/-- if `1` is not isolated in `H`, its Lie algebra is nonzero -/
theorem lieDetOne_ne_bot (g : ℕ → Matrix (Fin b) (Fin b) ℂ) (hgH : ∀ n, g n ∈ detOneUV a a')
    (hg1 : Tendsto g atTop (𝓝 1)) (hgne : ∀ n, g n ≠ 1) :
    ∃ X ∈ lieDetOne a a', X ≠ 0 := by
  obtain ⟨X, hX0, hX⟩ := exists_oneParameter (detOneUV a a') (isClosed_detOneUV a a')
    (pow_mem_detOneUV a a') (inv_mem_detOneUV a a') g hgH hg1 hgne
  exact ⟨X, hX, hX0⟩

end DetOne

theorem closureUV_mono (a a' u v : unitary (Matrix (Fin b) (Fin b) ℂ))
    (ha : (a : Matrix (Fin b) (Fin b) ℂ) ∈ closureUV u v) (ha' : (a' : Matrix (Fin b) (Fin b) ℂ) ∈ closureUV u v) :
    closureUV a a' ⊆ closureUV u v :=
  closureUV_subset a a' (Submonoid.closure {(u : Matrix (Fin b) (Fin b) ℂ), (v : Matrix (Fin b) (Fin b) ℂ)}).topologicalClosure
    (Submonoid.isClosed_topologicalClosure _) ha ha'

/-- **case (I)**: if `1` is not isolated in `H = ⟨R_v, R_{v'}⟩⁻ ∩ SU` and `R_v, R_{v'} ∈ G`, then
`su(span{v, w}) ⊆ Lie(G)`. -/
theorem suIn_of_nonisolated (u₀ v₀ : unitary (Matrix (Fin b) (Fin b) ℂ)) (v w v' w' : Fin b → ℂ)
    (hvn : ∑ i, ‖v i‖ ^ 2 = 1) (hv'n : ∑ i, ‖v' i‖ ^ 2 = 1)
    (hww : star w ⬝ᵥ w = 1) (hvw : star v ⬝ᵥ w = 0) (hwv : star w ⬝ᵥ v = 0)
    (hw'w' : star w' ⬝ᵥ w' = 1) (hv'w' : star v' ⬝ᵥ w' = 0) (hw'v' : star w' ⬝ᵥ v' = 0)
    (hPr : prPlane v' w' = prPlane v w) (hv' : v' = (star v ⬝ᵥ v') • v + (star w ⬝ᵥ v') • w)
    (hα : star v ⬝ᵥ v' ≠ 0) (hβ : star w ⬝ᵥ v' ≠ 0)
    (hRG : reflQuarter v ∈ closureUV u₀ v₀) (hR'G : reflQuarter v' ∈ closureUV u₀ v₀)
    (g : ℕ → Matrix (Fin b) (Fin b) ℂ) (hgH : ∀ n, g n ∈ detOneUV (unitR v hvn) (unitR v' hv'n))
    (hg1 : Tendsto g atTop (𝓝 1)) (hgne : ∀ n, g n ≠ 1) :
    SuIn (lieOfClosure u₀ v₀) (Submodule.span ℂ {v, w}) := by
  set a := unitR v hvn
  set a' := unitR v' hv'n
  have hvv := star_dotProduct_self v hvn
  have hv'v' := star_dotProduct_self v' hv'n
  have hfix : ∀ g ∈ closureUV a a', g * (1 - prPlane v w) = 1 - prPlane v w ∧
      (1 - prPlane v w) * g = 1 - prPlane v w := by
    refine closureUV_fix a a' _ (refl_fix v w hvv hvw hwv) ?_
    rw [← hPr]; exact refl_fix v' w' hv'v' hv'w' hw'v'
  have hLsu : ∀ Y ∈ lieDetOne a a', prPlane v w * Y * prPlane v w = Y ∧ Yᴴ = -Y ∧ Y.trace = 0 := by
    intro Y hY
    obtain ⟨h1, h2⟩ := lieDetOne_fix a a' _ hfix Y hY
    have e1 : Y * prPlane v w = Y := by
      rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1.symm
    have e2 : prPlane v w * Y = Y := by
      rw [sub_mul, one_mul, sub_eq_zero] at h2; exact h2.symm
    exact ⟨by rw [mul_assoc, e1, e2], lieDetOne_skew a a' Y hY, lieDetOne_trace a a' Y hY⟩
  have haK : reflQuarter v ∈ closureUV a a' := subset_closure (Submonoid.subset_closure (Set.mem_insert _ _))
  have ha'K : reflQuarter v' ∈ closureUV a a' :=
    subset_closure (Submonoid.subset_closure (Set.mem_insert_of_mem _ rfl))
  obtain ⟨Y, hY, hY0⟩ := lieDetOne_ne_bot a a' g hgH hg1 hgne
  obtain ⟨g1, g2, g3⟩ := plane_generators (lieDetOne a a') (lieDetOne_bracket a a') v w v' w' hvv hww
    hvw hwv hv'v' hw'w' hv'w' hw'v' hPr hLsu
    (lieDetOne_conj a a' (reflQuarter_mem_unitary v hvn) haK)
    (lieDetOne_conj a a' (reflQuarter_mem_unitary v' hv'n) ha'K) hv' hα hβ hY hY0
  have hsub : ∀ X ∈ lieDetOne a a', X ∈ lieOfClosure u₀ v₀ := fun X hX t =>
    closureUV_mono a a' u₀ v₀ hRG hR'G (hX t).1
  exact suIn_of_generators v w hvv hww hvw hwv _ (hsub _ g1) (hsub _ g2) (hsub _ g3)

end CirclePlan.Poly
