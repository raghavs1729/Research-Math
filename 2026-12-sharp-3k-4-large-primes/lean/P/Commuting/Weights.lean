import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Algebra.DirectSum.LinearMap
import P.AltRankEven

/-!
# B2.17, first half: joint generalized eigenspaces (commuting.md l.46–66)

`A : H →ₗ End E` pairwise commuting, `K` algebraically closed of characteristic zero, `ω` alternating with zero
kernel on `E`, every `A h` self-adjoint for `ω`. The joint generalized eigenspaces
`jointSpace A χ = ⨅ h, (A h).maxGenEigenspace (χ h)` that are nonzero (index type `JointWeight A`, finite) give
an internal direct sum, are invariant, pairwise `ω`-orthogonal and even-dimensional; `χ` is a linear functional
(`JointWeight.toDual`); `χ x = 1` when `A x = 1`; `A h - χ h` is nilpotent on its space.
-/

open Module Module.End

namespace CommutingOps

variable {K H E : Type*} [Field K] [AddCommGroup H] [Module K H] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

/-- joint generalized eigenspace -/
def jointSpace (A : H →ₗ[K] End K E) (χ : H → K) : Submodule K E :=
  ⨅ h, (A h).maxGenEigenspace (χ h)

/-- the joint weights: functions with a nonzero joint generalized eigenspace -/
abbrev JointWeight (A : H →ₗ[K] End K E) := {χ : H → K // jointSpace A χ ≠ ⊥}

variable (A : H →ₗ[K] End K E) (hA : ∀ h k, Commute (A h) (A k))

include hA in
theorem mapsTo_jointSpace (χ : H → K) (h : H) :
    Set.MapsTo (A h) (jointSpace A χ) (jointSpace A χ) := by
  intro v hv
  simp only [jointSpace, SetLike.mem_coe, Submodule.mem_iInf] at hv ⊢
  exact fun k => mapsTo_maxGenEigenspace_of_comm (hA k h) _ (hv k)

include hA in
theorem iSupIndep_jointSpace : iSupIndep (jointSpace A) :=
  independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun h => A h)
    fun i j φ => mapsTo_maxGenEigenspace_of_comm (hA j i) φ

include hA in
theorem finite_jointWeight : Finite (JointWeight A) :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_jointSpace A hA)

open scoped Classical in
include hA in
theorem isInternal_jointSpace [IsAlgClosed K] :
    DirectSum.IsInternal fun χ : JointWeight A => jointSpace A χ.1 := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_jointSpace A hA).comp Subtype.val_injective) ?_
  have h := iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo (fun h => A h)
    (fun i j φ => mapsTo_maxGenEigenspace_of_comm (hA j i) φ)
    (fun h => iSup_maxGenEigenspace_eq_top (A h))
  rw [eq_top_iff, ← h]
  refine iSup_le fun χ => ?_
  by_cases hχ : jointSpace A χ = ⊥
  · exact (le_of_eq hχ).trans bot_le
  · exact le_iSup (fun χ : JointWeight A => jointSpace A χ.1) ⟨χ, hχ⟩

/-- `(A h - χ h)^n` kills the joint space for `n = dim E` -/
theorem pow_apply_jointSpace {χ : H → K} {v : E} (hv : v ∈ jointSpace A χ) (h : H) :
    ((A h - χ h • (1 : End K E)) ^ finrank K E) v = 0 := by
  have h1 := (Submodule.mem_iInf _).1 hv h
  rw [maxGenEigenspace_eq_genEigenspace_finrank, mem_genEigenspace_nat, LinearMap.mem_ker] at h1
  exact h1

include hA in
/-- `A h - χ h` is nilpotent on the joint space -/
theorem isNilpotent_restrict (χ : H → K) (h : H) :
    IsNilpotent ((A h).restrict (mapsTo_jointSpace A hA χ h) - χ h • (1 : End K (jointSpace A χ))) := by
  refine ⟨finrank K E, ?_⟩
  ext v
  have key : ∀ n : ℕ, ∀ w : jointSpace A χ,
      ((((A h).restrict (mapsTo_jointSpace A hA χ h) - χ h • (1 : End K (jointSpace A χ))) ^ n) w : E) =
        ((A h - χ h • (1 : End K E)) ^ n) w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih => intro w; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
  rw [key, pow_apply_jointSpace A v.2 h]; simp

include hA in
theorem trace_restrict (χ : H → K) (h : H) :
    LinearMap.trace K _ ((A h).restrict (mapsTo_jointSpace A hA χ h)) =
      χ h * finrank K (jointSpace A χ) := by
  have h1 := (LinearMap.isNilpotent_trace_of_isNilpotent (isNilpotent_restrict A hA χ h)).eq_zero
  rw [map_sub, map_smul, LinearMap.trace_one, sub_eq_zero, smul_eq_mul] at h1
  exact h1

/-- a joint weight is a linear functional -/
noncomputable def JointWeight.toDual [CharZero K] (χ : JointWeight A) : Dual K H where
  toFun := χ.1
  map_add' h k := by
    have h0 : (finrank K (jointSpace A χ.1) : K) ≠ 0 := by
      rw [Nat.cast_ne_zero]; exact fun e => χ.2 (Submodule.finrank_eq_zero.1 e)
    apply mul_right_cancel₀ h0
    rw [add_mul, ← trace_restrict A hA, ← trace_restrict A hA, ← trace_restrict A hA, ← map_add]
    congr 1; ext v; simp; rfl
  map_smul' c h := by
    have h0 : (finrank K (jointSpace A χ.1) : K) ≠ 0 := by
      rw [Nat.cast_ne_zero]; exact fun e => χ.2 (Submodule.finrank_eq_zero.1 e)
    apply mul_right_cancel₀ h0
    rw [RingHom.id_apply, smul_eq_mul, mul_assoc, ← trace_restrict A hA, ← trace_restrict A hA,
      ← smul_eq_mul, ← map_smul]
    congr 1; ext v; simp; rfl

theorem JointWeight.toDual_apply [CharZero K] (χ : JointWeight A) (h : H) :
    JointWeight.toDual A hA χ h = χ.1 h := rfl

theorem JointWeight.toDual_injective [CharZero K] : Function.Injective (JointWeight.toDual A hA) :=
  fun _ _ e => Subtype.ext (funext fun h => LinearMap.congr_fun e h)

/-- `χ x = 1` when `A x = 1` -/
theorem weight_eq_one {x : H} (hx : A x = 1) (χ : JointWeight A) : χ.1 x = 1 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot χ.2
  have h1 := pow_apply_jointSpace A hv x
  by_contra hne
  have h2 : A x - χ.1 x • (1 : End K E) = (1 - χ.1 x) • (1 : End K E) := by rw [hx, sub_smul, one_smul]
  rw [h2, smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply] at h1
  exact (smul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hne))) hv0) h1

section form

variable (ω : LinearMap.BilinForm K E) (hsa : ∀ h u v, ω (A h u) v = ω u (A h v))

include hsa in
/-- distinct joint spaces are orthogonal: a power of `A h - χ h` kills one and is onto on the other -/
theorem jointSpace_orthogonal {χ ψ : H → K} (hne : χ ≠ ψ) {u v : E} (hu : u ∈ jointSpace A χ)
    (hv : v ∈ jointSpace A ψ) : ω u v = 0 := by
  obtain ⟨h, hh⟩ := Function.ne_iff.1 hne
  set N := A h - χ h • (1 : End K E)
  set n := finrank K E
  have hN : ∀ a b : E, ω (N a) b = ω a (N b) := by intro a b; simp [N, hsa]
  have hadj : ∀ (m : ℕ) (a b : E), ω ((N ^ m) a) b = ω a ((N ^ m) b) := by
    intro m
    induction m with
    | zero => intro a b; simp
    | succ m ih =>
      intro a b
      calc ω ((N ^ (m + 1)) a) b = ω ((N ^ m) (N a)) b := by rw [pow_succ]; rfl
        _ = ω a (N ((N ^ m) b)) := by rw [ih, hN]
        _ = ω a ((N ^ (m + 1)) b) := by rw [pow_succ']; rfl
  set M := (A h).maxGenEigenspace (ψ h)
  have hmaps : Set.MapsTo (N ^ n) M M :=
    mapsTo_maxGenEigenspace_of_comm
      (((Commute.refl (A h)).sub_right ((Commute.one_right _).smul_right _)).pow_right n) _
  have hinj : Function.Injective ((N ^ n).restrict hmaps) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    have hm' : (N ^ n) (m : E) = 0 := congrArg Subtype.val hm
    have h1 : (m : E) ∈ (A h).maxGenEigenspace (χ h) := (mem_maxGenEigenspace _ _ _).2 ⟨n, hm'⟩
    have := Submodule.disjoint_def.1 (disjoint_genEigenspace (A h) hh ⊤ ⊤) _ h1 m.2
    exact Subtype.ext this
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨v, (Submodule.mem_iInf _).1 hv h⟩
  have hw' : (N ^ n) (w : E) = v := congrArg Subtype.val hw
  rw [← hw', ← hadj, pow_apply_jointSpace A hu h, map_zero, LinearMap.zero_apply]

include hA hsa in
/-- the joint spaces are nondegenerate -/
theorem jointSpace_rad [IsAlgClosed K] (hω : ω.IsAlt) (hker : LinearMap.ker ω = ⊥)
    (χ : H → K) : jointSpace A χ ⊓ ω.orthogonal (jointSpace A χ) = ⊥ := by
    classical
    rw [eq_bot_iff]
    rintro u ⟨hu, hu'⟩
    have : u ∈ LinearMap.ker ω := by
      rw [LinearMap.mem_ker]
      ext v
      have hv : v ∈ ⨆ ψ : JointWeight A, jointSpace A ψ.1 := by
        rw [(isInternal_jointSpace A hA).submodule_iSup_eq_top]; trivial
      induction hv using Submodule.iSup_induction' with
      | mem ψ v hv =>
        by_cases e : ψ.1 = χ
        · rw [e] at hv
          have h1 : ω v u = 0 := hu' v hv
          have h2 : ω u v = 0 := hω.isRefl _ _ h1
          simpa using h2
        · simpa using jointSpace_orthogonal A ω hsa (Ne.symm e) hu hv
      | zero => simp
      | add a b _ _ ha hb => simpa using by rw [ha, hb]; simp
    rwa [hker] at this

include hA hsa in
/-- hence even-dimensional -/
theorem even_finrank_jointSpace [IsAlgClosed K] (hω : ω.IsAlt) (hker : LinearMap.ker ω = ⊥)
    (χ : H → K) : Even (finrank K (jointSpace A χ)) := by
  have hrad := jointSpace_rad A hA ω hsa hω hker χ
  have := even_rankOn ω hω _ (jointSpace A χ) rfl
  rwa [rankOn, hrad, finrank_bot, Nat.sub_zero] at this

end form

end CommutingOps
