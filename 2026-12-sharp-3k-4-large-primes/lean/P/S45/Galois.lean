import P.S45.LogEq

/-!
# S45/Galois — conjugation (with the former S45/Conj) by `K̄ ≃ₐ[ℂ(z,x)] K̄` (activeleaves.md l.40–46, 113–116)

`act σ` applies `σ` to the coordinates of a vector. It preserves `τ_z`, the generic point and `H = kerF`, maps the
joint space of `λ` to the one of `σ λ σ⁻¹` (`act_joint`), permutes the joint spaces larger than `H`
(`exists_conj`), and commutes with the derivations extending `∂/∂x_a` (`pd_galois`).

## Conjugating an active form
If `σ λ_s σ⁻¹ = λ_t` on `H` (`Conj σ s t`), then `σ` maps `K_s` to `K_t`, the kernels of the list projections of
`s` to those of `t`, and an `ActiveForm` for `s` to one for `t` (`ActiveForm.conj`), provided `G` is stable.
`G` is stable when `Δ` is closed under conjugation (`GalClosed`), which holds for the active set of a subspace
defined over `ℂ(z, x)` (`galClosed_active`).
-/

open Matrix Module CommutingOps

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {ED : EigenData T}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the Galois group -/
abbrev Gal (m₁ m₂ m₃ : ℕ) := Kbar m₁ m₂ m₃ ≃ₐ[Kzx m₁ m₂ m₃] Kbar m₁ m₂ m₃

/-- coordinatewise action -/
def act (σ : Gal m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → 𝕂) : Idx m₁ m₂ m₃ → 𝕂 := fun a => σ (v a)

theorem act_add (σ : Gal m₁ m₂ m₃) (v w : Idx m₁ m₂ m₃ → 𝕂) : act σ (v + w) = act σ v + act σ w := by
  funext a; exact map_add σ _ _

theorem act_sub (σ : Gal m₁ m₂ m₃) (v w : Idx m₁ m₂ m₃ → 𝕂) : act σ (v - w) = act σ v - act σ w := by
  funext a; exact map_sub σ _ _

theorem act_smul (σ : Gal m₁ m₂ m₃) (c : 𝕂) (v : Idx m₁ m₂ m₃ → 𝕂) :
    act σ (c • v) = σ c • act σ v := by
  funext a; exact map_mul σ _ _

theorem act_zero (σ : Gal m₁ m₂ m₃) : act σ (0 : Idx m₁ m₂ m₃ → 𝕂) = 0 := by
  funext a; exact map_zero σ

theorem act_symm (σ : Gal m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → 𝕂) : act σ (act σ.symm v) = v := by
  funext a; exact σ.apply_symm_apply _

theorem symm_act (σ : Gal m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → 𝕂) : act σ.symm (act σ v) = v := by
  funext a; exact σ.symm_apply_apply _

theorem act_toBar (σ : Gal m₁ m₂ m₃) (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :
    act σ (toBar h) = toBar h := by
  funext a; exact σ.commutes _

theorem tau_act (σ : Gal m₁ m₂ m₃) (a b c : Idx m₁ m₂ m₃ → 𝕂) :
    tauF 𝕂 T (act σ a) (act σ b) (act σ c) = σ (tauF 𝕂 T a b c) := by
  have hz : σ (zF 𝕂 T) = zF 𝕂 T := σ.commutes _
  have h : ∀ i j k, σ (T.tauZ (zF 𝕂 T) i j k) = T.tauZ (zF 𝕂 T) i j k := by
    intro u v w
    rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;>
      simp [Trio.tauZ, altExtend, hz]
  simp only [tauF, map_sum, map_mul, h, act]

theorem act_ker (σ : Gal m₁ m₂ m₃) {h : Idx m₁ m₂ m₃ → 𝕂} (hh : h ∈ kerF 𝕂 T) :
    act σ h ∈ kerF 𝕂 T := by
  rw [← mem_ker_T3, LinearMap.mem_ker] at hh ⊢
  refine LinearMap.ext fun v => ?_
  have h1 := tau_act (T := T) σ (xF 𝕂 T) h (act σ.symm v)
  rw [act_symm, xF_eq, act_toBar, ← xF_eq, ← T3_eq_tauF, ← T3_eq_tauF, hh] at h1
  rw [h1]; simp

/-- `σ A σ⁻¹` -/
def conjL (σ : Gal m₁ m₂ m₃) (A : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂)) :
    (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂) where
  toFun v := act σ (A (act σ.symm v))
  map_add' v w := by rw [act_add, map_add, act_add]
  map_smul' c v := by
    rw [act_smul, map_smul, act_smul, AlgEquiv.apply_symm_apply, RingHom.id_apply]

/-- `σ λ σ⁻¹` -/
def conjF (σ : Gal m₁ m₂ m₃) (lam : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) :
    (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂 where
  toFun v := σ (lam (act σ.symm v))
  map_add' v w := by rw [act_add, map_add, map_add]
  map_smul' c v := by
    rw [act_smul, map_smul, smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply, RingHom.id_apply,
      smul_eq_mul]

theorem conjL_rep (σ : Gal m₁ m₂ m₃) {h : Idx m₁ m₂ m₃ → 𝕂}
    {A : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂)} (hA : RepresentsF 𝕂 T h A) :
    RepresentsF 𝕂 T (act σ h) (conjL σ A) := by
  intro z p
  have h1 := congrArg σ (hA (act σ.symm z) (act σ.symm p))
  rw [← tau_act, ← tau_act, act_symm, act_symm, xF_eq, act_toBar] at h1
  exact h1

/-- the joint space of `λ` goes to the joint space of `σ λ σ⁻¹` -/
theorem act_joint (σ : Gal m₁ m₂ m₃) (lam : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) {v : Idx m₁ m₂ m₃ → 𝕂}
    (hv : v ∈ jointSpace 𝕂 T lam) : act σ v ∈ jointSpace 𝕂 T (conjF σ lam) := by
  intro h hh A hA
  have h1 := hv _ (act_ker σ.symm hh) _ (conjL_rep σ.symm hA)
  have key : ∀ (n : ℕ) (w : Idx m₁ m₂ m₃ → 𝕂),
      act σ (((conjL σ.symm A - lam (act σ.symm h) • LinearMap.id : End 𝕂 _) ^ n) w) =
        ((A - conjF σ lam h • LinearMap.id : End 𝕂 _) ^ n) (act σ w) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
      congr 1
      rw [LinearMap.sub_apply, LinearMap.sub_apply, act_sub, LinearMap.smul_apply,
        LinearMap.smul_apply, act_smul]
      congr 1
      show act σ (act σ.symm (A (act σ.symm.symm w))) = _
      rw [act_symm]; rfl
  rw [← key]
  exact act_ker σ h1

/-- the joint space depends only on the restriction to `H` -/
theorem joint_congr {lam lam' : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂} (h : ∀ v ∈ kerF 𝕂 T, lam v = lam' v) :
    jointSpace 𝕂 T lam = jointSpace 𝕂 T lam' := by
  ext v
  constructor
  · intro hv k hk A hA; rw [← h k hk]; exact hv k hk A hA
  · intro hv k hk A hA; rw [h k hk]; exact hv k hk A hA

/-- a representing operator exists for every `h ∈ H` -/
theorem exists_rep {h : Idx m₁ m₂ m₃ → 𝕂} (hh : h ∈ kerF 𝕂 T) : ∃ A, RepresentsF 𝕂 T h A := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  have hmax := T3_maximal T 𝕂
  let h' : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := ⟨h, (mem_ker_T3 T 𝕂 h).2 hh⟩
  have hex : ∀ z, ∃ w, T3 T 𝕂 (xF 𝕂 T) w = T3 T 𝕂 h z := by
    intro z
    obtain ⟨c, hc⟩ := exists_proj hC z
    refine ⟨op hT hC h' c, ?_⟩
    rw [op_spec' hT hmax hC]
    have : T3 T 𝕂 h (z - c) = 0 := LinearMap.ext fun u => (kills hT hmax h' u _ hc).2
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  choose f hf using hex
  let b := Pi.basisFun 𝕂 (Idx m₁ m₂ m₃)
  refine ⟨b.constr 𝕂 fun i => f (b i), ?_⟩
  have : T3 T 𝕂 (xF 𝕂 T) ∘ₗ b.constr 𝕂 (fun i => f (b i)) = T3 T 𝕂 h := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, Basis.constr_basis, hf]
  intro z p
  rw [← T3_eq_tauF, ← T3_eq_tauF]
  exact LinearMap.congr_fun (LinearMap.congr_fun this z) p

theorem toBar_mem {h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hh : h ∈ Hgen T) : toBar h ∈ kerF 𝕂 T := by
  rw [kerF, LinearMap.mem_ker, mulVecLin_apply, omega_eq_map]
  have h0 : omegaGen T *ᵥ h = 0 := hh
  funext a
  have := congrArg (algebraMap (Kzx m₁ m₂ m₃) 𝕂) (congrFun h0 a)
  simpa [mulVec, dotProduct, toBar] using this

/-- the `C`-component of a vector of a joint space lies in the joint space of the operators on `C` -/
theorem proj_mem_joint (hT : IsAlt3 (T3 T 𝕂)) {C : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂)}
    (hC : IsCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) C) (μ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂)
    {z : Idx m₁ m₂ m₃ → 𝕂} (hz : z ∈ jointSpace 𝕂 T μ) {u : C}
    (hu : z - u ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) :
    u ∈ CommutingOps.jointSpace (op hT hC) (fun h => μ h) := by
  refine (Submodule.mem_iInf _).2 fun h => ?_
  have hh := (mem_ker_T3 T 𝕂 _).1 h.2
  obtain ⟨A, hA⟩ := exists_rep hh
  obtain ⟨q1, q2⟩ := quotient_pow hT (T3_maximal T 𝕂) hC h A (repF hA) (μ h)
    (Fintype.card (Idx m₁ m₂ m₃))
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨Fintype.card (Idx m₁ m₂ m₃), ?_⟩
  have h1 := (mem_ker_T3 T 𝕂 _).2 (hz h hh A hA)
  have h2 := q1 _ hu
  rw [map_sub] at h2
  have h3 := Submodule.sub_mem _ h1 h2
  rw [sub_sub_cancel] at h3
  have h4 := Submodule.sub_mem _ h3 (q2 u)
  rw [sub_sub_cancel] at h4
  exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ h4 (Subtype.coe_prop _))

/-- a functional whose joint space is larger than `H` is one of the eigenforms on `H` -/
theorem exists_eq_lam (μ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂) {z : Idx m₁ m₂ m₃ → 𝕂}
    (hz : z ∈ jointSpace 𝕂 T μ) (hz0 : z ∉ kerF 𝕂 T) :
    ∃ t : Fin ED.n, ∀ h ∈ kerF 𝕂 T, μ h = ED.lam t h := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  have hmax := T3_maximal T 𝕂
  have hx0 : xF 𝕂 T ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := by
    rw [LinearMap.mem_ker]; refine LinearMap.ext fun v => ?_; rw [hT.h12]; rfl
  obtain ⟨u, hu⟩ := exists_proj hC z
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hz0
    rw [← mem_ker_T3]
    simpa using hu
  have hmem := proj_mem_joint hT hC μ hz hu
  have hne : CommutingOps.jointSpace (op hT hC) (fun h => μ h) ≠ ⊥ := fun h0 => hu0 (by
    rw [h0] at hmem; exact (Submodule.mem_bot _).1 hmem)
  obtain ⟨t, ht⟩ := weight_mem hT hmax hC
    (fun s => (ED.lam s).domRestrict (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))) (fun s => 2 * ED.d s) hx0
    (fun s => ED.at_x s) (det_op ED hT hC) ⟨_, hne⟩
  exact ⟨t, fun h hh => ht ⟨h, (mem_ker_T3 T 𝕂 h).2 hh⟩⟩

/-- different joint spaces are orthogonal for `ω = τ_z(x, ·, ·)` -/
theorem joint_orth {s t : Fin ED.n} (hst : s ≠ t) {v w : Idx m₁ m₂ m₃ → 𝕂}
    (hv : v ∈ jointSpace 𝕂 T (ED.lam s)) (hw : w ∈ jointSpace 𝕂 T (ED.lam t)) :
    T3 T 𝕂 (xF 𝕂 T) v w = 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  obtain ⟨u, hu⟩ := exists_proj hC v
  obtain ⟨u', hu'⟩ := exists_proj hC w
  have h1 := proj_mem_joint hT hC _ hv hu
  have h2 := proj_mem_joint hT hC _ hw hu'
  have hne : (fun h : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) => ED.lam s h) ≠
      fun h : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) => ED.lam t h := by
    intro h
    obtain ⟨k, hk, hk'⟩ := ED.distinct s t hst
    exact hk' (congrFun h ⟨toBar k, (mem_ker_T3 T 𝕂 _).2 (toBar_mem hk)⟩)
  have h3 := jointSpace_orthogonal (op hT hC) (baseForm (T3 T 𝕂) (xF 𝕂 T) C) (op_selfAdj hT hC) hne h1 h2
  rw [baseForm_apply] at h3
  have h4 : T3 T 𝕂 (xF 𝕂 T) v = T3 T 𝕂 (xF 𝕂 T) u := by
    have := LinearMap.mem_ker.1 hu; rwa [map_sub, sub_eq_zero] at this
  have h5 : T3 T 𝕂 (xF 𝕂 T) w = T3 T 𝕂 (xF 𝕂 T) u' := by
    have := LinearMap.mem_ker.1 hu'; rwa [map_sub, sub_eq_zero] at this
  rw [h4, hT.swap23, h5, hT.swap23, h3, neg_zero, neg_zero]

/-- a semilinear identity on rational kernel vectors holds on `H` -/
theorem conj_ext (σ : Gal m₁ m₂ m₃) (lam lam' : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂)
    (h : ∀ h ∈ Hgen T, lam' (toBar h) = σ (lam (toBar h))) :
    ∀ v ∈ kerF 𝕂 T, conjF σ lam v = lam' v := by
  classical
  intro v hv
  obtain ⟨p, V, hV, hker⟩ := exists_kernel_param T 𝕂
  obtain ⟨c, rfl⟩ := (hker v).1 hv
  have h1 : V.map (algebraMap (Kzx m₁ m₂ m₃) 𝕂) *ᵥ c = ∑ k, c k • toBar (V *ᵥ Pi.single k 1) := by
    funext a; simp [mulVec, dotProduct, toBar, mul_comm]
  rw [h1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, h _ (hV _)]
  congr 1
  show σ (lam (act σ.symm _)) = _
  rw [act_toBar]

/-- the eigenforms agree on `H` only if the indices agree -/
theorem lam_inj {s t : Fin ED.n} (h : ∀ v ∈ kerF 𝕂 T, ED.lam s v = ED.lam t v) : s = t := by
  by_contra hne
  obtain ⟨k, hk, hk'⟩ := ED.distinct s t hne
  exact hk' (h _ (toBar_mem hk))

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the derivations extending `∂/∂x_a` commute with the Galois group -/
theorem pd_galois (hDx : PdExt Dx) (σ : Gal m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) (c : 𝕂) :
    Dx a (σ c) = σ (Dx a c) := by
  let E : Derivation ℂ 𝕂 𝕂 := Derivation.mk'
    { toFun := fun c => σ.symm (Dx a (σ c)) - Dx a c
      map_add' := fun c c' => by simp only [map_add]; ring
      map_smul' := fun r c => by
        have h : ∀ (τ : Gal m₁ m₂ m₃) (y : 𝕂), τ (r • y) = r • τ y := fun τ y => by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul,
            IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂, τ.commutes]
        rw [h, Derivation.map_smul, h, Derivation.map_smul, RingHom.id_apply, smul_sub] }
    (fun c c' => by
      show σ.symm (Dx a (σ (c * c'))) - Dx a (c * c') =
        c * (σ.symm (Dx a (σ c')) - Dx a c') + c' * (σ.symm (Dx a (σ c)) - Dx a c)
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]
      ring)
  have h0 : E = 0 := by
    apply derivation_eq_zero
    intro f
    show σ.symm (Dx a (σ _)) - Dx a _ = 0
    rw [σ.commutes, hDx, σ.symm.commutes, sub_self]
  have h1 : σ.symm (Dx a (σ c)) - Dx a c = 0 := DFunLike.congr_fun h0 c
  rw [← sub_eq_zero.1 h1, AlgEquiv.apply_symm_apply]


/-! ### Conjugating an active form -/


/-- `σ λ_s σ⁻¹ = λ_t` on `H` -/
def Conj (ED : EigenData T) (σ : Gal m₁ m₂ m₃) (s t : Fin ED.n) : Prop :=
  ∀ v ∈ kerF 𝕂 T, conjF σ (ED.lam s) v = ED.lam t v

theorem Conj.symm {σ : Gal m₁ m₂ m₃} {s t : Fin ED.n} (h : Conj ED σ s t) : Conj ED σ.symm t s := by
  intro v hv
  have h1 := h _ (act_ker σ hv)
  show σ.symm (ED.lam t (act σ v)) = _
  rw [← h1]
  show σ.symm (σ (ED.lam s (act σ.symm (act σ v)))) = _
  rw [AlgEquiv.symm_apply_apply, symm_act]

theorem Conj.joint {σ : Gal m₁ m₂ m₃} {s t : Fin ED.n} (h : Conj ED σ s t) {v : Idx m₁ m₂ m₃ → 𝕂}
    (hv : v ∈ jointSpace 𝕂 T (ED.lam s)) : act σ v ∈ jointSpace 𝕂 T (ED.lam t) := by
  rw [← joint_congr h]; exact act_joint σ _ hv

theorem Conj.inj {σ : Gal m₁ m₂ m₃} {s s' t : Fin ED.n} (h : Conj ED σ s t) (h' : Conj ED σ s' t) :
    s = s' := lam_inj fun v hv => by rw [← h.symm v hv, ← h'.symm v hv]

/-- the conjugate index -/
theorem exists_conj (σ : Gal m₁ m₂ m₃) (s : Fin ED.n) {z : Idx m₁ m₂ m₃ → 𝕂}
    (hz : z ∈ jointSpace 𝕂 T (ED.lam s)) (hz0 : z ∉ kerF 𝕂 T) : ∃ t, Conj ED σ s t :=
  exists_eq_lam (ED := ED) (conjF σ (ED.lam s)) (act_joint σ _ hz) fun h => hz0 (by
    have := act_ker σ.symm h; rwa [symm_act] at this)

/-- the preimage of a subspace under `act σ` -/
def pre (σ : Gal m₁ m₂ m₃) (P : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂)) :
    Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂) where
  carrier := {v | act σ v ∈ P}
  zero_mem' := by show act σ 0 ∈ P; rw [act_zero]; exact P.zero_mem
  add_mem' := fun {v w} hv hw => by show act σ (v + w) ∈ P; rw [act_add]; exact P.add_mem hv hw
  smul_mem' := fun c v hv => by show act σ (c • v) ∈ P; rw [act_smul]; exact P.smul_mem _ hv

theorem act_listKer {σ : Gal m₁ m₂ m₃} {s t : Fin ED.n} (h : Conj ED σ s t) (i : Fin 3)
    {d : Idx m₁ m₂ m₃ → 𝕂} (hd : d ∈ listKer 𝕂 T ED.lam i s) :
    act σ d ∈ listKer 𝕂 T ED.lam i t := by
  obtain ⟨h1, h2⟩ := hd
  refine ⟨fun a ha => ?_, ?_⟩
  · show σ (d a) = 0
    rw [h1 a ha, map_zero]
  · have key : kerF 𝕂 T ⊔ ⨆ r ∈ ({s}ᶜ : Set (Fin ED.n)), jointSpace 𝕂 T (ED.lam r) ≤
        pre σ (kerF 𝕂 T ⊔ ⨆ r ∈ ({t}ᶜ : Set (Fin ED.n)), jointSpace 𝕂 T (ED.lam r)) := by
      refine sup_le (fun v hv => Submodule.mem_sup_left (act_ker σ hv))
        (iSup₂_le fun r hr v hv => ?_)
      by_cases hv0 : v ∈ kerF 𝕂 T
      · exact Submodule.mem_sup_left (act_ker σ hv0)
      · obtain ⟨r', hr'⟩ := exists_conj σ r hv hv0
        have hne : r' ∈ ({t}ᶜ : Set (Fin ED.n)) := fun h0 => hr (by
          rw [Set.mem_singleton_iff.1 h0] at hr'; exact Set.mem_singleton_iff.2 (hr'.inj h))
        exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem r'
          (Submodule.mem_iSup_of_mem hne (hr'.joint hv)))
    exact key h2

/-- `Δ` is closed under conjugation -/
def GalClosed (ED : EigenData T) (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ (σ : Gal m₁ m₂ m₃) (s t : Fin ED.n), s ∈ Δ → Conj ED σ s t → t ∈ Δ

/-- the active set of a subspace over `ℂ(z, x)` is closed under conjugation -/
theorem galClosed_active {Δ : Finset (Fin ED.n)}
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (h𝒰 : 𝒰 ≤ Hgen T)
    (hΔ : ED.active 𝒰 = ↑Δ) : GalClosed ED Δ := by
  intro σ s t hs hst
  have h1 : s ∈ ED.active 𝒰 := by rw [hΔ]; exact hs
  obtain ⟨Y, hY, hYs⟩ := h1
  have h2 : t ∈ ED.active 𝒰 := by
    refine ⟨Y, hY, ?_⟩
    rw [← hst _ (toBar_mem (h𝒰 hY))]
    show σ (ED.lam s (act σ.symm (toBar Y))) ≠ 0
    rw [act_toBar]
    exact (map_ne_zero σ).2 hYs
  rw [hΔ] at h2; exact h2

theorem act_Gsp {Δ : Finset (Fin ED.n)} (hcl : GalClosed ED Δ) (σ : Gal m₁ m₂ m₃)
    {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ Gsp ED Δ) : act σ g ∈ Gsp ED Δ := by
  have key : Gsp ED Δ ≤ pre σ (Gsp ED Δ) := by
    refine iSup₂_le fun s hs v hv => ?_
    by_cases hv0 : v ∈ kerF 𝕂 T
    · exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs
        (ker_le_joint ED s (act_ker σ hv0)))
    · obtain ⟨t, ht⟩ := exists_conj σ s hv hv0
      exact Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem (hcl σ s t hs ht) (ht.joint hv))
  exact key hg

variable {Δ : Finset (Fin ED.n)}

theorem dDir_galois (hDx : PdExt Dx) (σ : Gal m₁ m₂ m₃) (g : Idx m₁ m₂ m₃ → 𝕂) (c : 𝕂) :
    dDir Dx g (σ c) = σ (dDir Dx (act σ.symm g) c) := by
  simp only [dDir, map_sum, map_mul, pd_galois hDx, act, AlgEquiv.apply_symm_apply]

theorem nvec_act (σ : Gal m₁ m₂ m₃) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (v : Idx m₁ m₂ m₃ → 𝕂) :
    nvec (fun i => act σ (nv i)) (act σ v) = fun i => σ (nvec nv v i) := by
  funext i; simp only [nvec, act, map_sum, map_mul]

theorem simpleForm_act (σ : Gal m₁ m₂ m₃) (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂)
    (a b c : Idx m₁ m₂ m₃ → 𝕂) :
    simpleForm 𝕂 (σ ρ) (fun i => act σ (nv i)) (act σ a) (act σ b) (act σ c) =
      σ (simpleForm 𝕂 ρ nv a b c) := by
  rw [simpleForm_eq, simpleForm_eq, nvec_act, nvec_act, nvec_act]
  obtain ⟨x0, x1, x2⟩ := cross_comp (nvec nv a) (nvec nv b)
  obtain ⟨y0, y1, y2⟩ := cross_comp (fun i => σ (nvec nv a i)) (fun i => σ (nvec nv b i))
  simp only [dotProduct, Fin.sum_univ_three, x0, x1, x2, y0, y1, y2, map_mul, map_add, map_sub]

/-- the conjugate of an active form -/
def _root_.Circle.ActiveForm.conj (hDx : PdExt Dx) (hcl : GalClosed ED Δ) {s t : Fin ED.n}
    (AF : ActiveForm ED Δ Dx s) (σ : Gal m₁ m₂ m₃) (h : Conj ED σ s t) : ActiveForm ED Δ Dx t where
  ρ := σ AF.ρ
  nv := fun i => act σ (AF.nv i)
  e := AF.e
  e_list := AF.e_list
  conormal := fun i => by
    obtain ⟨h1, h2, h3⟩ := AF.conormal i
    refine ⟨fun h0 => h1 ?_, fun a ha => ?_, fun d hd => ?_⟩
    · rw [← symm_act σ (AF.nv i), h0, act_zero]
    · show σ _ = 0; rw [h2 a ha, map_zero]
    · have h4 := congrArg σ (h3 _ (act_listKer h.symm i hd))
      simpa only [map_sum, map_mul, act, AlgEquiv.apply_symm_apply, map_zero] using h4
  normed := fun i => by show σ _ = 1; rw [AF.normed, map_one]
  ρ_ne := (map_ne_zero σ).2 AF.ρ_ne
  normalized := fun a ha b hb p => by
    have h1 := AF.normalized _ (h.symm.joint ha) _ (h.symm.joint hb) (act σ.symm p)
    have h2 := congrArg σ h1
    rw [← simpleForm_act, ← tau_act, act_symm, act_symm, act_symm] at h2
    exact h2
  const_nv := fun g hg i a => by
    show dDir Dx g (σ _) = 0
    rw [dDir_galois hDx, AF.const_nv _ (act_Gsp hcl σ.symm hg), map_zero]
  const_ρ := fun g hg => by
    rw [dDir_galois hDx, AF.const_ρ _ (act_Gsp hcl σ.symm hg), map_zero]

/-- members of an orbit are conjugate -/
theorem conj_of_orbit (h : ED.IsOrbit ↑Δ) {s t : Fin ED.n} (hs : s ∈ Δ) (ht : t ∈ Δ) :
    ∃ σ, Conj ED σ s t := by
  obtain ⟨σ, hσ⟩ := h.2 s hs t ht
  exact ⟨σ, conj_ext σ _ _ hσ⟩

end S45

end Circle
