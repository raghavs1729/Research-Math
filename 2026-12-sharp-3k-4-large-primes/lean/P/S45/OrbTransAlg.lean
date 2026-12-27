import P.Commuting.Trilinear
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Projection

/-!
# S45/OrbTransAlg — block (B1) of `Iso3.OrbitLinesTransfer`: the line clause as an isotropy condition (algebra)

`T` an alternating trilinear form on a finite-dimensional space `D` over an algebraically closed field `K` of
characteristic zero, `x` of maximal rank, `H = ker (T x)`,
`C` a complement of `H`, `A_g = CommutingOps.op g` on `C` (`T x (A_g u) = T g u`).

* `genKA`, `jointA`: the chain of generalized eigenspaces of the pencil `T g − c T x` relative to `T x` and the
  joint generalized eigenspace of a function `lam` on `H`, as subspaces of `D` (the abstract form of
  `Iso3.genK`, `Iso3.PtJointSp`).
* `lines_iff`: if the characteristic polynomial of every `A_g` is `∏_t (X − ℓ_t(g))^{2 d_t}`, the `ℓ_t(g₁)` are
  pairwise distinct and `d_s = 1`, then the line clause of `Iso3.OrbitLinesGen` for the joint space of `ℓ_s` and
  a subspace `L` holds if and only if `Q π L` is isotropic for `T x`, where `π` is the projection to `C` along `H`
  and `Q = ∏_{t ≠ s} (A_{g₁} − ℓ_t(g₁))^{2 d_t}`.
-/

open Module Polynomial

noncomputable section

namespace Circle

namespace S45

namespace OrbTrans

variable {K D : Type*} [Field K] [IsAlgClosed K] [CharZero K] [AddCommGroup D] [Module K D]
  [FiniteDimensional K D]

/-- `E₀ = ker (T x)`, `E_{k+1} = {u : (T g − c T x) u ∈ T x (E_k)}` -/
def genKA (T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K) (x g : D) (c : K) : ℕ → Submodule K D
  | 0 => LinearMap.ker (T x)
  | k + 1 => ((genKA T x g c k).map (T x)).comap (T g - c • T x)

/-- the joint generalized eigenspace of `lam`, as a subspace of `D` -/
def jointA (T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K) (x : D) (lam : D → K) : Submodule K D :=
  ⨅ g : LinearMap.ker (T x), ⨆ k, genKA T x g.1 (lam g.1) k

/-- the pencil product `Q = ∏_{t ≠ s} (A − c_t)^{2 d_t}` of an endomorphism -/
def pencilQ {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} (A : Module.End K V) (c : Fin n → K)
    (d : Fin n → ℕ) (s : Fin n) : Module.End K V :=
  Polynomial.aeval A (∏ t ∈ Finset.univ.erase s, (X - C (c t)) ^ (2 * d t))

/-! ### Abstract linear algebra -/

section abstract

variable {V : Type*} [AddCommGroup V] [Module K V]

omit [IsAlgClosed K] [CharZero K] in
/-- a polynomial in a self-adjoint operator is self-adjoint -/
theorem aeval_selfAdj (ω : V →ₗ[K] V →ₗ[K] K) (A : End K V) (hA : ∀ u v, ω (A u) v = ω u (A v))
    (p : K[X]) (u v : V) : ω (aeval A p u) v = ω u (aeval A p v) := by
  induction p using Polynomial.induction_on generalizing u v with
  | C a => simp [Polynomial.aeval_C, Module.algebraMap_end_apply]
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a h =>
    have h1 : aeval A (C a * X ^ (n + 1)) = aeval A (C a * X ^ n) * A := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    have h2 : aeval A (C a * X ^ (n + 1)) = A * aeval A (C a * X ^ n) := by
      rw [pow_succ, ← mul_assoc, mul_comm, map_mul, aeval_X]
    calc ω (aeval A (C a * X ^ (n + 1)) u) v = ω (aeval A (C a * X ^ n) (A u)) v := by rw [h1]; rfl
      _ = ω u (A (aeval A (C a * X ^ n) v)) := by rw [h, hA]
      _ = ω u (aeval A (C a * X ^ (n + 1)) v) := by rw [h2]; rfl

omit [IsAlgClosed K] [CharZero K] in
theorem aeval_X_sub_C_pow (A : End K V) (c : K) (k : ℕ) :
    aeval A ((X - C c) ^ k) = (A - c • 1) ^ k := by
  rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

variable [FiniteDimensional K V]

omit [IsAlgClosed K] [CharZero K] in
theorem Q_range_le (A : End K V) (c : K) (q₀ : K[X]) (hch : A.charpoly = (X - C c) ^ 2 * q₀)
    (v : V) : aeval A q₀ v ∈ A.maxGenEigenspace c := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨2, ?_⟩
  have h := LinearMap.aeval_self_charpoly A
  rw [hch, map_mul, aeval_X_sub_C_pow] at h
  exact LinearMap.congr_fun h v

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K V] in
theorem Q_inj (A : End K V) (c : K) (q₀ : K[X]) (hq : q₀.eval c ≠ 0) {v : V}
    (hv : v ∈ A.maxGenEigenspace c) (h0 : aeval A q₀ v = 0) : v = 0 := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  have hcop : IsCoprime q₀ ((X - C c) ^ k) := by
    apply IsCoprime.pow_right
    exact ((Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.2
      (by rwa [dvd_iff_isRoot])).symm
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : aeval A (a * q₀ + b * (X - C c) ^ k) v = v := by rw [hab, map_one]; rfl
  rw [map_add, map_mul, map_mul, aeval_X_sub_C_pow, LinearMap.add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, h0, hk, map_zero, map_zero, add_zero] at h1
  exact h1.symm

omit [IsAlgClosed K] [CharZero K] in
theorem Q_surj (A : End K V) (c : K) (q₀ : K[X]) (hch : A.charpoly = (X - C c) ^ 2 * q₀)
    (hq : q₀.eval c ≠ 0) {w : V} (hw : w ∈ A.maxGenEigenspace c) :
    ∃ v ∈ A.maxGenEigenspace c, aeval A q₀ v = w := by
  let R : A.maxGenEigenspace c →ₗ[K] A.maxGenEigenspace c :=
    (aeval A q₀).restrict (fun v _ => Q_range_le A c q₀ hch v)
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (Q_inj A c q₀ hq v.2 (congrArg Subtype.val hv))
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨w, hw⟩
  exact ⟨v, v.2, congrArg Subtype.val hv⟩

omit [IsAlgClosed K] [CharZero K] in
theorem finrank_M (A : End K V) (c : K) (q₀ : K[X]) (hch : A.charpoly = (X - C c) ^ 2 * q₀)
    (hq : q₀.eval c ≠ 0) : finrank K (A.maxGenEigenspace c) = 2 := by
  have hne : (X - C c) ^ 2 * q₀ ≠ 0 := hch ▸ (LinearMap.charpoly_monic A).ne_zero
  rw [LinearMap.finrank_maxGenEigenspace_eq, hch, rootMultiplicity_mul hne,
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hq]

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K V] in
theorem exists_eig_of_nilp (N : End K V) {v : V} (hv : v ≠ 0) (h : ∃ k, (N ^ k) v = 0) :
    ∃ j, (N ^ j) v ≠ 0 ∧ N ((N ^ j) v) = 0 := by
  classical
  have hm := Nat.find_spec h
  have hm0 : Nat.find h ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hm; exact hv hm
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨j, Nat.find_min h (by omega), ?_⟩
  rw [hj, Nat.succ_eq_add_one, pow_succ'] at hm
  exact hm

omit [CharZero K] in
/-- if the only common eigenvalue pairs `(c, μ')` of commuting `A, B` have `μ' = μ`, then the generalized
`c`-eigenspace of `A` lies in the generalized `μ`-eigenspace of `B` -/
theorem maxGen_le_of_common (A B : End K V) (hAB : Commute A B) (c μ : K)
    (hcommon : ∀ μ' v, v ≠ 0 → A v = c • v → B v = μ' • v → μ' = μ) :
    A.maxGenEigenspace c ≤ B.maxGenEigenspace μ := by
  have hinv : ∀ v ∈ A.maxGenEigenspace c, B v ∈ A.maxGenEigenspace c :=
    fun v hv => Module.End.mapsTo_maxGenEigenspace_of_comm hAB c hv
  have h1 : A.maxGenEigenspace c = ⨆ μ', A.maxGenEigenspace c ⊓ B.maxGenEigenspace μ' := by
    have := Submodule.inf_iSup_genEigenspace hinv ⊤
    have h2 : ⨆ μ', B.genEigenspace μ' ⊤ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top B
    rw [h2, inf_top_eq] at this
    exact this
  rw [h1]
  refine iSup_le fun μ' => ?_
  by_cases hμ : μ' = μ
  · subst hμ; exact inf_le_right
  · have h0 : A.maxGenEigenspace c ⊓ B.maxGenEigenspace μ' = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro v ⟨hvM, hvB⟩
      by_contra hv0
      have hvM' := (Module.End.mem_maxGenEigenspace _ _ _).1 hvM
      obtain ⟨k', hk'⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hvB
      have hcm : Commute (A - c • (1 : End K V)) (B - μ' • (1 : End K V)) := by
        refine Commute.sub_left (Commute.sub_right hAB ?_) ?_
        · rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_right _ _
        · rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_left _ _
      obtain ⟨j, hj, hjA⟩ := exists_eig_of_nilp _ hv0 hvM'
      have h3 : ((B - μ' • (1 : End K V)) ^ k') (((A - c • (1 : End K V)) ^ j) v) = 0 := by
        rw [← mul_apply_eq_comp, ← (hcm.pow_pow j k').eq, mul_apply_eq_comp, hk', map_zero]
      obtain ⟨j', hj', hjB⟩ := exists_eig_of_nilp _ hj ⟨k', h3⟩
      have h4 : (A - c • (1 : End K V))
          (((B - μ' • (1 : End K V)) ^ j') (((A - c • (1 : End K V)) ^ j) v)) = 0 := by
        rw [← mul_apply_eq_comp, (hcm.pow_right j').eq, mul_apply_eq_comp, hjA, map_zero]
      refine hμ (hcommon μ' _ hj' ?_ ?_)
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at h4
        exact h4
      · rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hjB
        exact hjB
    rw [h0]; exact bot_le

end abstract

/-! ### The concrete setting -/

section concrete

variable {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hT : CommutingOps.IsAlt3 T) {x : D}
  (hmax : ∀ y, finrank K (LinearMap.range (T y)) ≤ finrank K (LinearMap.range (T x)))
  {Cm : Submodule K D} (hC : IsCompl (LinearMap.ker (T x)) Cm)

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K D] in
theorem sub_proj_mem (u : D) :
    u - (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm u : D) ∈ LinearMap.ker (T x) := by
  rw [Submodule.coe_projectionOnto_apply]; exact Submodule.sub_projection_mem _ _

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K D] in
theorem Tx_proj (u : D) :
    T x u = T x (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm u : D) := by
  have h := LinearMap.mem_ker.1 (sub_proj_mem hC u)
  rw [map_sub, sub_eq_zero] at h
  exact h

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K D] in
include hT in
theorem Tx_proj2 (a b : D) :
    T x a b = T x (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm a : D)
      (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm b : D) := by
  have h1 : T x a b = T x (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm a : D) b := by
    rw [← Tx_proj hC a]
  have h2 : ∀ a' : D, T x a' b =
      T x a' (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm b : D) := by
    intro a'
    have e1 : T x a' b = -T x b a' := hT.swap23 x b a'
    have e2 : T x a' (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm b : D) =
        -T x (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm b : D) a' := hT.swap23 x _ a'
    rw [e1, e2, ← Tx_proj hC b]
  rw [h1, h2]

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K D] in
include hC in
theorem Tx_inj (a b : Cm) (h : T x (a : D) = T x (b : D)) : a = b := by
  have h1 : ((a - b : Cm) : D) ∈ LinearMap.ker (T x) := by
    rw [LinearMap.mem_ker, Submodule.coe_sub, map_sub, h, sub_self]
  have h2 := (Submodule.disjoint_def.1 hC.disjoint) _ h1 (a - b).2
  exact sub_eq_zero.1 (Subtype.ext h2)

omit [IsAlgClosed K] in
include hmax in
theorem pencil_apply (g : LinearMap.ker (T x)) (c' : K) (u : D) :
    (T g.1 - c' • T x) u =
      T x (((CommutingOps.op hT hC g - c' • (1 : End K Cm))
        (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm u) : Cm) : D) := by
  have hh := LinearMap.mem_ker.1 (sub_proj_mem hC u)
  have hg0 : T g.1 (u - (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm u : D)) = 0 := by
    ext w
    exact CommutingOps.kills_kernel hT hmax w (LinearMap.mem_ker.1 g.2) hh
  rw [map_sub, sub_eq_zero] at hg0
  rw [LinearMap.sub_apply, LinearMap.smul_apply, hg0, Tx_proj hC u,
    ← CommutingOps.op_spec' hT hmax hC, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul]

omit [IsAlgClosed K] in
include hmax in
theorem genKA_eq (g : LinearMap.ker (T x)) (c' : K) (k : ℕ) :
    genKA T x g.1 c' k = (LinearMap.ker ((CommutingOps.op hT hC g - c' • (1 : End K Cm)) ^ k)).comap
      (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm) := by
  induction k with
  | zero =>
    ext u
    rw [pow_zero, Submodule.mem_comap, LinearMap.mem_ker, one_apply_eq_self,
      Submodule.projectionOnto_apply_eq_zero_iff]
    rfl
  | succ k ih =>
    ext u
    rw [genKA, Submodule.mem_comap, Submodule.mem_map, Submodule.mem_comap, LinearMap.mem_ker,
      pencil_apply hT hmax hC, ih]
    constructor
    · rintro ⟨w, hw, hwe⟩
      rw [Submodule.mem_comap, LinearMap.mem_ker] at hw
      rw [Tx_proj hC w] at hwe
      have h3 := Tx_inj hC _ _ hwe
      rw [pow_succ, mul_apply_eq_comp, ← h3]; exact hw
    · intro h
      refine ⟨((CommutingOps.op hT hC g - c' • (1 : End K Cm))
        (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm u) : Cm), ?_, rfl⟩
      rw [Submodule.mem_comap, LinearMap.mem_ker, Submodule.projectionOnto_apply_left]
      rw [pow_succ, mul_apply_eq_comp] at h; exact h

omit [IsAlgClosed K] in
include hmax in
theorem mem_jointA (lam : D → K) (u : D) :
    u ∈ jointA T x lam ↔ ∀ g : LinearMap.ker (T x),
      Cm.projectionOnto (LinearMap.ker (T x)) hC.symm u ∈
        (CommutingOps.op hT hC g).maxGenEigenspace (lam g.1) := by
  rw [jointA, Submodule.mem_iInf]
  refine forall_congr' fun g => ?_
  have hmono : Monotone (genKA T x g.1 (lam g.1)) := by
    refine monotone_nat_of_le_succ fun k v hv => ?_
    rw [genKA_eq hT hmax hC, Submodule.mem_comap, LinearMap.mem_ker] at hv ⊢
    rw [pow_succ', mul_apply_eq_comp, hv, map_zero]
  rw [Submodule.mem_iSup_of_directed _ hmono.directed_le, Module.End.mem_maxGenEigenspace]
  refine exists_congr fun k => ?_
  rw [genKA_eq hT hmax hC, Submodule.mem_comap, LinearMap.mem_ker]

omit [IsAlgClosed K] in
/-- a common eigenvector of `A_{g₁}` (eigenvalue `ℓ_s(g₁)`) and `A_g` has `A_g`-eigenvalue `ℓ_s(g)` -/
theorem common_eig {n : ℕ} (ℓ : Fin n → D →ₗ[K] K) (d : Fin n → ℕ)
    (hchar : ∀ g : LinearMap.ker (T x),
      (CommutingOps.op hT hC g).charpoly = ∏ t, (X - Polynomial.C (ℓ t g.1)) ^ (2 * d t))
    (g₁ : LinearMap.ker (T x)) (hsep : ∀ t t', t ≠ t' → ℓ t g₁.1 ≠ ℓ t' g₁.1)
    (s : Fin n) (g : LinearMap.ker (T x)) (μ' : K) (v : Cm) (hv : v ≠ 0)
    (hA : CommutingOps.op hT hC g₁ v = ℓ s g₁.1 • v) (hB : CommutingOps.op hT hC g v = μ' • v) :
    μ' = ℓ s g.1 := by
  have hex : ∀ ε : ℕ, ∃ t : Fin n,
      ℓ s g₁.1 + (ε : K) * μ' = ℓ t g₁.1 + (ε : K) * ℓ t g.1 := by
    intro ε
    have hev : CommutingOps.op hT hC (g₁ + (ε : K) • g) v = (ℓ s g₁.1 + (ε : K) * μ') • v := by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hA, hB, smul_smul, add_smul]
    have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).1
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hev, hv⟩)
    rw [hchar, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff] at hroot
    obtain ⟨t, -, ht⟩ := hroot
    refine ⟨t, ?_⟩
    rw [eval_pow, eval_sub, eval_X, eval_C] at ht
    have h2 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero ht)
    rw [h2]
    simp [map_add, map_smul]
  choose f hf using hex
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h1 := hf a
  have h2 := hf b
  rw [← hfab] at h2
  have hab' : (a : K) - (b : K) ≠ 0 := sub_ne_zero.2 (fun h => hab (Nat.cast_injective h))
  have h3 : ((a : K) - (b : K)) * (μ' - ℓ (f a) g.1) = 0 := by linear_combination h1 - h2
  have h4 : μ' = ℓ (f a) g.1 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hab')
  have h5 : ℓ s g₁.1 = ℓ (f a) g₁.1 := by rw [h4] at h1; exact add_right_cancel h1
  have h6 : s = f a := by
    by_contra hne
    exact hsep _ _ hne h5
  rw [h4, ← h6]

end concrete

/-- **the line clause is the isotropy of `Q π L`** -/
theorem lines_iff {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hT : CommutingOps.IsAlt3 T) {x : D}
    (hmax : ∀ y, finrank K (LinearMap.range (T y)) ≤ finrank K (LinearMap.range (T x)))
    {Cm : Submodule K D} (hC : IsCompl (LinearMap.ker (T x)) Cm)
    {n : ℕ} (ℓ : Fin n → D →ₗ[K] K) (d : Fin n → ℕ)
    (hchar : ∀ g : LinearMap.ker (T x),
      (CommutingOps.op hT hC g).charpoly = ∏ t, (X - Polynomial.C (ℓ t g.1)) ^ (2 * d t))
    (g₁ : LinearMap.ker (T x)) (hsep : ∀ t t', t ≠ t' → ℓ t g₁.1 ≠ ℓ t' g₁.1)
    (s : Fin n) (hs : d s = 1) (L : Submodule K D) :
    (∃ e : D, ∀ q ∈ L, ∀ u ∈ jointA T x (ℓ s),
        (∀ u' ∈ jointA T x (ℓ s), T x (q - u) u' = 0) → ∃ c : K, u - c • e ∈ LinearMap.ker (T x)) ↔
      ∀ q ∈ L, ∀ q' ∈ L,
        T x (pencilQ (CommutingOps.op hT hC g₁) (fun t => ℓ t g₁.1) d s
              (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm q) : D)
            (pencilQ (CommutingOps.op hT hC g₁) (fun t => ℓ t g₁.1) d s
              (Cm.projectionOnto (LinearMap.ker (T x)) hC.symm q') : D) = 0 := by
  classical
  generalize hAdef : CommutingOps.op hT hC g₁ = A
  generalize hQdef : pencilQ A (fun t => ℓ t g₁.1) d s = Q
  generalize hπdef : Cm.projectionOnto (LinearMap.ker (T x)) hC.symm = π
  have hπl : ∀ v : Cm, π (v : D) = v := fun v => by
    rw [← hπdef]; exact Submodule.projectionOnto_apply_left _ v
  have hπ0 : ∀ u : D, π u = 0 ↔ u ∈ LinearMap.ker (T x) := fun u => by
    rw [← hπdef]; exact Submodule.projectionOnto_apply_eq_zero_iff _
  have hTπ : ∀ a b : D, T x a b = T x (π a : D) (π b : D) := fun a b => by
    rw [← hπdef]; exact Tx_proj2 hT hC a b
  have hch : A.charpoly = (X - C (ℓ s g₁.1)) ^ 2 *
      ∏ t ∈ Finset.univ.erase s, (X - C (ℓ t g₁.1)) ^ (2 * d t) := by
    rw [← hAdef, hchar g₁, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), hs]
  have hq : (∏ t ∈ Finset.univ.erase s, (X - C (ℓ t g₁.1)) ^ (2 * d t)).eval (ℓ s g₁.1) ≠ 0 := by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun t ht => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.2 (hsep s t (Finset.ne_of_mem_erase ht).symm))
  have hQM : ∀ v, Q v ∈ A.maxGenEigenspace (ℓ s g₁.1) := fun v => by
    rw [← hQdef]; exact Q_range_le A _ _ hch v
  have hQinj : ∀ v ∈ A.maxGenEigenspace (ℓ s g₁.1), Q v = 0 → v = 0 := fun v hv h0 => by
    rw [← hQdef] at h0; exact Q_inj A _ _ hq hv h0
  have hQsurj : ∀ w ∈ A.maxGenEigenspace (ℓ s g₁.1),
      ∃ v ∈ A.maxGenEigenspace (ℓ s g₁.1), Q v = w := fun w hw => by
    rw [← hQdef]; exact Q_surj A _ _ hch hq hw
  have hfin : finrank K (A.maxGenEigenspace (ℓ s g₁.1)) = 2 := finrank_M A _ _ hch hq
  have hsa : ∀ u v : Cm, T x (Q u : D) (v : D) = T x (u : D) (Q v : D) := fun u v => by
    rw [← hQdef, ← hAdef]
    exact aeval_selfAdj (CommutingOps.baseForm T x Cm) _ (CommutingOps.op_selfAdj hT hC g₁) _ u v
  have hnd : ∀ a : Cm, (∀ b : Cm, T x (a : D) (b : D) = 0) → a = 0 := fun a h =>
    LinearMap.ker_eq_bot'.1 (CommutingOps.ker_baseForm hT hC) a (LinearMap.ext h)
  have hJ : ∀ u, u ∈ jointA T x (ℓ s) ↔ π u ∈ A.maxGenEigenspace (ℓ s g₁.1) := by
    intro u
    rw [mem_jointA hT hmax hC, hπdef]
    constructor
    · intro h; rw [← hAdef]; exact h g₁
    · intro h g
      rw [← hAdef] at h
      exact maxGen_le_of_common _ (CommutingOps.op hT hC g)
        (CommutingOps.op_commute hT hmax hC g₁ g) _ (ℓ s g.1)
        (fun μ' v hv h1 h2 => common_eig hT hC ℓ d hchar g₁ hsep s g μ' v hv h1 h2) h
  have hclause : ∀ q u : D,
      (∀ u' ∈ jointA T x (ℓ s), T x (q - u) u' = 0) ↔ Q (π q) = Q (π u) := by
    intro q u
    constructor
    · intro h
      have h0 : Q (π (q - u)) = 0 := by
        apply hnd; intro b
        rw [hsa]
        have hb : ((Q b : Cm) : D) ∈ jointA T x (ℓ s) := by rw [hJ, hπl]; exact hQM b
        have h1 := h _ hb
        rw [hTπ, hπl] at h1; exact h1
      rw [map_sub, map_sub, sub_eq_zero] at h0; exact h0
    · intro h u' hu'
      obtain ⟨b, -, hb⟩ := hQsurj _ ((hJ u').1 hu')
      rw [hTπ, ← hb, ← hsa, map_sub, map_sub, h, sub_self, Submodule.coe_zero, map_zero,
        LinearMap.zero_apply]
  constructor
  · rintro ⟨e, he⟩
    have key : ∀ q ∈ L, ∃ α : K, Q (π q) = α • Q (π e) := by
      intro q hq
      obtain ⟨v, hvM, hv⟩ := hQsurj _ (hQM (π q))
      have hvJ : (v : D) ∈ jointA T x (ℓ s) := by rw [hJ, hπl]; exact hvM
      obtain ⟨α, hα⟩ := he q hq v hvJ ((hclause q v).2 (by rw [hπl, hv]))
      refine ⟨α, ?_⟩
      have h1 : π ((v : D) - α • e) = 0 := (hπ0 _).2 hα
      rw [map_sub, map_smul, hπl, sub_eq_zero] at h1
      rw [← hv, h1, map_smul]
    intro q hq q' hq'
    obtain ⟨α, hα⟩ := key q hq
    obtain ⟨β, hβ⟩ := key q' hq'
    rw [hα, hβ, Submodule.coe_smul, Submodule.coe_smul, map_smul, map_smul, LinearMap.smul_apply,
      hT.h23, smul_zero, smul_zero]
  · intro hiso
    have hNM : (L.map π).map Q ≤ A.maxGenEigenspace (ℓ s g₁.1) := by
      rintro _ ⟨a, -, rfl⟩; exact hQM a
    have hNiso : ∀ a ∈ (L.map π).map Q, ∀ b ∈ (L.map π).map Q, T x (a : D) (b : D) = 0 := by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ _ ⟨_, ⟨q', hq', rfl⟩, rfl⟩; exact hiso q hq q' hq'
    have hN1 : finrank K ((L.map π).map Q : Submodule K Cm) ≤ 1 := by
      by_contra hcon
      have hNeq : (L.map π).map Q = A.maxGenEigenspace (ℓ s g₁.1) :=
        Submodule.eq_of_le_of_finrank_le hNM (by omega)
      have hM0 : ∀ a ∈ A.maxGenEigenspace (ℓ s g₁.1), a = 0 := by
        intro a ha
        apply hQinj a ha
        apply hnd; intro b
        rw [hsa]; exact hNiso a (hNeq ▸ ha) _ (hNeq ▸ hQM b)
      have hbot : A.maxGenEigenspace (ℓ s g₁.1) = ⊥ := (Submodule.eq_bot_iff _).2 hM0
      rw [hbot, finrank_bot] at hfin; omega
    obtain ⟨f, hf⟩ := finrank_le_one_iff.1 hN1
    obtain ⟨e₀, he₀M, he₀⟩ := hQsurj _ (hNM f.2)
    refine ⟨(e₀ : D), fun q hq u hu hcl => ?_⟩
    obtain ⟨α, hα⟩ := hf ⟨Q (π q), Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hq)⟩
    refine ⟨α, ?_⟩
    have h1 : Q (π u - α • e₀) = 0 := by
      rw [map_sub, map_smul, he₀, ← (hclause q u).1 hcl, sub_eq_zero]
      exact (congrArg Subtype.val hα).symm
    have h2 := hQinj _ (Submodule.sub_mem _ ((hJ u).1 hu) (Submodule.smul_mem _ α he₀M)) h1
    rw [← hπ0, map_sub, map_smul, hπl]; exact h2


end OrbTrans

end S45

end Circle
