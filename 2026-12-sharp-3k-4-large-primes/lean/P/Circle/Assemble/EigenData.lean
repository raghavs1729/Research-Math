import P.Circle.Active
import P.Linalg.Specialize
import P.Commuting.Trilinear
import P.Commuting.Factors

/-!
# Circle/Assemble/EigenData — joint eigenform data exist at the generic point

Every section 4 statement of the plan takes an `EigenData T` (B3.10, commuting.md (1) squared) as an argument; no
outline statement says that one exists and no argument constructs one. `exists_eigenData` does, for every trio, from
the linear factors of an alternating trilinear form (`CommutingOps.exists_linear_factors`, B2.17) over the
algebraic closure of `ℂ(z, x)`.

The first part (namespace `Circle.AssembleGen`) is the file `P/S45/GenericOps.lean` with the two
names `gram`, `rank_gram_basis` replaced by the Pfaffian block's current names `altGram`, `rank_altGram_basis`: the
file does not compile next to the current Pfaffian and Commuting files.
-/

open Matrix Module
noncomputable section

namespace Circle

namespace AssembleGen

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (F : Type*) [Field F] [Algebra (Kzx m₁ m₂ m₃) F]

/-- `τ_z` over `F` -/
def T3 : (Idx m₁ m₂ m₃ → F) →ₗ[F] (Idx m₁ m₂ m₃ → F) →ₗ[F] (Idx m₁ m₂ m₃ → F) →ₗ[F] F where
  toFun a := Matrix.toLinearMap₂' F (contract (T.tauZ (zF F T)) a)
  map_add' a b := by
    rw [← map_add]; congr 1; ext v w
    simp only [contract, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext v w
    simp only [contract, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem T3_apply (a b c : Idx m₁ m₂ m₃ → F) :
    T3 T F a b c = b ⬝ᵥ contract (T.tauZ (zF F T)) a *ᵥ c :=
  Matrix.toLinearMap₂'_apply' _ _ _

theorem T3_eq_tauF (a b c : Idx m₁ m₂ m₃ → F) : T3 T F a b c = tauF F T a b c := by
  rw [T3_apply, tauF]
  simp only [dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

theorem T3_single (a : Idx m₁ m₂ m₃ → F) (i j : Idx m₁ m₂ m₃) :
    T3 T F a (Pi.single i 1) (Pi.single j 1) = contract (T.tauZ (zF F T)) a i j := by
  rw [T3_apply]; simp

theorem T3_swap23 (a b c : Idx m₁ m₂ m₃ → F) : T3 T F a c b = -T3 T F a b c := by
  rw [T3_apply, T3_apply, dotProduct_mulVec, ← mulVec_transpose, Trio.tauZ, contract_transpose,
    neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem T3_isAlt3 [CharZero F] : CommutingOps.IsAlt3 (T3 T F) where
  h23 a b := self_eq_neg.1 (T3_swap23 T F a b b)
  h12 a b := by
    refine self_eq_neg.1 ?_
    have h : ∀ u v w : Idx m₁ m₂ m₃, T.tauZ (zF F T) u v w = -T.tauZ (zF F T) v u w :=
      fun u v w => altExtend_swap12 _ u v w
    rw [T3_eq_tauF, tauF]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [h j i k]; ring

theorem mem_ker_T3 (h : Idx m₁ m₂ m₃ → F) :
    h ∈ LinearMap.ker (T3 T F (xF F T)) ↔ h ∈ kerF F T := by
  rw [LinearMap.mem_ker, kerF, LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro h0
    funext i
    have h1 := T3_swap23 T F (xF F T) h (Pi.single i 1)
    rw [h0, LinearMap.zero_apply, neg_zero, T3_apply, single_dotProduct, one_mul] at h1
    exact h1
  · intro h0
    ext c
    have h1 := T3_swap23 T F (xF F T) (Pi.single c 1) h
    rw [T3_apply (b := Pi.single c 1), h0, dotProduct_zero, neg_zero] at h1
    simpa using h1

theorem finrank_range_T3 (a : Idx m₁ m₂ m₃ → F) :
    finrank F (LinearMap.range (T3 T F a)) = (contract (T.tauZ (zF F T)) a).rank := by
  classical
  rw [← CommutingOps.rank_altGram_basis (T3 T F a) (Pi.basisFun F _)]
  congr 1
  ext i j
  simp only [altGram, of_apply, Pi.basisFun_apply]
  exact T3_single T F a i j

theorem zF_ne_zero : zF F T ≠ 0 := by
  rw [zF, Ne, map_eq_zero]
  intro h0
  have h1 : (MvPolynomial.X (none : ZX m₁ m₂ m₃) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 :=
    IsFractionRing.injective _ (Kzx m₁ m₂ m₃) (by rw [map_zero]; exact h0)
  exact MvPolynomial.X_ne_zero _ h1

/-- specialization `z ↦ z`, `x ↦ y` of the polynomial contraction -/
def spec (y : Idx m₁ m₂ m₃ → F) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* F :=
  MvPolynomial.eval₂Hom ((algebraMap (Kzx m₁ m₂ m₃) F).comp (algebraMap ℂ (Kzx m₁ m₂ m₃)))
    fun o => o.elim (zF F T) y

theorem Mpoly_spec (y : Idx m₁ m₂ m₃ → F) :
    T.Mpoly.map (spec T F y) = (zF F T ^ T.Nbig.toNat) • contract (T.tauZ (zF F T)) y := by
  have hz := zF_ne_zero T F
  ext v w
  simp only [map_apply, Trio.Mpoly, of_apply, map_sum, map_mul, Matrix.smul_apply, contract,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := map_altExtendR ((spec T F y : _ →+* F) : _ →+ F)
    (fun i j k => (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ^ T.expo i j k) u v w
  have h2 : (spec T F y) (altExtendR (fun i j k =>
      (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ^ T.expo i j k) u v w) =
      zF F T ^ T.Nbig.toNat * T.tauZ (zF F T) u v w := by
    refine h1.trans ?_
    rw [Trio.tauZ, ← altExtendR_eq, ← altExtendR_mul]
    congr 1
    funext i j k
    show spec T F y (MvPolynomial.X none ^ T.expo i j k) = _
    rw [map_pow, spec, MvPolynomial.eval₂Hom_X']
    show zF F T ^ T.expo i j k = _
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz, T.expo_cast,
      Int.toNat_of_nonneg T.Nbig_nonneg, sub_eq_add_neg]
  rw [h2, spec, MvPolynomial.eval₂Hom_X']
  show y u * _ = _
  ring

theorem omega_eq_map : contract (T.tauZ (zF F T)) (xF F T) =
    (omegaGen T).map (algebraMap (Kzx m₁ m₂ m₃) F) := by
  have h : ∀ u v w : Idx m₁ m₂ m₃, T.tauZ (zF F T) u v w =
      algebraMap (Kzx m₁ m₂ m₃) F (T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u v w) := by
    intro u v w
    rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;>
      simp [Trio.tauZ, altExtend, zF]
  ext v w
  simp only [contract, map_apply, omegaGen, map_sum, map_mul, h, xF]

theorem contract_toF (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (v w : Idx m₁ m₂ m₃) :
    contract (T.tauZ (zF F T)) (fun a => algebraMap _ F (h a)) v w =
      algebraMap (Kzx m₁ m₂ m₃) F (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h v w) := by
  have h' : ∀ u v w : Idx m₁ m₂ m₃, T.tauZ (zF F T) u v w =
      algebraMap (Kzx m₁ m₂ m₃) F (T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u v w) := by
    intro u v w
    rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;>
      simp [Trio.tauZ, altExtend, zF]
  simp only [contract, map_sum, map_mul, h']

/-- the generic contraction has maximal rank -/
theorem T3_maximal (y : Idx m₁ m₂ m₃ → F) : finrank F (LinearMap.range (T3 T F y)) ≤
    finrank F (LinearMap.range (T3 T F (xF F T))) := by
  rw [finrank_range_T3, finrank_range_T3]
  obtain ⟨r, c, hrc⟩ := exists_submatrix_det_ne_zero (contract (T.tauZ (zF F T)) y)
  apply le_rank_of_submatrix_det_ne_zero _ r c
  intro h0
  have hz := pow_ne_zero T.Nbig.toNat (zF_ne_zero T F)
  have hinj : Function.Injective (spec T F (xF F T)) := by
    have : spec T F (xF F T) = (algebraMap (Kzx m₁ m₂ m₃) F).comp
        (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [spec, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply]
        rfl
      · intro o
        rw [spec, MvPolynomial.eval₂Hom_X']
        rcases o with _ | a <;> rfl
    rw [this]
    exact (algebraMap (Kzx m₁ m₂ m₃) F).injective.comp (IsFractionRing.injective _ _)
  have key : ∀ y', spec T F y' (T.Mpoly.submatrix r c).det =
      (zF F T ^ T.Nbig.toNat) ^ (contract (T.tauZ (zF F T)) y).rank *
        ((contract (T.tauZ (zF F T)) y').submatrix r c).det := by
    intro y'
    have h1 : (T.Mpoly.submatrix r c).map (spec T F y') =
        (zF F T ^ T.Nbig.toNat) • (contract (T.tauZ (zF F T)) y').submatrix r c := by
      rw [← submatrix_map, Mpoly_spec]; rfl
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, det_smul, Fintype.card_fin]
  have h2 := key (xF F T)
  rw [h0, mul_zero] at h2
  have h3 := hinj (h2.trans (map_zero _).symm)
  have h4 := key y
  rw [h3, map_zero] at h4
  exact mul_ne_zero (pow_ne_zero _ hz) hrc h4.symm

/-- the rank does not change under a field extension -/
theorem rank_map_field {K L : Type*} [Field K] [Field L] (f : K →+* L) {p q : Type*} [Fintype p]
    [Fintype q] (A : Matrix p q K) : (A.map f).rank = A.rank := by
  apply le_antisymm
  · obtain ⟨r, c, h⟩ := exists_submatrix_det_ne_zero (A.map f)
    refine le_rank_of_submatrix_det_ne_zero A r c fun h0 => h ?_
    rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · obtain ⟨r, c, h⟩ := exists_submatrix_det_ne_zero A
    refine le_rank_of_submatrix_det_ne_zero (A.map f) r c ?_
    rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero f).2 h

/-- rational parametrization of `kerF` -/
theorem exists_kernel_param : ∃ (p : ℕ) (V : Matrix (Idx m₁ m₂ m₃) (Fin p) (Kzx m₁ m₂ m₃)),
    (∀ c, V *ᵥ c ∈ Hgen T) ∧
    ∀ h, h ∈ kerF F T ↔ ∃ c, h = V.map (algebraMap (Kzx m₁ m₂ m₃) F) *ᵥ c := by
  classical
  let b := finBasis (Kzx m₁ m₂ m₃) (Hgen T)
  let V : Matrix (Idx m₁ m₂ m₃) (Fin (finrank (Kzx m₁ m₂ m₃) (Hgen T))) (Kzx m₁ m₂ m₃) :=
    Matrix.of fun a i => (b i : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) a
  have hV : ∀ c, V *ᵥ c = ((∑ i, c i • b i : Hgen T) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) := by
    intro c; funext a
    simp [V, mulVec, dotProduct, mul_comm]
  have hVr : V.rank = finrank (Kzx m₁ m₂ m₃) (Hgen T) := by
    rw [← rank_transpose]
    have : LinearIndependent (Kzx m₁ m₂ m₃) Vᵀ.row :=
      b.linearIndependent.map' (Hgen T).subtype (Submodule.ker_subtype _)
    rw [this.rank_matrix, Fintype.card_fin]
  have hle : LinearMap.range (V.map (algebraMap (Kzx m₁ m₂ m₃) F)).mulVecLin ≤ kerF F T := by
    rintro _ ⟨c, rfl⟩
    rw [kerF, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, omega_eq_map, mulVec_mulVec,
      ← Matrix.map_mul]
    have : omegaGen T * V = 0 := by
      ext a i
      have h1 := congrFun (LinearMap.mem_ker.1 (b i).2) a
      exact h1
    rw [this]
    ext a; simp
  have heq : LinearMap.range (V.map (algebraMap (Kzx m₁ m₂ m₃) F)).mulVecLin = kerF F T := by
    apply Submodule.eq_of_le_of_finrank_le hle
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (contract (T.tauZ (zF F T)) (xF F T)).mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (omegaGen T).mulVecLin
    have h3 : (contract (T.tauZ (zF F T)) (xF F T)).rank = (omegaGen T).rank := by
      rw [omega_eq_map, rank_map_field]
    have h4 : (V.map (algebraMap (Kzx m₁ m₂ m₃) F)).rank = V.rank := rank_map_field _ _
    rw [finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at h1 h2
    change (contract (T.tauZ (zF F T)) (xF F T)).rank + finrank F (kerF F T) = Fintype.card (Idx m₁ m₂ m₃) at h1
    change (omegaGen T).rank + finrank (Kzx m₁ m₂ m₃) (Hgen T) = Fintype.card (Idx m₁ m₂ m₃) at h2
    rw [finrank_range_mulVecLin]
    omega
  refine ⟨_, V, fun c => by rw [hV]; exact Submodule.coe_mem _, fun h => ?_⟩
  rw [← heq, LinearMap.mem_range]
  simp only [mulVecLin_apply, eq_comm]

end AssembleGen

end Circle

/-! ## The eigenform data -/

namespace CirclePlan.Assemble

open Circle Circle.AssembleGen CommutingOps Matrix Module

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **joint eigenform data exist** -/
theorem exists_eigenData (T : Trio m₁ m₂ m₃) : Nonempty (EigenData T) := by
  classical
  have hcz : CharZero (Kzx m₁ m₂ m₃) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (Kzx m₁ m₂ m₃)).injective
  have hcz' : CharZero 𝕂 := charZero_of_injective_algebraMap (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective
  have hT := T3_isAlt3 T 𝕂
  obtain ⟨n, lam, d, hinj, -, hx, hd, hpf, -, -⟩ := exists_linear_factors hT (T3_maximal T 𝕂)
  have hrk : finrank 𝕂 (LinearMap.range (T3 T 𝕂 (xF 𝕂 T))) = (omegaGen T).rank := by
    rw [finrank_range_T3, omega_eq_map, rank_map_field]
  -- rational kernel vectors are kernel vectors
  have hmem : ∀ h ∈ Hgen T, toBar h ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := by
    intro h hh
    rw [mem_ker_T3, kerF, LinearMap.mem_ker, mulVecLin_apply, omega_eq_map]
    have h0 : omegaGen T *ᵥ h = 0 := LinearMap.mem_ker.1 hh
    funext i
    have h1 := congrArg (algebraMap (Kzx m₁ m₂ m₃) 𝕂) (congrFun h0 i)
    simpa [mulVec, dotProduct, toBar, map_sum] using h1
  -- extensions of the linear forms to the whole space
  choose L hL using fun s => LinearMap.exists_extend (lam s)
  have hLs : ∀ s (h : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))), L s h = lam s h := fun s h =>
    LinearMap.congr_fun (hL s) h
  refine ⟨{ n := n, lam := L, d := d, distinct := ?_, at_x := ?_, sum_d := ?_, factor := ?_ }⟩
  · intro s s' hss
    by_contra hcon
    push Not at hcon
    refine hss (hinj (LinearMap.ext fun h => ?_))
    obtain ⟨p, V, hV, hker⟩ := exists_kernel_param T 𝕂
    obtain ⟨c, hc⟩ := (hker h).1 ((mem_ker_T3 T 𝕂 _).1 h.2)
    have hsum : (h : Idx m₁ m₂ m₃ → 𝕂) = ∑ k, c k • toBar (V *ᵥ Pi.single k 1) := by
      rw [hc]; funext v
      simp [mulVec, dotProduct, toBar, mul_comm]
    rw [← hLs, ← hLs, hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, hcon _ (hV _)]
  · intro s
    have h1 := hx s
    rw [← hLs] at h1
    exact h1
  · rw [← hrk, ← hd, Finset.mul_sum]
  · intro J hJ h hh
    have hcard : J.card = finrank 𝕂 (LinearMap.range (T3 T 𝕂 (xF 𝕂 T))) := by rw [hJ, hrk]
    let q : Fin J.card ≃ J := J.equivFin.symm
    let e : Fin J.card → (Idx m₁ m₂ m₃ → 𝕂) := fun i => Pi.single (q i).1 1
    have halt : ∀ y, (altGram (T3 T 𝕂 y) e).IsAltMat := fun y =>
      ⟨fun i => hT.h23 y _, fun i j => alt_swap' (hT.h23 y) _ _⟩
    have h1 := congrArg (· ^ 2) (hpf ⟨toBar h, hmem h hh⟩ hcard e)
    simp only [mul_pow] at h1
    rw [pf_sq (halt _), pf_sq (halt _), ← Finset.prod_pow] at h1
    have e1 : altGram (T3 T 𝕂 (toBar h)) e = (of fun a b : J =>
        algebraMap _ 𝕂 (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1)).submatrix q q := by
      ext i j
      exact (T3_single T 𝕂 _ _ _).trans (contract_toF T 𝕂 h _ _)
    have e2 : altGram (T3 T 𝕂 (xF 𝕂 T)) e = (of fun a b : J =>
        algebraMap _ 𝕂 (omegaGen T a.1 b.1)).submatrix q q := by
      ext i j
      refine (T3_single T 𝕂 _ _ _).trans ?_
      rw [omega_eq_map]; rfl
    rw [e1, e2, det_submatrix_equiv_self, det_submatrix_equiv_self] at h1
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← hLs, ← pow_mul, mul_comm (d s) 2]

end CirclePlan.Assemble
