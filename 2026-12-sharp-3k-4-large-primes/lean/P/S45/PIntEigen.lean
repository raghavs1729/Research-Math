-- DRAFT: never compiled (argument stopped on the owner's rule). Nothing here is claimed proved.
import P.S45.PIntDefs
import P.S45.JointDecomp

/-!
# S45/PIntEigen — `EigenRoot`: eigenvalues of a matrix representing `A_h` over a field `L ⊇ ℂ(z,x)`

`det_opL`: `det A_h = ∏ λ_s(h)^{2 d_s}` on `kerF L T` (the analogue over `L` of `S45.det_op`; rational case by applying
`κ` to `EigenData.factor`, then a polynomial identity on the rational parametrization of the kernel).
`eigenRoot`: if `ω M = τ(h)` with `h ∈ ker ω`, then `M` represents `A_h`, preserves `ker ω`, and `λ_s(h)` is an
eigenvalue of `A_h` on a complement when `d_s ≠ 0`; hence `det (M − λ_s(h)) = 0`.
-/

open Matrix Module CommutingOps Circle Circle.S45

noncomputable section

namespace Circle.S45.PInt

theorem lamL_alg {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) {L : Type} [Field L]
    [Algebra (Kzx m₁ m₂ m₃) L] (κ : Kbar m₁ m₂ m₃ →+* L)
    (hκ : ∀ y : Kzx m₁ m₂ m₃, κ (algebraMap _ (Kbar m₁ m₂ m₃) y) = algebraMap _ L y)
    (s : Fin ED.n) (h : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) :
    lamL ED κ s (fun a => algebraMap (Kzx m₁ m₂ m₃) L (h a)) = κ (ED.lam s (toBar h)) := by
  rw [LinearMap.pi_apply_eq_sum_univ (ED.lam s) (toBar h), map_sum, lamL]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, map_mul, toBar, hκ]

theorem lamL_sub_smul {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) {L : Type} [Field L]
    (κ : Kbar m₁ m₂ m₃ →+* L) (s : Fin ED.n) (c : L) (h x : Idx m₁ m₂ m₃ → L) :
    lamL ED κ s (h - c • x) = lamL ED κ s h - c * lamL ED κ s x := by
  simp only [lamL, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

theorem lamL_sum_smul {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) {L : Type} [Field L]
    (κ : Kbar m₁ m₂ m₃ →+* L) (s : Fin ED.n) {p : ℕ} (c : Fin p → L)
    (vb : Fin p → Idx m₁ m₂ m₃ → L) :
    lamL ED κ s (∑ k, c k • vb k) = ∑ k, c k * lamL ED κ s (vb k) := by
  simp only [lamL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

theorem lamL_xF {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) {L : Type} [Field L]
    [Algebra (Kzx m₁ m₂ m₃) L] (κ : Kbar m₁ m₂ m₃ →+* L)
    (hκ : ∀ y : Kzx m₁ m₂ m₃, κ (algebraMap _ (Kbar m₁ m₂ m₃) y) = algebraMap _ L y)
    (s : Fin ED.n) : lamL ED κ s (xF L T) = 1 := by
  rw [show xF L T = fun a => algebraMap (Kzx m₁ m₂ m₃) L (genPt (some a)) from rfl,
    lamL_alg ED κ hκ, ED.at_x, map_one]

/-- `det A_h = ∏ λ_s(h)^{2 d_s}` on `kerF L T` -/
theorem det_opL {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T) {L : Type} [Field L] [CharZero L]
    [Algebra (Kzx m₁ m₂ m₃) L] (κ : Kbar m₁ m₂ m₃ →+* L)
    (hκ : ∀ y : Kzx m₁ m₂ m₃, κ (algebraMap _ (Kbar m₁ m₂ m₃) y) = algebraMap _ L y)
    (hT : IsAlt3 (T3 T L)) {C : Submodule L (Idx m₁ m₂ m₃ → L)}
    (hC : IsCompl (LinearMap.ker (T3 T L (xF L T))) C) (h : LinearMap.ker (T3 T L (xF L T))) :
    LinearMap.det (CommutingOps.op hT hC h) =
      ∏ s, lamL ED κ s (h : Idx m₁ m₂ m₃ → L) ^ (2 * ED.d s) := by
  classical
  have hspan : Submodule.span L (Set.range fun i : Idx m₁ m₂ m₃ =>
      (Pi.single i 1 : Idx m₁ m₂ m₃ → L)) = ⊤ := by
    have h0 := (Pi.basisFun L (Idx m₁ m₂ m₃)).span_eq
    rwa [show (⇑(Pi.basisFun L (Idx m₁ m₂ m₃)) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L) =
      fun i => Pi.single i 1 from funext fun i => Pi.basisFun_apply L _ i] at h0
  have hmin := exists_minor hT (T3_maximal T L) hC _ hspan
  obtain ⟨κ', hκ', hκd, a, ha, hcard, hdet0, hdet⟩ := hmin
  simp only [T3_single] at hdet0 hdet
  set M0 : Matrix κ' κ' L := of fun i j => contract (T.tauZ (zF L T)) (xF L T) (a i) (a j)
  -- the rational case
  have hrat : ∀ h ∈ Hgen T, (of fun i j : κ' =>
      contract (T.tauZ (zF L T)) (fun v => algebraMap (Kzx m₁ m₂ m₃) L (h v)) (a i) (a j)).det =
        M0.det * ∏ s, lamL ED κ s (fun v => algebraMap (Kzx m₁ m₂ m₃) L (h v)) ^ (2 * ED.d s) := by
    intro h hh
    have hJ : (Finset.univ.image a).card = (omegaGen T).rank := by
      rw [Finset.card_image_of_injective _ ha, Finset.card_univ, hcard, finrank_range_T3,
        omega_eq_map, rank_map_field]
    have h1 := ED.factor _ hJ h hh
    let q : κ' ≃ (Finset.univ.image a : Finset (Idx m₁ m₂ m₃)) :=
      Equiv.ofBijective (fun i => ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩)
        ⟨fun i j hij => ha (congrArg Subtype.val hij), fun ⟨v, hv⟩ => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
          exact ⟨i, rfl⟩⟩
    rw [← det_submatrix_equiv_self q, ← det_submatrix_equiv_self q] at h1
    have e1 : (of fun i j : κ' => contract (T.tauZ (zF L T))
          (fun v => algebraMap (Kzx m₁ m₂ m₃) L (h v)) (a i) (a j)) =
        κ.mapMatrix ((of fun u v : (Finset.univ.image a : Finset (Idx m₁ m₂ m₃)) =>
          algebraMap _ (Kbar m₁ m₂ m₃)
            (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h u.1 v.1)).submatrix q q) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, map_apply, submatrix_apply, of_apply, hκ]
      exact contract_toF T L h _ _
    have e2 : M0 = κ.mapMatrix ((of fun u v : (Finset.univ.image a : Finset (Idx m₁ m₂ m₃)) =>
          algebraMap _ (Kbar m₁ m₂ m₃) (omegaGen T u.1 v.1)).submatrix q q) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, map_apply, submatrix_apply, of_apply, hκ]
      show contract (T.tauZ (zF L T)) (xF L T) (a i) (a j) = _
      rw [omega_eq_map]; rfl
    rw [e1, e2, ← RingHom.map_det, ← RingHom.map_det, h1, map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_pow, lamL_alg ED κ hκ]
  -- density
  obtain ⟨p, V, hV, hker⟩ := exists_kernel_param T L
  let vb : Fin p → Idx m₁ m₂ m₃ → L := fun k v => algebraMap _ L (V v k)
  have hsum : ∀ c : Fin p → L, V.map (algebraMap (Kzx m₁ m₂ m₃) L) *ᵥ c = ∑ k, c k • vb k := by
    intro c; funext v
    simp [mulVec, dotProduct, vb, mul_comm]
  let P1 : MvPolynomial (Fin p) L := (of fun i j : κ' => ∑ k, MvPolynomial.X k *
    MvPolynomial.C (contract (T.tauZ (zF L T)) (vb k) (a i) (a j))).det
  let P2 : MvPolynomial (Fin p) L := MvPolynomial.C M0.det *
    ∏ s, (∑ k, MvPolynomial.X k * MvPolynomial.C (lamL ED κ s (vb k))) ^ (2 * ED.d s)
  have e1 : ∀ c, MvPolynomial.eval c P1 =
      (of fun i j : κ' => contract (T.tauZ (zF L T)) (∑ k, c k • vb k) (a i) (a j)).det := by
    intro c
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    rw [← T3_single, map_sum]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, T3_single, smul_eq_mul]
  have e2 : ∀ c, MvPolynomial.eval c P2 =
      M0.det * ∏ s, lamL ED κ s (∑ k, c k • vb k) ^ (2 * ED.d s) := by
    intro c
    simp only [P2, map_mul, map_prod, map_pow, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C,
      lamL_sum_smul]
  have : Infinite (Kzx m₁ m₂ m₃) :=
    Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))
  have hP : P1 = P2 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap (Kzx m₁ m₂ m₃) L))
      (fun _ => Set.infinite_range_of_injective (algebraMap (Kzx m₁ m₂ m₃) L).injective) fun c hc => ?_
    choose c0 hc0 using fun k => hc k (Set.mem_univ k)
    rw [e1, e2]
    have : ∑ k, c k • vb k = fun v => algebraMap (Kzx m₁ m₂ m₃) L ((V *ᵥ c0) v) := by
      rw [← hsum]; funext v
      simp [mulVec, dotProduct, ← hc0, map_sum]
    rw [this]
    exact hrat _ (hV c0)
  obtain ⟨c, hc⟩ := (hker h).1 ((mem_ker_T3 T L _).1 h.2)
  have h1 := congrArg (MvPolynomial.eval c) hP
  rw [e1, e2, ← hsum, ← hc, hdet h, mul_comm] at h1
  exact mul_left_cancel₀ hdet0 h1

/-- eigenvalues of a matrix representing `A_h` -/
theorem eigenRoot : EigenRoot := by
  classical
  intro m₁ m₂ m₃ T ED L _ _ _ κ hκ h hh M hM s hds
  have hT := T3_isAlt3 T L
  have hmax := T3_maximal T L
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T L (xF L T)))
  -- `M` represents `A_h`
  have hrep : ∀ u, T3 T L (xF L T) (M *ᵥ u) = T3 T L h u := by
    intro u
    refine LinearMap.ext fun v => ?_
    rw [T3_swap23 T L (xF L T) v (M *ᵥ u), T3_swap23 T L h v u, T3_apply, T3_apply, mulVec_mulVec, hM]
  -- `M` preserves the kernel
  have hpres : ∀ n ∈ kerF L T, M *ᵥ n ∈ kerF L T := by
    intro n hn
    rw [← mem_ker_T3, LinearMap.mem_ker, hrep]
    refine LinearMap.ext fun u => ?_
    exact (kills hT hmax ⟨_, (mem_ker_T3 T L _).2 hh⟩ u n ((mem_ker_T3 T L n).2 hn)).2
  set lam := lamL ED κ s h
  -- the eigenvector on the complement
  obtain ⟨c, hc0, hc⟩ : ∃ c : C, c ≠ 0 ∧
      op hT hC ⟨h, (mem_ker_T3 T L h).2 hh⟩ c = lam • c := by
    set hk : LinearMap.ker (T3 T L (xF L T)) := ⟨h, (mem_ker_T3 T L h).2 hh⟩
    set hx : LinearMap.ker (T3 T L (xF L T)) :=
      ⟨xF L T, by rw [LinearMap.mem_ker]; exact LinearMap.ext fun v => hT.h12 (xF L T) v⟩
    have hdet := det_opL ED κ hκ hT hC (hk - lam • hx)
    have hz : ∏ t, lamL ED κ t ((hk - lam • hx : LinearMap.ker (T3 T L (xF L T))) :
        Idx m₁ m₂ m₃ → L) ^ (2 * ED.d t) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      have : lamL ED κ s ((hk - lam • hx : LinearMap.ker (T3 T L (xF L T))) :
          Idx m₁ m₂ m₃ → L) = 0 := by
        simp only [Submodule.coe_sub, Submodule.coe_smul, hk, hx]
        rw [lamL_sub_smul, lamL_xF ED κ hκ, mul_one, sub_self]
      rw [this, zero_pow (by omega)]
    rw [hz, map_sub, map_smul, op_self] at hdet
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (bot_lt_iff_ne_bot.1 (LinearMap.bot_lt_ker_of_det_eq_zero hdet))
    refine ⟨c, hc0, ?_⟩
    have := LinearMap.mem_ker.1 hc
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at this
    exact sub_eq_zero.1 this
  -- `M c - λ c ∈ H`
  have h1 : M *ᵥ (c : Idx m₁ m₂ m₃ → L) - lam • (c : Idx m₁ m₂ m₃ → L) ∈ kerF L T := by
    rw [← mem_ker_T3, LinearMap.mem_ker, map_sub, map_smul, hrep]
    have hop := op_spec' hT hmax hC ⟨h, (mem_ker_T3 T L h).2 hh⟩ c
    rw [hc, Submodule.coe_smul, map_smul] at hop
    show T3 T L h ↑c - lam • T3 T L (xF L T) ↑c = 0
    rw [← hop, sub_self]
  by_contra hne
  set N := M - lam • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L)
  have hinj : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hne))
  have hmaps : ∀ n ∈ kerF L T, N *ᵥ n ∈ kerF L T := fun n hn => by
    rw [show N *ᵥ n = M *ᵥ n - lam • n by simp [N, sub_mulVec, smul_mulVec]]
    exact Submodule.sub_mem _ (hpres n hn) (Submodule.smul_mem _ _ hn)
  let R : kerF L T →ₗ[L] kerF L T := N.mulVecLin.restrict (p := kerF L T) (q := kerF L T) hmaps
  have hRi : Function.Injective R := fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab))
  obtain ⟨n, hn⟩ := (LinearMap.injective_iff_surjective.1 hRi) ⟨_, h1⟩
  have hn' : N *ᵥ (n : Idx m₁ m₂ m₃ → L) = N *ᵥ (c : Idx m₁ m₂ m₃ → L) := by
    have h2 : N *ᵥ (n : Idx m₁ m₂ m₃ → L) = M *ᵥ (c : Idx m₁ m₂ m₃ → L) - lam • (c : Idx m₁ m₂ m₃ → L) :=
      congrArg Subtype.val hn
    rw [h2]; simp [N, sub_mulVec, smul_mulVec]
  have hcn := hinj hn'
  have hcmem : (c : Idx m₁ m₂ m₃ → L) ∈ LinearMap.ker (T3 T L (xF L T)) := by
    rw [mem_ker_T3, ← hcn]; exact n.2
  apply hc0
  exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ hcmem c.2)

end Circle.S45.PInt

#print axioms Circle.S45.PInt.eigenRoot
