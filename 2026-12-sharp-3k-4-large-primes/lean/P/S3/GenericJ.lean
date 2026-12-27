import P.S3.Phi
import P.S3.Principal

/-!
# Choice of the eliminated block `J` (B3.1, focallocus.md l.33–36)

* `restrictRank_eq_rank_NR`: the rank of `ι_v S` restricted to `E` is the rank of the
  non-representative block of `Bmᵀ ι_v S Bm` (the non-representative columns of `Bm` are a basis
  of `E`);
* `exists_generic_J`: a set `J` of `2k` non-representatives and a nonzero polynomial `c₁` such that
  the `J`-block of `N(0, projE' x, 0) = Bmᵀ ι_{projE' x} S Bm` is nonsingular whenever `c₁(x) ≠ 0`.
-/

open Matrix MvPolynomial Circle Fuchs

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

/-- the non-representative block -/
def blkNR (N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) :
    Matrix {a // ¬ IsRep hn a} {a // ¬ IsRep hn a} ℂ :=
  N.submatrix Subtype.val Subtype.val

theorem one_add_Nmat_mul_Bm : (1 + Nmat hn) * Bm hn = 1 := by
  rw [Bm, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Nmat_sq]; abel

theorem restrictRank_eq_rank_NR (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) :
    restrictRank M zeroSum = (blkNR hn ((Bm hn)ᵀ * M * Bm hn)).rank := by
  classical
  set G : Matrix (Idx m₁ m₂ m₃) {a // ¬ IsRep hn a} ℂ := (Bm hn).submatrix id Subtype.val
  set H : Matrix {a // ¬ IsRep hn a} (Idx m₁ m₂ m₃) ℂ := (1 + Nmat hn).submatrix Subtype.val id
  -- extension by zero at the representatives
  set ext : ({a // ¬ IsRep hn a} → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun w a =>
    if h : IsRep hn a then 0 else w ⟨a, h⟩
  have hG : ∀ w, G *ᵥ w = Bm hn *ᵥ ext w := by
    intro w; funext a
    simp only [mulVec, dotProduct, G, submatrix_apply, id, ext]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun c => IsRep hn c)]
    have e1 : ∑ c : {c // IsRep hn c}, Bm hn a c * (if h : IsRep hn c then 0 else w ⟨c, h⟩) = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [c.2]
    rw [e1, zero_add]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [c.2]
  have hrep : ∀ w l, ext w (rep hn l) = 0 := fun w l => by simp [ext, isRep_rep]
  have h1 : ∀ y, (G * H) *ᵥ y ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
    intro y
    rw [← mulVec_mulVec, hG]
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
    intro l; rw [listSum_Bm, hrep]
  have h2 : ∀ y ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), (G * H) *ᵥ y = y := by
    intro y hy
    set x := (1 + Nmat hn) *ᵥ y
    have hBx : Bm hn *ᵥ x = y := by rw [mulVec_mulVec, Bm_mul_inv, one_mulVec]
    have hx0 : ∀ l, x (rep hn l) = 0 := fun l => by
      rw [← listSum_Bm hn x l, hBx]
      exact (Submodule.mem_iInf _).mp hy l
    have hxe : ext (H *ᵥ y) = x := by
      funext a
      by_cases h : IsRep hn a
      · simp only [ext, h, dite_true]
        rw [h, hx0]
      · simp only [ext, h, dite_false, H, mulVec, dotProduct, submatrix_apply, id, x]
    rw [← mulVec_mulVec, hG, hxe, hBx]
  rw [restrictRank_eq_rank M _ (G * H) h1 h2]
  have hX : Gᵀ * M * G = blkNR hn ((Bm hn)ᵀ * M * Bm hn) := by
    ext a b; simp [blkNR, G, Matrix.mul_apply, transpose_apply]
  have hHG : H * G = 1 := by
    have := one_add_Nmat_mul_Bm hn
    ext a b
    have e := congrFun (congrFun this a.1) b.1
    rw [Matrix.mul_apply] at e
    rw [Matrix.mul_apply]
    simp only [H, G, submatrix_apply, id]
    rw [e, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  have e1 : (G * H)ᵀ * M * (G * H) = Hᵀ * (Gᵀ * M * G) * H := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [e1, hX]
  set X := blkNR hn ((Bm hn)ᵀ * M * Bm hn)
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have : X = Gᵀ * (Hᵀ * X * H) * G := by
      rw [show Gᵀ * (Hᵀ * X * H) * G = (H * G)ᵀ * X * (H * G) by
        simp only [transpose_mul, Matrix.mul_assoc], hHG, transpose_one, Matrix.one_mul,
        Matrix.mul_one]
    calc X.rank = (Gᵀ * (Hᵀ * X * H) * G).rank := by rw [← this]
      _ ≤ (Hᵀ * X * H).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem Nm_zero (v : Idx m₁ m₂ m₃ → ℂ) :
    Nm T hn 0 v 0 = (Bm hn)ᵀ * contract (T.Sexp (F := ℂ)) v * Bm hn := by
  have : (eOf (0 : Fin 3 → ℂ) : Idx m₁ m₂ m₃ → ℂ) = 0 := by simp [eOf]
  rw [Nm, tau1_zero, this, add_zero]

theorem projE'_eq_projZ (x : Idx m₁ m₂ m₃ → ℂ) : projE' x = projZ ℂ *ᵥ x := by
  funext v
  rw [projZ_mulVec_apply, projE', div_eq_inv_mul]
  rfl

theorem projE'_mem (x : Idx m₁ m₂ m₃ → ℂ) : projE' x ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  rw [projE'_eq_projZ]; exact projZ_mulVec_mem x

theorem projE'_of_mem {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    projE' v = v := by
  rw [projE'_eq_projZ]; exact projZ_mulVec_of_mem v hv

theorem rank_NR_le_twoK {v : Idx m₁ m₂ m₃ → ℂ} (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    (blkNR hn (Nm T hn 0 v 0)).rank ≤ twoK T := by
  rw [Nm_zero, ← restrictRank_eq_rank_NR]; exact restrictRank_le_twoK T v hv

/-- the polynomial matrix `x ↦ N(0, projE' x, 0)` -/
def Npoly : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (Idx m₁ m₂ m₃) ℂ) := fun a b =>
  ∑ c, ∑ d, C (Bm hn c a) * (∑ u, (∑ w, C (projZ ℂ u w) * X w) * C (T.Sexp (F := ℂ) u c d)) *
    C (Bm hn d b)

theorem eval_Npoly (x : Idx m₁ m₂ m₃ → ℂ) : (Npoly T hn).map (eval x) = Nm T hn 0 (projE' x) 0 := by
  ext a b
  rw [Nm_zero, projE'_eq_projZ]
  simp only [Matrix.map_apply, Npoly, map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply,
    transpose_apply, contract, mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- generically on `E` the restricted rank is `2k` -/
theorem generic_restrictRank : ∃ q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, q ≠ 0 ∧ ∀ x, eval x q ≠ 0 →
    twoK T ≤ restrictRank (contract (T.Sexp (F := ℂ)) (projE' x)) zeroSum := by
  classical
  set R := MvPolynomial (Idx m₁ m₂ m₃) ℂ
  set PZ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R := (projZ ℂ).map MvPolynomial.C
  set Xv : Idx m₁ m₂ m₃ → R := fun u => MvPolynomial.X u
  set CS : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R := fun a b =>
    ∑ u, (PZ *ᵥ Xv) u * MvPolynomial.C (T.Sexp (F := ℂ) u a b)
  set Q := PZᵀ * CS * PZ
  have hmapPZ : ∀ {K : Type} [Field K] [CharZero K] (f : R →+* K),
      PZ.map f = (projZ ℂ).map (f.comp MvPolynomial.C) := fun f => by
    ext a b; rfl
  have hprojmap : ∀ {K : Type} [Field K] (g : ℂ →+* K),
      (projZ ℂ).map g = projZ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) K := fun g => by
    ext a b
    simp only [Matrix.map_apply, projZ, map_sub, apply_ite g, map_one, map_zero, map_inv₀,
      map_natCast]
  have hQmap : ∀ {K : Type} [Field K] [CharZero K] (f : R →+* K),
      Q.map f = (projZ K)ᵀ * (CS.map f) * projZ K := fun f => by
    simp only [Q, Matrix.map_mul, Matrix.transpose_map, hmapPZ f, hprojmap]
  have hCSv : ∀ {K : Type} [Field K] [CharZero K] (f : R →+* K) (a b : Idx m₁ m₂ m₃),
      CS.map f a b = ∑ u, (projZ K *ᵥ fun w => f (Xv w)) u *
        f (MvPolynomial.C (T.Sexp (F := ℂ) u a b)) := by
    intro K _ _ f a b
    rw [Matrix.map_apply]
    simp only [CS, map_sum, map_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    simp only [mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    rw [← hprojmap (f.comp MvPolynomial.C)]
    rfl
  have hpt : ∀ x, (Q.map (MvPolynomial.eval x)).rank =
      restrictRank (contract (T.Sexp (F := ℂ)) (projE' x)) zeroSum := by
    intro x
    rw [restrictRank_zeroSum_eq_rank, hQmap]
    have : CS.map (MvPolynomial.eval x) = contract (T.Sexp (F := ℂ)) (projE' x) := by
      ext a b
      rw [hCSv]
      have hX : (fun w => (MvPolynomial.eval x) (Xv w)) = x := by
        funext w; simp [Xv]
      rw [hX, ← projE'_eq_projZ]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      exact MvPolynomial.eval_C _
    rw [this]
  have hgen : (Q.map (algebraMap R (Kx m₁ m₂ m₃))).rank = twoK T := by
    rw [twoK, restrictRank_zeroSum_eq_rank, hQmap]
    congr 3
    ext a b
    rw [hCSv]
    simp only [contract]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    · rw [projZ_mulVec_apply]
      simp only [genE, Xv, genPt, div_eq_inv_mul]
      rfl
    · rw [show MvPolynomial.C (T.Sexp (F := ℂ) u a b) = algebraMap ℂ R (T.Sexp (F := ℂ) u a b) from rfl,
        ← IsScalarTower.algebraMap_apply ℂ R (Kx m₁ m₂ m₃)]
      rw [show (algebraMap ℂ (Kx m₁ m₂ m₃)) = (algebraMap ℂ (Kx m₁ m₂ m₃) : ℂ →+* _) from rfl,
        Trio.Sexp, Trio.Sexp, map_altExtend]
      congr 1
  obtain ⟨q, hq, hQ⟩ := exists_eval_rank_ge Q (n := twoK T) hgen.ge
  exact ⟨q, hq, fun x hx => (hQ x hx).trans (hpt x).le⟩

/-- **choice of `J`** -/
theorem exists_generic_J : ∃ (J : Finset (Idx m₁ m₂ m₃)) (c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ),
    AvoidsRep hn J ∧ J.card = twoK T ∧ c₁ ≠ 0 ∧
      ∀ x, eval x c₁ ≠ 0 → (blkA J (Nm T hn 0 (projE' x) 0)).det ≠ 0 := by
  classical
  obtain ⟨q, hq, hQ⟩ := generic_restrictRank T
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hq
  set N₀ := Nm T hn 0 (projE' x₀) 0
  have hrank : (blkNR hn N₀).rank = twoK T := by
    refine le_antisymm (rank_NR_le_twoK T hn (projE'_mem x₀)) ?_
    have := hQ x₀ hx₀
    rw [restrictRank_eq_rank_NR hn, ← Nm_zero] at this
    exact this
  obtain ⟨J', hJ'card, hJ'det⟩ := exists_principal_det_ne_zero (blkNR hn N₀)
    (fun a b => Nm_skew T hn 0 _ 0 a.1 b.1)
  set J : Finset (Idx m₁ m₂ m₃) := J'.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJ : AvoidsRep hn J := fun a ha => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp ha
    exact b.2
  -- the `J`-block is the `J'`-block of the non-representative block
  set e : J' ≃ J := Equiv.ofBijective (fun b => ⟨b.1.1, Finset.mem_map_of_mem _ b.2⟩)
    ⟨fun b b' h => by
      apply Subtype.ext; apply Subtype.ext; simpa using congrArg Subtype.val h, fun a => by
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp a.2
      exact ⟨⟨b, hb⟩, Subtype.ext hba⟩⟩
  have hblk : ∀ N, blkA J' (blkNR hn N) = (blkA J N).submatrix e e := fun N => by
    ext b b'; rfl
  set c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ := (blkA J (Npoly T hn)).det
  have hc₁ : ∀ x, eval x c₁ = (blkA J (Nm T hn 0 (projE' x) 0)).det := by
    intro x
    rw [← eval_Npoly, show c₁ = (blkA J (Npoly T hn)).det from rfl, RingHom.map_det]
    rfl
  refine ⟨J, c₁, hJ, ?_, ?_, fun x hx => by rwa [← hc₁]⟩
  · rw [Finset.card_map, hJ'card, hrank]
  · intro h0
    have := hc₁ x₀
    rw [h0, map_zero] at this
    apply hJ'det
    rw [hblk, det_submatrix_equiv_self]
    exact this.symm

end S3
