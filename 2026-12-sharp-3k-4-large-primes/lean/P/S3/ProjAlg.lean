import P.S3.DerivIndep
import P.Claim4.GForm
import P.Claim4.SpecRank
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Localization.Integer

/-!
# A tangent vector at the generic point of a prime ideal (B3.8, algebra)

`I ⊆ ℂ[σ]` prime, `F = Frac(ℂ[σ]/I)`, `ψ : ℂ[σ] → F`. If the variables `s ⊆ σ` are algebraically independent
modulo `I`, every `c : s → ℂ` is the restriction of a "tangent vector" `a/b` at the generic point: a derivation of `F`
(`exists_derivation_of_algebraicIndependent`), with values cleared of denominators. For an alternating polynomial
matrix `M` of generic rank `|k|` with a nonsingular block `(r, c)`, differentiating `M · blkK M = 0` gives
`blkKᵀ (Σ_j a_j ∂_j M) blkK ≡ 0 (mod I)` (`tangent_identity`).

* `derivation_aeval`: chain rule; `dmat_mul`: Leibniz rule for matrices;
* `vanishing_rank`: the rank of `M` over `F` for `I` the vanishing ideal of a set on which `M` has constant rank.
-/

open MvPolynomial Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

section chain

variable {σ : Type*} [Fintype σ] {A : Type*} [CommRing A] [Algebra ℂ A]

theorem derivation_aeval (D : Derivation ℂ A A) (x : σ → A) (f : MvPolynomial σ ℂ) :
    D (aeval x f) = ∑ i, aeval x (pderiv i f) * D (x i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, aeval_X, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_apply, hij]
      · simp

/-- entrywise derivative of a matrix -/
def dmat {n m : Type*} (D : Derivation ℂ A A) (X : Matrix n m A) : Matrix n m A := X.map D

theorem dmat_mul {n m p : Type*} [Fintype m] (D : Derivation ℂ A A) (X : Matrix n m A) (Y : Matrix m p A) :
    dmat D (X * Y) = dmat D X * Y + X * dmat D Y := by
  ext i j
  simp only [dmat, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

end chain

variable {σ : Type} [Fintype σ] [DecidableEq σ] (I : Ideal (MvPolynomial σ ℂ)) [hI : I.IsPrime]

/-- `Frac(ℂ[σ]/I)` -/
abbrev QF := FractionRing (MvPolynomial σ ℂ ⧸ I)

/-- `ℂ[σ] → Frac(ℂ[σ]/I)` as an algebra map -/
def psi : MvPolynomial σ ℂ →ₐ[ℂ] QF I :=
  (IsScalarTower.toAlgHom ℂ (MvPolynomial σ ℂ ⧸ I) (QF I)).comp (Ideal.Quotient.mkₐ ℂ I)

theorem psi_eq_zero_iff (g : MvPolynomial σ ℂ) : psi I g = 0 ↔ g ∈ I := by
  rw [psi, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem psi_aeval (g : MvPolynomial σ ℂ) : aeval (fun j => psi I (X j)) g = psi I g := by
  conv_rhs => rw [MvPolynomial.aeval_unique (psi I)]
  rfl

theorem det_map_psi {k : Type*} [Fintype k] [DecidableEq k] (A : Matrix k k (MvPolynomial σ ℂ)) :
    (A.map (psi I)).det = psi I A.det :=
  (RingHom.map_det (psi I).toRingHom A).symm

/-- **the tangent identity** -/
theorem tangent_identity {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (M : Matrix n n (MvPolynomial σ ℂ)) (hM : Mᵀ = -M) (r c : k → n)
    (hδ : (M.submatrix r c).det ∉ I) (hrk : (M.map (psi I)).rank = Fintype.card k) (s : Set σ)
    (hind : ∀ q : MvPolynomial s ℂ, rename Subtype.val q ∈ I → q = 0) (γ : s → ℂ) :
    ∃ (b : MvPolynomial σ ℂ) (a : σ → MvPolynomial σ ℂ), b ∉ I ∧
      (∀ i : s, a i - C (γ i) * b ∈ I) ∧ (∀ i j, (M * Claim4.blkK M r c) i j ∈ I) ∧
      ∀ i j, ((Claim4.blkK M r c)ᵀ * (∑ l, a l • M.map (pderiv l)) * Claim4.blkK M r c) i j ∈ I := by
  classical
  set ψ := psi I
  set xb : σ → QF I := fun j => ψ (X j)
  have hψ : ∀ g, ψ g = aeval xb g := fun g => (psi_aeval I g).symm
  -- independence
  have hai : AlgebraicIndependent ℂ (fun i : s => xb i) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro q hq
    apply hind q
    rw [← psi_eq_zero_iff]
    have : aeval (fun i : s => xb i) q = ψ (rename Subtype.val q) := by
      rw [hψ, aeval_rename]; rfl
    rw [← this]; exact hq
  obtain ⟨D, hD⟩ := exists_derivation_of_algebraicIndependent (k := ℂ) hai (fun i => algebraMap ℂ (QF I) (γ i))
  -- the matrices over `F`
  set MF := M.map ψ
  have hMF : MFᵀ = -MF := by
    rw [show MF = M.map ψ from rfl, ← Matrix.transpose_map, hM, Matrix.map_neg _ (map_neg ψ)]
  have hδF : (MF.submatrix r c).det ≠ 0 := by
    rw [show MF.submatrix r c = (M.submatrix r c).map ψ from rfl, det_map_psi, Ne, psi_eq_zero_iff]
    exact hδ
  set KF := Claim4.blkK MF r c
  have hKF : (Claim4.blkK M r c).map ψ = KF := Claim4.blkK_map ψ.toRingHom M r c
  have hMK : MF * KF = 0 := Claim4.mul_blkK hδF hrk
  -- derivative of `MF`
  have hdM : dmat D MF = ∑ l, D (xb l) • (M.map (pderiv l)).map ψ := by
    ext i j
    simp only [dmat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show MF i j = ψ (M i j) from rfl, hψ, derivation_aeval]
    exact Finset.sum_congr rfl fun l _ => by rw [hψ, mul_comm]
  have hkey : KFᵀ * dmat D MF * KF = 0 := by
    have h1 : dmat D MF * KF + MF * dmat D KF = 0 := by
      rw [← dmat_mul, hMK]; ext i j; simp [dmat]
    have h2 : KFᵀ * MF = 0 := by
      have : KFᵀ * MF = -(MF * KF)ᵀ := by
        rw [Matrix.transpose_mul, hMF, Matrix.mul_neg, neg_neg]
      rw [this, hMK, Matrix.transpose_zero, neg_zero]
    have h3 : dmat D MF * KF = -(MF * dmat D KF) := eq_neg_of_add_eq_zero_left h1
    rw [Matrix.mul_assoc, h3, Matrix.mul_neg, ← Matrix.mul_assoc, h2, Matrix.zero_mul, neg_zero]
  -- clear denominators
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial σ ℂ ⧸ I)) (fun l => D (xb l))
  choose a' ha' using hd
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (d : MvPolynomial σ ℂ ⧸ I)
  choose a ha using fun l => Ideal.Quotient.mk_surjective (a' l)
  have hψb : ψ b = algebraMap _ (QF I) (d : MvPolynomial σ ℂ ⧸ I) := by
    show algebraMap _ (QF I) (Ideal.Quotient.mk I b) = _; rw [hb]
  have hψa : ∀ l, ψ (a l) = ψ b * D (xb l) := fun l => by
    have h := ha' l
    rw [Algebra.smul_def] at h
    rw [hψb, ← h]
    show algebraMap _ (QF I) (Ideal.Quotient.mk I (a l)) = _; rw [ha]
  have hb0 : ψ b ≠ 0 := by
    rw [hψb]; exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  refine ⟨b, a, fun hbI => hb0 ((psi_eq_zero_iff I b).2 hbI), fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [← psi_eq_zero_iff, map_sub, hψa, map_mul, hD i, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      mul_comm]
    exact sub_self _
  · rw [← psi_eq_zero_iff]
    have := congrFun (congrFun hMK i) j
    rw [← hKF] at this
    rw [show ψ ((M * Claim4.blkK M r c) i j) = ((M * Claim4.blkK M r c).map ψ) i j from rfl,
      Matrix.map_mul]; exact this
  · rw [← psi_eq_zero_iff]
    have hN : (∑ l, a l • M.map (pderiv l)).map ψ = ψ b • dmat D MF := by
      rw [hdM, Finset.smul_sum]
      ext u v
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, hψa]
      exact Finset.sum_congr rfl fun l _ => by ring
    have : (((Claim4.blkK M r c)ᵀ * (∑ l, a l • M.map (pderiv l)) * Claim4.blkK M r c).map ψ) i j = 0 := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hKF, hN, Matrix.mul_smul, Matrix.smul_mul,
        hkey, smul_zero]; rfl
    exact this

/-- `g ∉ vanishingIdeal S` iff `g` is nonzero somewhere on `S` -/
theorem not_mem_vanishing {S : Set (σ → ℂ)} {g : MvPolynomial σ ℂ} :
    g ∉ vanishingIdeal ℂ S ↔ ∃ x ∈ S, eval x g ≠ 0 := by
  simp only [mem_vanishingIdeal_iff, not_forall, exists_prop]
  rfl

/-- **the rank over `F`** when `M` has constant rank on `S` -/
theorem vanishing_rank {S : Set (σ → ℂ)} [hS : (vanishingIdeal ℂ S : Ideal (MvPolynomial σ ℂ)).IsPrime]
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℂ)) {R : ℕ} (hne : S.Nonempty)
    (hR : ∀ x ∈ S, (M.map (eval x)).rank = R) : (M.map (psi (vanishingIdeal ℂ S))).rank = R := by
  have hdet : ∀ {N : ℕ} (rr cc : Fin N → n), (M.submatrix rr cc).det ∉ vanishingIdeal ℂ S ↔
      ((M.map (psi (vanishingIdeal ℂ S))).submatrix rr cc).det ≠ 0 := by
    intro N rr cc
    rw [show (M.map (psi (vanishingIdeal ℂ S))).submatrix rr cc = (M.submatrix rr cc).map
      (psi (vanishingIdeal ℂ S)) from rfl, det_map_psi, Ne, psi_eq_zero_iff]
  apply le_antisymm
  · obtain ⟨rr, cc, h⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (M.map (psi (vanishingIdeal ℂ S)))
    obtain ⟨x, hx, hx0⟩ := not_mem_vanishing.1 ((hdet rr cc).2 h)
    rw [← hR x hx]
    refine Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ rr cc ?_
    rw [show (M.map (eval x)).submatrix rr cc = (M.submatrix rr cc).map (eval x) from rfl]
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨rr, cc, h⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (M.map (eval x))
    have hRx := hR x hx
    revert rr cc h
    rw [hRx]
    intro rr cc h
    refine Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ rr cc ((hdet rr cc).1 ?_)
    refine not_mem_vanishing.2 ⟨x, hx, ?_⟩
    rw [show (M.map (eval x)).submatrix rr cc = (M.submatrix rr cc).map (eval x) from rfl,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
    exact h

end S3
