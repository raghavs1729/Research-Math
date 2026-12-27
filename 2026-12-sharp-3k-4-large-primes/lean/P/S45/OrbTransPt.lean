import P.S45.OrbTransAlg
import P.S45.OrbTransPhi
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# S45/OrbTransPt — block (B2) of `Iso3.OrbitLinesTransfer`: the line clause at a point is `PhiR = 0`

At a point `X ∈ ℂ^D` for an array `τ` with `the trio τ` alternating: if `det (ι_X τ)|_J ≠ 0`, no contraction has rank
above `|J|`, the determinants `det (L(g)_J − μ ω_J)` factor as `det ω_J ∏_t (Lam_t(g) − μ)^{2 d_t}` for every
`g ∈ ker ι_X τ`, the values `Lam_t(g₁)` are pairwise distinct and `d_s = 1`, then the line clause of
`Iso3.OrbitLinesGen` for the joint space of `Lam_s` and the list `i` is equivalent to the vanishing of
`PhiR τ X g₁ (Lam_t(g₁))_t d J s α β` for all `α, β` in the list `i` (`pt_lines_iff`; from `lines_iff`).
-/

open Module Matrix

noncomputable section

namespace Circle

namespace S45

namespace OrbTrans

variable {m₁ m₂ m₃ : ℕ} {n : ℕ}

/-- the value on `g` of the form with coefficients `lam` -/
def dotF (lam g : Idx m₁ m₂ m₃ → ℂ) : ℂ := ∑ a, lam a * g a

/-- `dotF lam` as a linear form -/
def dotL (lam : Idx m₁ m₂ m₃ → ℂ) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ where
  toFun := dotF lam
  map_add' x y := by
    simp only [dotF, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [dotF, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

section aux

variable (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)

theorem tri_ctr (y u v : Idx m₁ m₂ m₃ → ℂ) : tri τ y u v = u ⬝ᵥ (ctr τ y *ᵥ v) := tri_apply τ y u v

theorem ctr_entry (y : Idx m₁ m₂ m₃ → ℂ) (a b : Idx m₁ m₂ m₃) :
    ctr τ y a b = tri τ y (Pi.single a 1) (Pi.single b 1) := by
  rw [tri_ctr]; simp

variable {τ}

theorem ctr_skew (hτ : CommutingOps.IsAlt3 (tri τ)) (y : Idx m₁ m₂ m₃ → ℂ) (a b : Idx m₁ m₂ m₃) :
    ctr τ y b a = -ctr τ y a b := by
  rw [ctr_entry, ctr_entry, hτ.swap23]

theorem tri_single (hτ : CommutingOps.IsAlt3 (tri τ)) (y u : Idx m₁ m₂ m₃ → ℂ) (b : Idx m₁ m₂ m₃) :
    tri τ y u (Pi.single b 1) = -(ctr τ y *ᵥ u) b := by
  rw [tri_ctr, mulVec_single_one]
  simp only [dotProduct, mulVec, col_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ctr_skew hτ y k b]; ring

theorem mulVec_eq_zero_of_tri (hτ : CommutingOps.IsAlt3 (tri τ)) {y u : Idx m₁ m₂ m₃ → ℂ}
    (h : tri τ y u = 0) : ctr τ y *ᵥ u = 0 := by
  funext b
  have h1 := tri_single hτ y u b
  rw [h, LinearMap.zero_apply] at h1
  rw [Pi.zero_apply, ← neg_eq_zero, ← h1]

/-- vectors supported on `J` -/
def CmS (J : Finset (Idx m₁ m₂ m₃)) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) where
  carrier := {v | ∀ k, k ∉ J → v k = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb k hk => by simp [ha k hk, hb k hk]
  smul_mem' := fun c x hx k hk => by simp [hx k hk]

/-- restriction of a vector to `J` -/
def res (J : Finset (Idx m₁ m₂ m₃)) (v : Idx m₁ m₂ m₃ → ℂ) : J → ℂ := fun a => v a.1

theorem sum_supp (J : Finset (Idx m₁ m₂ m₃)) (f : Idx m₁ m₂ m₃ → ℂ) (h : ∀ k, k ∉ J → f k = 0) :
    ∑ k, f k = ∑ a : J, f a.1 := by
  rw [Finset.sum_coe_sort J f]
  exact (Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => h k hk)).symm

theorem mulVec_res (y : Idx m₁ m₂ m₃ → ℂ) {J : Finset (Idx m₁ m₂ m₃)} {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : v ∈ CmS J) (a : J) : (ctr τ y *ᵥ v) a.1 = (blk τ y J *ᵥ res J v) a := by
  simp only [mulVec, dotProduct]
  rw [sum_supp J _ (fun k hk => by rw [hv k hk, mul_zero])]
  rfl

theorem tri_res (y : Idx m₁ m₂ m₃ → ℂ) {J : Finset (Idx m₁ m₂ m₃)} {u v : Idx m₁ m₂ m₃ → ℂ}
    (hu : u ∈ CmS J) (hv : v ∈ CmS J) : tri τ y u v = res J u ⬝ᵥ (blk τ y J *ᵥ res J v) := by
  rw [tri_ctr, dotProduct, sum_supp J _ (fun k hk => by rw [hu k hk, zero_mul]), dotProduct]
  exact Finset.sum_congr rfl fun a _ => by rw [mulVec_res y hv a]; rfl

/-- coordinates on `CmS J` -/
def eC (J : Finset (Idx m₁ m₂ m₃)) : CmS J ≃ₗ[ℂ] (J → ℂ) where
  toFun v := res J v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨fun k => if h : k ∈ J then w ⟨k, h⟩ else 0, fun k hk => by simp [hk]⟩
  left_inv v := by
    refine Subtype.ext (funext fun k => ?_)
    by_cases hk : k ∈ J
    · simp [hk, res]
    · simp [hk, v.2 k hk]
  right_inv w := by
    funext a
    simp [res]

theorem eC_apply (J : Finset (Idx m₁ m₂ m₃)) (v : CmS J) : eC J v = res J v.1 := rfl

theorem zero_of_mem (hτ : CommutingOps.IsAlt3 (tri τ)) {X : Idx m₁ m₂ m₃ → ℂ}
    {J : Finset (Idx m₁ m₂ m₃)} (hdet : (blk τ X J).det ≠ 0) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : v ∈ CmS J) (h : tri τ X v = 0) : v = 0 := by
  have h1 := mulVec_eq_zero_of_tri hτ h
  have h2 : blk τ X J *ᵥ res J v = 0 := by
    funext a
    rw [← mulVec_res X hv a, h1]; rfl
  have h3 := Matrix.eq_zero_of_mulVec_eq_zero hdet h2
  funext k
  by_cases hk : k ∈ J
  · exact congrFun h3 ⟨k, hk⟩
  · exact hv k hk

theorem finrank_range_tri (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (y : Idx m₁ m₂ m₃ → ℂ) : finrank ℂ (LinearMap.range (tri τ y)) = (ctr τ y).rank := by
  rw [← CommutingOps.rank_altGram_basis (tri τ y) (Pi.basisFun ℂ (Idx m₁ m₂ m₃))]
  congr 1
  ext a b
  simp [altGram, ctr_entry]

theorem disjoint_Cm (hτ : CommutingOps.IsAlt3 (tri τ)) {X : Idx m₁ m₂ m₃ → ℂ}
    {J : Finset (Idx m₁ m₂ m₃)} (hdet : (blk τ X J).det ≠ 0) :
    Disjoint (LinearMap.ker (tri τ X)) (CmS J) := by
  rw [Submodule.disjoint_def]
  intro v hv hv'
  exact zero_of_mem hτ hdet hv' (LinearMap.mem_ker.1 hv)

theorem finrank_Cm (J : Finset (Idx m₁ m₂ m₃)) : finrank ℂ (CmS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) J) = J.card := by
  rw [LinearEquiv.finrank_eq (eC J), Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem isCompl_Cm (hτ : CommutingOps.IsAlt3 (tri τ)) {X : Idx m₁ m₂ m₃ → ℂ}
    {J : Finset (Idx m₁ m₂ m₃)} (hdet : (blk τ X J).det ≠ 0)
    (hrk : ∀ y : Idx m₁ m₂ m₃ → ℂ, (ctr τ y).rank ≤ J.card) :
    IsCompl (LinearMap.ker (tri τ X)) (CmS J) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 (disjoint_Cm hτ hdet)
  have h2 := LinearMap.finrank_range_add_finrank_ker (tri τ X)
  rw [finrank_range_tri] at h2
  have h3 := hrk X
  rw [finrank_Cm]
  omega

theorem hmax_Cm (hτ : CommutingOps.IsAlt3 (tri τ)) {X : Idx m₁ m₂ m₃ → ℂ}
    {J : Finset (Idx m₁ m₂ m₃)} (hdet : (blk τ X J).det ≠ 0)
    (hrk : ∀ y : Idx m₁ m₂ m₃ → ℂ, (ctr τ y).rank ≤ J.card) (y : Idx m₁ m₂ m₃ → ℂ) :
    finrank ℂ (LinearMap.range (tri τ y)) ≤ finrank ℂ (LinearMap.range (tri τ X)) := by
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_Cm hτ hdet)
  have h2 := LinearMap.finrank_range_add_finrank_ker (tri τ X)
  rw [finrank_Cm] at h1
  rw [finrank_range_tri τ y]
  have h3 := hrk y
  omega


open Polynomial in
theorem aeval_transport {V : Type*} [AddCommGroup V] [Module ℂ V] {J : Finset (Idx m₁ m₂ m₃)}
    (e : V ≃ₗ[ℂ] (J → ℂ)) (f : Module.End ℂ V) (A : Matrix J J ℂ)
    (h : ∀ v, e (f v) = A *ᵥ e v) (p : Polynomial ℂ) (v : V) :
    e (Polynomial.aeval f p v) = Polynomial.aeval A p *ᵥ e v := by
  have hpow : ∀ (k : ℕ) (v : V), e ((f ^ k) v) = (A ^ k) *ᵥ e v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ, mul_apply_eq_comp, ih, h, pow_succ, mulVec_mulVec]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, map_add, hp, hq, add_mulVec]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
      Module.algebraMap_end_apply, map_smul, hpow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_mulVec]

open Polynomial in
theorem charpoly_of_det {J : Finset (Idx m₁ m₂ m₃)} (A : Matrix J J ℂ) (c : Fin n → ℂ) (d : Fin n → ℕ)
    (h : ∀ μ : ℂ, (A - μ • (1 : Matrix J J ℂ)).det = ∏ t, (c t - μ) ^ (2 * d t)) :
    A.charpoly = ∏ t, (X - C (c t)) ^ (2 * d t) := by
  have hq : (∏ t, (X - C (c t)) ^ (2 * d t) : ℂ[X]).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun t _ => (Polynomial.monic_X_sub_C _).pow _
  have h1 : A.charpoly = C ((-1) ^ Fintype.card J) * ∏ t, (X - C (c t)) ^ (2 * d t) := by
    refine Polynomial.funext fun μ => ?_
    rw [Matrix.eval_charpoly, eval_mul, eval_C, eval_prod]
    have e1 : Matrix.scalar J μ - A = -(A - μ • (1 : Matrix J J ℂ)) := by
      rw [neg_sub]; congr 1
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [e1, Matrix.det_neg, h]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C, ← (even_two_mul (d t)).neg_pow, neg_sub]
  have h2 := congrArg Polynomial.leadingCoeff h1
  rw [(Matrix.charpoly_monic A).leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hq.leadingCoeff,
    mul_one] at h2
  rw [h1, ← h2, map_one, one_mul]

open Polynomial in
theorem aeval_scale {J : Finset (Idx m₁ m₂ m₃)} (A : Matrix J J ℂ) (δ : ℂ) (c : Fin n → ℂ)
    (d : Fin n → ℕ) (S : Finset (Fin n)) :
    Polynomial.aeval (δ • A) (∏ t ∈ S, (X - C (c t * δ)) ^ (2 * d t)) =
      δ ^ (∑ t ∈ S, 2 * d t) • Polynomial.aeval A (∏ t ∈ S, (X - C (c t)) ^ (2 * d t)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert t S ht ih =>
    rw [Finset.prod_insert ht, Finset.prod_insert ht, Finset.sum_insert ht, Polynomial.aeval_mul,
      Polynomial.aeval_mul, ih, map_pow, map_pow]
    have e1 : Polynomial.aeval (δ • A) (X - C (c t * δ)) = δ • Polynomial.aeval A (X - C (c t)) := by
      rw [map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_comm]
    rw [e1, smul_pow, smul_mul_smul_comm, pow_add]

section main

variable {τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ} (hτ : CommutingOps.IsAlt3 (tri τ))
  {X : Idx m₁ m₂ m₃ → ℂ} {J : Finset (Idx m₁ m₂ m₃)} (hdet : (blk τ X J).det ≠ 0)
  (hmax : ∀ y, finrank ℂ (LinearMap.range (tri τ y)) ≤ finrank ℂ (LinearMap.range (tri τ X)))
  (hC : IsCompl (LinearMap.ker (tri τ X)) (CmS J))

include hdet hmax in
theorem op_coord (g : LinearMap.ker (tri τ X)) (v : CmS J) :
    eC J (CommutingOps.op hτ hC g v) = ((blk τ X J)⁻¹ * blk τ g.1 J) *ᵥ eC J v := by
  have h1 := CommutingOps.op_spec' hτ hmax hC g v
  have h2 : blk τ X J *ᵥ eC J (CommutingOps.op hτ hC g v) = blk τ g.1 J *ᵥ eC J v := by
    funext b
    have h3 := LinearMap.congr_fun h1 (Pi.single b.1 1)
    rw [tri_single hτ, tri_single hτ, neg_inj, mulVec_res X (CommutingOps.op hτ hC g v).2,
      mulVec_res g.1 v.2] at h3
    exact h3
  rw [← mulVec_mulVec, ← h2, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    one_mulVec]

include hτ in
theorem proj_coord (q : Idx m₁ m₂ m₃ → ℂ) :
    Pim τ X J *ᵥ q =
      (blk τ X J).det • eC J ((CmS J).projectionOnto (LinearMap.ker (tri τ X)) hC.symm q) := by
  set p := (CmS J).projectionOnto (LinearMap.ker (tri τ X)) hC.symm q with hp
  have hk : q - (p : Idx m₁ m₂ m₃ → ℂ) ∈ LinearMap.ker (tri τ X) := by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hC.symm, map_sub,
      Submodule.projectionOnto_apply_left, sub_self]
  have h1 := mulVec_eq_zero_of_tri hτ (LinearMap.mem_ker.1 hk)
  rw [mulVec_sub, sub_eq_zero] at h1
  have h2 : (Matrix.of fun (a : J) (v : Idx m₁ m₂ m₃) => ctr τ X a.1 v) *ᵥ q
      = blk τ X J *ᵥ eC J p := by
    funext a
    rw [eC_apply, ← mulVec_res X p.2 a, ← h1]
    rfl
  rw [Pim, ← mulVec_mulVec, h2, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

include hdet hmax in
theorem Psim_mulVec (g : LinearMap.ker (tri τ X)) (c : Fin n → ℂ) (d : Fin n → ℕ) (s : Fin n)
    (q : Idx m₁ m₂ m₃ → ℂ) :
    Psim τ X g.1 c d J s *ᵥ q =
      ((blk τ X J).det ^ (∑ t ∈ Finset.univ.erase s, 2 * d t) * (blk τ X J).det) •
        eC J (pencilQ (CommutingOps.op hτ hC g) c d s
          ((CmS J).projectionOnto (LinearMap.ker (tri τ X)) hC.symm q)) := by
  have hA : Aop τ X g.1 J = (blk τ X J).det • ((blk τ X J)⁻¹ * blk τ g.1 J) := by
    rw [Aop, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, smul_smul, mul_inv_cancel₀ hdet,
      one_smul]
  rw [Psim, ← mulVec_mulVec, proj_coord hτ hC, hA, pencilPoly, aeval_scale, pencilQ,
    aeval_transport (eC J) _ _ (op_coord hτ hdet hmax hC g), smul_mulVec, mulVec_smul, smul_smul]

include hdet hmax in
theorem PhiR_eq (g : LinearMap.ker (tri τ X)) (c : Fin n → ℂ) (d : Fin n → ℕ) (s : Fin n)
    (α β : Idx m₁ m₂ m₃) :
    PhiR τ X g.1 c d J s α β =
      ((blk τ X J).det ^ (∑ t ∈ Finset.univ.erase s, 2 * d t) * (blk τ X J).det) ^ 2 *
        tri τ X
          (pencilQ (CommutingOps.op hτ hC g) c d s
            ((CmS J).projectionOnto (LinearMap.ker (tri τ X)) hC.symm (Pi.single α 1)) :
              Idx m₁ m₂ m₃ → ℂ)
          (pencilQ (CommutingOps.op hτ hC g) c d s
            ((CmS J).projectionOnto (LinearMap.ker (tri τ X)) hC.symm (Pi.single β 1)) :
              Idx m₁ m₂ m₃ → ℂ) := by
  have h1 : PhiR τ X g.1 c d J s α β =
      (Psim τ X g.1 c d J s *ᵥ Pi.single α 1) ⬝ᵥ
        (blk τ X J *ᵥ (Psim τ X g.1 c d J s *ᵥ Pi.single β 1)) := by
    rw [PhiR, mulVec_single_one, mulVec_single_one]
    simp only [dotProduct, mulVec, col_apply, Finset.mul_sum, mul_assoc]
  rw [h1, Psim_mulVec hτ hdet hmax hC, Psim_mulVec hτ hdet hmax hC, mulVec_smul, dotProduct_smul,
    smul_dotProduct, tri_res X (Subtype.property _) (Subtype.property _), smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two]
  rfl

end main

end aux

/-- **the line clause at a point is the vanishing of the encoding** -/
theorem pt_lines_iff (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (hτ : CommutingOps.IsAlt3 (tri τ)) (X : Idx m₁ m₂ m₃ → ℂ) (J : Finset (Idx m₁ m₂ m₃))
    (hdet : (blk τ X J).det ≠ 0) (hrk : ∀ y : Idx m₁ m₂ m₃ → ℂ, (ctr τ y).rank ≤ J.card)
    (Lam : Fin n → Idx m₁ m₂ m₃ → ℂ) (d : Fin n → ℕ)
    (hchar : ∀ g : Idx m₁ m₂ m₃ → ℂ, tri τ X g = 0 → ∀ μ : ℂ,
      (blk τ g J - μ • blk τ X J).det = (blk τ X J).det * ∏ t, (dotF (Lam t) g - μ) ^ (2 * d t))
    (g₁ : Idx m₁ m₂ m₃ → ℂ) (hg₁ : tri τ X g₁ = 0)
    (hsep : ∀ t t', t ≠ t' → dotF (Lam t) g₁ ≠ dotF (Lam t') g₁)
    (s : Fin n) (hs : d s = 1) (i : Fin 3) :
    (∃ e : Idx m₁ m₂ m₃ → ℂ, ∀ q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
        ∀ u ∈ jointA (tri τ) X (dotF (Lam s)),
          (∀ u' ∈ jointA (tri τ) X (dotF (Lam s)), tri τ X (q - u) u' = 0) →
          ∃ c : ℂ, u - c • e ∈ LinearMap.ker (tri τ X)) ↔
      ∀ α β : Idx m₁ m₂ m₃, listOf α = i → listOf β = i →
        PhiR τ X g₁ (fun t => dotF (Lam t) g₁) d J s α β = 0 := by
  classical
  have hC := isCompl_Cm hτ hdet hrk
  have hmax := hmax_Cm hτ hdet hrk
  have hcharL : ∀ g : LinearMap.ker (tri τ X),
      (CommutingOps.op hτ hC g).charpoly =
        ∏ t, (Polynomial.X - Polynomial.C (dotL (Lam t) g.1)) ^ (2 * d t) := by
    intro g
    have h1 : (eC J).conj (CommutingOps.op hτ hC g) =
        Matrix.mulVecLin ((blk τ X J)⁻¹ * blk τ g.1 J) := by
      refine LinearMap.ext fun w => ?_
      rw [LinearEquiv.conj_apply_apply, op_coord hτ hdet hmax hC, LinearEquiv.apply_symm_apply,
        Matrix.mulVecLin_apply]
    rw [← LinearEquiv.charpoly_conj (eC J), h1, Matrix.charpoly_mulVecLin]
    refine charpoly_of_det _ (fun t => dotL (Lam t) g.1) d fun μ => ?_
    have h2 := hchar g.1 (LinearMap.mem_ker.1 g.2) μ
    have h3 : blk τ g.1 J - μ • blk τ X J =
        blk τ X J * ((blk τ X J)⁻¹ * blk τ g.1 J - μ • (1 : Matrix J J ℂ)) := by
      rw [mul_sub, ← mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mul,
        mul_smul_comm, mul_one]
    rw [h3, det_mul] at h2
    exact mul_left_cancel₀ hdet h2
  have key := lines_iff hτ hmax hC (fun t => dotL (Lam t)) d hcharL ⟨g₁, LinearMap.mem_ker.2 hg₁⟩
    hsep s hs (onList i)
  refine Iff.trans key ?_
  set κ := (blk τ X J).det ^ (∑ t ∈ Finset.univ.erase s, 2 * d t) * (blk τ X J).det with hκ
  have hκ0 : κ ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hdet) hdet)
  have hsingle : ∀ α : Idx m₁ m₂ m₃, listOf α = i →
      (Pi.single α 1 : Idx m₁ m₂ m₃ → ℂ) ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
    intro α hα v hv
    have : v ≠ α := fun h => hv (h ▸ hα)
    simp [this]
  constructor
  · intro h α β hα hβ
    have h1 := PhiR_eq hτ hdet hmax hC ⟨g₁, LinearMap.mem_ker.2 hg₁⟩ (fun t => dotF (Lam t) g₁) d s α β
    rw [h1]
    exact mul_eq_zero_of_right _ (h _ (hsingle α hα) _ (hsingle β hβ))
  · intro h
    set F : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
      (CmS J).subtype ∘ₗ
        (pencilQ (CommutingOps.op hτ hC ⟨g₁, LinearMap.mem_ker.2 hg₁⟩) (fun t => dotF (Lam t) g₁) d s) ∘ₗ
          ((CmS J).projectionOnto (LinearMap.ker (tri τ X)) hC.symm) with hF
    have hb : ∀ α β : Idx m₁ m₂ m₃, listOf α = i → listOf β = i →
        tri τ X (F (Pi.single α 1)) (F (Pi.single β 1)) = 0 := by
      intro α β hα hβ
      have h1 := PhiR_eq hτ hdet hmax hC ⟨g₁, LinearMap.mem_ker.2 hg₁⟩ (fun t => dotF (Lam t) g₁) d s α β
      rw [h α β hα hβ] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hκ0
    have hexp : ∀ q : Idx m₁ m₂ m₃ → ℂ, q = ∑ α, q α • (Pi.single α 1 : Idx m₁ m₂ m₃ → ℂ) := by
      intro q
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    intro q hq q' hq'
    show tri τ X (F q) (F q') = 0
    rw [hexp q, hexp q']
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun α _ => ?_
    by_cases hα : listOf α = i
    · by_cases hβ : listOf β = i
      · rw [hb α β hα hβ, mul_zero, mul_zero]
      · rw [hq' β hβ, zero_mul]
    · rw [hq α hα, zero_mul, mul_zero]


end OrbTrans

end S45

end Circle
