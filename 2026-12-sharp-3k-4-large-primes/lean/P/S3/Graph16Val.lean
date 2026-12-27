import P.S3.Graph16Poly
import P.S3.OrdRoots

/-!
# S3/Graph16Val — congruences of determinants in `Ω` and the rank of the reduction

* `det_cong`, `pencil_cong`: determinants (and pencils `det(X A − B)`, coefficientwise) of integral matrices with
  congruent entries are integral and congruent (through matrices over the valuation ring `V` and its residue map).
* `card_le_twoR`: a principal minor `J` of `M̄ = ι_{te}J + ι_{πv}S_neg` with `det M̄_J ≠ 0` in `ℂ[v,t]` has
  `|J| ≤ 2r` (`ω = s (M̄ + O(s))`, so `det ω_J = s^{|J|} (det M̄_J + O(s)) ≠ 0`).
-/

open Matrix MvPolynomial Circle
open scoped Polynomial

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

variable (m₁ m₂ m₃) in
/-- the valuation ring -/
abbrev VS : ValuationSubring (Ω m₁ m₂ m₃) := V

theorem mem_V {x : Ω m₁ m₂ m₃} (hx : val x ≤ 1) : x ∈ (VS m₁ m₂ m₃) := ((VS m₁ m₂ m₃).valuation_le_one_iff x).1 hx

/-- the integral matrix as a matrix over `V` -/
def toV {ι : Type*} (A : Matrix ι ι (Ω m₁ m₂ m₃)) (hA : ∀ a b, val (A a b) ≤ 1) : Matrix ι ι (VS m₁ m₂ m₃) :=
  fun a b => ⟨A a b, mem_V (hA a b)⟩

theorem toV_map {ι : Type*} (A : Matrix ι ι (Ω m₁ m₂ m₃)) (hA : ∀ a b, val (A a b) ≤ 1) :
    (toV A hA).map (VS m₁ m₂ m₃).subtype = A := by
  ext a b; rfl

theorem residue_toV {ι : Type*} (A B : Matrix ι ι (Ω m₁ m₂ m₃)) (hA : ∀ a b, val (A a b) ≤ 1)
    (hB : ∀ a b, val (B a b) ≤ 1) (hAB : ∀ a b, val (A a b - B a b) < 1) :
    (toV A hA).map (IsLocalRing.residue (VS m₁ m₂ m₃)) = (toV B hB).map (IsLocalRing.residue (VS m₁ m₂ m₃)) := by
  ext a b
  exact (res_eq_iff (VS m₁ m₂ m₃) (hA a b) (hB a b)).2 (hAB a b)

/-- **determinants of congruent integral matrices** -/
theorem det_cong {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι (Ω m₁ m₂ m₃))
    (hA : ∀ a b, val (A a b) ≤ 1) (hB : ∀ a b, val (B a b) ≤ 1) (hAB : ∀ a b, val (A a b - B a b) < 1) :
    val A.det ≤ 1 ∧ val (A.det - B.det) < 1 := by
  have eA : A.det = (VS m₁ m₂ m₃).subtype (toV A hA).det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det (toV_map A hA).symm
  have eB : B.det = (VS m₁ m₂ m₃).subtype (toV B hB).det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det (toV_map B hB).symm
  have hA' : val A.det ≤ 1 := by rw [eA]; exact ((VS m₁ m₂ m₃).valuation_le_one_iff _).2 (toV A hA).det.2
  have hB' : val B.det ≤ 1 := by rw [eB]; exact ((VS m₁ m₂ m₃).valuation_le_one_iff _).2 (toV B hB).det.2
  refine ⟨hA', (res_eq_iff (VS m₁ m₂ m₃) hA' hB').1 ?_⟩
  have h1 : res (VS m₁ m₂ m₃) hA' = IsLocalRing.residue (VS m₁ m₂ m₃) (toV A hA).det := by
    unfold res; congr 1; exact Subtype.ext eA
  have h2 : res (VS m₁ m₂ m₃) hB' = IsLocalRing.residue (VS m₁ m₂ m₃) (toV B hB).det := by
    unfold res; congr 1; exact Subtype.ext eB
  rw [h1, h2, RingHom.map_det, RingHom.map_det]
  exact congrArg Matrix.det (residue_toV A B hA hB hAB)

/-- the pencil over `V` -/
def penV {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι (VS m₁ m₂ m₃)) : (VS m₁ m₂ m₃)[X] :=
  Matrix.det ((Polynomial.X : (VS m₁ m₂ m₃)[X]) • A.map Polynomial.C - B.map Polynomial.C)

/-- the pencil over `Ω` -/
def penΩ {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι (Ω m₁ m₂ m₃)) : (Ω m₁ m₂ m₃)[X] :=
  Matrix.det ((Polynomial.X : (Ω m₁ m₂ m₃)[X]) • A.map Polynomial.C - B.map Polynomial.C)

theorem penV_map {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] (f : (VS m₁ m₂ m₃) →+* R)
    (A B : Matrix ι ι (VS m₁ m₂ m₃)) :
    (penV A B).map f = Matrix.det ((Polynomial.X : R[X]) • (A.map f).map Polynomial.C - (B.map f).map Polynomial.C) := by
  rw [penV, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1; ext a b
  simp [Polynomial.map_sub, Polynomial.map_mul]

/-- **pencils of congruent integral matrices**, coefficientwise -/
theorem pencil_cong {ι : Type*} [Fintype ι] [DecidableEq ι] (A B A' B' : Matrix ι ι (Ω m₁ m₂ m₃))
    (hA : ∀ a b, val (A a b) ≤ 1) (hB : ∀ a b, val (B a b) ≤ 1) (hA' : ∀ a b, val (A' a b) ≤ 1)
    (hB' : ∀ a b, val (B' a b) ≤ 1) (hAA : ∀ a b, val (A a b - A' a b) < 1)
    (hBB : ∀ a b, val (B a b - B' a b) < 1) (k : ℕ) :
    val ((penΩ A B).coeff k) ≤ 1 ∧ val ((penΩ A B).coeff k - (penΩ A' B').coeff k) < 1 := by
  have e : ∀ (A B : Matrix ι ι (Ω m₁ m₂ m₃)) (hA : ∀ a b, val (A a b) ≤ 1) (hB : ∀ a b, val (B a b) ≤ 1),
      penΩ A B = (penV (toV A hA) (toV B hB)).map (VS m₁ m₂ m₃).subtype := by
    intro A B hA hB
    rw [penV_map, toV_map A hA, toV_map B hB]; rfl
  have hc : ∀ (A B : Matrix ι ι (Ω m₁ m₂ m₃)) (hA : ∀ a b, val (A a b) ≤ 1) (hB : ∀ a b, val (B a b) ≤ 1),
      val ((penΩ A B).coeff k) ≤ 1 := fun A B hA hB => by
    rw [e A B hA hB, Polynomial.coeff_map]; exact ((VS m₁ m₂ m₃).valuation_le_one_iff _).2 (Subtype.prop _)
  refine ⟨hc A B hA hB, (res_eq_iff (VS m₁ m₂ m₃) (hc A B hA hB) (hc A' B' hA' hB')).1 ?_⟩
  have h : ∀ (A B : Matrix ι ι (Ω m₁ m₂ m₃)) (hA : ∀ a b, val (A a b) ≤ 1) (hB : ∀ a b, val (B a b) ≤ 1),
      res (VS m₁ m₂ m₃) (hc A B hA hB) = ((penV (toV A hA) (toV B hB)).map (IsLocalRing.residue (VS m₁ m₂ m₃))).coeff k := by
    intro A B hA hB
    rw [Polynomial.coeff_map]; unfold res; congr 1
    apply Subtype.ext
    show (penΩ A B).coeff k = _
    rw [e A B hA hB, Polynomial.coeff_map]; rfl
  rw [h A B hA hB, h A' B' hA' hB', penV_map, penV_map, residue_toV A A' hA hA' hAA, residue_toV B B' hB hB' hBB]

/-! ## the rank of the reduction -/

theorem ψ_Mbar_ne {J : Finset (Idx m₁ m₂ m₃)} (T : Trio m₁ m₂ m₃)
    (h : ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0) :
    val (ψ (algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)
      ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det)) = 1 := by
  refine val_ψ_unit ?_
  rwa [Ne, IsFractionRing.to_map_eq_zero_iff]

/-- **a nonsingular principal minor of `M̄` gives one of `ω`** -/
theorem omega_det_ne {J : Finset (Idx m₁ m₂ m₃)} (T : Trio m₁ m₂ m₃)
    (h : ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0) :
    ((contract (T.tauZ zsE) xsE).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0 := by
  choose ι hι hω using fun a b => omega_expand T a b
  set A : Matrix J J (Ω m₁ m₂ m₃) := fun a b => ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a.1 b.1)) + sΩ * ι a.1 b.1
  set B : Matrix J J (Ω m₁ m₂ m₃) := fun a b => ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a.1 b.1))
  have hB : ∀ a b, val (B a b) ≤ 1 := fun a b => val_ψ_le _
  have hA : ∀ a b, val (A a b) ≤ 1 := fun a b => le_trans (Valuation.map_add _ _ _)
    (max_le (val_ψ_le _) (by rw [map_mul]; exact mul_le_one' val_s_lt.le (hι _ _)))
  have hAB : ∀ a b, val (A a b - B a b) < 1 := fun a b => by
    simp only [A, B, add_sub_cancel_left, map_mul]
    calc val (sΩ : Ω m₁ m₂ m₃) * val (ι a.1 b.1) ≤ val (sΩ : Ω m₁ m₂ m₃) * 1 := mul_le_mul' le_rfl (hι _ _)
      _ < 1 := by rw [mul_one]; exact val_s_lt
  obtain ⟨-, hc⟩ := det_cong A B hA hB hAB
  have hBdet : B.det = ψ (algebraMap _ (Kvt m₁ m₂ m₃) ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det) := by
    rw [← RingHom.comp_apply, RingHom.map_det]; rfl
  have hAne : A.det ≠ 0 := by
    intro h0
    rw [h0, zero_sub, Valuation.map_neg, hBdet, ψ_Mbar_ne T h] at hc
    exact lt_irrefl _ hc
  intro h0
  have h1 := congrArg φ h0
  rw [map_zero, RingHom.map_det] at h1
  have e : (φ.mapMatrix ((contract (T.tauZ zsE) xsE).submatrix (Subtype.val : J → _) Subtype.val)) = (sΩ : Ω m₁ m₂ m₃) • A := by
    ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, hω, A]; rfl
  rw [e, det_smul] at h1
  exact hAne ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ sΩ_ne))

/-- **`|J| ≤ 2r`** -/
theorem card_le_twoR {J : Finset (Idx m₁ m₂ m₃)} (T : Trio m₁ m₂ m₃)
    (h : ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0) : J.card ≤ twoR T := by
  have h1 := omega_det_ne T h
  have h2 := rank_submatrix_le (contract (T.tauZ zsE) xsE) (Subtype.val : J → Idx m₁ m₂ m₃) (Subtype.val : J → Idx m₁ m₂ m₃)
  rw [rank_of_det_ne_zero h1, Fintype.card_coe, rank_chart] at h2
  exact h2

end S3.G16
