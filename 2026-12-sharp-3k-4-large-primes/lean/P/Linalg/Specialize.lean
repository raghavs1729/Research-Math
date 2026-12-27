import P.Linalg.Statements
import P.Linalg.TensorFacts
import P.Linalg.Minors
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Linalg/Specialize — B2.2, the local test is bounded by the generic rank

`rank (ι_v S + ι_p J) ≤ 2r` for `v ∈ E`, over any field `L ⊇ ℂ` (kernelvariation.md l.38).

Route (no exponentials, no limits): first `ι_v S_exp + ι_p J = ι_v S_neg + ι_{p'} J` with
`p' = p + b·v` (the single-index terms of `S_exp` collapse because `v` is zero-sum). Then specialize
the generic contraction `ι_x τ_z` (made polynomial by the factor `z^N`) at `z = 1 + ε`,
`x = v + ε p'` into `L[ε]`: every entry vanishes at `ε = 0` (as `ι_v J = 0`) and its `ε`-coefficient
is the entry of `ι_v S_neg + ι_{p'} J` (as `(1+ε)^{N−K} = 1 + (N−K)ε + …`). A nonzero minor of
size `> 2r` of the local test would give a nonzero minor of the specialization, hence of the
generic matrix.
-/

open Matrix Module Polynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `altExtend` over any commutative ring -/
def altExtendR {R : Type*} [CommRing R] (g : Fin m₁ → Fin m₂ → Fin m₃ → R) :
    Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R
  | Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => g i j k
  | Sum.inl i, Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inl i, Sum.inr (Sum.inr k) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k), Sum.inl i => g i j k
  | Sum.inr (Sum.inr k), Sum.inl i, Sum.inr (Sum.inl j) => g i j k
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j), Sum.inl i => -g i j k
  | _, _, _ => 0

theorem altExtendR_eq {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) :
    altExtendR g = altExtend g := by
  funext a b c
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;> rfl

theorem map_altExtendR {R S : Type*} [CommRing R] [CommRing S] (f : R →+ S)
    (g : Fin m₁ → Fin m₂ → Fin m₃ → R) (a b c : Idx m₁ m₂ m₃) :
    f (altExtendR g a b c) = altExtendR (fun i j k => f (g i j k)) a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [altExtendR]

theorem altExtendR_mul {R : Type*} [CommRing R] (s : R) (g : Fin m₁ → Fin m₂ → Fin m₃ → R)
    (a b c : Idx m₁ m₂ m₃) :
    altExtendR (fun i j k => s * g i j k) a b c = s * altExtendR g a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [altExtendR]

theorem altExtend_add {F : Type*} [Field F] (g g' : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (a b c : Idx m₁ m₂ m₃) :
    altExtend (fun i j k => g i j k + g' i j k) a b c = altExtend g a b c + altExtend g' a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [altExtend] <;> ring

theorem altExtend_const_mul {F : Type*} [Field F] (s : F) (a b c : Idx m₁ m₂ m₃) :
    altExtend (fun _ _ _ => s) a b c = s * Jform a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [altExtend, Jform]

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- the left endpoints as one vector -/
def bvec : Idx m₁ m₂ m₃ → ℝ := Sum.elim T.A.b (Sum.elim T.B.b T.C.b)

theorem Sexp_eq {F : Type*} [Field F] [Algebra ℝ F] (a b c : Idx m₁ m₂ m₃) :
    T.Sexp a b c = T.Sneg a b c + Jform a b c *
      (algebraMap ℝ F (T.bvec a) + algebraMap ℝ F (T.bvec b) + algebraMap ℝ F (T.bvec c)) := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [Sexp, Sneg, altExtend, Jform, bvec, map_add, map_sub] <;> ring

/-- **step A**: on `E`, `ι_v S_exp + ι_p J = ι_v S_neg + ι_{p + b·v} J` -/
theorem contract_Sexp_add {F : Type*} [Field F] [Algebra ℝ F] (v p : Idx m₁ m₂ m₃ → F)
    (hv : v ∈ zeroSum) :
    contract T.Sexp v + contract Jform p =
      contract T.Sneg v + contract Jform (p + fun u => algebraMap ℝ F (T.bvec u) * v u) := by
  have hJ := contract_Jform_of_mem hv
  ext x y
  have hJxy : ∑ u, v u * Jform u x y = 0 := by
    have := congrFun (congrFun hJ x) y; simpa [contract] using this
  simp only [Matrix.add_apply, contract, Pi.add_apply, Sexp_eq, add_mul, mul_add,
    Finset.sum_add_distrib]
  have hc : ∀ c : F, ∑ u, v u * (Jform u x y * c) = 0 := fun c => by
    rw [← zero_mul c, ← hJxy, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hc, hc, add_zero, add_zero]
  have : ∑ u, v u * (Jform u x y * algebraMap ℝ F (T.bvec u)) =
      ∑ u, algebraMap ℝ F (T.bvec u) * v u * Jform u x y :=
    Finset.sum_congr rfl fun u _ => by ring
  rw [this]
  ring

/-- a bound for all carries -/
def Nbig : ℤ := ∑ i, ∑ j, ∑ k, |T.K i j k|

theorem K_le_Nbig (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : T.K i j k ≤ T.Nbig := by
  have h1 : |T.K i j k| ≤ ∑ k', |T.K i j k'| :=
    Finset.single_le_sum (f := fun k' => |T.K i j k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have h2 : ∑ k', |T.K i j k'| ≤ ∑ j', ∑ k', |T.K i j' k'| :=
    Finset.single_le_sum (f := fun j' => ∑ k', |T.K i j' k'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j', ∑ k', |T.K i j' k'| ≤ T.Nbig :=
    Finset.single_le_sum (f := fun i' => ∑ j', ∑ k', |T.K i' j' k'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  exact (le_abs_self _).trans (h1.trans (h2.trans h3))

/-- the exponents `N − K ≥ 0` -/
def expo (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : ℕ := (T.Nbig - T.K i j k).toNat

theorem expo_cast (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    (T.expo i j k : ℤ) = T.Nbig - T.K i j k :=
  Int.toNat_of_nonneg (sub_nonneg.2 (T.K_le_Nbig i j k))

/-- the polynomial generic contraction `z^N ι_x τ_z` -/
def Mpoly : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (ZX m₁ m₂ m₃) ℂ) :=
  Matrix.of fun v w => ∑ u, MvPolynomial.X (some u) *
    altExtendR (fun i j k => MvPolynomial.X none ^ T.expo i j k) u v w

theorem Nbig_nonneg : 0 ≤ T.Nbig :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- the generic matrix is `z^N • ι_x τ_z` -/
theorem Mpoly_map :
    T.Mpoly.map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) =
      ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ T.Nbig.toNat) •
        contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃)) (fun v => genPt (some v)) := by
  set z : Kzx m₁ m₂ m₃ := genPt none
  have hz : z ≠ 0 := by
    intro h0
    have : (MvPolynomial.X (none : ZX m₁ m₂ m₃) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 :=
      IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (by
        rw [map_zero]; exact h0)
    exact MvPolynomial.X_ne_zero _ this
  have hpow : ∀ i j k, z ^ T.expo i j k = z ^ T.Nbig.toNat * z ^ (-(T.K i j k)) := by
    intro i j k
    rw [← zpow_natCast, T.expo_cast, ← zpow_natCast, Int.toNat_of_nonneg T.Nbig_nonneg,
      sub_eq_add_neg, zpow_add₀ hz]
  ext v w
  simp only [map_apply, Mpoly, of_apply, map_sum, map_mul, Matrix.smul_apply, contract,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := map_altExtendR (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)).toAddMonoidHom
    (fun i j k => MvPolynomial.X none ^ T.expo i j k) u v w
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_pow] at h1
  rw [h1]
  change genPt (some u) * altExtendR (fun i j k => z ^ T.expo i j k) u v w = _
  simp only [hpow, altExtendR_mul, altExtendR_eq, tauZ]
  ring

theorem rank_Mpoly_map :
    (T.Mpoly.map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))).rank = twoR T := by
  rw [Mpoly_map, twoR]
  apply rank_smul_of_mem_nonZeroDivisors
  apply mem_nonZeroDivisors_of_ne_zero
  apply pow_ne_zero
  intro h0
  have : (MvPolynomial.X (none : ZX m₁ m₂ m₃) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 :=
    IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (by
      rw [map_zero]; exact h0)
  exact MvPolynomial.X_ne_zero _ this

end Trio

section Spec

variable (T : Trio m₁ m₂ m₃) {L : Type*} [Field L] [Algebra ℂ L]

/-- the specialization `z ↦ 1 + ε`, `x ↦ v + ε q` -/
def spec (v q : Idx m₁ m₂ m₃ → L) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] L[X] :=
  MvPolynomial.aeval fun o => Option.elim o (X + 1) (fun u => C (v u) + X * C (q u))

theorem Mpoly_spec_apply (v q : Idx m₁ m₂ m₃ → L) (x y : Idx m₁ m₂ m₃) :
    (T.Mpoly.map (spec v q)) x y = ∑ u, (C (v u) + X * C (q u)) *
      altExtendR (fun i j k => ((X : L[X]) + 1) ^ T.expo i j k) u x y := by
  simp only [map_apply, Trio.Mpoly, of_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := map_altExtendR (spec v q : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* L[X]).toAddMonoidHom
    (fun i j k => MvPolynomial.X none ^ T.expo i j k) u x y
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_pow] at h1
  change spec v q (MvPolynomial.X (some u)) * _ = _
  rw [show ((spec v q : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* L[X]) (altExtendR
    (fun i j k => MvPolynomial.X none ^ T.expo i j k) u x y)) = spec v q (altExtendR
    (fun i j k => MvPolynomial.X none ^ T.expo i j k) u x y) from rfl] at h1
  rw [h1]
  simp [spec]

omit [Algebra ℂ L] in
theorem coeff_altExtendR (k : ℕ) (u x y : Idx m₁ m₂ m₃) :
    (altExtendR (fun i j k => ((X : L[X]) + 1) ^ T.expo i j k) u x y).coeff k =
      altExtend (fun i j k' => (((T.expo i j k').choose k : ℕ) : L)) u x y := by
  have h1 := map_altExtendR (lcoeff L k).toAddMonoidHom
    (fun i j k => ((X : L[X]) + 1) ^ T.expo i j k) u x y
  simp only [LinearMap.toAddMonoidHom_coe, lcoeff_apply, coeff_X_add_one_pow] at h1
  rw [h1, altExtendR_eq]

omit [Algebra ℂ L] in
theorem coeff_zero_entry (a b : L) (w : L[X]) : ((C a + X * C b) * w).coeff 0 = a * w.coeff 0 := by
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_X_mul_zero, add_zero]

omit [Algebra ℂ L] in
theorem coeff_one_entry (a b : L) (w : L[X]) :
    ((C a + X * C b) * w).coeff 1 = a * w.coeff 1 + b * w.coeff 0 := by
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_X_mul, coeff_C_mul]

theorem spec_coeff0 (v q : Idx m₁ m₂ m₃ → L) (hv : v ∈ zeroSum) (x y : Idx m₁ m₂ m₃) :
    ((T.Mpoly.map (spec v q)) x y).coeff 0 = 0 := by
  rw [Mpoly_spec_apply, finsetSum_coeff]
  simp_rw [coeff_zero_entry, coeff_altExtendR, Nat.choose_zero_right, Nat.cast_one]
  have := congrFun (congrFun (contract_Jform_of_mem hv) x) y
  simpa [contract, Jform] using this

theorem spec_coeff1 [Algebra ℝ L] (v q : Idx m₁ m₂ m₃ → L) (hv : v ∈ zeroSum)
    (x y : Idx m₁ m₂ m₃) :
    ((T.Mpoly.map (spec v q)) x y).coeff 1 = (contract T.Sneg v + contract Jform q) x y := by
  rw [Mpoly_spec_apply, finsetSum_coeff]
  simp_rw [coeff_one_entry, coeff_altExtendR, Nat.choose_one_right, Nat.choose_zero_right,
    Nat.cast_one]
  have he : ∀ u, altExtend (fun i j k => ((T.expo i j k : ℕ) : L)) u x y =
      (T.Nbig : L) * Jform u x y + T.Sneg u x y := by
    intro u
    have : (fun i j k => ((T.expo i j k : ℕ) : L)) =
        fun i j k => (T.Nbig : L) + algebraMap ℝ L (-(T.K i j k : ℝ)) := by
      funext i j k
      rw [map_neg, map_intCast, ← Int.cast_natCast, T.expo_cast, Int.cast_sub]; ring
    rw [this, altExtend_add, altExtend_const_mul]; rfl
  have hJ := congrFun (congrFun (contract_Jform_of_mem hv) x) y
  simp only [contract, Matrix.zero_apply] at hJ
  simp only [he, Matrix.add_apply, contract, mul_add, Finset.sum_add_distrib]
  have h0 : ∑ u, v u * ((T.Nbig : L) * Jform u x y) = 0 := by
    rw [← mul_zero (T.Nbig : L), ← hJ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h0, zero_add]
  rfl

/-- **B2.2** over any field containing `ℂ` -/
theorem localTest_le_twoR_gen_proof : LocalTestLeTwoRGenStmt := by
  intro L _ _ _ m₁ m₂ m₃ T v p hv
  rw [T.contract_Sexp_add v p hv]
  set q : Idx m₁ m₂ m₃ → L := p + fun u => algebraMap ℝ L (T.bvec u) * v u
  set B := contract T.Sneg v + contract Jform q
  by_contra hlt
  push Not at hlt
  obtain ⟨r, c, hrc⟩ := Matrix.exists_submatrix_det_ne_zero B
  -- the generic minor vanishes
  have hgen : (T.Mpoly.submatrix r c).det = 0 := by
    apply IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
    rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    by_contra hne
    have := Matrix.le_rank_of_submatrix_det_ne_zero _ r c hne
    rw [T.rank_Mpoly_map] at this
    omega
  -- its specialization vanishes
  set Y := T.Mpoly.map (spec v q)
  have hY : (Y.submatrix r c).det = 0 := by
    have := congrArg (spec v q) hgen
    rw [map_zero, AlgHom.map_det] at this
    rw [← this]; rfl
  -- `Y = X • Y'`
  set Y' : Matrix _ _ L[X] := Y.map divX
  have hYY : Y = (X : L[X]) • Y' := by
    refine Matrix.ext fun x y => ?_
    have h := X_mul_divX_add (Y x y)
    rw [spec_coeff0 T v q hv x y, map_zero, add_zero] at h
    rw [Matrix.smul_apply, smul_eq_mul]
    exact h.symm
  have hY' : (Y'.submatrix r c).det = 0 := by
    have hs : ((X : L[X]) • Y').submatrix r c = (X : L[X]) • Y'.submatrix r c := rfl
    rw [hYY, hs, det_smul] at hY
    exact (mul_eq_zero.1 hY).resolve_left (pow_ne_zero _ X_ne_zero)
  have hev : Y'.map (Polynomial.evalRingHom 0) = B := by
    refine Matrix.ext fun x y => ?_
    simp only [map_apply, Polynomial.coe_evalRingHom, Y']
    rw [← coeff_zero_eq_eval_zero, coeff_divX, spec_coeff1 T v q hv x y]
  apply hrc
  have := congrArg (Polynomial.evalRingHom (0 : L)) hY'
  rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hev] at this
  exact this

/-- **B2.2** as stated (over `ℂ`) -/
theorem localTest_le_twoR_proof : LocalTestLeTwoRStmt := by
  intro m₁ m₂ m₃ T v p hv
  exact localTest_le_twoR_gen_proof T v p hv

end Spec

end Circle
