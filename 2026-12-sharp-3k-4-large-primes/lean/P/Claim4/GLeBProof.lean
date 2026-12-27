import P.Claim4.CurveAlg
import Mathlib.Algebra.CharZero.Infinite

/-!
# `g ≤ b` from the scalar test (secondsections.md l.169–173; paper w1-second.tex, (O2))

**Statement** (`Trio.gGen_le_bGen`): if the scalar test holds, i.e. the matrix `M₀ = ι_x S + ι_p J` of the
simultaneous test at the generic point has rank at least the generic rank of `ι_x τ_z` (`Trio.ScalarTest`; the source
gets `rank M₀ = 2r` from Prop. localtest and Thm. rk), then `g ≤ b_D`.

**Proof** (ranks of one matrix, `Claim4.gMat`, GForm.lean). Choose a nonsingular block `M₀[r, c]` of size
`rank M₀` and finitely many direction pairs and coefficients attaining `g` (`exists_rank_gMat_eq_bMax`). Over the
ring `R = ℂ[z, x, directions, coefficients]` form the generic matrix `G = gMat(ι_x τ̃_z, …)`, `τ̃_z = z^{Kmax} τ_z`.
1. Along the curve `z = 1 + t`, `x = x₀ + t p`, directions `v + t w` (`φ₀ : R → KE[t]`), every matrix is `t` times a
   polynomial matrix whose value at `t = 0` is the matrix of the simultaneous test (`curve_split`,
   `curveMat_eval_Sexp`). So `G ↦ (unit) · G_t` over `KE(t)`, and `G_t(0)` is the matrix computing `g`:
   `g ≤ rank_{KE(t)} G_t ≤ rank_{Frac R} G` (`rank_eval_le_rank_fraction`, `rank_map_le_rank_fraction`).
2. A minor of `G` of size `rank_{Frac R} G` and the block `det (ι_x τ̃_z)[r, c]` are nonzero polynomials; specialize
   the direction and coefficient variables to values in `K₁ = ℂ(z, x)` where both survive
   (`MvPolynomial.exists_eval_ne_zero'`, via `sumRingEquiv`). There `G` becomes (a unit times) the matrix of a
   combination of second forms of `ξ ↦ ι_ξ τ_z` at the generic point, with directions in one list, so its rank
   is at most `b_D` (`rank_gMat_le_bMax`; maximality of the generic point `isMax_tauZ_gen`; the rank of the block is
   right by the scalar test).
-/

open Matrix Polynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the field `ℂ(z, x)` of `b_D` -/
abbrev K1 (m₁ m₂ m₃ : ℕ) := GenField (Option (Idx m₁ m₂ m₃)) ℂ

/-- the generic `z` -/
def zGen : K1 m₁ m₂ m₃ := genPt none

/-- the generic `x` -/
def xGen : Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃ := fun v => genPt (some v)

theorem zGen_ne_zero : (zGen : K1 m₁ m₂ m₃) ≠ 0 := by
  rw [zGen, genPt]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- **the scalar test** (named input; secondsections.md l.33, paper Prop. localtest + Thm. rk): the matrix
`M₀ = ι_x S + ι_p J` at the generic point has rank at least the generic rank of `ι_x τ_z` -/
def ScalarTest : Prop :=
  (contract (T.tauZ (zGen : K1 m₁ m₂ m₃)) xGen).rank ≤
    (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank

/-- the polynomial tensor with entries `Z^{Kmax − K}` -/
def tauPow {A : Type*} [CommRing A] (Z : A) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → A :=
  altE fun i j k => Z ^ T.ex i j k

theorem map_tauPow {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (Z : A) (u v w : Idx m₁ m₂ m₃) :
    f (T.tauPow Z u v w) = T.tauPow (f Z) u v w := by
  rw [tauPow, map_altE]; simp only [map_pow]; rfl

theorem tauPow_eq {F : Type*} [Field F] {z : F} (hz : z ≠ 0) :
    T.tauPow z = fun u v w => z ^ T.Kmax * T.tauZ z u v w := by
  funext u v w
  rw [tauPow, tauZ, ← altE_eq, ← altE_mul]
  congr 1
  funext i j k
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz, T.ex_cast]
  ring_nf

theorem contract_tauPow {F : Type*} [Field F] {z : F} (hz : z ≠ 0) (ξ : Idx m₁ m₂ m₃ → F) :
    contract (T.tauPow z) ξ = z ^ T.Kmax • contract (T.tauZ z) ξ := by
  rw [T.tauPow_eq hz, ← contr_eq, contr_mul_left]; rfl

theorem tri_eq_toLin {F : Type*} [Field F] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F)
    (ξ : Idx m₁ m₂ m₃ → F) : tri τ ξ = Matrix.toLinearMap₂' F (contract τ ξ) := rfl

/-- **the generic point is a maximal point** of `ξ ↦ ι_ξ τ_z` over `ℂ(z, x)` -/
theorem isMax_tauZ_gen : Claim4.IsMaxPoint (tri (T.tauZ (zGen : K1 m₁ m₂ m₃))) xGen := by
  intro ξ
  rw [tri_eq_toLin, tri_eq_toLin, Claim4.finrank_range_toLinearMap₂', Claim4.finrank_range_toLinearMap₂']
  set R₀ := MvPolynomial (Option (Idx m₁ m₂ m₃)) ℂ
  set Mg : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R₀ :=
    contr (T.tauPow (MvPolynomial.X none)) (fun v => MvPolynomial.X (some v))
  set ψ : R₀ →+* K1 m₁ m₂ m₃ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (K1 m₁ m₂ m₃)) (fun o => Option.elim o zGen ξ)
  have hz : IsUnit ((zGen : K1 m₁ m₂ m₃) ^ T.Kmax) := (isUnit_iff_ne_zero.2 zGen_ne_zero).pow _
  have h1 : Mg.map ψ = (zGen : K1 m₁ m₂ m₃) ^ T.Kmax • contract (T.tauZ zGen) ξ := by
    rw [contr_map, ← contract_tauPow T zGen_ne_zero]
    have hX : ∀ o, ψ (MvPolynomial.X o) = Option.elim o zGen ξ := fun o => MvPolynomial.eval₂Hom_X' _ _ _
    simp only [map_tauPow, hX]
    rfl
  have h2 : Mg.map (algebraMap R₀ (FractionRing R₀)) = (zGen : K1 m₁ m₂ m₃) ^ T.Kmax • contract (T.tauZ zGen) xGen := by
    rw [contr_map, ← contract_tauPow T zGen_ne_zero]
    simp only [map_tauPow]
    rfl
  have := Claim4.rank_map_le_rank_fraction ψ Mg
  rw [h1, h2, Claim4.rank_smul_of_isUnit hz, Claim4.rank_smul_of_isUnit hz] at this
  exact this

/-! ### The generic matrix -/

/-- variables for the directions `(pair, side, coordinate)` and the coefficients -/
abbrev DV (m₁ m₂ m₃ N : ℕ) := (Fin N × Bool × Idx m₁ m₂ m₃) ⊕ Fin N

/-- the generic ring `ℂ[directions, coefficients, z, x]` -/
abbrev RG (m₁ m₂ m₃ N : ℕ) := MvPolynomial (DV m₁ m₂ m₃ N ⊕ Option (Idx m₁ m₂ m₃)) ℂ

/-- generic direction on list `l a` -/
def dirG {N : ℕ} (l : Fin N → Fin 3) (a : Fin N) (b : Bool) : Idx m₁ m₂ m₃ → RG m₁ m₂ m₃ N :=
  fun v => if listOf v = l a then MvPolynomial.X (Sum.inl (Sum.inl (a, b, v))) else 0

/-- the generic `ι_x τ̃_z` -/
def matG (N : ℕ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RG m₁ m₂ m₃ N) :=
  contr (T.tauPow (MvPolynomial.X (Sum.inr none))) (fun v => MvPolynomial.X (Sum.inr (some v)))

/-- **the generic matrix** of a combination of second forms -/
def genG {N d : ℕ} (l : Fin N → Fin 3) (r c : Fin d → Idx m₁ m₂ m₃) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RG m₁ m₂ m₃ N) :=
  Claim4.gMat (T.matG N) r c (fun a => MvPolynomial.X (Sum.inl (Sum.inr a)))
    (fun a => contr (T.tauPow (MvPolynomial.X (Sum.inr none))) (dirG l a false))
    (fun a => contr (T.tauPow (MvPolynomial.X (Sum.inr none))) (dirG l a true))

theorem det_submatrix_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) A) {d : ℕ} (r c : Fin d → Idx m₁ m₂ m₃) :
    f (M.submatrix r c).det = ((M.map f).submatrix r c).det := by
  rw [RingHom.map_det]; rfl

/-- **step 1: the curve.** The rank computing `g` is at most the generic rank, and the generic block is nonzero. -/
theorem curve_step {N d : ℕ} (l : Fin N → Fin 3) (r c : Fin d → Idx m₁ m₂ m₃)
    (coef : Fin N → KE m₁ m₂ m₃) (dv dw : Fin N → Bool → Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)
    (hE : ∀ a b, dv a b ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _)) (hv : ∀ a b, dv a b ∈ onList (l a))
    (hw : ∀ a b, dw a b ∈ onList (l a))
    (hδ : ((contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 +
      contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).submatrix r c).det ≠ 0) :
    (Claim4.gMat (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform genPt) r c coef
        (fun a => contract T.Sexp (dv a false) + contract Jform (dw a false))
        (fun a => contract T.Sexp (dv a true) + contract Jform (dw a true))).rank ≤
      ((T.genG l r c).map (algebraMap _ (FractionRing (RG m₁ m₂ m₃ N)))).rank ∧
    ((T.matG N).submatrix r c).det ≠ 0 := by
  set p' : Idx m₁ m₂ m₃ → (KE m₁ m₂ m₃) := genPt + T.startMul genE4
  set dw' : Fin N → Bool → Idx m₁ m₂ m₃ → (KE m₁ m₂ m₃) := fun a b => dw a b + T.startMul (dv a b)
  have hw' : ∀ a b, dw' a b ∈ onList (l a) := fun a b =>
    (onList (l a)).add_mem (hw a b) (T.startMul_onList (hv a b))
  set val : DV m₁ m₂ m₃ N ⊕ Option (Idx m₁ m₂ m₃) → (KE m₁ m₂ m₃)[X] :=
    Sum.elim (Sum.elim (fun x => Polynomial.C (dv x.1 x.2.1 x.2.2) + X * Polynomial.C (dw' x.1 x.2.1 x.2.2)) (fun a => Polynomial.C (coef a)))
      (fun o => Option.elim o (1 + X) (fun v => Polynomial.C (genE4 v) + X * Polynomial.C (p' v)))
  set φ₀ : RG m₁ m₂ m₃ N →+* (KE m₁ m₂ m₃)[X] := MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)[X]) val
  have hX : ∀ o, φ₀ (MvPolynomial.X o) = val o := fun o => MvPolynomial.eval₂Hom_X' _ _ _
  set Mt := T.curveMat genE4 p'
  set Nt : Fin N → Bool → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (KE m₁ m₂ m₃)[X] := fun a b => T.curveMat (dv a b) (dw' a b)
  have hM : (T.matG N).map φ₀ = (X : (KE m₁ m₂ m₃)[X]) • Mt := by
    rw [matG, contr_map]
    simp only [map_tauPow, hX]
    exact T.curve_split genE4_mem p'
  have hN : ∀ a b, (contr (T.tauPow (MvPolynomial.X (Sum.inr none))) (dirG l a b)).map φ₀ =
      (X : (KE m₁ m₂ m₃)[X]) • Nt a b := by
    intro a b
    rw [contr_map]
    simp only [map_tauPow, hX]
    have hd : (fun u => φ₀ (dirG l a b u)) = fun u => Polynomial.C (dv a b u) + X * Polynomial.C (dw' a b u) := by
      funext u
      simp only [dirG]
      split_ifs with h
      · rw [hX]; rfl
      · rw [map_zero, hv a b u h, hw' a b u h, map_zero, mul_zero, add_zero]
    rw [hd]
    exact T.curve_split (hE a b) (dw' a b)
  have hc : ∀ a, φ₀ (MvPolynomial.X (Sum.inl (Sum.inr a))) = Polynomial.C (coef a) := fun a => hX _
  -- `G_t`, polynomial in `t`
  set Gt := Claim4.gMat Mt r c (fun a => Polynomial.C (coef a)) (fun a => Nt a false) (fun a => Nt a true)
  have hGt0 : Gt.map (evalRingHom 0) = Claim4.gMat (contract (T.Sexp (F := (KE m₁ m₂ m₃))) genE4 +
      contract Jform genPt) r c coef (fun a => contract T.Sexp (dv a false) + contract Jform (dw a false))
      (fun a => contract T.Sexp (dv a true) + contract Jform (dw a true)) := by
    rw [Claim4.gMat_map]
    congr 1
    · exact T.curveMat_eval_Sexp genE4_mem genPt
    · funext a; simp
    · funext a; exact T.curveMat_eval_Sexp (hE a false) (dw a false)
    · funext a; exact T.curveMat_eval_Sexp (hE a true) (dw a true)
  set α := algebraMap (KE m₁ m₂ m₃)[X] (FractionRing (KE m₁ m₂ m₃)[X])
  have hs : IsUnit (α X) := isUnit_iff_ne_zero.2
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 Polynomial.X_ne_zero)
  have hsm : ∀ A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (KE m₁ m₂ m₃)[X], ((X : (KE m₁ m₂ m₃)[X]) • A).map α = α X • A.map α :=
    fun A => Matrix.map_smul' _ _ _ (map_mul α)
  have hGG : (T.genG l r c).map (α.comp φ₀) =
      Claim4.gMat (α X • Mt.map α) r c (fun a => α (Polynomial.C (coef a))) (fun a => α X • (Nt a false).map α)
        (fun a => α X • (Nt a true).map α) := by
    have e : (T.genG l r c).map (α.comp φ₀) = ((T.genG l r c).map φ₀).map α := by ext; rfl
    rw [e, genG, Claim4.gMat_map, Claim4.gMat_map, hM]
    simp only [hN, hsm, Function.comp_def, hc]
  obtain ⟨u, hu, hgu⟩ := Claim4.gMat_smul (α X) hs (Mt.map α) r c (fun a => α (Polynomial.C (coef a)))
    (fun a => (Nt a false).map α) (fun a => (Nt a true).map α)
  have hGtα : Gt.map α = Claim4.gMat (Mt.map α) r c (fun a => α (Polynomial.C (coef a))) (fun a => (Nt a false).map α)
      (fun a => (Nt a true).map α) := by rw [Claim4.gMat_map]; rfl
  refine ⟨?_, ?_⟩
  · calc _ = (Gt.map (evalRingHom 0)).rank := by rw [hGt0]
      _ ≤ (Gt.map α).rank := rank_eval_le_rank_fraction Gt 0
      _ = ((T.genG l r c).map (α.comp φ₀)).rank := by
          rw [hGG, hgu, Claim4.rank_smul_of_isUnit hu, hGtα]
      _ ≤ _ := Claim4.rank_map_le_rank_fraction _ _
  · intro h0
    have h1 := det_submatrix_map φ₀ (T.matG N) r c
    rw [h0, map_zero, hM, show ((X : (KE m₁ m₂ m₃)[X]) • Mt).submatrix r c = (X : (KE m₁ m₂ m₃)[X]) • Mt.submatrix r c from rfl,
      Matrix.det_smul] at h1
    have h2 := det_submatrix_map (evalRingHom (0 : (KE m₁ m₂ m₃))) Mt r c
    rw [show Mt.map (evalRingHom 0) = _ from T.curveMat_eval_Sexp genE4_mem genPt] at h2
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact absurd h3 (pow_ne_zero _ Polynomial.X_ne_zero)
    · rw [h3, map_zero] at h2
      exact hδ h2.symm

/-- a nonzero generic polynomial survives some specialization of the direction and coefficient variables in
`ℂ(z, x)` (the variables `z, x` going to the generic point) -/
theorem exists_spec_ne_zero {N : ℕ} {f : RG m₁ m₂ m₃ N} (hf : f ≠ 0) :
    ∃ c₀ : DV m₁ m₂ m₃ N → K1 m₁ m₂ m₃,
      MvPolynomial.eval₂Hom (algebraMap ℂ (K1 m₁ m₂ m₃)) (Sum.elim c₀ fun o => genPt o) f ≠ 0 := by
  set R₀ := MvPolynomial (Option (Idx m₁ m₂ m₃)) ℂ
  set Θ : RG m₁ m₂ m₃ N →+* MvPolynomial (DV m₁ m₂ m₃ N) (K1 m₁ m₂ m₃) :=
    (MvPolynomial.map (algebraMap R₀ (K1 m₁ m₂ m₃))).comp
      (MvPolynomial.sumRingEquiv ℂ (DV m₁ m₂ m₃ N) (Option (Idx m₁ m₂ m₃))).toRingHom
  have hΘ : Function.Injective Θ :=
    (MvPolynomial.map_injective _ (IsFractionRing.injective R₀ (K1 m₁ m₂ m₃))).comp
      (MvPolynomial.sumRingEquiv ℂ (DV m₁ m₂ m₃ N) (Option (Idx m₁ m₂ m₃))).injective
  obtain ⟨x, hx⟩ := MvPolynomial.exists_eval_ne_zero' ((map_ne_zero_iff Θ hΘ).2 hf)
  refine ⟨x, ?_⟩
  have e : (MvPolynomial.eval x).comp Θ =
      MvPolynomial.eval₂Hom (algebraMap ℂ (K1 m₁ m₂ m₃)) (Sum.elim x fun o => genPt o) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show MvPolynomial.eval x (MvPolynomial.map (algebraMap R₀ (K1 m₁ m₂ m₃))
        (MvPolynomial.sumRingEquiv ℂ (DV m₁ m₂ m₃ N) (Option (Idx m₁ m₂ m₃)) (MvPolynomial.C a))) = _
      rw [MvPolynomial.sumRingEquiv_C, MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.eval₂Hom_C,
        IsScalarTower.algebraMap_apply ℂ R₀ (K1 m₁ m₂ m₃), MvPolynomial.algebraMap_eq]
    · rintro (d | o)
      · show MvPolynomial.eval x (MvPolynomial.map (algebraMap R₀ (K1 m₁ m₂ m₃))
          (MvPolynomial.sumRingEquiv ℂ (DV m₁ m₂ m₃ N) (Option (Idx m₁ m₂ m₃)) (MvPolynomial.X (Sum.inl d)))) = _
        rw [MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.map_X, MvPolynomial.eval_X,
          MvPolynomial.eval₂Hom_X', Sum.elim_inl]
      · show MvPolynomial.eval x (MvPolynomial.map (algebraMap R₀ (K1 m₁ m₂ m₃))
          (MvPolynomial.sumRingEquiv ℂ (DV m₁ m₂ m₃ N) (Option (Idx m₁ m₂ m₃)) (MvPolynomial.X (Sum.inr o)))) = _
        rw [MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C, MvPolynomial.eval_C,
          MvPolynomial.eval₂Hom_X', Sum.elim_inr]
        rfl
  rw [← e]
  exact hx

/-- **step 2: the generic point.** The generic rank of `G` is at most `b_D`. -/
theorem generic_step (hsc : T.ScalarTest) {N : ℕ} (l : Fin N → Fin 3)
    (r c : Fin (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 +
      contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank → Idx m₁ m₂ m₃)
    (hδ : ((T.matG N).submatrix r c).det ≠ 0) :
    ((T.genG l r c).map (algebraMap _ (FractionRing (RG m₁ m₂ m₃ N)))).rank ≤ T.bGen := by
  obtain ⟨r', c', h'⟩ := Claim4.exists_det_ne_zero_of_rank_fraction (T.genG l r c)
  obtain ⟨c₀, hc₀⟩ := exists_spec_ne_zero (mul_ne_zero h' hδ)
  set ψ : RG m₁ m₂ m₃ N →+* K1 m₁ m₂ m₃ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (K1 m₁ m₂ m₃)) (Sum.elim c₀ fun o => genPt o)
  have hX : ∀ o, ψ (MvPolynomial.X o) = Sum.elim c₀ (fun o => genPt o) o := fun o =>
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [map_mul] at hc₀
  have hG' := left_ne_zero_of_mul hc₀
  have hM' := right_ne_zero_of_mul hc₀
  set z : K1 m₁ m₂ m₃ := zGen
  have hz : IsUnit (z ^ T.Kmax) := (isUnit_iff_ne_zero.2 zGen_ne_zero).pow _
  set dirK : Fin N → Bool → Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃ :=
    fun a b v => if listOf v = l a then c₀ (Sum.inl (a, b, v)) else 0
  have hdirK : ∀ a b, dirK a b ∈ onList (l a) := fun a b v hv => by simp [dirK, hv]
  have hMψ : (T.matG N).map ψ = z ^ T.Kmax • contract (T.tauZ z) xGen := by
    rw [matG, contr_map, ← contract_tauPow T zGen_ne_zero]
    simp only [map_tauPow, hX]
    rfl
  have hNψ : ∀ a b, (contr (T.tauPow (MvPolynomial.X (Sum.inr none))) (dirG l a b)).map ψ =
      z ^ T.Kmax • contract (T.tauZ z) (dirK a b) := by
    intro a b
    rw [contr_map, ← contract_tauPow T zGen_ne_zero]
    simp only [map_tauPow, hX]
    congr 1
    funext v
    simp only [dirG, dirK]
    split_ifs
    · rw [hX]; rfl
    · exact map_zero ψ
  have hGψ : (T.genG l r c).map ψ = Claim4.gMat (z ^ T.Kmax • contract (T.tauZ z) xGen) r c
      (fun a => c₀ (Sum.inr a)) (fun a => z ^ T.Kmax • contract (T.tauZ z) (dirK a false))
      (fun a => z ^ T.Kmax • contract (T.tauZ z) (dirK a true)) := by
    rw [genG, Claim4.gMat_map, hMψ]
    simp only [hNψ, Function.comp_def, hX]
    rfl
  obtain ⟨u, hu, hgu⟩ := Claim4.gMat_smul (z ^ T.Kmax) hz (contract (T.tauZ z) xGen) r c
    (fun a => c₀ (Sum.inr a)) (fun a => contract (T.tauZ z) (dirK a false))
    (fun a => contract (T.tauZ z) (dirK a true))
  -- the block at the generic point
  have hδz : ((contract (T.tauZ z) xGen).submatrix r c).det ≠ 0 := by
    intro h0
    apply hM'
    rw [det_submatrix_map, hMψ,
      show (z ^ T.Kmax • contract (T.tauZ z) xGen).submatrix r c =
        z ^ T.Kmax • (contract (T.tauZ z) xGen).submatrix r c from rfl, Matrix.det_smul, h0, mul_zero]
  have hrk : (contract (T.tauZ z) xGen).rank = Fintype.card (Fin (contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 +
      contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank) := by
    rw [Fintype.card_fin]
    exact le_antisymm hsc (Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c hδz)
  calc _ ≤ ((T.genG l r c).map ψ).rank := Claim4.le_rank_map_of_det ψ _ r' c' hG'
    _ = (Claim4.gMat (contract (T.tauZ z) xGen) r c (fun a => c₀ (Sum.inr a))
          (fun a => contract (T.tauZ z) (dirK a false)) (fun a => contract (T.tauZ z) (dirK a true))).rank := by
        rw [hGψ, hgu, Claim4.rank_smul_of_isUnit hu]
    _ ≤ Claim4.bMax (tri (T.tauZ z)) xGen pairsD :=
        Claim4.rank_gMat_le_bMax (tri (T.tauZ z)) (contract (T.tauZ z)) (fun ξ => rfl)
          (fun ξ u => tri_altExtend_self₂₃ _ ξ u) T.isMax_tauZ_gen pairsD r c hδz hrk
          (contr_altE_transpose _ _) (fun a => dirK a false) (fun a => dirK a true)
          (fun a => ⟨l a, hdirK a false, hdirK a true⟩) _
    _ = T.bGen := rfl

/-- **`g ≤ b_D` from the scalar test** (secondsections.md l.169–173) -/
theorem gGen_le_bGen (hsc : T.ScalarTest) : T.gGen ≤ T.bGen := by
  set M₀ := contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)
  obtain ⟨r, c, hδ⟩ := Circle.GenRank.exists_submatrix_det_ne_zero M₀
  have hLm : ∀ ξ : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃),
      T.simFamily ξ = Matrix.toLinearMap₂' (KE m₁ m₂ m₃)
        (contract T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) + contract Jform ξ.2) := fun ξ => by
    rw [map_add]; rfl
  have hL : ∀ ξ (u : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃), T.simFamily ξ u u = 0 := fun ξ u => by
    show tri T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) u u + tri Jform ξ.2 u u = 0
    rw [Sexp, Jform, tri_altExtend_self₂₃, tri_altExtend_self₂₃, add_zero]
  have halt : M₀ᵀ = -M₀ := by
    rw [Matrix.transpose_add, neg_add, Sexp, Jform, ← altE_eq, ← altE_eq, ← contr_eq, ← contr_eq,
      contr_altE_transpose, contr_altE_transpose]
  set ξ₀ : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) := (xE, genPt)
  set Lm : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) →
      Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (KE m₁ m₂ m₃) :=
    fun ξ => contract T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) + contract Jform ξ.2
  have hM₀ : Lm ξ₀ = M₀ := rfl
  have hδ' : ((Lm ξ₀).submatrix r c).det ≠ 0 := by rw [hM₀]; exact hδ
  have hrk' : (Lm ξ₀).rank = Fintype.card (Fin M₀.rank) := by rw [hM₀, Fintype.card_fin]
  have halt' : (Lm ξ₀)ᵀ = -Lm ξ₀ := by rw [hM₀]; exact halt
  have hmax : Claim4.IsMaxPoint T.simFamily ξ₀ := T.isMax_simFamily
  have hex := Claim4.exists_rank_gMat_eq_bMax (L := T.simFamily) (Lm := Lm) (ξ₀ := ξ₀) (k := Fin M₀.rank)
    (n := Idx m₁ m₂ m₃) (K := KE m₁ m₂ m₃) (X := ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃))
    hLm hL hmax pairsG r c hδ' hrk' halt'
  obtain ⟨N, p, q, coef, hpq, hG⟩ := hex
  choose l hl using hpq
  set dv : Fin N → Bool → Idx m₁ m₂ m₃ → KE m₁ m₂ m₃ :=
    fun a b => if b then ((q a).1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) else (p a).1
  set dw : Fin N → Bool → Idx m₁ m₂ m₃ → KE m₁ m₂ m₃ := fun a b => if b then (q a).2 else (p a).2
  have hE : ∀ a b, dv a b ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _) := fun a b => by
    cases b
    · exact (p a).1.2
    · exact (q a).1.2
  have hv : ∀ a b, dv a b ∈ onList (l a) := fun a b => by
    cases b
    · exact (hl a).1
    · exact (hl a).2.2.1
  have hw : ∀ a b, dw a b ∈ onList (l a) := fun a b => by
    cases b
    · exact (hl a).2.1
    · exact (hl a).2.2.2
  obtain ⟨h1, h2⟩ := T.curve_step l r c coef dv dw hE hv hw hδ
  have h3 := T.generic_step hsc l r c h2
  have hg : T.gGen = Claim4.bMax T.simFamily ((xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃),
      (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) pairsG := rfl
  rw [hg, ← hG]
  exact h1.trans h3

end Trio

end Circle
