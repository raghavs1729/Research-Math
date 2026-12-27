import P.S3.GraphPtSeedDefs

/-!
# S3/GraphPtSeedEval — the pencil determinant with the powers of `z` cleared, and its values at points

`pencil_eval`: there are `e` and `P' ∈ ℂ[z,x][X]` with `P' = z^e · det τ(Y − X x)_J` over `𝕂[X]`, and at every point
`p` with `z(p) ≠ 0` and every `β`: `P'(p)(β) = z(p)^e · det (ι_{Y(p) − β x(p)} τ(z(p)))_J`.
-/

open Circle

noncomputable section

namespace S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- a bound for the exponents `K_{ijk}` -/
def expBound (T : Trio m₁ m₂ m₃) : ℕ :=
  Finset.univ.sup fun ijk : Fin m₁ × Fin m₂ × Fin m₃ => (T.K ijk.1 ijk.2.1 ijk.2.2).toNat

theorem K_le_expBound (T : Trio m₁ m₂ m₃) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    T.K i j k ≤ (expBound T : ℤ) := by
  have h : (T.K i j k).toNat ≤ expBound T :=
    Finset.le_sup (f := fun ijk : Fin m₁ × Fin m₂ × Fin m₃ => (T.K ijk.1 ijk.2.1 ijk.2.2).toNat)
      (Finset.mem_univ (i, j, k))
  have := Int.self_le_toNat (T.K i j k)
  omega

/-- `z^{e₀} τ(z)` as a tensor of polynomials -/
def tauP (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R
  | Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) =>
      (MvPolynomial.X none : R) ^ ((expBound T : ℤ) - T.K i j k).toNat
  | Sum.inl i, Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) =>
      -(MvPolynomial.X none : R) ^ ((expBound T : ℤ) - T.K i j k).toNat
  | Sum.inr (Sum.inl j), Sum.inl i, Sum.inr (Sum.inr k) =>
      -(MvPolynomial.X none : R) ^ ((expBound T : ℤ) - T.K i j k).toNat
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k), Sum.inl i =>
      (MvPolynomial.X none : R) ^ ((expBound T : ℤ) - T.K i j k).toNat
  | Sum.inr (Sum.inr k), Sum.inl i, Sum.inr (Sum.inl j) =>
      (MvPolynomial.X none : R) ^ ((expBound T : ℤ) - T.K i j k).toNat
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j), Sum.inl i =>
      -(MvPolynomial.X none : R) ^ ((expBound T : ℤ) - T.K i j k).toNat
  | _, _, _ => 0

theorem tauP_map (T : Trio m₁ m₂ m₃) {F : Type*} [Field F] (φ : R →+* F)
    (hz : φ (MvPolynomial.X none) ≠ 0) (u a b : Idx m₁ m₂ m₃) :
    φ (tauP T u a b) = φ (MvPolynomial.X none) ^ expBound T * T.tauZ (φ (MvPolynomial.X none)) u a b := by
  have key : ∀ i j k, φ (MvPolynomial.X none) ^ ((expBound T : ℤ) - T.K i j k).toNat =
      φ (MvPolynomial.X none) ^ expBound T * φ (MvPolynomial.X none) ^ (-(T.K i j k)) := by
    intro i j k
    have h := K_le_expBound T i j k
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz, Int.toNat_of_nonneg (by omega)]
    congr 1
  rcases u with u | u | u <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [tauP, Trio.tauZ, altExtend, key]

/-- the pencil matrix with the powers of `z` cleared, over `ℂ[z,x][X]` -/
def pencilMatP (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → R) (J : Finset (Idx m₁ m₂ m₃)) :
    Matrix J J (Polynomial R) :=
  Matrix.of fun a b => ∑ u, (Polynomial.C (Y u) - Polynomial.X * Polynomial.C (MvPolynomial.X (some u))) *
    Polynomial.C (tauP T u a.1 b.1)

theorem pencilMatP_map (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → R) (J : Finset (Idx m₁ m₂ m₃)) :
    (pencilMatP T Y J).det.map (algebraMap R K) =
      Polynomial.C ((genPt (none : ZX m₁ m₂ m₃) : K) ^ (expBound T * J.card)) * (pencilMat T Y J).det := by
  have hz : algebraMap R K (MvPolynomial.X none) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R K)]
    exact MvPolynomial.X_ne_zero _
  have hM : (Polynomial.mapRingHom (algebraMap R K)).mapMatrix (pencilMatP T Y J) =
      Polynomial.C ((genPt (none : ZX m₁ m₂ m₃) : K) ^ expBound T) • pencilMat T Y J := by
    refine Matrix.ext fun a b => ?_
    show Polynomial.mapRingHom (algebraMap R K) (pencilMatP T Y J a b) =
      Polynomial.C ((genPt (none : ZX m₁ m₂ m₃) : K) ^ expBound T) * pencilMat T Y J a b
    rw [pencilMatP, pencilMat, Matrix.of_apply, Matrix.of_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_sub, map_mul]
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X, tauP_map T (algebraMap R K) hz,
      Polynomial.C_mul, genPt]
    ring
  have h1 : (pencilMatP T Y J).det.map (algebraMap R K) =
      ((Polynomial.mapRingHom (algebraMap R K)).mapMatrix (pencilMatP T Y J)).det := by
    rw [← RingHom.map_det]; rfl
  rw [h1, hM, Matrix.det_smul, Fintype.card_coe, ← map_pow, ← pow_mul]

theorem pencilMatP_eval (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → R) (J : Finset (Idx m₁ m₂ m₃))
    (p : ZX m₁ m₂ m₃ → ℂ) (hp : p none ≠ 0) (β : ℂ) :
    ((pencilMatP T Y J).det.map (MvPolynomial.eval p)).eval β =
      p none ^ (expBound T * J.card) * (Matrix.of fun a b : J => contract (T.tauZ (p none))
        (fun c => MvPolynomial.eval p (Y c) - β * p (some c)) a.1 b.1).det := by
  have hz : (MvPolynomial.eval p) (MvPolynomial.X none : R) ≠ 0 := by simpa using hp
  set ψ : Polynomial R →+* ℂ :=
    (Polynomial.evalRingHom β).comp (Polynomial.mapRingHom (MvPolynomial.eval p)) with hψ
  have hM : ψ.mapMatrix (pencilMatP T Y J) =
      (p none ^ expBound T) • (Matrix.of fun a b : J => contract (T.tauZ (p none))
        (fun c => MvPolynomial.eval p (Y c) - β * p (some c)) a.1 b.1) := by
    refine Matrix.ext fun a b => ?_
    show ψ (pencilMatP T Y J a b) = p none ^ expBound T * contract (T.tauZ (p none))
        (fun c => MvPolynomial.eval p (Y c) - β * p (some c)) a.1 b.1
    rw [pencilMatP, Matrix.of_apply, map_sum, contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_sub, map_mul]
    simp only [hψ, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_C, Polynomial.eval_X, tauP_map T (MvPolynomial.eval p) hz,
      MvPolynomial.eval_X]
    ring
  have h1 : ((pencilMatP T Y J).det.map (MvPolynomial.eval p)).eval β =
      (ψ.mapMatrix (pencilMatP T Y J)).det := by
    rw [← RingHom.map_det]; rfl
  rw [h1, hM, Matrix.det_smul, Fintype.card_coe, ← pow_mul]

end S3.GPt
