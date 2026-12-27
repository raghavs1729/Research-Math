import P.Claim4.GForm
import P.Claim4.SpecRank
import P.Claim4.GLeB
import P.Claim4.GenMax

/-!
# The curve `z = 1 + t` through `τ_z` (algebra for `g ≤ b`, secondsections.md l.169–173)

`altExtend` and `contract` are defined over fields (Tensor.lean); `altE`, `contr` are the same definitions over a
commutative ring (they agree by `rfl` over a field), so that the tensors can live over polynomial rings.

With `Kmax ≥ K_{ijk}` and `e_{ijk} = Kmax − K_{ijk} ≥ 0`, the polynomial tensor `τ̃(t)` with entries `(1 + t)^{e}`
(it is `(1+t)^{Kmax} τ_{1+t}`) splits as `τ̃ = J + t τ₁`, `τ₁` with entries `q_e(t) = ∑_{i<e} (1+t)^i`, `q_e(0) = e`.
For `x₀ ∈ E` and any `p` (`curve_split`):

  `ι_{x₀ + t p} τ̃(t) = t · M(t)`,  `M(t) = ι_{x₀} τ₁(t) + ι_p τ̃(t)`,

and `M(0) = ι_{x₀} S_neg + ι_p J` (`curveMat_eval`). With `p = w + β v` this is the matrix `ι_v S + ι_w J` of the
simultaneous test (`curveMat_eval_Sexp`).
-/

open Matrix Polynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

section ring

variable {A B : Type*} [CommRing A] [CommRing B]

/-- `altExtend` over a commutative ring -/
def altE (g : Fin m₁ → Fin m₂ → Fin m₃ → A) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → A
  | Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => g i j k
  | Sum.inl i, Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inl i, Sum.inr (Sum.inr k) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k), Sum.inl i => g i j k
  | Sum.inr (Sum.inr k), Sum.inl i, Sum.inr (Sum.inl j) => g i j k
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j), Sum.inl i => -g i j k
  | _, _, _ => 0

/-- `contract` over a commutative ring -/
def contr (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → A) (x : Idx m₁ m₂ m₃ → A) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) A :=
  fun v w => ∑ u, x u * τ u v w

theorem altE_eq {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) : altE g = altExtend g := rfl

theorem contr_eq {F : Type*} [Field F] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F)
    (x : Idx m₁ m₂ m₃ → F) : contr τ x = contract τ x := rfl

theorem map_altE (f : A →+* B) (g : Fin m₁ → Fin m₂ → Fin m₃ → A) (u v w : Idx m₁ m₂ m₃) :
    f (altE g u v w) = altE (fun i j k => f (g i j k)) u v w := by
  rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;> simp [altE]

theorem altE_add (g h : Fin m₁ → Fin m₂ → Fin m₃ → A) (u v w : Idx m₁ m₂ m₃) :
    altE (fun i j k => g i j k + h i j k) u v w = altE g u v w + altE h u v w := by
  rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;> simp [altE] <;> ring

theorem altE_mul (c : A) (g : Fin m₁ → Fin m₂ → Fin m₃ → A) (u v w : Idx m₁ m₂ m₃) :
    altE (fun i j k => c * g i j k) u v w = c * altE g u v w := by
  rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;> simp [altE]

theorem altE_swap23 (g : Fin m₁ → Fin m₂ → Fin m₃ → A) (u v w : Idx m₁ m₂ m₃) :
    altE g u w v = -altE g u v w := by
  rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;> simp [altE]

theorem contr_map (f : A →+* B) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → A) (x : Idx m₁ m₂ m₃ → A) :
    (contr τ x).map f = contr (fun u v w => f (τ u v w)) (fun u => f (x u)) := by
  ext v w; simp [contr, map_sum, map_mul]

theorem contr_add_left (τ σ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → A) (x : Idx m₁ m₂ m₃ → A) :
    contr (fun u v w => τ u v w + σ u v w) x = contr τ x + contr σ x := by
  ext v w; simp [contr, mul_add, Finset.sum_add_distrib]

theorem contr_mul_left (c : A) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → A) (x : Idx m₁ m₂ m₃ → A) :
    contr (fun u v w => c * τ u v w) x = c • contr τ x := by
  ext v w
  simp only [contr, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem contr_add_right (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → A) (x y : Idx m₁ m₂ m₃ → A) :
    contr τ (x + y) = contr τ x + contr τ y := by
  ext v w; simp [contr, add_mul, Finset.sum_add_distrib]

theorem contr_smul_right (c : A) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → A) (x : Idx m₁ m₂ m₃ → A) :
    contr τ (c • x) = c • contr τ x := by
  ext v w
  simp only [contr, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem contr_altE_transpose (g : Fin m₁ → Fin m₂ → Fin m₃ → A) (x : Idx m₁ m₂ m₃ → A) :
    (contr (altE g) x)ᵀ = -contr (altE g) x := by
  ext v w; simp [contr, altE_swap23 g _ w v]

end ring

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- a bound for all carries -/
def Kmax : ℕ := Finset.univ.sup fun x : Fin m₁ × Fin m₂ × Fin m₃ => (T.K x.1 x.2.1 x.2.2).toNat

theorem K_le_Kmax (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : T.K i j k ≤ T.Kmax := by
  have h : (T.K i j k).toNat ≤ T.Kmax :=
    Finset.le_sup (f := fun x : Fin m₁ × Fin m₂ × Fin m₃ => (T.K x.1 x.2.1 x.2.2).toNat)
      (Finset.mem_univ (i, j, k))
  exact (Int.self_le_toNat _).trans (by exact_mod_cast h)

/-- the exponents `Kmax − K ≥ 0` -/
def ex (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : ℕ := ((T.Kmax : ℤ) - T.K i j k).toNat

theorem ex_cast (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : (T.ex i j k : ℤ) = T.Kmax - T.K i j k :=
  Int.toNat_of_nonneg (by linarith [T.K_le_Kmax i j k])

end Trio

/-! ### The curve -/

section curve

variable {F : Type*} [Field F]

/-- `q_e(t) = ∑_{i<e} (1+t)^i` -/
def geomQ (e : ℕ) : F[X] := ∑ i ∈ Finset.range e, (1 + X) ^ i

theorem one_add_X_pow (e : ℕ) : (1 + X : F[X]) ^ e = 1 + X * geomQ e := by
  have := geom_sum_mul (1 + X : F[X]) e
  rw [add_sub_cancel_left] at this
  rw [geomQ, mul_comm, this]; ring

theorem geomQ_eval_zero (e : ℕ) : (geomQ e : F[X]).eval 0 = e := by
  rw [geomQ, ← Polynomial.coe_evalRingHom, map_sum]; simp

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- `τ̃(t)`, entries `(1+t)^{Kmax − K}` -/
def tauT : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F[X] := altE fun i j k => (1 + X) ^ T.ex i j k

/-- `τ₁(t)`, entries `q_{Kmax − K}(t)` -/
def tauOne : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F[X] := altE fun i j k => geomQ (T.ex i j k)

/-- `M(t) = ι_{x₀} τ₁(t) + ι_p τ̃(t)` -/
def curveMat (x₀ p : Idx m₁ m₂ m₃ → F) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F[X] :=
  contr (T.tauOne) (fun u => Polynomial.C (x₀ u)) + contr (T.tauT) (fun u => Polynomial.C (p u))

theorem contr_J_C {x₀ : Idx m₁ m₂ m₃ → F} (hx : x₀ ∈ (zeroSum : Submodule F _)) :
    contr (altE fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : F[X])) (fun u => Polynomial.C (x₀ u)) = 0 := by
  have h := contr_map (Polynomial.C : F →+* F[X]) (Jform (F := F)) x₀
  rw [contr_eq, contract_Jform_zeroSum hx, Matrix.map_zero _ (map_zero _)] at h
  rw [h]
  congr 1
  funext u v w
  rw [Jform, ← altE_eq, map_altE]
  simp

/-- **the expansion along the curve**: `ι_{x₀ + t p} τ̃(t) = t · M(t)` for `x₀ ∈ E` -/
theorem curve_split {x₀ : Idx m₁ m₂ m₃ → F} (hx : x₀ ∈ (zeroSum : Submodule F _)) (p : Idx m₁ m₂ m₃ → F) :
    contr T.tauT (fun u => Polynomial.C (x₀ u) + X * Polynomial.C (p u)) = (X : F[X]) • T.curveMat x₀ p := by
  have hsplit : T.tauT = fun u v w => altE (fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : F[X])) u v w +
      X * T.tauOne u v w := by
    funext u v w
    rw [tauT, tauOne, ← altE_mul, ← altE_add]
    congr 1
    funext i j k
    exact one_add_X_pow _
  have hx' : (fun u => Polynomial.C (x₀ u) + X * Polynomial.C (p u)) = (fun u => Polynomial.C (x₀ u)) + (X : F[X]) • (fun u => Polynomial.C (p u)) := by
    funext u; simp
  rw [hx', contr_add_right, contr_smul_right, curveMat, smul_add]
  congr 1
  conv_lhs => rw [hsplit]
  rw [contr_add_left, contr_mul_left, contr_J_C hx, zero_add]

theorem curveMat_eval (x₀ p : Idx m₁ m₂ m₃ → F) :
    (T.curveMat x₀ p).map (evalRingHom 0) =
      contract (altExtend fun i j k => (T.ex i j k : F)) x₀ + contract Jform p := by
  rw [curveMat, Matrix.map_add _ (map_add _), contr_map, contr_map, ← contr_eq, ← contr_eq]
  congr 1
  · congr 1
    · funext u v w; rw [tauOne, map_altE]; simp [geomQ_eval_zero]; rfl
    · funext u; simp
  · congr 1
    · funext u v w; rw [tauT, map_altE]; simp; rfl
    · funext u; simp

variable [Algebra ℝ F]

theorem contract_ex_eq_Sneg {x₀ : Idx m₁ m₂ m₃ → F} (hx : x₀ ∈ (zeroSum : Submodule F _)) :
    contract (altExtend fun i j k => (T.ex i j k : F)) x₀ = contract T.Sneg x₀ := by
  have h : (altExtend fun i j k => (T.ex i j k : F)) = fun u v w =>
      (T.Kmax : F) * Jform u v w + T.Sneg u v w := by
    funext u v w
    rw [Jform, Trio.Sneg, ← altE_eq, ← altE_eq, ← altE_eq, ← altE_mul, ← altE_add]
    congr 1
    funext i j k
    have := T.ex_cast i j k
    have e : ((T.ex i j k : ℤ) : F) = ((T.Kmax : ℤ) - T.K i j k : ℤ) := by rw [this]
    push_cast at e
    rw [e, map_neg, map_intCast]; ring
  rw [h, ← contr_eq, contr_add_left, contr_mul_left, contr_eq, contract_Jform_zeroSum hx, smul_zero,
    zero_add]; rfl

omit [Algebra ℝ F] in
theorem contract_add_right (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F) (x y : Idx m₁ m₂ m₃ → F) :
    contract τ (x + y) = contract τ x + contract τ y := contr_add_right τ x y

/-- the matrix of `ι_v S` for `v ∈ E` in terms of `S_neg` and `J` -/
theorem contract_Sexp_zeroSum {v : Idx m₁ m₂ m₃ → F} (hv : v ∈ (zeroSum : Submodule F _)) :
    contract T.Sexp v = contract T.Sneg v + contract Jform (T.startMul v) := by
  apply (Matrix.toLinearMap₂' F (S₁ := F) (S₂ := F)).injective
  refine LinearMap.ext fun a => LinearMap.ext fun c => ?_
  have := T.tri_Sexp_zeroSum hv a c
  simp only [tri, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
  exact this

/-- **`M(0)` is the matrix of the simultaneous test** `ι_v S + ι_w J` (with `p = w + β v`) -/
theorem curveMat_eval_Sexp {v : Idx m₁ m₂ m₃ → F} (hv : v ∈ (zeroSum : Submodule F _)) (w : Idx m₁ m₂ m₃ → F) :
    (T.curveMat v (w + T.startMul v)).map (evalRingHom 0) = contract T.Sexp v + contract Jform w := by
  rw [curveMat_eval, T.contract_ex_eq_Sneg hv, contract_add_right, T.contract_Sexp_zeroSum hv]
  abel

end Trio

end curve

end Circle
