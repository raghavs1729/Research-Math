import P.Circle.S3Defs

/-!
# S45/PolarAlg — the algebraic core of `lem:w2-tangdiv` (c) (B4.7 (d))

Source (w2-a7.tex, proof of `lem:w2-tangdiv` (c)): "If `Π(1,·)` vanished on `E`, write `Π(1,·) = Σ_{k≥L} Π_k` with
`Π_k` homogeneous of degree `k` in the three sums (coefficients polynomial in the zero-sum parts) and `Π_L ≠ 0`,
`L ≥ 1`. The coefficient of `c^L` in `Π(1, v + cY₀)` is `g^L Π_L(v, r)`, nonzero as `r` is free over `ℂ(v)`; but the
right side `Π(1,v) = 0`."

Coordinates: `Eop x` (zero-sum part, `x_a − mean_{list a} x`) and `Sop x` (list means). `Ft P x ∈ B[ε]` is
`P(E x + ε S x)`; its coefficient `k` is the degree-`k` part of `P` in the sums. `polar_alg`: with `y`, `t`
indeterminates (`A = ℂ[y, t]`), `v = E y`, if `P(v) = 0`, `P(v + c Z) = 0` in `A[c]` and the list sums of `Z` are
`(t_l + γ_l/δ)·G` (`G ≠ 0`, `γ_l/δ` free of `t`: the response `α_l(v)`), then `P = 0`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace PA

variable {m₁ m₂ m₃ : ℕ}

/-- the number of variables of list `l` -/
def lcard (m₁ m₂ m₃ : ℕ) (l : Fin 3) : ℂ := ((Finset.univ.filter fun b : Idx m₁ m₂ m₃ => listOf b = l).card : ℂ)

theorem lcard_ne (a : Idx m₁ m₂ m₃) : (lcard m₁ m₂ m₃ (listOf a) : ℂ) ≠ 0 := by
  unfold lcard
  exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨a, by simp⟩)

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-- list means -/
def Sop (x : Idx m₁ m₂ m₃ → B) : Idx m₁ m₂ m₃ → B := fun a =>
  (lcard m₁ m₂ m₃ (listOf a) : ℂ)⁻¹ • ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), x b

/-- zero-sum part -/
def Eop (x : Idx m₁ m₂ m₃ → B) : Idx m₁ m₂ m₃ → B := x - Sop x

theorem Eop_add_Sop (x : Idx m₁ m₂ m₃ → B) : Eop x + Sop x = x := by simp [Eop]

theorem Sop_add (x y : Idx m₁ m₂ m₃ → B) : Sop (x + y) = Sop x + Sop y := by
  funext a; simp [Sop, Finset.sum_add_distrib, smul_add]

theorem Sop_smul (c : B) (x : Idx m₁ m₂ m₃ → B) : Sop (c • x) = c • Sop x := by
  funext a; simp only [Sop, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_smul_comm]

theorem sum_Sop (x : Idx m₁ m₂ m₃ → B) (a : Idx m₁ m₂ m₃) :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), Sop x b =
      ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), x b := by
  have h : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), Sop x b = Sop x a := by
    intro b hb
    rw [Finset.mem_filter] at hb
    simp only [Sop, hb.2]
  rw [Finset.sum_congr rfl h, Finset.sum_const]
  simp only [Sop]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have : ((Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a)).card : ℂ) *
      (lcard m₁ m₂ m₃ (listOf a))⁻¹ = 1 := mul_inv_cancel₀ (lcard_ne a)
  rw [this, one_smul]

theorem Sop_Sop (x : Idx m₁ m₂ m₃ → B) : Sop (Sop x) = Sop x := by
  funext a
  have h := sum_Sop x a
  change (lcard m₁ m₂ m₃ (listOf a) : ℂ)⁻¹ • ∑ b ∈ _, Sop x b = _
  rw [h]; rfl

theorem Sop_Eop (x : Idx m₁ m₂ m₃ → B) : Sop (Eop x) = 0 := by
  have h := Sop_add (Eop x) (Sop x)
  rw [Eop_add_Sop, Sop_Sop] at h
  funext a
  have := congrFun h a
  simp only [Pi.add_apply] at this
  simpa using this

theorem Eop_Sop (x : Idx m₁ m₂ m₃ → B) : Eop (Sop x) = 0 := by simp [Eop, Sop_Sop]

theorem Eop_Eop (x : Idx m₁ m₂ m₃ → B) : Eop (Eop x) = Eop x := by
  show Eop x - Sop (Eop x) = Eop x
  rw [Sop_Eop, sub_zero]

theorem Eop_add (x y : Idx m₁ m₂ m₃ → B) : Eop (x + y) = Eop x + Eop y := by
  simp only [Eop, Sop_add]; abel

theorem Eop_smul (c : B) (x : Idx m₁ m₂ m₃ → B) : Eop (c • x) = c • Eop x := by
  simp only [Eop, Sop_smul, smul_sub]

variable {B' : Type*} [CommRing B'] [Algebra ℂ B']

theorem Sop_map (φ : B →ₐ[ℂ] B') (x : Idx m₁ m₂ m₃ → B) : (fun a => φ (Sop x a)) = Sop (fun a => φ (x a)) := by
  funext a; simp [Sop, map_sum]

theorem Eop_map (φ : B →ₐ[ℂ] B') (x : Idx m₁ m₂ m₃ → B) : (fun a => φ (Eop x a)) = Eop (fun a => φ (x a)) := by
  funext a
  have := congrFun (Sop_map φ x) a
  simp only [Eop, Pi.sub_apply, map_sub] at this ⊢
  rw [this]

theorem aeval_hom {S T : Type*} [CommSemiring S] [Algebra ℂ S] [CommSemiring T] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (f : Idx m₁ m₂ m₃ → S) (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    ψ (MvPolynomial.aeval f p) = MvPolynomial.aeval (fun i => ψ (f i)) p := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

/-! ### `P(E x + ε S x)` -/

open Polynomial in
/-- `P(E x + ε S x) ∈ B[ε]` -/
def Ft (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (x : Idx m₁ m₂ m₃ → B) : Polynomial B :=
  MvPolynomial.aeval (fun a => Polynomial.C (Eop x a) + Polynomial.X * Polynomial.C (Sop x a)) P

theorem Ft_map (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (φ : B →ₐ[ℂ] B') (x : Idx m₁ m₂ m₃ → B) :
    Ft P (fun a => φ (x a)) = Polynomial.map φ (Ft P x) := by
  unfold Ft
  have h := aeval_hom ((Polynomial.mapAlgHom φ).restrictScalars ℂ)
    (fun a => Polynomial.C (Eop x a) + Polynomial.X * Polynomial.C (Sop x a)) P
  simp only [AlgHom.coe_restrictScalars', Polynomial.coe_mapAlgHom] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f P) (funext fun a => ?_)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  rw [← Eop_map φ x, ← Sop_map φ x]
  rfl

theorem Ft_eval_one (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (x : Idx m₁ m₂ m₃ → B) :
    (Ft P x).eval 1 = MvPolynomial.aeval x P := by
  unfold Ft
  have h := aeval_hom ((Polynomial.aeval (1 : B)).restrictScalars ℂ)
    (fun a => Polynomial.C (Eop x a) + Polynomial.X * Polynomial.C (Sop x a)) P
  simp only [AlgHom.coe_restrictScalars'] at h
  rw [← Polynomial.coe_aeval_eq_eval, h]
  refine congrArg (fun f => MvPolynomial.aeval f P) (funext fun a => ?_)
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, Polynomial.algebraMap_eq, one_mul]
  exact congrFun (Eop_add_Sop x) a

theorem coeff_comp_C_mul_X (p : Polynomial B) (c : B) (k : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff k = c ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp; ring
    · simp [h, Ne.symm h]

theorem Ft_scale (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (x : Idx m₁ m₂ m₃ → B) (c : B) :
    Ft P (Eop x + c • Sop x) = (Ft P x).comp (Polynomial.C c * Polynomial.X) := by
  have hE : Eop (Eop x + c • Sop x) = Eop x := by rw [Eop_add, Eop_smul, Eop_Sop, Eop_Eop]; simp
  have hS : Sop (Eop x + c • Sop x) = c • Sop x := by rw [Sop_add, Sop_smul, Sop_Sop, Sop_Eop]; simp
  unfold Ft
  rw [hE, hS, Polynomial.comp_eq_aeval]
  have h := aeval_hom ((Polynomial.aeval (Polynomial.C c * Polynomial.X : Polynomial B)).restrictScalars ℂ)
    (fun a => Polynomial.C (Eop x a) + Polynomial.X * Polynomial.C (Sop x a)) P
  simp only [AlgHom.coe_restrictScalars'] at h
  rw [h]
  refine congrArg (fun f => MvPolynomial.aeval f P) (funext fun a => ?_)
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, Polynomial.algebraMap_eq, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul]
  ring

theorem coeff_Ft_scale (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (x : Idx m₁ m₂ m₃ → B) (c : B) (k : ℕ) :
    (Ft P (Eop x + c • Sop x)).coeff k = c ^ k * (Ft P x).coeff k := by
  rw [Ft_scale, coeff_comp_C_mul_X]

/-! ### The argument -/

/-- `ℂ[y, t]` -/
abbrev Ayt (m₁ m₂ m₃ : ℕ) := MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ

/-- the variables `y` of `ℂ[y, t]` -/
def yv : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun a => X (Sum.inl a)

/-- the variables `t` of `ℂ[y, t]` -/
def tv : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun l => X (Sum.inr l)

/-- the generic polynomial coordinates `x_a` of `ℂ[x]` -/
def xv : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun a => X a

theorem aeval_xv (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : MvPolynomial.aeval xv p = p :=
  MvPolynomial.aeval_X_left_apply p

/-- the degree-`k` part in the sums, as a polynomial -/
def Pk (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (k : ℕ) : MvPolynomial (Idx m₁ m₂ m₃) ℂ := (Ft P xv).coeff k

theorem aeval_Pk (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (k : ℕ) (x : Idx m₁ m₂ m₃ → B) :
    MvPolynomial.aeval x (Pk P k) = (Ft P x).coeff k := by
  have h := Ft_map P (MvPolynomial.aeval x) xv
  simp only [xv, MvPolynomial.aeval_X] at h
  rw [h, Polynomial.coeff_map]
  rfl

theorem aeval_Pk_scale (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (k : ℕ) (x : Idx m₁ m₂ m₃ → B) (c : B) :
    MvPolynomial.aeval (Eop x + c • Sop x) (Pk P k) = c ^ k * MvPolynomial.aeval x (Pk P k) := by
  rw [aeval_Pk, aeval_Pk, coeff_Ft_scale]

/-- `Pk` vanishes below the trailing degree, is nonzero at it, if `P ≠ 0` -/
theorem Ft_xv_ne (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hP : P ≠ 0) : Ft P xv ≠ 0 := by
  intro h
  have := Ft_eval_one P xv
  rw [h, Polynomial.eval_zero, aeval_xv] at this
  exact hP this.symm

/-- **the algebraic core of `lem:w2-tangdiv` (c)** -/
theorem polar_alg (P : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hP : P ≠ 0)
    (hE0 : MvPolynomial.aeval (Eop yv) P = 0)
    (Z : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ)
    (G : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (hG : G ≠ 0)
    (δ : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hδ : δ ≠ 0) (γ : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hsum : ∀ l, rename Sum.inl δ *
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), Z a =
      (rename Sum.inl δ * tv l + rename Sum.inl (γ l)) * G)
    (hI : MvPolynomial.aeval (fun a => Polynomial.C (Eop yv a) + Polynomial.X * Polynomial.C (Z a)) P = 0) :
    False := by
  classical
  set Pt := Ft P xv with hPt
  have hPt0 : Pt ≠ 0 := Ft_xv_ne P hP
  set L := Pt.natTrailingDegree
  have hPL : Pk P L ≠ 0 := by
    show Pt.coeff L ≠ 0
    exact Polynomial.trailingCoeff_ne_zero.2 hPt0
  have hlow : ∀ k < L, Pk P k = 0 := fun k hk => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
  -- step i: the coefficient of `c^L`
  let x0 : Idx m₁ m₂ m₃ → Polynomial (Ayt m₁ m₂ m₃) := fun a =>
    Polynomial.C (Eop yv a) + Polynomial.X * Polynomial.C (Eop Z a) + Polynomial.C (Sop Z a)
  have hCE : ∀ w : Idx m₁ m₂ m₃ → Ayt m₁ m₂ m₃, Eop (fun a => Polynomial.C (w a)) = fun a => Polynomial.C (Eop w a) :=
    fun w => by
      have := (Eop_map (Polynomial.CAlgHom (R := ℂ) (A := (Ayt m₁ m₂ m₃))) w).symm
      simpa [Polynomial.CAlgHom_apply] using this
  have hCS : ∀ w : Idx m₁ m₂ m₃ → Ayt m₁ m₂ m₃, Sop (fun a => Polynomial.C (w a)) = fun a => Polynomial.C (Sop w a) :=
    fun w => by
      have := (Sop_map (Polynomial.CAlgHom (R := ℂ) (A := (Ayt m₁ m₂ m₃))) w).symm
      simpa [Polynomial.CAlgHom_apply] using this
  have hx0 : x0 = (fun a => Polynomial.C (Eop yv a)) +
      (Polynomial.X : Polynomial (Ayt m₁ m₂ m₃)) • (fun a => Polynomial.C (Eop Z a)) + fun a => Polynomial.C (Sop Z a) := by
    funext a; simp only [x0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hEx0 : Eop x0 = fun a => Polynomial.C (Eop yv a) + Polynomial.X * Polynomial.C (Eop Z a) := by
    rw [hx0, Eop_add, Eop_add, Eop_smul, hCE, hCE, hCE, Eop_Eop, Eop_Eop, Eop_Sop]
    funext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Polynomial.C_0, add_zero]
  have hSx0 : Sop x0 = fun a => Polynomial.C (Sop Z a) := by
    rw [hx0, Sop_add, Sop_add, Sop_smul, hCS, hCS, hCS, Sop_Eop, Sop_Eop, Sop_Sop]
    funext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Polynomial.C_0, mul_zero, zero_add]
  -- `P(v + cZ) = Σ_k aeval x0 (Pk k) c^k`
  have hsumk : Polynomial.eval₂ (MvPolynomial.aeval x0).toRingHom Polynomial.X Pt = 0 := by
    have h1 := Ft_map P (MvPolynomial.aeval x0) xv
    simp only [xv, MvPolynomial.aeval_X] at h1
    have h2 : (Ft P x0).eval Polynomial.X = 0 := by
      unfold Ft
      have h3 := aeval_hom
        ((Polynomial.aeval (Polynomial.X : Polynomial (Ayt m₁ m₂ m₃))).restrictScalars ℂ)
        (fun a => Polynomial.C (Eop x0 a) + Polynomial.X * Polynomial.C (Sop x0 a)) P
      simp only [AlgHom.coe_restrictScalars'] at h3
      rw [← Polynomial.coe_aeval_eq_eval, h3, ← hI]
      refine congrArg (fun f => MvPolynomial.aeval f P) (funext fun a => ?_)
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, Polynomial.algebraMap_eq, hEx0, hSx0]
      rw [show Z a = Eop Z a + Sop Z a from (congrFun (Eop_add_Sop Z) a).symm, Polynomial.C_add]
      ring
    rw [h1, Polynomial.eval_map] at h2
    exact h2
  have hcoef : (Polynomial.eval₂ (MvPolynomial.aeval x0).toRingHom Polynomial.X Pt).coeff L = 0 := by
    rw [hsumk, Polynomial.coeff_zero]
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff, Finset.sum_eq_single L] at hcoef
  rotate_left
  · intro k _ hk
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hkL
    · have h : k < L := lt_of_le_of_ne hkL hk
      have h0 : Pt.coeff k = 0 := hlow k h
      rw [h0, map_zero, Polynomial.coeff_zero]
    · rfl
  · intro hL
    have h0 : Pt.coeff L = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hL)
    rw [h0, map_zero, zero_mul, Polynomial.coeff_zero]
  have hII : MvPolynomial.aeval (Eop yv + Sop Z) (Pk P L) = 0 := by
    have h : (MvPolynomial.aeval x0 (Pk P L) * Polynomial.X ^ L).coeff L =
        MvPolynomial.aeval (Eop yv + Sop Z) (Pk P L) := by
      rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
        ← Polynomial.coe_aeval_eq_eval]
      have h3 := aeval_hom ((Polynomial.aeval (0 : (Ayt m₁ m₂ m₃))).restrictScalars ℂ) x0 (Pt.coeff L)
      simp only [AlgHom.coe_restrictScalars'] at h3
      show (Polynomial.aeval 0) ((MvPolynomial.aeval x0) (Pt.coeff L)) = _
      rw [h3]
      refine congrArg (fun f => MvPolynomial.aeval f (Pk P L)) (funext fun a => ?_)
      simp [x0]
    rw [← h]; exact hcoef
  -- step ii: homogeneity
  have hEy : Eop (Eop yv + Sop Z) = Eop yv := by rw [Eop_add, Eop_Eop, Eop_Sop, add_zero]
  have hSy : Sop (Eop yv + Sop Z) = Sop Z := by rw [Sop_add, Sop_Eop, Sop_Sop, zero_add]
  set δ' : Ayt m₁ m₂ m₃ := rename Sum.inl δ
  have h1 : MvPolynomial.aeval (Eop yv + δ' • Sop Z) (Pk P L) = 0 := by
    have := aeval_Pk_scale P L (Eop yv + Sop Z) δ'
    rw [hEy, hSy, hII, mul_zero] at this
    exact this
  set S3 : Idx m₁ m₂ m₃ → Ayt m₁ m₂ m₃ := fun a =>
    (lcard m₁ m₂ m₃ (listOf a) : ℂ)⁻¹ • (δ' * tv (listOf a) + rename Sum.inl (γ (listOf a)))
  have hS3 : δ' • Sop Z = G • S3 := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, Sop, S3]
    rw [mul_smul_comm, hsum, mul_smul_comm, mul_comm G]
  have hSS3 : Sop S3 = S3 := by
    funext a
    simp only [Sop, S3]
    have h : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
        (lcard m₁ m₂ m₃ (listOf b) : ℂ)⁻¹ • (δ' * tv (listOf b) + rename Sum.inl (γ (listOf b))) =
        (lcard m₁ m₂ m₃ (listOf a) : ℂ)⁻¹ • (δ' * tv (listOf a) + rename Sum.inl (γ (listOf a))) := by
      intro b hb; rw [(Finset.mem_filter.1 hb).2]
    rw [Finset.sum_congr rfl h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have : (lcard m₁ m₂ m₃ (listOf a) : ℂ)⁻¹ *
        ((Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a)).card : ℂ) = 1 :=
      inv_mul_cancel₀ (lcard_ne a)
    rw [this, one_smul]
  have hES3 : Eop S3 = 0 := by rw [← hSS3, Eop_Sop]
  have h2 : MvPolynomial.aeval (Eop yv + S3) (Pk P L) = 0 := by
    have := aeval_Pk_scale P L (Eop yv + S3) G
    rw [Eop_add, Eop_Eop, hES3, add_zero, Sop_add, Sop_Eop, hSS3, zero_add, ← hS3, h1] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hG)
  -- step iii: `t_l ↦ (lcard_l t_l − γ_l)/δ` in the fraction field
  set K := FractionRing (Ayt m₁ m₂ m₃)
  have hδ'0 : δ' ≠ 0 := fun h => hδ (rename_injective _ Sum.inl_injective (by simpa [δ'] using h))
  have hδK : algebraMap (Ayt m₁ m₂ m₃) K δ' ≠ 0 := fun h => hδ'0 ((IsFractionRing.to_map_eq_zero_iff).1 h)
  let θv : Idx m₁ m₂ m₃ ⊕ Fin 3 → K := fun o => match o with
    | Sum.inl b => algebraMap (Ayt m₁ m₂ m₃) K (X (Sum.inl b))
    | Sum.inr l => (algebraMap (Ayt m₁ m₂ m₃) K ((lcard m₁ m₂ m₃ l : ℂ) • tv l - rename Sum.inl (γ l))) / algebraMap (Ayt m₁ m₂ m₃) K δ'
  let θ : Ayt m₁ m₂ m₃ →ₐ[ℂ] K := MvPolynomial.aeval θv
  let ι : Ayt m₁ m₂ m₃ →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ (Ayt m₁ m₂ m₃) K
  have hθr : ∀ q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, θ (rename Sum.inl q) = ι (rename Sum.inl q) := by
    intro q
    have e : θ.comp (rename Sum.inl) = ι.comp (rename Sum.inl) :=
      MvPolynomial.algHom_ext fun b => by simp [θ, θv, ι]
    exact congrArg (fun F => F q) e
  have hθy : (fun a => θ (Eop yv a)) = fun a => ι (Eop yv a) := by
    rw [Eop_map θ yv, Eop_map ι yv]
    congr 1
    funext b; simp [θ, θv, ι, yv]
  set T : Idx m₁ m₂ m₃ → Ayt m₁ m₂ m₃ := fun a => tv (listOf a)
  have hθS : (fun a => θ (S3 a)) = fun a => ι (T a) := by
    funext a
    have hθδ : θ δ' = ι δ' := hθr δ
    simp only [S3, T, map_smul, map_add, map_mul, hθr, hθδ]
    have ht : θ (tv (listOf a)) =
        (ι ((lcard m₁ m₂ m₃ (listOf a) : ℂ) • tv (listOf a) - rename Sum.inl (γ (listOf a)))) / ι δ' := by
      simp [θ, θv, tv, ι]
    rw [ht]
    have hι : ι δ' ≠ 0 := hδK
    rw [mul_div_cancel₀ _ hι, map_sub, sub_add_cancel, map_smul, smul_smul,
      inv_mul_cancel₀ (lcard_ne a), one_smul]
  have h3 : MvPolynomial.aeval (Eop yv + T) (Pk P L) = 0 := by
    have h := congrArg θ h2
    rw [map_zero, aeval_hom] at h
    have e : (fun a => θ ((Eop yv + S3 : Idx m₁ m₂ m₃ → Ayt m₁ m₂ m₃) a)) = fun a => ι ((Eop yv + T : Idx m₁ m₂ m₃ → Ayt m₁ m₂ m₃) a) := by
      funext a
      simp only [Pi.add_apply, map_add]
      rw [congrFun hθy a, congrFun hθS a]
    rw [e, ← aeval_hom] at h
    exact (IsFractionRing.injective (Ayt m₁ m₂ m₃) K) (by simpa [ι] using h)
  -- step iv: `y ↦ x`, `t_l ↦ mean_l x`
  let θ₂v : Idx m₁ m₂ m₃ ⊕ Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun o => match o with
    | Sum.inl b => X b
    | Sum.inr l => (lcard m₁ m₂ m₃ l : ℂ)⁻¹ • ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), X b
  let θ₂ : Ayt m₁ m₂ m₃ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ := MvPolynomial.aeval θ₂v
  have e2 : (fun a => θ₂ ((Eop yv + T : Idx m₁ m₂ m₃ → Ayt m₁ m₂ m₃) a)) = xv := by
    have hy : (fun a => θ₂ (Eop yv a)) = Eop xv := by
      rw [Eop_map θ₂ yv]; congr 1; funext b; simp [θ₂, θ₂v, yv, xv]
    have hT : (fun a => θ₂ (T a)) = Sop xv := by
      funext a; simp [θ₂, θ₂v, T, tv, Sop, xv]
    funext a
    simp only [Pi.add_apply, map_add]
    rw [congrFun hy a, congrFun hT a]
    exact congrFun (Eop_add_Sop xv) a
  have h4 := congrArg θ₂ h3
  rw [map_zero, aeval_hom] at h4
  rw [e2, aeval_xv] at h4
  exact hPL h4

end PA

end S45

end Circle
