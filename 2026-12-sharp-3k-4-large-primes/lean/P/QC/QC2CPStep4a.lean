import P.QC.QC2CPChain

/-!
# QC/QC2CPStep4a — step 4a of `lem:w3-cp` (w3-orbit.tex l.243–247, 253–256)

`cpStep4a : CPStep4a`.

* `linSub A` : the substitution `p ↦ p ∘ A` of polynomials (`eval x (linSub A p) = eval (A *ᵥ x) p`);
* `PRel n d A c` : `n(Ax) d(x) = c · n(x) d(Ax)`; `PStab n d A` : the closed condition; `prel_one`, `prel_mul`,
  `prel_inv`, `pstab_of_prel`, `prel_of_pstab`;
* `stabGrp` : the stabiliser as a subgroup of `GL`, `stabGrp_closed`;
* `subst_alg`, `subst_rel` : a substitution `SubstP M θ` on polynomials, and the relation it gives;
* `homog_pair`, `homog_repr` : a homogeneous numerator and denominator;
* `blockElt_mulVec`, `blockElt_mul_eq_one` : the matrix of the block action;
* `toVar` : the coordinates `P' = S P`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP

section general

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- the substitution `p ↦ p ∘ A` -/
def linSub (A : Matrix σ σ ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun a : σ => ∑ a', C (A a a') * X a'

theorem eval_linSub (A : Matrix σ σ ℂ) (x : σ → ℂ) (p : MvPolynomial σ ℂ) :
    eval x (linSub A p) = eval (A.mulVec x) p := by
  rw [linSub, eval_aeval_fun]
  refine congrArg (fun z => eval z p) (funext fun v => ?_)
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, eval_C, eval_X]

theorem linSub_ne_zero {A B : Matrix σ σ ℂ} (hAB : A * B = 1) (p : MvPolynomial σ ℂ) (hp : p ≠ 0) :
    linSub A p ≠ 0 := by
  intro h0
  apply hp
  refine MvPolynomial.funext fun x => ?_
  have h1 : eval (B.mulVec x) (linSub A p) = eval x p := by
    rw [eval_linSub, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  rw [← h1, h0, map_zero, map_zero]

/-- `n(Ax) d(x) = c · n(x) d(Ax)` for all `x` -/
def PRel (n d : MvPolynomial σ ℂ) (A : Matrix σ σ ℂ) (c : ℂ) : Prop :=
  ∀ x : σ → ℂ, eval (A.mulVec x) n * eval x d = c * (eval x n * eval (A.mulVec x) d)

/-- the closed condition -/
def PStab (n d : MvPolynomial σ ℂ) (A : Matrix σ σ ℂ) : Prop :=
  ∀ x x' : σ → ℂ, eval (A.mulVec x) n * eval x' n * (eval (A.mulVec x') d * eval x d) =
    eval (A.mulVec x') n * eval x n * (eval (A.mulVec x) d * eval x' d)

variable {n d : MvPolynomial σ ℂ}

theorem prel_one : PRel n d 1 1 := by
  intro x
  rw [Matrix.one_mulVec, one_mul, mul_comm]

theorem prel_mul (hn : n ≠ 0) (hd : d ≠ 0) {A B B' : Matrix σ σ ℂ} (hB : B * B' = 1) {c c' : ℂ}
    (hg : PRel n d A c) (hh : PRel n d B c') : PRel n d (A * B) (c * c') := by
  have hq : linSub B (n * d) ≠ 0 := linSub_ne_zero hB _ (mul_ne_zero hn hd)
  have h0 : (linSub (A * B) n * d - C (c * c') * (n * linSub (A * B) d)) * linSub B (n * d) = 0 := by
    refine MvPolynomial.funext fun x => ?_
    simp only [map_mul, map_sub, eval_C, eval_linSub, map_zero, ← Matrix.mulVec_mulVec]
    have h1 := hg (B.mulVec x)
    have h2 := hh x
    linear_combination (eval x d * eval (B.mulVec x) n) * h1 +
      (c * eval (B.mulVec x) n * eval (A.mulVec (B.mulVec x)) d) * h2
  have h3 := (mul_eq_zero.1 h0).resolve_right hq
  intro x
  have h4 := congrArg (eval x) h3
  simp only [map_mul, map_sub, eval_C, eval_linSub, map_zero] at h4
  exact sub_eq_zero.1 h4

theorem prel_inv {A B : Matrix σ σ ℂ} (hAB : A * B = 1) {c : ℂ} (hc : c ≠ 0) (hg : PRel n d A c) :
    PRel n d B c⁻¹ := by
  intro x
  have h1 := hg (B.mulVec x)
  rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec] at h1
  rw [h1, inv_mul_cancel_left₀ hc]

theorem pstab_of_prel {A : Matrix σ σ ℂ} {c : ℂ} (h : PRel n d A c) : PStab n d A := by
  intro x x'
  linear_combination (eval x' n * eval (A.mulVec x') d) * h x - (eval x n * eval (A.mulVec x) d) * h x'

theorem prel_of_pstab (hn : n ≠ 0) (hd : d ≠ 0) {A B : Matrix σ σ ℂ} (hAB : A * B = 1) (hA : PStab n d A) :
    ∃ c : ℂ, c ≠ 0 ∧ PRel n d A c := by
  obtain ⟨x₀, hx⟩ := exists_eval_ne_zero (n * d * linSub A (n * d))
    (mul_ne_zero (mul_ne_zero hn hd) (linSub_ne_zero hAB _ (mul_ne_zero hn hd)))
  rw [map_mul, map_mul, eval_linSub, map_mul] at hx
  have hN0 : eval x₀ n ≠ 0 := fun h => hx (by rw [h]; ring)
  have hD0 : eval x₀ d ≠ 0 := fun h => hx (by rw [h]; ring)
  have hN1 : eval (A.mulVec x₀) n ≠ 0 := fun h => hx (by rw [h]; ring)
  have hD1 : eval (A.mulVec x₀) d ≠ 0 := fun h => hx (by rw [h]; ring)
  refine ⟨eval (A.mulVec x₀) n * eval x₀ d / (eval x₀ n * eval (A.mulVec x₀) d),
    div_ne_zero (mul_ne_zero hN1 hD0) (mul_ne_zero hN0 hD1), fun x => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hN0 hD1)]
  linear_combination hA x x₀

/-- the stabiliser of `n / d` up to constants -/
def stabGrp (n d : MvPolynomial σ ℂ) (hn : n ≠ 0) (hd : d ≠ 0) : Subgroup (Matrix.GeneralLinearGroup σ ℂ) where
  carrier := {u | ∃ c : ℂ, c ≠ 0 ∧ PRel n d (u : Matrix σ σ ℂ) c}
  one_mem' := ⟨1, one_ne_zero, by rw [Units.val_one]; exact prel_one⟩
  mul_mem' := by
    rintro u v ⟨c, hc, hu⟩ ⟨c', hc', hv⟩
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    rw [Units.val_mul]
    exact prel_mul hn hd (Units.mul_inv v) hu hv
  inv_mem' := by
    rintro u ⟨c, hc, hu⟩
    exact ⟨c⁻¹, inv_ne_zero hc, prel_inv (Units.mul_inv u) hc hu⟩

theorem mem_stabGrp (hn : n ≠ 0) (hd : d ≠ 0) (u : Matrix.GeneralLinearGroup σ ℂ) :
    u ∈ stabGrp n d hn hd ↔ ∃ c : ℂ, c ≠ 0 ∧ PRel n d (u : Matrix σ σ ℂ) c := Iff.rfl

theorem continuous_eval_mulVec (p : MvPolynomial σ ℂ) (x : σ → ℂ) :
    Continuous fun u : Matrix.GeneralLinearGroup σ ℂ => eval ((u : Matrix σ σ ℂ).mulVec x) p :=
  (MvPolynomial.continuous_eval p).comp (Continuous.matrix_mulVec Units.continuous_val continuous_const)

theorem stabGrp_closed (hn : n ≠ 0) (hd : d ≠ 0) :
    IsClosed (stabGrp n d hn hd : Set (Matrix.GeneralLinearGroup σ ℂ)) := by
  have hset : (stabGrp n d hn hd : Set (Matrix.GeneralLinearGroup σ ℂ)) =
      ⋂ x : σ → ℂ, ⋂ x' : σ → ℂ, {u : Matrix.GeneralLinearGroup σ ℂ |
        eval ((u : Matrix σ σ ℂ).mulVec x) n * eval x' n * (eval ((u : Matrix σ σ ℂ).mulVec x') d * eval x d) =
          eval ((u : Matrix σ σ ℂ).mulVec x') n * eval x n *
            (eval ((u : Matrix σ σ ℂ).mulVec x) d * eval x' d)} := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, _, hu⟩
      exact pstab_of_prel hu
    · intro h
      exact prel_of_pstab hn hd (Units.mul_inv u) h
  rw [hset]
  refine isClosed_iInter fun x => isClosed_iInter fun x' => isClosed_eq ?_ ?_
  · exact ((continuous_eval_mulVec n x).mul continuous_const).mul
      ((continuous_eval_mulVec d x').mul continuous_const)
  · exact ((continuous_eval_mulVec n x').mul continuous_const).mul
      ((continuous_eval_mulVec d x).mul continuous_const)

/-! ### homogeneous numerator and denominator -/

/-- `c ↦ p(c x)` as a polynomial in `c` -/
def uni (p : MvPolynomial σ ℂ) (x : σ → ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent i p)) * Polynomial.X ^ i

theorem uni_eval (p : MvPolynomial σ ℂ) (x : σ → ℂ) (c : ℂ) : (uni p x).eval c = eval (c • x) p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  rw [uni, Polynomial.eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    (homogeneousComponent_isHomogeneous i p).eval_smul, mul_comm]

theorem uni_coeff (p : MvPolynomial σ ℂ) (x : σ → ℂ) (m : ℕ) :
    (uni p x).coeff m = eval x (homogeneousComponent m p) := by
  rw [uni, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simpa [Finset.mem_range] using h

theorem homog_pair (hn : n ≠ 0) (hd : d ≠ 0) (k : ℕ) (hk : 0 < k)
    (H : ∀ c : ℂ, c ≠ 0 → ∀ x : σ → ℂ, eval (c • x) n * eval x d = c ^ k * (eval x n * eval (c • x) d)) :
    ∃ m e : ℕ, m ≠ e ∧ homogeneousComponent m n ≠ 0 ∧ homogeneousComponent e d ≠ 0 ∧
      homogeneousComponent m n * d = n * homogeneousComponent e d := by
  have key : ∀ (m : ℕ) (x : σ → ℂ), eval x (homogeneousComponent m n) * eval x d =
      if k ≤ m then eval x n * eval x (homogeneousComponent (m - k) d) else 0 := by
    intro m x
    have hP : uni n x * Polynomial.C (eval x d) * Polynomial.X =
        Polynomial.C (eval x n) * uni d x * Polynomial.X ^ k * Polynomial.X := by
      refine Polynomial.funext fun c => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, uni_eval]
      by_cases hc : c = 0
      · rw [hc, mul_zero, mul_zero]
      · linear_combination c * H c hc x
    have h1 := congrArg (fun q : Polynomial ℂ => q.coeff (m + 1)) hP
    simp only [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow',
      Polynomial.coeff_C_mul, uni_coeff] at h1
    exact h1
  obtain ⟨m, hm⟩ : ∃ m, homogeneousComponent m n ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hn
    rw [← sum_homogeneousComponent n]
    exact Finset.sum_eq_zero fun i _ => hno i
  have hmd : homogeneousComponent m n * d ≠ 0 := mul_ne_zero hm hd
  have hkm : k ≤ m := by
    by_contra hlt
    apply hmd
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, key m x, if_neg hlt, map_zero]
  have hid : homogeneousComponent m n * d = n * homogeneousComponent (m - k) d := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, key m x, if_pos hkm, map_mul]
  refine ⟨m, m - k, by omega, hm, ?_, hid⟩
  intro h0
  rw [h0, mul_zero] at hid
  exact hmd hid

/-! ### the block action as a matrix -/

section block

variable {β : Type} [Fintype β] {k b : β → ℕ}

theorem blockElt_mulVec [DecidableEq (Var k b)] (g : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ) (y : Var k b → ℂ) :
    (blockElt g).mulVec y = actM g y := by
  funext u
  simp only [Matrix.mulVec, dotProduct, blockElt, Matrix.of_apply, actM]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem actM_actM_of_mul (g g' : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ) (h : ∀ B, g B * g' B = 1)
    (y : Var k b → ℂ) : actM g (actM g' y) = y := by
  funext v
  obtain ⟨B, i, r⟩ := v
  simp only [actM]
  have : (fun s => (g' B).mulVec (fun s' => y ⟨B, i, s'⟩) s) = (g' B).mulVec (fun s' => y ⟨B, i, s'⟩) := rfl
  rw [this, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

theorem blockElt_mul_eq_one [DecidableEq (Var k b)] (g g' : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ)
    (h : ∀ B, g B * g' B = 1) : blockElt (k := k) g * blockElt g' = 1 := by
  apply Matrix.mulVec_injective
  funext y
  rw [← Matrix.mulVec_mulVec, blockElt_mulVec, blockElt_mulVec, actM_actM_of_mul g g' h, Matrix.one_mulVec]

end block

/-! ### the coordinates `P' = S P` -/

/-- `p ↦ p(S⁻¹ (y ∘ ε))` -/
def toVar {τ : Type} (ε : σ ≃ τ) (S : Matrix σ σ ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
  aeval fun a : σ => ∑ a', C (S⁻¹ a a') * X (ε a')

theorem eval_toVar {τ : Type} (ε : σ ≃ τ) (S : Matrix σ σ ℂ) (y : τ → ℂ) (p : MvPolynomial σ ℂ) :
    eval y (toVar ε S p) = eval (S⁻¹.mulVec (y ∘ ε)) p := by
  rw [toVar, eval_aeval_fun]
  refine congrArg (fun z => eval z p) (funext fun v => ?_)
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, eval_C, eval_X, Function.comp_apply]

theorem toVar_ne_zero {τ : Type} (ε : σ ≃ τ) (S : Matrix σ σ ℂ) (hS : IsUnit S.det) (p : MvPolynomial σ ℂ)
    (hp : p ≠ 0) : toVar ε S p ≠ 0 := by
  intro h0
  apply hp
  refine MvPolynomial.funext fun x => ?_
  have h1 : eval ((S.mulVec x) ∘ ε.symm) (toVar ε S p) = eval x p := by
    rw [eval_toVar]
    have : (S.mulVec x ∘ ε.symm) ∘ ε = S.mulVec x := by
      funext a; simp
    rw [this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS, Matrix.one_mulVec]
  rw [← h1, h0, map_zero, map_zero]

theorem toVar_homog {τ : Type} (ε : σ ≃ τ) (S : Matrix σ σ ℂ) (p : MvPolynomial σ ℂ) (a : ℕ)
    (hp : p.IsHomogeneous a) (c : ℂ) (y : τ → ℂ) : eval (c • y) (toVar ε S p) = c ^ a * eval y (toVar ε S p) := by
  rw [eval_toVar, eval_toVar, ← hp.eval_smul]
  have : (c • y) ∘ ε = c • (y ∘ ε) := rfl
  rw [this, Matrix.mulVec_smul]

/-- the conjugate `S⁻¹ E S` acts on `S⁻¹ (y ∘ ε)` by `E` on `y` -/
theorem conj_mulVec {τ : Type} [Fintype τ] (ε : σ ≃ τ) (S : Matrix σ σ ℂ) (hS : IsUnit S.det)
    (E : Matrix τ τ ℂ) (y : τ → ℂ) :
    (S⁻¹ * E.submatrix ε ε * S).mulVec (S⁻¹.mulVec (y ∘ ε)) = S⁻¹.mulVec ((E.mulVec y) ∘ ε) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, Matrix.submatrix_mulVec_equiv]
  have : (y ∘ ε) ∘ ε.symm = y := by
    funext a; simp
  rw [this]

theorem conj_mul_eq_one {τ : Type} [Fintype τ] [DecidableEq τ] (ε : σ ≃ τ) (S : Matrix σ σ ℂ)
    (hS : IsUnit S.det) (E E' : Matrix τ τ ℂ) (h : E * E' = 1) :
    (S⁻¹ * E.submatrix ε ε * S) * (S⁻¹ * E'.submatrix ε ε * S) = 1 := by
  have h1 : S⁻¹ * E.submatrix ε ε * S * (S⁻¹ * E'.submatrix ε ε * S) =
      S⁻¹ * (E.submatrix ε ε * (S * S⁻¹) * E'.submatrix ε ε) * S := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_nonsing_inv _ hS, Matrix.mul_one, Matrix.submatrix_mul_equiv, h,
    Matrix.submatrix_one_equiv, Matrix.mul_one, Matrix.nonsing_inv_mul _ hS]

end general

/-! ### substitutions of `ℂ(P)` on polynomials -/

variable {m₁ m₂ m₃ : ℕ}

local notation "Fq" => Fp m₁ m₂ m₃
local notation "ι" => Idx m₁ m₂ m₃

theorem subst_alg {M : Matrix ι ι ℂ} {θ : Fq →+* Fq} (h : SubstP M θ) (p : MvPolynomial ι ℂ) :
    θ (algebraMap (MvPolynomial ι ℂ) Fq p) = algebraMap (MvPolynomial ι ℂ) Fq (linSub M.transpose p) := by
  have hC : ∀ a : ℂ, algebraMap (MvPolynomial ι ℂ) Fq (C a) = algebraMap ℂ Fq a := by
    intro a
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have key : θ.comp (algebraMap (MvPolynomial ι ℂ) Fq) =
      (algebraMap (MvPolynomial ι ℂ) Fq).comp (linSub M.transpose : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [linSub, aeval_C, MvPolynomial.algebraMap_eq, hC, h.1]
    · intro a
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [linSub, aeval_X, map_sum]
      have := h.2 a
      rw [pvec] at this
      rw [this]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [map_mul, hC, Matrix.transpose_apply, pvec]
  exact RingHom.congr_fun key p

theorem subst_rel {n d : MvPolynomial ι ℂ} (hd : d ≠ 0) {F : Fq}
    (hF : F = algebraMap (MvPolynomial ι ℂ) Fq n / algebraMap (MvPolynomial ι ℂ) Fq d)
    {M : Matrix ι ι ℂ} {θ : Fq →+* Fq} (h : SubstP M θ) {χ : ℂ} (hθ : θ F = algebraMap ℂ Fq χ * F) :
    PRel n d M.transpose χ := by
  have hinj := IsFractionRing.injective (MvPolynomial ι ℂ) Fq
  have hd' : algebraMap (MvPolynomial ι ℂ) Fq d ≠ 0 := fun h0 => hd (hinj (h0.trans (map_zero _).symm))
  have hsd : algebraMap (MvPolynomial ι ℂ) Fq (linSub M.transpose d) ≠ 0 := by
    rw [← subst_alg h]
    exact (map_ne_zero θ).2 hd'
  have hC : algebraMap (MvPolynomial ι ℂ) Fq (C χ) = algebraMap ℂ Fq χ := by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rw [hF, map_div₀, subst_alg h, subst_alg h, div_eq_iff hsd] at hθ
  have hpoly : linSub M.transpose n * d = C χ * (n * linSub M.transpose d) := by
    apply hinj
    rw [map_mul, map_mul, map_mul, hC, hθ]
    field_simp
  intro x
  have h4 := congrArg (eval x) hpoly
  simp only [map_mul, eval_C, eval_linSub] at h4
  exact h4

theorem homog_repr (F : Fq) (hF : F ≠ 0) (k : ℕ) (hk : 0 < k) (hH : HomogP F k) :
    ∃ (n d : MvPolynomial ι ℂ) (a e : ℕ), n ≠ 0 ∧ d ≠ 0 ∧ a ≠ e ∧ n.IsHomogeneous a ∧ d.IsHomogeneous e ∧
      F = algebraMap (MvPolynomial ι ℂ) Fq n / algebraMap (MvPolynomial ι ℂ) Fq d := by
  have hinj := IsFractionRing.injective (MvPolynomial ι ℂ) Fq
  obtain ⟨n, d, hd0, hFe⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℂ) F
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero hd0
  have hn : n ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hFe
    exact hF hFe.symm
  have H : ∀ c : ℂ, c ≠ 0 → ∀ x : ι → ℂ,
      eval (c • x) n * eval x d = c ^ k * (eval x n * eval (c • x) d) := by
    intro c hc x
    obtain ⟨θ, hθ, hθF⟩ := hH c hc
    have h1 := subst_rel hd hFe.symm hθ hθF x
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact h1
  obtain ⟨m, e, hme, hm, he, hid⟩ := homog_pair hn hd k hk H
  refine ⟨_, _, m, e, hm, he, hme, homogeneousComponent_isHomogeneous m n,
    homogeneousComponent_isHomogeneous e d, ?_⟩
  have hd' : algebraMap (MvPolynomial ι ℂ) Fq d ≠ 0 := fun h0 => hd (hinj (h0.trans (map_zero _).symm))
  have he' : algebraMap (MvPolynomial ι ℂ) Fq (homogeneousComponent e d) ≠ 0 :=
    fun h0 => he (hinj (h0.trans (map_zero _).symm))
  rw [← hFe, div_eq_div_iff hd' he', ← map_mul, ← map_mul, hid, mul_comm]

/-- **step 4a** -/
theorem cpStep4a : CPStep4a := by
  intro m₁ m₂ m₃ QM F k0 hF hk0 hH h0 hinf hG
  obtain ⟨n, d, a, e, hn, hd, hae, hna, hde, hFe⟩ := homog_repr F hF k0 hk0 hH
  obtain ⟨β, hβ, k, b, hk, ε, S, hS, hcl⟩ := hG
  obtain ⟨χ₀, hχ₀, θ₀, hθ₀, hθ₀F⟩ := h0
  obtain ⟨χ₁, hχ₁, θ₁, hθ₁, hθ₁F⟩ := hinf
  have hcl' := hcl (stabGrp n d hn hd) (stabGrp_closed hn hd)
    (fun u hu => ⟨χ₀, hχ₀, by rw [hu]; exact subst_rel hd hFe hθ₀ hθ₀F⟩)
    (fun u hu => ⟨χ₁, hχ₁, by rw [hu]; exact subst_rel hd hFe hθ₁ hθ₁F⟩)
  refine ⟨β, hβ, k, b, hk, toVar ε S n, toVar ε S d, a, e, toVar_ne_zero ε S hS n hn,
    toVar_ne_zero ε S hS d hd, hae, toVar_homog ε S n a hna, toVar_homog ε S d e hde, ?_⟩
  intro g hg y y'
  classical
  have h1 : ∀ B, g B * star (g B) = 1 := fun B =>
    Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (hg B)).1
  have h2 : ∀ B, star (g B) * g B = 1 := fun B =>
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (hg B)).1
  have hmem := hcl' g hg
    ⟨_, _, conj_mul_eq_one ε S hS _ _ (blockElt_mul_eq_one g (fun B => star (g B)) h1),
      conj_mul_eq_one ε S hS _ _ (blockElt_mul_eq_one (fun B => star (g B)) g h2)⟩ rfl
  obtain ⟨c, _, hc⟩ := hmem
  have hst := pstab_of_prel hc (S⁻¹.mulVec (y ∘ ε)) (S⁻¹.mulVec (y' ∘ ε))
  simp only [conj_mulVec ε S hS, blockElt_mulVec] at hst
  simp only [eval_toVar]
  exact hst

end Circle.QC2.CP

#print axioms Circle.QC2.CP.cpStep4a
