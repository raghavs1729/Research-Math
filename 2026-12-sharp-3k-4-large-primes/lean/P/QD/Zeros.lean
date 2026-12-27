import P.QC.GridDet
import P.QC.SubstInj
import P.QD.Win

/-!
# QD/Zeros — the step "Zeros of `L̂`" of `lem:w3-norm`: extreme exponents of `L(T^Q, G(T)ᵗ p)`

Source: `w3-norm.tex`, proof of `lem:w3-norm`, paragraph "Zeros of `L̂`": the extreme `T`-exponents of
`L̂ = L(T^Q, G^t p)` are `Q min (j + β·b)` and `Q max (j + β·e)` over the terms `z^j x^β` of `L` (the extreme
coefficients of the `x_α` are independent linear forms in `p`, so the extreme parts do not cancel).

Here over `ℂ[p]` with the substitution `QC.subst0` and closed grid `QC.ListGrid` (digits of arc `a` are
`[B_a, E_a]`): `x_a(T) = Σ_{u ∈ [B_a, E_a]} ℓ_{a,u}(p) T^u` with linear forms
`ℓ_{a,u} = Σ_{a'} q^{j(a') u} / D'(u) · p_{a'}` (`xs0_eq`, `coeff_xs0`). The forms `ℓ_{a, E_a}` (and `ℓ_{a, B_a}`)
are independent: on each list the matrix is a Vandermonde matrix in the distinct `q^{E_a}` times a diagonal
(`linIndep`); so the substitution `p ↦ ℓ_{·,E}` is injective on `ℂ[p]` (`psi_injective`).
-/

open MvPolynomial LaurentPolynomial Finset Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QD

open QC

variable {m₁ m₂ m₃ : ℕ}

local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- the linear form `ℓ_{a,u} = Σ_{a' ∈ list a} q^{j(a') u} / D'(u) · p_{a'}` -/
def ellF (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a : Idx m₁ m₂ m₃) (u : ℤ) : R₀ :=
  ∑ a', (if listOf a' = listOf a then MvPolynomial.C (gC T Q a' a u) else 0) * MvPolynomial.X a'

theorem xs0_eq (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a : Idx m₁ m₂ m₃) :
    xs0 T Q (some a) = ∑ u ∈ T.digitsOfArc Q (fun _ => true) a,
      LaurentPolynomial.C (ellF T Q a u) * LaurentPolynomial.T u := by
  simp only [xs0, Option.elim_some, g0, ellF]
  have e1 : ∀ a' : Idx m₁ m₂ m₃, LaurentPolynomial.C (MvPolynomial.X a' : R₀) *
      (if listOf a' = listOf a then ∑ u ∈ T.digitsOfArc Q (fun _ => true) a,
        LaurentPolynomial.C (MvPolynomial.C (gC T Q a' a u)) * LaurentPolynomial.T u else 0) =
      ∑ u ∈ T.digitsOfArc Q (fun _ => true) a,
        LaurentPolynomial.C ((if listOf a' = listOf a then MvPolynomial.C (gC T Q a' a u) else 0) *
          MvPolynomial.X a') * LaurentPolynomial.T u := by
    intro a'
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul]; ring
    · simp
  rw [Finset.sum_congr rfl fun a' _ => e1 a', Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← map_sum]

theorem coeff_C_mul_T' {R : Type*} [CommRing R] (c : R) (u k : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T u : LaurentPolynomial R).coeff k = if u = k then c else 0 := by
  classical
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

theorem coeff_xs0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a : Idx m₁ m₂ m₃) (k : ℤ) :
    (xs0 T Q (some a)).coeff k = if k ∈ T.digitsOfArc Q (fun _ => true) a then ellF T Q a k else 0 := by
  classical
  rw [xs0_eq]
  have : (∑ u ∈ T.digitsOfArc Q (fun _ => true) a,
      LaurentPolynomial.C (ellF T Q a u) * LaurentPolynomial.T u).coeff k =
      ∑ u ∈ T.digitsOfArc Q (fun _ => true) a,
        (LaurentPolynomial.C (ellF T Q a u) * LaurentPolynomial.T u : LaurentPolynomial R₀).coeff k :=
    by rw [AddMonoidAlgebra.coeff_sum]; simp
  rw [this]
  simp only [coeff_C_mul_T']
  rw [Finset.sum_ite_eq']

theorem win_xs0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a : Idx m₁ m₂ m₃) {B E : ℤ}
    (hdig : T.digitsOfArc Q (fun _ => true) a = Finset.Icc B E) : Win B E (xs0 T Q (some a)) := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  have : k ∈ T.digitsOfArc Q (fun _ => true) a := by
    by_contra h
    exact hk (by rw [coeff_xs0, if_neg h])
  rw [hdig, Finset.mem_Icc] at this
  exact this

theorem win_xs0_none (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : Win Q Q (xs0 T Q none) := by
  simpa [xs0] using Win.T (R := R₀) (Q : ℤ)

theorem coeff_xs0_none (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : (xs0 T Q none).coeff (Q : ℤ) = 1 := by
  simp [xs0, LaurentPolynomial.T_apply]

/-! ### independence of the extreme forms -/

/-- **on one list, the extreme forms are independent**: for a choice `U a ∈ {B a, E a}` of extreme digits,
`Σ_a q^{j(a') U_a} / D'(U_a) · v_a = 0` for all `a'` of the list forces `v = 0` (Vandermonde in the distinct
`q^{U_a}`) -/
theorem extreme_indep (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (l : Fin 3) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ) (hBE : ∀ a, B a ≤ E a)
    (hord : ∀ a a', e a < e a' → E a < B a') (hwrap : ∀ a a', E a' < B a + Q)
    (hU : QM.T.digitsOfList Q (fun _ => true) l = digU B E)
    (hj : ∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ))
    (U : ListIdx m₁ m₂ m₃ l → ℤ) (hUm : ∀ a, U a = B a ∨ U a = E a)
    (v : ListIdx m₁ m₂ m₃ l → ℂ) (hv : ∀ a' : ListIdx m₁ m₂ m₃ l, ∑ a, gC QM.T Q a'.1 a.1 (U a) * v a = 0) :
    v = 0 := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq := isPrimitiveRoot_zeta Q
  have hUin : ∀ a, U a ∈ digU B E := fun a => by
    simp only [digU, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨a, ?_⟩
    rcases hUm a with h | h <;> rw [h] <;> exact ⟨by have := hBE a; omega, by have := hBE a; omega⟩
  have hD : ∀ a, dPr (q := zeta Q) B E (U a) ≠ 0 := fun a => dPr_ne_zero hq hQ B E hwrap (hUin a)
  have hgC : ∀ a' a : ListIdx m₁ m₂ m₃ l, gC QM.T Q a'.1 a.1 (U a) =
      zeta Q ^ (((e a' : ℕ) : ℤ) * U a) / dPr (q := zeta Q) B E (U a) := by
    intro a' a
    simp only [gC, hj, dPr, Trio.Dprime, a.2, hU]
  -- injectivity of `a ↦ q^{U a}`
  have hUinj : Function.Injective U := by
    intro a a' h
    by_contra hne
    have hd := icc_disjoint e hQ B E hBE hord hwrap hne
    rw [Finset.disjoint_left] at hd
    apply hd (a := U a)
    · rw [Finset.mem_Icc]; rcases hUm a with h1 | h1 <;> rw [h1] <;> constructor <;> linarith [hBE a]
    · rw [Finset.mem_Icc, h]; rcases hUm a' with h1 | h1 <;> rw [h1] <;> constructor <;> linarith [hBE a']
  set f : Fin m → ℂ := fun i => zeta Q ^ U (e.symm i)
  have hf : Function.Injective f := by
    intro i i' h
    have := injOn_pow hq hQ B E hwrap (hUin _) (hUin _) h
    exact e.symm.injective (hUinj this)
  set w : Fin m → ℂ := fun i => v (e.symm i) / dPr (q := zeta Q) B E (U (e.symm i))
  have hw : w ᵥ* Matrix.vandermonde f = 0 := by
    funext i
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    have h := hv (e.symm i)
    rw [← Equiv.sum_comp e.symm] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [hgC, Equiv.apply_symm_apply]
    simp only [w, f]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm (U (e.symm i')) _]
    field_simp
  have hdet : (Matrix.vandermonde f).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hf
  have hw0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hw
  funext a
  have := congrFun hw0 (e a)
  simp only [w, Equiv.symm_apply_apply, Pi.zero_apply, div_eq_zero_iff] at this
  rcases this with h | h
  · exact h
  · exact absurd h (hD a)

/-! ### all lists together -/

/-- the closed-grid data of all lists, with independent extreme forms -/
structure GridAll (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] where
  B : Idx m₁ m₂ m₃ → ℤ
  E : Idx m₁ m₂ m₃ → ℤ
  hBE : ∀ a, B a ≤ E a
  hdig : ∀ a, QM.T.digitsOfArc Q (fun _ => true) a = Finset.Icc (B a) (E a)
  indep : ∀ U : Idx m₁ m₂ m₃ → ℤ, (∀ a, U a = B a ∨ U a = E a) → ∀ v : Idx m₁ m₂ m₃ → ℂ,
    (∀ a', ∑ a, (if listOf a' = listOf a then gC QM.T Q a' a (U a) else 0) * v a = 0) → v = 0

theorem gridAll_of {QM : QuarterModel m₁ m₂ m₃} {Q : ℕ} [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    Nonempty (GridAll QM Q) := by
  classical
  choose m e B E hBE hord hwrap hdig hU hj _ using hG
  have hBl : ∀ l (a : ListIdx m₁ m₂ m₃ l), B (listOf a.1) ⟨a.1, rfl⟩ = B l a := by
    rintro l ⟨a, rfl⟩; rfl
  have hEl : ∀ l (a : ListIdx m₁ m₂ m₃ l), E (listOf a.1) ⟨a.1, rfl⟩ = E l a := by
    rintro l ⟨a, rfl⟩; rfl
  refine ⟨⟨fun a => B (listOf a) ⟨a, rfl⟩, fun a => E (listOf a) ⟨a, rfl⟩, fun a => hBE _ _,
    fun a => hdig _ ⟨a, rfl⟩, fun U hUm v hv => ?_⟩⟩
  funext a
  have key := extreme_indep QM Q (listOf a) (e (listOf a)) (B (listOf a)) (E (listOf a)) (hBE _) (hord _)
    (hwrap _) (hU _) (hj _) (fun b => U b.1) (fun b => by rw [← hBl, ← hEl]; exact hUm b.1)
    (fun b => v b.1) (fun a' => ?_)
  · exact congrFun key ⟨a, rfl⟩
  · have h := hv a'.1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => listOf b = listOf a)] at h
    have h0 : ∑ b ∈ Finset.univ.filter (fun b => ¬ listOf b = listOf a),
        (if listOf a'.1 = listOf b then gC QM.T Q a'.1 b (U b) else 0) * v b = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_filter] at hb
      rw [if_neg (by rw [a'.2]; exact fun h => hb.2 h.symm), zero_mul]
    rw [h0, add_zero] at h
    rw [← h, Finset.sum_subtype (Finset.univ.filter fun b => listOf b = listOf a)
      (p := fun b => listOf b = listOf a) (by simp)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_pos (a'.2.trans b.2.symm)]

/-- the matrix of the extreme forms -/
def extMat (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (U : Idx m₁ m₂ m₃ → ℤ) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  fun a' a => if listOf a' = listOf a then gC QM.T Q a' a (U a) else 0

theorem ellF_eq (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (U : Idx m₁ m₂ m₃ → ℤ) (a : Idx m₁ m₂ m₃) :
    ellF QM.T Q a (U a) = ∑ a', MvPolynomial.C (extMat QM Q U a' a) * MvPolynomial.X a' := by
  simp only [ellF, extMat, apply_ite MvPolynomial.C, MvPolynomial.C_0]

theorem extMat_det_ne_zero {QM : QuarterModel m₁ m₂ m₃} {Q : ℕ} [NeZero Q] (G : GridAll QM Q)
    (U : Idx m₁ m₂ m₃ → ℤ) (hUm : ∀ a, U a = G.B a ∨ U a = G.E a) : (extMat QM Q U).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv0 (G.indep U hUm v fun a' => by
    have := congrFun hv a'
    simpa [Matrix.mulVec, dotProduct, extMat] using this)

/-- the substitution `p_a ↦ ℓ_{a, U_a}` -/
def psiU (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (U : Idx m₁ m₂ m₃ → ℤ) : R₀ →ₐ[ℂ] R₀ :=
  aeval fun a => ellF QM.T Q a (U a)

/-- **the substitution by the extreme forms is injective** -/
theorem psiU_injective {QM : QuarterModel m₁ m₂ m₃} {Q : ℕ} [NeZero Q] (G : GridAll QM Q)
    (U : Idx m₁ m₂ m₃ → ℤ) (hUm : ∀ a, U a = G.B a ∨ U a = G.E a) :
    Function.Injective (psiU QM Q U) := by
  classical
  set A := extMat QM Q U
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 (extMat_det_ne_zero G U hUm)
  set N := A⁻¹
  have hN : N * A = 1 := Matrix.nonsing_inv_mul A hA
  let φ : R₀ →ₐ[ℂ] R₀ := aeval fun a' => ∑ b, MvPolynomial.C (N b a') * MvPolynomial.X b
  have hφ : φ.comp (psiU QM Q U) = AlgHom.id ℂ R₀ := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, psiU, aeval_X, ellF_eq, map_sum, map_mul, φ, aeval_C,
      AlgHom.id_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ b, ∑ a', MvPolynomial.C (A a' a) * (MvPolynomial.C (N b a') * MvPolynomial.X b) =
        MvPolynomial.C ((N * A) b a) * (MvPolynomial.X b : R₀) := by
      intro b
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [map_mul]; ring
    rw [Finset.sum_congr rfl fun b _ => e b, hN]
    simp [Matrix.one_apply]
  intro x y hxy
  have := congrArg φ hxy
  simpa [← AlgHom.comp_apply, hφ] using this

/-! ### setting `z = 1` -/

/-- `P ↦ P(1, p)` -/
def rho1 : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] R₀ :=
  aeval fun o => Option.elim o (1 : R₀) MvPolynomial.X

theorem rho1_eq (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    rho1 P = Polynomial.eval 1 (optionEquivLeft ℂ (Idx m₁ m₂ m₃) P) := by
  have h : (rho1 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom =
      (Polynomial.evalRingHom (1 : R₀)).comp (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [rho1, MvPolynomial.algebraMap_eq]
    · intro o
      rcases o with _ | a
      · simp [rho1, optionEquivLeft_X_none]
      · simp [rho1, optionEquivLeft_X_some]
  exact congrArg (fun φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* R₀ => φ P) h

/-- the coefficients of `P(1, p)` -/
theorem coeff_rho1 (P : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (d : Idx m₁ m₂ m₃ →₀ ℕ) :
    (rho1 P).coeff d = ∑ k ∈ (optionEquivLeft ℂ (Idx m₁ m₂ m₃) P).support, P.coeff (d.optionElim k) := by
  rw [rho1_eq, Polynomial.eval_eq_sum, Polynomial.sum_def, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, optionEquivLeft_coeff_coeff]

/-! ### extreme coefficients of substituted monomials -/

section Mono

variable {QM : QuarterModel m₁ m₂ m₃} {Q : ℕ} [NeZero Q] (G : GridAll QM Q)

/-- top and bottom exponents of the substituted coordinates (`z ↦ T^Q`) -/
def topE : ZX m₁ m₂ m₃ → ℤ := fun o => Option.elim o (Q : ℤ) G.E
def botB : ZX m₁ m₂ m₃ → ℤ := fun o => Option.elim o (Q : ℤ) G.B

/-- top and bottom exponents of a substituted monomial -/
def wE (c : ZX m₁ m₂ m₃ →₀ ℕ) : ℤ := ∑ o ∈ c.support, (c o : ℤ) * topE G o
def wB (c : ZX m₁ m₂ m₃ →₀ ℕ) : ℤ := ∑ o ∈ c.support, (c o : ℤ) * botB G o

theorem win_xs0' (o : ZX m₁ m₂ m₃) : Win (botB G o) (topE G o) (xs0 QM.T Q o) := by
  rcases o with _ | a
  · exact win_xs0_none QM.T Q
  · exact win_xs0 QM.T Q a (G.hdig a)

theorem coeff_top_xs0 (o : ZX m₁ m₂ m₃) :
    (xs0 QM.T Q o).coeff (topE G o) = Option.elim o (1 : R₀) (fun a => ellF QM.T Q a (G.E a)) := by
  rcases o with _ | a
  · exact coeff_xs0_none QM.T Q
  · show (xs0 QM.T Q (some a)).coeff (G.E a) = _
    rw [coeff_xs0, if_pos (by rw [G.hdig a, Finset.mem_Icc]; exact ⟨G.hBE a, le_rfl⟩)]; rfl

theorem coeff_bot_xs0 (o : ZX m₁ m₂ m₃) :
    (xs0 QM.T Q o).coeff (botB G o) = Option.elim o (1 : R₀) (fun a => ellF QM.T Q a (G.B a)) := by
  rcases o with _ | a
  · exact coeff_xs0_none QM.T Q
  · show (xs0 QM.T Q (some a)).coeff (G.B a) = _
    rw [coeff_xs0, if_pos (by rw [G.hdig a, Finset.mem_Icc]; exact ⟨le_rfl, G.hBE a⟩)]; rfl

theorem subst0_monomial (c : ZX m₁ m₂ m₃ →₀ ℕ) (r : ℂ) :
    subst0 QM.T Q (monomial c r) =
      LaurentPolynomial.C (MvPolynomial.C r) * ∏ o ∈ c.support, xs0 QM.T Q o ^ c o := by
  rw [subst0, aeval_monomial]
  rfl

theorem win_C {R : Type*} [CommRing R] (x : R) : Win 0 0 (LaurentPolynomial.C x) := by
  have := (Win.one (R := R)).C_mul x
  simpa using this

theorem coeff_C_zero {R : Type*} [CommRing R] (x : R) : (LaurentPolynomial.C x).coeff 0 = x := by
  simp [LaurentPolynomial.C_apply]

theorem win_subst0_monomial (c : ZX m₁ m₂ m₃ →₀ ℕ) (r : ℂ) :
    Win (wB G c) (wE G c) (subst0 QM.T Q (monomial c r)) := by
  rw [subst0_monomial]
  exact (Win.prod c.support _ _ _ fun o _ => (win_xs0' G o).pow (c o)).C_mul _

theorem psiU_comp_rho1 (U : Idx m₁ m₂ m₃ → ℤ) :
    (psiU QM Q U).comp rho1 = aeval fun o => Option.elim o (1 : R₀) (fun a => ellF QM.T Q a (U a)) := by
  apply MvPolynomial.algHom_ext
  intro o
  rcases o with _ | a <;> simp [rho1, psiU]

/-- **the top coefficient of a substituted monomial** is `ψ_E(c(1, p))` -/
theorem coeff_top_subst0_monomial (c : ZX m₁ m₂ m₃ →₀ ℕ) (r : ℂ) :
    (subst0 QM.T Q (monomial c r)).coeff (wE G c) = psiU QM Q G.E (rho1 (monomial c r)) := by
  rw [subst0_monomial, ← AlgHom.comp_apply, psiU_comp_rho1, aeval_monomial]
  have hw := Win.prod c.support _ _ _ fun o (_ : o ∈ c.support) => (win_xs0' G o).pow (c o)
  rw [show wE G c = 0 + ∑ o ∈ c.support, (c o : ℤ) * topE G o from (zero_add _).symm,
    coeff_top_mul (win_C _) hw, coeff_C_zero,
    coeff_top_prod c.support _ _ _ fun o _ => (win_xs0' G o).pow (c o)]
  simp only [coeff_top_pow (win_xs0' G _), coeff_top_xs0]
  rfl

/-- **the bottom coefficient of a substituted monomial** is `ψ_B(c(1, p))` -/
theorem coeff_bot_subst0_monomial (c : ZX m₁ m₂ m₃ →₀ ℕ) (r : ℂ) :
    (subst0 QM.T Q (monomial c r)).coeff (wB G c) = psiU QM Q G.B (rho1 (monomial c r)) := by
  rw [subst0_monomial, ← AlgHom.comp_apply, psiU_comp_rho1, aeval_monomial]
  have hw := Win.prod c.support _ _ _ fun o (_ : o ∈ c.support) => (win_xs0' G o).pow (c o)
  rw [show wB G c = 0 + ∑ o ∈ c.support, (c o : ℤ) * botB G o from (zero_add _).symm,
    coeff_bot_mul (win_C _) hw, coeff_C_zero,
    coeff_bot_prod c.support _ _ _ fun o _ => (win_xs0' G o).pow (c o)]
  simp only [coeff_bot_pow (win_xs0' G _), coeff_bot_xs0]
  rfl

theorem wB_le_wE (c : ZX m₁ m₂ m₃ →₀ ℕ) : wB G c ≤ wE G c := by
  refine Finset.sum_le_sum fun o _ => ?_
  have h : botB G o ≤ topE G o := by
    rcases o with _ | a
    · exact le_rfl
    · exact G.hBE a
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem wE_split (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    wE G c = (c none : ℤ) * Q + ∑ a ∈ c.some.support, (c.some a : ℤ) * G.E a := by
  have := Finsupp.sum_option_index c (fun o (n : ℕ) => (n : ℤ) * topE G o) (fun _ => by simp)
    (fun _ _ _ => by push_cast; ring)
  exact this

theorem wB_split (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    wB G c = (c none : ℤ) * Q + ∑ a ∈ c.some.support, (c.some a : ℤ) * G.B a := by
  have := Finsupp.sum_option_index c (fun o (n : ℕ) => (n : ℤ) * botB G o) (fun _ => by simp)
    (fun _ _ _ => by push_cast; ring)
  exact this

/-- the terms of `L` of maximal (minimal) weight -/
def Lext (w : (ZX m₁ m₂ m₃ →₀ ℕ) → ℤ) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (M : ℤ) :
    MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  ∑ c ∈ L.support.filter (fun c => w c = M), monomial c (L.coeff c)

theorem coeff_Lext (w : (ZX m₁ m₂ m₃ →₀ ℕ) → ℤ) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (M : ℤ)
    (c : ZX m₁ m₂ m₃ →₀ ℕ) : (Lext w L M).coeff c = if c ∈ L.support ∧ w c = M then L.coeff c else 0 := by
  classical
  rw [Lext, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter]

/-- `z = 1` does not kill the terms of one weight: the weight determines the power of `z` -/
theorem rho1_Lext_ne_zero (U : Idx m₁ m₂ m₃ → ℤ) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    {c₀ : ZX m₁ m₂ m₃ →₀ ℕ} (hc₀ : c₀ ∈ L.support)
    (w : (ZX m₁ m₂ m₃ →₀ ℕ) → ℤ) (hw : ∀ c, w c = (c none : ℤ) * Q + ∑ a ∈ c.some.support, (c.some a : ℤ) * U a) :
    rho1 (Lext w L (w c₀)) ≠ 0 := by
  classical
  have hQ : (Q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  intro h0
  have h1 := congrArg (fun P => P.coeff c₀.some) h0
  simp only [coeff_rho1] at h1
  set S := (optionEquivLeft ℂ (Idx m₁ m₂ m₃) (Lext w L (w c₀))).support
  have hterm : ∀ k, (Lext w L (w c₀)).coeff (c₀.some.optionElim k) = if k = c₀ none then L.coeff c₀ else 0 := by
    intro k
    rw [coeff_Lext]
    by_cases hk : k = c₀ none
    · rw [if_pos hk, hk, Finsupp.optionElim_some, if_pos ⟨hc₀, rfl⟩]
    · rw [if_neg hk, if_neg]
      rintro ⟨-, hwk⟩
      apply hk
      rw [hw, hw c₀, Finsupp.some_optionElim, Finsupp.optionElim_apply_none] at hwk
      have : ((k : ℤ) - c₀ none) * Q = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact_mod_cast (sub_eq_zero.1 h)
      · exact absurd h hQ
  have hmem : c₀ none ∈ S := by
    rw [Polynomial.mem_support_iff]
    intro hz
    have := congrArg (fun P => P.coeff c₀.some) hz
    simp only [optionEquivLeft_coeff_coeff, hterm, if_pos rfl, MvPolynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.1 hc₀) this
  rw [Finset.sum_eq_single (c₀ none) (fun k _ hk => by rw [hterm, if_neg hk]) (fun h => absurd hmem h),
    hterm, if_pos rfl, MvPolynomial.coeff_zero] at h1
  exact (MvPolynomial.mem_support_iff.1 hc₀) h1

theorem subst0_eq_sum (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    subst0 QM.T Q L = ∑ c ∈ L.support, subst0 QM.T Q (monomial c (L.coeff c)) := by
  conv_lhs => rw [L.as_sum]
  rw [map_sum]

theorem coeff_subst0 (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : ℤ) :
    (subst0 QM.T Q L).coeff k = ∑ c ∈ L.support, (subst0 QM.T Q (monomial c (L.coeff c))).coeff k := by
  rw [subst0_eq_sum, AddMonoidAlgebra.coeff_sum]; simp

/-- **the extreme exponents of `L̂ = L(T^Q, G^t p)`** and the nonvanishing of their coefficients -/
theorem subst0_extreme {L : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hL : L ≠ 0) :
    Win (L.support.inf' (MvPolynomial.support_nonempty.2 hL) (wB G))
      (L.support.sup' (MvPolynomial.support_nonempty.2 hL) (wE G)) (subst0 QM.T Q L) ∧
    (subst0 QM.T Q L).coeff (L.support.sup' (MvPolynomial.support_nonempty.2 hL) (wE G)) ≠ 0 ∧
    (subst0 QM.T Q L).coeff (L.support.inf' (MvPolynomial.support_nonempty.2 hL) (wB G)) ≠ 0 := by
  classical
  set hne := MvPolynomial.support_nonempty.2 hL
  set M := L.support.sup' hne (wE G)
  set m' := L.support.inf' hne (wB G)
  refine ⟨?_, ?_, ?_⟩
  · rw [subst0_eq_sum]
    exact Win.sum _ _ fun c hc => (win_subst0_monomial G c _).mono (Finset.inf'_le _ hc)
      (Finset.le_sup' _ hc)
  · obtain ⟨c₀, hc₀, hM⟩ := Finset.exists_mem_eq_sup' hne (wE G)
    have e : (subst0 QM.T Q L).coeff M = psiU QM Q G.E (rho1 (Lext (wE G) L M)) := by
      rw [coeff_subst0, Lext, map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not L.support
        (fun c => wE G c = M)]
      have h0 : ∑ c ∈ L.support.filter (fun c => ¬ wE G c = M),
          (subst0 QM.T Q (monomial c (L.coeff c))).coeff M = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        rw [Finset.mem_filter] at hc
        exact (win_subst0_monomial G c _).coeff_eq_zero_of_lt
          (lt_of_le_of_ne (Finset.le_sup' _ hc.1) hc.2)
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_filter] at hc
      rw [← hc.2, coeff_top_subst0_monomial]
    rw [e]
    intro h0
    have hM' : M = wE G c₀ := hM
    rw [hM'] at h0
    exact rho1_Lext_ne_zero G.E L hc₀ (wE G) (wE_split G)
      ((psiU_injective G G.E fun a => Or.inr rfl) (h0.trans (map_zero _).symm))
  · obtain ⟨c₀, hc₀, hm⟩ := Finset.exists_mem_eq_inf' hne (wB G)
    have e : (subst0 QM.T Q L).coeff m' = psiU QM Q G.B (rho1 (Lext (wB G) L m')) := by
      rw [coeff_subst0, Lext, map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not L.support
        (fun c => wB G c = m')]
      have h0 : ∑ c ∈ L.support.filter (fun c => ¬ wB G c = m'),
          (subst0 QM.T Q (monomial c (L.coeff c))).coeff m' = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        rw [Finset.mem_filter] at hc
        exact (win_subst0_monomial G c _).coeff_eq_zero_of_gt
          (lt_of_le_of_ne (Finset.inf'_le _ hc.1) (Ne.symm hc.2))
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_filter] at hc
      rw [← hc.2, coeff_bot_subst0_monomial]
    rw [e]
    intro h0
    have hm' : m' = wB G c₀ := hm
    rw [hm'] at h0
    exact rho1_Lext_ne_zero G.B L hc₀ (wB G) (wB_split G)
      ((psiU_injective G G.B fun a => Or.inl rfl) (h0.trans (map_zero _).symm))

theorem E_ge (a : Idx m₁ m₂ m₃) : (Q : ℝ) * QM.T.endOf a - 1 < G.E a := by
  have h1 : G.E a ∈ QM.T.digitsOfArc Q (fun _ => true) a := by
    rw [G.hdig a, Finset.mem_Icc]; exact ⟨G.hBE a, le_rfl⟩
  have h2 : G.B a ∈ QM.T.digitsOfArc Q (fun _ => true) a := by
    rw [G.hdig a, Finset.mem_Icc]; exact ⟨le_rfl, G.hBE a⟩
  simp only [Trio.digitsOfArc, if_true, Finset.mem_Icc] at h1 h2
  have h3 : ⌊(Q : ℝ) * QM.T.endOf a⌋ ∈ QM.T.digitsOfArc Q (fun _ => true) a := by
    simp only [Trio.digitsOfArc, if_true, Finset.mem_Icc]; exact ⟨h2.1.trans h2.2, le_rfl⟩
  rw [G.hdig a, Finset.mem_Icc] at h3
  have := Int.lt_floor_add_one ((Q : ℝ) * QM.T.endOf a)
  have h4 : ((⌊(Q : ℝ) * QM.T.endOf a⌋ : ℤ) : ℝ) ≤ G.E a := by exact_mod_cast h3.2
  linarith

theorem B_le (a : Idx m₁ m₂ m₃) : (G.B a : ℝ) < (Q : ℝ) * QM.T.startOf a + 1 := by
  have h1 : G.E a ∈ QM.T.digitsOfArc Q (fun _ => true) a := by
    rw [G.hdig a, Finset.mem_Icc]; exact ⟨G.hBE a, le_rfl⟩
  simp only [Trio.digitsOfArc, if_true, Finset.mem_Icc] at h1
  have h3 : ⌈(Q : ℝ) * QM.T.startOf a⌉ ∈ QM.T.digitsOfArc Q (fun _ => true) a := by
    simp only [Trio.digitsOfArc, if_true, Finset.mem_Icc]; exact ⟨le_rfl, h1.1.trans h1.2⟩
  rw [G.hdig a, Finset.mem_Icc] at h3
  have := Int.ceil_lt_add_one ((Q : ℝ) * QM.T.startOf a)
  have h4 : (G.B a : ℝ) ≤ ((⌈(Q : ℝ) * QM.T.startOf a⌉ : ℤ) : ℝ) := by exact_mod_cast h3.1
  linarith

theorem sum_x_le {L : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {c : ZX m₁ m₂ m₃ →₀ ℕ} (hc : c ∈ L.support) :
    (∑ a, (c (some a) : ℝ)) ≤ L.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hc
  have h2 : (∑ a, c (some a)) ≤ c.sum fun _ e => e := by
    rw [Finsupp.sum_option_index c (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)]
    have : (∑ a, c (some a)) = c.some.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
    omega
  exact_mod_cast h2.trans h1

theorem wE_ge {L : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {c : ZX m₁ m₂ m₃ →₀ ℕ} (hc : c ∈ L.support) :
    (Q : ℝ) * monoWeight QM.T.endOf 1 c ≤ wE G c + L.totalDegree := by
  rw [wE_split]
  have e : (∑ a ∈ c.some.support, (c.some a : ℤ) * G.E a) = ∑ a, (c (some a) : ℤ) * G.E a := by
    rw [Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [Finsupp.notMem_support_iff.1 ha]; simp]
    rfl
  rw [e]
  push_cast
  have h1 : ∀ a, (Q : ℝ) * ((c (some a) : ℝ) * QM.T.endOf a) ≤ (c (some a) : ℝ) * (G.E a) + c (some a) := by
    intro a
    have := E_ge G a
    have hc0 : (0 : ℝ) ≤ c (some a) := Nat.cast_nonneg _
    nlinarith
  have h2 := sum_x_le hc
  simp only [monoWeight, Nat.cast_one, one_mul, mul_add, Finset.mul_sum]
  have h3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
  rw [Finset.sum_add_distrib] at h3
  linarith

theorem wB_le {L : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {c : ZX m₁ m₂ m₃ →₀ ℕ} (hc : c ∈ L.support) :
    (wB G c : ℝ) - L.totalDegree ≤ (Q : ℝ) * monoWeight QM.T.startOf 1 c := by
  rw [wB_split]
  have e : (∑ a ∈ c.some.support, (c.some a : ℤ) * G.B a) = ∑ a, (c (some a) : ℤ) * G.B a := by
    rw [Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [Finsupp.notMem_support_iff.1 ha]; simp]
    rfl
  rw [e]
  push_cast
  have h1 : ∀ a, (c (some a) : ℝ) * (G.B a) ≤ (Q : ℝ) * ((c (some a) : ℝ) * QM.T.startOf a) + c (some a) := by
    intro a
    have := B_le G a
    have hc0 : (0 : ℝ) ≤ c (some a) := Nat.cast_nonneg _
    nlinarith
  have h2 := sum_x_le hc
  simp only [monoWeight, Nat.cast_one, one_mul, mul_add, Finset.mul_sum]
  have h3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
  rw [Finset.sum_add_distrib] at h3
  linarith

/-- **`Q w(L)` and the span of the exponents of `L̂`** -/
theorem width_le_span {L : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hL : L ≠ 0) :
    (Q : ℝ) * width QM.T 1 L ≤ ((L.support.sup' (MvPolynomial.support_nonempty.2 hL) (wE G) -
      L.support.inf' (MvPolynomial.support_nonempty.2 hL) (wB G) : ℤ) : ℝ) + 2 * L.totalDegree := by
  classical
  set hne := MvPolynomial.support_nonempty.2 hL
  rw [width, dif_pos hne]
  obtain ⟨c₁, hc₁, h1⟩ := Finset.exists_mem_eq_sup' hne (monoWeight QM.T.endOf 1)
  obtain ⟨c₂, hc₂, h2⟩ := Finset.exists_mem_eq_inf' hne (monoWeight QM.T.startOf 1)
  rw [h1, h2]
  have a1 := wE_ge G hc₁
  have a2 := wB_le G hc₂
  have a3 : (wE G c₁ : ℝ) ≤ (L.support.sup' hne (wE G) : ℤ) := by exact_mod_cast Finset.le_sup' _ hc₁
  have a4 : ((L.support.inf' hne (wB G) : ℤ) : ℝ) ≤ wB G c₂ := by exact_mod_cast Finset.inf'_le _ hc₂
  push_cast
  nlinarith

end Mono

end Circle.QD
