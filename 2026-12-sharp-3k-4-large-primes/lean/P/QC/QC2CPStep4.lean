import P.QC.QC2CPSteps
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# QC/QC2CPStep4 — the block-`SL` step of `lem:w3-cp` from Zariski density of `SU(m)` in `SL(m, ℂ)`

`cpStep4_of_dense : (∀ m, SUDense m) → CPStep4 hk`.

(a) `stabSL`: the closed condition `F(g x) F(x') = F(g x') F(x)` passes from `∏ SU` to `∏ SL`, one block at a time.
(b) `Rel N D g c` : `N(g x) D(x) = c · N(x) D(g x)` for all `x`; `rel_exists`, `rel_unique`, `rel_one`, `rel_mul`.
(c) `rel_transvection`, `rel_diag2n`: the constant is `1` on single-block transvections and on `diag(t, t⁻¹)`.
(d) `rel_single`, `rel_all`: the constant is `1` on every element of `∏ SL`.
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle.QC2.CP

variable {β : Type} [Fintype β] {k b : β → ℕ}

/-! ### polynomial substitutions -/

theorem eval_aeval_fun {σ τ : Type} (f : σ → MvPolynomial τ ℂ) (y : τ → ℂ) (p : MvPolynomial σ ℂ) :
    eval y (aeval f p) = eval (fun v => eval y (f v)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X, eval_X]

/-- the action with polynomial matrix entries -/
def actP {τ : Type} (G : ∀ B, Matrix (Fin (b B)) (Fin (b B)) (MvPolynomial τ ℂ)) (x : Var k b → ℂ) :
    Var k b → MvPolynomial τ ℂ :=
  fun v => ∑ s, G v.1 v.2.2 s * C (x ⟨v.1, v.2.1, s⟩)

theorem eval_actP {τ : Type} (G : ∀ B, Matrix (Fin (b B)) (Fin (b B)) (MvPolynomial τ ℂ)) (x : Var k b → ℂ)
    (y : τ → ℂ) (p : MvPolynomial (Var k b) ℂ) :
    eval y (aeval (actP G x) p) = eval (actM (fun B => (G B).map (eval y)) x) p := by
  rw [eval_aeval_fun]
  refine congrArg (fun z => eval z p) (funext fun v => ?_)
  simp only [actP, actM, mulVec, dotProduct, map_sum, map_mul, eval_C, Matrix.map_apply]

/-- the closed condition for one tuple and one pair of points -/
def Stab (N D : MvPolynomial (Var k b) ℂ) (g : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ) (x x' : Var k b → ℂ) :
    Prop :=
  eval (actM g x) N * eval x' N * (eval (actM g x') D * eval x D) =
    eval (actM g x') N * eval x N * (eval (actM g x) D * eval x' D)

theorem stab_step [DecidableEq β] (hd : ∀ m, SUDense m) (N D : MvPolynomial (Var k b) ℂ) (a : β)
    (h : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ) (x x' : Var k b → ℂ)
    (H : ∀ m ∈ Matrix.specialUnitaryGroup (Fin (b a)) ℂ, Stab N D (Function.update h a m) x x')
    (hdet : (h a).det = 1) : Stab N D h x x' := by
  let G : ∀ B, Matrix (Fin (b B)) (Fin (b B)) (MvPolynomial (Fin (b a) × Fin (b a)) ℂ) :=
    Function.update (fun B => (h B).map C) a (Matrix.of fun r s => X (r, s))
  have hG : ∀ (M : Matrix (Fin (b a)) (Fin (b a)) ℂ),
      (fun B => (G B).map (eval fun ij : Fin (b a) × Fin (b a) => M ij.1 ij.2)) = Function.update h a M := by
    intro M
    funext B
    by_cases hB : B = a
    · subst hB
      simp only [G, Function.update_self]
      ext r s
      simp
    · simp only [G, Function.update_of_ne hB]
      ext r s
      simp
  let p : MvPolynomial (Fin (b a) × Fin (b a)) ℂ :=
    aeval (actP G x) N * C (eval x' N) * (aeval (actP G x') D * C (eval x D)) -
      aeval (actP G x') N * C (eval x N) * (aeval (actP G x) D * C (eval x' D))
  have hp : ∀ M : Matrix (Fin (b a)) (Fin (b a)) ℂ, eval (fun ij : Fin (b a) × Fin (b a) => M ij.1 ij.2) p =
      eval (actM (Function.update h a M) x) N * eval x' N * (eval (actM (Function.update h a M) x') D * eval x D) -
        eval (actM (Function.update h a M) x') N * eval x N *
          (eval (actM (Function.update h a M) x) D * eval x' D) := by
    intro M
    simp only [p, map_sub, map_mul, eval_C, eval_actP, hG]
  have h0 := hd (b a) p (fun m hm => by rw [hp]; exact sub_eq_zero.2 (H m hm)) ⟨h a, hdet⟩
  rw [hp, Function.update_eq_self] at h0
  exact sub_eq_zero.1 h0

/-- (a): the closed condition on `∏ SL` -/
theorem stabSL (hd : ∀ m, SUDense m) (N D : MvPolynomial (Var k b) ℂ) (hS : StabSU N D)
    (g : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ) (hg : ∀ B, (g B).det = 1) (x x' : Var k b → ℂ) :
    Stab N D g x x' := by
  classical
  have key : ∀ s : Finset β, ∀ h : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ, (∀ B ∈ s, (h B).det = 1) →
      (∀ B, B ∉ s → h B ∈ Matrix.specialUnitaryGroup (Fin (b B)) ℂ) → Stab N D h x x' := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h _ h2
      exact hS h (fun B => h2 B (Finset.notMem_empty B)) x x'
    | insert a s ha ih =>
      intro h h1 h2
      refine stab_step hd N D a h x x' (fun m hm => ih _ ?_ ?_) (h1 a (Finset.mem_insert_self a s))
      · intro B hB
        have hBa : B ≠ a := fun e => ha (e ▸ hB)
        rw [Function.update_of_ne hBa]
        exact h1 B (Finset.mem_insert_of_mem hB)
      · intro B hB
        by_cases hBa : B = a
        · subst hBa
          rw [Function.update_self]
          exact hm
        · rw [Function.update_of_ne hBa]
          exact h2 B (fun hmem => (Finset.mem_insert.1 hmem).elim hBa hB)
  exact key Finset.univ g (fun B _ => hg B) (fun B hB => absurd (Finset.mem_univ B) hB)

/-! ### the action of the group `∏ SL` -/

theorem act_one (x : Var k b → ℂ) : act (1 : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) x = x := by
  funext v
  obtain ⟨B, i, r⟩ := v
  simp [act]

theorem act_mul (g h : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x : Var k b → ℂ) :
    act (g * h) x = act g (act h x) := by
  funext v
  obtain ⟨B, i, r⟩ := v
  simp only [act, Pi.mul_apply, Matrix.SpecialLinearGroup.coe_mul]
  rw [← Matrix.mulVec_mulVec]

/-- the substitution `p ↦ p ∘ g` -/
def subS (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) :
    MvPolynomial (Var k b) ℂ →ₐ[ℂ] MvPolynomial (Var k b) ℂ :=
  aeval fun v : Var k b => ∑ s, C ((g v.1 : Matrix (Fin (b v.1)) (Fin (b v.1)) ℂ) v.2.2 s) *
    X (⟨v.1, v.2.1, s⟩ : Var k b)

theorem eval_subS (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x : Var k b → ℂ)
    (p : MvPolynomial (Var k b) ℂ) : eval x (subS g p) = eval (act g x) p := by
  rw [subS, eval_aeval_fun]
  refine congrArg (fun z => eval z p) (funext fun v => ?_)
  simp only [act, mulVec, dotProduct, map_sum, map_mul, eval_C, eval_X]

theorem subS_ne_zero (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (p : MvPolynomial (Var k b) ℂ)
    (hp : p ≠ 0) : subS g p ≠ 0 := by
  intro h0
  apply hp
  refine MvPolynomial.funext fun x => ?_
  have h1 : eval (act g⁻¹ x) (subS g p) = eval x p := by
    rw [eval_subS, ← act_mul, mul_inv_cancel, act_one]
  rw [← h1, h0, map_zero, map_zero]

theorem exists_eval_ne_zero {σ : Type} (q : MvPolynomial σ ℂ) (hq : q ≠ 0) : ∃ x : σ → ℂ, eval x q ≠ 0 := by
  by_contra hno
  push Not at hno
  exact hq (MvPolynomial.funext fun x => by rw [hno x, map_zero])

/-! ### the constant `χ(g)` -/

/-- `N(g x) D(x) = c · N(x) D(g x)` for all `x` -/
def Rel (N D : MvPolynomial (Var k b) ℂ) (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (c : ℂ) : Prop :=
  ∀ x : Var k b → ℂ, eval (act g x) N * eval x D = c * (eval x N * eval (act g x) D)

section

variable {N D : MvPolynomial (Var k b) ℂ}

theorem rel_unique (hN : N ≠ 0) (hD : D ≠ 0) {g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ} {c c' : ℂ}
    (h : Rel N D g c) (h' : Rel N D g c') : c = c' := by
  obtain ⟨x, hx⟩ := exists_eval_ne_zero (N * subS g D) (mul_ne_zero hN (subS_ne_zero g D hD))
  rw [map_mul, eval_subS] at hx
  have h1 : (c - c') * (eval x N * eval (act g x) D) = 0 := by
    linear_combination h' x - h x
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · exact absurd h2 hx

theorem rel_exists (hN : N ≠ 0) (hD : D ≠ 0)
    (hA : ∀ (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x x' : Var k b → ℂ),
      eval (act g x) N * eval x' N * (eval (act g x') D * eval x D) =
        eval (act g x') N * eval x N * (eval (act g x) D * eval x' D))
    (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) : ∃ c : ℂ, c ≠ 0 ∧ Rel N D g c := by
  obtain ⟨x₀, hx⟩ := exists_eval_ne_zero (N * D * subS g (N * D))
    (mul_ne_zero (mul_ne_zero hN hD) (subS_ne_zero g _ (mul_ne_zero hN hD)))
  rw [map_mul, map_mul, eval_subS, map_mul] at hx
  have hN0 : eval x₀ N ≠ 0 := fun h => hx (by rw [h]; ring)
  have hD0 : eval x₀ D ≠ 0 := fun h => hx (by rw [h]; ring)
  have hN1 : eval (act g x₀) N ≠ 0 := fun h => hx (by rw [h]; ring)
  have hD1 : eval (act g x₀) D ≠ 0 := fun h => hx (by rw [h]; ring)
  refine ⟨eval (act g x₀) N * eval x₀ D / (eval x₀ N * eval (act g x₀) D),
    div_ne_zero (mul_ne_zero hN1 hD0) (mul_ne_zero hN0 hD1), fun x => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hN0 hD1)]
  linear_combination hA g x x₀

theorem rel_one : Rel N D 1 1 := by
  intro x
  rw [act_one, one_mul, mul_comm]

theorem rel_mul (hN : N ≠ 0) (hD : D ≠ 0) {g h : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ} {c c' : ℂ}
    (hg : Rel N D g c) (hh : Rel N D h c') : Rel N D (g * h) (c * c') := by
  have hq : subS h (N * D) ≠ 0 := subS_ne_zero h _ (mul_ne_zero hN hD)
  have h0 : (subS (g * h) N * D - C (c * c') * (N * subS (g * h) D)) * subS h (N * D) = 0 := by
    refine MvPolynomial.funext fun x => ?_
    simp only [map_mul, map_sub, eval_C, eval_subS, map_zero, act_mul]
    have h1 := hg (act h x)
    have h2 := hh x
    linear_combination (eval x D * eval (act h x) N) * h1 +
      (c * eval (act h x) N * eval (act g (act h x)) D) * h2
  have h3 := (mul_eq_zero.1 h0).resolve_right hq
  intro x
  have h4 := congrArg (eval x) h3
  simp only [map_mul, map_sub, eval_C, eval_subS, map_zero] at h4
  exact sub_eq_zero.1 h4

theorem rel_mul_one (hN : N ≠ 0) (hD : D ≠ 0) {g h : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ}
    (hg : Rel N D g 1) (hh : Rel N D h 1) : Rel N D (g * h) 1 := by
  have := rel_mul hN hD hg hh
  rwa [one_mul] at this

end

/-! ### matrix identities -/

theorem diag2n_mul_transvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℂ) (ht : t ≠ 0) (c : ℂ) :
    Matrix.SpecialLinearGroup.diag2n hij t ht * Matrix.SpecialLinearGroup.transvection hij c =
      Matrix.SpecialLinearGroup.transvection hij (t ^ 2 * c) * Matrix.SpecialLinearGroup.diag2n hij t ht := by
  apply Subtype.ext
  ext a b'
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2n_coe,
    Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : i = a ∧ j = b'
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Matrix.single_apply_same, Matrix.one_apply_ne hij, ite_true, hij.symm, if_false, zero_add]
    field_simp
  · simp only [Matrix.single_apply_of_ne _ _ _ _ _ h, add_zero]
    by_cases hab : a = b'
    · subst hab
      ring
    · simp only [Matrix.one_apply_ne hab, zero_mul, mul_zero]

theorem diag2n_eq_prod {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℂ) (ht : t ≠ 0) :
    Matrix.SpecialLinearGroup.diag2n hij t ht =
      Matrix.SpecialLinearGroup.transvection hij t * Matrix.SpecialLinearGroup.transvection hij.symm (-t⁻¹) *
        Matrix.SpecialLinearGroup.transvection hij t * Matrix.SpecialLinearGroup.transvection hij (-1) *
        Matrix.SpecialLinearGroup.transvection hij.symm 1 * Matrix.SpecialLinearGroup.transvection hij (-1) := by
  have hc : ∀ {i j : Fin n} (h : i ≠ j) (c : ℂ),
      (Matrix.SpecialLinearGroup.transvection h c : Matrix (Fin n) (Fin n) ℂ) = Matrix.transvection i j c :=
    fun _ _ => rfl
  apply Subtype.ext
  ext a b'
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2n_coe, hc]
  rcases eq_or_ne b' j with rfl | hbj
  · simp only [Matrix.mul_transvection_apply_same, Matrix.mul_transvection_apply_of_ne i b' _ i hij,
      Matrix.mul_transvection_apply_of_ne b' i _ b' hij.symm]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.single_apply]
    rcases eq_or_ne a i with rfl | hai
    · simp [hij, hij.symm]
      simp only [mul_inv_cancel₀ ht, inv_mul_cancel₀ ht] <;> ring
    · rcases eq_or_ne a b' with rfl | haj
      · simp [hij, hij.symm]
        simp only [mul_inv_cancel₀ ht, inv_mul_cancel₀ ht] <;> ring
      · simp [hij.symm, hai, haj, Ne.symm hai, Ne.symm haj]
  · rcases eq_or_ne b' i with rfl | hbi
    · simp only [Matrix.mul_transvection_apply_same, Matrix.mul_transvection_apply_of_ne b' j _ b' hij,
        Matrix.mul_transvection_apply_of_ne j b' _ j hij.symm]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.single_apply]
      rcases eq_or_ne a j with rfl | hai
      · simp [hij, hij.symm]
        simp only [mul_inv_cancel₀ ht, inv_mul_cancel₀ ht] <;> ring
      · rcases eq_or_ne a b' with rfl | haj
        · simp [hij, hij.symm]
          simp only [mul_inv_cancel₀ ht, inv_mul_cancel₀ ht] <;> ring
        · simp [hij.symm, hai, haj, Ne.symm hai, Ne.symm haj]
    · simp only [Matrix.mul_transvection_apply_of_ne i j _ b' hbj,
        Matrix.mul_transvection_apply_of_ne j i _ b' hbi]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.single_apply]
      rcases eq_or_ne a b' with rfl | hab
      · simp [hbi, hbj, Ne.symm hbi, Ne.symm hbj]
      · simp [hab, Ne.symm hbj]

/-! ### the constant is `1` -/

section

variable {N D : MvPolynomial (Var k b) ℂ}

theorem rel_transvection [DecidableEq β] (hN : N ≠ 0) (hD : D ≠ 0)
    (hA : ∀ (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x x' : Var k b → ℂ),
      eval (act g x) N * eval x' N * (eval (act g x') D * eval x D) =
        eval (act g x') N * eval x N * (eval (act g x) D * eval x' D))
    (B : β) {i j : Fin (b B)} (hij : i ≠ j) (c : ℂ) :
    Rel N D (Pi.mulSingle B (Matrix.SpecialLinearGroup.transvection hij c)) 1 := by
  have hu : ∀ c c' : ℂ, (Pi.mulSingle B (Matrix.SpecialLinearGroup.transvection hij (c + c')) :
      ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) =
      Pi.mulSingle B (Matrix.SpecialLinearGroup.transvection hij c) *
        Pi.mulSingle B (Matrix.SpecialLinearGroup.transvection hij c') := by
    intro c c'
    rw [Matrix.SpecialLinearGroup.transvection_add, Pi.mulSingle_mul]
  choose f hf0 hf using fun c : ℂ =>
    rel_exists hN hD hA (Pi.mulSingle B (Matrix.SpecialLinearGroup.transvection hij c))
  have hadd : ∀ c c' : ℂ, f (c + c') = f c * f c' := by
    intro c c'
    have h1 := rel_mul hN hD (hf c) (hf c')
    rw [← hu] at h1
    exact rel_unique hN hD (hf (c + c')) h1
  have hsq : ∀ t : ℂ, t ≠ 0 → ∀ c : ℂ, f (t ^ 2 * c) = f c := by
    intro t ht c
    obtain ⟨e, he0, he⟩ :=
      rel_exists hN hD hA (Pi.mulSingle B (Matrix.SpecialLinearGroup.diag2n hij t ht))
    have h1 := rel_mul hN hD he (hf c)
    have h2 := rel_mul hN hD (hf (t ^ 2 * c)) he
    rw [← Pi.mulSingle_mul, diag2n_mul_transvection, Pi.mulSingle_mul] at h1
    have h3 := rel_unique hN hD h2 h1
    exact mul_right_cancel₀ he0 (by rw [h3, mul_comm])
  have h1 : ∀ c : ℂ, c ≠ 0 → f c = f 1 := by
    intro c hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hc (by rw [← ht]; ring)
    have := hsq t ht0 1
    rwa [mul_one, ht] at this
  have h2 : f 1 = 1 := by
    have h3 := hadd 1 1
    rw [h1 (1 + 1) (by norm_num)] at h3
    have h4 : f 1 * (f 1 - 1) = 0 := by linear_combination -h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 (hf0 1)
    · exact sub_eq_zero.1 h5
  have h3 : f c = 1 := by
    by_cases hc : c = 0
    · subst hc
      have h3 := hadd 0 0
      rw [add_zero] at h3
      have h4 : f 0 * (f 0 - 1) = 0 := by linear_combination -h3
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 (hf0 0)
      · exact sub_eq_zero.1 h5
    · rw [h1 c hc, h2]
  have := hf c
  rwa [h3] at this

theorem rel_diag2n [DecidableEq β] (hN : N ≠ 0) (hD : D ≠ 0)
    (hA : ∀ (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x x' : Var k b → ℂ),
      eval (act g x) N * eval x' N * (eval (act g x') D * eval x D) =
        eval (act g x') N * eval x N * (eval (act g x) D * eval x' D))
    (B : β) {i j : Fin (b B)} (hij : i ≠ j) (t : ℂ) (ht : t ≠ 0) :
    Rel N D (Pi.mulSingle B (Matrix.SpecialLinearGroup.diag2n hij t ht)) 1 := by
  rw [diag2n_eq_prod hij t ht]
  simp only [Pi.mulSingle_mul]
  refine rel_mul_one hN hD (rel_mul_one hN hD (rel_mul_one hN hD (rel_mul_one hN hD
    (rel_mul_one hN hD ?_ ?_) ?_) ?_) ?_) ?_
  all_goals exact rel_transvection hN hD hA B _ _

theorem rel_single [DecidableEq β] (hN : N ≠ 0) (hD : D ≠ 0)
    (hA : ∀ (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x x' : Var k b → ℂ),
      eval (act g x) N * eval x' N * (eval (act g x') D * eval x D) =
        eval (act g x') N * eval x N * (eval (act g x) D * eval x' D))
    (B : β) (m : Matrix.SpecialLinearGroup (Fin (b B)) ℂ) : Rel N D (Pi.mulSingle B m) 1 := by
  rcases subsingleton_or_nontrivial (Fin (b B)) with hs | hn
  · rw [Subsingleton.elim m 1, Pi.mulSingle_one]
    exact rel_one
  · refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
      (fun m => Rel N D (Pi.mulSingle B m) 1) m ?_ ?_ ?_
    · intro i j hij c hc
      exact rel_diag2n hN hD hA B hij c hc
    · intro i j hij a
      exact rel_transvection hN hD hA B hij a
    · intro A A' hA1 hA2
      show Rel N D (Pi.mulSingle B (A * A')) 1
      rw [Pi.mulSingle_mul]
      exact rel_mul_one hN hD hA1 hA2

theorem rel_all (hN : N ≠ 0) (hD : D ≠ 0)
    (hA : ∀ (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x x' : Var k b → ℂ),
      eval (act g x) N * eval x' N * (eval (act g x') D * eval x D) =
        eval (act g x') N * eval x N * (eval (act g x) D * eval x' D))
    (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) : Rel N D g 1 := by
  classical
  have key : ∀ s : Finset β, Rel N D (fun B => if B ∈ s then g B else 1) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun B => if B ∈ (∅ : Finset β) then g B else 1) =
          (1 : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) := by
        funext B
        simp
      rw [this]
      exact rel_one
    | insert a s ha ih =>
      have : (fun B => if B ∈ insert a s then g B else 1) =
          Pi.mulSingle a (g a) * (fun B => if B ∈ s then g B else (1 : Matrix.SpecialLinearGroup (Fin (b B)) ℂ)) := by
        funext B
        by_cases hBa : B = a
        · subst hBa
          simp [ha]
        · simp [hBa]
      rw [this]
      exact rel_mul_one hN hD (rel_single hN hD hA a (g a)) ih
  have h := key Finset.univ
  have h2 : (fun B => if B ∈ (Finset.univ : Finset β) then g B else 1) = g := by
    funext B
    simp
  rwa [h2] at h

end

/-- **the block-`SL` step from Zariski density of `SU(m)` in `SL(m, ℂ)`** -/
theorem cpStep4_of_dense (hk : ∀ B, k B < b B) (hd : ∀ m, SUDense m) : CPStep4 (k := k) (b := b) hk := by
  intro N D hN hD hS g x
  have hA : ∀ (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x x' : Var k b → ℂ),
      eval (act g x) N * eval x' N * (eval (act g x') D * eval x D) =
        eval (act g x') N * eval x N * (eval (act g x) D * eval x' D) :=
    fun g x x' => stabSL hd N D hS (fun B => (g B : Matrix (Fin (b B)) (Fin (b B)) ℂ)) (fun B => (g B).2) x x'
  have h := rel_all hN hD hA g x
  rwa [one_mul] at h

end Circle.QC2.CP

#print axioms Circle.QC2.CP.cpStep4_of_dense
