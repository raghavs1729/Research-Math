import P.QB.SLTransitive
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# QC/QC2CPFinal — the last step of `lem:w3-cp` (w3-orbit.tex l.256–263)

"Since every block has fewer lists than its count, this action is transitive on the tuples with `(P'_j)_{j ∈ B}`
independent for every block … This set of tuples is a dense open set containing `P` and `2P`, so `F(2P) = F(P)`,
contradicting homogeneity of positive degree."

Setting: blocks `B : β`, block `B` has `k B` vectors of `ℂ^{b B}`, `k B < b B`; the variables are
`⟨B, i, r⟩` (`i < k B`, `r < b B`). `F = N / D` with `N, D` polynomials.

Proved here (compiles, standard axioms): `cp_final` — if `N, D ≠ 0`, `N(c x) = c^a N(x)`, `D(c x) = c^e D(x)` and
`N(g x) D(x) = N(x) D(g x)` for every `g ∈ ∏_B SL(b B, ℂ)`, then `a = e` (so a homogeneous `F` of positive degree
cannot be invariant).
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle.QC2.CP

variable {β : Type} [Fintype β] (k b : β → ℕ)

/-- the variables: block `B`, vector `i`, coordinate `r` -/
abbrev Var := Σ B : β, Fin (k B) × Fin (b B)

variable {k b}

/-- the block action of `∏_B SL(b B)` -/
def act (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x : Var k b → ℂ) : Var k b → ℂ :=
  fun v => ((g v.1 : Matrix (Fin (b v.1)) (Fin (b v.1)) ℂ) *ᵥ fun s => x ⟨v.1, v.2.1, s⟩) v.2.2

/-- the vectors of block `B` -/
def blockVec (x : Var k b → ℂ) (B : β) : Fin (k B) → Fin (b B) → ℂ := fun i r => x ⟨B, i, r⟩

/-- the leading minor of block `B` -/
def minor (hk : ∀ B, k B < b B) (B : β) : MvPolynomial (Var k b) ℂ :=
  (Matrix.of fun i j : Fin (k B) => (X ⟨B, i, Fin.castLE (hk B).le j⟩ : MvPolynomial (Var k b) ℂ)).det

theorem eval_minor (hk : ∀ B, k B < b B) (B : β) (x : Var k b → ℂ) :
    eval x (minor hk B) = (Matrix.of fun i j : Fin (k B) => x ⟨B, i, Fin.castLE (hk B).le j⟩).det := by
  rw [minor, RingHom.map_det]
  congr 1
  ext i j
  simp

theorem minor_ne_zero (hk : ∀ B, k B < b B) (B : β) : minor (k := k) (b := b) hk B ≠ 0 := by
  classical
  intro h0
  have h1 := eval_minor hk B (fun v : Var k b => if (v.2.2 : ℕ) = (v.2.1 : ℕ) then (1 : ℂ) else 0)
  rw [h0, map_zero] at h1
  have h2 : (Matrix.of fun i j : Fin (k B) =>
      (if ((Fin.castLE (hk B).le j : Fin (b B)) : ℕ) = (i : ℕ) then (1 : ℂ) else 0)) = 1 := by
    ext i j
    simp only [Matrix.of_apply, Fin.val_castLE, Matrix.one_apply, Fin.ext_iff]
    simp only [eq_comm]
  rw [h2, det_one] at h1
  exact zero_ne_one h1

theorem indep_of_minor (hk : ∀ B, k B < b B) (B : β) (x : Var k b → ℂ) (h : eval x (minor hk B) ≠ 0) :
    LinearIndependent ℂ (blockVec x B) := by
  rw [eval_minor] at h
  have h1 : LinearIndependent ℂ (Matrix.of fun i j : Fin (k B) => x ⟨B, i, Fin.castLE (hk B).le j⟩).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero h
  let f : (Fin (b B) → ℂ) →ₗ[ℂ] (Fin (k B) → ℂ) := LinearMap.funLeft ℂ ℂ (Fin.castLE (hk B).le)
  exact LinearIndependent.of_comp f h1

/-- **the last step of `lem:w3-cp`** -/
theorem cp_final (hk : ∀ B, k B < b B) (N D : MvPolynomial (Var k b) ℂ) (hN : N ≠ 0) (hD : D ≠ 0) (a e : ℕ)
    (hNh : ∀ (c : ℂ) (x : Var k b → ℂ), eval (c • x) N = c ^ a * eval x N)
    (hDh : ∀ (c : ℂ) (x : Var k b → ℂ), eval (c • x) D = c ^ e * eval x D)
    (hinv : ∀ (g : ∀ B, Matrix.SpecialLinearGroup (Fin (b B)) ℂ) (x : Var k b → ℂ),
      eval (act g x) N * eval x D = eval x N * eval (act g x) D) : a = e := by
  classical
  have hR : N * D * ∏ B, minor hk B ≠ 0 :=
    mul_ne_zero (mul_ne_zero hN hD) (Finset.prod_ne_zero_iff.2 fun B _ => minor_ne_zero hk B)
  obtain ⟨x, hx⟩ : ∃ x : Var k b → ℂ, eval x (N * D * ∏ B, minor hk B) ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hR (MvPolynomial.funext fun x => by rw [hno x, map_zero])
  rw [map_mul, map_mul, map_prod] at hx
  have hNx : eval x N ≠ 0 := fun h => hx (by rw [h]; ring)
  have hDx : eval x D ≠ 0 := fun h => hx (by rw [h]; ring)
  have hMx : ∀ B, eval x (minor hk B) ≠ 0 := fun B h =>
    hx (by rw [Finset.prod_eq_zero (Finset.mem_univ B) h, mul_zero])
  have hind : ∀ B, LinearIndependent ℂ (blockVec x B) := fun B => indep_of_minor hk B x (hMx B)
  have hind2 : ∀ B, LinearIndependent ℂ (blockVec ((2 : ℂ) • x) B) := fun B => by
    have : blockVec ((2 : ℂ) • x) B = fun i => (2 : ℂ) • blockVec x B i := by
      funext i r; simp [blockVec]
    rw [this]
    exact (hind B).units_smul (fun _ => Units.mk0 (2 : ℂ) two_ne_zero)
  choose g hg using fun B => Circle.QB.sl_transitive_spare_field (hk B) _ _ (hind B) (hind2 B)
  have hact : act g x = (2 : ℂ) • x := by
    funext v
    obtain ⟨B, i, r⟩ := v
    exact congrFun (hg B i) r
  have h := hinv g x
  rw [hact, hNh, hDh] at h
  have h2 : (2 : ℂ) ^ a = (2 : ℂ) ^ e := by
    have h3 : ((2 : ℂ) ^ a - (2 : ℂ) ^ e) * (eval x N * eval x D) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exact absurd h4 (mul_ne_zero hNx hDx)
  have h5 : (2 : ℝ) ^ a = (2 : ℝ) ^ e := by exact_mod_cast h2
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h5)

end Circle.QC2.CP

#print axioms Circle.QC2.CP.cp_final
