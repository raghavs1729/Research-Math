import P.Circle.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul

/-!
# Circle/Tensor — the alternating three-forms of §2 (BLUEPRINT B2.0)

## Conventions fixed here (UNCLEAR.md)

* **Index set.** `Idx m₁ m₂ m₃ := Fin m₁ ⊕ Fin m₂ ⊕ Fin m₃` (lists `A`, `B`, `C`), so `D = Idx → F`.
* **Three-forms** are functions `Idx → Idx → Idx → F`; `altExtend g` extends `g` on `A × B × C` by
  alternation and by zero on repeated lists. Contraction in the **first** slot: `contract T x`.
* **U10 (three meanings of `S`).** `Sexp` has entries `b_i + b_j + b_k − K_{ijk}` (PROOF.md l.111–112,
  derivative of the exponential tensor). `Sneg` has entries `−K_{ijk}` (unitarytest.md l.19). They
  differ by `altExtend` of a sum of single-index terms, which vanishes whenever one argument is
  zero-sum and the other two are paired with list sums — the precise statement is B2.0b in
  `B2Statements.lean`. All of §2 uses `Sexp`.
* **Restricted rank.** For a matrix `M` and subspace `W`, `restrictRank M W = dim W − dim Rad` with
  `Rad = {y ∈ W | ∀ w ∈ W, w ⬝ M y = 0}` (the form `(w,y) ↦ w ⬝ M y` on `W × W`); leaf (i) proves
  this is the rank that appears in the local test.
* **U11 (`b_D`, `b_E`).** For a contraction matrix `M = ι_x τ`, a set `J` of `rank M` coordinates with
  `M_JJ` invertible, and `t_{h,p} = (τ(h,p,j))_{j∈J}`, the second form is
  `B_{p,q}(h,l) = t_{h,p}ᵀ (M_JJ)⁻¹ t_{l,q}` (this equals `ω(A_h p, A_l q)` of PROOF.md l.170–176 up to
  a global sign, which does not affect ranks). `bOf` is the largest rank, on a subspace `H`, of a linear
  combination of finitely many such forms with each `(p_t, q_t)` in one list. One definition serves
  `b_D` (full tensor, `p, q ∈ D_i`, `H` = generic kernel) and `b_E` (`S|_E`, `p, q ∈ E_i`).
-/

noncomputable section

namespace Circle

open Matrix Module

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

/-- index set of the arc coordinates -/
abbrev Idx (m₁ m₂ m₃ : ℕ) := Fin m₁ ⊕ Fin m₂ ⊕ Fin m₃

/-- which list a coordinate belongs to -/
def listOf : Idx m₁ m₂ m₃ → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- alternating extension of a function on `A × B × C` -/
def altExtend (g : Fin m₁ → Fin m₂ → Fin m₃ → F) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F
  | Sum.inl i, Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => g i j k
  | Sum.inl i, Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inl i, Sum.inr (Sum.inr k) => -g i j k
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k), Sum.inl i => g i j k
  | Sum.inr (Sum.inr k), Sum.inl i, Sum.inr (Sum.inl j) => g i j k
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j), Sum.inl i => -g i j k
  | _, _, _ => 0

/-- contraction in the first slot: `(ι_x T)_{vw} = Σ_u x_u T(u,v,w)` -/
def contract (T : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F) (x : Idx m₁ m₂ m₃ → F) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F :=
  fun v w => ∑ u, x u * T u v w

/-- the list-sum functional `u_l` -/
def listSum (l : Fin 3) : (Idx m₁ m₂ m₃ → F) →ₗ[F] F where
  toFun x := ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), x v
  map_add' x y := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- `E = ⋂ ker u_l` -/
def zeroSum : Submodule F (Idx m₁ m₂ m₃ → F) :=
  ⨅ l : Fin 3, LinearMap.ker (listSum l)

/-- vectors supported on list `l` -/
def onList (l : Fin 3) : Submodule F (Idx m₁ m₂ m₃ → F) where
  carrier := {x | ∀ v, listOf v ≠ l → x v = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb v hv => by simp [ha v hv, hb v hv]
  smul_mem' := fun c x hx v hv => by simp [hx v hv]

/-- `J = u_A ∧ u_B ∧ u_C` -/
def Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F := altExtend fun _ _ _ => 1

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- `τ_z`, entries `z^{−K_{ijk}}` (PROOF.md l.106–108) -/
def tauZ (z : F) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F :=
  altExtend fun i j k => z ^ (-(T.K i j k))

/-- `S = τ'(0)` of the exponential tensor, entries `b_i+b_j+b_k−K_{ijk}` (U10) -/
def Sexp [Algebra ℝ F] : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F :=
  altExtend fun i j k => algebraMap ℝ F (T.A.b i + T.B.b j + T.C.b k - T.K i j k)

/-- unitarytest.md's `S`, entries `−K_{ijk}` (U10) -/
def Sneg [Algebra ℝ F] : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F :=
  altExtend fun i j k => algebraMap ℝ F (-(T.K i j k : ℝ))

end Trio

/-- radical of the form `(w, y) ↦ w ⬝ M y` on `W` -/
def restrictRad (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F) (W : Submodule F (Idx m₁ m₂ m₃ → F)) :
    Submodule F (Idx m₁ m₂ m₃ → F) where
  carrier := {y | y ∈ W ∧ ∀ w ∈ W, w ⬝ᵥ (M *ᵥ y) = 0}
  zero_mem' := ⟨W.zero_mem, fun w _ => by simp⟩
  add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1, fun w hw => by
    rw [mulVec_add, dotProduct_add, ha.2 w hw, hb.2 w hw, add_zero]⟩
  smul_mem' := fun c x hx => ⟨W.smul_mem c hx.1, fun w hw => by
    rw [mulVec_smul, dotProduct_smul, hx.2 w hw, smul_zero]⟩

/-- rank of `M` restricted to `W × W` -/
def restrictRank (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F) (W : Submodule F (Idx m₁ m₂ m₃ → F)) :
    ℕ := finrank F W - finrank F (restrictRad M W)

/-- **U11.** the second form `B_{p,q}(h,l) = t_{h,p}ᵀ (M_JJ)⁻¹ t_{l,q}` for the contraction
`M = contract τ x` and a coordinate set `J` (to be used with `M_JJ` invertible, `|J| = rank M`) -/
def secondForm (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F) (x : Idx m₁ m₂ m₃ → F)
    (J : Finset (Idx m₁ m₂ m₃)) (p q h l : Idx m₁ m₂ m₃ → F) : F :=
  let MJ : Matrix J J F := fun a b => contract τ x a.1 b.1
  let t : (Idx m₁ m₂ m₃ → F) → (Idx m₁ m₂ m₃ → F) → J → F :=
    fun h p j => ∑ u, ∑ v, h u * p v * τ u v j.1
  t h p ⬝ᵥ (MJ⁻¹ *ᵥ t l q)

/-- **Superseded for `b_D`, `b_E`** by `bMax`/`formsOn` (`Circle/Second.lean`): for `b_E` this block
form computes a different number. Kept for reference. **U11.** `bOf τ x J H Dir`: the largest rank on `H` (as a matrix in a basis-free way: rank of the
Gram-type matrix on a spanning family `hs` of `H`) of a combination of second forms whose direction
pairs come from `Dir` (pairs inside one list: `D_i` for `b_D`, `E_i` for `b_E`). -/
def bOf (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F) (x : Idx m₁ m₂ m₃ → F)
    (J : Finset (Idx m₁ m₂ m₃)) {r : ℕ} (hs : Fin r → Idx m₁ m₂ m₃ → F)
    (Dir : Set ((Idx m₁ m₂ m₃ → F) × (Idx m₁ m₂ m₃ → F))) : ℕ :=
  sSup {n | ∃ (s : ℕ) (pq : Fin s → (Idx m₁ m₂ m₃ → F) × (Idx m₁ m₂ m₃ → F)) (c : Fin s → F),
    (∀ t, pq t ∈ Dir) ∧
    n = (Matrix.of fun a b : Fin r =>
      ∑ t, c t * secondForm τ x J (pq t).1 (pq t).2 (hs a) (hs b)).rank}

/-- direction pairs inside one list (for `b_D`) or inside one zero-sum list (for `b_E`) -/
def sameListPairs (zeroSumOnly : Bool) : Set ((Idx m₁ m₂ m₃ → F) × (Idx m₁ m₂ m₃ → F)) :=
  {pq | ∃ l : Fin 3, pq.1 ∈ onList l ∧ pq.2 ∈ onList l ∧
    (zeroSumOnly = true → pq.1 ∈ zeroSum ∧ pq.2 ∈ zeroSum)}

end Circle
