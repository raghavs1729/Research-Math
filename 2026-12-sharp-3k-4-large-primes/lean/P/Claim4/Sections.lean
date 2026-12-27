import P.Claim4.CurveAlg
import P.Circle.PositivePlane
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The section spaces of claim (4) (paper w1-second.tex, "The grid matrix", Lemma gridgeneric, Prop. bg)

Definitions only (with elementary lemmas); they make `sec Q c` of `Claim4Grid` (Interface.lean) a concrete number.

* **Arc polynomials.** For an input `f : ZMod Q → ℂ` (a function of the frequency, as in `Circle.Vspace`), its digit
  coefficients are `coefOf f u = Q⁻¹ ∑ₙ f(n) ζ^{−nu}` (Fourier inversion; for `f ∈ V_𝔇` these are the `c_u`), and
  for an arc `a` the polynomial `arcPoly f a = ∑_{u ∈ 𝔇_a} c_u T^{u − ⌊Q b_a⌋}` (`𝔇_a = Trio.digitsOfArc`, closed on
  the first two lists, open on the third).
* **The tensor `𝒯(T)`**, entries `T^{⌊Qb_i⌋ + ⌊Qb_j⌋ + ⌊Qb_k⌋ − Q K_{ijk}}` (`= T^{Q(b_i+b_j+b_k−K)}` when the `Qb` are
  integers), and `𝖬_y(T) = ι_y 𝒯(T)` (`gridMat`).
* **The auxiliary factor** `ℂ^ν`, `ν = 2^{n₀}`, indexed by `Fin n₀ → Fin 2`; `P_j`, `Q_j` act as `e₁₂`, `e₂₁` on the
  `j`-th factor (`secP`, `secQ`).
* **The radical space** `radSpace 𝔐₀ 𝔐` of the quadratic coefficient `Γ` of Lemma schur2(c) for the pencil
  `𝔐₀ + δ 𝔐`: vectors `Y ∈ ker 𝔐₀` such that some `W` with `𝔐₀ W = 𝔐 Y` has `Zᵀ 𝔐 W = 0` for all `Z ∈ ker 𝔐₀`.
  (With `𝔐₀ = M₀ ⊗ I` alternating and `𝔐 = ∑ M_α ⊗ X_α`, `M_α` alternating, `Γ(Z, Y) = −δ⁻¹ Zᵀ 𝔐 (A ⊗ I) 𝔐 Y` on
  `ker 𝔐₀`, `A` the block inverse of GForm.lean, and `W = δ⁻¹ (A ⊗ I) 𝔐 Y`; when the first-order vanishing (a) of
  Lemma schur2 holds, the condition does not depend on the choice of `W`. No block choice is needed here.)
* **The sections** `secSpace`: polynomial vectors `Y = (Y_{(v,e)})` with `deg Y_{(v,e)} ≤ W*_v = ⌊Qe_v⌋ − ⌊Qb_v⌋`
  whose image over `ℂ(T)` lies in the radical space of `𝖬_x ⊗ I + δ ∑_j (𝖬_{y_{j,0}} ⊗ P_j + 𝖬_{y_{j,1}} ⊗ Q_j)`.
  `secDim = 2 dim secSpace` is the `n_L + n_R` of secondsections.md (the paper's single space `𝒴`, counted for both
  sides).
-/

open Matrix Polynomial

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the digit coefficient of residue `u` of an input `f` (Fourier inversion) -/
def coefOf (Q : ℕ) [NeZero Q] (f : ZMod Q → ℂ) (u : ℤ) : ℂ :=
  (Q : ℂ)⁻¹ * ∑ n : ZMod Q, f n * zeta Q ^ (-((n.val : ℤ) * u))

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- the closed/open convention of the source: closed digits on `A, B`, open on `C` -/
def closedConv : Fin 3 → Bool := ![true, true, false]

/-- the digits of an arc -/
def digs (a : Idx m₁ m₂ m₃) : Finset ℤ := T.digitsOfArc Q closedConv a

/-- the shift `⌊Q b_a⌋` -/
def shiftOf (a : Idx m₁ m₂ m₃) : ℤ := ⌊(Q : ℝ) * T.startOf a⌋

/-- the degree bound `W*_a = ⌊Q e_a⌋ − ⌊Q b_a⌋` -/
def degBound (a : Idx m₁ m₂ m₃) : ℕ := (⌊(Q : ℝ) * T.endOf a⌋ - T.shiftOf Q a).toNat

/-- the arc polynomial of an input on arc `a` -/
def arcPoly (f : ZMod Q → ℂ) (a : Idx m₁ m₂ m₃) : ℂ[X] :=
  ∑ u ∈ T.digs Q a, Polynomial.C (coefOf Q f u) * X ^ (u - T.shiftOf Q a).toNat

/-- the exponent of `𝒯(T)` -/
def gridEx (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : ℕ :=
  (T.shiftOf Q (Sum.inl i) + T.shiftOf Q (Sum.inr (Sum.inl j)) + T.shiftOf Q (Sum.inr (Sum.inr k)) -
    Q * T.K i j k).toNat

/-- **the tensor `𝒯(T)`** -/
def gridTensor : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ[X] := altE fun i j k => X ^ T.gridEx Q i j k

/-- the arc-polynomial vector of a family of list inputs; arcs of lists outside `onL` get `0` -/
def inputVec (x : Fin 3 → ZMod Q → ℂ) (onL : Fin 3 → Prop) [DecidablePred onL] : Idx m₁ m₂ m₃ → ℂ[X] :=
  fun a => if onL (listOf a) then T.arcPoly Q (x (listOf a)) a else 0

/-- **`𝖬_y(T)`** for list inputs `x` (all lists) -/
def gridMat (x : Fin 3 → ZMod Q → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ[X] :=
  contr (T.gridTensor Q) (T.inputVec Q x fun _ => True)

/-- `𝖬_y(T)` for one input `y` on one list `l` (zero on the other lists) -/
def gridMatOn (l : Fin 3) (y : ZMod Q → ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ[X] :=
  contr (T.gridTensor Q) (T.inputVec Q (fun _ => y) fun l' => l' = l)

end Trio

/-! ### The auxiliary factor -/

/-- indices of `ℂ^ν = (ℂ²)^{⊗ n₀}` -/
abbrev Aux (n₀ : ℕ) := Fin n₀ → Fin 2

/-- `P_j`: `e₁₂` on the `j`-th factor -/
def secP {R : Type*} [CommRing R] {n₀ : ℕ} (j : Fin n₀) : Matrix (Aux n₀) (Aux n₀) R := fun ε ε' =>
  if ε j = 0 ∧ ε' j = 1 ∧ ∀ i, i ≠ j → ε i = ε' i then 1 else 0

/-- `Q_j = P_jᵀ`: `e₂₁` on the `j`-th factor -/
def secQ {R : Type*} [CommRing R] {n₀ : ℕ} (j : Fin n₀) : Matrix (Aux n₀) (Aux n₀) R := (secP j)ᵀ

/-! ### The radical space of `Γ` -/

/-- **the radical of the quadratic coefficient** of the pencil `𝔐₀ + δ 𝔐` on `ker 𝔐₀` -/
def radSpace {F ι : Type*} [Field F] [Fintype ι] (M₀ M : Matrix ι ι F) : Submodule F (ι → F) where
  carrier := {Y | M₀ *ᵥ Y = 0 ∧ ∃ W, M₀ *ᵥ W = M *ᵥ Y ∧ ∀ Z, M₀ *ᵥ Z = 0 → Z ⬝ᵥ (M *ᵥ W) = 0}
  zero_mem' := ⟨Matrix.mulVec_zero _, 0, by simp, fun Z _ => by simp⟩
  add_mem' := by
    rintro Y Y' ⟨h0, W, hW, hZ⟩ ⟨h0', W', hW', hZ'⟩
    refine ⟨by rw [Matrix.mulVec_add, h0, h0', add_zero], W + W', by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hW, hW'], fun Z hz => ?_⟩
    rw [Matrix.mulVec_add, dotProduct_add, hZ Z hz, hZ' Z hz, add_zero]
  smul_mem' := by
    rintro s Y ⟨h0, W, hW, hZ⟩
    refine ⟨by rw [Matrix.mulVec_smul, h0, smul_zero], s • W, by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hW], fun Z hz => ?_⟩
    rw [Matrix.mulVec_smul, dotProduct_smul, hZ Z hz, smul_zero]

/-! ### The sections -/

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- `ℂ(T)` -/
abbrev RatT := FractionRing ℂ[X]

/-- the base matrix `𝖬_x ⊗ I` over `ℂ(T)` -/
def secBase (n₀ : ℕ) (x : Fin 3 → ZMod Q → ℂ) :
    Matrix (Idx m₁ m₂ m₃ × Aux n₀) (Idx m₁ m₂ m₃ × Aux n₀) RatT :=
  Matrix.kronecker ((T.gridMat Q x).map (algebraMap ℂ[X] RatT)) (1 : Matrix (Aux n₀) (Aux n₀) RatT)

/-- the direction matrix `∑_j (𝖬_{y_{j,0}} ⊗ P_j + 𝖬_{y_{j,1}} ⊗ Q_j)` over `ℂ(T)` (pair `j` on list `l j`) -/
def secDir (n₀ : ℕ) (l : Fin n₀ → Fin 3) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    Matrix (Idx m₁ m₂ m₃ × Aux n₀) (Idx m₁ m₂ m₃ × Aux n₀) RatT :=
  ∑ j, (Matrix.kronecker ((T.gridMatOn Q (l j) (y j 0)).map (algebraMap ℂ[X] RatT)) (secP j) +
    Matrix.kronecker ((T.gridMatOn Q (l j) (y j 1)).map (algebraMap ℂ[X] RatT)) (secQ j))

/-- **the sections**: polynomial vectors with `deg Y_{(v,e)} ≤ W*_v` in the radical space -/
def secSpace (n₀ : ℕ) (l : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    Submodule ℂ (Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]) where
  carrier := {Y | (∀ i, (Y i).natDegree ≤ T.degBound Q i.1) ∧
    (fun i => algebraMap ℂ[X] RatT (Y i)) ∈ radSpace (T.secBase Q n₀ x) (T.secDir Q n₀ l y)}
  zero_mem' := ⟨fun i => by simp, by
    have h0 : (fun i => algebraMap ℂ[X] RatT ((0 : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]) i)) = 0 := by
      funext i; simp
    rw [h0]; exact (radSpace (T.secBase Q n₀ x) (T.secDir Q n₀ l y)).zero_mem⟩
  add_mem' := by
    rintro Y Y' ⟨hd, hr⟩ ⟨hd', hr'⟩
    refine ⟨fun i => (natDegree_add_le _ _).trans (max_le (hd i) (hd' i)), ?_⟩
    have := (radSpace (T.secBase Q n₀ x) (T.secDir Q n₀ l y)).add_mem hr hr'
    convert this using 1
    funext i; simp
  smul_mem' := by
    rintro s Y ⟨hd, hr⟩
    refine ⟨fun i => (natDegree_smul_le _ _).trans (hd i), ?_⟩
    have := (radSpace (T.secBase Q n₀ x) (T.secDir Q n₀ l y)).smul_mem (algebraMap ℂ RatT s) hr
    convert this using 1
    funext i
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ ℂ[X] RatT]

/-- **`n_L + n_R`**: twice the dimension of the sections -/
def secDim (n₀ : ℕ) (l : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) : ℕ :=
  2 * Module.finrank ℂ (T.secSpace Q n₀ l x y)

end Trio

end Circle
