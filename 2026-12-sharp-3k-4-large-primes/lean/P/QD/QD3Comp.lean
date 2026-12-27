import P.QD.QD3Run
import P.QD.QD3Transl

/-!
# QD/QD3Comp — rows of the tree's grid matrix and the companion relation (stage 1 of `QuarterTranslatesForm`)

For a list `l` with closed grid data (`QC.ListGrid`: arcs `a ↦ [B_a, E_a]`, positions `e`, digits `digU B E`):
row `k` of `G(T)` at the arc `a` is `Row k a = Σ_{u∈[B_a,E_a]} ζ^{ku} T^u / D'(u)` (`gmat_eq_row`), the substitution
`T ↦ ζT` shifts rows (`sigma_gmat_eq_row`), and `run_identity` reads `Σ_{k≤m} b_k Row k = c T Σ_{k≤m} e_k Row k`
(`row_relation`), `𝓑 = Σ b_k Z^k = ∏(Z − ζ^{B_a})`, `𝓔 = Σ e_k Z^k = ∏(Z − ζ^{E_a})`, `c = ζ^{m+1−N}`.
-/

open MvPolynomial

noncomputable section

namespace Circle.QD3

open QC QD QD2

variable {m₁ m₂ m₃ : ℕ}

local notation "𝒜" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Kf" => Kzx m₁ m₂ m₃

/-- row `k` of the grid matrix at the arc `a` (runs `[B_a, E_a]`, digits `digU B E`) -/
def rowK {l : Fin 3} (B E : ListIdx m₁ m₂ m₃ l → ℤ) (q : ℂ) (k : ℕ) (a : ListIdx m₁ m₂ m₃ l) : Kf :=
  ∑ u ∈ Finset.Icc (B a) (E a),
    algebraMap ℂ Kf (q ^ ((k : ℤ) * u) / dPr (q := q) B E u) * (Trio.varT : Kf) ^ u

theorem gmat_eq_row (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (l : Fin 3) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ)
    (hdig : ∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a))
    (hU : QM.T.digitsOfList Q (fun _ => true) l = digU B E)
    (a' a : ListIdx m₁ m₂ m₃ l) :
    QM.T.Gmat Q (fun _ => true) a'.1 a.1 = rowK B E (zeta Q) (jIndex a'.1) a := by
  simp only [Trio.Gmat, a'.2, a.2, if_true, hdig, rowK, Trio.Dprime, hU, dPr]

theorem sigmaK_varT {ζ : ℂ} (hζ : ζ ≠ 0) :
    sigmaK ζ hζ (Trio.varT : Kf) = algebraMap ℂ Kf ζ * Trio.varT := by
  rw [Trio.varT, genPt, sigmaK_algebraMap]
  simp [rotA, MvPolynomial.algebraMap_eq]
  rfl

theorem sigmaK_algebraMap_C {ζ : ℂ} (hζ : ζ ≠ 0) (c : ℂ) : sigmaK ζ hζ (algebraMap ℂ Kf c) = algebraMap ℂ Kf c := by
  rw [IsScalarTower.algebraMap_apply ℂ 𝒜 Kf, sigmaK_algebraMap, MvPolynomial.algebraMap_eq, rotA, aeval_C,
    MvPolynomial.algebraMap_eq]

theorem sigmaK_zpow_varT {ζ : ℂ} (hζ : ζ ≠ 0) (u : ℤ) :
    sigmaK ζ hζ ((Trio.varT : Kf) ^ u) = algebraMap ℂ Kf (ζ ^ u) * Trio.varT ^ u := by
  rw [map_zpow₀, sigmaK_varT, mul_zpow, map_zpow₀]

/-- `T ↦ ζT` shifts the rows: `σ(Row k) = Row (k+1)` -/
theorem sigma_rowK {l : Fin 3} (B E : ListIdx m₁ m₂ m₃ l → ℤ) {q : ℂ} (hq : q ≠ 0) (k : ℕ)
    (a : ListIdx m₁ m₂ m₃ l) : sigmaK q hq (rowK B E q k a) = rowK B E q (k + 1) a := by
  simp only [rowK, map_sum, map_mul, sigmaK_algebraMap_C, sigmaK_zpow_varT]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_assoc, ← map_mul]
  congr 2
  rw [div_mul_eq_mul_div, ← zpow_add₀ hq]
  congr 2; push_cast; ring

/-- `∏_a (X − ζ^{v_a})` -/
def nodalP {l : Fin 3} (q : ℂ) (v : ListIdx m₁ m₂ m₃ l → ℤ) : Polynomial ℂ :=
  ∏ a, (Polynomial.X - Polynomial.C (q ^ v a))

theorem natDegree_nodalP_le {l : Fin 3} (q : ℂ) (v : ListIdx m₁ m₂ m₃ l → ℤ) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) : (nodalP q v).natDegree ≤ m := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Polynomial.natDegree_X_sub_C_le (q ^ v a)).trans ?_
  simp [Fintype.card_congr e]

theorem sum_coeff_rowK {l : Fin 3} (B E : ListIdx m₁ m₂ m₃ l → ℤ) (q : ℂ) {m : ℕ}
    (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (v : ListIdx m₁ m₂ m₃ l → ℤ) (a : ListIdx m₁ m₂ m₃ l) :
    ∑ k ∈ Finset.range (m + 1), algebraMap ℂ Kf ((nodalP q v).coeff k) * rowK B E q k a =
      ∑ u ∈ Finset.Icc (B a) (E a),
        algebraMap ℂ Kf ((∏ a', (q ^ u - q ^ v a')) / dPr (q := q) B E u) * (Trio.varT : Kf) ^ u := by
  simp only [rowK, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [← map_mul, ← map_sum]
  congr 1
  have hev : (nodalP q v).eval (q ^ u) = ∏ a', (q ^ u - q ^ v a') := by
    simp [nodalP, Polynomial.eval_prod]
  rw [← hev, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_nodalP_le q v e)), Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_div_assoc', ← zpow_natCast, ← zpow_mul, mul_comm u]

/-- **the companion relation among the rows** (`run_identity` in rows) -/
theorem row_relation {l : Fin 3} {m Q : ℕ} (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) {q : ℂ} (hq : IsPrimitiveRoot q Q)
    (hQ : 0 < Q) (B E : ListIdx m₁ m₂ m₃ l → ℤ) (hBE : ∀ a, B a ≤ E a)
    (hord : ∀ a a', e a < e a' → E a < B a') (hwrap : ∀ a a', E a' < B a + Q) (a : ListIdx m₁ m₂ m₃ l) :
    ∑ k ∈ Finset.range (m + 1), algebraMap ℂ Kf ((nodalP q B).coeff k) * rowK B E q k a =
      algebraMap ℂ Kf (q ^ ((m : ℤ) + 1 - (digU B E).card)) * Trio.varT *
        ∑ k ∈ Finset.range (m + 1), algebraMap ℂ Kf ((nodalP q E).coeff k) * rowK B E q k a := by
  rw [sum_coeff_rowK B E q e B a, sum_coeff_rowK B E q e E a]
  exact run_identity e hq hQ B E hBE hord hwrap (Trio.varT : Kf) varT_ne_zero a

end Circle.QD3
