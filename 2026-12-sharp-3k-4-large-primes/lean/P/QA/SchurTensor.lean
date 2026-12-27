import P.QA.MinorCoeff
import P.QA.Minors2
import P.QA.GammaSigns
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# QA/SchurTensor — the order of the minors of `ℒ(δ)` on `D ⊗ ℂ^ν` in adapted blocks (`prop:w3-bounded`, the count)

Over `O = L⟦X⟧`, in blocks `R ⊕ Y` (radical, complement): `ι_x = diag(0, A)`, directions `[[0, β_α], [γ_α, a_α]]`,
`A t_α = γ_α`. If the forms `C(α, β) = β_α t_β` are antisymmetric in `(α, β)`, `C_j = C((j,0),(j,1)) = X K_j` is
symmetric, `X^{|Y|−2} ∣ det A`, and for every sign pattern `e` the matrix `Σ_j ±K_j` has constant term of rank `≤ b_E`,
with first-order term vanishing on its radical when `b_D = b_E + 1`, then `X^q` divides the `δ^{2 b_D ν}` coefficient of
every compressed `q`-minor, `q = (|Y| + b_D) ν` (`coeff_tensor_dvd`).
-/

open Matrix Polynomial

open scoped Kronecker PowerSeries

noncomputable section

namespace QA

open Fuchs (Ax PjM QjM Dj)

variable {n₀ : ℕ}

section sums

variable {O : Type*} [CommRing O]

/-- the operator of a direction -/
def XopR (α : Fin n₀ × Fin 2) : Matrix (Ax n₀) (Ax n₀) O := if α.2 = 0 then PjM α.1 else QjM α.1

theorem comm_XopR (α β : Fin n₀ × Fin 2) : (XopR α * XopR β - XopR β * XopR α : Matrix (Ax n₀) (Ax n₀) O) =
    if α.1 = β.1 then (if α.2 = 0 ∧ β.2 = 1 then Dj α.1 else if α.2 = 1 ∧ β.2 = 0 then -Dj α.1 else 0) else 0 := by
  obtain ⟨j, t⟩ := α
  obtain ⟨j', t'⟩ := β
  by_cases h : j = j'
  · subst h
    simp only [if_true]
    fin_cases t <;> fin_cases t' <;>
      simp [XopR, Fuchs.PP_zero, Fuchs.QQ_zero, ← Fuchs.PQ_comm]
  · rw [if_neg h]
    have hc : (XopR (j, t) * XopR (j', t') : Matrix (Ax n₀) (Ax n₀) O) = XopR (j', t') * XopR (j, t) := by
      simp only [XopR, Fuchs.PjM_eq, Fuchs.QjM_eq]
      split_ifs <;> exact Fuchs.Ej_comm h _ _ _ _
    rw [hc, sub_self]

/-- `Σ_{α,β} C(α,β) ⊗ X_α X_β = Σ_j C((j,0),(j,1)) ⊗ D_j` for antisymmetric `C` -/
theorem sum_anti {R : Type*} [IsDomain O] [CharZero O] (Cc : Fin n₀ × Fin 2 → Fin n₀ × Fin 2 → Matrix R R O)
    (hanti : ∀ α β, Cc α β = -Cc β α) :
    ∑ α, ∑ β, Cc α β ⊗ₖ (XopR α * XopR β) = ∑ j, Cc (j, 0) (j, 1) ⊗ₖ (Dj j : Matrix (Ax n₀) (Ax n₀) O) := by
  have kneg : ∀ (A : Matrix R R O) (B : Matrix (Ax n₀) (Ax n₀) O), (-A) ⊗ₖ B = -(A ⊗ₖ B) := fun A B => by
    ext i j; simp [kroneckerMap_apply]
  have knegr : ∀ (A : Matrix R R O) (B : Matrix (Ax n₀) (Ax n₀) O), A ⊗ₖ (-B) = -(A ⊗ₖ B) := fun A B => by
    ext i j; simp [kroneckerMap_apply]
  have ksub : ∀ (A : Matrix R R O) (B B' : Matrix (Ax n₀) (Ax n₀) O), A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
    fun A B B' => by ext i j; simp [kroneckerMap_apply, mul_sub]
  set S := ∑ α, ∑ β, Cc α β ⊗ₖ (XopR α * XopR β)
  have h2 : S + S = ∑ α, ∑ β, Cc α β ⊗ₖ (XopR α * XopR β - XopR β * XopR α) := by
    have hS : S = -∑ α, ∑ β, Cc α β ⊗ₖ (XopR β * XopR α) := by
      simp only [S]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hanti b a, kneg]
    nth_rewrite 2 [hS]
    rw [← sub_eq_add_neg]
    simp only [S, ksub, Finset.sum_sub_distrib]
  have h3 : ∑ α, ∑ β, Cc α β ⊗ₖ (XopR α * XopR β - XopR β * XopR α) =
      ∑ j, Cc (j, 0) (j, 1) ⊗ₖ (Dj j : Matrix (Ax n₀) (Ax n₀) O) + ∑ j, Cc (j, 0) (j, 1) ⊗ₖ Dj j := by
    simp only [comm_XopR]
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp only [if_true, Fin.sum_univ_two]
      simp [kronecker_zero, hanti (j, 1) (j, 0), kneg, knegr]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => ?_
      rw [if_neg (Ne.symm hj'), kronecker_zero]
    · simp
  have h4 := h2.trans h3
  ext i k
  have h5 := congrFun (congrFun h4 i) k
  simp only [Matrix.add_apply] at h5
  have h6 : (2 : O) * S i k = 2 * (∑ j, Cc (j, 0) (j, 1) ⊗ₖ (Dj j : Matrix (Ax n₀) (Ax n₀) O)) i k := by
    rw [two_mul, two_mul]; exact h5
  exact mul_left_cancel₀ two_ne_zero h6

theorem Dj_applyR (j : Fin n₀) (e e' : Ax n₀) :
    (Dj j : Matrix (Ax n₀) (Ax n₀) O) e e' = if e = e' then (if e j = 0 then 1 else -1) else 0 := by
  simp only [Dj, Fuchs.Ej, Matrix.sub_apply]
  have h2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t => by fin_cases t <;> simp
  rcases h2 (e j) with h | h
  · have : Function.update e j 0 = e := by rw [← h, Function.update_eq_self]
    simp [h, this, eq_comm]
  · have : Function.update e j 1 = e := by rw [← h, Function.update_eq_self]
    simp [h, this, eq_comm]
    split_ifs <;> simp

/-- the sign combination -/
def sgnSum {R : Type*} (K : Fin n₀ → Matrix R R O) (e : Ax n₀) : Matrix R R O :=
  ∑ j, (if e j = 0 then (1 : O) else -1) • K j

theorem sum_Dj {R : Type*} (K : Fin n₀ → Matrix R R O) :
    ∑ j, K j ⊗ₖ (Dj j : Matrix (Ax n₀) (Ax n₀) O) = blockDiagonal (sgnSum K) := by
  ext ⟨i, e⟩ ⟨l, e'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Dj_applyR, blockDiagonal_apply, sgnSum]
  split_ifs with he
  · simp [Matrix.sum_apply, Matrix.smul_apply, mul_comm]
  · simp

end sums

theorem rank_add_le' {F m n : Type*} [Field F] [Fintype m] [Fintype n] (A B : Matrix m n F) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h : LinearMap.range (A + B).mulVecLin ≤ LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rw [mulVecLin_add]
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h2 := (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  simpa only [finrank_range_mulVecLin] using h2

theorem rank_blockDiagonal_le {F R o : Type*} [Field F] [Fintype R] [DecidableEq R] [Fintype o] [DecidableEq o]
    (M : o → Matrix R R F) {b : ℕ} (h : ∀ e, (M e).rank ≤ b) : (blockDiagonal M).rank ≤ b * Fintype.card o := by
  classical
  have h1 : blockDiagonal M = ∑ e, (Matrix.of fun (x : R × o) (i : R) => if x = (i, e) then (1 : F) else 0) * M e *
      (Matrix.of fun (x : R × o) (i : R) => if x = (i, e) then (1 : F) else 0)ᵀ := by
    ext ⟨i, e⟩ ⟨l, e'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, blockDiagonal_apply, transpose_apply, of_apply, Prod.mk.injEq,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single l]
      · simp [eq_comm]
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  rw [h1]
  have h2 : ∀ s : Finset o, (∑ e ∈ s, (Matrix.of fun (x : R × o) (i : R) => if x = (i, e) then (1 : F) else 0) * M e *
      (Matrix.of fun (x : R × o) (i : R) => if x = (i, e) then (1 : F) else 0)ᵀ).rank ≤ b * s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s he ih =>
      rw [Finset.sum_insert he, Finset.card_insert_of_notMem he]
      refine (rank_add_le' _ _).trans ?_
      have h3 := ((rank_mul_le_left ((Matrix.of fun (x : R × o) (i : R) => if x = (i, e) then (1 : F) else 0) * M e)
        (Matrix.of fun (x : R × o) (i : R) => if x = (i, e) then (1 : F) else 0)ᵀ).trans
        (rank_mul_le_right _ (M e))).trans (h e)
      rw [mul_add, mul_one]; omega
  simpa using h2 Finset.univ

section series

open PowerSeries (constantCoeff)

variable {L : Type*} [Field L] [CharZero L] {R Y : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]

/-- `ℒ(δ)` in blocks -/
def Lten (A : Matrix Y Y L⟦X⟧) (β : Fin n₀ × Fin 2 → Matrix R Y L⟦X⟧) (γ : Fin n₀ × Fin 2 → Matrix Y R L⟦X⟧)
    (a : Fin n₀ × Fin 2 → Matrix Y Y L⟦X⟧) : Matrix ((R ⊕ Y) × Ax n₀) ((R ⊕ Y) × Ax n₀) (Polynomial L⟦X⟧) :=
  (fromBlocks 0 0 0 A).map Polynomial.C ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) (Polynomial L⟦X⟧)) +
    (Polynomial.X : Polynomial L⟦X⟧) • ∑ α, (fromBlocks 0 (β α) (γ α) (a α)).map Polynomial.C ⊗ₖ XopR α

theorem XopR_map {O : Type*} [CommRing O] (α : Fin n₀ × Fin 2) :
    (XopR α : Matrix (Ax n₀) (Ax n₀) O).map Polynomial.C = XopR α := by
  simp only [XopR]; split_ifs
  · exact Fuchs.PjM_map Polynomial.C α.1
  · exact Fuchs.QjM_map Polynomial.C α.1

theorem Lten_eq (A : Matrix Y Y L⟦X⟧) (β : Fin n₀ × Fin 2 → Matrix R Y L⟦X⟧) (γ : Fin n₀ × Fin 2 → Matrix Y R L⟦X⟧)
    (a : Fin n₀ × Fin 2 → Matrix Y Y L⟦X⟧) :
    Lten A β γ a = (Lbl (∑ α, β α ⊗ₖ XopR α) (∑ α, γ α ⊗ₖ XopR α) (A ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) L⟦X⟧))
      (∑ α, a α ⊗ₖ XopR α)).submatrix (Equiv.sumProdDistrib R Y (Ax n₀)) (Equiv.sumProdDistrib R Y (Ax n₀)) := by
  have hX : ∀ (α : Fin n₀ × Fin 2) (e e' : Ax n₀), (XopR α : Matrix (Ax n₀) (Ax n₀) (Polynomial L⟦X⟧)) e e' =
      Polynomial.C ((XopR α : Matrix (Ax n₀) (Ax n₀) L⟦X⟧) e e') := fun α e e' => by
    rw [← XopR_map]; rfl
  have h1 : ∀ (e e' : Ax n₀), (1 : Matrix (Ax n₀) (Ax n₀) (Polynomial L⟦X⟧)) e e' =
      Polynomial.C ((1 : Matrix (Ax n₀) (Ax n₀) L⟦X⟧) e e') := fun e e' => by
    simp only [Matrix.one_apply]; split_ifs <;> simp
  ext1 ⟨x, e⟩ ⟨y, e'⟩
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [Lten, Lbl, submatrix_apply, Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, Matrix.map_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, hX, h1,
      map_zero, zero_mul, Finset.sum_const_zero, smul_zero, add_zero, zero_add, map_sum, map_mul]

/-- **the count of `prop:w3-bounded`** -/
theorem coeff_tensor_dvd {bE bD w q : ℕ} (hb : bE < bD) (hw : w + 2 = Fintype.card Y)
    (hq : q = Fintype.card Y * 2 ^ n₀ + bD * 2 ^ n₀)
    (A : Matrix Y Y L⟦X⟧) (β : Fin n₀ × Fin 2 → Matrix R Y L⟦X⟧) (γ : Fin n₀ × Fin 2 → Matrix Y R L⟦X⟧)
    (a : Fin n₀ × Fin 2 → Matrix Y Y L⟦X⟧) (t : Fin n₀ × Fin 2 → Matrix Y R L⟦X⟧)
    (hA : (PowerSeries.X : L⟦X⟧) ^ w ∣ A.det) (ht : ∀ α, A * t α = γ α)
    (hanti : ∀ α α', β α * t α' = -(β α' * t α))
    (K : Fin n₀ → Matrix R R L⟦X⟧) (hK : ∀ j, β (j, 0) * t (j, 1) = (PowerSeries.X : L⟦X⟧) • K j)
    (hsym : ∀ j, (K j)ᵀ = K j)
    (hrk : ∀ e : Ax n₀, (sgnSum (fun j => (K j).map (constantCoeff (R := L))) e).rank ≤ bE)
    (h1 : bD = bE + 1 → ∀ (e : Ax n₀) (u v : R → L),
      sgnSum (fun j => (K j).map (constantCoeff (R := L))) e *ᵥ u = 0 →
      sgnSum (fun j => (K j).map (constantCoeff (R := L))) e *ᵥ v = 0 →
      u ⬝ᵥ (sgnSum (fun j => (K j).map (PowerSeries.coeff 1)) e *ᵥ v) = 0)
    (U W : Matrix ((R ⊕ Y) × Ax n₀) (Fin q) L⟦X⟧) :
    (PowerSeries.X : L⟦X⟧) ^ q ∣
      ((U.map Polynomial.C)ᵀ * Lten A β γ a * W.map Polynomial.C).det.coeff (2 * (bD * 2 ^ n₀)) := by
  haveI : CharZero L⟦X⟧ := charZero_of_injective_ringHom (PowerSeries.C_injective (R := L))
  set ν := 2 ^ n₀
  have hcard : Fintype.card (Ax n₀) = ν := by simp [ν, Fintype.card_fun]
  set ρ := Equiv.sumProdDistrib R Y (Ax n₀)
  set β' : Matrix (R × Ax n₀) (Y × Ax n₀) L⟦X⟧ := ∑ α, β α ⊗ₖ XopR α
  set γ' : Matrix (Y × Ax n₀) (R × Ax n₀) L⟦X⟧ := ∑ α, γ α ⊗ₖ XopR α
  set t' : Matrix (Y × Ax n₀) (R × Ax n₀) L⟦X⟧ := ∑ α, t α ⊗ₖ XopR α
  set A' : Matrix (Y × Ax n₀) (Y × Ax n₀) L⟦X⟧ := A ⊗ₖ (1 : Matrix (Ax n₀) (Ax n₀) L⟦X⟧)
  have hAt : A' * t' = γ' := by
    simp only [A', t', γ', Matrix.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← mul_kronecker_mul, ht, Matrix.one_mul]
  set Γ : Matrix (R × Ax n₀) (R × Ax n₀) L⟦X⟧ := blockDiagonal (sgnSum K)
  have hβt : β' * t' = (PowerSeries.X : L⟦X⟧) • Γ := by
    simp only [β', t', Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_comm]
    simp only [← mul_kronecker_mul]
    rw [sum_anti (fun α α' => β α * t α') hanti]
    simp only [hK, Matrix.smul_kronecker, ← Finset.smul_sum, sum_Dj]
    rfl
  -- the minors of `Γ`
  have hΓmap : ∀ (φ : L⟦X⟧ →ₗ[L] L), Γ.map φ = blockDiagonal (sgnSum fun j => (K j).map φ) := by
    intro φ
    ext ⟨i, e⟩ ⟨l, e'⟩
    simp only [Γ, Matrix.map_apply, blockDiagonal_apply]
    split_ifs with he
    · simp only [sgnSum, Matrix.sum_apply, Matrix.smul_apply, map_sum, Matrix.map_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · exact map_zero φ
  have hΓ0 : Γ.map (constantCoeff (R := L)) =
      blockDiagonal (sgnSum fun j => (K j).map (constantCoeff (R := L))) := by
    have := hΓmap (PowerSeries.coeff 0)
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using this
  have hminor : ∀ r c : Fin (bD * ν) → R × Ax n₀, (PowerSeries.X : L⟦X⟧) ^ (2 * ν) ∣ (Γ.submatrix r c).det := by
    intro r c
    set ε := Fintype.equivFin (R × Ax n₀)
    set Γf := Γ.submatrix ε.symm ε.symm
    have hsel : ∀ f : Fin (bD * ν) → R × Ax n₀, ∃ S : Matrix (Fin (Fintype.card (R × Ax n₀))) (Fin (bD * ν)) L,
        ∀ i k, S i k = if i = ε (f k) then 1 else 0 := fun f => ⟨Matrix.of fun i k => if i = ε (f k) then 1 else 0,
          fun _ _ => rfl⟩
    obtain ⟨Sr, hSr⟩ := hsel r
    obtain ⟨Sc, hSc⟩ := hsel c
    have e1 : (Sr.map (PowerSeries.C (R := L)))ᵀ * Γf * Sc.map (PowerSeries.C (R := L)) = Γ.submatrix r c := by
      ext1 i k
      simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, hSr, hSc, apply_ite (PowerSeries.C (R := L)),
        map_one, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, submatrix_apply, Γf, Equiv.symm_apply_apply]
    rw [← e1]
    refine minors_order_two_nu (ρ := bE * ν) (ν := ν) Γf ?_ ?_ Sr Sc ?_
    · simp only [Γf, transpose_submatrix]
      congr 1
      simp only [Γ, blockDiagonal_transpose]
      congr 1
      funext e
      simp only [sgnSum, transpose_sum, transpose_smul, hsym]
    · have : Γf.map (constantCoeff (R := L)) = (Γ.map (constantCoeff (R := L))).submatrix ε.symm ε.symm := rfl
      rw [this, rank_submatrix, hΓ0, ← hcard]
      exact rank_blockDiagonal_le _ hrk
    · rcases bD_cases (ν := ν) hb with h | ⟨h, h'⟩
      · exact Or.inl h
      · refine Or.inr ⟨h, fun u v hu hv => ?_⟩
        have hmv : ∀ (M : Ax n₀ → Matrix R R L) (z : Fin (Fintype.card (R × Ax n₀)) → L) (i : R) (e : Ax n₀),
            ((blockDiagonal M).submatrix ε.symm ε.symm *ᵥ z) (ε (i, e)) = (M e *ᵥ fun k => z (ε (k, e))) i := by
          intro M z i e
          simp only [mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
          rw [← Equiv.sum_comp ε, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Equiv.symm_apply_apply, blockDiagonal_apply, ite_mul, zero_mul]
          rw [Finset.sum_ite_eq]; simp
        have hc0 : Γf.map (constantCoeff (R := L)) =
            (blockDiagonal (sgnSum fun j => (K j).map (constantCoeff (R := L)))).submatrix ε.symm ε.symm := by
          rw [← hΓ0]; rfl
        have hc1 : Γf.map (PowerSeries.coeff 1) =
            (blockDiagonal (sgnSum fun j => (K j).map (PowerSeries.coeff 1))).submatrix ε.symm ε.symm := by
          rw [← hΓmap]; rfl
        rw [hc0] at hu hv
        rw [hc1]
        simp only [dotProduct]
        rw [← Equiv.sum_comp ε, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_eq_zero fun e _ => ?_
        have := h1 h' e (fun k => u (ε (k, e))) (fun k => v (ε (k, e))) (funext fun i => by
          rw [← hmv, hu]; rfl) (funext fun i => by rw [← hmv, hv]; rfl)
        rw [← this]
        simp only [dotProduct, hmv]
  -- assembly
  have hqY : q = Fintype.card (Y × Ax n₀) + bD * ν := by rw [Fintype.card_prod, hcard, hq]
  have hdetA : (PowerSeries.X : L⟦X⟧) ^ (w * ν) ∣ A'.det := by
    rw [det_kronecker, det_one, one_pow, mul_one, hcard, pow_mul]
    exact pow_dvd_pow_of_dvd hA _
  have key := coeff_minor_dvd hqY β' γ' A' (∑ α, a α ⊗ₖ XopR α) t' hAt hdetA
    (d₂ := (PowerSeries.X : L⟦X⟧) ^ (bD * ν) * (PowerSeries.X : L⟦X⟧) ^ (2 * ν)) (fun r c => by
      have : (β' * t').submatrix r c = (PowerSeries.X : L⟦X⟧) • Γ.submatrix r c := by rw [hβt]; rfl
      rw [this, det_smul, Fintype.card_fin]
      exact mul_dvd_mul_left _ (hminor r c)) (U.submatrix ρ.symm id) (W.submatrix ρ.symm id)
  have e2 : (((U.submatrix ρ.symm id).map Polynomial.C)ᵀ * Lbl β' γ' A' (∑ α, a α ⊗ₖ XopR α) *
      (W.submatrix ρ.symm id).map Polynomial.C) = (U.map Polynomial.C)ᵀ * Lten A β γ a * W.map Polynomial.C := by
    rw [Lten_eq]
    ext1 i k
    simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, submatrix_apply, id]
    rw [← Equiv.sum_comp ρ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Equiv.sum_comp ρ]
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [e2, ← pow_add, ← pow_add] at key
  have e3 : w * ν + (bD * ν + 2 * ν) = q := by rw [hq, ← hw]; ring
  rwa [e3] at key

end series

end QA
