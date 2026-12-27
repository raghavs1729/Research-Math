import P.QA.MinorExact
import P.Fuchs.GenRank

/-!
# QA/LeftKer — the left kernel of `B` from the polynomial `det (Uᵀ B W)` (step K1 of `lem:w3-kappa`)

`LK_iff`: for `B` of rank `q`, a vector `Y` is a column of no `U` with `det (Uᵀ B W) ≠ 0` iff `Yᵀ B = 0`.
So the left kernel of a matrix of rank `q` is determined by the function `(U, W) ↦ det (Uᵀ B W)`.
-/

open Matrix Module

noncomputable section

namespace QA

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}

theorem LK_iff (B : Matrix ι ι F) (hB : B.rank = q) (Y : ι → F) :
    (∀ (U W : Matrix ι (Fin q) F) (j : Fin q), (fun i => U i j) = Y → (Uᵀ * B * W).det = 0) ↔ Bᵀ *ᵥ Y = 0 := by
  classical
  constructor
  · intro h
    by_contra hY
    set V := LinearMap.range (Bᵀ.mulVecLin)
    have hV : finrank F V = q := by
      rw [← hB, ← rank_transpose B, ← finrank_range_mulVecLin]
    let b : Basis (Fin q) F V := Module.finBasisOfFinrankEq F V hV
    set m : V := ⟨Bᵀ *ᵥ Y, Y, rfl⟩
    have hm : m ≠ 0 := fun h0 => hY (congrArg Subtype.val h0)
    obtain ⟨k, hk⟩ : ∃ k, b.repr m k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (b.repr.injective (by ext k; simp [hall k]))
    have hli : LinearIndependent F (Function.update (fun i => (b i : V)) k m) :=
      b.linearIndependent.update k m ⟨1, one_mem _, b.repr m, mem_nonZeroDivisors_of_ne_zero hk,
        by rw [one_smul]; exact (b.linearCombination_repr m).symm⟩
    -- columns of `U`
    have hpre : ∀ i, ∃ u : ι → F, Bᵀ *ᵥ u = (Function.update (fun i => (b i : V)) k m i : ι → F) :=
      fun i => (Function.update (fun i => (b i : V)) k m i).2
    choose u hu using hpre
    set U : Matrix ι (Fin q) F := fun a i => if i = k then Y a else u i a
    have hrows : ∀ i, (Uᵀ * B) i = (Function.update (fun i => (b i : V)) k m i : ι → F) := by
      intro i
      funext a
      have e : (Uᵀ * B) i a = (Bᵀ *ᵥ (fun a => U a i)) a := by
        simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
      rw [e]
      by_cases hi : i = k
      · subst hi; simp [U, m]
      · simp only [U, hi, if_false]; rw [hu i]
    have hli' : LinearIndependent F (Uᵀ * B) := by
      have := hli.map' V.subtype (Submodule.ker_subtype V)
      have e2 : (Uᵀ * B) = V.subtype ∘ Function.update (fun i => (b i : V)) k m := funext fun i => hrows i
      rw [e2]; exact this
    have hrk : q ≤ (Uᵀ * B).rank := by
      rw [rank_eq_finrank_span_row]
      show q ≤ finrank F (Submodule.span F (Set.range (Uᵀ * B)))
      rw [finrank_span_eq_card hli', Fintype.card_fin]
    obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero _ _ hrk
    have hr : Function.Injective r := by
      intro i j hij
      by_contra hne
      exact hrc (det_zero_of_row_eq hne (by funext l; simp [hij]))
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hr) k
    set U' : Matrix ι (Fin q) F := U.submatrix id r
    set W : Matrix ι (Fin q) F := fun a l => if a = c l then 1 else 0
    have e : U'ᵀ * B * W = (Uᵀ * B).submatrix r c := by
      ext i l
      rw [Matrix.mul_apply, Finset.sum_eq_single (c l) (fun a _ ha => by simp [W, ha]) (by simp)]
      simp [W, Matrix.mul_apply, U']
    refine hrc ?_
    rw [← e]
    exact h U' W j (by funext a; show U a (r j) = Y a; rw [hj]; simp [U])
  · intro hY U W j hj
    have e : (Uᵀ * B * W) j = 0 := by
      funext l
      have : (Uᵀ * B) j = Bᵀ *ᵥ Y := by
        funext a; rw [← hj]; simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
      have h0 : (Uᵀ * B) j = 0 := by rw [this, hY]
      rw [Matrix.mul_apply]
      simp only [h0, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    exact det_eq_zero_of_row_eq_zero j fun l => congrFun e l

end QA
