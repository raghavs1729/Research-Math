import Mathlib

/-!
# QD/QD2Minor — Plücker coordinates as minors, and Cramer's rule for a span

For rows `B j` (`j < ρ`) indexed by `I`, `minorAt B κ` is the minor at the columns `κ : Fin ρ → I`.

* `cramer_identity`: for `Y = Σ_j α_j B_j`, `minorAt B κ · Y_k = Σ_i Y_{κ i} · minorAt B (κ[i ↦ k])` — the identity
  `P_I Y = Σ_{i∈I} ± Y_i Z_{I∖i}` of the step "Divisibility" of `lem:w3-norm` (`w3-norm.tex` l.125–127: "by Cramer's
  rule `Y` is a combination of them with coefficients regular at `ϖ`").
* `minorAt_update_eq_sum`: the vector `k ↦ minorAt B (κ[i ↦ k])` is a combination of the rows (so it lies in their
  span: it is a contraction of the Plücker vector).
* `exists_minorAt_ne_zero`: independent rows over a field have a nonzero minor.
-/

open Matrix

noncomputable section

namespace Circle.QD2

section Cramer

variable {S : Type*} [CommRing S] {ρ : ℕ} {I : Type*}

/-- the minor of the rows `B` at the columns `κ` -/
def minorAt (B : Fin ρ → I → S) (κ : Fin ρ → I) : S := (Matrix.of fun j i => B j (κ i)).det

theorem minorAt_update (B : Fin ρ → I → S) (κ : Fin ρ → I) (i : Fin ρ) (k : I) :
    minorAt B (Function.update κ i k) =
      Matrix.cramer (Matrix.of fun j i => B j (κ i)) (fun j => B j k) i := by
  rw [Matrix.cramer_apply, minorAt]
  congr 1
  ext j i'
  simp only [Matrix.of_apply, Matrix.updateCol_apply, Function.update_apply]
  split_ifs <;> rfl

theorem minorAt_update_eq_sum (B : Fin ρ → I → S) (κ : Fin ρ → I) (i : Fin ρ) (k : I) :
    minorAt B (Function.update κ i k) =
      ∑ j, Matrix.adjugate (Matrix.of fun j i => B j (κ i)) i j * B j k := by
  rw [minorAt_update, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- **Cramer's rule for a vector of the span** -/
theorem cramer_identity (B : Fin ρ → I → S) (α : Fin ρ → S) (κ : Fin ρ → I) (k : I) :
    minorAt B κ * (∑ j, α j * B j k) =
      ∑ i, (∑ j, α j * B j (κ i)) * minorAt B (Function.update κ i k) := by
  set M : Matrix (Fin ρ) (Fin ρ) S := Matrix.of fun j i => B j (κ i)
  simp_rw [minorAt_update]
  have h := Matrix.mulVec_cramer M (fun j => B j k)
  have h' : ∀ j, (M *ᵥ Matrix.cramer M fun j => B j k) j = minorAt B κ * B j k := by
    intro j; rw [h]; rfl
  calc minorAt B κ * ∑ j, α j * B j k = ∑ j, α j * (M *ᵥ Matrix.cramer M fun j => B j k) j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [h']; ring
    _ = _ := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [M, Matrix.of_apply]; ring

theorem minorAt_map {S' : Type*} [CommRing S'] (f : S →+* S') (B : Fin ρ → I → S) (κ : Fin ρ → I) :
    f (minorAt B κ) = minorAt (fun j i => f (B j i)) κ := by
  rw [minorAt, minorAt, RingHom.map_det]
  rfl

end Cramer

section Field

variable {K : Type*} [Field K] {ρ : ℕ} {I : Type*} [Fintype I]

/-- **independent rows have a nonzero maximal minor** -/
theorem exists_minorAt_ne_zero (B : Fin ρ → I → K) (hB : LinearIndependent K B) :
    ∃ κ : Fin ρ → I, minorAt B κ ≠ 0 := by
  classical
  set M : Matrix (Fin ρ) I K := Matrix.of B
  have hrow : LinearIndependent K M.row := hB
  have hrk : M.rank = ρ := by rw [hrow.rank_matrix, Fintype.card_fin]
  have hcol : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_col, hrk, Module.finrank_fin_fun]
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' K M.col
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = ρ := by
    have h1 := linearIndependent_iff_card_eq_finrank_span.1 hli
    rw [h1, Set.finrank, hspan, hcol, finrank_top, Module.finrank_fin_fun]
  obtain ⟨e⟩ : Nonempty (κ' ≃ Fin ρ) := ⟨Fintype.equivFinOfCardEq hcard⟩
  refine ⟨a ∘ e.symm, ?_⟩
  have hli' : LinearIndependent K (Matrix.of fun j i => B j ((a ∘ e.symm) i)).col := by
    have : (Matrix.of fun j i => B j ((a ∘ e.symm) i)).col = M.col ∘ a ∘ e.symm := by
      ext i j; rfl
    rw [this]
    exact hli.comp _ e.symm.injective
  have hu := Matrix.linearIndependent_col_iff_isUnit.1 hli'
  rw [minorAt]
  exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero

end Field

end Circle.QD2
