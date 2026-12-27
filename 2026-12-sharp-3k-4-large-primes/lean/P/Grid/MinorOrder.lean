import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Div

/-!
# Grid/MinorOrder — orders of minors at a point of low rank (the algebra behind (O1), (O2))

w1-second.tex, "Orders at the roots of unity" (O1): if a polynomial matrix `M(T)` has rank `≤ ρ` at
`T = ξ`, every minor of order `q` of `M(T)` vanishes at `ξ` to order `≥ q − ρ`. Proof: write
`M = M(ξ) + (T − ξ) M₁` and expand the determinant multilinearly in the rows; a term with more than
`ρ` rows of `M(ξ)` has dependent rows and vanishes, every other term has at least `q − ρ` rows divisible
by `T − ξ`.

* `pow_dvd_det`: over an integral domain `R`, with the hypothesis "any more than `ρ` rows of `M(ξ)` are
  dependent";
* `pow_dvd_det_of_rank`, `pow_dvd_minor_of_rank`: over a field, with `rank M(ξ) ≤ ρ`, for the whole
  determinant and for every minor `det M_{IJ}` of order `q`.

This is the identity-(5) input "(O1): every order-`q` minor vanishes at `ξ` to order `≥ q − 2ν`" once
the rank bound `rank ≤ 2ν` at the root is known; it is stated for any matrix, so that it applies to
whatever form outline gives to the grid matrix `𝓛(T, δ)` (with `R = ℂ[δ]` for the
`δ`-coefficients: divisibility in `ℂ[δ][T]` by `(T − ξ)^k` passes to every `δ`-coefficient).
-/

open Polynomial Matrix

namespace Circle.Grid

section MinorOrder

variable {R : Type*} [CommRing R] [IsDomain R] {n : Type*} [Fintype n] [DecidableEq n]

/-- a determinant vanishes if the rows in `s` are the images of dependent rows -/
theorem det_piecewise_eq_zero (M₀ : Matrix n n R) (B : Matrix n n R[X]) (s : Finset n)
    (hdep : ¬ LinearIndependent R (fun i : s => M₀ i)) :
    detRowAlternating (s.piecewise (fun i j => C (M₀ i j)) B : n → n → R[X]) = 0 := by
  classical
  change Matrix.det (Matrix.of (s.piecewise (fun i j => C (M₀ i j)) B)) = 0
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  set w : n → R[X] := fun i => if h : i ∈ s then C (g ⟨i, h⟩) else 0
  have hw : w ≠ 0 := by
    intro h
    have := congrFun h i₀.1
    simp only [w, dif_pos i₀.2, Pi.zero_apply, C_eq_zero] at this
    exact hi₀ this
  refine (exists_vecMul_eq_zero_iff (M := Matrix.of (s.piecewise (fun i j => C (M₀ i j)) B))).1
    ⟨w, hw, ?_⟩
  funext j
  simp only [vecMul, dotProduct, Pi.zero_apply]
  have h1 : ∀ i, w i * Matrix.of (s.piecewise (fun i j => C (M₀ i j)) B) i j =
      if h : i ∈ s then C (g ⟨i, h⟩ * M₀ i j) else 0 := by
    intro i
    by_cases h : i ∈ s
    · simp [w, h, Finset.piecewise]
    · simp [w, h]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_dite, Finset.sum_const_zero, add_zero]
  have h2 := congrFun hg j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
  rw [← map_zero C, ← h2, map_sum]
  refine (Finset.sum_bij (fun i _ => ⟨i.1, (Finset.mem_filter.1 i.2).2⟩) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Subtype.ext (Subtype.mk.inj h)) (fun b _ => ⟨⟨b.1, Finset.mem_filter.2
      ⟨Finset.mem_univ _, b.2⟩⟩, Finset.mem_attach _ _, rfl⟩) (fun i _ => rfl))

/-- **orders of determinants at a point of low rank**, over an integral domain -/
theorem pow_dvd_det (M : Matrix n n R[X]) (ξ : R) (ρ : ℕ)
    (hdep : ∀ s : Finset n, ρ < s.card → ¬ LinearIndependent R (fun i : s => M.map (eval ξ) i)) :
    (X - C ξ) ^ (Fintype.card n - ρ) ∣ M.det := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : R[X], c = X - C ξ := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : n → n → R[X], M₁ = fun i j => M i j /ₘ c := ⟨_, rfl⟩
  have hM : (M : n → n → R[X]) = (fun i j => C (M.map (eval ξ) i j)) + fun i => c • M₁ i := by
    funext i j
    have := modByMonic_add_div (M i j) (X - C ξ)
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_apply, hM₁, hc]
    exact this.symm
  have hdet : M.det = detRowAlternating (M : n → n → R[X]) := rfl
  rw [← hc, hdet, hM, AlternatingMap.map_add_univ]
  refine Finset.dvd_sum fun s _ => ?_
  by_cases hs : ρ < s.card
  · have h0 := det_piecewise_eq_zero (M.map (eval ξ)) (fun i => c • M₁ i) s (hdep s hs)
    rw [h0]
    exact dvd_zero _
  push Not at hs
  have hpw : s.piecewise (fun i j => C (M.map (eval ξ) i j)) (fun i => c • M₁ i) =
      sᶜ.piecewise (fun i => c • (sᶜ.piecewise M₁ fun i j => C (M.map (eval ξ) i j)) i)
        (sᶜ.piecewise M₁ fun i j => C (M.map (eval ξ) i j)) := by
    funext i
    by_cases h : i ∈ s
    · have h' : i ∉ sᶜ := by simpa using h
      simp only [Finset.piecewise, h, h', if_true, if_false]
    · have h' : i ∈ sᶜ := by simpa using h
      simp only [Finset.piecewise, h, h', if_true, if_false]
  have hps := (detRowAlternating (n := n) (R := R[X])).toMultilinearMap.map_piecewise_smul
    (fun _ => c) (sᶜ.piecewise M₁ fun i j => C (M.map (eval ξ) i j)) sᶜ
  simp only [RingHom.id_apply, Finset.prod_const,
    Finset.card_compl, smul_eq_mul] at hps
  rw [hpw]
  exact (Dvd.dvd.mul_right (pow_dvd_pow c (by omega)) _).trans (dvd_of_eq hps.symm)

end MinorOrder

section Field

variable {K : Type*} [Field K]

theorem dep_of_rank {n : Type*} {m : Type*} [Fintype m] (N : Matrix n m K) (ρ : ℕ) (hN : N.rank ≤ ρ)
    (s : Finset n) (hs : ρ < s.card) : ¬ LinearIndependent K (fun i : s => N i) := by
  intro hli
  have h1 : (N.submatrix (fun i : s => i.1) id).rank = Fintype.card s :=
    LinearIndependent.rank_matrix hli
  have h2 := rank_submatrix_le N (fun i : s => i.1) id
  rw [h1, Fintype.card_coe] at h2
  omega

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **orders of determinants at a point of rank `≤ ρ`** -/
theorem pow_dvd_det_of_rank (M : Matrix n n K[X]) (ξ : K) (ρ : ℕ) (h : (M.map (eval ξ)).rank ≤ ρ) :
    (X - C ξ) ^ (Fintype.card n - ρ) ∣ M.det :=
  pow_dvd_det M ξ ρ fun s hs => dep_of_rank _ ρ h s hs

/-- **orders of minors at a point of rank `≤ ρ`**: every minor of order `q` vanishes to order
`≥ q − ρ` (w1-second.tex (O1)) -/
theorem pow_dvd_minor_of_rank {m : Type*} [Fintype m] (M : Matrix n m K[X]) (ξ : K) (ρ : ℕ)
    (h : (M.map (eval ξ)).rank ≤ ρ) {q : ℕ} (I : Fin q → n) (J : Fin q → m) :
    (X - C ξ) ^ (q - ρ) ∣ (M.submatrix I J).det := by
  have := pow_dvd_det_of_rank (M.submatrix I J) ξ ρ
    ((rank_submatrix_le (M.map (eval ξ)) I J).trans h)
  simpa using this

end Field

end Circle.Grid
