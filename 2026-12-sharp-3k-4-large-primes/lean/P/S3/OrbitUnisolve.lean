import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# S3/OrbitUnisolve — B3.11, linear algebra for the count of global sections

Source: w2-a6.tex, Proposition `lem:w2-posfields`, "Global sections": "they hold identically if they hold at
`n_{d+c}` suitably generic points `p` (choose the points successively so that each new point is not a zero of a
remaining nonzero polynomial of the relevant space)."

* `unisolvent`: for finitely many finite-dimensional spaces `V_i` of polynomials over `ℂ`, each of dimension `≤ M`, and
  a nonzero polynomial `g`, there are at most `M` points, none a zero of `g`, such that an element of any `V_i` vanishing
  at all of them is zero (successive choice of non-roots of `g ∏ f_i`).
* `finrank_le_iInf_comap`: `dim V ≤ dim ⋂_j f_j⁻¹(U_j) + Σ_j codim U_j` (rank–nullity for `V → Π_j W_j/U_j`).
-/

open Module Finset

noncomputable section

namespace S3.Orb

/-! ## unisolvent point sets -/

section Unisolve

variable {σ : Type*} [Fintype σ] {ι : Type*} [Fintype ι]

/-- the elements of `V` vanishing at the points of `P` -/
def vanishAt (V : Submodule ℂ (MvPolynomial σ ℂ)) (P : Finset (σ → ℂ)) : Submodule ℂ (MvPolynomial σ ℂ) :=
  V ⊓ ⨅ p ∈ P, LinearMap.ker (MvPolynomial.aeval p : MvPolynomial σ ℂ →ₐ[ℂ] ℂ).toLinearMap

theorem mem_vanishAt {V : Submodule ℂ (MvPolynomial σ ℂ)} {P : Finset (σ → ℂ)} {f : MvPolynomial σ ℂ} :
    f ∈ vanishAt V P ↔ f ∈ V ∧ ∀ p ∈ P, MvPolynomial.eval p f = 0 := by
  simp only [vanishAt, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  rfl

theorem exists_nonroot {g : MvPolynomial σ ℂ} (hg : g ≠ 0) : ∃ q : σ → ℂ, MvPolynomial.eval q g ≠ 0 := by
  by_contra h
  push_neg at h
  exact hg (MvPolynomial.funext fun q => by rw [h q, map_zero])

/-- **unisolvent points** avoiding the zeros of `g` -/
theorem unisolvent (V : ι → Submodule ℂ (MvPolynomial σ ℂ)) [∀ i, FiniteDimensional ℂ (V i)]
    {g : MvPolynomial σ ℂ} (hg : g ≠ 0) (M : ℕ) (hM : ∀ i, finrank ℂ (V i) ≤ M) :
    ∃ P : Finset (σ → ℂ), P.card ≤ M ∧ (∀ p ∈ P, MvPolynomial.eval p g ≠ 0) ∧
      ∀ i, ∀ f ∈ V i, (∀ p ∈ P, MvPolynomial.eval p f = 0) → f = 0 := by
  classical
  have hfd : ∀ i P, FiniteDimensional ℂ (vanishAt (V i) P) := fun i P =>
    Submodule.finiteDimensional_of_le inf_le_left
  -- invariant after `n` steps
  have step : ∀ n : ℕ, ∃ P : Finset (σ → ℂ), P.card ≤ n ∧ (∀ p ∈ P, MvPolynomial.eval p g ≠ 0) ∧
      ∀ i, vanishAt (V i) P = ⊥ ∨ finrank ℂ (vanishAt (V i) P) + n ≤ M := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, by simp, by simp, fun i => Or.inr ?_⟩
      have : vanishAt (V i) ∅ = V i := by simp [vanishAt]
      rw [this]; simpa using hM i
    | succ n ih =>
      obtain ⟨P, hPc, hPg, hP⟩ := ih
      -- a nonzero element in each nonzero kernel
      have hpick : ∀ i, ∃ f : MvPolynomial σ ℂ, f ∈ vanishAt (V i) P ∧ (vanishAt (V i) P ≠ ⊥ → f ≠ 0) := by
        intro i
        by_cases h : vanishAt (V i) P = ⊥
        · exact ⟨0, Submodule.zero_mem _, fun h' => absurd h h'⟩
        · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
          exact ⟨f, hf, fun _ => hf0⟩
      choose f hfmem hf0 using hpick
      set S := univ.filter fun i => vanishAt (V i) P ≠ ⊥
      have hprod : g * ∏ i ∈ S, f i ≠ 0 :=
        mul_ne_zero hg (prod_ne_zero_iff.2 fun i hi => hf0 i (mem_filter.1 hi).2)
      obtain ⟨q, hq⟩ := exists_nonroot hprod
      rw [map_mul, map_prod] at hq
      have hqg : MvPolynomial.eval q g ≠ 0 := left_ne_zero_of_mul hq
      have hqf : ∀ i ∈ S, MvPolynomial.eval q (f i) ≠ 0 := fun i hi =>
        (prod_ne_zero_iff.1 (right_ne_zero_of_mul hq)) i hi
      refine ⟨insert q P, (card_insert_le _ _).trans (by omega), ?_, fun i => ?_⟩
      · intro p hp
        rcases mem_insert.1 hp with rfl | hp
        · exact hqg
        · exact hPg p hp
      · have hle : vanishAt (V i) (insert q P) ≤ vanishAt (V i) P := by
          intro x hx
          rw [mem_vanishAt] at hx ⊢
          exact ⟨hx.1, fun p hp => hx.2 p (mem_insert_of_mem hp)⟩
        rcases hP i with h | h
        · exact Or.inl (le_bot_iff.1 (h ▸ hle))
        · by_cases hb : vanishAt (V i) P = ⊥
          · exact Or.inl (le_bot_iff.1 (hb ▸ hle))
          · right
            have hiS : i ∈ S := mem_filter.2 ⟨mem_univ _, hb⟩
            have hlt : vanishAt (V i) (insert q P) < vanishAt (V i) P := by
              refine lt_of_le_of_ne hle fun heq => ?_
              have hfi := hfmem i
              rw [← heq, mem_vanishAt] at hfi
              exact hqf i hiS (hfi.2 q (mem_insert_self _ _))
            have := Submodule.finrank_lt_finrank_of_lt hlt
            omega
  obtain ⟨P, hPc, hPg, hP⟩ := step M
  refine ⟨P, hPc, hPg, fun i x hx hxP => ?_⟩
  have hmem : x ∈ vanishAt (V i) P := mem_vanishAt.2 ⟨hx, hxP⟩
  rcases hP i with h | h
  · rw [h] at hmem; exact (Submodule.mem_bot ℂ).1 hmem
  · have h0 : finrank ℂ (vanishAt (V i) P) = 0 := by omega
    have := Submodule.finrank_eq_zero.1 h0
    rw [this] at hmem; exact (Submodule.mem_bot ℂ).1 hmem

end Unisolve

/-! ## codimension of preimages -/

/-- `dim V ≤ dim ⋂_j f_j⁻¹(U_j) + Σ_j (dim W_j − dim U_j)` -/
theorem finrank_le_iInf_comap {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : Type*} [Fintype J] (W : J → Type*) [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, FiniteDimensional ℂ (W j)] (f : ∀ j, V →ₗ[ℂ] W j) (U : ∀ j, Submodule ℂ (W j)) :
    finrank ℂ V ≤ finrank ℂ (⨅ j, (U j).comap (f j) : Submodule ℂ V) +
      ∑ j, (finrank ℂ (W j) - finrank ℂ (U j)) := by
  classical
  let Φ : V →ₗ[ℂ] (∀ j, W j ⧸ U j) := LinearMap.pi fun j => (U j).mkQ.comp (f j)
  have hker : LinearMap.ker Φ = ⨅ j, (U j).comap (f j) := by
    ext v
    simp only [Φ, LinearMap.mem_ker, Submodule.mem_iInf, Submodule.mem_comap]
    constructor
    · intro h j
      have := congrFun h j
      simpa [Submodule.Quotient.mk_eq_zero] using this
    · intro h
      funext j
      simpa [Submodule.Quotient.mk_eq_zero] using h j
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 : finrank ℂ (LinearMap.range Φ) ≤ ∑ j, finrank ℂ (W j ⧸ U j) := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype]
  have h3 : ∀ j, finrank ℂ (W j ⧸ U j) = finrank ℂ (W j) - finrank ℂ (U j) := fun j => by
    have := Submodule.finrank_quotient_add_finrank (U j)
    omega
  rw [hker] at h1
  simp only [h3] at h2
  omega

end S3.Orb
