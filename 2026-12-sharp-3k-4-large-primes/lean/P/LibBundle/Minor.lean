import Mathlib

/-!
# LibBundle/Minor — maximal minors and column degrees

* `exists_minor_ne_zero`: an `n × p` matrix over a field with independent columns has a nonzero
  `p × p` minor (rows `σ`, `σ` injective).
* `coeff_det_colDeg`: for a square polynomial matrix with `natDegree (Z i j) ≤ c j`, the determinant has
  degree `≤ Σ c` and its coefficient at `Σ c` is the determinant of the coefficients at `c j`.
-/

open Polynomial Matrix

namespace LibBundle

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_minor_ne_zero {K : Type*} [Field K] {p : ℕ} (M : Matrix n (Fin p) K)
    (hM : ∀ l, M *ᵥ l = 0 → l = 0) :
    ∃ σ : Fin p → n, Function.Injective σ ∧ (M.submatrix σ id).det ≠ 0 := by
  classical
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun l hl => hM l hl
  have hrank : M.rank = p := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have htop : Submodule.span K (Set.range M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Matrix.finrank_span_range_row M
    rw [Matrix.row] at this
    rw [this, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K (fun v : n => M v)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hsp' : Submodule.span K (Set.range ((fun v : n => M v) ∘ a)) = ⊤ := by
    rw [hsp]; exact htop
  let bas := Module.Basis.mk hli (by rw [hsp'])
  have hcard : Fintype.card κ = p := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin p ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hli2 : LinearIndependent K (M.submatrix (a ∘ e) id).row := by
    have : (M.submatrix (a ∘ e) id).row = ((fun v : n => M v) ∘ a) ∘ e := by
      funext i j; rfl
    rw [this]
    exact hli.comp e e.injective
  have hu := (Matrix.linearIndependent_row_iff_isUnit).mp hli2
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero

variable {k : Type*} [CommRing k]

theorem coeff_prod_colDeg {ι : Type*} (s : Finset ι) (f : ι → k[X]) (c : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ c i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, c i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, c i) = ∏ i ∈ s, (f i).coeff (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hA := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨natDegree_mul_le_of_le hA ih'.1, ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hA ih'.1, ih'.2]

theorem coeff_det_colDeg {p : ℕ} (Z : Matrix (Fin p) (Fin p) k[X]) (c : Fin p → ℕ)
    (h : ∀ i j, (Z i j).natDegree ≤ c j) :
    Z.det.natDegree ≤ ∑ j, c j ∧
      Z.det.coeff (∑ j, c j) = (Matrix.of fun i j => (Z i j).coeff (c j)).det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin p),
      (∏ i, Z (σ i) i).natDegree ≤ ∑ j, c j ∧
        (∏ i, Z (σ i) i).coeff (∑ j, c j) = ∏ i, (Z (σ i) i).coeff (c i) :=
    fun σ => coeff_prod_colDeg _ _ _ fun i _ => h _ _
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    rw [Units.smul_def]
    refine (natDegree_smul_le _ _).trans (hterm σ).1
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, Polynomial.coeff_smul, (hterm σ).2]
    rfl

end LibBundle
