import Mathlib

/-!
# QD/CPSubfield — a linear system with coefficients in a subfield: the solutions over the big field are combinations
of solutions over the subfield

Used for `w3-norm.tex` l.216 ("`L_i ∩ ker n_i` has a basis rational in `(w,x)`"): the equations of `L_i ∩ ker n_i` have
coefficients in `ℂ(w, x) ⊆ K̄`.

* `mem_span_of_subfield_system`: `f : K₀ → Ω` a field map, `A : ρ → ι → K₀`; every `y : ι → Ω` with
  `Σ_a f(A r a) y_a = 0` for all `r` lies in the `Ω`-span of `{f ∘ v : v ∈ K₀^ι, Σ_a A r a v_a = 0 ∀ r}`.
-/

noncomputable section

namespace Circle.CP

variable {K₀ Ω : Type*} [Field K₀] [Field Ω] {ι ρ : Type*} [Fintype ι]

/-- **solutions over `Ω` of a `K₀`-linear system are `Ω`-combinations of solutions over `K₀`** -/
theorem mem_span_of_subfield_system (f : K₀ →+* Ω) (A : ρ → ι → K₀) (y : ι → Ω)
    (hy : ∀ r, ∑ a, f (A r a) * y a = 0) :
    y ∈ Submodule.span Ω {u : ι → Ω | ∃ v : ι → K₀, (∀ r, ∑ a, A r a * v a = 0) ∧ u = fun a => f (v a)} := by
  classical
  let _ : Algebra K₀ Ω := f.toAlgebra
  have hsm : ∀ (c : K₀) (x : Ω), c • x = f c * x := fun c x => rfl
  let b := Module.Basis.ofVectorSpace K₀ Ω
  -- the coordinates of `y` are solutions over `K₀`
  have hc : ∀ s, ∀ r, ∑ a, A r a * b.repr (y a) s = 0 := by
    intro s r
    have h1 : b.repr (∑ a, A r a • y a) s = 0 := by
      have : ∑ a, A r a • y a = 0 := by simpa only [hsm] using hy r
      rw [this, map_zero]; rfl
    rw [map_sum, Finsupp.finsetSum_apply] at h1
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using h1
  -- `y = Σ_s b_s • f(c_s)` over a finite set of `s`
  let S : Finset _ := Finset.univ.biUnion fun a => (b.repr (y a)).support
  have hyS : y = ∑ s ∈ S, b s • (fun a => f (b.repr (y a) s)) := by
    funext a
    rw [Finset.sum_apply]
    have h2 : y a = ∑ s ∈ S, b.repr (y a) s • b s := by
      conv_lhs => rw [← b.linearCombination_repr (y a)]
      rw [Finsupp.linearCombination_apply]
      refine Finsupp.sum_of_support_subset _ ?_ _ fun s _ => zero_smul _ _
      exact Finset.subset_biUnion_of_mem (fun a => (b.repr (y a)).support) (Finset.mem_univ a)
    conv_lhs => rw [h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.smul_apply, hsm, smul_eq_mul, mul_comm]
  rw [hyS]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨fun a => b.repr (y a) s, hc s, rfl⟩

end Circle.CP
