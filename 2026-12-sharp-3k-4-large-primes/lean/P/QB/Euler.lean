import P.QB.AtOne
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# QB/Euler — Euler's identity on one list (Q39, reduced.md l.86–89)

For `f` involving only `w` and the variables of list `l`, `x`-homogeneous of degree `n`:
`Σ_{v ∈ l} x_v ∂_v f = n f` (mathlib's weighted Euler identity with weight `0` on `w`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the `x`-degree weight -/
def wx : ZX m₁ m₂ m₃ → ℕ := fun o => Option.elim o 0 fun _ => 1

lemma weight_wx (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    Finsupp.weight (wx (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) c = ∑ a : Idx m₁ m₂ m₃, c (some a) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp), Fintype.sum_option]
  simp [wx]

/-- **Euler on one list** -/
theorem euler_list (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : OnlyList l f) (n : ℕ)
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n) :
    ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), X (some v) * pderiv (some v) f =
      n • f := by
  classical
  have hw : f.IsWeightedHomogeneous wx n := by
    intro c hc
    rw [weight_wx]
    exact hn c (mem_support_iff.2 hc)
  have h := hw.sum_weight_X_mul_pderiv
  rw [Fintype.sum_option] at h
  simp only [wx, Option.elim, zero_smul, one_smul, zero_add] at h
  rw [← h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · rw [pderiv_eq_zero_of_notMem_vars, mul_zero]
    intro hmem
    obtain ⟨c, hc, hcv⟩ := (mem_vars_iff_mem_support _).1 hmem
    exact hv (hf c hc v (Finsupp.mem_support_iff.1 hcv))

end Circle.QB
