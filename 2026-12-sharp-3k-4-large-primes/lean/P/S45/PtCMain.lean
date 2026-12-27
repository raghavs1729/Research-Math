import P.S45.PtCLine
import P.S45.PtCJoint

/-!
# S45/PtCMain — `PtConst` from the block structure along the lines `x + εg`

`ptConst_of_blocks`: for a finite family `Kt t q` (`q ∈ V` open) with holomorphic spanning sections and constant
dimension, suppose that for every `p ∈ V` and `g ∈ K_{s₀}(p)` there are finitely many subspaces `W χ ⊇ K_{s₀}(p)`
(the weight blocks at the chart point of `p`) such that at every point `q_ε = p + εg`, `ε` small, there is a block
structure (`BlockData`) with `K = K_{s₀}(p)`, the pointwise kernel `H_ε` of constant dimension `h < dim K`, and the
`Kt t q_ε` are the joint spaces of pairwise distinct functionals whose dimensions add up to
`dim D − h` above `H_ε`. Then `PtConst V (Kt s₀) (Kt t)` for every `t`.

This is `lem:w2-leaves`, "Nearby points of `K_y`", without the chart: the chart enters only through `BlockData`.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **`PtConst` from the block structure along the lines** -/
theorem ptConst_of_blocks {τ : Type*} [Fintype τ] {V : Set (ZX m₁ m₂ m₃ → ℂ)} (hV : IsOpen V)
    (Kt : τ → (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (s₀ : τ)
    (hsec : ∀ t, ∃ (r : ℕ) (β : Fin r → (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ),
      (∀ j a, DifferentiableOn ℂ (fun q => β j q a) V) ∧
      ∀ q ∈ V, Kt t q = Submodule.span ℂ (Set.range fun j => β j q))
    (hrank : ∀ t, ∀ q ∈ V, ∀ q' ∈ V, finrank ℂ (Kt t q) = finrank ℂ (Kt t q'))
    (hblk : ∀ p ∈ V, ∀ g ∈ Kt s₀ p, ∃ δ > 0, ∃ (X : Type) (_ : Fintype X)
      (W : X → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (h : ℕ), h < finrank ℂ (Kt s₀ p) ∧
      ∀ ε : ℂ, ‖ε‖ < δ → ∃ (H : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (ι : Type)
        (B : ι → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (β : ι → ℂ) (lam : X → ι → ℂ) (N : ℕ) (μ : τ → ι → ℂ),
        BlockData H (Kt s₀ p) B β W lam ∧ finrank ℂ H = h ∧ 1 ≤ N ∧
        (∀ t t', (∀ i, μ t i = μ t' i) → t = t') ∧
        (∀ t, Kt t (p + ε • xdir g) = jointAt H B N (μ t)) ∧
        ∑ t, finrank ℂ (Kt t (p + ε • xdir g)) + h =
          finrank ℂ (Idx m₁ m₂ m₃ → ℂ) + Fintype.card τ * h) :
    ∀ t, PtConst V (Kt s₀) (Kt t) := by
  refine ptConst_of_fibre hV Kt s₀ hsec hrank fun p hp g hg => ?_
  obtain ⟨δ, hδ, X, _, W, h, hh, hε⟩ := hblk p hp g hg
  refine ⟨δ, hδ, Set.range fun S : Set X => Kt s₀ p ⊔ ⨆ χ ∈ S, W χ, Set.finite_range _, h, hh, ?_⟩
  have key : ∀ ε : ℂ, ‖ε‖ < δ →
      (∃ t, Kt s₀ p ≤ Kt t (p + ε • xdir g)) ∧
      (∀ t t', Kt s₀ p ≤ Kt t (p + ε • xdir g) → Kt s₀ p ≤ Kt t' (p + ε • xdir g) → t = t') ∧
      (∀ t, Kt s₀ p ≤ Kt t (p + ε • xdir g) ∨ finrank ℂ ↥(Kt t (p + ε • xdir g) ⊓ Kt s₀ p) = h) ∧
      ∀ t, Kt t (p + ε • xdir g) ⊔ Kt s₀ p ∈ Set.range fun S : Set X => Kt s₀ p ⊔ ⨆ χ ∈ S, W χ := by
    intro ε hεδ
    obtain ⟨H, ι, B, β, lam, N, μ, BD, hH, hN, hμ, hKt, hsum⟩ := hε ε hεδ
    have hsum' : ∑ t, finrank ℂ (jointAt H B N (μ t)) + finrank ℂ H =
        finrank ℂ (Idx m₁ m₂ m₃ → ℂ) + Fintype.card τ * finrank ℂ H := by
      rw [hH, ← hsum]
      congr 1
      exact Finset.sum_congr rfl fun t _ => by rw [hKt t]
    obtain ⟨h1, h2, h3, h4⟩ := BD.types hN μ hμ (by rw [hH]; exact hh) hsum'
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := h1
      exact ⟨t, by rw [hKt t]; exact ht⟩
    · intro t t' ht ht'
      rw [hKt t] at ht; rw [hKt t'] at ht'
      exact h2 t t' ht ht'
    · intro t
      rw [hKt t, ← hH]; exact h3 t
    · intro t
      rw [hKt t]; exact ⟨_, (h4 t).symm⟩
  exact ⟨fun ε hε t => (key ε hε).2.2.2 t, fun ε hε t => (key ε hε).2.2.1 t, fun ε hε => (key ε hε).1,
    fun ε hε => (key ε hε).2.1⟩

end S45

end Circle
