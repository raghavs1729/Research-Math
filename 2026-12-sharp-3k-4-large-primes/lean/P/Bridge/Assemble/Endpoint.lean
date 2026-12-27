import P.Bridge.Assemble.Exch
import P.Bridge.Assemble.LowDensityHyps
import P.Bridge.HalfA

/-!
# The two named inputs of the first half’s ENDPOINT proof

halfa proves `EndpointStmt` (`HalfA.endpoint_proved`) from named inputs; two of them are not used elsewhere and are
proved here:
* `intThreeK_A : HalfA.IntThreeKStmt` (G Theorem 1.1, safe form) from the low-density `IntThreeKFour`;
* `exchangeGain_A : HalfA.ExchangeGainStmt` (EXCHANGE (1) for any three distinct sides) from `exchange_A`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Assemble

open LowDensity

/-- G Theorem 1.1 in the first half’s safe form, from the low-density `IntThreeKFour`. -/
theorem intThreeK_A (H3 : IntThreeKFour) : HalfA.IntThreeKStmt := by
  classical
  have key : ∀ A B : Finset ℤ, A.Nonempty → B.Nonempty → B.card ≤ A.card → ∀ r : ℤ,
      ((A + B).card : ℤ) = A.card + B.card + r → r ≤ (B.card : ℤ) - 4 →
      ∃ d : ℤ, 1 ≤ d ∧ ∃ a₀ b₀ : ℤ, (∀ x ∈ A, ∃ k, 0 ≤ k ∧ k ≤ A.card + r ∧ x = a₀ + d * k) ∧
        (∀ y ∈ B, ∃ k, 0 ≤ k ∧ k ≤ B.card + r ∧ y = b₀ + d * k) := by
    intro A B hA hB hle r hr hr4
    obtain ⟨g, a₀, b₀, -, nA, nB, -, hg, hnA, hnB, -, hAs, hBs, -⟩ :=
      H3 A B hA hB hle r hr (by split_ifs <;> omega)
    refine ⟨g, hg, a₀, b₀, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hAs hx)
      have := mem_range.1 hi
      exact ⟨i, by positivity, by omega, by ring⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hBs hy)
      have := mem_range.1 hi
      exact ⟨i, by positivity, by omega, by ring⟩
  intro A B hA hB r hr hr4
  rcases le_total B.card A.card with hle | hle
  · exact key A B hA hB hle r hr (by have := min_le_right (A.card : ℤ) B.card; omega)
  · obtain ⟨d, hd, b₀, a₀, hB', hA'⟩ := key B A hB hA hle r (by rw [add_comm B A]; linarith)
      (by have := min_le_left (A.card : ℤ) B.card; omega)
    exact ⟨d, hd, a₀, b₀, hA', hB'⟩

variable {p : ℕ} [Fact p.Prime]

/-- Any three distinct sides, in any order, form an extremal failure. -/
theorem extremal_sides {A B C : Finset (ZMod p)} (h : Extremal A B C) (i j k : Fin 3) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : Extremal (side A B C i) (side A B C j) (side A B C k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk <;>
    first
    | exact h
    | exact HalfA.extremal_swap23 h
    | exact HalfA.extremal_swap12 h
    | exact HalfA.extremal_rot h
    | exact HalfA.extremal_rot (HalfA.extremal_rot h)
    | exact HalfA.extremal_swap23 (HalfA.extremal_rot (HalfA.extremal_rot h))

/-- EXCHANGE (1) in the first half’s form, from `Prop211`. -/
theorem exchangeGain_A (P : ∀ (p : ℕ) [Fact p.Prime], Prop211 p) : HalfA.ExchangeGainStmt := by
  intro p _ A B C h i j k hij hik hjk S U V hS hSne hSn hU hV hav
  have hE := extremal_sides h i j k hij hik hjk
  have hr : trioR (side A B C i) (side A B C j) (side A B C k) = trioR A B C :=
    le_antisymm (hE.least _ _ _ h.bad) (h.least _ _ _ hE.bad)
  have := exchange_A (P p) hE (Finset.ssubset_iff_subset_ne.2 ⟨hS, hSne⟩) hSn hU hV hav
  rwa [hr] at this

end BridgePlan.Assemble
