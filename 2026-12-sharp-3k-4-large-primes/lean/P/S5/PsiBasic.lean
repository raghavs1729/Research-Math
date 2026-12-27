import P.Circle.B2Statements
import Mathlib.Algebra.CharP.Algebra

/-!
# S5/PsiBasic — `ω = ι_x τ_z` is alternating and kills `x`; hence `p = |D| − 2r ≥ 1`

graphroots.md l.18–22: "Let `2r` be the generic rank of `ω(z,x) = ι_x τ_z` and `p` its generic nullity.
In particular `p ≥ 1`." The reason: `ω(x)·x = Σ_{u,w} x_u x_w τ(u,·,w) = 0` since `τ` is alternating.
This is the second conjunct of `psi_window` (B5.6).
-/

open Matrix

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ} {F : Type*} [Field F]

theorem altExtend_swap12 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u v w : Idx m₁ m₂ m₃) :
    altExtend g u v w = -altExtend g v u w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend]

theorem altExtend_swap13 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u v w : Idx m₁ m₂ m₃) :
    altExtend g u v w = -altExtend g w v u := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend]

theorem altExtend_swap23 (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u v w : Idx m₁ m₂ m₃) :
    altExtend g u v w = -altExtend g u w v := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend]

/-- `ι_x τ` is an alternating matrix -/
theorem contract_altExtend_alt (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (x : Idx m₁ m₂ m₃ → F) :
    (∀ v, contract (altExtend g) x v v = 0) ∧
      ∀ v w, contract (altExtend g) x w v = -contract (altExtend g) x v w := by
  refine ⟨fun v => ?_, fun v w => ?_⟩
  · simp only [contract]
    refine Finset.sum_eq_zero fun u _ => ?_
    have : altExtend g u v v = 0 := by
      rcases u with i | j | k <;> rcases v with i' | j' | k' <;> simp [altExtend]
    rw [this, mul_zero]
  · simp only [contract, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [altExtend_swap23 g u w v]; ring

/-- `ι_x τ` kills `x` -/
theorem contract_altExtend_mulVec_self [CharZero F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (x : Idx m₁ m₂ m₃ → F) : contract (altExtend g) x *ᵥ x = 0 := by
  have key : ∀ G : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F, (∀ a b, G a b = -G b a) →
      ∑ a, ∑ b, G a b = 0 := by
    intro G hG
    have h : ∑ a, ∑ b, G a b = -∑ a, ∑ b, G a b := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => hG b a
    have h2 : (2 : F) * ∑ a, ∑ b, G a b = 0 := by rw [two_mul]; nth_rewrite 2 [h]; ring
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  funext v
  simp only [mulVec, dotProduct, contract, Pi.zero_apply, Finset.sum_mul]
  exact key (fun w u => x u * altExtend g u v w * x w) fun w u => by
    rw [altExtend_swap13 g u v w]; ring

/-- `2r < |D|`: the generic `ω` has a kernel vector, the generic point itself -/
instance kzx_charZero : CharZero (Kzx m₁ m₂ m₃) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (Kzx m₁ m₂ m₃)).injective

theorem twoR_lt_card (T : Trio m₁ m₂ m₃) [hne : Nonempty (Idx m₁ m₂ m₃)] :
    twoR T < Fintype.card (Idx m₁ m₂ m₃) := by
  classical
  set x : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun v => genPt (some v)
  set A := contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃)) x
  have hx : x ≠ 0 := by
    obtain ⟨v⟩ := hne
    intro h
    have := congrFun h v
    simp only [x, genPt, Pi.zero_apply] at this
    exact MvPolynomial.X_ne_zero _ ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp this)
  have hker : x ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact contract_altExtend_mulVec_self _ x
  have hpos : 0 < Module.finrank (Kzx m₁ m₂ m₃) (LinearMap.ker A.mulVecLin) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    rw [h, Submodule.mem_bot] at hker
    exact hx hker
  have hrn : Module.finrank (Kzx m₁ m₂ m₃) (LinearMap.range A.mulVecLin) +
      Module.finrank (Kzx m₁ m₂ m₃) (LinearMap.ker A.mulVecLin) = Fintype.card (Idx m₁ m₂ m₃) := by
    have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have : twoR T = Module.finrank (Kzx m₁ m₂ m₃) (LinearMap.range A.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin]; rfl
  omega

/-- the second conjunct of `psi_window` -/
theorem one_le_nullity (MM : MatchedMinimum m₁ m₂ m₃) :
    1 ≤ Fintype.card (Idx m₁ m₂ m₃) - twoR MM.T := by
  have : Nonempty (Idx m₁ m₂ m₃) := ⟨Sum.inl ⟨0, by have := MM.counts.1; omega⟩⟩
  have := twoR_lt_card MM.T
  omega

end Circle.S5
