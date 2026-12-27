import Mathlib

/-!
# M12 Step 1: a matrix cycling the summands of a decomposition (basis-free)

w3-mono.tex, proof of Theorem `thm:w3-onelist`, Step 1: if `ℂⁿ = ⊕_{k ∈ ℤ/r} Σ_k` and `A Σ_k ⊆ Σ_{k+1}`,
then the spectrum of `A` is invariant under multiplication by every `r`-th root of unity
(`mul_mem_spectrum_of_cycles`). The source conjugates by `Λ = ε^k` on `Σ_k`; here: an eigenvector
`x = Σ x_k` gives `A x_k = z x_{k+1}`, and `y = Σ ζ^{-k} x_k` is an eigenvector for `ζ z`.
-/

open Matrix

namespace CirclePlan.Poly

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem mem_spectrum_iff_exists_eigenvector (A : Matrix n n ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ x : n → ℂ, x ≠ 0 ∧ A *ᵥ x = z • x := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, by rw [← Matrix.mulVecLin_apply]; exact hx.apply_eq_smul⟩
  · rintro ⟨x, hx0, hx⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hx0⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    exact hx

theorem mul_mem_spectrum_of_cycles {r : ℕ} [NeZero r] (A : Matrix n n ℂ)
    (S : ZMod r → Submodule ℂ (n → ℂ))
    (hspan : ∀ x : n → ℂ, ∃ f : ZMod r → n → ℂ, (∀ k, f k ∈ S k) ∧ ∑ k, f k = x)
    (huniq : ∀ f : ZMod r → n → ℂ, (∀ k, f k ∈ S k) → ∑ k, f k = 0 → ∀ k, f k = 0)
    (hA : ∀ k, ∀ x ∈ S k, A *ᵥ x ∈ S (k + 1)) (ζ : ℂ) (hζ : ζ ^ r = 1) {z : ℂ}
    (hz : z ∈ spectrum ℂ A) : ζ * z ∈ spectrum ℂ A := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow (NeZero.ne r)] at hζ; exact zero_ne_one hζ
  obtain ⟨x, hx0, hx⟩ := (mem_spectrum_iff_exists_eigenvector A z).mp hz
  obtain ⟨f, hfS, hfx⟩ := hspan x
  -- `A f_{k-1} = z f_k`
  have hshift : ∀ k, A *ᵥ f (k - 1) = z • f k := by
    have h0 : ∑ k, (A *ᵥ f (k - 1) - z • f k) = 0 := by
      rw [Finset.sum_sub_distrib]
      have e1 : ∑ k, A *ᵥ f (k - 1) = A *ᵥ x := by
        rw [← hfx, Matrix.mulVec_sum]
        exact Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun k => rfl)
      rw [e1, hx, ← hfx, Finset.smul_sum, sub_self]
    intro k
    have := huniq _ (fun k => Submodule.sub_mem _ (by
      have := hA (k - 1) _ (hfS (k - 1)); rwa [sub_add_cancel] at this)
      (Submodule.smul_mem _ _ (hfS k))) h0 k
    exact sub_eq_zero.mp this
  -- `c k = ζ⁻¹ ^ k.val`, `c (k + 1) = ζ⁻¹ * c k`
  set c : ZMod r → ℂ := fun k => ζ⁻¹ ^ k.val
  have hmod : ∀ m : ℕ, ζ⁻¹ ^ (m % r) = ζ⁻¹ ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m r, pow_add, pow_mul,
      show ζ⁻¹ ^ r = 1 by rw [inv_pow, hζ, inv_one], one_pow, mul_one]
  have hc : ∀ k : ZMod r, c (k + 1) = ζ⁻¹ * c k := fun k => by
    simp only [c]
    rw [ZMod.val_add, hmod, pow_add, ZMod.val_one_eq_one_mod, hmod 1, pow_one, mul_comm]
  have hc' : ∀ k : ZMod r, c (k - 1) = ζ * c k := fun k => by
    have := hc (k - 1)
    rw [sub_add_cancel] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
  have hc0 : ∀ k, c k ≠ 0 := fun k => pow_ne_zero _ (inv_ne_zero hζ0)
  set y : n → ℂ := ∑ k, c k • f k
  refine (mem_spectrum_iff_exists_eigenvector A _).mpr ⟨y, ?_, ?_⟩
  · intro hy
    apply hx0
    rw [← hfx]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := huniq (fun k => c k • f k) (fun k => Submodule.smul_mem _ _ (hfS k)) hy k
    exact (smul_eq_zero.mp this).resolve_left (hc0 k)
  · have e1 : A *ᵥ y = ∑ k, (z * c k) • f (k + 1) := by
      simp only [y, Matrix.mulVec_sum, Matrix.mulVec_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := hshift (k + 1)
      rw [add_sub_cancel_right] at this
      rw [this, smul_smul, mul_comm]
    have e2 : ∑ k, (z * c k) • f (k + 1) = ∑ k, (z * c (k - 1)) • f k :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun k => by simp)
    rw [e1, e2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc', smul_smul]
    ring_nf

end CirclePlan.Poly
