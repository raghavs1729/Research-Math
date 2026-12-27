import P.QA.AtOneW
import P.QA.Unitary

/-!
# QA/PoleAlg — the pole order at `z = 1` from an algebraic degree bound

`DegJ p e₀`: `p(cJ + τ₀) = Σ_{j ≤ e₀} cʲ p_j(τ₀)` for fixed polynomials `p_j` (for the source's `𝒫` this is
"`rank 𝒥(δ) ≤ 2ν`" with `e₀ = 2ν`, by multilinearity of the determinant).

**Statement** (`poleOrd_of_degJ`). `DegJ p e₀` implies `PoleOrd p T WA WB WC e₀` for any holomorphic `W` with
`W(0) = 1`: `Λ(t) = t⁻¹ J + Λ₀(t)` with `Λ₀` bounded near `0` (`QA.quarter_expansion_explicit`).
-/

open Matrix Metric Circle Filter Topology Set Complex

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {κ : Type} [Fintype κ]
  {p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ}

/-- `p(cJ + τ₀) = Σ_{j ≤ e₀} cʲ p_j(τ₀)` -/
def DegJ (p : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (e₀ : ℕ) : Prop :=
  ∃ ps : Fin (e₀ + 1) → MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ,
    ∀ (c : ℂ) (τ₀ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ),
      Ev p (fun a b d => c * Jform a b d + τ₀ a b d) k = ∑ j : Fin (e₀ + 1), c ^ (j : ℕ) * Ev (ps j) τ₀ k

theorem bounded_ev (q : MvPolynomial (CVar (Idx m₁ m₂ m₃) κ) ℂ) (k : κ → Idx m₁ m₂ m₃ → ℂ) (β : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ, (∀ a b d, ‖τ a b d‖ ≤ β) →
      ‖Ev q τ k‖ ≤ B := by
  set β' := max β (∑ c, ∑ u, ‖k c u‖)
  obtain ⟨B, hB, h⟩ := bounded_aeval (A := ℂ) q β'
  refine ⟨B, hB, fun τ hτ => h _ fun i => ?_⟩
  rcases i with t | ⟨c, u⟩
  · exact (hτ _ _ _).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    exact (Finset.single_le_sum (f := fun u => ‖k c u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ u)).trans
      (Finset.single_le_sum (f := fun c => ∑ u, ‖k c u‖) (fun _ _ => by positivity) (Finset.mem_univ c))

/-- **the pole order from the degree in `J`** -/
theorem poleOrd_of_degJ {e₀ : ℕ} (hdeg : DegJ p e₀) (WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ)
    (WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ) (WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ) {r : ℝ} (hr : 0 < r)
    (hA : ∀ i j, DifferentiableOn ℂ (fun t => WA t i j) (ball 0 r))
    (hB : ∀ i j, DifferentiableOn ℂ (fun t => WB t i j) (ball 0 r))
    (hC : ∀ i j, DifferentiableOn ℂ (fun t => WC t i j) (ball 0 r))
    (hA0 : WA 0 = 1) (hB0 : WB 0 = 1) (hC0 : WC 0 = 1) : PoleOrd p T WA WB WC e₀ := by
  obtain ⟨ps, hps⟩ := hdeg
  set W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun t => blk3 (WA t) (WB t) (WC t)
  have hW : ∀ a b, DifferentiableOn ℂ (fun t => W t a b) (ball 0 r) := by
    intro a b t ht
    have := differentiableAt_blk3 (z := t) (fun i j => (hA i j).differentiableAt (isOpen_ball.mem_nhds ht))
      (fun i j => (hB i j).differentiableAt (isOpen_ball.mem_nhds ht))
      (fun i j => (hC i j).differentiableAt (isOpen_ball.mem_nhds ht)) a b
    exact this.differentiableWithinAt
  have hW0 : W 0 = 1 := by simp only [W, hA0, hB0, hC0]; simp only [blk3, fromBlocks_one]
  obtain ⟨S', -, Cx, δ, hCx, hδ, hexp⟩ := QA.quarter_expansion_explicit T W r hr hW hW0
  intro k
  set μ : ℝ := ∑ a, ∑ b, ∑ d, ‖S' a b d‖
  have hμ : ∀ a b d, ‖S' a b d‖ ≤ μ := fun a b d =>
    (Finset.single_le_sum (f := fun d => ‖S' a b d‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ d)).trans
      ((Finset.single_le_sum (f := fun b => ∑ d, ‖S' a b d‖) (fun _ _ => by positivity)
        (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ∑ d, ‖S' a b d‖) (fun _ _ => by positivity)
        (Finset.mem_univ a)))
  choose B hB0 hB using fun j => bounded_ev (ps j) k (μ + Cx)
  refine ⟨∑ j, B j, min δ 1, lt_min hδ one_pos, fun t ht htc => ?_⟩
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht
  have ht1 : ‖t‖ ≤ 1 := htc.le.trans (min_le_right _ _)
  set Λ₀ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun a b d =>
    Lam T WA WB WC t a b d - t⁻¹ * Jform a b d
  have hΛ : Lam T WA WB WC t = fun a b d => t⁻¹ * Jform a b d + Λ₀ a b d := by
    funext a b d; simp only [Λ₀]; ring
  have hΛ₀ : ∀ a b d, ‖Λ₀ a b d‖ ≤ μ + Cx := by
    intro a b d
    have e : Lam T WA WB WC t a b d = t⁻¹ * transform (T.tauZ (1 + t)) (W t) a b d := by
      simp only [Lam, sig, show (1 + t - 1) = t by ring, transform_smul, Pi.smul_apply, smul_eq_mul, W]
    have h1 := hexp t ht0 (htc.trans_le (min_le_left _ _)) a b d
    have h2 : Λ₀ a b d = (t⁻¹ * transform (T.tauZ (1 + t)) (W t) a b d - t⁻¹ * Jform a b d - S' a b d) +
        S' a b d := by simp only [Λ₀, e]; ring
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    have h3 : Cx * ‖t‖ ≤ Cx := mul_le_of_le_one_right hCx ht1
    linarith [hμ a b d]
  rw [hΛ, hps]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_pow, norm_inv]
  have hj : (j : ℕ) ≤ e₀ := Nat.lt_succ_iff.mp j.2
  have htp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have h4 : ‖t‖ ^ e₀ * ‖t‖⁻¹ ^ (j : ℕ) ≤ 1 := by
    generalize (j : ℕ) = j' at hj ⊢
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    have e : ‖t‖ ^ e₀ * ‖t‖⁻¹ ^ j' = ‖t‖ ^ d := by
      rw [hd, pow_add, mul_comm (‖t‖ ^ j'), mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ htp.ne'),
        mul_one]
    rw [e]
    exact pow_le_one₀ (norm_nonneg _) ht1
  calc ‖t‖ ^ e₀ * (‖t‖⁻¹ ^ (j : ℕ) * ‖Ev (ps j) Λ₀ k‖)
      = (‖t‖ ^ e₀ * ‖t‖⁻¹ ^ (j : ℕ)) * ‖Ev (ps j) Λ₀ k‖ := by ring
    _ ≤ 1 * B j := mul_le_mul h4 (hB j Λ₀ hΛ₀) (norm_nonneg _) zero_le_one
    _ = B j := one_mul _

end Fuchs
