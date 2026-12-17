/-
The adaptive Fourier argument in certificate form (generalising Theorem 1 of
`largeprime/T63-fourier.md`): any choice of coefficients satisfying a per-frequency inequality (hF)
and a pointwise physical inequality (hP) gives an explicit inequality between `a, b, r, p` for every
extremal failure.  Theorem 1 is the special case of one particular coefficient vector; the
leading-order LP of `largeprime/ADAPTIVE.md` searches over all of them.
-/
import LowDensity.LargePrime.Fourier
import LowDensity.LargePrime.Inputs63
import LowDensity.VosperNeg
import LowDensity.Int.Main

open Finset
open scoped Pointwise

namespace LowDensity

/-- Coefficients of an adaptive certificate: multipliers of the physical side
(`ya yb yc` linear, `z0` mass, `zA zB zD` counting) and the coefficients of `-T` (Fourier side). -/
structure AdaptiveCert where
  ya : ℝ
  yb : ℝ
  yc : ℝ
  z0 : ℝ
  zA : ℝ
  zB : ℝ
  zD : ℝ
  Ps : ℝ
  Px : ℝ
  Pz : ℝ
  s4 : ℝ
  s2x2 : ℝ
  s2z2 : ℝ
  x4 : ℝ
  z4 : ℝ
  x2z2 : ℝ
  w : ℝ

namespace AdaptiveCert

/-- The Fourier-side form `-T(s, x, z, w)`; it must be `≥ 0` at every nonzero frequency. -/
def fourier (θ : AdaptiveCert) (s x z w : ℝ) : ℝ :=
  θ.Ps * s ^ 2 + θ.Px * x ^ 2 + θ.Pz * z ^ 2 + θ.s4 * s ^ 4 + θ.s2x2 * s ^ 2 * x ^ 2
    + θ.s2z2 * s ^ 2 * z ^ 2 + θ.x4 * x ^ 4 + θ.z4 * z ^ 4 + θ.x2z2 * x ^ 2 * z ^ 2 + θ.w * w

/-- The physical quadratic form `Φ(σ, α, β)` (the physical counterpart of the quartic part of `-T`). -/
def phys (θ : AdaptiveCert) (σ α β : ℝ) : ℝ :=
  θ.s4 * σ ^ 2 + θ.s2x2 * σ * α + θ.s2z2 * σ * β + θ.x4 * α ^ 2 + θ.z4 * β ^ 2 + θ.x2z2 * α * β

/-- The pointwise linear bound for `Φ`, with indicator values `iS = [σ > 0]`, `iA = [α > 0]`,
`iB = [β > 0]`. -/
def physBound (θ : AdaptiveCert) (σ α β iS iA iB : ℝ) : ℝ :=
  θ.ya * α + θ.yb * β + θ.yc * σ + θ.z0 + θ.zA * (iS - 4 * iA) + θ.zB * (iS - 4 * iB)
    + θ.zD * (iS - 4 * max iA iB)

/-- The final expression in `a, b, r, p` (`s = a + b + r`); it is `≥ 0` for every extremal failure
whenever the certificate conditions hold. -/
def objective (θ : AdaptiveCert) (a b r p : ℝ) : ℝ :=
  θ.Ps * (p * (a + b + r) - (a + b + r) ^ 2) + θ.Px * (p * a - a ^ 2) + θ.Pz * (p * b - b ^ 2)
    + p * (θ.phys (a + b + r) a b + θ.ya * (a ^ 2 - a) + θ.yb * (b ^ 2 - b)
        + θ.yc * ((a + b + r) ^ 2 - (a + b + r)) + θ.z0 * (p - 1)
        + (θ.zA + θ.zB + θ.zD) * (3 * (b - a + r) + 3))
    - (θ.s4 * (a + b + r) ^ 4 + θ.s2x2 * (a + b + r) ^ 2 * a ^ 2 + θ.s2z2 * (a + b + r) ^ 2 * b ^ 2
        + θ.x4 * a ^ 4 + θ.z4 * b ^ 4 + θ.x2z2 * a ^ 2 * b ^ 2)
    + θ.w * (p * a * b - a * b * (a + b + r))

end AdaptiveCert

variable {p : ℕ} [Fact p.Prime]

/-! ### Auxiliary lemmas -/

/-- `∑_t [ρ_X(t) > 0] = |X - X|`. -/
theorem adaptive_sum_ind (X : Finset (ZMod p)) :
    ∑ t : ZMod p, (if 0 < ovl X t then (1 : ℝ) else 0) = ((X - X).card : ℝ) := by
  classical
  have e : ∀ t : ZMod p, (if 0 < ovl X t then (1 : ℝ) else 0) = if t ∈ X - X then 1 else 0 := by
    intro t
    by_cases ht : t ∈ X - X
    · rw [ite_eq_left ((ovl_pos_iff X t).2 ht), ite_eq_left ht]
    · rw [ite_eq_right (fun h' => ht ((ovl_pos_iff X t).1 h')), ite_eq_right ht]
  simp only [e]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `∑_t max([ρ_X(t) > 0], [ρ_Y(t) > 0]) = |(X - X) ∪ (Y - Y)|`. -/
theorem adaptive_sum_max_ind (X Y : Finset (ZMod p)) :
    ∑ t : ZMod p, max (if 0 < ovl X t then (1 : ℝ) else 0) (if 0 < ovl Y t then (1 : ℝ) else 0)
      = (((X - X) ∪ (Y - Y)).card : ℝ) := by
  classical
  have e : ∀ t : ZMod p, max (if 0 < ovl X t then (1 : ℝ) else 0)
      (if 0 < ovl Y t then (1 : ℝ) else 0) = if t ∈ (X - X) ∪ (Y - Y) then 1 else 0 := by
    intro t
    have hx := ovl_pos_iff X t
    have hy := ovl_pos_iff Y t
    by_cases h1 : t ∈ X - X <;> by_cases h2 : t ∈ Y - Y <;> simp [h1, h2, hx, hy, Finset.mem_union]
  simp only [e]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The Fourier identity: summing the Fourier form over all frequencies gives
`p (P_s s + P_x a + P_z b + ∑_t Φ(σ(t), α(t), β(t)) + w a b)`. -/
theorem adaptive_fourier_sum (θ : AdaptiveCert) (A B : Finset (ZMod p)) :
    ∑ k : ZMod p, θ.fourier ‖fhat (A + B) k‖ ‖fhat A k‖ ‖fhat B k‖
        (fhat A k * fhat B k * (starRingEnd ℂ) (fhat (A + B) k)).re
      = (p : ℝ) * (θ.Ps * ((A + B).card : ℝ) + θ.Px * A.card + θ.Pz * B.card
        + ∑ t : ZMod p, θ.phys (ovl (A + B) t) (ovl A t) (ovl B t)
        + θ.w * ((A.card : ℝ) * B.card)) := by
  have e1 := sum_fhat_sq_mul (A + B) (A + B)
  have e2 := sum_fhat_sq_mul (A + B) A
  have e3 := sum_fhat_sq_mul (A + B) B
  have e4 := sum_fhat_sq_mul A A
  have e5 := sum_fhat_sq_mul B B
  have e6 := sum_fhat_sq_mul A B
  have e7 := sum_fhat_triple A B (A + B) (Finset.Subset.refl _)
  have e8 := sum_fhat_sq (A + B)
  have e9 := sum_fhat_sq A
  have e10 := sum_fhat_sq B
  have hL : ∑ k : ZMod p, θ.fourier ‖fhat (A + B) k‖ ‖fhat A k‖ ‖fhat B k‖
        (fhat A k * fhat B k * (starRingEnd ℂ) (fhat (A + B) k)).re
      = θ.Ps * ∑ k : ZMod p, ‖fhat (A + B) k‖ ^ 2 + θ.Px * ∑ k : ZMod p, ‖fhat A k‖ ^ 2
        + θ.Pz * ∑ k : ZMod p, ‖fhat B k‖ ^ 2
        + θ.s4 * ∑ k : ZMod p, ‖fhat (A + B) k‖ ^ 2 * ‖fhat (A + B) k‖ ^ 2
        + θ.s2x2 * ∑ k : ZMod p, ‖fhat (A + B) k‖ ^ 2 * ‖fhat A k‖ ^ 2
        + θ.s2z2 * ∑ k : ZMod p, ‖fhat (A + B) k‖ ^ 2 * ‖fhat B k‖ ^ 2
        + θ.x4 * ∑ k : ZMod p, ‖fhat A k‖ ^ 2 * ‖fhat A k‖ ^ 2
        + θ.z4 * ∑ k : ZMod p, ‖fhat B k‖ ^ 2 * ‖fhat B k‖ ^ 2
        + θ.x2z2 * ∑ k : ZMod p, ‖fhat A k‖ ^ 2 * ‖fhat B k‖ ^ 2
        + θ.w * ∑ k : ZMod p, (fhat A k * fhat B k * (starRingEnd ℂ) (fhat (A + B) k)).re := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold AdaptiveCert.fourier
    ring
  have hR : ∑ t : ZMod p, θ.phys (ovl (A + B) t) (ovl A t) (ovl B t)
      = θ.s4 * ∑ t : ZMod p, (ovl (A + B) t : ℝ) * ovl (A + B) t
        + θ.s2x2 * ∑ t : ZMod p, (ovl (A + B) t : ℝ) * ovl A t
        + θ.s2z2 * ∑ t : ZMod p, (ovl (A + B) t : ℝ) * ovl B t
        + θ.x4 * ∑ t : ZMod p, (ovl A t : ℝ) * ovl A t
        + θ.z4 * ∑ t : ZMod p, (ovl B t : ℝ) * ovl B t
        + θ.x2z2 * ∑ t : ZMod p, (ovl A t : ℝ) * ovl B t := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    unfold AdaptiveCert.phys
    ring
  rw [hL, hR, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  ring

-- `hz0 : 0 ≤ θ.z0` is part of the certificate interface but is not needed by the proof (the mass
-- term sums to exactly `z0 (p - 1)` over `t ≠ 0`).
set_option linter.unusedVariables false in
/-- The adaptive Fourier bound.  `hF`: the Fourier form is nonnegative on the per-frequency domain
of Lemmas 8–9 (`x ≤ a`, `z ≤ b`, `|w| ≤ sxz`, and `s + x ≤ b + r` or `s + z ≤ a + r`).
`hP`: at every possible value `(σ, α, β)` of `(ovl S t, ovl A t, ovl B t)`, `t ≠ 0`, allowed by
the overlap bound and Lemma 2, `Φ ≤` the linear bound.  Conclusion: the objective is `≥ 0`. -/
theorem Extremal.adaptive_bound {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card) (θ : AdaptiveCert)
    (hz0 : 0 ≤ θ.z0) (hzA : 0 ≤ θ.zA) (hzB : 0 ≤ θ.zB) (hzD : 0 ≤ θ.zD)
    (hF : ∀ s x z w : ℝ, 0 ≤ s → 0 ≤ x → 0 ≤ z → x ≤ A.card → z ≤ B.card → |w| ≤ s * x * z →
      (s + x ≤ (B.card : ℝ) + trioR A B C ∨ s + z ≤ (A.card : ℝ) + trioR A B C) →
      0 ≤ θ.fourier s x z w)
    (hP : ∀ σ α β : ℕ, (α : ℤ) ≤ trioR A B C + 3 → (β : ℤ) ≤ trioR A B C + 3 →
      σ ≤ (A + B).card → (0 < α → (B.card : ℤ) - 3 + 2 * α ≤ σ) →
      (0 < β → (A.card : ℤ) - 3 + 2 * β ≤ σ) → (σ = 0 → α = 0 ∧ β = 0) →
      θ.phys σ α β ≤ θ.physBound σ α β (if 0 < σ then 1 else 0) (if 0 < α then 1 else 0)
        (if 0 < β then 1 else 0)) :
    0 ≤ θ.objective A.card B.card (trioR A B C) p := by
  classical
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  obtain ⟨hAne, hBne, hCne, hav, cA, cB, cC⟩ := h.bad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have dB := delta_nonneg (trioR A B C) B A C
  have hr0 : 0 ≤ trioR A B C := h.bad.zero_le_trioR
  have hcard := h.card_add
  have hac : A.card ≤ C.card := hab.trans hbc
  have hsw : trioR B A C = trioR A B C := by unfold trioR; ring
  have h3A : (3 : ℤ) ≤ A.card := by linarith
  have h3B : (3 : ℤ) ≤ B.card := by linarith
  have hApos : 0 < A.card := by omega
  have hBpos : 0 < B.card := by omega
  have hSpos : 0 < (A + B).card := by omega
  have hs : ((A + B).card : ℝ) = A.card + B.card + trioR A B C := by exact_mod_cast hcard
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  -- Step 1: the Fourier side
  have hFour := adaptive_fourier_sum θ A B
  have hfreq : ∀ k : ZMod p, k ≠ 0 → 0 ≤ θ.fourier ‖fhat (A + B) k‖ ‖fhat A k‖ ‖fhat B k‖
      (fhat A k * fhat B k * (starRingEnd ℂ) (fhat (A + B) k)).re := by
    intro k hk
    refine hF _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_fhat_le A k)
      (norm_fhat_le B k) ?_ ?_
    · refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      ring
    · rcases h.zero_mem_hull P k hk with ⟨ν, hν, h0⟩ | ⟨ν, hν, h0⟩
      · -- weights on `B`: `|Ŝ| + |Â| ≤ s - a = b + r`
        left
        have hom := omitted_points k A B (A + B) (fun x hx y hy => Finset.add_mem_add hx hy) ν hν h0
        rw [hs] at hom
        linarith
      · -- weights on `A`: `|Ŝ| + |B̂| ≤ s - b = a + r`
        right
        have hom := omitted_points k B A (A + B)
          (fun y hy x hx => by rw [add_comm y x]; exact Finset.add_mem_add hx hy) ν hν h0
        rw [hs] at hom
        linarith
  have hk0 : θ.fourier ‖fhat (A + B) 0‖ ‖fhat A 0‖ ‖fhat B 0‖
      (fhat A 0 * fhat B 0 * (starRingEnd ℂ) (fhat (A + B) 0)).re
      = θ.fourier ((A + B).card) (A.card) (B.card) ((A.card : ℝ) * B.card * (A + B).card) := by
    have h4 : (fhat A 0 * fhat B 0 * (starRingEnd ℂ) (fhat (A + B) 0)).re
        = (A.card : ℝ) * B.card * (A + B).card := by
      simp only [fhat_zero, map_natCast]
      rw [show ((A.card : ℂ) * (B.card : ℂ) * ((A + B).card : ℂ)) =
        (((A.card : ℝ) * B.card * (A + B).card : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [h4]
    simp only [fhat_zero, Complex.norm_natCast]
  have hsumF : θ.fourier ((A + B).card) (A.card) (B.card) ((A.card : ℝ) * B.card * (A + B).card)
      ≤ ∑ k : ZMod p, θ.fourier ‖fhat (A + B) k‖ ‖fhat A k‖ ‖fhat B k‖
        (fhat A k * fhat B k * (starRingEnd ℂ) (fhat (A + B) k)).re := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hk0]
    have : 0 ≤ ∑ k ∈ (Finset.univ : Finset (ZMod p)).erase 0, θ.fourier ‖fhat (A + B) k‖
        ‖fhat A k‖ ‖fhat B k‖ (fhat A k * fhat B k * (starRingEnd ℂ) (fhat (A + B) k)).re :=
      Finset.sum_nonneg (fun k hk => hfreq k (Finset.ne_of_mem_erase hk))
    linarith
  -- Step 2: the physical side, pointwise for `t ≠ 0`
  have hphys : ∀ t : ZMod p, t ≠ 0 → θ.phys (ovl (A + B) t) (ovl A t) (ovl B t) ≤
      θ.physBound (ovl (A + B) t) (ovl A t) (ovl B t) (if 0 < ovl (A + B) t then 1 else 0)
        (if 0 < ovl A t then 1 else 0) (if 0 < ovl B t then 1 else 0) := by
    intro t ht
    have hα : (ovl A t : ℤ) ≤ trioR A B C + 3 := h.overlap_le P hac t ht
    have hβ : (ovl B t : ℤ) ≤ trioR A B C + 3 := by
      have := h.swap.overlap_le P hbc t ht
      rw [hsw] at this
      exact this
    have hLA : 0 < ovl A t → (B.card : ℤ) - 3 + 2 * (ovl A t : ℤ) ≤ (ovl (A + B) t : ℤ) := by
      intro hpos
      have := h.ovl_add_ge_A P hac t ht hpos
      exact_mod_cast this
    have hLB : 0 < ovl B t → (A.card : ℤ) - 3 + 2 * (ovl B t : ℤ) ≤ (ovl (A + B) t : ℤ) := by
      intro hpos
      have := h.ovl_add_ge_B P hbc t ht hpos
      exact_mod_cast this
    refine hP _ _ _ hα hβ (ovl_le_card _ _) hLA hLB ?_
    intro h0
    constructor
    · by_contra hne
      have := hLA (Nat.pos_of_ne_zero hne)
      rw [h0] at this
      push_cast at this
      omega
    · by_contra hne
      have := hLB (Nat.pos_of_ne_zero hne)
      rw [h0] at this
      push_cast at this
      omega
  -- Step 3: summing the physical side
  have eS : ∑ t, (ovl (A + B) t : ℝ) = ((A + B).card : ℝ) ^ 2 := by
    exact_mod_cast sum_ovl (A + B)
  have eA : ∑ t, (ovl A t : ℝ) = (A.card : ℝ) ^ 2 := by exact_mod_cast sum_ovl A
  have eB : ∑ t, (ovl B t : ℝ) = (B.card : ℝ) ^ 2 := by exact_mod_cast sum_ovl B
  have iS := adaptive_sum_ind (A + B)
  have iA := adaptive_sum_ind A
  have iB := adaptive_sum_ind B
  have iD := adaptive_sum_max_ind A B
  have hBsum : ∑ t : ZMod p, θ.physBound (ovl (A + B) t) (ovl A t) (ovl B t)
        (if 0 < ovl (A + B) t then 1 else 0) (if 0 < ovl A t then 1 else 0)
        (if 0 < ovl B t then 1 else 0)
      = θ.ya * (A.card : ℝ) ^ 2 + θ.yb * (B.card : ℝ) ^ 2 + θ.yc * ((A + B).card : ℝ) ^ 2
        + θ.z0 * p
        + θ.zA * ((((A + B) - (A + B)).card : ℝ) - 4 * (A - A).card)
        + θ.zB * ((((A + B) - (A + B)).card : ℝ) - 4 * (B - B).card)
        + θ.zD * ((((A + B) - (A + B)).card : ℝ) - 4 * ((A - A) ∪ (B - B)).card) := by
    unfold AdaptiveCert.physBound
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, eS, eA, eB, iS, iA, iB, iD]
    ring
  have hB0 : θ.physBound (ovl (A + B) 0) (ovl A 0) (ovl B 0)
        (if 0 < ovl (A + B) 0 then 1 else 0) (if 0 < ovl A 0 then 1 else 0)
        (if 0 < ovl B 0 then 1 else 0)
      = θ.ya * A.card + θ.yb * B.card + θ.yc * (A + B).card + θ.z0
        - 3 * (θ.zA + θ.zB + θ.zD) := by
    unfold AdaptiveCert.physBound
    simp only [ovl_zero, hSpos, hApos, hBpos, ↓reduceIte, max_self]
    ring
  have hΦ0 : θ.phys (ovl (A + B) 0) (ovl A 0) (ovl B 0)
      = θ.phys ((A + B).card) (A.card) (B.card) := by
    simp only [ovl_zero]
  have hsplitΦ : θ.phys (ovl (A + B) 0) (ovl A 0) (ovl B 0)
      + ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, θ.phys (ovl (A + B) t) (ovl A t) (ovl B t)
      = ∑ t : ZMod p, θ.phys (ovl (A + B) t) (ovl A t) (ovl B t) :=
    Finset.add_sum_erase _ (fun t => θ.phys (ovl (A + B) t) (ovl A t) (ovl B t))
      (Finset.mem_univ 0)
  have hsplitB : θ.physBound (ovl (A + B) 0) (ovl A 0) (ovl B 0)
        (if 0 < ovl (A + B) 0 then 1 else 0) (if 0 < ovl A 0 then 1 else 0)
        (if 0 < ovl B 0 then 1 else 0)
      + ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, θ.physBound (ovl (A + B) t) (ovl A t)
        (ovl B t) (if 0 < ovl (A + B) t then 1 else 0) (if 0 < ovl A t then 1 else 0)
        (if 0 < ovl B t then 1 else 0)
      = ∑ t : ZMod p, θ.physBound (ovl (A + B) t) (ovl A t) (ovl B t)
        (if 0 < ovl (A + B) t then 1 else 0) (if 0 < ovl A t then 1 else 0)
        (if 0 < ovl B t then 1 else 0) :=
    Finset.add_sum_erase _ (fun t => θ.physBound (ovl (A + B) t) (ovl A t) (ovl B t)
      (if 0 < ovl (A + B) t then 1 else 0) (if 0 < ovl A t then 1 else 0)
      (if 0 < ovl B t then 1 else 0)) (Finset.mem_univ 0)
  have hle : ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        θ.phys (ovl (A + B) t) (ovl A t) (ovl B t) ≤
      ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, θ.physBound (ovl (A + B) t) (ovl A t)
        (ovl B t) (if 0 < ovl (A + B) t then 1 else 0) (if 0 < ovl A t then 1 else 0)
        (if 0 < ovl B t then 1 else 0) :=
    Finset.sum_le_sum (fun t ht => hphys t (Finset.ne_of_mem_erase ht))
  -- Lemma 3 controls the counting brackets
  have hL3 := h.card_SS_le P hab
  have hminA := min_le_left ((A - A).card : ℝ) ((B - B).card)
  have hminB := min_le_right ((A - A).card : ℝ) ((B - B).card)
  have hAU : ((A - A).card : ℝ) ≤ ((A - A) ∪ (B - B)).card := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_left
  have k1 : θ.zA * ((((A + B) - (A + B)).card : ℝ) - 4 * (A - A).card) ≤
      θ.zA * (3 * ((B.card : ℝ) - A.card + trioR A B C)) :=
    mul_le_mul_of_nonneg_left (by linarith) hzA
  have k2 : θ.zB * ((((A + B) - (A + B)).card : ℝ) - 4 * (B - B).card) ≤
      θ.zB * (3 * ((B.card : ℝ) - A.card + trioR A B C)) :=
    mul_le_mul_of_nonneg_left (by linarith) hzB
  have k3 : θ.zD * ((((A + B) - (A + B)).card : ℝ) - 4 * ((A - A) ∪ (B - B)).card) ≤
      θ.zD * (3 * ((B.card : ℝ) - A.card + trioR A B C)) :=
    mul_le_mul_of_nonneg_left (by linarith) hzD
  have hΦ : ∑ t : ZMod p, θ.phys (ovl (A + B) t) (ovl A t) (ovl B t) ≤
      θ.phys ((A + B).card) (A.card) (B.card) + θ.ya * ((A.card : ℝ) ^ 2 - A.card)
        + θ.yb * ((B.card : ℝ) ^ 2 - B.card)
        + θ.yc * (((A + B).card : ℝ) ^ 2 - (A + B).card) + θ.z0 * ((p : ℝ) - 1)
        + (θ.zA + θ.zB + θ.zD) * (3 * ((B.card : ℝ) - A.card + trioR A B C) + 3) := by
    rw [hBsum, hB0] at hsplitB
    rw [hΦ0] at hsplitΦ
    linarith
  -- Step 4: combine
  have hpΦ := mul_le_mul_of_nonneg_left hΦ hp0
  have hF0 : θ.fourier ((A + B).card) (A.card) (B.card) ((A.card : ℝ) * B.card * (A + B).card)
      = θ.Ps * ((A + B).card : ℝ) ^ 2 + θ.Px * (A.card : ℝ) ^ 2 + θ.Pz * (B.card : ℝ) ^ 2
        + θ.s4 * ((A + B).card : ℝ) ^ 4 + θ.s2x2 * ((A + B).card : ℝ) ^ 2 * (A.card : ℝ) ^ 2
        + θ.s2z2 * ((A + B).card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 + θ.x4 * (A.card : ℝ) ^ 4
        + θ.z4 * (B.card : ℝ) ^ 4 + θ.x2z2 * (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2
        + θ.w * ((A.card : ℝ) * B.card * (A + B).card) := rfl
  rw [hF0] at hsumF
  unfold AdaptiveCert.objective
  rw [hs] at hsumF hFour hpΦ
  linarith [hsumF, hFour, hpΦ]

end LowDensity

#print axioms LowDensity.Extremal.adaptive_bound
