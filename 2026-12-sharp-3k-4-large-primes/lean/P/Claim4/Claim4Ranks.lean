import P.Claim4.SixFinal
import P.Claim4.UpperProof

/-!
# Claim (4) from claim (1), the scalar test, the leaf facts, the rank identifications and `count`

`claim4_of_ranks`: with `sec Q c = n_R + n_L = dim secSpace(y) + dim secSpace(y^swap)` (`Trio.secSum`, two-sided):
* `upper` is `upper_of_claim1'` (the rank bound; it holds for all directions, hence for `y` and `y^swap`);
* `six` is `six_of_ranks` (SixFinal.lean) from the rank identifications `RankHyps`;
* `count` is a hypothesis in the source's form (generic, uniform constant);
so the refined data `Claim4Data` (Refined.lean) are available and `claim4_of_data` gives `Claim4Stmt` (`b_D = b_E` at
the generic points). The hypotheses `RankHyps` and `count` are the steps of the source not formalized in this block.
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `secSum ≤ ` half of `secDim` of `y` and of `y^swap` -/
theorem secSum_le (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (c : Trio.SecVar Q R (digits MM Q) n₀ → ℂ) (B : ℝ)
    (h : ∀ y : Fin n₀ → Fin 2 → ZMod Q → ℂ,
      (MM.T.secDim Q n₀ lj (Trio.baseIn Q R (digits MM Q) c) y : ℝ) ≤ 2 * B) :
    (MM.T.secSum Q R (digits MM Q) lj c : ℝ) ≤ 2 * B := by
  have h1 := h (Trio.dirIn Q R (digits MM Q) lj c)
  have h2 := h (Trio.swapDir Q (Trio.dirIn Q R (digits MM Q) lj c))
  simp only [Trio.secDim, Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  simp only [Trio.secSum, Nat.cast_add]
  linarith

/-- **claim (4) from the rank identifications and `count`** -/
theorem claim4_of_ranks (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hleaf : MM.T.LeafFacts) (hsc : MM.T.ScalarTest) (n₀ : ℕ) (lj : Fin n₀ → Fin 3)
    (hR : ∀ L Q, ∀ [NeZero Q], MM.T.GridOK Q → Trio.RankHyps Q MM L lj)
    (hcount : ∀ L, MM.T.gGen = MM.T.bGen → MM.T.bEGen < MM.T.gGen → ∃ C : ℝ, ∀ Q, ∀ [NeZero Q], MM.T.GridOK Q →
      Generically fun c : Trio.SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
        (MM.T.secSum Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ C) :
    Claim4Stmt MM.T := by
  classical
  obtain ⟨L₀, hL₀⟩ := upper_of_claim1' MM hc1
  obtain ⟨q, Cu, hq, hup⟩ := hL₀ L₀ le_rfl
  set a := MM.T.A.mass
  set b := MM.T.bGen
  set g := MM.T.gGen
  set Cs : ℝ := 2 ^ n₀ * ((L₀ + 1) * (2 + b + g))
  set Cc : ℝ := if h : g = b ∧ MM.T.bEGen < g then (hcount L₀ h.1 h.2).choose else 0
  -- the good inputs
  have key : ∀ Q (hQ : 0 < Q), q ∣ Q → haveI : NeZero Q := ⟨hQ.ne'⟩
      ∃ c : Trio.SecVar Q (⌊a * Q⌋₊ - L₀) (digits MM Q) n₀ → ℂ,
        ((2 ^ n₀ : ℝ) * Q * (2 * (4 * a - 1) + ((b : ℝ) - g) * a) - Cs ≤
          MM.T.secSum Q (⌊a * Q⌋₊ - L₀) (digits MM Q) lj c) ∧
        ((MM.T.secSum Q (⌊a * Q⌋₊ - L₀) (digits MM Q) lj c : ℝ) ≤ 2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) ∧
        (g = b ∧ MM.T.bEGen < g → (MM.T.secSum Q (⌊a * Q⌋₊ - L₀) (digits MM Q) lj c : ℝ) ≤ Cc) := by
    intro Q hQ hqQ
    haveI : NeZero Q := ⟨hQ.ne'⟩
    obtain ⟨ok, hgen⟩ := hup Q hqQ
    have h6 := Trio.six_of_ranks Q MM L₀ n₀ lj ok (hR L₀ Q ok)
    have hU : Generically fun c : Trio.SecVar Q (⌊a * Q⌋₊ - L₀) (digits MM Q) n₀ → ℂ =>
        (MM.T.secSum Q (⌊a * Q⌋₊ - L₀) (digits MM Q) lj c : ℝ) ≤ 2 ^ n₀ * Q * a + 2 ^ n₀ * Cu := by
      refine (hgen.comp' Sum.inl Sum.inl_injective).mono fun c hc => ?_
      have := secSum_le MM Q (⌊a * Q⌋₊ - L₀) lj c ((2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) / 2) (fun y => by
        have := hc n₀ lj y
        simp only [Nat.cast_pow, Nat.cast_ofNat] at this
        have e : 2 * ((2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) / 2) = 2 ^ n₀ * Q * a + 2 ^ n₀ * Cu := by ring
        rw [e]
        exact this)
      have e : 2 * ((2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) / 2) = (2 : ℝ) ^ n₀ * Q * a + 2 ^ n₀ * Cu := by ring
      rw [e] at this
      exact this
    have hC : Generically fun c : Trio.SecVar Q (⌊a * Q⌋₊ - L₀) (digits MM Q) n₀ → ℂ =>
        g = b ∧ MM.T.bEGen < g → (MM.T.secSum Q (⌊a * Q⌋₊ - L₀) (digits MM Q) lj c : ℝ) ≤ Cc := by
      by_cases h : g = b ∧ MM.T.bEGen < g
      · have := (hcount L₀ h.1 h.2).choose_spec Q ok
        refine this.mono fun c hc _ => ?_
        simp only [Cc, dif_pos h]; exact hc
      · exact generically_true.mono fun c _ hh => absurd hh h
    exact (h6.and (hU.and hC)).exists
  set n : ℕ → ℕ := fun Q => if h : 0 < Q ∧ q ∣ Q then
    haveI : NeZero Q := ⟨h.1.ne'⟩
    MM.T.secSum Q (⌊a * Q⌋₊ - L₀) (digits MM Q) lj (key Q h.1 h.2).choose else 0
  have hn : ∀ Q (h : 0 < Q ∧ q ∣ Q), n Q = (haveI : NeZero Q := ⟨h.1.ne'⟩
      MM.T.secSum Q (⌊a * Q⌋₊ - L₀) (digits MM Q) lj (key Q h.1 h.2).choose) := fun Q h => by
    simp only [n, dif_pos h]
  refine claim4_of_data MM.T MM.quarter_lt
    { leaf := hleaf
      g_le_b := MM.T.gGen_le_bGen hsc
      N := 2 ^ n₀
      N_pos := by positivity
      S := {Q | 0 < Q ∧ q ∣ Q}
      S_unbounded := fun M => ⟨q * (M + 1), ⟨by positivity, dvd_mul_right _ _⟩, by nlinarith⟩
      n := n
      six := ⟨Cs, fun Q hQ => by
        rw [hn Q hQ]
        have := (key Q hQ.1 hQ.2).choose_spec.1
        push_cast; exact this⟩
      upper := ⟨2 ^ n₀ * Cu, fun Q hQ => by
        rw [hn Q hQ]
        have := (key Q hQ.1 hQ.2).choose_spec.2.1
        push_cast; exact this⟩
      count := fun h1 h2 => ⟨Cc, fun Q hQ => by
        rw [hn Q hQ]
        exact (key Q hQ.1 hQ.2).choose_spec.2.2 ⟨h1, h2⟩⟩ }

end Circle
