import P.Claim4.Statement
import P.Circle.Defs

/-!
# Assembly of claim (4) (secondsections.md l.192–241; quarter/rankcheck.md l.48–64)

`claim4_of_inputs`: `Claim4Stmt T` follows from the named inputs of `Claim4Inputs`, each one step of the source.
The arithmetic of the source (the limit `Q → ∞` excluding `b − g ≥ 1` since `4a > 1`, then excluding `g > b_E`) is
proved here. The inputs:

* `bE_le_g` — l.53–64 (`g ≥ b_E`): proved abstractly in `Claim4/Restrict.lean` (`bE_le_g`,
  `second_eq_restrict`) from the response-leaf facts `D = E + K_x`, `M₀(E, K_x) = 0`, `M₁(H, K_x) = 0` (responseleaves.md),
  which are not formalized;
* `g_le_b` — l.192–194 (rank of the divided quadratic coefficient at a root is at most the generic one);
* `six` — inequality (6), l.199–222 (multiplier degree (5), reduced bases `P/Bases`, Pfaffian-type degree bounds);
* `upper` — l.223–227 (sections inject into the multiplier space `P`; claim (3) `2 dim P ≤ R + O(1)`, in the
  form `Circle.Grid.Claim3Large`);
* `count` — rankcheck.md l.38–64 (if `g = b > b_E`, all radicals lie in `H`: `radical_le_of_rank_lt`; sections
  evaluate into them: `eval_orth`; projection to the digits of list `A` is injective and the `R` consecutive
  conditions have full rank: grid lemmas): `n_L + n_R` is bounded independently of `Q`.

Here `n Q = n_L + n_R` is the total dimension of bounded polynomial sections at grid order `Q`, `N > 0` the
auxiliary dimension, `S` the set of admissible grid orders (unbounded).
-/

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the inputs of claim (4), one per step of secondsections.md -/
structure Claim4Inputs (T : Trio m₁ m₂ m₃) where
  /-- `b_D` at the generic point -/
  b : ℕ
  hb : b = T.bD (genPt (none : Option (Idx m₁ m₂ m₃)) : GenField (Option (Idx m₁ m₂ m₃)) ℂ)
      (fun v => genPt (some v))
  /-- `b_E` at the generic point -/
  bE : ℕ
  hbE : bE = T.bE (⟨genE4, genE4_mem⟩ : ESp (GenField (Idx m₁ m₂ m₃) ℂ) m₁ m₂ m₃)
  /-- `g` of the simultaneous-zero test -/
  g : ℕ
  /-- auxiliary dimension -/
  N : ℕ
  N_pos : 0 < N
  /-- admissible grid orders -/
  S : Set ℕ
  S_unbounded : ∀ M : ℕ, ∃ Q ∈ S, M ≤ Q
  /-- `n_L + n_R` at grid order `Q` -/
  n : ℕ → ℕ
  bE_le_g : bE ≤ g
  g_le_b : g ≤ b
  six : ∃ C : ℝ, ∀ Q ∈ S, (N : ℝ) * Q * (2 * (4 * T.A.mass - 1) + ((b : ℝ) - g) * T.A.mass) - C ≤ n Q
  upper : ∃ C : ℝ, ∀ Q ∈ S, (n Q : ℝ) ≤ N * Q * T.A.mass + C
  count : g = b → bE < g → ∃ C : ℝ, ∀ Q ∈ S, (n Q : ℝ) ≤ C

/-- **claim (4)** from its inputs -/
theorem claim4_of_inputs (T : Trio m₁ m₂ m₃) (ha : 1 / 4 < T.A.mass) (I : Claim4Inputs T) :
    Claim4Stmt T := by
  unfold Claim4Stmt
  rw [← I.hb, ← I.hbE]
  set a := T.A.mass
  have hN : (0 : ℝ) < I.N := by exact_mod_cast I.N_pos
  obtain ⟨C6, h6⟩ := I.six
  obtain ⟨CU, hU⟩ := I.upper
  -- a large admissible order
  have hlarge : ∀ K : ℝ, ∃ Q ∈ I.S, K < (I.N : ℝ) * Q * (4 * a - 1) := by
    intro K
    obtain ⟨M, hM⟩ := exists_nat_gt (K / ((I.N : ℝ) * (4 * a - 1)))
    obtain ⟨Q, hQ, hMQ⟩ := I.S_unbounded M
    refine ⟨Q, hQ, ?_⟩
    have hpos : 0 < (I.N : ℝ) * (4 * a - 1) := mul_pos hN (by linarith)
    have : K / ((I.N : ℝ) * (4 * a - 1)) < Q := hM.trans_le (by exact_mod_cast hMQ)
    rw [div_lt_iff₀ hpos] at this
    linarith
  -- `b = g`
  have hbg : I.b = I.g := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (I.b : ℝ) - I.g := by
      have : I.g + 1 ≤ I.b := by have := I.g_le_b; omega
      have : ((I.g + 1 : ℕ) : ℝ) ≤ I.b := by exact_mod_cast this
      push_cast at this; linarith
    obtain ⟨Q, hQ, hQl⟩ := hlarge (C6 + CU)
    have e1 := h6 Q hQ
    have e2 := hU Q hQ
    have hQ0 : (0 : ℝ) ≤ (I.N : ℝ) * Q * a := by positivity
    have e3 : (I.N : ℝ) * Q * a ≤ (I.N : ℝ) * Q * (((I.b : ℝ) - I.g) * a) := by
      have : a ≤ ((I.b : ℝ) - I.g) * a := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  -- `g = b_E`
  have hgE : I.g = I.bE := by
    by_contra hne
    have hlt : I.bE < I.g := lt_of_le_of_ne I.bE_le_g (Ne.symm hne)
    obtain ⟨CC, hCC⟩ := I.count hbg.symm hlt
    obtain ⟨Q, hQ, hQl⟩ := hlarge (C6 + CC)
    have e1 := h6 Q hQ
    have e2 := hCC Q hQ
    rw [hbg, sub_self, zero_mul, add_zero] at e1
    have hp : 0 ≤ (I.N : ℝ) * Q * (4 * T.A.mass - 1) := by
      have : (0 : ℝ) ≤ 4 * T.A.mass - 1 := by linarith
      positivity
    have hq : (I.N : ℝ) * Q * (4 * a - 1) = (I.N : ℝ) * Q * (4 * T.A.mass - 1) := rfl
    linarith
  rw [hbg, hgE]

end Circle
