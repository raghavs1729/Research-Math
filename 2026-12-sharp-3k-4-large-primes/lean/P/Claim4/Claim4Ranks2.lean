import P.Claim4.Claim4Ranks
import P.Claim4.ConstRank2

/-!
# Claim (4) with the constant-rank hypothesis discharged

`Trio.RankHyps2` keeps only the two rank comparisons of `RankHyps` that are still open ((R1) `b_D ν ≤ rank Γ`,
(R2) `rank Γ(0) ≤ g ν` at the run roots); the third one (constant rank at the run roots) holds generically by
`hcr_generic` (scalar test + B2.8). `claim4_of_ranks2` is `claim4_of_ranks` with `RankHyps2` and `count` required
only for large bands and admissible orders.
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (Q : ℕ) [NeZero Q]

/-- **the two open rank comparisons** -/
def RankHyps2 (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) : Prop :=
  Generically fun c : SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
    (∀ D : Claim4.Adapted (MM.T.secBase Q n₀ (baseIn Q _ (digits MM Q) c))
        (MM.T.secDir Q n₀ lj (dirIn Q _ (digits MM Q) lj c)), MM.T.bGen * 2 ^ n₀ ≤ D.Γ.rank) ∧
    (∀ s ∈ Srun Q (⌊MM.T.A.mass * Q⌋₊ - L), ∀ (m : ℕ) (b : Fin m → Idx m₁ m₂ m₃ × Aux n₀)
      (hb : Function.Injective b),
      (((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).submatrix b b).map (eval (Grid.ell Q s))).det ≠ 0 →
        gamRoot Q MM.T (Grid.ell Q s) lj (baseIn Q _ (digits MM Q) c) (dirIn Q _ (digits MM Q) lj c) b hb ≤
          MM.T.gGen * 2 ^ n₀)

theorem rankHyps_of (MM : MatchedMinimum m₁ m₂ m₃) (hsc : MM.T.ScalarTest) (L : ℕ) {n₀ : ℕ}
    (lj : Fin n₀ → Fin 3) (ok : MM.T.GridOK Q)
    (hsurj : ∀ s ∈ Srun Q (⌊MM.T.A.mass * Q⌋₊ - L), ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
      ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) (⌊MM.T.A.mass * Q⌋₊ - L)) ∧
        Grid.Vz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s) = e ∧
        ∀ l, listSum l (Grid.Pz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s)) = listSum l p)
    (h2 : RankHyps2 Q MM L lj) : RankHyps Q MM L lj :=
  (((hcr_generic MM hsc Q _ ok hsurj n₀).comp' Sum.inl Sum.inl_injective).and h2).mono
    fun _ ⟨hcr, hβ, hγ⟩ => ⟨hβ, hcr, hγ⟩

end Trio

/-- **claim (4) from claim (1), the scalar test, the leaf facts, `RankHyps2` and `count`** -/
theorem claim4_of_ranks2 (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hleaf : MM.T.LeafFacts) (hsc : MM.T.ScalarTest) (n₀ : ℕ) (lj : Fin n₀ → Fin 3)
    (hR : ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
      Trio.RankHyps2 Q MM L lj)
    (hcount : ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, MM.T.gGen = MM.T.bGen → MM.T.bEGen < MM.T.gGen →
      ∃ C : ℝ, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
        Generically fun c : Trio.SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
          (MM.T.secSum Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ C) :
    Claim4Stmt MM.T := by
  classical
  obtain ⟨L₀, hL₀⟩ := upper_of_claim1' MM hc1
  obtain ⟨LR, qR, hqR, hR'⟩ := hR
  obtain ⟨LC, qC, hqC, hC'⟩ := hcount
  obtain ⟨LS, qS, hqS, hS'⟩ := hsurj_of_sim MM
  set L := L₀ + LR + LC + LS
  obtain ⟨q, Cu, hq, hup⟩ := hL₀ L (by omega)
  set a := MM.T.A.mass
  set b := MM.T.bGen
  set g := MM.T.gGen
  set Cs : ℝ := 2 ^ n₀ * ((L + 1) * (2 + b + g))
  set Cc : ℝ := if h : g = b ∧ MM.T.bEGen < g then (hC' L (by omega) h.1 h.2).choose else 0
  set q' := q * qR * qC * qS
  have key : ∀ Q (hQ : 0 < Q), q' ∣ Q → haveI : NeZero Q := ⟨hQ.ne'⟩
      ∃ c : Trio.SecVar Q (⌊a * Q⌋₊ - L) (digits MM Q) n₀ → ℂ,
        ((2 ^ n₀ : ℝ) * Q * (2 * (4 * a - 1) + ((b : ℝ) - g) * a) - Cs ≤
          MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c) ∧
        ((MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ 2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) ∧
        (g = b ∧ MM.T.bEGen < g → (MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ Cc) := by
    intro Q hQ hqQ
    haveI : NeZero Q := ⟨hQ.ne'⟩
    have hq1 : q ∣ Q := dvd_trans ⟨qR * qC * qS, by ring⟩ hqQ
    have hq2 : qR ∣ Q := dvd_trans ⟨q * qC * qS, by ring⟩ hqQ
    have hq3 : qC ∣ Q := dvd_trans ⟨q * qR * qS, by ring⟩ hqQ
    have hq4 : qS ∣ Q := dvd_trans ⟨q * qR * qC, by ring⟩ hqQ
    obtain ⟨ok, hgen⟩ := hup Q hq1
    have hRk := Trio.rankHyps_of Q MM hsc L lj ok (hS' L (by omega) Q hq4) (hR' L (by omega) Q hq2 ok)
    have h6 := Trio.six_of_ranks Q MM L n₀ lj ok hRk
    have hU : Generically fun c : Trio.SecVar Q (⌊a * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
        (MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ 2 ^ n₀ * Q * a + 2 ^ n₀ * Cu := by
      refine (hgen.comp' Sum.inl Sum.inl_injective).mono fun c hc => ?_
      have := secSum_le MM Q (⌊a * Q⌋₊ - L) lj c ((2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) / 2) (fun y => by
        have := hc n₀ lj y
        simp only [Nat.cast_pow, Nat.cast_ofNat] at this
        have e : 2 * ((2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) / 2) = 2 ^ n₀ * Q * a + 2 ^ n₀ * Cu := by ring
        rw [e]
        exact this)
      have e : 2 * ((2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) / 2) = (2 : ℝ) ^ n₀ * Q * a + 2 ^ n₀ * Cu := by ring
      rw [e] at this
      exact this
    have hC : Generically fun c : Trio.SecVar Q (⌊a * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
        g = b ∧ MM.T.bEGen < g → (MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ Cc := by
      by_cases h : g = b ∧ MM.T.bEGen < g
      · have := (hC' L (by omega) h.1 h.2).choose_spec Q hq3 ok
        refine this.mono fun c hc _ => ?_
        simp only [Cc, dif_pos h]; exact hc
      · exact generically_true.mono fun c _ hh => absurd hh h
    exact (h6.and (hU.and hC)).exists
  set n : ℕ → ℕ := fun Q => if h : 0 < Q ∧ q' ∣ Q then
    haveI : NeZero Q := ⟨h.1.ne'⟩
    MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj (key Q h.1 h.2).choose else 0
  have hn : ∀ Q (h : 0 < Q ∧ q' ∣ Q), n Q = (haveI : NeZero Q := ⟨h.1.ne'⟩
      MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj (key Q h.1 h.2).choose) := fun Q h => by
    simp only [n, dif_pos h]
  have hq' : 0 < q' := by positivity
  refine claim4_of_data MM.T MM.quarter_lt
    { leaf := hleaf
      g_le_b := MM.T.gGen_le_bGen hsc
      N := 2 ^ n₀
      N_pos := by positivity
      S := {Q | 0 < Q ∧ q' ∣ Q}
      S_unbounded := fun M => ⟨q' * (M + 1), ⟨by positivity, dvd_mul_right _ _⟩, by nlinarith⟩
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
