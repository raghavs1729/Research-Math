import P.Grid.Claim3
import P.Grid.TwoSevenths
import P.Grid.Simultaneous

/-!
# Grid/Claim3MM — claim (3) for a matched minimum from the no-unit property; `a ≤ 2/7`

`NoUnitLarge MM`: for every large `L`, at generic inputs no coordinate unit lies in `U²` (list `C`),
which is the first half of `noUnit_and_eight` (B2.12) in the form with a common `L` and a positive
`q₀`. From it: `Claim3Large MM` (`claim3Large_of_noUnit`) with
`C = M² + 2(L + M + 1)`, `M = m₁+m₂+m₃` (each list has at most `mₗ` run ends; `|C₀| − R ≤ L + M + 1`),
hence `a ≤ 2/7` (`mass_le_two_sevenths_of_noUnit`).
-/

open Finset Module MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- generically, input `l` does not vanish on `Ω` -/
theorem generic_ne_zero_l (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (l : Fin 3)
    (hgood : ∀ n ∈ Omega Q R, ∃ w ∈ Wspace Q (X0 l) R, w n ≠ 0) :
    Generically (σ := Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (X0 l) R))) (K := ℂ)
      (fun c => ∀ s ∈ Omega Q R, inputsOf Q R X0 c l s ≠ 0) := by
  set β := Module.finBasis ℂ (Wspace Q (X0 l) R)
  let lin : ZMod Q → MvPolynomial (Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (X0 l) R))) ℂ :=
    fun s => ∑ i, X ⟨l, i⟩ * C (((β i : Wspace Q (X0 l) R) : ZMod Q → ℂ) s)
  have heval : ∀ c s, eval c (lin s) = inputsOf Q R X0 c l s := by
    intro c s
    rw [inputsOf_apply]
    simp [lin, β]
  refine ⟨∏ s ∈ univ.filter (· ∈ Omega Q R), lin s, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro s hs
    have hs : s ∈ Omega Q R := (mem_filter.1 hs).2
    obtain ⟨w, hw, hwn⟩ := hgood s hs
    intro hzero
    apply hwn
    have hβ : ∀ i, ((β i : Wspace Q (X0 l) R) : ZMod Q → ℂ) s = 0 := by
      intro i
      have := congrArg (eval (fun v => if v = ⟨l, i⟩ then (1 : ℂ) else 0)) hzero
      rw [map_zero] at this
      simpa [lin, Finset.sum_ite_eq', apply_ite] using this
    have := β.sum_repr ⟨w, hw⟩
    have h2 := congrArg (fun z : Wspace Q (X0 l) R => (z : ZMod Q → ℂ) s) this
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hβ, mul_zero, Finset.sum_const_zero] at h2
    exact h2.symm
  · intro c hc s hs
    rw [eval_prod, Finset.prod_ne_zero_iff] at hc
    rw [← heval]
    exact hc s (mem_filter.2 ⟨mem_univ _, hs⟩)

/-- each arc has one last digit -/
theorem card_ends_le (Q : ℕ) [NeZero Q] {m : ℕ} (X : ArcList m) (closed : Bool) :
    (ends Q (listDigits Q X closed)).card ≤ m := by
  have hsub : ends Q (listDigits Q X closed) ⊆
      univ.image (fun i => ((hi Q X closed i : ℤ) : ZMod Q)) := by
    intro d hd
    obtain ⟨hdX, hd1⟩ := mem_filter.1 hd
    obtain ⟨i, U, hU, rfl⟩ := mem_listDigits hdX
    refine mem_image.2 ⟨i, mem_univ _, ?_⟩
    have hU' := hU
    rw [arcReps_eq, mem_Icc] at hU'
    by_contra hne
    have hlt : U < hi Q X closed i := lt_of_le_of_ne hU'.2 (fun h => hne (by rw [h]))
    apply hd1
    have : U + 1 ∈ arcReps Q X closed i := by rw [arcReps_eq, mem_Icc]; omega
    have := mem_listDigits_of Q X closed this
    push_cast at this
    exact this
  calc _ ≤ _ := card_le_card hsub
    _ ≤ univ.card := card_image_le
    _ = m := by simp

/-- the no-unit property (first half of B2.12) for every large `L`, positive denominator -/
def NoUnitLarge (MM : MatchedMinimum m₁ m₂ m₃) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
    let R := ⌊MM.T.A.mass * Q⌋₊ - L
    Generically (fun c => ∀ s : Srun Q R,
      Pi.single s (1 : ℂ) ∉ evalSquare Q R (digits MM Q) (inputsOf Q R (digits MM Q) c) 2)

theorem claim3Large_of_noUnit (MM : MatchedMinimum m₁ m₂ m₃) (h : NoUnitLarge MM) :
    Claim3Large MM := by
  set M := m₁ + m₂ + m₃
  obtain ⟨L₀, hL₀⟩ := h
  refine ⟨max L₀ (2 * M), fun L hL => ?_⟩
  obtain ⟨q₁, hq₁, hnu⟩ := hL₀ L (le_of_max_le_left hL)
  have hLM : 2 * M ≤ L := le_of_max_le_right hL
  refine ⟨12 * (M + 1) * q₁, ((M ^ 2 + 2 * (L + M + 1) : ℕ) : ℝ), by positivity, ?_⟩
  intro Q _ hadm R
  have hRdef : R = ⌊MM.T.A.mass * Q⌋₊ - L := rfl
  have hadm1 : Admissible q₁ Q := ⟨hadm.1, dvd_trans ⟨12 * (M + 1), by ring⟩ hadm.2⟩
  have hQ : 12 * (M + 1) ≤ Q :=
    Nat.le_of_dvd hadm.1 (dvd_trans ⟨q₁, rfl⟩ hadm.2)
  set a := MM.T.A.mass
  set X0 := digits MM Q
  have hQr : (12 * (M + 1) : ℝ) ≤ Q := by exact_mod_cast hQ
  have ha1 : 1 / 4 < a := MM.quarter_lt
  have ha2 : a ≤ 1 / 3 := MM.le_third
  have hB : MM.T.B.mass = a := MM.balanced.1.symm
  have hC : MM.T.C.mass = a := MM.balanced.2.symm.trans MM.balanced.1.symm
  have hm₁ : (m₁ : ℝ) ≤ M := by exact_mod_cast (show m₁ ≤ M by omega)
  have hm₂ : (m₂ : ℝ) ≤ M := by exact_mod_cast (show m₂ ≤ M by omega)
  have hm₃ : (m₃ : ℝ) ≤ M := by exact_mod_cast (show m₃ ≤ M by omega)
  have hM6 : (6 : ℝ) ≤ M := by
    have := MM.counts; exact_mod_cast (show 6 ≤ M by omega)
  have hLr : (2 * M : ℝ) ≤ L := by exact_mod_cast hLM
  have hX0 : X0 0 = listDigits Q MM.T.A true := rfl
  have hX1 : X0 1 = listDigits Q MM.T.B true := rfl
  have hX2 : X0 2 = listDigits Q MM.T.C false := rfl
  have c0l := card_listDigits_ge Q MM.T.A true
  have c1l := card_listDigits_ge Q MM.T.B true
  have c2l := card_listDigits_ge Q MM.T.C false
  have c2u := card_listDigits_le Q MM.T.C false
  rw [hB] at c1l
  rw [hC] at c2l c2u
  have haQ : 0 ≤ a * Q := by positivity
  have hfl1 : (⌊a * Q⌋₊ : ℝ) ≤ a * Q := Nat.floor_le haQ
  have hfl2 : a * Q - 1 < (⌊a * Q⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (a * Q); linarith
  -- `R = 0` or `R ≤ aQ − L`
  have hRcase : R = 0 ∨ (R : ℝ) ≤ a * Q - L := by
    rcases le_or_gt ⌊a * Q⌋₊ L with h | h
    · left; omega
    · right
      have : (R : ℝ) = ⌊a * Q⌋₊ - L := by rw [hRdef]; push_cast [h.le]; ring
      linarith
  have hRge : a * Q - 1 - L ≤ (R : ℝ) := by
    have : ⌊a * Q⌋₊ ≤ R + L := by omega
    have : (⌊a * Q⌋₊ : ℝ) ≤ R + L := by exact_mod_cast this
    linarith
  have hRle : (R : ℝ) ≤ a * Q := by
    rcases hRcase with h | h
    · rw [h]; simp; positivity
    · linarith
  have hRQ : R < Q := by
    have : (R : ℝ) < Q := by nlinarith
    exact_mod_cast this
  have hbig : ∀ l, R < (X0 l).card := by
    intro l
    have key : ∀ c : ℕ, Q * a - M ≤ (c : ℝ) → R < c := by
      intro c hc
      rcases hRcase with h | h
      · rw [h]
        have : (0 : ℝ) < c := by nlinarith
        exact_mod_cast this
      · have : (R : ℝ) < c := by linarith
        exact_mod_cast this
    fin_cases l
    · exact key _ (by simp only [Fin.zero_eta, Fin.isValue]; rw [hX0]; linarith)
    · exact key _ (by simp only [Fin.mk_one, Fin.isValue]; rw [hX1]; linarith)
    · exact key _ (by simp only [Fin.reduceFinMk, Fin.isValue]; rw [hX2]; linarith)
  -- consecutive digits of `C`
  have hD := runDigits_mem Q MM.T.C false
  have hDcard : R ≤ (runDigits Q MM.T.C false 1).card := by
    have hc := card_runDigits_ge Q MM.T.C false 1
    rw [hC] at hc
    rcases hRcase with h | h
    · rw [h]; exact Nat.zero_le _
    · have : (R : ℝ) ≤ (runDigits Q MM.T.C false 1).card := by push_cast at hc; nlinarith
      exact_mod_cast this
  have hne : (X0 2).Nonempty := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) (hbig 2))
  have hgood : ∀ n ∈ Omega Q R, ∃ w ∈ Wspace Q (X0 2) R, w n ≠ 0 := fun n hn =>
    exists_Wspace_ne_zero Q R (X0 2) _ hne hD hDcard hRQ n hn
  refine ((generic_ne_zero_l Q R X0 2 hgood).and (hnu Q hadm1)).mono fun c ⟨hc, hu⟩ => ?_
  have main := two_finrank_le_of_noUnit Q R X0 (inputsOf Q R X0 c) (digits_avoid MM Q) hbig hRQ 2
    hc hu
  have hends : ∑ l, (ends Q (X0 l)).card ≤ M := by
    rw [Fin.sum_univ_three]
    have := card_ends_le Q MM.T.A true
    have := card_ends_le Q MM.T.B true
    have := card_ends_le Q MM.T.C false
    rw [hX0, hX1, hX2]; omega
  have hC2 : (X0 2).card ≤ R + (L + M + 1) := by
    have : ((X0 2).card : ℝ) ≤ R + (L + M + 1) := by rw [hX2]; linarith
    exact_mod_cast this
  have hsq : (∑ l, (ends Q (X0 l)).card) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hends 2
  have : 2 * finrank ℂ (multipliers Q R X0 (inputsOf Q R X0 c)) ≤
      R + (M ^ 2 + 2 * (L + M + 1)) := by omega
  exact_mod_cast this

/-- **`a ≤ 2/7` from the no-unit property** -/
theorem mass_le_two_sevenths_of_noUnit (MM : MatchedMinimum m₁ m₂ m₃) (h : NoUnitLarge MM) :
    MM.T.A.mass ≤ 2 / 7 :=
  mass_le_two_sevenths_of MM (claim3Large_of_noUnit MM h)

end Circle.Grid
