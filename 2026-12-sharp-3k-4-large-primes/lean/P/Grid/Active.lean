import P.Grid.Claim3MM

/-!
# Grid/Active — an active frequency on the run (gradientoverlap.md l.147–151)

"All three line coordinates are generically nonzero. Otherwise one list vanishes on the whole run in
every output and `N_P` is at most `dim W_X = O(1)` by injectivity on that list, contradicting (1). Also
at least one position on the run is generically active, meaning the evaluation on `P` is nonzero, by
the same argument."

`active_large`: for every large band `L`, admissible large `Q` and generic input, the extensions of
list `C` do not all vanish on the run: `evalSpace … 2 ≠ ⊥`, i.e. some multiplier `f ∈ P` and some
`s ∈ S` have `Y_C^f(s) ≠ 0`. Proof: otherwise `dim P ≤ dim W_C ≤ |C₀| − R ≤ L + M + 1`
(`finrank_multipliers_le`, `finrank_Wspace_le`), against claim (2) (`claim2_L`:
`dim P ≥ (4a − 1)Q − (M + 1 + L)`). This is step S1 of the separation route.
-/

open Finset Module MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- **an active frequency**: the extensions of list `C` do not all vanish on the run -/
theorem active_large (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      Generically (fun c => evalSpace Q R (digits MM Q) (inputsOf Q R (digits MM Q) c) 2 ≠ ⊥) := by
  set M := m₁ + m₂ + m₃
  refine ⟨2 * M, fun L hLM => ?_⟩
  set a := MM.T.A.mass
  have ha1 : 1 / 4 < a := MM.quarter_lt
  have h4a : 0 < 4 * a - 1 := by linarith
  refine ⟨12 * (M + 1), ⌈(2 * ((L : ℝ) + M + 1) + 1) / (4 * a - 1)⌉₊ + 1, by positivity, ?_⟩
  intro Q _ hadm hQ₀ R
  have hRdef : R = ⌊a * Q⌋₊ - L := rfl
  have hQ : 12 * (M + 1) ≤ Q := Nat.le_of_dvd hadm.1 hadm.2
  set X0 := digits MM Q
  have hQr : (12 * (M + 1) : ℝ) ≤ Q := by exact_mod_cast hQ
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
  have hR := small_of_big Q R X0 (digits_avoid MM Q) hbig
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
  have hadm' : Admissible (12 * (m₁ + m₂ + m₃ + 1)) Q := hadm
  refine ((generic_ne_zero_l Q R X0 2 hgood).and (claim2_L MM L hLM Q hadm')).mono
    fun c ⟨hc, h2⟩ hbot => ?_
  have hP := finrank_multipliers_le Q R X0 (inputsOf Q R X0 c) hR 2 hc
  rw [hbot, finrank_bot, zero_add] at hP
  have hW := finrank_Wspace_le Q R hRQ (X0 2) (hbig 2).le
  have hC2 : ((X0 2).card : ℝ) ≤ R + (L + M + 1) := by rw [hX2]; linarith
  have hPr : (finrank ℂ (multipliers Q R X0 (inputsOf Q R X0 c)) : ℝ) ≤ L + M + 1 := by
    have : finrank ℂ (multipliers Q R X0 (inputsOf Q R X0 c)) + R ≤ (X0 2).card := by omega
    have : (finrank ℂ (multipliers Q R X0 (inputsOf Q R X0 c)) : ℝ) + R ≤ (X0 2).card := by
      exact_mod_cast this
    linarith
  have eM : ((m₁ + m₂ + m₃ : ℕ) : ℝ) = (M : ℝ) := rfl
  have h2' := h2
  rw [eM] at h2'
  have hQbig : (2 * ((L : ℝ) + M + 1) + 1) / (4 * a - 1) < Q := by
    have h1 := Nat.le_ceil ((2 * ((L : ℝ) + M + 1) + 1) / (4 * a - 1))
    have h3 : ((⌈(2 * ((L : ℝ) + M + 1) + 1) / (4 * a - 1)⌉₊ + 1 : ℕ) : ℝ) ≤ Q := by
      exact_mod_cast hQ₀
    push_cast at h3
    linarith
  rw [div_lt_iff₀ h4a] at hQbig
  nlinarith

end Circle.Grid
