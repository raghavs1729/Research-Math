import P.S3.OutputsGIsotropy
import P.S3.OutputsGDigits

/-!
# Circle.OGrid — Grid/Claim2 — BLUEPRINT B2.6 = claim (2) for a matched minimum

`claim2` is the statement of `Circle.claim2` (`B2Statements.lean`), proved from
`card_le_finrank_multipliers` (`Isotropy.lean`), the digit counts (`Digits.lean`), the digit avoidance
`digits_avoid` (from `LiftAvoid` through `carry_bounds`), and the genericity of `x_A ≠ 0` on `Ω`
(`exists_Wspace_ne_zero`, `Inj.lean`). Constants: `M = m₁+m₂+m₃`, `q₀ = 12(M+1)`, `L = 2M`,
`C = 3M + 1`.
-/

open Finset Module MvPolynomial

noncomputable section

namespace Circle.OGrid

variable {m₁ m₂ m₃ : ℕ}

theorem mem_listDigits {Q : ℕ} [NeZero Q] {m : ℕ} {X : ArcList m} {closed : Bool} {u : ZMod Q}
    (hu : u ∈ listDigits Q X closed) : ∃ i, ∃ U ∈ arcReps Q X closed i, (U : ZMod Q) = u := by
  rw [listDigits_eq, digitsOf, mem_biUnion] at hu
  obtain ⟨i, -, hi⟩ := hu
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hi
  exact ⟨i, U, hU, rfl⟩

/-- digit avoidance: closed digits on `A, B`, open digits on `C` -/
theorem digits_avoid (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] :
    ∀ u ∈ digits MM Q 0, ∀ v ∈ digits MM Q 1, ∀ w ∈ digits MM Q 2, u + v + w ≠ 0 := by
  intro u hu v hv w hw huvw
  simp only [digits, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hu hv hw
  obtain ⟨i, U, hU, rfl⟩ := mem_listDigits hu
  obtain ⟨j, V, hV, rfl⟩ := mem_listDigits hv
  obtain ⟨k, W, hW, rfl⟩ := mem_listDigits hw
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h0 : ((U + V + W : ℤ) : ZMod Q) = 0 := by push_cast; exact huvw
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  obtain ⟨u1, u2⟩ := le_of_mem_arcReps Q MM.T.A true hU
  obtain ⟨v1, v2⟩ := le_of_mem_arcReps Q MM.T.B true hV
  obtain ⟨w1, w2⟩ := lt_of_mem_arcReps_open Q MM.T.C hW
  obtain ⟨c1, -, c2⟩ := MM.T.carry_bounds MM.liftAvoid i j k
  have hn' : ((U + V + W : ℤ) : ℝ) = Q * n := by rw [hn]; push_cast; ring
  push_cast at hn'
  have hlo : (MM.T.K i j k : ℝ) < n := by
    by_contra h; push_neg at h; nlinarith
  have hhi : (n : ℝ) < MM.T.K i j k + 1 := by
    by_contra h; push_neg at h; nlinarith
  have a1 : MM.T.K i j k < n := by exact_mod_cast hlo
  have a2 : n < MM.T.K i j k + 1 := by exact_mod_cast hhi
  omega

theorem inputsOf_apply (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q))
    (c : (Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (X0 l) R))) → ℂ) (l : Fin 3) (s : ZMod Q) :
    inputsOf Q R X0 c l s =
      ∑ i, c ⟨l, i⟩ * ((Module.finBasis ℂ (Wspace Q (X0 l) R) i : Wspace Q (X0 l) R) :
        ZMod Q → ℂ) s := by
  simp only [inputsOf, Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem inputsOf_mem (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q))
    (c : (Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (X0 l) R))) → ℂ) (l : Fin 3) :
    inputsOf Q R X0 c l ∈ Wspace Q (X0 l) R := by
  simp only [inputsOf]; exact Submodule.coe_mem _

/-- generically, the first input does not vanish on `Ω` -/
theorem generic_ne_zero (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q))
    (hgood : ∀ n ∈ Omega Q R, ∃ w ∈ Wspace Q (X0 0) R, w n ≠ 0) :
    Generically (σ := Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (X0 l) R))) (K := ℂ)
      (fun c => ∀ s ∈ Omega Q R, inputsOf Q R X0 c 0 s ≠ 0) := by
  set β := Module.finBasis ℂ (Wspace Q (X0 0) R)
  let lin : ZMod Q → MvPolynomial (Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (X0 l) R))) ℂ :=
    fun s => ∑ i, X ⟨0, i⟩ * C (((β i : Wspace Q (X0 0) R) : ZMod Q → ℂ) s)
  have heval : ∀ c s, eval c (lin s) = inputsOf Q R X0 c 0 s := by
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
    have hβ : ∀ i, ((β i : Wspace Q (X0 0) R) : ZMod Q → ℂ) s = 0 := by
      intro i
      have := congrArg (eval (fun v => if v = ⟨0, i⟩ then (1 : ℂ) else 0)) hzero
      rw [map_zero] at this
      simpa [lin, Finset.sum_ite_eq', apply_ite] using this
    have := β.sum_repr ⟨w, hw⟩
    have h2 := congrArg (fun z : Wspace Q (X0 0) R => (z : ZMod Q → ℂ) s) this
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hβ, mul_zero, Finset.sum_const_zero] at h2
    exact h2.symm
  · intro c hc s hs
    rw [eval_prod, Finset.prod_ne_zero_iff] at hc
    rw [← heval]
    exact hc s (mem_filter.2 ⟨mem_univ _, hs⟩)

theorem runDigits_mem (Q : ℕ) [NeZero Q] {m : ℕ} (X : ArcList m) (closed : Bool) :
    ∀ d ∈ runDigits Q X closed 1, d ∈ listDigits Q X closed ∧ d + 1 ∈ listDigits Q X closed := by
  intro d hd
  rw [runDigits, digitsOf, mem_biUnion] at hd
  obtain ⟨i, -, hi⟩ := hd
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hi
  rw [mem_filter] at hU
  rw [listDigits_eq, digitsOf]
  refine ⟨mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨U, hU.1, rfl⟩⟩,
    mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨U + 1, by exact_mod_cast hU.2, by push_cast; rfl⟩⟩⟩

/-- the grid facts behind `claim2_L` (added in the port) -/
theorem claim2_facts (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (hL : 2 * (m₁ + m₂ + m₃) ≤ L) :
    ∀ Q, ∀ [NeZero Q], Admissible (12 * (m₁ + m₂ + m₃ + 1)) Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      R < Q ∧ (∀ l, R + (digits MM Q l).card ≤ Q) ∧
        ∀ n ∈ Omega Q R, ∃ w ∈ Wspace Q (digits MM Q 0) R, w n ≠ 0 := by
  set M := m₁ + m₂ + m₃
  intro Q _ hadm R
  have hRdef : R = ⌊MM.T.A.mass * Q⌋₊ - L := rfl
  have hLr : (2 * M : ℝ) ≤ L := by exact_mod_cast hL
  set a := MM.T.A.mass with ha
  set X0 := digits MM Q
  have hQ : 12 * (M + 1) ≤ Q := Nat.le_of_dvd hadm.1 hadm.2
  have hQr : (12 * (M + 1) : ℝ) ≤ Q := by exact_mod_cast hQ
  have ha1 : 1 / 4 < a := MM.quarter_lt
  have ha2 : a ≤ 1 / 3 := MM.le_third
  have hB : MM.T.B.mass = a := MM.balanced.1.symm
  have hC : MM.T.C.mass = a := MM.balanced.2.symm.trans MM.balanced.1.symm
  have hMr : ((m₁ : ℝ) + m₂ + m₃) = M := by simp [M]
  have hm₁ : (m₁ : ℝ) ≤ M := by exact_mod_cast (show m₁ ≤ M by omega)
  have hm₂ : (m₂ : ℝ) ≤ M := by exact_mod_cast (show m₂ ≤ M by omega)
  have hm₃ : (m₃ : ℝ) ≤ M := by exact_mod_cast (show m₃ ≤ M by omega)
  have hX0 : X0 0 = listDigits Q MM.T.A true := rfl
  have hX1 : X0 1 = listDigits Q MM.T.B true := rfl
  have hX2 : X0 2 = listDigits Q MM.T.C false := rfl
  have c0l := card_listDigits_ge Q MM.T.A true
  have c1l := card_listDigits_ge Q MM.T.B true
  have c2l := card_listDigits_ge Q MM.T.C false
  have c0u := card_listDigits_le Q MM.T.A true
  have c1u := card_listDigits_le Q MM.T.B true
  have c2u := card_listDigits_le Q MM.T.C false
  rw [hB] at c1l c1u
  rw [hC] at c2l c2u
  have haQ : 0 ≤ a * Q := by positivity
  have hfl1 : (⌊a * Q⌋₊ : ℝ) ≤ a * Q := Nat.floor_le haQ
  have hfl2 : a * Q - 1 < (⌊a * Q⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (a * Q); linarith
  have hRle : (R : ℝ) ≤ a * Q := by
    have : R ≤ ⌊a * Q⌋₊ := by omega
    exact (Nat.cast_le.2 this).trans hfl1
  have hRge : a * Q - 1 - L ≤ (R : ℝ) := by
    have : ⌊a * Q⌋₊ ≤ R + L := by omega
    have : (⌊a * Q⌋₊ : ℝ) ≤ R + L := by exact_mod_cast this
    linarith
  have hRQ : R < Q := by
    have : (R : ℝ) < Q := by nlinarith
    exact_mod_cast this
  have hsmall : ∀ l, R + (X0 l).card ≤ Q := by
    intro l
    have key : ∀ c : ℕ, (c : ℝ) ≤ Q * a + M → R + c ≤ Q := by
      intro c hc
      have : (R : ℝ) + c ≤ Q := by nlinarith
      exact_mod_cast this
    fin_cases l
    · exact key _ (by simp only [Fin.zero_eta, Fin.isValue]; rw [hX0]; linarith)
    · exact key _ (by simp only [Fin.mk_one, Fin.isValue]; rw [hX1]; linarith)
    · exact key _ (by simp only [Fin.reduceFinMk, Fin.isValue]; rw [hX2]; linarith)
  -- consecutive digits of `A`
  have hD := runDigits_mem Q MM.T.A true
  have hDcard : R ≤ (runDigits Q MM.T.A true 1).card := by
    have hc := card_runDigits_ge Q MM.T.A true 1
    rcases le_or_gt ⌊a * Q⌋₊ L with h | h
    · have : R = 0 := by omega
      omega
    · have : (R : ℝ) = ⌊a * Q⌋₊ - L := by
        rw [hRdef]; push_cast [h.le]; ring
      have : (R : ℝ) ≤ (runDigits Q MM.T.A true 1).card := by
        push_cast at hc; nlinarith
      exact_mod_cast this
  have hne : (X0 0).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (X0 0).card := by rw [hX0]; nlinarith
    exact_mod_cast this
  have hgood : ∀ n ∈ Omega Q R, ∃ w ∈ Wspace Q (X0 0) R, w n ≠ 0 := fun n hn =>
    exists_Wspace_ne_zero Q R (X0 0) _ hne hD hDcard hRQ n hn
  exact ⟨hRQ, hsmall, hgood⟩

/-- **claim (2)** for every `L ≥ 2(m₁+m₂+m₃)`, with `q₀ = 12(M+1)` and `C = M + 1 + L` -/
theorem claim2_L (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (hL : 2 * (m₁ + m₂ + m₃) ≤ L) :
    ∀ Q, ∀ [NeZero Q], Admissible (12 * (m₁ + m₂ + m₃ + 1)) Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      Generically (fun c => (4 * MM.T.A.mass - 1) * Q - ((m₁ + m₂ + m₃ : ℕ) + 1 + L : ℝ) ≤
        finrank ℂ (multipliers Q R (digits MM Q) (inputsOf Q R (digits MM Q) c))) := by
  set M := m₁ + m₂ + m₃
  intro Q _ hadm R
  have hRdef : R = ⌊MM.T.A.mass * Q⌋₊ - L := rfl
  have hLr : (2 * M : ℝ) ≤ L := by exact_mod_cast hL
  set a := MM.T.A.mass with ha
  set X0 := digits MM Q
  have hQ : 12 * (M + 1) ≤ Q := Nat.le_of_dvd hadm.1 hadm.2
  have hQr : (12 * (M + 1) : ℝ) ≤ Q := by exact_mod_cast hQ
  have ha1 : 1 / 4 < a := MM.quarter_lt
  have ha2 : a ≤ 1 / 3 := MM.le_third
  have hB : MM.T.B.mass = a := MM.balanced.1.symm
  have hC : MM.T.C.mass = a := MM.balanced.2.symm.trans MM.balanced.1.symm
  have hMr : ((m₁ : ℝ) + m₂ + m₃) = M := by simp [M]
  have hm₁ : (m₁ : ℝ) ≤ M := by exact_mod_cast (show m₁ ≤ M by omega)
  have hm₂ : (m₂ : ℝ) ≤ M := by exact_mod_cast (show m₂ ≤ M by omega)
  have hm₃ : (m₃ : ℝ) ≤ M := by exact_mod_cast (show m₃ ≤ M by omega)
  have hX0 : X0 0 = listDigits Q MM.T.A true := rfl
  have hX1 : X0 1 = listDigits Q MM.T.B true := rfl
  have hX2 : X0 2 = listDigits Q MM.T.C false := rfl
  have c0l := card_listDigits_ge Q MM.T.A true
  have c1l := card_listDigits_ge Q MM.T.B true
  have c2l := card_listDigits_ge Q MM.T.C false
  have c0u := card_listDigits_le Q MM.T.A true
  have c1u := card_listDigits_le Q MM.T.B true
  have c2u := card_listDigits_le Q MM.T.C false
  rw [hB] at c1l c1u
  rw [hC] at c2l c2u
  have haQ : 0 ≤ a * Q := by positivity
  have hfl1 : (⌊a * Q⌋₊ : ℝ) ≤ a * Q := Nat.floor_le haQ
  have hfl2 : a * Q - 1 < (⌊a * Q⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (a * Q); linarith
  have hRle : (R : ℝ) ≤ a * Q := by
    have : R ≤ ⌊a * Q⌋₊ := by omega
    exact (Nat.cast_le.2 this).trans hfl1
  have hRge : a * Q - 1 - L ≤ (R : ℝ) := by
    have : ⌊a * Q⌋₊ ≤ R + L := by omega
    have : (⌊a * Q⌋₊ : ℝ) ≤ R + L := by exact_mod_cast this
    linarith
  have hRQ : R < Q := by
    have : (R : ℝ) < Q := by nlinarith
    exact_mod_cast this
  have hsmall : ∀ l, R + (X0 l).card ≤ Q := by
    intro l
    have key : ∀ c : ℕ, (c : ℝ) ≤ Q * a + M → R + c ≤ Q := by
      intro c hc
      have : (R : ℝ) + c ≤ Q := by nlinarith
      exact_mod_cast this
    fin_cases l
    · exact key _ (by simp only [Fin.zero_eta, Fin.isValue]; rw [hX0]; linarith)
    · exact key _ (by simp only [Fin.mk_one, Fin.isValue]; rw [hX1]; linarith)
    · exact key _ (by simp only [Fin.reduceFinMk, Fin.isValue]; rw [hX2]; linarith)
  -- consecutive digits of `A`
  have hD := runDigits_mem Q MM.T.A true
  have hDcard : R ≤ (runDigits Q MM.T.A true 1).card := by
    have hc := card_runDigits_ge Q MM.T.A true 1
    rcases le_or_gt ⌊a * Q⌋₊ L with h | h
    · have : R = 0 := by omega
      omega
    · have : (R : ℝ) = ⌊a * Q⌋₊ - L := by
        rw [hRdef]; push_cast [h.le]; ring
      have : (R : ℝ) ≤ (runDigits Q MM.T.A true 1).card := by
        push_cast at hc; nlinarith
      exact_mod_cast this
  have hne : (X0 0).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (X0 0).card := by rw [hX0]; nlinarith
    exact_mod_cast this
  have hgood : ∀ n ∈ Omega Q R, ∃ w ∈ Wspace Q (X0 0) R, w n ≠ 0 := fun n hn =>
    exists_Wspace_ne_zero Q R (X0 0) _ hne hD hDcard hRQ n hn
  refine (generic_ne_zero Q R X0 hgood).mono fun c hc => ?_
  have main := card_le_finrank_multipliers Q R (inputsOf Q R X0 c) X0 (digits_avoid MM Q) hsmall
    (inputsOf_mem Q R X0 c) hc
  have main' : ((X0 0).card : ℝ) + (X0 1).card + (X0 2).card ≤
      finrank ℂ (multipliers Q R X0 (inputsOf Q R X0 c)) + ((Q : ℝ) - R) := by
    rw [← Nat.cast_sub hRQ.le]; exact_mod_cast main
  rw [hX0, hX1, hX2] at main'
  push_cast
  nlinarith

/-- **B2.6 = claim (2)** (statement of `Circle.claim2`) -/
theorem claim2 (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ (q₀ L : ℕ) (C : ℝ), ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      Generically (fun c => (4 * MM.T.A.mass - 1) * Q - C ≤
        finrank ℂ (multipliers Q R (digits MM Q) (inputsOf Q R (digits MM Q) c))) :=
  ⟨_, _, _, claim2_L MM (2 * (m₁ + m₂ + m₃)) le_rfl⟩

end Circle.OGrid
