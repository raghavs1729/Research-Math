import P.S45.PIntFinal
import P.S45.PIntFrameMul
import P.S45.OnePoleDefs0

/-!
# S45/PIntS0 — block S0 of the one-pole grid: at most simple poles at the points of `𝒮 ∪ {0}`

`simplePoleS0 : Sep.SimplePoleS0`. At a valuation centred at `T_{n₀}`, `n₀ ∈ {0..⌊aQ⌋ − L}`: `GridData` gives
`G A = π d`, `π ∈ {1, T − ζ^{n₀}}`, `d` a unit; `integral_frame_mul` with the trivial frame gives
`w(π d λ_s(Y)) ≤ 1`. Setup lines are those of `PInt.integralOffS0_of` (case `w(T) = 1`).
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option linter.ambiguousOpen false
set_option linter.deprecated false
set_option linter.style.haveILetI false

namespace Circle

namespace S45

namespace PInt

open Sep LaurentPolynomial

variable {m₁ m₂ m₃ : ℕ}

/-- **block S0 from its pieces** -/
theorem simplePoleS0_of (hG : GridData) (hD : PDerExists) (hE : EigenRoot) (hK : KerA) (hJ : JacA) :
    SimplePoleS0 := by
  classical
  intro m₁ m₂ m₃ MM S3 ED L dF
  obtain ⟨q₀, Q₀, hq₀, H⟩ := hG MM
  refine ⟨q₀, Q₀, hq₀, fun Q _ hQ hadm k c Y hc hband hY hsec Ω _ ι ψb hψ Γ _ w hw n₀ hn₀mem hlt s hs => ?_⟩
  obtain ⟨Bz, Ez, hdig, -, -, hn⟩ := H Q hQ hadm
  let wF : Valuation ((FTA m₁ m₂ m₃)) Γ := w.comap ι
  have hwF : ∀ x : Fp m₁ m₂ m₃, wF (cF x) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero]; exact zero_le_one
    · exact (hw x hx).le
  have hwv : ∀ f : (FTA m₁ m₂ m₃), w (ι f) = wF f := fun f => rfl
  have hT0 : (TF : (FTA m₁ m₂ m₃)) ≠ 0 := TF_ne_zero
  have hsecT : ∀ a, substA MM.T Q clA (Y a) =
      ∑ u ∈ MM.T.digitsOfArc Q clA a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * (TF : (FTA m₁ m₂ m₃)) ^ u :=
    fun a => hsec a
  have hlt0 : wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n₀)) < 1 := hlt
  have hprim0 : IsPrimitiveRoot (zeta Q) Q := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
  have hζ00 : zeta Q ≠ 0 := hprim0.ne_zero (NeZero.ne Q)
  have hcC0 : ∀ z : ℂ, z ≠ 0 → wF (cC z) = 1 := fun z hz =>
    val_cF wF hwF ((map_ne_zero (algebraMap ℂ (Fp m₁ m₂ m₃))).2 hz)
  have heq' : wF TF = 1 := by
    have e : (TF : (FTA m₁ m₂ m₃)) = cC (zeta Q ^ n₀) + (TF - cC (zeta Q ^ n₀)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left wF (by rw [hcC0 _ (pow_ne_zero _ hζ00)]; exact hlt0),
      hcC0 _ (pow_ne_zero _ hζ00)]
  have hTk : ∀ k : ℤ, wF ((TF : (FTA m₁ m₂ m₃)) ^ k) = 1 := fun k => by rw [map_zpow₀, heq', one_zpow]
  set N := ⌊MM.T.A.mass * Q⌋₊ with hN
  have hNQ : N ≤ Q := by
    refine Nat.floor_le_of_le ?_
    have h3 := MM.le_third
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    nlinarith
  have hprim : IsPrimitiveRoot (zeta Q) Q := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
  have hcC : ∀ z : ℂ, z ≠ 0 → wF (cC z) = 1 := fun z hz =>
    val_cF wF hwF ((map_ne_zero (algebraMap ℂ (Fp m₁ m₂ m₃))).2 hz)
  have hζ0 : zeta Q ≠ 0 := hprim.ne_zero (NeZero.ne Q)
  have hlinle : ∀ n : ℕ, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) ≤ 1 := fun n => by
    refine le_trans (Valuation.map_sub wF _ _) (max_le heq'.le ?_)
    exact (hcC _ (pow_ne_zero _ hζ0)).le
  have hsub1 : ∀ a, wF (substA MM.T Q clA (Y a)) ≤ 1 := fun a => by
    rw [hsecT]
    exact sum_dig_le wF hwF _ _ _ fun u _ => (hTk u).le
  -- the unit part of the determinants
  have hdd : ∀ (n₀ : ℕ) (c' : Fp m₁ m₂ m₃) (k' : ℤ) (e : ℕ → ℕ), c' ≠ 0 →
      (∀ n ∈ (Finset.range N).erase n₀, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1) →
      wF ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.C c' * LaurentPolynomial.T k' *
        ∏ n ∈ (Finset.range N).erase n₀, linF m₁ m₂ m₃ Q n ^ e n)) = 1 := by
    intro n₀ c' k' e hc' hunit
    rw [map_mul, map_mul, map_mul, map_mul, ← cF_eq, val_cF wF hwF hc', ← TF_zpow, hTk, one_mul, one_mul,
      map_prod, map_prod]
    refine Finset.prod_eq_one fun n hn' => ?_
    rw [map_pow, map_pow, alg_linF, hunit n hn', one_pow]
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hNltQ : N < Q := by
    have h3 := MM.le_third
    have h4 := MM.quarter_lt
    have h1 : (N : ℝ) ≤ MM.T.A.mass * Q := Nat.floor_le (by nlinarith)
    have : (N : ℝ) < Q := by nlinarith
    exact_mod_cast this
  have hn₀N : n₀ ≤ N := (Finset.mem_Icc.1 hn₀mem).2.trans (Nat.sub_le _ _)
  have hn₀Q : n₀ < Q := lt_of_le_of_lt hn₀N hNltQ
  set lin : (FTA m₁ m₂ m₃) := TF - cC (zeta Q ^ n₀) with hlin
  have hlin0 : lin ≠ 0 := linA_ne_zero _
  have hunit : ∀ n ∈ (Finset.range N).erase n₀, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1 := by
    intro n hn'
    obtain ⟨hnn, hnN⟩ := Finset.mem_erase.1 hn'
    rw [Finset.mem_range] at hnN
    have hzz : zeta Q ^ n₀ - zeta Q ^ n ≠ 0 := by
      intro h0
      exact hnn (hprim.pow_inj (by omega) (by omega) (sub_eq_zero.1 h0).symm)
    have e : (TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n) = cC (zeta Q ^ n₀ - zeta Q ^ n) + lin := by
      rw [hlin, map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left wF (by rw [hcC _ hzz]; exact hlt0), hcC _ hzz]
  obtain ⟨A, π, c', k', e, hGA, hc', hπ⟩ := hn n₀
  set dd : (LaurentPolynomial (Fp m₁ m₂ m₃)) := LaurentPolynomial.C c' * LaurentPolynomial.T k' *
    ∏ n ∈ (Finset.range N).erase n₀, linF m₁ m₂ m₃ Q n ^ e n with hddef
  have hπ0 : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π ≠ 0 := by
    rcases hπ with h1 | ⟨_, h1⟩
    · rw [h1, map_one]; exact one_ne_zero
    · rw [h1, alg_linF]; exact hlin0
  have hdd1 : wF ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd) = 1 := hdd n₀ c' k' e hc' hunit
  have hdd0 : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd ≠ 0 := fun h0 => by rw [h0, map_zero] at hdd1; exact zero_ne_one hdd1
  have hmain := integral_frame_mul hD hE hK hJ MM.T ED Q clA Y hY Ω ι ψb hψ Γ w hw
    (fun _ => 1) (fun _ => one_ne_zero) (fun δ hδ c' _ => hδ.one c')
    (A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))) ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (π * dd)) ?_ ?_ ?_ ?_ s hs
  · have h2 : w (ι ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)) * w (ψb (lamHat ED s Y)) ≤ 1 := by
      have h3 := hmain
      rw [map_mul (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))), map_mul ι, map_mul w, map_mul w, hwv ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd), hdd1, mul_one] at h3
      exact h3
    rw [map_mul]
    rcases hπ with h1 | ⟨_, h1⟩
    · rw [h1, map_one, map_one, map_one, one_mul] at h2
      exact mul_le_one' hlt0.le h2
    · rw [h1, alg_linF] at h2
      exact h2
  · have h1 := frame_map MM.T Q clA A _ hGA
    rw [← h1]
    congr 1
    ext a b
    simp only [Matrix.of_apply, one_mul]
  · intro a b
    rw [hwv, Matrix.map_apply]
    exact val_alg_le wF hwF _ fun k _ => (hTk k).le
  · rw [map_mul]
    exact mul_ne_zero hπ0 hdd0
  · intro a
    rw [one_mul, hwv]
    exact hsub1 a

/-- **block S0**: at most simple poles at the points of `𝒮 ∪ {0}` -/
theorem simplePoleS0 : SimplePoleS0 := simplePoleS0_of gridData pDerExists eigenRoot kerA jacA

end PInt

end S45

end Circle

#print axioms Circle.S45.PInt.simplePoleS0
