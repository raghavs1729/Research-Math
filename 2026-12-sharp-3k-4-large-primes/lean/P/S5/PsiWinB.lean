import P.S5.PsiWinA

/-!
# S5/PsiWinB — weight bounds for the terms of a principal Pfaffian of `ω̃`

With `kM = Kmax`: every term `x_u z^{kM − K}` of `ω̃_{vw}` has `ν_b ≥ (kM/2 − b_v) + (kM/2 − b_w)` and
`−ν_e ≥ (−kM/2 − 1/2 + e_v) + (−kM/2 − 1/2 + e_w)` (the latter by avoidance, `carry_bounds`), so by
`pf_weight` the same holds for the principal Pfaffians with the sums of these vertex weights.
-/

open Matrix Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

theorem lowF_mono {ν : (ZX m₁ m₂ m₃ →₀ ℕ) → ℝ} {h0 : ν 0 = 0}
    {hadd : ∀ c c', ν (c + c') = ν c + ν c'} {a a' : ℝ} {p : SZ m₁ m₂ m₃}
    (hp : (lowF ν h0 hadd).mem a p) (h : a' ≤ a) : (lowF ν h0 hadd).mem a' p :=
  fun c hc => h.trans (hp c hc)

theorem lowF_monomial {ν : (ZX m₁ m₂ m₃ →₀ ℕ) → ℝ} {h0 : ν 0 = 0}
    {hadd : ∀ c c', ν (c + c') = ν c + ν c'} (s : ZX m₁ m₂ m₃ →₀ ℕ) (r : ℂ) :
    (lowF ν h0 hadd).mem (ν s) (MvPolynomial.monomial s r) := by
  classical
  intro c hc
  have := MvPolynomial.support_monomial_subset hc
  rw [Finset.mem_singleton.mp this]

/-- the term `x_u z^n` -/
theorem term_eq (u : Idx m₁ m₂ m₃) (n : ℕ) :
    (MvPolynomial.X (some u) * MvPolynomial.X none ^ n : SZ m₁ m₂ m₃) =
      MvPolynomial.monomial (Finsupp.single (some u) 1 + Finsupp.single none n) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]

theorem nuW_term (p : Idx m₁ m₂ m₃ → ℝ) (u : Idx m₁ m₂ m₃) (n : ℕ) :
    nuW p (Finsupp.single (some u) 1 + Finsupp.single none n) = p u + n := by
  classical
  simp only [nuW, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq, if_false,
    if_true, Option.some.injEq]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, zero_add, add_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

variable (T : Trio m₁ m₂ m₃)

/-- lower weights: `ν_b` -/
def FB : WeightFilt (SZ m₁ m₂ m₃) := lowF (nuW T.startOf) (nuW_zero _) (nuW_add _)

/-- upper weights: `−ν_e` -/
def FE : WeightFilt (SZ m₁ m₂ m₃) :=
  lowF (fun c => -nuW T.endOf c) (by simp [nuW_zero]) (negNuW_add _)

theorem tauPoly_term_cases (u v w : Idx m₁ m₂ m₃) :
    MvPolynomial.X (some u) * tauPoly T u v w = 0 ∨ ∃ i j k,
      (MvPolynomial.X (some u) * tauPoly T u v w =
          MvPolynomial.monomial (Finsupp.single (some u) 1 +
            Finsupp.single none (kMax T - T.K i j k).toNat) 1 ∨
        MvPolynomial.X (some u) * tauPoly T u v w =
          -MvPolynomial.monomial (Finsupp.single (some u) 1 +
            Finsupp.single none (kMax T - T.K i j k).toNat) 1) ∧
      T.startOf u + T.startOf v + T.startOf w = T.A.b i + T.B.b j + T.C.b k ∧
      T.endOf u + T.endOf v + T.endOf w = T.A.e i + T.B.e j + T.C.e k := by
  rcases altExtendR_cases T (fun i j k => (MvPolynomial.X none : SZ m₁ m₂ m₃) ^
      (kMax T - T.K i j k).toNat) u v w with h | ⟨i, j, k, hv, hb, he⟩
  · left; rw [tauPoly, h, mul_zero]
  · right
    refine ⟨i, j, k, ?_, hb, he⟩
    rcases hv with hv | hv
    · left; rw [tauPoly, hv, term_eq]
    · right; rw [tauPoly, hv, mul_neg, term_eq]

theorem cast_toNat_kMax_sub (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    (((kMax T - T.K i j k).toNat : ℕ) : ℝ) = (kMax T : ℝ) - T.K i j k := by
  have h0 : 0 ≤ kMax T - T.K i j k := sub_nonneg.mpr (K_le_kMax T i j k)
  have := Int.toNat_of_nonneg h0
  exact_mod_cast this

/-- lower weight of the entries of `ω̃` -/
theorem omegaPoly_low (v w : Idx m₁ m₂ m₃) :
    (FB T).mem (((kMax T : ℝ) / 2 - T.startOf v) + ((kMax T : ℝ) / 2 - T.startOf w))
      (omegaPoly T v w) := by
  refine WeightFilt.sum_mem _ _ _ fun u _ => ?_
  rcases tauPoly_term_cases T u v w with h | ⟨i, j, k, hv, hb, -⟩
  · rw [h]; exact (FB T).zero_mem _
  · have hK : (T.K i j k : ℝ) ≤ T.A.b i + T.B.b j + T.C.b k := Int.floor_le _
    have hm : (FB T).mem (((kMax T : ℝ) / 2 - T.startOf v) + ((kMax T : ℝ) / 2 - T.startOf w))
        (MvPolynomial.monomial (Finsupp.single (some u) 1 +
          Finsupp.single none (kMax T - T.K i j k).toNat) (1 : ℂ)) := by
      refine lowF_mono (lowF_monomial _ _) ?_
      rw [nuW_term, cast_toNat_kMax_sub]
      linarith
    rcases hv with hv | hv
    · rw [hv]; exact hm
    · rw [hv]; exact (FB T).neg_mem hm

/-- upper weight of the entries of `ω̃` (avoidance) -/
theorem omegaPoly_up (hav : T.LiftAvoid) (v w : Idx m₁ m₂ m₃) :
    (FE T).mem ((-(kMax T : ℝ) / 2 - 1 / 2 + T.endOf v) + (-(kMax T : ℝ) / 2 - 1 / 2 + T.endOf w))
      (omegaPoly T v w) := by
  refine WeightFilt.sum_mem _ _ _ fun u _ => ?_
  rcases tauPoly_term_cases T u v w with h | ⟨i, j, k, hv, -, he⟩
  · rw [h]; exact (FE T).zero_mem _
  · have hK := (T.carry_bounds hav i j k).2.2
    have hm : (FE T).mem ((-(kMax T : ℝ) / 2 - 1 / 2 + T.endOf v) +
        (-(kMax T : ℝ) / 2 - 1 / 2 + T.endOf w))
        (MvPolynomial.monomial (Finsupp.single (some u) 1 +
          Finsupp.single none (kMax T - T.K i j k).toNat) (1 : ℂ)) := by
      refine lowF_mono (lowF_monomial _ _) ?_
      show _ ≤ -nuW T.endOf _
      rw [nuW_term, cast_toNat_kMax_sub]
      linarith
    rcases hv with hv | hv
    · rw [hv]; exact hm
    · rw [hv]; exact (FE T).neg_mem hm

/-- **weights of a principal Pfaffian of `ω̃`** -/
theorem pf_omegaPoly_bounds (hav : T.LiftAvoid) {m : ℕ} (e : Fin m → Idx m₁ m₂ m₃) :
    (∀ c ∈ (pf ((omegaPoly T).submatrix e e)).support,
      ∑ i, ((kMax T : ℝ) / 2 - T.startOf (e i)) ≤ nuW T.startOf c) ∧
    (∀ c ∈ (pf ((omegaPoly T).submatrix e e)).support,
      nuW T.endOf c ≤ -∑ i, (-(kMax T : ℝ) / 2 - 1 / 2 + T.endOf (e i))) := by
  refine ⟨pf_weight (FB T) _ (fun i => (kMax T : ℝ) / 2 - T.startOf (e i))
    fun i j _ => omegaPoly_low T (e i) (e j), fun c hc => ?_⟩
  have := pf_weight (FE T) _ (fun i => -(kMax T : ℝ) / 2 - 1 / 2 + T.endOf (e i))
    (fun i j _ => omegaPoly_up T hav (e i) (e j)) c hc
  simp only at this
  linarith

end Circle.S5
