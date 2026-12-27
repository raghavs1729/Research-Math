import P.QD.Zeros
import P.QD.Norm

/-!
# QD/NormZeros — Q30 with the step "Zeros of `L̂`" proved

`NormSpecZInput` is `NormSpecInput` (`QD/Norm`) with the polynomial `f` no longer abstract: it is `L̂(·, p₀)`, i.e.
the substitution `QC.subst0 QM.T Q L` (`L(T^Q, G(T)ᵗ p)` over `ℂ[p]`) specialized at `p₀` (`specP p₀`) and
multiplied by a power of `T` so that `0` is not a root. What remains named: for `p₀` outside a proper Zariski-closed
set, `L̂(·, p₀)` divides `N(·, p₀)^b` with a cofactor regular at its roots ("Divisibility"), and `N(·, p₀)` has at
most `aQ + |Δ| ε Q + C` poles on `ℙ¹` ("Poles of `N`"), with `N` the norm of the section of `lem:w3-section` (c).

Proved: `normSpec_of_Z : NormSpecZInput → NormSpecInput`, from the extreme exponents (`QD/Zeros`: the degree of
`L̂(·, p₀)` is `Q w(L) + O(1)` for generic `p₀`); hence Q30 in its corrected form (`normEstimate_of_Z`).
-/

open MvPolynomial LaurentPolynomial

noncomputable section

namespace Circle.QD

open QC

variable {m₁ m₂ m₃ : ℕ}

local notation "R₀" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- specialization of the parameters `p ↦ p₀` -/
def specP (p₀ : Idx m₁ m₂ m₃ → ℂ) : LaurentPolynomial R₀ →+* LaurentPolynomial ℂ :=
  AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval p₀)

theorem coeff_specP (p₀ : Idx m₁ m₂ m₃ → ℂ) (F : LaurentPolynomial R₀) (k : ℤ) :
    (specP p₀ F).coeff k = MvPolynomial.eval p₀ (F.coeff k) := by
  simp [specP]

theorem win_specP {a b : ℤ} {F : LaurentPolynomial R₀} (h : Win a b F) (p₀ : Idx m₁ m₂ m₃ → ℂ) :
    Win a b (specP p₀ F) := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  refine h k (Finsupp.mem_support_iff.2 fun h0 => hk ?_)
  show (specP p₀ F).coeff k = 0
  rw [coeff_specP]
  exact (congrArg _ h0).trans (map_zero _)

/-- a Laurent polynomial with exponents in `[m, M]` and nonzero extreme coefficients is `T^m f₀` with
`f₀(0) ≠ 0` and `deg f₀ = M − m` -/
theorem exists_poly_of_win {F : LaurentPolynomial ℂ} {m M : ℤ} (h : Win m M F) (hM : F.coeff M ≠ 0)
    (hm : F.coeff m ≠ 0) : ∃ f₀ : Polynomial ℂ, f₀.eval 0 ≠ 0 ∧ f₀.natDegree = (M - m).toNat ∧
      Polynomial.toLaurent f₀ = LaurentPolynomial.T (-m) * F := by
  classical
  have hmM : m ≤ M := by
    by_contra hlt
    exact hM (h.coeff_eq_zero_of_gt (by omega))
  set G := LaurentPolynomial.T (-m) * F
  have hG : Win 0 (M - m) G := by
    have := (Win.T (R := ℂ) (-m)).mul h
    exact this.mono (by omega) (by omega)
  have hGc : ∀ k, G.coeff k = F.coeff (k + m) := by
    intro k
    have := coeff_C_mul_T' (1 : ℂ) (-m) (-m)
    rw [show k = -m + (k + m) by ring]
    have e : G = LaurentPolynomial.T (-m) * F := rfl
    rw [e, ← single_eq_C_mul_T] at *
    simp only [one_mul] at this
    rw [show (LaurentPolynomial.T (-m) : LaurentPolynomial ℂ) = AddMonoidAlgebra.single (-m) 1 from rfl,
      AddMonoidAlgebra.coeff_single_mul_add, one_mul]
    congr 1; ring
  set N := (M - m).toNat
  set f₀ : Polynomial ℂ := ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (G.coeff k)
  have hf₀c : ∀ k : ℕ, f₀.coeff k = if k ≤ N then G.coeff k else 0 := by
    intro k
    simp only [f₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hN : (N : ℤ) = M - m := Int.toNat_of_nonneg (by omega)
  refine ⟨f₀, ?_, ?_, ?_⟩
  · rw [← Polynomial.coeff_zero_eq_eval_zero, hf₀c, if_pos (Nat.zero_le _), hGc, Nat.cast_zero, zero_add]
    exact hm
  · apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hf₀c, if_neg (by exact_mod_cast (not_le.2 hk))]
    · rw [hf₀c, if_pos le_rfl, hGc, hN, sub_add_cancel]
      exact hM
  · apply LaurentPolynomial.ext
    intro k
    simp only [f₀, map_sum, Polynomial.toLaurent_C_mul_T]
    have hs : (∑ j ∈ Finset.range (N + 1), LaurentPolynomial.C (G.coeff j) *
        LaurentPolynomial.T (j : ℤ)).coeff k = ∑ j ∈ Finset.range (N + 1),
          (LaurentPolynomial.C (G.coeff j) * LaurentPolynomial.T (j : ℤ)).coeff k := by
      rw [AddMonoidAlgebra.coeff_sum]; simp
    rw [hs]
    have e : ∀ j ∈ Finset.range (N + 1), (LaurentPolynomial.C (G.coeff j) *
        LaurentPolynomial.T (j : ℤ)).coeff k = if (j : ℤ) = k then G.coeff j else 0 :=
      fun j _ => coeff_C_mul_T' _ _ _
    rw [Finset.sum_congr rfl e]
    by_cases hk : 0 ≤ k ∧ k ≤ M - m
    · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, (k' : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk.1⟩
      rw [Finset.sum_eq_single k' (fun j _ hj => by rw [if_neg (by exact_mod_cast hj)])
        (fun h' => absurd (Finset.mem_range.2 (by omega)) h'), if_pos rfl]
    · rw [Finset.sum_eq_zero fun j hj => by
        rw [if_neg]; intro hjk; rw [Finset.mem_range] at hj; apply hk; constructor <;> omega]
      by_cases hk0 : k < 0
      · exact (hG.coeff_eq_zero_of_gt hk0).symm
      · exact (hG.coeff_eq_zero_of_lt (by omega)).symm

/-- **named input**: the steps Divisibility and Poles of `N` of `lem:w3-norm` (with the section of
`lem:w3-section` (c)), for `L̂(·, p₀)` itself: for every small `ε` a constant `C` and arbitrarily large `Q` with the
closed grid, and a nonzero polynomial `c` in `p` such that at every `p₀` with `c(p₀) ≠ 0`, every normalization
`f₀ = T^k L̂(·, p₀)` with `f₀(0) ≠ 0` divides `g^b` (`g = N(·, p₀)`) with a cofactor regular at the roots of `f₀`,
and `g` has at most `aQ + |Δ| ε Q + C` poles on `ℙ¹` -/
def NormSpecZInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, LaurentPrimitive L → aeval genE (atOne L) ≠ 0 →
    ∀ b : ℕ, (∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P ^ b) →
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → ∃ C : ℝ, ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧
      ∀ _ : NeZero Q, (∀ l, ListGrid QM Q l) ∧
      ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ p₀ : Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval p₀ c ≠ 0 →
        ∀ (k : ℤ) (f₀ : Polynomial ℂ), f₀.eval 0 ≠ 0 →
          Polynomial.toLaurent f₀ = LaurentPolynomial.T k * specP p₀ (subst0 QM.T Q L) →
          ∃ g h : RatFunc ℂ, g ≠ 0 ∧ g ^ b = algebraMap (Polynomial ℂ) (RatFunc ℂ) f₀ * h ∧
            (∀ ξ, f₀.IsRoot ξ → h.denom.eval ξ ≠ 0) ∧
            (ratDeg g : ℝ) ≤ QM.T.A.mass * Q + Δ.card * ε * Q + C

theorem exists_eval_ne_zero {σ : Type*} {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    ∃ x : σ → ℂ, MvPolynomial.eval x P ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hP (MvPolynomial.funext fun x => by rw [h x, map_zero])

/-- **`NormSpecInput` from `NormSpecZInput`**: the step "Zeros of `L̂`" -/
theorem normSpec_of_Z (hZ : NormSpecZInput) : NormSpecInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ L hL hLE b hdiv
  have hL0 : L ≠ 0 := ne_zero_of_laurentPrimitive hL
  obtain ⟨η, hη, h⟩ := hZ QM S3 ED Δ hΔ L hL hLE b hdiv
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  obtain ⟨C, hC⟩ := h ε hε hεη
  refine ⟨|C| + 2 * L.totalDegree, fun Q₀ => ?_⟩
  obtain ⟨Q, hQ, hQ'⟩ := hC (Q₀ + 1)
  have hQpos : 0 < Q := by omega
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨hG, c, hc, hspec⟩ := hQ' inferInstance
  obtain ⟨G⟩ := gridAll_of hG
  obtain ⟨hwin, htop, hbot⟩ := subst0_extreme G hL0
  set hne := MvPolynomial.support_nonempty.2 hL0
  set M := L.support.sup' hne (wE G)
  set m' := L.support.inf' hne (wB G)
  obtain ⟨p₀, hp₀⟩ := exists_eval_ne_zero (mul_ne_zero (mul_ne_zero hc htop) hbot)
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hp₀
  obtain ⟨⟨hpc, hpt⟩, hpb⟩ := hp₀
  obtain ⟨f₀, hf0, hdeg, hfL⟩ := exists_poly_of_win (win_specP hwin p₀)
    (by rw [coeff_specP]; exact hpt) (by rw [coeff_specP]; exact hpb)
  obtain ⟨g, k, hg, hgk, hreg, hpole⟩ := hspec p₀ hpc (-m') f₀ hf0 hfL
  have hf₀ : f₀ ≠ 0 := fun h0 => hf0 (by rw [h0, Polynomial.eval_zero])
  refine ⟨Q, by omega, hQpos, f₀, g, k, hf₀, hg, hgk, hreg, ?_, ?_⟩
  · have hw := width_le_span G hL0
    have hmM : m' ≤ M := by
      obtain ⟨c₀, hc₀⟩ := hne
      exact (Finset.inf'_le _ hc₀).trans ((wB_le_wE G c₀).trans (Finset.le_sup' _ hc₀))
    have hd : (f₀.natDegree : ℝ) = ((M - m' : ℤ) : ℝ) := by
      rw [hdeg]; exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hd]
    have := abs_nonneg C
    linarith
  · have : (0 : ℝ) ≤ 2 * L.totalDegree := by positivity
    have := le_abs_self C
    linarith

/-- **Q30, corrected form**, with the step "Zeros of `L̂`" proved -/
theorem normEstimate_of_Z (hZ : NormSpecZInput) : NormEstimateC :=
  normEstimate_of_spec (normSpec_of_Z hZ)

end Circle.QD
