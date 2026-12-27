import P.QC.QIntDefs

/-!
# QC/QIntReg — (I5d) `RegOfVal` and regular sections from integrality

* `regOfVal`: an element of `ℂ(s,v,t)` of valuation `≤ 1` is regular (`RegRed`): write `f = s^l n'/(s^k d')` with
  `s ∤ n', d'`; then `v(f) = v(s)^(l-k)` and `l ≥ k`.
* `regSecE_of_val`: a vector of `Hgen T` whose image under `ι` is integral is a regular section.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QInt

/-- `p ≡ p|_{s=0}` modulo `s` -/
theorem X_none_dvd_sub (m₁ m₂ m₃ : ℕ) (p : MvPolynomial (SV m₁ m₂ m₃) ℂ) :
    (X none : MvPolynomial (SV m₁ m₂ m₃) ℂ) ∣
      p - rename (some : (Idx m₁ m₂ m₃ ⊕ Fin 3) → SV m₁ m₂ m₃) (red0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [red0]
  | add p q hp hq =>
    have : p + q - rename (some : (Idx m₁ m₂ m₃ ⊕ Fin 3) → SV m₁ m₂ m₃) (red0 (p + q)) =
        (p - rename some (red0 p)) + (q - rename some (red0 q)) := by
      rw [map_add, map_add]; ring
    rw [this]; exact dvd_add hp hq
  | mul_X p i hp =>
    rcases i with _ | j
    · have : red0 (p * (X none : MvPolynomial (SV m₁ m₂ m₃) ℂ)) = 0 := by simp [red0]
      rw [this, map_zero, sub_zero]; exact Dvd.intro_left p rfl
    · have : p * X (some j) - rename (some : (Idx m₁ m₂ m₃ ⊕ Fin 3) → SV m₁ m₂ m₃)
          (red0 (p * X (some j))) = (p - rename some (red0 p)) * X (some j) := by
        have h1 : red0 (X (some j) : MvPolynomial (SV m₁ m₂ m₃) ℂ) = X j := by simp [red0]
        rw [map_mul, map_mul, h1, rename_X]; ring
      rw [this]; exact Dvd.dvd.mul_right hp _

theorem X_none_dvd_of_red0 (m₁ m₂ m₃ : ℕ) (p : MvPolynomial (SV m₁ m₂ m₃) ℂ) (h : red0 p = 0) :
    (X none : MvPolynomial (SV m₁ m₂ m₃) ℂ) ∣ p := by
  have := X_none_dvd_sub m₁ m₂ m₃ p
  rwa [h, map_zero, sub_zero] at this

/-- every nonzero polynomial is `s^k p'` with `p'|_{s=0} ≠ 0` -/
theorem exists_pow_factor (m₁ m₂ m₃ : ℕ) (p : MvPolynomial (SV m₁ m₂ m₃) ℂ) (hp : p ≠ 0) :
    ∃ (k : ℕ) (p' : MvPolynomial (SV m₁ m₂ m₃) ℂ), red0 p' ≠ 0 ∧ p = X none ^ k * p' := by
  have hnu : ¬ IsUnit (X none : MvPolynomial (SV m₁ m₂ m₃) ℂ) := by
    intro hu
    have := hu.map (red0 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
    have h0 : red0 (X none : MvPolynomial (SV m₁ m₂ m₃) ℂ) = 0 := by simp [red0]
    rw [h0] at this
    exact not_isUnit_zero this
  obtain ⟨k, p', hnd, he⟩ := WfDvdMonoid.max_power_factor' hp hnu
  exact ⟨k, p', fun h => hnd (X_none_dvd_of_red0 m₁ m₂ m₃ p' h), he⟩

theorem val_s_pow_lt (m₁ m₂ m₃ : ℕ) (j : ℕ) :
    val (sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ^ (j + 1) < 1 := by
  have h1 : val (sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ^ j ≤ 1 :=
    pow_le_one (le_of_lt val_s_lt) j
  calc val (sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ^ (j + 1)
      = val (sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ^ j * val (sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
        pow_succ _ _
    _ ≤ 1 * val (sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := mul_le_mul' h1 le_rfl
    _ = val (sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := one_mul _
    _ < 1 := val_s_lt

/-- **(I5d)** -/
theorem regOfVal : RegOfVal := by
  intro m₁ m₂ m₃ f hf
  set A := algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃) with hA
  have hinj : ∀ p : MvPolynomial (SV m₁ m₂ m₃) ℂ, p ≠ 0 → A p ≠ 0 := fun p hp => by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hp
  obtain ⟨⟨n, d⟩, hfd⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (SV m₁ m₂ m₃) ℂ)) f
  have hd0 : (d : MvPolynomial (SV m₁ m₂ m₃) ℂ) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  replace hfd : f * A d = A n := hfd
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, 0, 1, by simp, ?_, by simp⟩
    rw [map_zero] at hfd
    rcases mul_eq_zero.1 hfd with h | h
    · rw [h, zero_mul, map_zero]
    · exact absurd h (hinj _ hd0)
  obtain ⟨l, n', hn', rfl⟩ := exists_pow_factor m₁ m₂ m₃ n hn
  obtain ⟨k, d', hd', hdk⟩ := exists_pow_factor m₁ m₂ m₃ (d : MvPolynomial (SV m₁ m₂ m₃) ℂ) hd0
  rw [hdk] at hfd
  have hs0 : A (X none) ≠ 0 := hinj _ (X_ne_zero _)
  rcases lt_or_ge l k with hlk | hlk
  · exfalso
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hlk
    have h2 : f * A (X none) ^ (j + 1) * A d' = A n' := by
      have h3 : A (X none) ^ l * (f * A (X none) ^ (j + 1) * A d') = A (X none) ^ l * A n' := by
        simp only [map_mul, map_pow] at hfd ⊢
        linear_combination hfd
      exact mul_left_cancel₀ (pow_ne_zero _ hs0) h3
    have h4 := congrArg (fun y => val (φ y)) h2
    simp only [map_mul, map_pow] at h4
    rw [val_poly_unit hd', val_poly_unit hn', mul_one] at h4
    have h5 : val (φ f) * val (φ (A (X none))) ^ (j + 1) ≤ 1 * val (φ (A (X none))) ^ (j + 1) :=
      mul_le_mul' hf le_rfl
    rw [h4, one_mul] at h5
    exact absurd (val_s_pow_lt m₁ m₂ m₃ j) (not_lt.2 h5)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hlk
    have h2 : f * A d' = A (X none ^ j * n') := by
      have h3 : A (X none) ^ k * (f * A d') = A (X none) ^ k * A (X none ^ j * n') := by
        simp only [map_mul, map_pow] at hfd ⊢
        linear_combination hfd
      exact mul_left_cancel₀ (pow_ne_zero _ hs0) h3
    have hrD : algebraMap _ (Kvt m₁ m₂ m₃) (red0 d') ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hd'
    exact ⟨algebraMap _ (Kvt m₁ m₂ m₃) (red0 (X none ^ j * n')) / algebraMap _ (Kvt m₁ m₂ m₃) (red0 d'),
      X none ^ j * n', d', hd', h2, div_mul_cancel₀ _ hrD⟩

/-- integral vectors of `Hgen T` are regular sections -/
theorem regSecE_of_val {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
    (hY : Y ∈ Hgen T) (hint : ∀ a, val (φ (ι (Y a))) ≤ 1) :
    RegSecE (Hgen T) (fun a => ι (Y a)) := by
  refine ⟨?_, fun a => regOfVal m₁ m₂ m₃ _ (hint a)⟩
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) Y
  choose Yp hYp using hD
  set A := algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) with hA
  have hD0 : A (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact nonZeroDivisors.coe_ne_zero D
  have hYp' : ∀ a, A (Yp a) = A (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) * Y a := fun a => by
    rw [hYp a, Algebra.smul_def]
  have hmem : (fun a => A (Yp a)) ∈ Hgen T := by
    have : (fun a => A (Yp a)) = A (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) • Y := by
      funext a; rw [hYp' a]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hY
  have hιD : ι (A (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) ≠ 0 := (map_ne_zero ι).2 hD0
  have heq : (fun a => ι (Y a)) = (ι (A (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)))⁻¹ • subVecE Yp := by
    funext a
    show ι (Y a) = (ι (A (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)))⁻¹ * algebraMap _ _ (polarSubE (Yp a))
    rw [← ι_alg, ← hA, hYp' a, map_mul, inv_mul_cancel_left₀ hιD]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Yp, hmem, rfl⟩)

end Circle.QInt

#print axioms Circle.QInt.regOfVal
#print axioms Circle.QInt.regSecE_of_val
