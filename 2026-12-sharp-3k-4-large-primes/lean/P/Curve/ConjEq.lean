import P.Curve.Conjugacy

/-!
# L7 upgraded: conjugate extensions are equal, not only equivalent (values in `ℚᵐ⁰`)

For the cover argument ("Next" 1 (a): `v = w ∘ σ₀` for two extensions of the `D`-adic order to `K̄`). Equivalent valuations
with values in `ℚᵐ⁰` that agree on one element `π` with `v π ∉ {0, 1}` are equal: if `v x = exp q`, `v π = exp c`,
`q / c = a / b`, then `v (x^b π^(-a)) = 1`, hence `w (x^b π^(-a)) = 1`, and `ℚ` is torsion-free.
-/

open scoped WithZero

namespace CirclePlan.Curve

variable {L : Type*} [Field L]

/-- equivalent `ℚᵐ⁰`-valued valuations agreeing at one `π` of value `≠ 0, 1` are equal -/
theorem eq_of_isEquiv_of_eq_at {v w : Valuation L ℚᵐ⁰} (h : v.IsEquiv w) {π : L} (hπ : v π = w π)
    (hπ0 : v π ≠ 0) (hπ1 : v π ≠ 1) : v = w := by
  have hπne : π ≠ 0 := fun h0 => hπ0 (by rw [h0, map_zero])
  set c := WithZero.log (v π)
  have hc : c ≠ 0 := fun h0 => hπ1 (by rw [← WithZero.exp_log hπ0]; simp [c, h0])
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  set q := WithZero.log (v x)
  set a := (q / c).num
  set b := (q / c).den
  have hab : (b : ℚ) * q = a * c := by
    have := Rat.num_div_den (q / c)
    field_simp at this ⊢
    linarith [this]
  set y := x ^ (b : ℤ) * π ^ (-a)
  have hvy : v y = 1 := by
    simp only [y, map_mul, map_zpow₀]
    rw [← WithZero.exp_log hvx, ← WithZero.exp_log hπ0, ← WithZero.exp_zsmul, ← WithZero.exp_zsmul,
      ← WithZero.exp_add, WithZero.exp_eq_one, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [hab]; ring
  have hwy : w y = 1 := h.eq_one_iff_eq_one.mp hvy
  simp only [y, map_mul, map_zpow₀, ← hπ] at hwy
  rw [← WithZero.exp_log hwx, ← WithZero.exp_log hπ0, ← WithZero.exp_zsmul, ← WithZero.exp_zsmul,
    ← WithZero.exp_add, WithZero.exp_eq_one, zsmul_eq_mul, zsmul_eq_mul] at hwy
  push_cast at hwy
  rw [← WithZero.exp_log hvx, ← WithZero.exp_log hwx, WithZero.exp_inj]
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast (q / c).den_nz
  have : (b : ℚ) * WithZero.log (w x) = b * q := by rw [hab]; linarith
  exact (mul_left_cancel₀ hb this).symm

/-- **extensions to `K̄` agreeing on `K` are conjugate, with equality** (`ℚᵐ⁰` values; `K` has an element of
value `≠ 0, 1`) -/
theorem valuationConjugacy_eq (K : Type) [Field K] [CharZero K]
    (v w : Valuation (AlgebraicClosure K) ℚᵐ⁰)
    (hvw : ∀ x : K, v (algebraMap K _ x) = w (algebraMap K _ x))
    {π : K} (hπ0 : v (algebraMap K _ π) ≠ 0) (hπ1 : v (algebraMap K _ π) ≠ 1) :
    ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∀ x, v (σ x) = w x := by
  obtain ⟨σ, hσ⟩ := valuationConjugacy K ℚᵐ⁰ v w hvw
  refine ⟨σ, fun x => ?_⟩
  have hπ : (v.comap σ.toAlgHom.toRingHom) (algebraMap K _ π) = w (algebraMap K _ π) := by
    change v (σ (algebraMap K _ π)) = _
    rw [σ.commutes]; exact hvw π
  have := eq_of_isEquiv_of_eq_at hσ hπ (by simpa using hπ0) (by simpa using hπ1)
  exact congrArg (fun u : Valuation _ ℚᵐ⁰ => u x) this

end CirclePlan.Curve
