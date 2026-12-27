import P.Poly.PuiseuxPS

/-!
# Newton–Puiseux

BLUEPRINT-35 C5, C11 (activelog.md l.96–132, 155–209; activesplit.md l.222–236; B4.9, B4.10): along a
generic point of a prime divisor `P = 0`, algebraic functions expand in `P^{1/e}`. The minimal algebraic
core is the Newton–Puiseux theorem over an algebraically closed field `K` of characteristic zero (in
the source `K` is an algebraic closure of the residue field `ℂ(x)` at the divisor): every polynomial of
positive degree over `K((t))` has a root in `K((t^{1/e}))` for some `e ≥ 1`. Absent from mathlib.

`expandL K e` is `t ↦ t^e` on Laurent series, so a root of `f(t^e, Y)` in `K((t))` is a root of `f` in
`K((t^{1/e}))`.

Proof: normalize to a monic polynomial, clear the poles of the coefficients by `Y = t^{-N} Z`, and apply
the integral form `Puiseux.exists_root_expand` (Abhyankar's proof: Tschirnhaus shift, rescaling,
Hensel lifting of a coprime factorization, induction on the degree; `P/Poly/PuiseuxPS.lean`).
The second assertion of C11 (the leading exponent of `log(S_ℓ/S_μ)` is nonintegral when inertia moves
`ℓ`) is not stated here: it needs the Galois action `t^{1/e} ↦ ζ t^{1/e}` on the roots and the §4
objects.
-/

namespace CirclePlan.Poly

/-- `t ↦ t^e` on Laurent series -/
noncomputable def expandL (K : Type*) [Field K] (e : ℕ) (he : 0 < e) :
    LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (e : ℤ))
    (fun a b h => by
      simp only [AddMonoidHom.coe_mulLeft] at h
      exact mul_left_cancel₀ (by exact_mod_cast he.ne') h)
    (fun a b => by
      simp only [AddMonoidHom.coe_mulLeft]
      exact mul_le_mul_iff_right₀ (by exact_mod_cast he))

open Polynomial

/-- `t ↦ t^e` commutes with the inclusion `K[[t]] → K((t))`. -/
theorem expandL_ofPowerSeries {K : Type*} [Field K] (e : ℕ) (he : 0 < e) (p : PowerSeries K) :
    expandL K e he (HahnSeries.ofPowerSeries ℤ K p) =
      HahnSeries.ofPowerSeries ℤ K (Puiseux.ex e he.ne' p) := by
  ext k
  rw [PowerSeries.coeff_coe]
  by_cases hdk : (e : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := hdk
    have h1 : (expandL K e he (HahnSeries.ofPowerSeries ℤ K p)).coeff ((e : ℤ) * j) =
        (HahnSeries.ofPowerSeries ℤ K p).coeff j := by
      simp only [expandL]
      exact HahnSeries.embDomain_mk_coeff (f := fun g : ℤ => (e : ℤ) * g) _ _
    rw [h1, PowerSeries.coeff_coe]
    by_cases hj : j < 0
    · rw [if_pos hj, if_pos (by nlinarith)]
    · rw [if_neg hj, if_neg (by nlinarith)]
      show PowerSeries.coeff j.natAbs p = PowerSeries.coeff ((e : ℤ) * j).natAbs
        (PowerSeries.expand e he.ne' p)
      rw [PowerSeries.coeff_expand, if_pos ⟨j.natAbs, by rw [Int.natAbs_mul]; simp⟩,
        Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ he]
  · have h1 : (expandL K e he (HahnSeries.ofPowerSeries ℤ K p)).coeff k = 0 := by
      simp only [expandL]
      apply HahnSeries.embDomain_notin_image_support
      rintro ⟨j, -, hj⟩
      exact hdk ⟨j, hj.symm⟩
    rw [h1]
    split_ifs with hk
    · rfl
    · show (0 : K) = PowerSeries.coeff k.natAbs (PowerSeries.expand e he.ne' p)
      rw [PowerSeries.coeff_expand, if_neg]
      rintro ⟨q, hq⟩
      apply hdk
      refine ⟨q, ?_⟩
      have : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (by omega)
      rw [← this, hq]; push_cast; ring

/-- a Laurent series without negative terms is a power series -/
theorem eq_ofPowerSeries_of_coeff_neg {K : Type*} [Field K] (x : LaurentSeries K)
    (hx : ∀ k : ℤ, k < 0 → x.coeff k = 0) :
    x = HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk fun n => x.coeff n) := by
  ext k
  rw [PowerSeries.coeff_coe]
  split_ifs with hk
  · exact hx k hk
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (by omega)]

/-- **Newton–Puiseux theorem.** -/
theorem newton_puiseux {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (f : Polynomial (LaurentSeries K)) (hf : 0 < f.natDegree) :
    ∃ (e : ℕ) (he : 0 < e) (y : LaurentSeries K), (f.map (expandL K e he)).IsRoot y := by
  classical
  set n := f.natDegree
  have hf0 : f ≠ 0 := by rintro rfl; simp [n] at hf
  set u := f.leadingCoeff
  have hu : u ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  set f₁ := C u⁻¹ * f
  have hf₁m : f₁.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hu]
  have hf₁n : f₁.natDegree = n := by
    rw [natDegree_C_mul (inv_ne_zero hu)]
  -- a bound for the poles of the coefficients
  set N : ℕ := (Finset.range (n + 1)).sup fun i => (-(f₁.coeff i).order).toNat
  have hpole : ∀ i, ∀ k : ℤ, k < -(N : ℤ) → (f₁.coeff i).coeff k = 0 := by
    intro i k hk
    by_cases hi : i ≤ n
    · by_cases h0 : f₁.coeff i = 0
      · rw [h0]; rfl
      apply HahnSeries.coeff_eq_zero_of_lt_order
      have h1 : (-(f₁.coeff i).order).toNat ≤ N :=
        Finset.le_sup (f := fun i => (-(f₁.coeff i).order).toNat)
          (Finset.mem_range.mpr (by omega))
      have h2 := Int.self_le_toNat (-(f₁.coeff i).order)
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
  -- `g(Z) = τ^n f₁(τ⁻¹ Z)`, `τ = t^N`
  set τ : LaurentSeries K := HahnSeries.single (N : ℤ) 1
  have hτ : τ ≠ 0 := by simp [τ]
  set g := C (τ ^ n) * f₁.comp (C τ⁻¹ * X)
  have hgcoeff : ∀ i, g.coeff i = τ ^ n * (τ⁻¹ ^ i * f₁.coeff i) := by
    intro i
    rw [coeff_C_mul]
    congr 1
    exact CyclicNorm.coeff_rot τ⁻¹ f₁ i
  have hgi : ∀ i, i ≤ n → g.coeff i = τ ^ (n - i) * f₁.coeff i := by
    intro i hi
    rw [hgcoeff, inv_pow, ← mul_assoc, ← pow_sub₀ τ hτ hi]
  have hgz : ∀ i, n < i → g.coeff i = 0 := by
    intro i hi
    rw [hgcoeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
  have hgpos : ∀ i, ∀ k : ℤ, k < 0 → (g.coeff i).coeff k = 0 := by
    intro i k hk
    by_cases hi : i ≤ n
    · rw [hgi i hi]
      rcases hi.lt_or_eq with hi' | hin
      · rw [HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_mul, one_mul]
        apply hpole
        rw [nsmul_eq_mul, Nat.cast_sub hi]
        have h1 : (1 : ℤ) ≤ (n : ℤ) - i := by omega
        have h2 : (0 : ℤ) ≤ N := by positivity
        nlinarith
      · have h1 : f₁.coeff n = 1 := by
          have := hf₁m.coeff_natDegree; rwa [hf₁n] at this
        rw [hin, Nat.sub_self, pow_zero, one_mul, h1, HahnSeries.coeff_one, if_neg hk.ne]
    · rw [hgz i (by omega)]; rfl
  have hgn : g.natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => hgz i (by exact_mod_cast hi)
  have hg1 : g.coeff n = 1 := by
    rw [hgi n le_rfl, Nat.sub_self, pow_zero, one_mul]
    have := hf₁m.coeff_natDegree; rwa [hf₁n] at this
  have hgm : g.Monic := monic_of_natDegree_le_of_coeff_eq_one n hgn hg1
  have hgdeg : g.natDegree = n :=
    le_antisymm hgn (le_natDegree_of_ne_zero (by rw [hg1]; exact one_ne_zero))
  set ι := HahnSeries.ofPowerSeries ℤ K
  have hlifts : g ∈ lifts ι := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨_, (eq_ofPowerSeries_of_coeff_neg _ (hgpos i)).symm⟩
  obtain ⟨G, hGg, hGdeg, hGm⟩ := lifts_and_degree_eq_and_monic hlifts hgm
  have hGn : G.natDegree = n := by
    rw [natDegree_eq_of_degree_eq hGdeg, hgdeg]
  obtain ⟨e, he, y, hy⟩ := Puiseux.exists_root_expand n G hGm hGn hf
  have he' : 0 < e := Nat.pos_of_ne_zero he
  refine ⟨e, he', (expandL K e he' τ)⁻¹ * ι y, ?_⟩
  set E := expandL K e he'
  have hcomm : E.comp ι = ι.comp (Puiseux.ex e he) :=
    RingHom.ext fun p => expandL_ofPowerSeries e he' p
  have hgE : (g.map E).IsRoot (ι y) := by
    rw [← hGg, Polynomial.map_map, hcomm, ← Polynomial.map_map]
    rw [IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy.eq_zero, map_zero]
  have hEτ : E τ ≠ 0 := (map_ne_zero E).mpr hτ
  have hEu : E u ≠ 0 := (map_ne_zero E).mpr hu
  simp only [g, f₁, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp,
    Polynomial.map_X, Polynomial.map_pow, map_pow, map_inv₀] at hgE
  simp only [IsRoot, eval_mul, eval_pow, eval_C, eval_comp, eval_X] at hgE ⊢
  rcases mul_eq_zero.mp hgE with h | h
  · exact absurd h (pow_ne_zero _ hEτ)
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (inv_ne_zero hEu)
  · exact h

end CirclePlan.Poly
