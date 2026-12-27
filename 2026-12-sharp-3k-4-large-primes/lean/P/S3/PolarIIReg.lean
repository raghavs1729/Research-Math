import P.S3.PolarIICut

/-!
# S3/PolarIIReg — calculus of `RegRed` (regularity at `s = 0` with a given reduction) and the `s`-order

`RegRed f g`: `f ∈ ℂ(s,v,t)` is `N/D` with `D(0,v,t) ≠ 0`, and `g = N(0)/D(0)`. Here: sums, products,
quotients by units, polynomials, the residue field `ℂ(v,t)` itself, uniqueness of the reduction, division by `s`
of an element with reduction `0`, and the `s`-order `f = s^e u` (`u` a unit) of a regular `f ≠ 0`.
-/

open MvPolynomial Circle

noncomputable section

namespace S3.PII

open PV

variable {m₁ m₂ m₃ : ℕ}

local notation "Rs" => Rst m₁ m₂ m₃
local notation "Rv" => Rvt m₁ m₂ m₃
local notation "Ks" => Kst m₁ m₂ m₃
local notation "Kv" => Kvt m₁ m₂ m₃

/-- `red0` is the constant coefficient in `s` -/
theorem red0_eq_coeff (p : Rs) : red0 p = (optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3) p).coeff 0 := by
  have : (red0 : Rs →ₐ[ℂ] Rv) =
      ((Polynomial.aeval (0 : Rv)).restrictScalars ℂ).comp
        (optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | i
    · simp [red0]
    · simp [red0]
  rw [this, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Polynomial.aeval_def, Polynomial.eval₂_at_zero]
  rfl

theorem X_dvd_of_red0 {p : Rs} (h : red0 p = 0) : (X none : Rs) ∣ p := by
  rw [red0_eq_coeff, ← Polynomial.X_dvd_iff] at h
  obtain ⟨q, hq⟩ := h
  refine ⟨(optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3)).symm q, ?_⟩
  apply (optionEquivLeft ℂ (Idx m₁ m₂ m₃ ⊕ Fin 3)).injective
  rw [map_mul, optionEquivLeft_X_none, AlgEquiv.apply_symm_apply, hq]

theorem red0_X_none : red0 (X none : Rs) = 0 := by simp [red0]

theorem alg_inj {p q : Rs} (h : algebraMap Rs Ks p = algebraMap Rs Ks q) : p = q :=
  IsFractionRing.injective Rs Ks h

theorem algv_inj {p q : Rv} (h : algebraMap Rv Kv p = algebraMap Rv Kv q) : p = q :=
  IsFractionRing.injective Rv Kv h

theorem algv_ne {p : Rv} (h : p ≠ 0) : algebraMap Rv Kv p ≠ 0 := fun h' =>
  h (algv_inj (h'.trans (map_zero _).symm))

theorem algs_ne {p : Rs} (h : p ≠ 0) : algebraMap Rs Ks p ≠ 0 := fun h' =>
  h (alg_inj (h'.trans (map_zero _).symm))

theorem ne_of_red0 {p : Rs} (h : red0 p ≠ 0) : p ≠ 0 := by rintro rfl; exact h (map_zero _)

/-- the reduction is unique -/
theorem regRed_unique {f : Ks} {g g' : Kv} (h : RegRed f g) (h' : RegRed f g') : g = g' := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  obtain ⟨N', D', hD', h1', h2'⟩ := h'
  have e : N * D' = N' * D := by
    apply alg_inj
    rw [map_mul, map_mul, ← h1, ← h1']; ring
  have e' := congrArg (fun p => algebraMap Rv Kv (red0 p)) e
  simp only [map_mul] at e'
  have hD0 := algv_ne hD
  have hD0' := algv_ne hD'
  have h3 : (g - g') * (algebraMap Rv Kv (red0 D) * algebraMap Rv Kv (red0 D')) = 0 := by
    linear_combination (algebraMap Rv Kv (red0 D')) * h2 - (algebraMap Rv Kv (red0 D)) * h2' + e'
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (mul_ne_zero hD0 hD0'))

theorem regRed_alg (p : Rs) : RegRed (algebraMap Rs Ks p) (algebraMap Rv Kv (red0 p)) :=
  ⟨p, 1, by simp, by simp, by simp⟩

theorem regRed_one : RegRed (1 : Ks) 1 := by
  simpa using regRed_alg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 1

theorem regRed_svE : RegRed (svE : Ks) 0 := by
  have := regRed_alg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (X none)
  rwa [red0_X_none, map_zero] at this

theorem regRed_mul {f f' : Ks} {g g' : Kv} (h : RegRed f g) (h' : RegRed f' g') : RegRed (f * f') (g * g') := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  obtain ⟨N', D', hD', h1', h2'⟩ := h'
  refine ⟨N * N', D * D', by rw [map_mul]; exact mul_ne_zero hD hD', ?_, ?_⟩
  · rw [map_mul, map_mul, ← h1, ← h1']; ring
  · rw [map_mul, map_mul, map_mul, map_mul, ← h2, ← h2']; ring

theorem regRed_neg {f : Ks} {g : Kv} (h : RegRed f g) : RegRed (-f) (-g) := by
  have := regRed_mul (regRed_alg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (-1)) h
  simpa using this

theorem regRed_sub {f f' : Ks} {g g' : Kv} (h : RegRed f g) (h' : RegRed f' g') : RegRed (f - f') (g - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact PI.regRed_add h (regRed_neg h')

theorem regRed_pow {f : Ks} {g : Kv} (h : RegRed f g) (n : ℕ) : RegRed (f ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using regRed_one
  | succ n ih => rw [pow_succ, pow_succ]; exact regRed_mul ih h

theorem regRed_inv {f : Ks} {g : Kv} (h : RegRed f g) (hg : g ≠ 0) : RegRed f⁻¹ g⁻¹ := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  have hN : red0 N ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2
    exact hg ((mul_eq_zero.1 h2).resolve_right (algv_ne hD))
  have hf : f ≠ 0 := by
    rintro rfl; rw [zero_mul] at h1; exact ne_of_red0 hN (alg_inj (h1.symm.trans (map_zero _).symm))
  refine ⟨D, N, hN, ?_, ?_⟩
  · rw [← h1]; field_simp
  · rw [← h2]; field_simp [algv_ne hD]

theorem regRed_div {f f' : Ks} {g g' : Kv} (h : RegRed f g) (h' : RegRed f' g') (hg : g' ≠ 0) :
    RegRed (f / f') (g / g') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact regRed_mul h (regRed_inv h' hg)

/-- elements of the residue field are regular with themselves as reduction -/
theorem regRed_emb (g : Kv) : RegRed (emb g) g := by
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Rv) g
  have hd : (d : Rv) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  dsimp only
  refine ⟨rename some n, rename some (d : Rv), by rw [red0_rename]; exact hd, ?_, ?_⟩
  · rw [IsFractionRing.mk'_eq_div, map_div₀, emb_alg, emb_alg]
    field_simp [algs_ne (show rename some (d : Rv) ≠ (0 : Rs) from
      fun h => hd (by rw [← red0_rename (d : Rv), h, map_zero]))]
  · rw [red0_rename, red0_rename, IsFractionRing.mk'_eq_div]
    field_simp [algv_ne hd]

/-- an element with reduction `0` is `s` times a regular element -/
theorem regRed_div_s {f : Ks} (h : RegRed f 0) : ∃ g, RegRed (f / svE) g := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  rw [zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective Rv Kv)] at h2
  obtain ⟨N', rfl⟩ := X_dvd_of_red0 h2
  refine ⟨algebraMap Rv Kv (red0 N') / algebraMap Rv Kv (red0 D), N', D, hD, ?_, by field_simp [algv_ne hD]⟩
  have hs : (svE : Ks) ≠ 0 := algs_ne (X_ne_zero _)
  rw [map_mul] at h1
  rw [div_mul_eq_mul_div, h1]
  field_simp
  rw [svE, mul_comm]

/-- the `s`-order: `f = s^e u` with `u` a unit -/
def SOrd (f : Ks) (e : ℕ) : Prop := ∃ u g, RegRed u g ∧ g ≠ 0 ∧ f = svE ^ e * u

theorem exists_sOrd {f : Ks} {g : Kv} (h : RegRed f g) (hf : f ≠ 0) : ∃ e, SOrd f e := by
  obtain ⟨N, D, hD, h1, h2⟩ := h
  have hN : N ≠ 0 := by
    rintro rfl; rw [map_zero] at h1
    exact hf ((mul_eq_zero.1 h1).resolve_right (algs_ne (ne_of_red0 hD)))
  obtain ⟨e, N', hN', hNe⟩ := WfDvdMonoid.max_power_factor hN
    (MvPolynomial.prime_X (R := ℂ) (i := (none : SV m₁ m₂ m₃))).irreducible
  subst hNe
  have hr : red0 N' ≠ 0 := fun h0 => hN' (X_dvd_of_red0 h0)
  refine ⟨e, algebraMap Rs Ks N' / algebraMap Rs Ks D, algebraMap Rv Kv (red0 N') / algebraMap Rv Kv (red0 D),
    regRed_div (regRed_alg N') (regRed_alg D) (algv_ne hD), div_ne_zero (algv_ne hr) (algv_ne hD), ?_⟩
  rw [map_mul, map_pow] at h1
  have hD0 := algs_ne (ne_of_red0 hD)
  rw [svE, mul_div_assoc', eq_div_iff hD0]
  exact h1

theorem sOrd_unique {f : Ks} {e e' : ℕ} (h : SOrd f e) (h' : SOrd f e') : e = e' := by
  obtain ⟨u, g, hu, hg, rfl⟩ := h
  obtain ⟨u', g', hu', hg', he⟩ := h'
  have hs : (svE : Ks) ≠ 0 := algs_ne (X_ne_zero _)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- `u = s^{e'-e} u'`
    have : u = svE ^ (e' - e) * u' := by
      have h2 : svE ^ e * u = svE ^ e * (svE ^ (e' - e) * u') := by
        rw [he, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      exact mul_left_cancel₀ (pow_ne_zero _ hs) h2
    have h3 := regRed_mul (regRed_pow regRed_svE (e' - e)) hu'
    rw [← this, zero_pow (by omega), zero_mul] at h3
    exact hg (regRed_unique hu h3)
  · have : u' = svE ^ (e - e') * u := by
      have h2 : svE ^ e' * u' = svE ^ e' * (svE ^ (e - e') * u) := by
        rw [← he, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
      exact mul_left_cancel₀ (pow_ne_zero _ hs) h2
    have h3 := regRed_mul (regRed_pow regRed_svE (e - e')) hu
    rw [← this, zero_pow (by omega), zero_mul] at h3
    exact hg' (regRed_unique hu' h3)

end S3.PII
