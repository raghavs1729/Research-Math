import P.Mono.SimpleCore
import Mathlib.RingTheory.Bezout

/-!
# Mono/QGalCore — distinct phases stay coprime on the family of the simple tangency

For two equations `f, g` (two phases) on the same family `X_b = A_b + (T − t₀)^2 Y_b`, with reduced parts `R, R'`
(Mono/SimpleCore, `CoreHyp`): if `R ∣ R'` then `gF f ∣ gF g` (the localization argument of SimpleCore), hence
`substTQ Q f ∣ substTQ Q g`. So non-associate phases give `¬ R ∣ R'`, and for irreducible `R, R'` of positive
degree a nonzero resultant `Res(R, R')` in `ℂ[ξ]`. Source: w3-roots.tex l.68–76 ("two of them are not associate
over ℂ(T)"; "where another phase vanishes at the same t … has smaller dimension").
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- divisibility in `R[1/e]` comes from divisibility up to a power of `e` -/
theorem dvd_pow_mul_of_map_dvd (e x y : (Rξ m₁ m₂ m₃)[X])
    (h : algebraMap _ (Localization.Away e) x ∣ algebraMap _ (Localization.Away e) y) :
    ∃ n, x ∣ y * e ^ n := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers e) w
  obtain ⟨n, hn⟩ := m.2
  simp only at hm hn
  have h1 : algebraMap _ (Localization.Away e) (y * m) =
      algebraMap _ (Localization.Away e) (x * a) := by
    rw [map_mul, hw, mul_assoc, hm, map_mul]
  obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers e) h1
  obtain ⟨k, hk⟩ := c.2
  simp only at hk
  refine ⟨n + k, c * a, ?_⟩
  rw [pow_add, hn, hk]
  linear_combination hc

variable {Q : ℕ} {l : Fin 3} {f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {lo hi : Idx m₁ m₂ m₃ → ℤ} {t₀ : ℂ}
  {A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]} {k L k' L' : ℕ} {R R' : (Rξ m₁ m₂ m₃)[X]}

/-- **`R ∣ R'` forces `gF f ∣ gF g`** -/
theorem gF_dvd_of_R_dvd (H : CoreHyp Q l f lo hi t₀ A k L R) (H' : CoreHyp Q l g lo hi t₀ A k' L' R')
    (hn : ∀ n, ¬ gF lo Q f ∣ eE t₀ ^ n) (hRR : R ∣ R') : gF lo Q f ∣ gF lo Q g := by
  classical
  set K := kK lo
  set e : (Rξ m₁ m₂ m₃)[X] := eE t₀
  set Bl := Localization.Away e
  set j : (Rξ m₁ m₂ m₃)[X] →+* Bl := algebraMap _ Bl
  have hunit : ∀ x : (Rξ m₁ m₂ m₃)[X], ∀ m, x ∣ e ^ m → IsUnit (j x) := fun x m hx =>
    isUnit_of_dvd_unit (map_dvd j hx) (by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Bl) e).pow m)
  have hDu : IsUnit (j (dD t₀ K)) := hunit _ (K + 2) ⟨X ^ 2 * (X - C (MvPolynomial.C t₀)) ^ K, by
    simp only [e, eE, dD]; rw [mul_pow]; ring⟩
  set Dinv : Bl := ↑(hDu.unit⁻¹)
  have hD : j (dD t₀ K) * Dinv = 1 := hDu.mul_val_inv
  set σ := scSig lo A (dD t₀ K)
  set ρ := scRho lo A j Dinv
  set Φ := bigPhi lo hi K
  have hρσ : ρ.comp σ = j := scRho_sig lo A j Dinv t₀ K hD H.hA
  have hρj : ∀ x, ρ (σ x) = j x := fun x => by rw [← RingHom.comp_apply, hρσ]
  set E : (Rξ m₁ m₂ m₃)[X] := (X - C (MvPolynomial.C t₀)) ^ k * X ^ L
  set E' : (Rξ m₁ m₂ m₃)[X] := (X - C (MvPolynomial.C t₀)) ^ k' * X ^ L'
  have hρE : ρ E = j E := by simp only [E, map_mul, map_pow, map_sub, ρ, scRho_X, scRho_C_C]
  have hρE' : ρ E' = j E' := by simp only [E', map_mul, map_pow, map_sub, ρ, scRho_X, scRho_C_C]
  obtain ⟨h, hh⟩ := hRR
  have k1 := core_key H
  have k2 := core_key H'
  have k3 : E * σ (gF lo Q g) = E' * Φ h * σ (gF lo Q f) := by
    rw [show σ (gF lo Q g) = E' * Φ R' from k2, show σ (gF lo Q f) = E * Φ R from k1, hh, map_mul]
    ring
  have k4 : j E * j (gF lo Q g) = j E' * ρ (Φ h) * j (gF lo Q f) := by
    have := congrArg ρ k3
    rw [map_mul ρ E, map_mul ρ (E' * Φ h), map_mul ρ E', hρE, hρE', hρj, hρj] at this
    exact this
  have hdvd : j (gF lo Q f) ∣ j (E * gF lo Q g) := ⟨j E' * ρ (Φ h), by rw [map_mul, k4]; ring⟩
  obtain ⟨n, hn'⟩ := dvd_pow_mul_of_map_dvd e _ _ hdvd
  have hp : Prime (gF lo Q f) := (irreducible_gF lo Q f H.hirr).prime
  have hEe : E ∣ e ^ (k + L) := ⟨X ^ k * (X - C (MvPolynomial.C t₀)) ^ L, by
    simp only [e, eE, E]; rw [mul_pow]; ring⟩
  rcases hp.dvd_or_dvd hn' with h1 | h1
  · rcases hp.dvd_or_dvd h1 with h2 | h2
    · exact absurd (dvd_trans h2 hEe) (hn _)
    · exact h2
  · exact absurd (hp.dvd_of_dvd_pow h1 |>.trans (dvd_pow_self e (by omega : 1 ≠ 0))) (hn 1)

/-- `gF f ∣ gF g` gives `substTQ Q f ∣ substTQ Q g` -/
theorem substTQ_dvd_of_gF_dvd (h : gF lo Q f ∣ gF lo Q g) : substTQ Q f ∣ substTQ Q g := by
  rw [gF_eq, gF_eq] at h
  have h1 := map_dvd (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃ × ℤ)).symm h
  simp only [AlgEquiv.symm_apply_apply] at h1
  have h2 := map_dvd (MvPolynomial.killCompl (R := ℂ) (loRen_injective lo)) h1
  rwa [MvPolynomial.killCompl_rename_app, MvPolynomial.killCompl_rename_app] at h2

/-- **non-associate phases: `R ∤ R'`** -/
theorem not_dvd_of_not_assoc (hQ : 2 ≤ Q) (H : CoreHyp Q l f lo hi t₀ A k L R)
    (H' : CoreHyp Q l g lo hi t₀ A k' L' R')
    (hfg : ¬ Associated (substTQ Q f) (substTQ Q g)) : ¬ R ∣ R' := by
  intro hRR
  have h1 := substTQ_dvd_of_gF_dvd
    (gF_dvd_of_R_dvd H H' (gF_not_dvd_eE_pow lo Q hQ f H.hirr t₀) hRR)
  exact hfg (H.hirr.associated_of_dvd H'.hirr h1)

theorem isCoprime_of_irreducible_not_dvd {K : Type*} [Field K] {p q : K[X]} (hp : Irreducible p)
    (h : ¬ p ∣ q) : IsCoprime p q := hp.coprime_iff_not_dvd.mpr h

/-- irreducible non-dividing polynomials of positive degree have a nonzero resultant -/
theorem resultant_ne_zero_of_irreducible (R R' : (Rξ m₁ m₂ m₃)[X]) (hR : Irreducible R)
    (hR' : Irreducible R') (hdeg : 0 < R.natDegree) (hnd : ¬ R ∣ R') (hR'0 : R' ≠ 0) :
    resultant R R' ≠ 0 := by
  set φ := algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hprim : R.IsPrimitive := hR.isPrimitive hdeg.ne'
  have hRK : Irreducible (R.map φ) := (hprim.irreducible_iff_irreducible_map_fraction_map).mp hR
  have hndK : ¬ R.map φ ∣ R'.map φ := fun h =>
    hnd ((hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Rξ m₁ m₂ m₃))).mpr h)
  have hcop : IsCoprime (R.map φ) (R'.map φ) := isCoprime_of_irreducible_not_dvd hRK hndK
  intro h0
  have h1 := resultant_map_map R R' R.natDegree R'.natDegree φ
  rw [h0, map_zero, ← natDegree_map_eq_of_injective hinj R,
    ← natDegree_map_eq_of_injective hinj R'] at h1
  exact (resultant_eq_zero_iff.mp h1).2 hcop

end Circle.Mono
