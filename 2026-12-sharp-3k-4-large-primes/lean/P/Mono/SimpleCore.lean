import P.S5.GenIrred
import Mathlib.RingTheory.Prime

/-!
# Mono/SimpleCore — irreducibility and separability of the reduced polynomial on the affine family
`X_b = A_b + (T − t₀)² · genX_b` (second half of `SimplePointInput`, paper w2-a89.tex l.117–125)

`F_W := f(T^Q, A + (T − t₀)² genX) = (T − t₀)^k T^L R`. The substitution `Φ = φ_K ∘ θ` of S5/GenIrred
fixes every `A_b` (its coefficients avoid the `ξ_{b,lo b}`) and sends `genX_b` to `y_b T^K`
(`y_b = ξ_{b,lo b}`), so `Φ(F_W) = σ(gF)` with `gF = f(T^Q, y)` and `σ : y_b ↦ A_b + D y_b`,
`D = (T − t₀)² T^K`. In `B = ℂ[ξ][T][1/(T(T − t₀))]` the map `ρ : y_b ↦ (y_b − A_b)/D` is a left inverse
of `σ`, and `σ̂ ∘ ρ` is the inclusion. If `gF` divides no power of `e = T(T − t₀)` (true for `Q ≥ 2`), `gF`
stays prime in `B`, so in `R = g h` one of `ρΦ(g)`, `ρΦ(h)` is a unit of `B`, hence `Φ(h)` divides a power
of `e`, so `h = c T^i (T − t₀)^j`, and `R(0) ≠ 0`, `R(t₀) ≠ 0` force `i = j = 0`. If `gF` divides a power
of `e` (only for `Q = 1`, `deg_x f = 0`), then `R` itself is a unit. Separability over `ℂ(ξ)` follows by
Gauss's lemma and characteristic zero.

Note: the statement `simple_core_irreducible` without a hypothesis on `Q` is false (`Q = 1`, `f = z − 1`,
`t₀ = 1`, `A = 0` gives `R = 1`); it is proved here with `2 ≤ Q`, and also with `0 < R.natDegree`;
`simple_core_separable` holds verbatim.
-/

open Polynomial Finset

noncomputable section

namespace Circle.Mono

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-! ### ring homs agreeing off the `ξ_{b,lo b}` -/

/-- a ring hom out of `ℂ[ξ][T]` agreeing with `ι` on `T`, on constants and on every `ξ_{b,u}`, `u ≠ lo b`,
agrees with `ι` on polynomials whose coefficients avoid the `ξ_{b,lo b}` -/
theorem eq_of_avoid {S : Type*} [CommRing S] (lo : Idx m₁ m₂ m₃ → ℤ)
    (Ψ ι : (Rξ m₁ m₂ m₃)[X] →+* S) (hX : Ψ X = ι X)
    (hc : ∀ r, Ψ (C (MvPolynomial.C r)) = ι (C (MvPolynomial.C r)))
    (hξ : ∀ p : Idx m₁ m₂ m₃ × ℤ, p.2 ≠ lo p.1 →
      Ψ (C (MvPolynomial.X p)) = ι (C (MvPolynomial.X p)))
    (a : (Rξ m₁ m₂ m₃)[X]) (ha : ∀ b n, (b, lo b) ∉ (a.coeff n).vars) : Ψ a = ι a := by
  have hcoef : ∀ n, Ψ (C (a.coeff n)) = ι (C (a.coeff n)) := by
    intro n
    have hC : (Ψ.comp Polynomial.C).comp MvPolynomial.C = (ι.comp Polynomial.C).comp MvPolynomial.C :=
      RingHom.ext fun r => hc r
    have := MvPolynomial.hom_congr_vars (f₁ := Ψ.comp Polynomial.C) (f₂ := ι.comp Polynomial.C)
      (p₁ := a.coeff n) (p₂ := a.coeff n) hC (fun i hi _ => by
        refine hξ i fun h => ha i.1 n ?_
        have e : i = (i.1, lo i.1) := Prod.ext rfl h
        rw [← e]
        exact hi) rfl
    exact this
  conv_lhs => rw [a.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [a.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, hX, hcoef]

/-! ### `Φ` on the family -/

theorem bigPhi_C_X_of_ne (lo hi : Idx m₁ m₂ m₃ → ℤ) (K : ℕ) (p : Idx m₁ m₂ m₃ × ℤ)
    (hp : p.2 ≠ lo p.1) : bigPhi lo hi K (C (MvPolynomial.X p)) = C (MvPolynomial.X p) := by
  obtain ⟨b, u⟩ := p
  simp only [bigPhi, RingHom.comp_apply, theta, substH_C_X]
  rw [thetaV_of_ne lo hi _ b u hp, phi, substH_C_X, phiV, if_neg]
  rintro ⟨h, -⟩
  exact hp h

theorem bigPhi_fix (lo hi : Idx m₁ m₂ m₃ → ℤ) (K : ℕ) (a : (Rξ m₁ m₂ m₃)[X])
    (ha : ∀ b n, (b, lo b) ∉ (a.coeff n).vars) : bigPhi lo hi K a = a :=
  eq_of_avoid lo (bigPhi lo hi K) (RingHom.id _) (bigPhi_X lo hi K) (bigPhi_C_C lo hi K)
    (fun p hp => bigPhi_C_X_of_ne lo hi K p hp) a ha

theorem bigPhi_genX (lo hi : Idx m₁ m₂ m₃ → ℤ) (K : ℕ) (b : Idx m₁ m₂ m₃) (h0 : 0 ≤ lo b)
    (h1 : lo b ≤ hi b) (hK : (lo b).toNat ≤ K) :
    bigPhi lo hi K (Circle.S5.genX lo hi b) = C (MvPolynomial.X (b, lo b)) * X ^ K := by
  simp only [bigPhi, RingHom.comp_apply]
  rw [theta_gX lo hi b h0 h1, map_mul, map_pow, phi_X]
  simp only [phi, substH_C_X]
  rw [phiV, if_pos ⟨rfl, h0⟩, mul_assoc, ← pow_add, Nat.sub_add_cancel hK]

/-! ### the substitution `σ : y_b ↦ A_b + D y_b` -/

/-- `D = (T − t₀)² T^K` -/
def dD (t₀ : ℂ) (K : ℕ) : (Rξ m₁ m₂ m₃)[X] := (X - C (MvPolynomial.C t₀)) ^ 2 * X ^ K

/-- `e = T (T − t₀)` -/
def eE (t₀ : ℂ) : (Rξ m₁ m₂ m₃)[X] := X * (X - C (MvPolynomial.C t₀))

def scSigV (lo : Idx m₁ m₂ m₃ → ℤ) (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]) (D : (Rξ m₁ m₂ m₃)[X])
    (p : Idx m₁ m₂ m₃ × ℤ) : (Rξ m₁ m₂ m₃)[X] :=
  if p.2 = lo p.1 then A p.1 + D * C (MvPolynomial.X p) else C (MvPolynomial.X p)

def scSig (lo : Idx m₁ m₂ m₃ → ℤ) (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]) (D : (Rξ m₁ m₂ m₃)[X]) :
    (Rξ m₁ m₂ m₃)[X] →+* (Rξ m₁ m₂ m₃)[X] :=
  substH (scSigV lo A D) X (Polynomial.C.comp MvPolynomial.C)

section sig

variable (lo : Idx m₁ m₂ m₃ → ℤ) (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]) (D : (Rξ m₁ m₂ m₃)[X])

theorem scSig_X : scSig lo A D X = X := substH_X _ _ _

theorem scSig_C_C (r : ℂ) : scSig lo A D (C (MvPolynomial.C r)) = C (MvPolynomial.C r) :=
  substH_C_C _ _ _ _

theorem scSig_y (b : Idx m₁ m₂ m₃) :
    scSig lo A D (C (MvPolynomial.X (b, lo b))) = A b + D * C (MvPolynomial.X (b, lo b)) := by
  simp only [scSig, substH_C_X]
  rw [scSigV, if_pos rfl]

theorem scSig_C_X_of_ne (p : Idx m₁ m₂ m₃ × ℤ) (hp : p.2 ≠ lo p.1) :
    scSig lo A D (C (MvPolynomial.X p)) = C (MvPolynomial.X p) := by
  simp only [scSig, substH_C_X]
  rw [scSigV, if_neg hp]

theorem scSig_fix (a : (Rξ m₁ m₂ m₃)[X]) (ha : ∀ b n, (b, lo b) ∉ (a.coeff n).vars) :
    scSig lo A D a = a :=
  eq_of_avoid lo (scSig lo A D) (RingHom.id _) (scSig_X lo A D) (scSig_C_C lo A D)
    (fun p hp => scSig_C_X_of_ne lo A D p hp) a ha

theorem scSig_gF (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    scSig lo A D (gF lo Q f) = aevalQ Q (fun b => A b + D * C (MvPolynomial.X (b, lo b))) f := by
  rw [gF, map_aevalQ _ (scSig_X lo A D) (scSig_C_C lo A D)]
  simp only [scSig_y]

theorem scSig_eE (t₀ : ℂ) : scSig lo A D (eE t₀) = eE t₀ := by
  simp only [eE, map_mul, map_sub, scSig_X, scSig_C_C]

theorem scSig_dD (t₀ : ℂ) (K : ℕ) : scSig lo A D (dD t₀ K) = dD t₀ K := by
  simp only [dD, map_mul, map_pow, map_sub, scSig_X, scSig_C_C]

end sig

/-! ### the left inverse `ρ : y_b ↦ (y_b − A_b) D⁻¹` with values in a ring where `D` is a unit -/

section rho

variable {B : Type*} [CommRing B] (lo : Idx m₁ m₂ m₃ → ℤ) (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X])
  (j : (Rξ m₁ m₂ m₃)[X] →+* B) (Dinv : B)

def scRhoV (p : Idx m₁ m₂ m₃ × ℤ) : B :=
  if p.2 = lo p.1 then (j (C (MvPolynomial.X p)) - j (A p.1)) * Dinv else j (C (MvPolynomial.X p))

def scRho : (Rξ m₁ m₂ m₃)[X] →+* B := substH (scRhoV lo A j Dinv) (j X) (j.comp (C.comp MvPolynomial.C))

theorem scRho_X : scRho lo A j Dinv X = j X := substH_X _ _ _

theorem scRho_C_C (r : ℂ) : scRho lo A j Dinv (C (MvPolynomial.C r)) = j (C (MvPolynomial.C r)) :=
  substH_C_C _ _ _ _

theorem scRho_C_X_of_ne (p : Idx m₁ m₂ m₃ × ℤ) (hp : p.2 ≠ lo p.1) :
    scRho lo A j Dinv (C (MvPolynomial.X p)) = j (C (MvPolynomial.X p)) := by
  simp only [scRho, substH_C_X]
  rw [scRhoV, if_neg hp]

theorem scRho_fix (a : (Rξ m₁ m₂ m₃)[X]) (ha : ∀ b n, (b, lo b) ∉ (a.coeff n).vars) :
    scRho lo A j Dinv a = j a :=
  eq_of_avoid lo (scRho lo A j Dinv) j (scRho_X lo A j Dinv) (scRho_C_C lo A j Dinv)
    (fun p hp => scRho_C_X_of_ne lo A j Dinv p hp) a ha

theorem scRho_dD (t₀ : ℂ) (K : ℕ) : scRho lo A j Dinv (dD t₀ K) = j (dD t₀ K) := by
  simp only [dD, map_mul, map_pow, map_sub, scRho_X, scRho_C_C]

/-- `ρ ∘ σ = j` -/
theorem scRho_sig (t₀ : ℂ) (K : ℕ) (hD : j (dD t₀ K) * Dinv = 1)
    (hA : ∀ a b n, (b, lo b) ∉ ((A a).coeff n).vars) :
    (scRho lo A j Dinv).comp (scSig lo A (dD t₀ K)) = j := by
  refine ringHom_ext_Rξ ?_ (fun p => ?_) (fun r => ?_)
  · simp [scSig_X, scRho_X]
  · by_cases hp : p.2 = lo p.1
    · obtain ⟨b, u⟩ := p
      simp only at hp
      subst hp
      simp only [RingHom.comp_apply, scSig_y, map_add, map_mul, scRho_dD,
        scRho_fix lo A j Dinv (A b) (hA b)]
      simp only [scRho, substH_C_X]
      rw [scRhoV, if_pos rfl]
      linear_combination (j (C (MvPolynomial.X (b, lo b))) - j (A b)) * hD
    · simp only [RingHom.comp_apply, scSig_C_X_of_ne lo A _ p hp, scRho_C_X_of_ne lo A j Dinv p hp]
  · simp [scSig_C_C, scRho_C_C]

end rho

/-! ### divisors of powers of `T (T − t)` -/

theorem eq_of_dvd_eE_pow (t₀ : ℂ) (d : (Rξ m₁ m₂ m₃)[X]) (n : ℕ) (h : d ∣ eE t₀ ^ n) :
    ∃ (u : Rξ m₁ m₂ m₃) (i j : ℕ), IsUnit u ∧
      d = C u * X ^ i * (X - C (MvPolynomial.C t₀)) ^ j := by
  obtain ⟨x, hx⟩ := h
  have h1 : d * x = (X - C (MvPolynomial.C t₀)) ^ n * X ^ n := by
    rw [← hx, eE, mul_pow, mul_comm]
  obtain ⟨i, -, b, c, -, hbc, hd, -⟩ := mul_eq_mul_prime_pow Polynomial.prime_X h1
  have h2 : b * c = 1 * (X - C (MvPolynomial.C t₀)) ^ n := by rw [one_mul]; exact hbc.symm
  obtain ⟨i', -, b', c', -, h1', hb, -⟩ := mul_eq_mul_prime_pow (Polynomial.prime_X_sub_C _) h2
  have hu : IsUnit b' := IsUnit.of_mul_eq_one c' h1'.symm
  obtain ⟨r, hr, hrb⟩ := Polynomial.isUnit_iff.mp hu
  refine ⟨r, i, i', hr, ?_⟩
  rw [hd, hb, ← hrb]
  ring

/-- if `Φ(h)` divides a power of `T (T − t₀)` and `h ∣ R` with `R(0) ≠ 0`, `R(t₀) ≠ 0`, `h` is a unit -/
theorem isUnit_of_bigPhi_dvd (lo hi : Idx m₁ m₂ m₃ → ℤ) (K : ℕ) (t₀ : ℂ)
    (R h : (Rξ m₁ m₂ m₃)[X]) (hh : h ∣ R) (hR0 : R.coeff 0 ≠ 0)
    (hRt : R.eval (MvPolynomial.C t₀) ≠ 0) (n : ℕ) (hd : bigPhi lo hi K h ∣ eE t₀ ^ n) :
    IsUnit h := by
  obtain ⟨u, i, j, hu, he⟩ := eq_of_dvd_eE_pow t₀ _ n hd
  obtain ⟨c, -, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu
  have h4 : bigPhi lo hi K h =
      bigPhi lo hi K (C (MvPolynomial.C c) * X ^ i * (X - C (MvPolynomial.C t₀)) ^ j) := by
    rw [he, map_mul, map_mul, map_pow, map_pow, map_sub, bigPhi_X, bigPhi_C_C, bigPhi_C_C, hc]
  have h5 := bigPhi_injective lo hi K h4
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [h5, hi0, hj0, pow_zero, pow_zero, mul_one, mul_one, ← hc]
      exact Polynomial.isUnit_C.mpr hu
    · exfalso
      apply hRt
      have : (X - C (MvPolynomial.C t₀)) ∣ R := by
        refine dvd_trans ?_ hh
        rw [h5]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ hj0.ne') _
      exact (Polynomial.dvd_iff_isRoot).mp this
  · exfalso
    apply hR0
    have : X ∣ R := by
      refine dvd_trans ?_ hh
      rw [h5]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self X hi0.ne') _) _
    exact X_dvd_iff.mp this

/-! ### localization at `e` -/

section loc

variable (t₀ : ℂ)

theorem eE_ne_zero (t₀ : ℂ) : (eE t₀ : (Rξ m₁ m₂ m₃)[X]) ≠ 0 :=
  mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)

theorem dvd_pow_of_isUnit (e x : (Rξ m₁ m₂ m₃)[X])
    (h : IsUnit (algebraMap _ (Localization.Away e) x)) : ∃ n, x ∣ e ^ n := by
  obtain ⟨v, hv⟩ := h.exists_left_inv
  obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers e) v
  obtain ⟨n, hn⟩ := m.2
  simp only at hm
  have h1 : algebraMap _ (Localization.Away e) (x * a) =
      algebraMap _ (Localization.Away e) (m : (Rξ m₁ m₂ m₃)[X]) := by
    rw [map_mul, ← hm, ← mul_assoc, mul_comm (algebraMap _ _ x), hv, one_mul]
  obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers e) h1
  obtain ⟨k, hk⟩ := c.2
  simp only at hk hn
  refine ⟨k + n, c * a, ?_⟩
  rw [pow_add, hk, hn, ← hc]
  ring

theorem prime_algebraMap (e x : (Rξ m₁ m₂ m₃)[X]) (he : e ≠ 0) (hx : Prime x)
    (hxe : ∀ n, ¬ x ∣ e ^ n) : Prime (algebraMap _ (Localization.Away e) x) := by
  have hM : Submonoid.powers e ≤ nonZeroDivisors _ := powers_le_nonZeroDivisors_of_noZeroDivisors he
  have hinj := IsLocalization.injective (Localization.Away e) hM
  have hne : algebraMap _ (Localization.Away e) x ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (Rξ m₁ m₂ m₃)[X] (Localization.Away e))]
    exact fun h => hx.ne_zero (hinj h)
  have hI : (Ideal.span ({x} : Set (Rξ m₁ m₂ m₃)[X])).IsPrime :=
    (Ideal.span_singleton_prime hx.ne_zero).mpr hx
  have hd : Disjoint ((Submonoid.powers e : Submonoid _) : Set (Rξ m₁ m₂ m₃)[X])
      (Ideal.span ({x} : Set (Rξ m₁ m₂ m₃)[X])) := by
    rw [Set.disjoint_left]
    rintro y ⟨n, rfl⟩ hy
    exact hxe n (Ideal.mem_span_singleton.mp hy)
  have := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers e) (Localization.Away e) _ hI hd
  rw [Ideal.map_span, Set.image_singleton] at this
  exact (Ideal.span_singleton_prime hne).mp this

end loc

/-! ### the core identity -/

variable {Q : ℕ} {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ}

/-- `Φ(F_W) = σ(gF)` -/
theorem bigPhi_family (Q : ℕ) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hon : OnlyList l f)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (hw : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (t₀ : ℂ) (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X])
    (hA : ∀ a b n, (b, lo b) ∉ ((A a).coeff n).vars) (K : ℕ) (hK : ∀ a, (lo a).toNat ≤ K) :
    bigPhi lo hi K
        (aevalQ Q (fun b => A b + (X - C (MvPolynomial.C t₀)) ^ 2 * Circle.S5.genX lo hi b) f) =
      scSig lo A (dD t₀ K) (gF lo Q f) := by
  rw [scSig_gF, map_aevalQ _ (bigPhi_X lo hi K) (bigPhi_C_C lo hi K)]
  refine aevalQ_congr Q f fun c hc a ha => ?_
  obtain ⟨h0, h1⟩ := hw a (hon c hc a ha)
  simp only [map_add, map_mul, map_pow, map_sub, bigPhi_X, bigPhi_C_C,
    bigPhi_fix lo hi K (A a) (hA a), bigPhi_genX lo hi K a h0 h1 (hK a), dD]
  ring

/-- the hypotheses of `simple_core_irreducible`, bundled -/
structure CoreHyp (Q : ℕ) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (t₀ : ℂ) (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]) (k L : ℕ)
    (R : (Rξ m₁ m₂ m₃)[X]) : Prop where
  hirr : Irreducible (substTQ Q f)
  hon : OnlyList l f
  hw : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a
  hA : ∀ a b n, (b, lo b) ∉ ((A a).coeff n).vars
  hR : aevalQ Q (fun b => A b + (X - C (MvPolynomial.C t₀)) ^ 2 * Circle.S5.genX lo hi b) f =
    (X - C (MvPolynomial.C t₀)) ^ k * X ^ L * R
  hR0 : R.coeff 0 ≠ 0
  hRt : R.eval (MvPolynomial.C t₀) ≠ 0

section core

variable {lo hi : Idx m₁ m₂ m₃ → ℤ} {t₀ : ℂ} {A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X]} {k L : ℕ}
  {R : (Rξ m₁ m₂ m₃)[X]}

/-- the weight bound used for `Φ` -/
def kK (lo : Idx m₁ m₂ m₃ → ℤ) : ℕ := ∑ a : Idx m₁ m₂ m₃, (lo a).toNat

theorem le_kK (lo : Idx m₁ m₂ m₃ → ℤ) (a : Idx m₁ m₂ m₃) : (lo a).toNat ≤ kK lo :=
  Finset.single_le_sum (f := fun a => (lo a).toNat) (fun _ _ => Nat.zero_le _) (mem_univ a)

/-- `σ(gF) = (T − t₀)^k T^L Φ(R)` -/
theorem core_key (H : CoreHyp Q l f lo hi t₀ A k L R) :
    scSig lo A (dD t₀ (kK lo)) (gF lo Q f) =
      (X - C (MvPolynomial.C t₀)) ^ k * X ^ L * bigPhi lo hi (kK lo) R := by
  rw [← bigPhi_family Q l f H.hon lo hi H.hw t₀ A H.hA (kK lo) (le_kK lo), H.hR, map_mul, map_mul,
    map_pow, map_pow, map_sub, bigPhi_X, bigPhi_C_C]

/-- degenerate case: `gF` divides a power of `T (T − t₀)`; then `R` is a unit -/
theorem isUnit_of_gF_dvd (H : CoreHyp Q l f lo hi t₀ A k L R) (n : ℕ)
    (hn : gF lo Q f ∣ eE t₀ ^ n) : IsUnit R := by
  have h1 := map_dvd (scSig lo A (dD t₀ (kK lo))) hn
  rw [core_key H, map_pow, scSig_eE] at h1
  exact isUnit_of_bigPhi_dvd lo hi (kK lo) t₀ R R dvd_rfl H.hR0 H.hRt n
    (dvd_trans (Dvd.intro_left _ rfl) h1)

/-- main case: `gF` divides no power of `T (T − t₀)`; then `R` is irreducible -/
theorem irreducible_of_not_gF_dvd (H : CoreHyp Q l f lo hi t₀ A k L R)
    (hn : ∀ n, ¬ gF lo Q f ∣ eE t₀ ^ n) : Irreducible R := by
  set K := kK lo
  set e : (Rξ m₁ m₂ m₃)[X] := eE t₀
  set Bl := Localization.Away e
  set j : (Rξ m₁ m₂ m₃)[X] →+* Bl := algebraMap _ Bl
  have he : e ≠ 0 := eE_ne_zero t₀
  have hM : Submonoid.powers e ≤ nonZeroDivisors _ := powers_le_nonZeroDivisors_of_noZeroDivisors he
  have : IsDomain Bl := IsLocalization.isDomain_localization hM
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
  -- the lift `σ̂ : B → B` and `σ̂ ∘ ρ = j`
  have hσe : IsUnit ((j.comp σ) e) := by
    rw [RingHom.comp_apply, scSig_eE]
    exact IsLocalization.Away.algebraMap_isUnit e
  set σh : Bl →+* Bl := IsLocalization.Away.lift e hσe
  have hσh : ∀ x, σh (j x) = j (σ x) := fun x => IsLocalization.Away.lift_eq e hσe x
  have hσDinv : σh Dinv = Dinv := by
    have h1 : j (dD t₀ K) * σh Dinv = 1 := by
      rw [← scSig_dD lo A (dD t₀ K) t₀ K, ← hσh, ← map_mul, hD, map_one]
    calc σh Dinv = (j (dD t₀ K) * Dinv) * σh Dinv := by rw [hD, one_mul]
      _ = Dinv * (j (dD t₀ K) * σh Dinv) := by ring
      _ = Dinv := by rw [h1, mul_one]
  have hσρ : σh.comp ρ = j := by
    refine ringHom_ext_Rξ ?_ (fun p => ?_) (fun r => ?_)
    · simp only [RingHom.comp_apply, ρ, scRho_X, hσh, σ, scSig_X]
    · by_cases hp : p.2 = lo p.1
      · obtain ⟨b, u⟩ := p
        simp only at hp
        subst hp
        simp only [RingHom.comp_apply, ρ, scRho, substH_C_X]
        rw [scRhoV, if_pos rfl, map_mul, map_sub, hσh, hσh, hσDinv, scSig_y,
          scSig_fix lo A _ (A b) (H.hA b), map_add, map_mul]
        linear_combination (j (C (MvPolynomial.X (b, lo b)))) * hD
      · simp only [RingHom.comp_apply, ρ, scRho_C_X_of_ne lo A j Dinv p hp, hσh, σ,
          scSig_C_X_of_ne lo A _ p hp]
    · simp only [RingHom.comp_apply, ρ, scRho_C_C, hσh, σ, scSig_C_C]
  -- `j(gF) = E' · ρΦ(R)` with `E'` a unit
  set E : (Rξ m₁ m₂ m₃)[X] := (X - C (MvPolynomial.C t₀)) ^ k * X ^ L
  have hE : IsUnit (j E) := hunit E (k + L) ⟨X ^ k * (X - C (MvPolynomial.C t₀)) ^ L, by
    simp only [e, eE, E]; rw [mul_pow]; ring⟩
  have hjF : j (gF lo Q f) = j E * ρ (Φ R) := by
    have := congrArg ρ (core_key H)
    rw [← RingHom.comp_apply ρ σ, hρσ] at this
    rw [this, map_mul]
    congr 1
    simp only [E, map_mul, map_pow, map_sub, ρ, scRho_X, scRho_C_C]
  have hFp : Prime (gF lo Q f) := (irreducible_gF lo Q f H.hirr).prime
  have hjFp : Prime (j (gF lo Q f)) := prime_algebraMap e _ he hFp hn
  -- from `ρΦ(h)` a unit to `h` a unit
  have hback : ∀ h, h ∣ R → IsUnit (ρ (Φ h)) → IsUnit h := by
    intro h hh hu
    have h1 : IsUnit (j (Φ h)) := by
      have := hu.map σh
      rwa [← RingHom.comp_apply σh ρ, hσρ] at this
    obtain ⟨m, hm⟩ := dvd_pow_of_isUnit e _ h1
    exact isUnit_of_bigPhi_dvd lo hi K t₀ R h hh H.hR0 H.hRt m hm
  -- one factor
  have hcase : ∀ g h, R = g * h → j (gF lo Q f) ∣ ρ (Φ g) → IsUnit h := by
    intro g h hgh hdv
    obtain ⟨s, hs⟩ := hdv
    have h1 : j (gF lo Q f) * 1 = j (gF lo Q f) * (j E * s * ρ (Φ h)) := by
      rw [mul_one]
      conv_lhs => rw [hjF, hgh, map_mul Φ g h, map_mul ρ, hs]
      ring
    have h2 := (mul_left_cancel₀ hjFp.ne_zero h1).symm
    refine hback h (Dvd.intro_left g hgh.symm) ?_
    exact IsUnit.of_mul_eq_one_right _ h2
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · apply hjFp.not_unit
    rw [hjF]
    exact hE.mul ((hu.map Φ).map ρ)
  · have hdv : j (gF lo Q f) ∣ ρ (Φ g) * ρ (Φ h) := by
      refine (hE.dvd_mul_left).mp ?_
      rw [← map_mul ρ, ← map_mul Φ, ← hgh, ← hjF]
    rcases hjFp.dvd_or_dvd hdv with h1 | h1
    · exact Or.inr (hcase g h hgh h1)
    · exact Or.inl (hcase h g (by rw [hgh, mul_comm]) h1)

/-- the dichotomy under the verbatim hypotheses -/
theorem irreducible_or_isUnit (H : CoreHyp Q l f lo hi t₀ A k L R) : Irreducible R ∨ IsUnit R := by
  by_cases h : ∃ n, gF lo Q f ∣ eE t₀ ^ n
  · obtain ⟨n, hn⟩ := h
    exact Or.inr (isUnit_of_gF_dvd H n hn)
  · push_neg at h
    exact Or.inl (irreducible_of_not_gF_dvd H h)

end core

/-! ### `gF` divides no power of `T (T − t₀)` when `Q ≥ 2` -/

theorem gF_eq_expand (lo : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    gF lo Q f = expand (Rξ m₁ m₂ m₃) Q (gF lo 1 f) := by
  rw [gF, gF, aevalQ_eq_sum, aevalQ_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, map_mul, map_pow, map_prod, expand_C, expand_X, one_mul, ← pow_mul]
  simp only [map_pow, expand_C]

theorem gF_not_dvd_X_sub_C (lo : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (hQ : 2 ≤ Q)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hirr : Irreducible (substTQ Q f)) (c : Rξ m₁ m₂ m₃) :
    ¬ gF lo Q f ∣ X - C c := by
  rintro ⟨s, hs⟩
  have hF := irreducible_gF lo Q f hirr
  have hF0 : gF lo Q f ≠ 0 := hF.ne_zero
  have hs0 : s ≠ 0 := by rintro rfl; rw [mul_zero] at hs; exact X_sub_C_ne_zero c hs
  have hdeg := congrArg natDegree hs
  rw [natDegree_X_sub_C, natDegree_mul hF0 hs0, gF_eq_expand lo Q f, natDegree_expand] at hdeg
  have hG : (gF lo 1 f).natDegree = 0 := by
    rcases Nat.eq_zero_or_pos (gF lo 1 f).natDegree with h | h
    · exact h
    · exfalso
      have : 2 ≤ (gF lo 1 f).natDegree * Q := le_trans hQ (Nat.le_mul_of_pos_left Q h)
      omega
  have hF' : gF lo Q f = C ((gF lo Q f).coeff 0) := by
    apply eq_C_of_natDegree_eq_zero
    rw [gF_eq_expand lo Q f, natDegree_expand, hG, zero_mul]
  have h1 := congrArg (fun p => p.coeff 1) hs
  rw [hF', coeff_C_mul, coeff_sub, coeff_X_one, coeff_C, if_neg one_ne_zero, sub_zero] at h1
  have hu : IsUnit ((gF lo Q f).coeff 0) := IsUnit.of_mul_eq_one _ h1.symm
  apply hF.not_isUnit
  rw [hF']
  exact Polynomial.isUnit_C.mpr hu

theorem gF_not_dvd_eE_pow (lo : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (hQ : 2 ≤ Q)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hirr : Irreducible (substTQ Q f)) (t₀ : ℂ) (n : ℕ) :
    ¬ gF lo Q f ∣ eE t₀ ^ n := by
  intro h
  have hp := (irreducible_gF lo Q f hirr).prime
  have h1 := hp.dvd_of_dvd_pow h
  rcases hp.dvd_or_dvd h1 with h2 | h2
  · apply gF_not_dvd_X_sub_C lo Q hQ f hirr 0
    rwa [map_zero, sub_zero]
  · exact gF_not_dvd_X_sub_C lo Q hQ f hirr _ h2

/-! ### the two items -/

/-- **item (1), corrected form** (the verbatim statement is false for `Q = 1`): with `2 ≤ Q`, `R` is
irreducible -/
theorem simple_core_irreducible (Q : ℕ) (hQ : 2 ≤ Q) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hon : OnlyList l f) (hhom : HomogX f)
    (hz : ¬ (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ∣ f)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (hw : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (t₀ : ℂ) (ht₀ : t₀ ≠ 0) (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X])
    (hA : ∀ a b n, (b, lo b) ∉ ((A a).coeff n).vars)
    (k L : ℕ) (R : (Rξ m₁ m₂ m₃)[X])
    (hR : aevalQ Q (fun b => A b + (X - C (MvPolynomial.C t₀)) ^ 2 * Circle.S5.genX lo hi b) f =
      (X - C (MvPolynomial.C t₀)) ^ k * X ^ L * R)
    (hR0 : R.coeff 0 ≠ 0) (hRt : R.eval (MvPolynomial.C t₀) ≠ 0) :
    Irreducible R :=
  irreducible_of_not_gF_dvd ⟨hirr, hon, hw, hA, hR, hR0, hRt⟩
    (gF_not_dvd_eE_pow lo Q hQ f hirr t₀)

/-- item (1), variant with `0 < R.natDegree` in place of `2 ≤ Q` -/
theorem simple_core_irreducible_of_natDegree (Q : ℕ) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hon : OnlyList l f)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (hw : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (t₀ : ℂ) (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X])
    (hA : ∀ a b n, (b, lo b) ∉ ((A a).coeff n).vars)
    (k L : ℕ) (R : (Rξ m₁ m₂ m₃)[X])
    (hR : aevalQ Q (fun b => A b + (X - C (MvPolynomial.C t₀)) ^ 2 * Circle.S5.genX lo hi b) f =
      (X - C (MvPolynomial.C t₀)) ^ k * X ^ L * R)
    (hR0 : R.coeff 0 ≠ 0) (hRt : R.eval (MvPolynomial.C t₀) ≠ 0) (hdeg : 0 < R.natDegree) :
    Irreducible R := by
  rcases irreducible_or_isUnit (⟨hirr, hon, hw, hA, hR, hR0, hRt⟩ : CoreHyp Q l f lo hi t₀ A k L R)
    with h | h
  · exact h
  · exfalso
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp h
    rw [← hr, natDegree_C] at hdeg
    exact lt_irrefl 0 hdeg

/-- **item (2)**, verbatim: `R` is separable over `ℂ(ξ)` -/
theorem simple_core_separable (Q : ℕ) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hon : OnlyList l f) (hhom : HomogX f)
    (hz : ¬ (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ∣ f)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (hw : ∀ a, listOf a = l → 0 ≤ lo a ∧ lo a ≤ hi a)
    (t₀ : ℂ) (ht₀ : t₀ ≠ 0) (A : Idx m₁ m₂ m₃ → (Rξ m₁ m₂ m₃)[X])
    (hA : ∀ a b n, (b, lo b) ∉ ((A a).coeff n).vars)
    (k L : ℕ) (R : (Rξ m₁ m₂ m₃)[X])
    (hR : aevalQ Q (fun b => A b + (X - C (MvPolynomial.C t₀)) ^ 2 * Circle.S5.genX lo hi b) f =
      (X - C (MvPolynomial.C t₀)) ^ k * X ^ L * R)
    (hR0 : R.coeff 0 ≠ 0) (hRt : R.eval (MvPolynomial.C t₀) ≠ 0) :
    (R.map (algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃)))).Separable := by
  rcases Nat.eq_zero_or_pos R.natDegree with h0 | h0
  · rw [eq_C_of_natDegree_eq_zero h0, Polynomial.map_C, Polynomial.separable_C]
    refine IsUnit.mk0 _ ?_
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact hR0
  · have hirrR := simple_core_irreducible_of_natDegree Q l f hirr hon lo hi hw t₀ A hA k L R hR hR0
      hRt h0
    have hprim := hirrR.isPrimitive h0.ne'
    exact ((hprim.irreducible_iff_irreducible_map_fraction_map).mp hirrR).separable

end Circle.Mono

