import P.S5.GenSubst
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# S5/GenIrred — the generic `T^{−L} f(T^Q, X(T))` is irreducible, hence separable

focalroots.md l.96–104 obtains "generically the `N` roots are simple" by a dimension count on the
incidence `{P(t) = 0}`. Algebraic replacement: write `𝒫 = f(T^Q, X_ξ(T)) = T^L 𝒫̃` over `ℂ[ξ]`. The
injective substitution `Φ = φ ∘ θ` (S5/GenSubst) gives `T^{Kd} F = T^L Φ(𝒫̃)` with
`F = f(T^Q, ξ_lo)` prime and prime to `T`; so in any factorization `𝒫̃ = g h` one of `Φ g`, `Φ h`
divides a power of `T`, i.e. is `c T^i`, hence so is `g` or `h`; `T ∤ 𝒫̃` forces `i = 0`. Gauss's lemma
moves irreducibility to `ℂ(ξ)[T]`, where it gives separability (characteristic zero), i.e. a nonzero
resultant `Res(𝒫̃, 𝒫̃')` in `ℂ[ξ]`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

variable (lo hi : Idx m₁ m₂ m₃ → ℤ)

/-- `f(T^Q, ξ_lo)` is not divisible by `T` when `z ∤ f` -/
theorem not_X_dvd_gF (Q : ℕ) (hQ : 0 < Q) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hz : ¬ MvPolynomial.X none ∣ f) : ¬ X ∣ gF lo Q f := by
  rw [X_dvd_iff, coeff_zero_gF lo Q hQ]
  refine tie_ne_zero' f lo _ (Finset.filter_subset _ _) ?_ ?_
  · by_contra hne
    apply hz
    refine X_none_dvd_of_exponents f fun m hm h0 => hne ⟨m, Finset.mem_filter.mpr ⟨hm, h0⟩⟩
  · intro c hc c' hc' _
    rw [(Finset.mem_filter.mp hc).2, (Finset.mem_filter.mp hc').2]

/-- the composite substitution `Φ = φ_K ∘ θ` -/
def bigPhi (K : ℕ) : (Rξ m₁ m₂ m₃)[X] →+* (Rξ m₁ m₂ m₃)[X] :=
  (phi lo K).comp (theta lo hi (-1))

theorem bigPhi_injective (K : ℕ) : Function.Injective (bigPhi lo hi K) := by
  intro x y h
  simp only [bigPhi, RingHom.comp_apply] at h
  exact theta_injective lo hi (-1) (phi_injective lo K h)

theorem bigPhi_X (K : ℕ) : bigPhi lo hi K X = X := by
  simp [bigPhi, theta_X, phi_X]

theorem bigPhi_C_C (K : ℕ) (r : ℂ) :
    bigPhi lo hi K (C (MvPolynomial.C r)) = C (MvPolynomial.C r) := by
  simp [bigPhi, theta_C_C, phi_C_C]

/-- one case of the factorization argument -/
theorem isUnit_of_dvd_bigPhi (K D L : ℕ) (F : (Rξ m₁ m₂ m₃)[X]) (hF0 : F ≠ 0)
    (P g h : (Rξ m₁ m₂ m₃)[X]) (hP0 : P.coeff 0 ≠ 0) (hgh : P = g * h)
    (hkey : X ^ D * F = X ^ L * (bigPhi lo hi K g * bigPhi lo hi K h))
    (hdvd : F ∣ bigPhi lo hi K g) : IsUnit h := by
  obtain ⟨s, hs⟩ := hdvd
  have h1 : F * X ^ D = F * (X ^ L * s * bigPhi lo hi K h) := by
    rw [mul_comm F, hkey, hs]; ring
  have h2 := mul_left_cancel₀ hF0 h1
  have h3 : bigPhi lo hi K h ∣ X ^ D := ⟨X ^ L * s, by rw [h2]; ring⟩
  obtain ⟨i, -, hai⟩ := (dvd_prime_pow (Polynomial.prime_X) D).mp h3
  obtain ⟨u, hu⟩ := hai.symm
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨c, -, hc⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hr
  have h4 : bigPhi lo hi K h = bigPhi lo hi K (X ^ i * C (MvPolynomial.C c)) := by
    rw [← hu, map_mul, map_pow, bigPhi_X, bigPhi_C_C, ← hc, hru]
  have h5 := bigPhi_injective lo hi K h4
  rcases Nat.eq_zero_or_pos i with hi0 | hi0
  · rw [h5, hi0, pow_zero, one_mul, ← hc]
    exact Polynomial.isUnit_C.mpr hr
  · exfalso
    apply hP0
    have : X ∣ P := by
      rw [hgh, h5]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self X hi0.ne') _) _
    exact X_dvd_iff.mp this

variable {Q : ℕ} [hQ : Fact Q.Prime]

/-- **irreducibility of the generic reduced polynomial** `𝒫̃ = T^{−L} f(T^Q, X_ξ(T))` -/
theorem irreducible_reduced (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hz : ¬ MvPolynomial.X none ∣ f) (hhom : HomogX f)
    (hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0)
    (hdeg : 0 < P.natDegree) : Irreducible P := by
  obtain ⟨d, hd⟩ := hhom
  set K := ∑ a : Idx m₁ m₂ m₃, (lo a).toNat
  have hK : ∀ a, (lo a).toNat ≤ K := fun a =>
    Finset.single_le_sum (f := fun a => (lo a).toNat) (fun _ _ => Nat.zero_le _) (mem_univ a)
  set F := gF lo Q f
  have hFp : Prime F := (irreducible_gF lo Q f hirr).prime
  have hXF : ¬ X ∣ F := not_X_dvd_gF lo Q hQ.out.pos f hz
  -- the key identity `T^{Kd} F = T^L Φ(𝒫̃)`
  have hkey : X ^ (K * d) * F = X ^ L * bigPhi lo hi K P := by
    have h1 := theta_genRoot lo hi Q f hw
    rw [hP, map_mul, map_pow, theta_X] at h1
    have h2 := phi_gB lo Q K d f (fun c hc a ha => ⟨(hw c hc a ha).1, hK a⟩) hd
    rw [← h1, map_mul, map_pow, phi_X] at h2
    rw [← h2]
    rfl
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu
    rw [← hr, natDegree_C] at hdeg
    exact lt_irrefl 0 hdeg
  · have hk : X ^ (K * d) * F = X ^ L * (bigPhi lo hi K g * bigPhi lo hi K h) := by
      rw [hkey, hgh, map_mul]
    have hdv : F ∣ X ^ L * (bigPhi lo hi K g * bigPhi lo hi K h) := ⟨X ^ (K * d), by rw [← hk]; ring⟩
    rcases hFp.dvd_or_dvd hdv with h1 | h1
    · exfalso
      have hFX : F ∣ X := hFp.dvd_of_dvd_pow h1
      exact hXF (hFp.irreducible.dvd_symm Polynomial.irreducible_X hFX)
    · rcases hFp.dvd_or_dvd h1 with h2 | h2
      · exact Or.inr (isUnit_of_dvd_bigPhi lo hi K _ L F hFp.ne_zero P g h hP0 hgh hk h2)
      · refine Or.inl (isUnit_of_dvd_bigPhi lo hi K _ L F hFp.ne_zero P h g hP0
          (by rw [hgh, mul_comm]) (by rw [hk, mul_comm (bigPhi lo hi K g)]) h2)

/-- **separability over `ℂ(ξ)`** -/
theorem separable_reduced (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hz : ¬ MvPolynomial.X none ∣ f) (hhom : HomogX f)
    (hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0) :
    (P.map (algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃)))).Separable := by
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · rw [eq_C_of_natDegree_eq_zero h0, Polynomial.map_C, Polynomial.separable_C]
    refine IsUnit.mk0 _ ?_
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact hP0
  · have hirrP := irreducible_reduced lo hi f hirr hz hhom hw L P hP hP0 h0
    have hprim := hirrP.isPrimitive h0.ne'
    exact ((hprim.irreducible_iff_irreducible_map_fraction_map).mp hirrP).separable

/-- **the resultant `Res(𝒫̃, 𝒫̃')` is a nonzero polynomial in `ξ`** -/
theorem resultant_reduced_ne_zero (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hz : ¬ MvPolynomial.X none ∣ f) (hhom : HomogX f)
    (hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0) :
    resultant P (derivative P) ≠ 0 := by
  set φ := algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hsep := separable_reduced lo hi f hirr hz hhom hw L P hP hP0
  intro h0
  have h1 := resultant_map_map P (derivative P) P.natDegree (derivative P).natDegree φ
  rw [h0, map_zero, ← derivative_map] at h1
  rw [← natDegree_map_eq_of_injective hinj P,
    ← natDegree_map_eq_of_injective hinj (derivative P), ← derivative_map] at h1
  exact (resultant_eq_zero_iff.mp h1).2 hsep

/-! ## Specialization: generic simple roots

# S5/GenSimple — generic simplicity and number of the nonzero roots of `f(T^Q, X(T))`

focalroots.md l.80–104 (B5.4(b)): for generic coefficients `ξ`, `P_ξ(T) = f(T^Q, X_ξ(T))` has exactly
`U − L` nonzero roots, all simple, where `L = min wt_lo`, `U = max wt_hi` over the terms of `f`.

Proof: `P = T^L 𝒫̃` over `ℂ[ξ]` with `𝒫̃(0)` and the leading coefficient of `𝒫̃` nonzero
(S5/GenExtreme) and `Res(𝒫̃, 𝒫̃') ≠ 0` (S5/GenIrred). Where the product of these three polynomials in
`ξ` does not vanish, the specialization `𝒫̃_ξ` keeps its degree `U − L`, has nonzero constant term and
nonzero resultant with its derivative, hence is separable: its `U − L` roots are the nonzero roots of
`P_ξ`, each of multiplicity one.
-/

/-- roots of `T^L · R` away from `0` -/
theorem nzRoots_X_pow_mul (L : ℕ) (R : ℂ[X]) (hR0 : R.coeff 0 ≠ 0) :
    nzRoots (X ^ L * R) = R.roots.toFinset := by
  classical
  have hR : R ≠ 0 := fun h => hR0 (by rw [h, coeff_zero])
  have hne : (X ^ L : ℂ[X]) * R ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hR
  ext x
  rw [nzRoots, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_toFinset, roots_mul hne,
    roots_X_pow, Multiset.mem_add]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact absurd (Multiset.eq_of_mem_replicate (by rwa [Multiset.nsmul_singleton] at h)) hx
    · exact h
  · intro h
    refine ⟨Or.inr h, fun hx => hR0 ?_⟩
    rw [hx, mem_roots hR, IsRoot, ← coeff_zero_eq_eval_zero] at h
    exact h

/-- **B5.4(b), generic simple roots and their number** -/
theorem generic_simple_roots (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hz : ¬ MvPolynomial.X none ∣ f) (hhom : HomogX f)
    (hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (L U : ℕ) (hL : ∀ c ∈ f.support, L ≤ wt Q (fun a => (lo a).toNat) c)
    (hL' : ∃ c ∈ f.support, wt Q (fun a => (lo a).toNat) c = L)
    (hU : ∀ c ∈ f.support, wt Q (fun a => (hi a).toNat) c ≤ U)
    (hU' : ∃ c ∈ f.support, wt Q (fun a => (hi a).toNat) c = U) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      (∀ r ∈ nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))),
        (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))).rootMultiplicity r = 1) ∧
      (nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u))))).card = U - L := by
  classical
  have hQpos : 0 < Q := hQ.out.pos
  obtain ⟨hdvd, hcL⟩ := gRoot_bot Q lo hi f hw L hL
  obtain ⟨hdeg, hcU⟩ := gRoot_top Q lo hi f hw U hU
  have hL0 : (genRoot Q lo hi f).coeff L ≠ 0 := by
    rw [hcL]
    obtain ⟨c, hc, hcw⟩ := hL'
    exact tie_ne_zero Q f hQpos lo L _ (filter_subset _ _) ⟨c, mem_filter.mpr ⟨hc, hcw⟩⟩
      fun c hc => (mem_filter.mp hc).2
  have hU0 : (genRoot Q lo hi f).coeff U ≠ 0 := by
    rw [hcU]
    obtain ⟨c, hc, hcw⟩ := hU'
    exact tie_ne_zero Q f hQpos hi U _ (filter_subset _ _) ⟨c, mem_filter.mpr ⟨hc, hcw⟩⟩
      fun c hc => (mem_filter.mp hc).2
  obtain ⟨P, hP⟩ := hdvd
  have hP0 : P.coeff 0 ≠ 0 := by rwa [hP, coeff_X_pow_mul_self] at hL0
  have hPne : P ≠ 0 := fun h => hP0 (by rw [h, coeff_zero])
  have hdegU : (genRoot Q lo hi f).natDegree = U := le_antisymm hdeg (le_natDegree_of_ne_zero hU0)
  have hLU : L ≤ U := by
    have : (X ^ L * P).natDegree = L + P.natDegree := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hPne, natDegree_X_pow]
    rw [← hP, hdegU] at this
    omega
  have hPdeg : P.natDegree = U - L := by
    have : (X ^ L * P).natDegree = L + P.natDegree := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hPne, natDegree_X_pow]
    rw [← hP, hdegU] at this
    omega
  have hlead : P.leadingCoeff = (genRoot Q lo hi f).coeff U := by
    rw [leadingCoeff, hPdeg, hP, show U = (U - L) + L by omega, coeff_X_pow_mul, Nat.add_sub_cancel]
  have hres := resultant_reduced_ne_zero lo hi f hirr hz hhom hw L P hP hP0
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPne
  refine ⟨resultant P (derivative P) * P.coeff 0 * P.leadingCoeff,
    mul_ne_zero (mul_ne_zero hres hP0) hlc, fun ξ hξ => ?_⟩
  simp only [MvPolynomial.eval_mul, ne_eq, mul_eq_zero, not_or] at hξ
  obtain ⟨⟨hξres, hξ0⟩, hξlc⟩ := hξ
  set e : Rξ m₁ m₂ m₃ →+* ℂ := MvPolynomial.eval ξ
  set Pt := P.map e
  have hspec : rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u))) = X ^ L * Pt := by
    rw [← genSpec_genRoot, hP, map_mul, map_pow, genSpec_apply, genSpec_apply, Polynomial.map_X]
  have hdegPt : Pt.natDegree = P.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hξlc
  have hPt0 : Pt.coeff 0 ≠ 0 := by rw [coeff_map]; exact hξ0
  have hPtne : Pt ≠ 0 := fun h => hPt0 (by rw [h, coeff_zero])
  have hd1 : (derivative P).natDegree = (derivative Pt).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hdegPt]
  have hresPt : resultant Pt (derivative Pt) = e (resultant P (derivative P)) := by
    have h1 := resultant_map_map P (derivative P) P.natDegree (derivative P).natDegree e
    rw [← derivative_map] at h1
    calc resultant Pt (derivative Pt)
        = resultant Pt (derivative Pt) P.natDegree (derivative P).natDegree := by
          rw [hdegPt, ← hd1]
      _ = _ := h1
  have hsep : Pt.Separable := by
    rw [separable_def]
    by_contra hc
    have : resultant Pt (derivative Pt) = 0 := resultant_eq_zero_iff.mpr ⟨Or.inl hPtne, hc⟩
    rw [hresPt] at this
    exact hξres this
  rw [hspec, nzRoots_X_pow_mul L Pt hPt0]
  refine ⟨fun r hr => ?_, ?_⟩
  · have hrr : r ∈ Pt.roots := Multiset.mem_toFinset.mp hr
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mem_roots hPtne, IsRoot, ← coeff_zero_eq_eval_zero] at hrr
      exact hPt0 hrr
    have hne : (X ^ L : ℂ[X]) * Pt ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hPtne
    rw [rootMultiplicity_mul hne, rootMultiplicity_eq_zero (by simp [hr0]), zero_add]
    have h1 := count_roots_le_one hsep r
    rw [count_roots] at h1
    have h2 : 0 < Pt.rootMultiplicity r := (rootMultiplicity_pos hPtne).mpr ((mem_roots hPtne).mp hrr)
    omega
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      hdegPt, hPdeg]

end Circle.S5
