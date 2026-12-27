import P.S5.TwoGal

/-!
# QE/PhaseTwo — double transitivity of the generic reduced polynomial `T^{−L} f(T^Q, X(T))` for any `Q > 0`

the width argument (`S5/GenIrred.lean`, `S5/TwoGal.lean`) proved, for the Theorem A root polynomial, that
the generic reduced polynomial `𝒫̃` is irreducible and separable over `ℂ(ξ)` once `f(z^Q, x)` is irreducible, and that
its Galois group is doubly transitive given the library fact `LTensor` (tensor product of domains over `ℂ`). The
primality of `Q` is used there only as `0 < Q`. This file restates the results it needs with `0 < Q`
(`irreducible_reduced'`, `separable_reduced'`, `resultant_reduced_ne_zero'`: the proofs, unchanged except for the
positivity), and the double transitivity in the splitting field of `𝒫̃` (`two_trans_own`), for use with the
quarter's phases `F(ζ_j T^{Q/d}, X(T))` (`Q/d` is not prime).
-/

open Polynomial Finset

noncomputable section

namespace Circle.QE

open Circle Circle.S5 Circle.S5c

variable {m₁ m₂ m₃ : ℕ}

/-- `irreducible_reduced` with `0 < Q` in place of `Q` prime -/
theorem irreducible_reduced' {Q : ℕ} (hQ : 0 < Q) (lo hi : Idx m₁ m₂ m₃ → ℤ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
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
  have hXF : ¬ X ∣ F := not_X_dvd_gF lo Q hQ f hz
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

/-- `separable_reduced` with `0 < Q` -/
theorem separable_reduced' {Q : ℕ} (hQ : 0 < Q) (lo hi : Idx m₁ m₂ m₃ → ℤ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hz : ¬ MvPolynomial.X none ∣ f) (hhom : HomogX f)
    (hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0) :
    (P.map (algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃)))).Separable := by
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · rw [eq_C_of_natDegree_eq_zero h0, Polynomial.map_C, Polynomial.separable_C]
    refine IsUnit.mk0 _ ?_
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact hP0
  · have hirrP := irreducible_reduced' hQ lo hi f hirr hz hhom hw L P hP hP0 h0
    have hprim := hirrP.isPrimitive h0.ne'
    exact ((hprim.irreducible_iff_irreducible_map_fraction_map).mp hirrP).separable

/-- `resultant_reduced_ne_zero` with `0 < Q` -/
theorem resultant_reduced_ne_zero' {Q : ℕ} (hQ : 0 < Q) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hz : ¬ MvPolynomial.X none ∣ f) (hhom : HomogX f)
    (hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0) :
    resultant P (derivative P) ≠ 0 := by
  set φ := algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃))
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hsep := separable_reduced' hQ lo hi f hirr hz hhom hw L P hP hP0
  intro h0
  have h1 := resultant_map_map P (derivative P) P.natDegree (derivative P).natDegree φ
  rw [h0, map_zero, ← derivative_map] at h1
  rw [← natDegree_map_eq_of_injective hinj P,
    ← natDegree_map_eq_of_injective hinj (derivative P), ← derivative_map] at h1
  exact (resultant_eq_zero_iff.mp h1).2 hsep

/-- **double transitivity in the splitting field of `𝒫̃`** (`galoisTwoTransitive_of_LT`, any `Q > 0`, the
irreducibility of `f(z^Q, x)` as a hypothesis) -/
theorem two_trans_own {Q : ℕ} (hL : LTensor) (i : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hOL : OnlyList i f)
    (hirr : Irreducible (substTQ Q f)) (hz : ¬ MvPolynomial.X none ∣ f) (hhom : HomogX f) (hQ : 0 < Q)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (h2d : TwoDigits i lo hi)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0) :
    ∀ u v : Fin 2 ↪ (redK P).rootSet (Lξ P), ∃ σ : Lξ P ≃ₐ[Kξ m₁ m₂ m₃] Lξ P, ∀ j, σ (u j) = v j := by
  classical
  have hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a := fun c hc a ha => by
    have := h2d a (hOL c hc a ha); omega
  have hsep := resultant_reduced_ne_zero' hQ lo hi f hirr hz hhom hw L P hP hP0
  intro u v
  by_cases hN : P.natDegree < 2
  · exfalso
    have hne : (u 0 : Lξ P) ≠ u 1 := fun h => by
      have := u.injective (Subtype.ext h); exact absurd this (by decide)
    have hm : ∀ j, (u j : Lξ P) ∈ ((redK P).aroots (Lξ P)).toFinset := fun j =>
      Multiset.mem_toFinset.mpr (mem_aroots'.mpr (mem_rootSet'.mp (u j).2))
    have h1 := Finset.one_lt_card.mpr ⟨_, hm 0, _, hm 1, hne⟩
    have h2 : ((redK P).aroots (Lξ P)).toFinset.card ≤ ((redK P).map (algebraMap _ (Lξ P))).natDegree :=
      (Multiset.toFinset_card_le ((redK P).aroots (Lξ P))).trans (card_roots' _)
    rw [natDegree_map, natDegree_map_eq_of_injective (IsFractionRing.injective _ _)] at h2
    omega
  push Not at hN
  have hirrP := irreducible_reduced' hQ lo hi f hirr hz hhom hw L P hP hP0 (by omega)
  have hprim : P.IsPrimitive := hirrP.isPrimitive (by omega)
  have hirrK : Irreducible (redK P) := (hprim.irreducible_iff_irreducible_map_fraction_map).mp hirrP
  have hJ := J'_prime hL Q f hOL hirr.prime L P hP h2d (exists_eval_point Q lo hi f L P hP hP0 hsep hN)
  exact GalCopy.two_transitive_of_irreducible (redK P) hirrK
    (fun c hc => Gc_irreducible P hP0 hsep hirrP hN hJ c hc) u v

end Circle.QE
