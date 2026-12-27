import P.S5.GenIrred
import P.S5.JacEval

/-!
# S5/RootAvoid — for generic coefficients no root of `f(T^Q, X(T))` lies on `g = 0` (`f ∤ g`)

graphroots.md l.161–168; w2-a89.tex "The single-list root incidence … dominates `{f_i = 0}` … so the
inverse image of a proper closed subset is a proper closed subset; for generic coefficients of list `i`
every root avoids the exception". Algebraic proof, no dimension count:

* `dvd_of_substTQ_dvd`: `f(z^Q, x) ∣ g(z^Q, x)` implies `f ∣ g` (through `optionEquivLeft`, where the
  substitution is `Polynomial.expand`, and mathlib's `contract_mul_expand`);
* `not_reduced_dvd`: the generic reduced polynomial `𝒫̃` (`genRoot f = T^L 𝒫̃`) does not divide the generic
  `𝒢 = g(T^Q, X_ξ(T))` (the substitution `Φ` sends `𝒫̃` to `T^·f(T^Q, ξ_lo)` and `𝒢` to
  `T^· g(T^Q, ξ_lo)`, and `f(T^Q, ξ_lo)` is prime);
* `root_avoid`: `𝒫̃` is irreducible, hence coprime to `𝒢` over `ℂ(ξ)`; clearing denominators in a
  Bezout identity gives `A 𝒫̃ + B 𝒢 = D ∈ ℂ[ξ] \ {0}`; where `D(ξ) ≠ 0` no root is common.
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

theorem dvd_of_expand_dvd {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0) {F G : R[X]}
    (h : expand R p F ∣ expand R p G) : F ∣ G := by
  obtain ⟨H, hH⟩ := h
  refine ⟨Polynomial.contract p H, ?_⟩
  rw [← Polynomial.contract_expand (R := R) (p := p) (f := G) hp, hH, mul_comm, Polynomial.contract_mul_expand hp, mul_comm]

theorem optionEquivLeft_substTQ (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃) (substTQ Q f) =
      expand (MvPolynomial (Idx m₁ m₂ m₃) ℂ) Q (MvPolynomial.optionEquivLeft ℂ _ f) := by
  have h : (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toAlgHom.comp
      (MvPolynomial.aeval fun o : ZX m₁ m₂ m₃ =>
        Option.elim o (MvPolynomial.X none ^ Q) (fun a => MvPolynomial.X (some a))) =
      ((expand (MvPolynomial (Idx m₁ m₂ m₃) ℂ) Q).restrictScalars ℂ).comp
        (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [MvPolynomial.optionEquivLeft_X_none]
    | some a => simp [MvPolynomial.optionEquivLeft_X_some]
  exact congrArg (fun F => F f) h

/-- `f(z^Q, x) ∣ g(z^Q, x) → f ∣ g` -/
theorem dvd_of_substTQ_dvd {Q : ℕ} (hQ : 0 < Q) {f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (h : substTQ Q f ∣ substTQ Q g) : f ∣ g := by
  have h1 := map_dvd (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)) h
  rw [optionEquivLeft_substTQ, optionEquivLeft_substTQ] at h1
  have h2 := dvd_of_expand_dvd hQ.ne' h1
  have h3 := map_dvd (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm h2
  simpa using h3

/-- `gF f ∣ gF g → f ∣ g` -/
theorem dvd_of_gF_dvd (lo : Idx m₁ m₂ m₃ → ℤ) {Q : ℕ} (hQ : 0 < Q)
    {f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (h : gF lo Q f ∣ gF lo Q g) : f ∣ g := by
  rw [gF_eq, gF_eq] at h
  have h1 := map_dvd (MvPolynomial.optionEquivLeft ℂ (Idx m₁ m₂ m₃ × ℤ)).symm h
  simp only [AlgEquiv.symm_apply_apply] at h1
  have h2 := map_dvd (MvPolynomial.killCompl (R := ℂ) (loRen_injective lo)) h1
  rw [MvPolynomial.killCompl_rename_app, MvPolynomial.killCompl_rename_app] at h2
  exact dvd_of_substTQ_dvd hQ h2

/-- `Φ(g(T^Q, X_ξ(T))) = T^{K d} g(T^Q, ξ_lo)` for `g` homogeneous of degree `d` in `x` -/
theorem bigPhi_genRoot (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q K d : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hw : ∀ c ∈ g.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hK : ∀ a, (lo a).toNat ≤ K) (hd : ∀ c ∈ g.support, ∑ a : Idx m₁ m₂ m₃, c (some a) = d) :
    bigPhi lo hi K (genRoot Q lo hi g) = X ^ (K * d) * gF lo Q g := by
  have h1 := theta_genRoot lo hi Q g hw
  have h2 := phi_gB lo Q K d g (fun c hc a ha => ⟨(hw c hc a ha).1, hK a⟩) hd
  rw [← h1] at h2
  exact h2

variable {Q : ℕ} [hQ : Fact Q.Prime]

/-- the generic reduced `𝒫̃` does not divide the generic `g(T^Q, X_ξ(T))` when `f ∤ g` -/
theorem not_reduced_dvd (lo hi : Idx m₁ m₂ m₃ → ℤ) (f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hz : ¬ MvPolynomial.X none ∣ f) (hhom : HomogX f)
    (hhomg : HomogX g)
    (hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hwg : ∀ c ∈ g.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hfg : ¬ f ∣ g) (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) :
    ¬ P ∣ genRoot Q lo hi g := by
  obtain ⟨d, hd⟩ := hhom
  obtain ⟨dg, hdg⟩ := hhomg
  set K := ∑ a : Idx m₁ m₂ m₃, (lo a).toNat
  have hK : ∀ a, (lo a).toNat ≤ K := fun a =>
    Finset.single_le_sum (f := fun a => (lo a).toNat) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have hFp : Prime (gF lo Q f) := (irreducible_gF lo Q f hirr).prime
  have hXF : ¬ X ∣ gF lo Q f := not_X_dvd_gF lo Q hQ.out.pos f hz
  have hkey : X ^ L * bigPhi lo hi K P = X ^ (K * d) * gF lo Q f := by
    have h := bigPhi_genRoot lo hi Q K d f hw hK hd
    rwa [hP, map_mul, map_pow, bigPhi_X] at h
  rintro ⟨H, hH⟩
  have hG := bigPhi_genRoot lo hi Q K dg g hwg hK hdg
  rw [hH, map_mul] at hG
  have hdv : gF lo Q f ∣ X ^ L * (X ^ (K * dg) * gF lo Q g) :=
    ⟨X ^ (K * d) * bigPhi lo hi K H, by rw [← hG, ← mul_assoc, hkey]; ring⟩
  have hXp : ∀ n, ¬ gF lo Q f ∣ X ^ n := fun n h =>
    hXF (hFp.irreducible.dvd_symm Polynomial.irreducible_X (hFp.dvd_of_dvd_pow h))
  rcases hFp.dvd_or_dvd hdv with h1 | h1
  · exact hXp L h1
  · rcases hFp.dvd_or_dvd h1 with h2 | h2
    · exact hXp _ h2
    · exact hfg (dvd_of_gF_dvd lo hQ.out.pos h2)

/-- **root avoidance**: for generic coefficients, `g(r^Q, X(r)) ≠ 0` at every nonzero root `r` of
`f(T^Q, X(T))`, when `f ∤ g` (`f` as in B5.4, `g` homogeneous in `x`) -/
theorem root_avoid (lo hi : Idx m₁ m₂ m₃ → ℤ) (f g : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hirr : Irreducible (substTQ Q f)) (hz : ¬ MvPolynomial.X none ∣ f) (hhom : HomogX f)
    (hhomg : HomogX g)
    (hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hwg : ∀ c ∈ g.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a)
    (hfg : ¬ f ∣ g) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      ∀ r ∈ nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))),
        evalZX (r ^ Q, evalFamily (digitFamily lo hi (fun a u => ξ (a, u))) r) g ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ := id hhom
  set K := ∑ a : Idx m₁ m₂ m₃, (lo a).toNat
  have hK : ∀ a, (lo a).toNat ≤ K := fun a =>
    Finset.single_le_sum (f := fun a => (lo a).toNat) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have hFp : Prime (gF lo Q f) := (irreducible_gF lo Q f hirr).prime
  have hne : genRoot Q lo hi f ≠ 0 := by
    intro h0
    have h := bigPhi_genRoot lo hi Q K d f hw hK hd
    rw [h0, map_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ X_ne_zero) hFp.ne_zero) h.symm
  obtain ⟨P, hP, hPX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hne 0
  rw [C_0, sub_zero] at hP hPX
  have hP0 : P.coeff 0 ≠ 0 := fun h => hPX (X_dvd_iff.mpr h)
  set L := (genRoot Q lo hi f).rootMultiplicity 0
  have hX : ∀ ξ, genSpec ξ (X : (Rξ m₁ m₂ m₃)[X]) = X := fun ξ => by simp [genSpec_apply]
  have hroot : ∀ ξ r, r ∈ nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))) →
      (genSpec ξ P).eval r = 0 := by
    intro ξ r hr
    have hr' := Finset.mem_filter.mp hr
    have h1 := (mem_roots'.mp (Multiset.mem_toFinset.mp hr'.1)).2
    rw [← genSpec_genRoot, hP, map_mul, map_pow, hX, IsRoot, eval_mul, eval_pow, eval_X] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hr'.2)
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
  · refine ⟨P.coeff 0, hP0, fun ξ hξ r hr => ?_⟩
    exfalso
    have h1 := hroot ξ r hr
    rw [eq_C_of_natDegree_eq_zero h0, genSpec_apply, Polynomial.map_C, eval_C] at h1
    exact hξ h1
  · have hirrP := irreducible_reduced lo hi f hirr hz hhom hw L P hP hP0 h0
    have hprim := hirrP.isPrimitive h0.ne'
    set φ := algebraMap (Rξ m₁ m₂ m₃) (FractionRing (Rξ m₁ m₂ m₃))
    have hinj : Function.Injective φ := IsFractionRing.injective _ _
    set G := genRoot Q lo hi g
    have hndvd := not_reduced_dvd lo hi f g hirr hz hhom hhomg hw hwg hfg L P hP
    have hcop : IsCoprime (P.map φ) (G.map φ) := by
      rw [((hprim.irreducible_iff_irreducible_map_fraction_map).mp hirrP).coprime_iff_not_dvd]
      intro hdv
      exact hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map hdv)
    obtain ⟨a, b, hab⟩ := hcop
    obtain ⟨β1, hβ1, ha⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors (Rξ m₁ m₂ m₃)) a
    obtain ⟨β2, hβ2, hb⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors (Rξ m₁ m₂ m₃)) b
    set A := IsLocalization.integerNormalization (nonZeroDivisors (Rξ m₁ m₂ m₃)) a
    set B := IsLocalization.integerNormalization (nonZeroDivisors (Rξ m₁ m₂ m₃)) b
    have ha' : A.map φ = β1 • a := ha
    have hb' : B.map φ = β2 • b := hb
    have hid : C β2 * A * P + C β1 * B * G = C (β1 * β2) := by
      apply Polynomial.map_injective φ hinj
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha', hb',
        Algebra.smul_def, Polynomial.algebraMap_apply, map_mul, C_mul]
      linear_combination (C (φ β1) * C (φ β2)) * hab
    have hD : β1 * β2 ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hβ1) (nonZeroDivisors.ne_zero hβ2)
    refine ⟨β1 * β2, hD, fun ξ hξ r hr hg => ?_⟩
    have h1 : (genSpec ξ (C β2 * A * P + C β1 * B * G)).eval r =
        (genSpec ξ (C (β1 * β2))).eval r := by rw [hid]
    have hG : (genSpec ξ G).eval r = 0 := by rw [genSpec_genRoot, eval_rootPoly]; exact hg
    have hL : (genSpec ξ (C β2 * A * P + C β1 * B * G)).eval r = 0 := by
      simp only [map_add, map_mul, eval_add, eval_mul, hroot ξ r hr, hG, mul_zero, zero_add]
    have hR : (genSpec ξ (C (β1 * β2))).eval r = MvPolynomial.eval ξ (β1 * β2) := by
      rw [genSpec_apply, Polynomial.map_C, eval_C]
    rw [hL, hR] at h1
    exact hξ h1.symm

end Circle.S5c
