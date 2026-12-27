import P.S3.PolarCorrected
import P.S3.SpecTwo
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# S3/OrdField — the fields of the polar chart and a valuation ring over the `s`-adic local ring

* `ι : ℂ(z,x) → ℂ(s,v,t)`, induced by the projected chart `polarSubE` (`z = 1 + s`,
  `x_a = (π v)_a + s t_l e_l(a)`), injective because `polarSubE` has a left inverse into `ℂ(z,x)`
  (`back_polarSubE`);
* `emb : ℂ(v,t) → ℂ(s,v,t)` (the residue field back into `ℂ(s,v,t)`);
* `Ω` = algebraic closure of `ℂ(s,v,t)`, `κ : K̄ → Ω` over `ℂ(z,x)` (`κ ∘ algebraMap = φ ∘ ι`);
* a valuation subring `V` of `Ω` dominating the local ring of `ℂ[s,v,t]` at `ker red0` (`s = 0`)
  (`IsLocalRing.exists_factor_valuationRing`, the library's Chevalley extension).
Consequences: `RegRed f g` gives `φ f ∈ V` and `φ f ≡ φ (emb g)` modulo the maximal ideal of `V`
(`regRed_val`); `φ s` is a nonunit of `V`; nonzero elements of `ℂ(v,t)` go to units.
-/

open MvPolynomial Circle

noncomputable section

namespace S3

namespace PV

variable {m₁ m₂ m₃ : ℕ}

abbrev Rst (m₁ m₂ m₃ : ℕ) := MvPolynomial (SV m₁ m₂ m₃) ℂ
abbrev Rvt (m₁ m₂ m₃ : ℕ) := MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ

/-! ## `ι` -/

/-- the list sum of the generic point -/
def uGen (l : Fin 3) : Kzx m₁ m₂ m₃ :=
  ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), genPt (some b)

theorem z_sub_one_ne : (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) - 1 ≠ 0 := by
  intro h
  have : (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) (X none - 1) = 0 := by
    rw [map_sub, map_one]; exact h
  rw [IsFractionRing.to_map_eq_zero_iff] at this
  have h2 := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) this
  simp at h2

/-- a left inverse of `polarSubE` into `ℂ(z,x)` -/
def back : MvPolynomial (SV m₁ m₂ m₃) ℂ →ₐ[ℂ] Kzx m₁ m₂ m₃ :=
  aeval fun o => match o with
    | none => genPt none - 1
    | some (Sum.inl a) => genPt (some a) - uGen (listOf a) * algebraMap ℂ _ (eVec (listOf a) a)
    | some (Sum.inr l) => uGen l / (genPt none - 1)

theorem back_polarSubE (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    back (polarSubE p) = algebraMap _ (Kzx m₁ m₂ m₃) p := by
  have : (back.comp polarSubE : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] Kzx m₁ m₂ m₃) =
      IsScalarTower.toAlgHom ℂ _ _ := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · simp [polarSubE, back, genPt]
    · simp only [AlgHom.comp_apply, polarSubE, aeval_X, IsScalarTower.coe_toAlgHom', map_add,
        map_mul, map_sub, map_sum, algHom_C]
      simp only [back, aeval_X, MvPolynomial.algebraMap_eq]
      have hz := z_sub_one_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
      have hsum : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
          (genPt (some b) - uGen (listOf b) * algebraMap ℂ (Kzx m₁ m₂ m₃) (eVec (listOf b) b)) = 0 := by
        rw [Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl (fun b hb => by
          rw [(Finset.mem_filter.1 hb).2] : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ =>
            listOf b = listOf a), uGen (listOf b) * algebraMap ℂ (Kzx m₁ m₂ m₃) (eVec (listOf b) b) =
            uGen (listOf a) * algebraMap ℂ (Kzx m₁ m₂ m₃) (eVec (listOf a) b))]
        rw [← Finset.mul_sum, ← map_sum, sum_eVec rfl, map_one, mul_one]
        simp [uGen]
      rw [hsum, mul_div_cancel₀ _ hz]
      simp [genPt]
  exact congrArg (fun F => F p) this

theorem polarSubE_injective : Function.Injective (polarSubE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  intro p q h
  have := congrArg back h
  rw [back_polarSubE, back_polarSubE] at this
  exact IsFractionRing.injective _ _ this

theorem inj_ι : Function.Injective
    ((algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)).comp
      (polarSubE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom) :=
  (IsFractionRing.injective _ _).comp polarSubE_injective

/-- `ι : ℂ(z,x) → ℂ(s,v,t)` -/
def ι : Kzx m₁ m₂ m₃ →+* Kst m₁ m₂ m₃ := IsFractionRing.lift inj_ι

@[simp] theorem ι_alg (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ι (algebraMap _ _ p) = algebraMap _ (Kst m₁ m₂ m₃) (polarSubE p) :=
  IsFractionRing.lift_algebraMap inj_ι p

theorem ι_genPt (o : ZX m₁ m₂ m₃) :
    ι (genPt o) = algebraMap _ (Kst m₁ m₂ m₃) (polarSubE (X o)) := ι_alg _

theorem ι_C (c : ℂ) : ι (algebraMap ℂ (Kzx m₁ m₂ m₃) c) = algebraMap ℂ _ c := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ), ι_alg, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply]

/-! ## `emb` -/

theorem inj_emb : Function.Injective
    ((algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)).comp
      (rename (some : (Idx m₁ m₂ m₃ ⊕ Fin 3) → SV m₁ m₂ m₃)).toRingHom) :=
  (IsFractionRing.injective _ _).comp (rename_injective _ (Option.some_injective _))

/-- `emb : ℂ(v,t) → ℂ(s,v,t)` -/
def emb : Kvt m₁ m₂ m₃ →+* Kst m₁ m₂ m₃ := IsFractionRing.lift inj_emb

@[simp] theorem emb_alg (p : Rvt m₁ m₂ m₃) :
    emb (algebraMap _ _ p) = algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (rename some p) :=
  IsFractionRing.lift_algebraMap inj_emb p

theorem red0_rename (p : Rvt m₁ m₂ m₃) : red0 (rename some p) = p := by
  rw [red0, aeval_rename]
  conv_rhs => rw [← MvPolynomial.aeval_X_left_apply p]
  rfl

/-! ## `Ω`, `κ` -/

abbrev Ω (m₁ m₂ m₃ : ℕ) := AlgebraicClosure (Kst m₁ m₂ m₃)

/-- `φ : ℂ(s,v,t) → Ω` -/
abbrev φ : Kst m₁ m₂ m₃ →+* Ω m₁ m₂ m₃ := algebraMap _ _

/-- `ℂ(z,x)` acts on `Ω` through `ι` -/
def algZ : Algebra (Kzx m₁ m₂ m₃) (Ω m₁ m₂ m₃) := (φ.comp ι).toAlgebra

/-- `κ : K̄ → Ω` over `ℂ(z,x)` -/
def κ : Kbar m₁ m₂ m₃ →+* Ω m₁ m₂ m₃ :=
  letI := algZ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  (IsAlgClosed.lift : Kbar m₁ m₂ m₃ →ₐ[Kzx m₁ m₂ m₃] Ω m₁ m₂ m₃).toRingHom

theorem κ_alg (y : Kzx m₁ m₂ m₃) : κ (algebraMap _ (Kbar m₁ m₂ m₃) y) = φ (ι y) := by
  letI := algZ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  exact (IsAlgClosed.lift : Kbar m₁ m₂ m₃ →ₐ[Kzx m₁ m₂ m₃] Ω m₁ m₂ m₃).commutes y

/-! ## the valuation ring -/

/-- the prime `s = 0` -/
abbrev P0 (m₁ m₂ m₃ : ℕ) : Ideal (Rst m₁ m₂ m₃) :=
  RingHom.ker (red0 : Rst m₁ m₂ m₃ →ₐ[ℂ] Rvt m₁ m₂ m₃).toRingHom

instance : (P0 m₁ m₂ m₃).IsPrime := RingHom.ker_isPrime _

abbrev Rloc (m₁ m₂ m₃ : ℕ) := Localization.AtPrime (P0 m₁ m₂ m₃)

theorem unit_of_red0 {p : Rst m₁ m₂ m₃} (hp : red0 p ≠ 0) :
    IsUnit (φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) p)) := by
  refine IsUnit.mk0 _ ?_
  rw [map_ne_zero, Ne, IsFractionRing.to_map_eq_zero_iff]
  rintro rfl; exact hp (map_zero _)

/-- `ℂ[s,v,t]_{(s)} → Ω` -/
def θ : Rloc m₁ m₂ m₃ →+* Ω m₁ m₂ m₃ :=
  IsLocalization.lift (M := (P0 m₁ m₂ m₃).primeCompl)
    (g := φ.comp (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃))) fun y =>
      unit_of_red0 (fun h => y.2 (by simpa [P0] using h))

theorem θ_alg (p : Rst m₁ m₂ m₃) :
    θ (algebraMap _ (Rloc m₁ m₂ m₃) p) = φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) p) :=
  IsLocalization.lift_eq _ _

theorem exists_V : ∃ (V : ValuationSubring (Ω m₁ m₂ m₃)) (h : ∀ r, θ r ∈ V.toSubring),
    IsLocalHom ((θ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).codRestrict V.toSubring h) :=
  IsLocalRing.exists_factor_valuationRing _

/-- the chosen valuation ring of `Ω` -/
def V : ValuationSubring (Ω m₁ m₂ m₃) := (exists_V (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).choose

theorem θ_mem (r : Rloc m₁ m₂ m₃) : θ r ∈ (V : ValuationSubring (Ω m₁ m₂ m₃)) :=
  (exists_V (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).choose_spec.1 r

theorem θ_local : IsLocalHom ((θ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).codRestrict
    (V : ValuationSubring (Ω m₁ m₂ m₃)).toSubring θ_mem) :=
  (exists_V (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).choose_spec.2

/-- the valuation of `V` -/
abbrev val : Valuation (Ω m₁ m₂ m₃) (V : ValuationSubring (Ω m₁ m₂ m₃)).ValueGroup :=
  (V : ValuationSubring (Ω m₁ m₂ m₃)).valuation

/-- polynomials are integral -/
theorem val_poly (p : Rst m₁ m₂ m₃) : val (φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) p)) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ← θ_alg]; exact θ_mem _

/-- polynomials with nonzero reduction are units -/
theorem val_poly_unit {p : Rst m₁ m₂ m₃} (hp : red0 p ≠ 0) :
    val (φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) p)) = 1 := by
  have hu : IsUnit (algebraMap (Rst m₁ m₂ m₃) (Rloc m₁ m₂ m₃) p) :=
    IsLocalization.map_units (Rloc m₁ m₂ m₃) (⟨p, fun h => hp (by simpa [P0] using h)⟩ :
      (P0 m₁ m₂ m₃).primeCompl)
  have hu' := hu.map ((θ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).codRestrict
    (V : ValuationSubring (Ω m₁ m₂ m₃)).toSubring θ_mem)
  rw [← θ_alg]
  exact ((V : ValuationSubring (Ω m₁ m₂ m₃)).valuation_eq_one_iff _).1 hu'

/-- polynomials with zero reduction are in the maximal ideal -/
theorem val_poly_lt {p : Rst m₁ m₂ m₃} (hp : red0 p = 0) :
    val (φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) p)) < 1 := by
  have hm : algebraMap (Rst m₁ m₂ m₃) (Rloc m₁ m₂ m₃) p ∈ IsLocalRing.maximalIdeal (Rloc m₁ m₂ m₃) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (by simpa [P0] using hp)
  have hnu : ¬ IsUnit (algebraMap (Rst m₁ m₂ m₃) (Rloc m₁ m₂ m₃) p) := hm
  have hnu' : ¬ IsUnit (((θ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).codRestrict
      (V : ValuationSubring (Ω m₁ m₂ m₃)).toSubring θ_mem) (algebraMap _ _ p)) := by
    haveI := θ_local (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    exact fun h => hnu (isUnit_of_map_unit _ _ h)
  rw [← θ_alg]
  have hle := (ValuationSubring.valuation_le_one_iff _ _).2 (θ_mem (algebraMap (Rst m₁ m₂ m₃) (Rloc m₁ m₂ m₃) p))
  refine lt_of_le_of_ne hle fun he => hnu' ?_
  exact ((V : ValuationSubring (Ω m₁ m₂ m₃)).valuation_eq_one_iff _).2 he

/-- `s` -/
abbrev sΩ : Ω m₁ m₂ m₃ := φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (X none))

theorem val_s_lt : val (sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) < 1 :=
  val_poly_lt (by simp [red0])

theorem sΩ_ne : (sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ≠ 0 := by
  rw [sΩ, map_ne_zero, Ne, IsFractionRing.to_map_eq_zero_iff]; exact X_ne_zero _

/-- the residue embedding into `Ω` -/
abbrev ψ : Kvt m₁ m₂ m₃ →+* Ω m₁ m₂ m₃ := φ.comp emb

/-- elements of `ℂ(v,t)` are integral -/
theorem val_ψ_le (g : Kvt m₁ m₂ m₃) : val (ψ g) ≤ 1 := by
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Rvt m₁ m₂ m₃)) g
  simp only [RingHom.comp_apply, IsFractionRing.mk'_eq_div, map_div₀, emb_alg, map_div₀]
  have hd : red0 (rename some (d : Rvt m₁ m₂ m₃)) ≠ 0 := by
    rw [red0_rename]; exact nonZeroDivisors.coe_ne_zero d
  rw [val_poly_unit hd, div_one]; exact val_poly _

/-- nonzero elements of `ℂ(v,t)` are units -/
theorem val_ψ_unit {g : Kvt m₁ m₂ m₃} (hg : g ≠ 0) : val (ψ g) = 1 := by
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Rvt m₁ m₂ m₃)) g
  simp only [RingHom.comp_apply, IsFractionRing.mk'_eq_div, map_div₀, emb_alg] at hg ⊢
  have hd : red0 (rename some (d : Rvt m₁ m₂ m₃)) ≠ 0 := by
    rw [red0_rename]; exact nonZeroDivisors.coe_ne_zero d
  have hn : red0 (rename some n) ≠ 0 := by
    rw [red0_rename]; rintro rfl; simp at hg
  rw [val_poly_unit hd, val_poly_unit hn, div_one]

/-- **`RegRed` in `V`**: a regular element is integral, congruent to its reduction -/
theorem regRed_val {f : Kst m₁ m₂ m₃} {g : Kvt m₁ m₂ m₃} (h : RegRed f g) :
    val (φ f) ≤ 1 ∧ val (φ f - ψ g) < 1 := by
  obtain ⟨N, Dn, hD, h1, h2⟩ := h
  set A := algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)
  have hD0 : A Dn ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; rintro rfl; exact hD (map_zero _)
  have hf : f = A N / A Dn := by rw [eq_div_iff hD0, h1]
  have hrD : algebraMap _ (Kvt m₁ m₂ m₃) (red0 Dn) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hD
  have hg : g = algebraMap _ (Kvt m₁ m₂ m₃) (red0 N) / algebraMap _ _ (red0 Dn) := by
    rw [eq_div_iff hrD, h2]
  have hvD := val_poly_unit hD
  constructor
  · rw [hf, map_div₀, map_div₀, hvD, div_one]; exact val_poly _
  · -- `f - emb g = (N D' - N' D) / (D D')`
    have hD' : red0 (rename (some : (Idx m₁ m₂ m₃ ⊕ Fin 3) → SV m₁ m₂ m₃) (red0 Dn)) ≠ 0 := by
      rw [red0_rename]; exact hD
    have hD'0 : A (rename (some : (Idx m₁ m₂ m₃ ⊕ Fin 3) → SV m₁ m₂ m₃) (red0 Dn)) ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]; rintro h; rw [h, map_zero] at hD'; exact hD' rfl
    have he : f - emb g = A (N * rename some (red0 Dn) - Dn * rename some (red0 N)) /
        A (Dn * rename some (red0 Dn)) := by
      rw [hf, hg, map_div₀, emb_alg, emb_alg, div_sub_div _ _ hD0 hD'0, map_sub, map_mul, map_mul,
        map_mul]
    have hr : red0 (N * rename some (red0 Dn) - Dn * rename some (red0 N)) = 0 := by
      simp only [map_sub, map_mul, red0_rename]; ring
    have hu : red0 (Dn * rename some (red0 Dn)) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hD hD'
    show val (φ f - φ (emb g)) < 1
    rw [← map_sub, he, map_div₀, map_div₀, val_poly_unit hu, div_one]
    exact val_poly_lt hr

end PV

end S3
