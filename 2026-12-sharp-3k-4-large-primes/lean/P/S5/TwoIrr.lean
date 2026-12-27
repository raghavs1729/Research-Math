import P.S5.TwoPrime
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Integral

/-!
# S5/TwoIrr — `𝒫̃/(T − c)` is irreducible over `ℂ(ξ)(c)` when `(𝒫̃(t₁), 𝒫̃(t₂))` is prime

If `G = 𝒫̃/(T − c) = g h` over `F = K(c)` with `g, h` of positive degree, clear denominators:
`ĝ ĥ = r Ĝ + 𝒫̃(t₁) S` in `ℂ[ξ][t₁][t₂]` (`Ĝ = (𝒫̃(t₂) − 𝒫̃(t₁))/(t₂ − t₁)`; Gauss's lemma for the kernel of
`t₁ ↦ c`). In `R2/J'` (a domain) `Ĝ = 0`, so `ĝ` or `ĥ` lies in `J'`; evaluating at `t₁ = c`, `t₂ = T` in
`F[T]/(G)` gives `G ∣ g` (or `h`), against the degrees.
-/

open Polynomial Finset IntermediateField

set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

section

variable (P : (Rξ m₁ m₂ m₃)[X]) (c : Lξ P)

/-- `F = ℂ(ξ)(c)` -/
abbrev Fc := IntermediateField.adjoin (Kξ m₁ m₂ m₃) ({c} : Set (Lξ P))

def gc : Fc P c := AdjoinSimple.gen (Kξ m₁ m₂ m₃) c

def aRF : Rξ m₁ m₂ m₃ →+* Fc P c :=
  (algebraMap (Kξ m₁ m₂ m₃) (Fc P c)).comp (algebraMap (Rξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃))

def φc : (Rξ m₁ m₂ m₃)[X] →+* Fc P c := eval₂RingHom (aRF P c) (gc P c)

theorem aRF_injective : Function.Injective (aRF P c) := by
  intro x y h
  simp only [aRF, RingHom.comp_apply] at h
  exact IsFractionRing.injective _ _ (RingHom.injective _ h)

theorem coe_φc (q : (Rξ m₁ m₂ m₃)[X]) :
    algebraMap (Fc P c) (Lξ P) (φc P c q) = aeval c (q.map (algebraMap (Rξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃))) := by
  rw [φc, coe_eval₂RingHom, hom_eval₂, gc, AdjoinSimple.algebraMap_gen, aeval_def, eval₂_map]
  congr 1

theorem φc_C (r : Rξ m₁ m₂ m₃) : φc P c (C r) = aRF P c r := by simp [φc]

theorem φc_comp_C : (φc P c).comp C = aRF P c := RingHom.ext fun r => φc_C P c r

variable {P c}

theorem φc_P (hc : c ∈ (redK P).rootSet (Lξ P)) : φc P c P = 0 := by
  apply (algebraMap (Fc P c) (Lξ P)).injective
  rw [coe_φc, map_zero]
  exact (mem_rootSet'.mp hc).2

/-- the kernel of `t₁ ↦ c` is `(𝒫̃)` (Gauss) -/
theorem dvd_of_φc (hirrK : Irreducible (redK P)) (hprim : P.IsPrimitive)
    (hc : c ∈ (redK P).rootSet (Lξ P)) (q : (Rξ m₁ m₂ m₃)[X]) (hq : φc P c q = 0) : P ∣ q := by
  have h1 : aeval c (q.map (algebraMap (Rξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃))) = 0 := by
    rw [← coe_φc, hq, map_zero]
  have h2 := minpoly.dvd (Kξ m₁ m₂ m₃) c h1
  rw [← minpoly.eq_of_irreducible hirrK (mem_rootSet'.mp hc).2] at h2
  refine hprim.dvd_of_fraction_map_dvd_fraction_map (dvd_trans ?_ h2)
  exact dvd_mul_right _ _

/-- every element of `F` is `q(c)/r` -/
theorem lift_elem (hc : c ∈ (redK P).rootSet (Lξ P)) (y : Fc P c) :
    ∃ (q : (Rξ m₁ m₂ m₃)[X]) (r : Rξ m₁ m₂ m₃), r ≠ 0 ∧ φc P c q = aRF P c r * y := by
  have hint : IsAlgebraic (Kξ m₁ m₂ m₃) c :=
    ⟨redK P, (Polynomial.map_ne_zero_iff (algebraMap (Kξ m₁ m₂ m₃) (Lξ P)).injective).mp (mem_rootSet'.mp hc).1, (mem_rootSet'.mp hc).2⟩
  have hy : (y : Lξ P) ∈ Algebra.adjoin (Kξ m₁ m₂ m₃) ({c} : Set (Lξ P)) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint]; exact y.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨qK, hqK⟩ := hy
  obtain ⟨b, hb, hbq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Rξ m₁ m₂ m₃)) qK
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors (Rξ m₁ m₂ m₃)) qK, b,
    nonZeroDivisors.ne_zero hb, ?_⟩
  apply (algebraMap (Fc P c) (Lξ P)).injective
  have hqK' : aeval c qK = (y : Lξ P) := hqK
  rw [coe_φc, hbq, Algebra.smul_def, map_mul, Polynomial.algebraMap_apply, aeval_C, hqK', map_mul]
  simp only [aRF, RingHom.comp_apply]
  rw [← IsScalarTower.algebraMap_apply]
  rfl

/-- every polynomial over `F` times a constant lifts to `ℂ[ξ][t₁][t₂]` -/
theorem lift_poly (hc : c ∈ (redK P).rootSet (Lξ P)) (g : (Fc P c)[X]) :
    ∃ (ĝ : (Rξ m₁ m₂ m₃)[X][X]) (r : Rξ m₁ m₂ m₃), r ≠ 0 ∧ ĝ.map (φc P c) = C (aRF P c r) * g := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    obtain ⟨ĝ₁, r₁, hr₁, e₁⟩ := h₁
    obtain ⟨ĝ₂, r₂, hr₂, e₂⟩ := h₂
    refine ⟨C (C r₂) * ĝ₁ + C (C r₁) * ĝ₂, r₁ * r₂, mul_ne_zero hr₁ hr₂, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e₁, e₂, map_C, map_C, φc_C, φc_C,
      map_mul, C_mul]
    ring
  | monomial n y =>
    obtain ⟨q, r, hr, e⟩ := lift_elem hc y
    refine ⟨monomial n q, r, hr, ?_⟩
    rw [map_monomial, e, C_mul_monomial]

end

section main

variable (P : (Rξ m₁ m₂ m₃)[X]) (c : Lξ P)

/-- `G = 𝒫̃/(T − c)` over `F` -/
def Gc : (Fc P c)[X] := ((redK P).map (algebraMap (Kξ m₁ m₂ m₃) (Fc P c))) /ₘ (X - C (gc P c))

theorem redK_map_eq : (redK P).map (algebraMap (Kξ m₁ m₂ m₃) (Fc P c)) = P.map (aRF P c) := by
  show (P.map _).map _ = _
  rw [Polynomial.map_map]; rfl

variable {P c}

theorem isRoot_gc (hc : c ∈ (redK P).rootSet (Lξ P)) :
    IsRoot ((redK P).map (algebraMap (Kξ m₁ m₂ m₃) (Fc P c))) (gc P c) := by
  rw [redK_map_eq, IsRoot, eval_map, ← coe_eval₂RingHom, ← φc]
  exact φc_P hc

theorem Gc_fac (hc : c ∈ (redK P).rootSet (Lξ P)) :
    (X - C (gc P c)) * Gc P c = P.map (aRF P c) := by
  rw [Gc, mul_divByMonic_eq_iff_isRoot.mpr (isRoot_gc hc), redK_map_eq]

variable (P)

/-- `Ĝ = (𝒫̃(t₂) − 𝒫̃(t₁))/(t₂ − t₁)` -/
def Ghat : (Rξ m₁ m₂ m₃)[X][X] := (P.map C - C P) /ₘ (X - C X)

theorem Ghat_fac : (X - C X) * Ghat P = P.map C - C P := by
  rw [Ghat, mul_divByMonic_eq_iff_isRoot, IsRoot, eval_sub, eval_C, eval_map, eval₂_C_X, sub_self]

variable {P}

theorem Ghat_map (hc : c ∈ (redK P).rootSet (Lξ P)) : (Ghat P).map (φc P c) = Gc P c := by
  have hne : (X - C (gc P c)) ≠ 0 := X_sub_C_ne_zero _
  apply mul_left_cancel₀ hne
  rw [Gc_fac hc]
  have h := congrArg (Polynomial.map (φc P c)) (Ghat_fac P)
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, map_C, Polynomial.map_sub,
    Polynomial.map_map, map_C, φc_P hc, C_0, sub_zero, φc_comp_C] at h
  rw [← h]
  congr 2
  simp [φc]

/-- the evaluation `t₁ ↦ c`, `t₂ ↦ T`, `ξ ↦ ξ` into `F[T]/(G)` -/
def chi0 (P : (Rξ m₁ m₂ m₃)[X]) (c : Lξ P) : Big m₁ m₂ m₃ →+* AdjoinRoot (Gc P c) :=
  MvPolynomial.eval₂Hom ((AdjoinRoot.of (Gc P c)).comp ((aRF P c).comp MvPolynomial.C))
    (fun w => match w with
      | none => AdjoinRoot.of (Gc P c) (gc P c)
      | some none => AdjoinRoot.root (Gc P c)
      | some (some p) => AdjoinRoot.of (Gc P c) (aRF P c (MvPolynomial.X p)))

theorem chi0_ι₂ (q : (Rξ m₁ m₂ m₃)[X][X]) :
    chi0 P c (ι₂ q) = AdjoinRoot.mk (Gc P c) (q.map (φc P c)) := by
  have h : (chi0 P c).comp ι₂ = (AdjoinRoot.mk (Gc P c)).comp (mapRingHom (φc P c)) := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · have h2 : (chi0 P c).comp (eval₂RingHom ιR t₁B) = (AdjoinRoot.of (Gc P c)).comp (φc P c) := by
        refine Polynomial.ringHom_ext (fun r => ?_) ?_
        · have h3 : (chi0 P c).comp ιR = (AdjoinRoot.of (Gc P c)).comp (aRF P c) := by
            refine MvPolynomial.ringHom_ext (fun z => ?_) (fun p => ?_)
            · simp [chi0, ιR]
            · simp [chi0, ιR]
          have := congrArg (fun F => F r) h3
          simpa [φc] using this
        · simp [chi0, t₁B, φc, gc]
      have := congrArg (fun F => F q) h2
      simpa [ι₂, AdjoinRoot.mk_C] using this
    · simp [chi0, ι₂, t₂B]
  exact congrArg (fun F => F q) h

theorem isUnit_mk_of_coprime {F : Type*} [Field F] {G q : F[X]} (h : IsCoprime q G) :
    IsUnit (AdjoinRoot.mk G q) := by
  obtain ⟨a, b, hab⟩ := h
  refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk G a, ?_⟩
  have := congrArg (AdjoinRoot.mk G) hab
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at this
  rw [mul_comm]; exact this

theorem chi0_isUnit (hc : c ∈ (redK P).rootSet (Lξ P)) (hP0 : P.coeff 0 ≠ 0)
    (hsep : resultant P (derivative P) ≠ 0) : IsUnit (chi0 P c sB) := by
  have hfac := Gc_fac hc
  have hmapne : P.map (aRF P c) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (aRF_injective P c)).mpr fun h => hP0 (by rw [h, coeff_zero])
  have hc0 : gc P c ≠ 0 := by
    intro h0
    have h := congrArg (fun p => p.coeff 0) hfac
    simp only [h0, C_0, sub_zero, coeff_X_mul_zero, coeff_map] at h
    exact hP0 ((map_eq_zero_iff _ (aRF_injective P c)).mp h.symm)
  have hX : IsCoprime X (Gc P c) := by
    rw [irreducible_X.coprime_iff_not_dvd]
    rintro ⟨q, hq⟩
    apply hP0
    have h := congrArg (fun p => p.coeff 0) hfac
    rw [hq] at h
    simp only [coeff_map] at h
    rw [show (X - C (gc P c)) * (X * q) = X * ((X - C (gc P c)) * q) by ring, coeff_X_mul_zero] at h
    exact (map_eq_zero_iff _ (aRF_injective P c)).mp h.symm
  have hXc : IsCoprime (X - C (gc P c)) (Gc P c) := by
    rw [(irreducible_X_sub_C _).coprime_iff_not_dvd]
    rintro ⟨q, hq⟩
    have hs : (P.map (aRF P c)).Separable := by
      have h := (redK_separable P hP0 hsep).map (f := algebraMap (Kξ m₁ m₂ m₃) (Fc P c))
      rwa [redK_map_eq] at h
    have hsq := hs.squarefree (X - C (gc P c)) ⟨q, by rw [← hfac, hq]; ring⟩
    exact not_isUnit_X_sub_C _ hsq
  simp only [sB, map_mul, map_sub]
  refine ((?_ : IsUnit _).mul ?_).mul ?_
  · simpa [chi0, t₁B] using (IsUnit.mk0 _ hc0).map (AdjoinRoot.of (Gc P c))
  · have := isUnit_mk_of_coprime hX
    simpa [chi0, t₂B] using this
  · have h := isUnit_mk_of_coprime hXc
    have e : AdjoinRoot.mk (Gc P c) (X - C (gc P c)) = chi0 P c t₂B - chi0 P c t₁B := by
      rw [RingHom.map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      simp [chi0, t₁B, t₂B]
    rw [← e]; exact h

end main

/-- **`𝒫̃/(T − c)` is irreducible over `ℂ(ξ)(c)`** when `(𝒫̃(t₁), 𝒫̃(t₂))` is prime in `R2` -/
theorem Gc_irreducible (P : (Rξ m₁ m₂ m₃)[X]) (hP0 : P.coeff 0 ≠ 0)
    (hsep : resultant P (derivative P) ≠ 0) (hirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    (hJ : (Ideal.span ({algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) (ι₂ (C P)),
      algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃) (ι₂ (P.map C))} : Set (R2 m₁ m₂ m₃))).IsPrime)
    (c : Lξ P) (hc : c ∈ (redK P).rootSet (Lξ P)) : Irreducible (Gc P c) := by
  classical
  set A := algebraMap (Big m₁ m₂ m₃) (R2 m₁ m₂ m₃)
  set J' := Ideal.span ({A (ι₂ (C P)), A (ι₂ (P.map C))} : Set (R2 m₁ m₂ m₃))
  have hprim : P.IsPrimitive := hirr.isPrimitive (by omega)
  have hirrK : Irreducible (redK P) := (hprim.irreducible_iff_irreducible_map_fraction_map).mp hirr
  have hfac := Gc_fac hc
  have hmapne : P.map (aRF P c) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (aRF_injective P c)).mpr fun h => hP0 (by rw [h, coeff_zero])
  have hGne : Gc P c ≠ 0 := fun h => hmapne (by rw [← hfac, h, mul_zero])
  have hdegG : (Gc P c).natDegree + 1 = P.natDegree := by
    have := congrArg natDegree hfac
    rw [natDegree_mul (X_sub_C_ne_zero _) hGne, natDegree_X_sub_C,
      natDegree_map_eq_of_injective (aRF_injective P c)] at this
    omega
  -- the evaluation `χ`
  let χ : R2 m₁ m₂ m₃ →+* AdjoinRoot (Gc P c) :=
    IsLocalization.Away.lift (sB : Big m₁ m₂ m₃) (g := chi0 P c) (chi0_isUnit hc hP0 hsep)
  have hχ : ∀ x, χ (A x) = chi0 P c x := fun x => IsLocalization.Away.lift_eq _ _ x
  have hJχ : ∀ x ∈ J', χ x = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => χ x = 0) ?_ (map_zero _) ?_ ?_ hx
    · rintro y (rfl | h)
      · rw [hχ, chi0_ι₂, map_C, φc_P hc, C_0, map_zero]
      · rw [Set.mem_singleton_iff.mp h, hχ, chi0_ι₂, Polynomial.map_map, φc_comp_C, ← hfac,
          map_mul, AdjoinRoot.mk_self, mul_zero]
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  have hGhatJ : A (ι₂ (Ghat P)) ∈ J' := by
    have h := congrArg ι₂ (Ghat_fac P)
    rw [map_mul, map_sub, map_sub, ι₂_C, eval₂_X] at h
    have hX2 : ι₂ (X : (Rξ m₁ m₂ m₃)[X][X]) = t₂B := by simp [ι₂]
    rw [hX2] at h
    have h' : A (t₂B - t₁B) * A (ι₂ (Ghat P)) = A (ι₂ (P.map C)) - A (ι₂ (C P)) := by
      rw [← map_mul, h, map_sub, ι₂_C]
    refine (Ideal.unit_mul_mem_iff_mem _ isUnit_t₂₁).mp ?_
    rw [h']
    exact J'.sub_mem (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (Ideal.subset_span (Set.mem_insert _ _))
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨hgu, hhu⟩ := hcon
    have hg0 : g ≠ 0 := fun h0 => hGne (by rw [hgh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 => hGne (by rw [hgh, h0, mul_zero])
    have hgd : 0 < g.natDegree := by
      by_contra h'; push Not at h'
      exact hgu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg0]; simp; omega))
    have hhd : 0 < h.natDegree := by
      by_contra h'; push Not at h'
      exact hhu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hh0]; simp; omega))
    have hGd : (Gc P c).natDegree = g.natDegree + h.natDegree := by
      rw [hgh, natDegree_mul hg0 hh0]
    obtain ⟨ĝ, rg, hrg, eg⟩ := lift_poly hc g
    obtain ⟨ĥ, rh, hrh, eh⟩ := lift_poly hc h
    set D := ĝ * ĥ - C (C (rg * rh)) * Ghat P
    have hD : D.map (φc P c) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, eg, eh, map_C, φc_C,
        Ghat_map hc, hgh, map_mul, C_mul]
      ring
    have hcoef : ∀ k, P ∣ D.coeff k := fun k =>
      dvd_of_φc hirrK hprim hc _ (by rw [← coeff_map, hD, coeff_zero])
    choose S hS using hcoef
    set Sp : (Rξ m₁ m₂ m₃)[X][X] := ∑ k ∈ range (D.natDegree + 1), C (S k) * X ^ k
    have hDS : D = C P * Sp := by
      have hSp : ∀ k, Sp.coeff k = if k < D.natDegree + 1 then S k else 0 := by
        intro k
        simp only [Sp, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.mem_range]
        simp only [Finset.sum_ite_eq, Finset.mem_range]
      refine Polynomial.ext fun k => ?_
      rw [coeff_C_mul, hSp]
      split_ifs with hk
      · exact hS k
      · rw [mul_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
    have hprod : A (ι₂ ĝ) * A (ι₂ ĥ) ∈ J' := by
      have e : ĝ * ĥ = C (C (rg * rh)) * Ghat P + C P * Sp := by rw [← hDS]; ring
      rw [← map_mul, ← map_mul, e]
      simp only [map_add, map_mul]
      refine J'.add_mem (J'.mul_mem_left _ hGhatJ) (J'.mul_mem_right _ ?_)
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hdiv : ∀ (q : (Fc P c)[X]) (r : Rξ m₁ m₂ m₃) (qh : (Rξ m₁ m₂ m₃)[X][X]), r ≠ 0 → q ≠ 0 →
        qh.map (φc P c) = C (aRF P c r) * q → A (ι₂ qh) ∈ J' → (Gc P c).natDegree ≤ q.natDegree := by
      intro q r qh hr hq e hmem
      have h0 := hJχ _ hmem
      rw [hχ, chi0_ι₂, e, AdjoinRoot.mk_eq_zero] at h0
      have hu : IsUnit (C (aRF P c r)) :=
        isUnit_C.mpr (IsUnit.mk0 _ fun h => hr ((map_eq_zero_iff _ (aRF_injective P c)).mp h))
      exact natDegree_le_of_dvd ((hu.dvd_mul_left).mp h0) hq
    rcases hJ.mem_or_mem hprod with hm | hm
    · have := hdiv g rg ĝ hrg hg0 eg hm; omega
    · have := hdiv h rh ĥ hrh hh0 eh hm; omega

end Circle.S5c
