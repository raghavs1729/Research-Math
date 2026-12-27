import P.S45.NormGridDefs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# S45/NormGridAlg — algebra for the norm count (`lem:w2-norm`)

* rational functions regular at every point of `ℂ` are polynomials; poles of order at most one at the points
  of `S` (`poly_of_regAt`); degrees (`intDegree`);
* a point `p ∈ ℂ^n` outside finitely many hypersurfaces (`exists_eval_ne_zero_all`);
* coprimality from the absence of common roots (`isCoprime_of_roots`);
* sections times polynomials in `T` (`mulP`): `GammaSet k → GammaSet (k − deg P)`, fields and outputs
  multiplied by `P(T)` (`mulP_mem`, `fieldX_mulP`, `outAt_mulP`);
* homogeneity of the norm form and the scaling `N̂(gφ) = g^{|Δ|} N̂(φ)` (`normHat_smul`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

/-! ### Regularity -/

theorem RegAt.mul_poly {f : RF} {t : ℂ} (h : RegAt f t) (q : Polynomial ℂ) :
    RegAt (f * algebraMap (Polynomial ℂ) RF q) t := by
  obtain ⟨a, b, hb, he⟩ := h
  exact ⟨a * q, b, hb, by rw [mul_right_comm, he, map_mul]⟩

/-- a rational function regular at every point of `ℂ` is a polynomial -/
theorem poly_of_regAt_all {f : RF} (h : ∀ t, RegAt f t) : ∃ A : Polynomial ℂ, f = algebraMap _ RF A := by
  classical
  set n := f.num
  set d := f.denom
  have hd0 : d ≠ 0 := f.denom_ne_zero
  have hf : f = algebraMap _ RF n / algebraMap _ RF d := (RatFunc.num_div_denom f).symm
  have hcop : IsCoprime n d := RatFunc.isCoprime_num_denom f
  have hroot : ∀ t, d.eval t ≠ 0 := by
    intro t ht
    obtain ⟨a, b, hb, he⟩ := h t
    have hdm : algebraMap (Polynomial ℂ) RF d ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hd0
    have h1 : algebraMap (Polynomial ℂ) RF (n * b) = algebraMap (Polynomial ℂ) RF (a * d) := by
      rw [map_mul, map_mul, ← he, hf]; field_simp
    have h2 : n * b = a * d := IsFractionRing.injective _ _ h1
    have h3 : d ∣ n * b := ⟨a, by rw [h2, mul_comm]⟩
    have h4 : d ∣ b := (hcop.symm).dvd_of_dvd_mul_left h3
    exact hb (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h4 ht)
  have hdeg : d.degree = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root d hne
    exact hroot t ht
  have hd1 : d = 1 := by
    have hm : d.Monic := RatFunc.monic_denom f
    exact Polynomial.eq_one_of_monic_natDegree_zero hm (Polynomial.natDegree_eq_of_degree_eq_some hdeg)
  exact ⟨n, by rw [hf, hd1, map_one, div_one]⟩

/-- regular off `S`, at most simple poles at `S`: `f · ∏_{t∈S}(T − t)` is a polynomial -/
theorem poly_of_regAt {f : RF} (S : Finset ℂ) (h1 : ∀ t ∉ S, RegAt f t)
    (h2 : ∀ t ∈ S, RegAt ((RatFunc.X - RatFunc.C t) * f) t) :
    ∃ A : Polynomial ℂ, f * algebraMap _ RF (∏ t ∈ S, (Polynomial.X - Polynomial.C t)) =
      algebraMap _ RF A := by
  classical
  refine poly_of_regAt_all fun t => ?_
  by_cases ht : t ∈ S
  · have e : f * algebraMap _ RF (∏ t ∈ S, (Polynomial.X - Polynomial.C t)) =
        (RatFunc.X - RatFunc.C t) * f *
          algebraMap _ RF (∏ t ∈ S.erase t, (Polynomial.X - Polynomial.C t)) := by
      rw [← Finset.mul_prod_erase S _ ht, map_mul]
      have : algebraMap (Polynomial ℂ) RF (Polynomial.X - Polynomial.C t) = RatFunc.X - RatFunc.C t := by
        rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [this]; ring
    rw [e]; exact (h2 t ht).mul_poly _
  · exact (h1 t ht).mul_poly _

/-- regular off `S`, poles of order at most `μ t` at `t ∈ S`: `f · ∏_{t∈S}(T − t)^{μ t}` is a polynomial -/
theorem poly_of_regAt_mult {f : RF} (S : Finset ℂ) (μ : ℂ → ℕ) (h1 : ∀ t ∉ S, RegAt f t)
    (h2 : ∀ t ∈ S, RegAt ((RatFunc.X - RatFunc.C t) ^ μ t * f) t) :
    ∃ A : Polynomial ℂ, f * algebraMap _ RF (∏ t ∈ S, (Polynomial.X - Polynomial.C t) ^ μ t) =
      algebraMap _ RF A := by
  classical
  refine poly_of_regAt_all fun t => ?_
  by_cases ht : t ∈ S
  · have e : f * algebraMap _ RF (∏ t ∈ S, (Polynomial.X - Polynomial.C t) ^ μ t) =
        (RatFunc.X - RatFunc.C t) ^ μ t * f *
          algebraMap _ RF (∏ t ∈ S.erase t, (Polynomial.X - Polynomial.C t) ^ μ t) := by
      rw [← Finset.mul_prod_erase S _ ht, map_mul, map_pow]
      have : algebraMap (Polynomial ℂ) RF (Polynomial.X - Polynomial.C t) = RatFunc.X - RatFunc.C t := by
        rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [this]; ring
    rw [e]; exact (h2 t ht).mul_poly _
  · exact (h1 t ht).mul_poly _

/-! ### Generic points -/

/-- a point outside finitely many hypersurfaces -/
theorem exists_eval_ne_zero_all {ι σ : Type*} (s : Finset ι) (h : ι → MvPolynomial σ ℂ)
    (hh : ∀ i ∈ s, h i ≠ 0) : ∃ p : σ → ℂ, ∀ i ∈ s, MvPolynomial.eval p (h i) ≠ 0 := by
  classical
  have hP : (∏ i ∈ s, h i) ≠ 0 := Finset.prod_ne_zero_iff.2 hh
  by_contra hc
  push Not at hc
  apply hP
  apply MvPolynomial.funext
  intro p
  obtain ⟨i, hi, he⟩ := hc p
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero hi he

/-- `Λ(r) ≠ 0` gives `IsCoprime Λ (T − r)` -/
theorem isCoprime_X_sub_C {Λ : Polynomial ℂ} {r : ℂ} (h : Λ.eval r ≠ 0) :
    IsCoprime Λ (Polynomial.X - Polynomial.C r) :=
  isCoprime_comm.1 <| (Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.2 fun hd =>
    h (Polynomial.dvd_iff_isRoot.1 hd)

/-- coprimality from the absence of common roots -/
theorem isCoprime_of_roots {Λ : Polynomial ℂ} :
    ∀ (n : ℕ) (W : Polynomial ℂ), W.natDegree = n → W ≠ 0 → (∀ t, W.eval t = 0 → Λ.eval t ≠ 0) →
      IsCoprime Λ W := by
  intro n
  induction n with
  | zero =>
    intro W hn hW _
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn]
    refine isCoprime_one_right.of_isCoprime_of_dvd_right ?_
    have hc : W.coeff 0 ≠ 0 := by
      intro h0; apply hW; rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    exact (Polynomial.isUnit_C.2 hc.isUnit).dvd
  | succ n ih =>
    intro W hn hW h
    have hdeg : W.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hW, hn]; exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root W hdeg
    have hW' := (Polynomial.mul_divByMonic_eq_iff_isRoot (a := r) (p := W)).2 hr
    set W' := W /ₘ (Polynomial.X - Polynomial.C r)
    have hW'0 : W' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hW'; exact hW hW'.symm
    have hn' : W'.natDegree = n := by
      have := congrArg Polynomial.natDegree hW'
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hW'0, Polynomial.natDegree_X_sub_C,
        hn] at this
      omega
    rw [← hW']
    refine IsCoprime.mul_right (isCoprime_X_sub_C (h r hr)) (ih W' hn' hW'0 fun t ht => h t ?_)
    rw [← hW', Polynomial.eval_mul, ht, mul_zero]

/-! ### Sections times polynomials in `T` -/

section MulP

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)

/-- the section `P(T) · Y(T, p)` -/
def mulP (P : Polynomial ℂ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  fun a u => ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.C (P.coeff i) * c a (u - i)

theorem digits_convex {a : Idx m₁ m₂ m₃} {u v w : ℤ} (hu : u ∈ T.digitsOfArc Q cl a)
    (hw : w ∈ T.digitsOfArc Q cl a) (h1 : u ≤ v) (h2 : v ≤ w) : v ∈ T.digitsOfArc Q cl a := by
  unfold Trio.digitsOfArc at *
  split_ifs at * <;> simp only [Finset.mem_Icc, Finset.mem_Ioo] at * <;> omega

omit [NeZero Q] in
theorem sum_shift {M : Type*} [AddCommMonoid M] (D : Finset ℤ) (i : ℤ) (F : ℤ → M)
    (hF : ∀ v, F v ≠ 0 → v ∈ D ∧ v + i ∈ D) : ∑ u ∈ D, F (u - i) = ∑ v ∈ D, F v := by
  refine Finset.sum_bij_ne_zero (fun u _ _ => u - i) (fun u _ hu => (hF _ hu).1) ?_ ?_ ?_
  · intro u _ _ u' _ _ h; simpa using h
  · intro v _ hFv
    exact ⟨v + i, (hF v hFv).2, by simpa using hFv, by simp⟩
  · intro u _ _; rfl

theorem sum_mulP {R : Type*} [CommRing R] (ψ : MvPolynomial (Idx m₁ m₂ m₃) ℂ →+* R) (e : ℤ → R)
    (he : ∀ u v, e (u + v) = e u * e v) (P : Polynomial ℂ)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃) (k : ℕ)
    (hc : ∀ u, c a u ≠ 0 → u ∈ T.digitsOfArc Q cl a ∧ ∃ u' ∈ T.digitsOfArc Q cl a, u + k ≤ u')
    (hk : P.natDegree ≤ k) :
    ∑ u ∈ T.digitsOfArc Q cl a, ψ (mulP P c a u) * e u =
      (∑ i ∈ Finset.range (P.natDegree + 1), ψ (MvPolynomial.C (P.coeff i)) * e i) *
        ∑ u ∈ T.digitsOfArc Q cl a, ψ (c a u) * e u := by
  have step : ∀ i ∈ Finset.range (P.natDegree + 1),
      ∑ u ∈ T.digitsOfArc Q cl a, ψ (MvPolynomial.C (P.coeff i)) * ψ (c a (u - i)) * e u =
        ψ (MvPolynomial.C (P.coeff i)) * e i * ∑ u ∈ T.digitsOfArc Q cl a, ψ (c a u) * e u := by
    intro i hi
    have hi' : (i : ℤ) ≤ k := by have := Finset.mem_range.1 hi; omega
    set F : ℤ → R := fun v => ψ (MvPolynomial.C (P.coeff i)) * ψ (c a v) * e (v + i)
    have h1 : ∑ u ∈ T.digitsOfArc Q cl a, ψ (MvPolynomial.C (P.coeff i)) * ψ (c a (u - i)) * e u =
        ∑ u ∈ T.digitsOfArc Q cl a, F (u - i) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [F, sub_add_cancel]
    rw [h1, sum_shift _ _ F, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp only [F, he]; ring
    · intro v hv
      have hcv : c a v ≠ 0 := by
        intro h0; apply hv; simp only [F, h0, map_zero, mul_zero, zero_mul]
      obtain ⟨hmem, u', hu', hle⟩ := hc v hcv
      exact ⟨hmem, digits_convex T Q cl hmem hu' (by omega) (by omega)⟩
  simp only [mulP, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl step

theorem sum_C_zpow (P : Polynomial ℂ) (w : ℂ) :
    ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.C (P.coeff i) * MvPolynomial.C (w ^ (i : ℤ)) =
      (MvPolynomial.C (P.eval w) : MvPolynomial (Idx m₁ m₂ m₃) ℂ) := by
  rw [Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_mul, zpow_natCast]

/-- the twist condition of a section -/
def TwistSupp (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Prop :=
  ∀ a u, c a u ≠ 0 → u ∈ T.digitsOfArc Q cl a ∧ ∃ u' ∈ T.digitsOfArc Q cl a, u + k ≤ u'

theorem outAt_mulP {k : ℕ} {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ}
    (hc : TwistSupp T Q cl k c) (P : Polynomial ℂ) (hk : P.natDegree ≤ k) {t : ℂ} (ht : t ≠ 0)
    (a : Idx m₁ m₂ m₃) :
    outAt T Q cl (mulP P c) t a = MvPolynomial.C (P.eval t) * outAt T Q cl c t a := by
  have := sum_mulP T Q cl (RingHom.id _) (fun u => MvPolynomial.C (t ^ u))
    (fun u v => by rw [zpow_add₀ ht, map_mul]) P c a k (hc a) hk
  simp only [RingHom.id_apply] at this
  rw [outAt, outAt, this, sum_C_zpow]

theorem yAt_mulP {k : ℕ} {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ}
    (hc : TwistSupp T Q cl k c) (P : Polynomial ℂ) (hk : P.natDegree ≤ k) (s : ℕ) (l : Fin 3) :
    T.yAt Q cl (mulP P c) s l = MvPolynomial.C (P.eval (zeta Q ^ (s : ℤ))) * T.yAt Q cl c s l := by
  have hw : zeta Q ^ (s : ℤ) ≠ 0 := zpow_ne_zero _ (Complex.exp_ne_zero _)
  simp only [Trio.yAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := sum_mulP T Q cl (RingHom.id _) (fun u => MvPolynomial.C ((zeta Q ^ (s : ℤ)) ^ u))
    (fun u v => by rw [zpow_add₀ hw, map_mul]) P c a k (hc a) hk
  simp only [RingHom.id_apply] at this
  rw [this, sum_C_zpow, Finset.mul_sum]

theorem varT_ne_zero : (Trio.varT : Trio.KT m₁ m₂ m₃) ≠ 0 := by
  have := aeval_varT_ne_zero (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (f := Polynomial.X) Polynomial.X_ne_zero
  simpa using this

theorem fieldX_mulP {k : ℕ} {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ}
    (hc : TwistSupp T Q cl k c) (P : Polynomial ℂ) (hk : P.natDegree ≤ k) (a : Idx m₁ m₂ m₃) :
    T.fieldX Q cl (mulP P c) a = Polynomial.aeval Trio.varT P * T.fieldX Q cl c a := by
  have := sum_mulP T Q cl (aeval (T.pOfX Q cl)).toRingHom (fun u => (Trio.varT : Trio.KT m₁ m₂ m₃) ^ u)
    (fun u v => zpow_add₀ varT_ne_zero u v) P c a k (hc a) hk
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [Trio.fieldX, Trio.fieldX, this]
  congr 1
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_C, zpow_natCast, Algebra.smul_def]

theorem multiHomog_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (deg : Fin 3 → ℕ) (h : ∀ i ∈ s, MultiHomog (f i) deg) : MultiHomog (∑ i ∈ s, f i) deg := by
  classical
  intro c hc l
  obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hc)
  exact h i hi c hci l

theorem multiHomog_C_mul (r : ℂ) (f : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (deg : Fin 3 → ℕ)
    (h : MultiHomog f deg) : MultiHomog (MvPolynomial.C r * f) deg := by
  intro c hc l
  rw [MvPolynomial.C_mul'] at hc
  exact h c (MvPolynomial.support_smul hc) l

theorem twistSupp_of_mem {Rsp : SeparatedResponse m₁ m₂ m₃} {L dF k : ℕ}
    {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc : c ∈ T.GammaSet Rsp Q cl L dF k) :
    TwistSupp T Q cl k c := hc.1

/-- **`P(T)` times a section of `ℋ_Q(−k∞)` is a section of `ℋ_Q(−(k − deg P)∞)`** -/
theorem mulP_mem {Rsp : SeparatedResponse m₁ m₂ m₃} {L dF k : ℕ}
    {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc : c ∈ T.GammaSet Rsp Q cl L dF k)
    (P : Polynomial ℂ) (hk : P.natDegree ≤ k) :
    mulP P c ∈ T.GammaSet Rsp Q cl L dF (k - P.natDegree) := by
  have hT : TwistSupp T Q cl k c := hc.1
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a u hu
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ Finset.range (P.natDegree + 1), c a (u - i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hu
      simp only [mulP]
      exact Finset.sum_eq_zero fun i hi => by rw [hcon i hi, mul_zero]
    obtain ⟨hmem, u', hu', hle⟩ := h1 a (u - i) hne
    have hi' : (i : ℤ) ≤ P.natDegree := by have := Finset.mem_range.1 hi; omega
    refine ⟨digits_convex T Q cl hmem hu' (by omega) (by omega), u', hu', ?_⟩
    rw [Nat.cast_sub hk]; omega
  · intro a u
    exact multiHomog_sum _ _ _ fun i _ => multiHomog_C_mul _ _ _ (h2 a (u - i))
  · intro s hs l l'
    rw [yAt_mulP T Q cl hT P hk, yAt_mulP T Q cl hT P hk]
    linear_combination (MvPolynomial.C (P.eval (zeta Q ^ (s : ℤ)))) * h3 s hs l l'
  · intro s hs l l'
    rw [yAt_mulP T Q cl hT P hk, yAt_mulP T Q cl hT P hk]
    linear_combination (MvPolynomial.C (P.eval (zeta Q ^ (s : ℤ)))) * h4 s hs l l'

theorem toKT_algebraMap (P : Polynomial ℂ) :
    toKT (algebraMap (Polynomial ℂ) RF P) = Polynomial.aeval (Trio.varT : Trio.KT m₁ m₂ m₃) P := by
  have := RatFunc.liftAlgHom_apply_div (φ := Polynomial.aeval (Trio.varT : Trio.KT m₁ m₂ m₃))
    (hφ := fun f hf => mem_nonZeroDivisors_of_ne_zero (aeval_varT_ne_zero (nonZeroDivisors.ne_zero hf)))
    P 1
  rw [map_one, div_one, map_one, div_one] at this
  exact this

theorem combRel_mulP {k r : ℕ} {Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ} {φ : Fin r → RF}
    (hc : TwistSupp T Q ![true, true, false] k c) (h : CombRel T Q Y c φ) (P : Polynomial ℂ)
    (hk : P.natDegree ≤ k) :
    CombRel T Q Y (mulP P c) (fun j => algebraMap (Polynomial ℂ) RF P * φ j) := by
  intro a
  rw [fieldX_mulP T Q _ hc P hk, h a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, toKT_algebraMap]; ring

end MulP

/-! ### Homogeneity of the norm form -/

theorem eval₂_smul_of_homog {R S σ : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (φ : σ → S) (g : S) {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval₂ f (fun j => g * φ j) P = g ^ n * MvPolynomial.eval₂ f φ P := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i ∈ d.support, d i = n := by
    rw [← hdeg, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [this]; ring

theorem normPoly_homog {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) {r : ℕ}
    (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (normPoly ED Δ Y).IsHomogeneous Δ.card := by
  have h := MvPolynomial.IsHomogeneous.prod Δ
    (fun s => ∑ j, MvPolynomial.C (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a))) *
      MvPolynomial.X j) (fun _ => 1) fun s _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (MvPolynomial.isHomogeneous_X (Kbar m₁ m₂ m₃) j).C_mul _
  simpa [normPoly] using h

theorem polyBarHom_injective :
    Function.Injective (polyBarHom (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
  (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective.comp (IsFractionRing.injective _ _)

theorem Np_homog {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {r : ℕ}
    {Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    {Np : MvPolynomial (Fin r) (MvPolynomial (ZX m₁ m₂ m₃) ℂ)}
    (hNp : MvPolynomial.map polyBarHom Np = normPoly ED Δ Y) : Np.IsHomogeneous Δ.card := by
  intro d hd
  have h : (MvPolynomial.map polyBarHom Np).coeff d ≠ 0 := by
    rw [MvPolynomial.coeff_map]; exact (map_ne_zero_iff _ polyBarHom_injective).2 hd
  rw [hNp] at h
  exact normPoly_homog ED Δ Y h

theorem normHat_smul (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) {r n : ℕ}
    {Np : MvPolynomial (Fin r) (MvPolynomial (ZX m₁ m₂ m₃) ℂ)} (hNp : Np.IsHomogeneous n) (g : RF)
    (φ : Fin r → RF) (p : Idx m₁ m₂ m₃ → ℂ) :
    normHat T Q cl Np (fun j => g * φ j) p = g ^ n * normHat T Q cl Np φ p :=
  eval₂_smul_of_homog _ _ _ hNp

theorem normHatG_smul (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) {r n : ℕ}
    {Np : MvPolynomial (Fin r) (MvPolynomial (ZX m₁ m₂ m₃) ℂ)} (hNp : Np.IsHomogeneous n) (g : RF)
    (φ : Fin r → RF) :
    normHatG T Q cl Np (fun j => g * φ j) = MvPolynomial.C g ^ n * normHatG T Q cl Np φ := by
  unfold normHatG
  simp only [map_mul]
  exact eval₂_smul_of_homog _ _ _ hNp

end NG

end S45

end Circle
