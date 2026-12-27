import P.Curve.Chart
import P.Curve.Library

/-!
# L1: the fundamental equality (`FundamentalEquality`)

Places of `F` = valuation subrings `O ≠ F` containing `ℂ`. On the chart of a transcendental `f ∈ O`
(`P/Curve/Chart.lean`), `O` is the localization of the Dedekind domain `B_f` at `q = m_O ∩ B_f`
(`exists_chart`; mathlib's `valuationSubringAtPrime`, plus: a valuation subring over a DVR is the DVR or `F`).
So every place carries a surjective valuation `F → ℤᵐ⁰`, unique (`eq_of_valuationSubring_eq`); `ord_O` is its
negative logarithm. The zeros of `f` correspond to the primes of `B_f` over `(f)`, with `ord_O f = e_q`, and
`Σ e_q = [F : ℂ(f)]` (`Chart.sum_ramificationIdx`).
-/

open IntermediateField IsDedekindDomain
open scoped WithZero algebraAdjoinAdjoin

namespace CirclePlan.Curve

universe u

variable {F : Type u} [Field F]

/-- two surjective valuations to `ℤᵐ⁰` with the same valuation subring are equal -/
theorem eq_of_valuationSubring_eq {v w : Valuation F ℤᵐ⁰} (hv : Function.Surjective v)
    (hw : Function.Surjective w) (h : v.valuationSubring = w.valuationSubring) : v = w := by
  have he : v.IsEquiv w := (Valuation.isEquiv_iff_valuationSubring v w).mpr h
  have hle : ∀ x, v x ≤ 1 ↔ w x ≤ 1 := fun x => by simpa using he x 1
  obtain ⟨π, hπ⟩ := hv (WithZero.exp 1)
  have hπ0 : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hwπ0 : w π ≠ 0 := (Valuation.ne_zero_iff w).mpr hπ0
  set k := WithZero.log (w π)
  have key : ∀ x, x ≠ 0 → w x = WithZero.exp (WithZero.log (v x) * k) := by
    intro x hx
    set n := WithZero.log (v x)
    have hvx : v x = WithZero.exp n := (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hx)).symm
    set y := x * π ^ (-n)
    have hy0 : y ≠ 0 := mul_ne_zero hx (zpow_ne_zero _ hπ0)
    have hvy : v y = 1 := by
      rw [map_mul, map_zpow₀, hvx, hπ, ← WithZero.exp_zsmul, ← WithZero.exp_add]; simp
    have hwy : w y = 1 := by
      have h1 : w y ≤ 1 := (hle y).mp hvy.le
      have h2 : w y⁻¹ ≤ 1 := (hle y⁻¹).mp (by rw [map_inv₀, hvy, inv_one])
      rw [map_inv₀] at h2
      exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff w).mpr hy0)).mp h2)
    have hxy : x = y * π ^ n := by
      simp only [y, mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one]
    rw [hxy, map_mul, hwy, one_mul, map_zpow₀, ← WithZero.exp_log hwπ0, ← WithZero.exp_zsmul,
      smul_eq_mul, mul_comm]
  have hk : k = 1 := by
    obtain ⟨y, hy⟩ := hw (WithZero.exp 1)
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, map_zero] at hy; exact WithZero.exp_ne_zero hy.symm
    have h1 := key y hy0
    rw [hy, WithZero.exp_inj] at h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1.symm with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exfalso
      have hwπ : w π ≤ 1 := by rw [← WithZero.exp_log hwπ0, WithZero.exp_le_one_iff]; omega
      have := (hle π).mpr hwπ
      rw [hπ, WithZero.exp_le_one_iff] at this
      omega
  ext x
  by_cases hx : x = 0
  · simp [hx]
  rw [key x hx, hk, mul_one, WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hx)]

/-- integral elements over a ring mapping into a valuation subring lie in it -/
theorem valuation_le_one_of_isIntegral' (O : ValuationSubring F) {R : Type*} [CommRing R] [Algebra R F]
    (hR : ∀ r : R, O.valuation (algebraMap R F r) ≤ 1) {y : F} (hy : IsIntegral R y) :
    O.valuation y ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hy
  by_contra hlt
  push Not at hlt
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by rw [Polynomial.Monic, Polynomial.leadingCoeff_C] at hm; exact hm
    rw [Polynomial.eval₂_C, hc, map_one] at hf
    exact one_ne_zero hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun O.valuation at hf
  simp only [Valuation.map_neg, map_pow] at hf
  refine absurd hf (ne_of_lt (O.valuation.map_sum_lt ?_ ?_))
  · simp [hn, (hlt.trans' zero_lt_one).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro i hi
    exact mul_lt_of_le_one_of_lt (hR _) (pow_lt_pow_right₀ hlt hi)

variable [Algebra ℂ F]

/-- the places of `F`: valuation subrings `O ≠ F` containing `ℂ` -/
def Place (F : Type u) [Field F] [Algebra ℂ F] : Type u :=
  {O : ValuationSubring F // (∀ c : ℂ, algebraMap ℂ F c ∈ O) ∧ O ≠ ⊤}

namespace Place

open Classical in
/-- the order at a place: minus the logarithm of the normalized valuation -/
noncomputable def ord (O : Place F) (x : F) : ℤ :=
  if h : ∃ v : Valuation F ℤᵐ⁰, Function.Surjective v ∧ v.valuationSubring = O.1 then
    -WithZero.log (h.choose x) else 0

theorem ord_eq (O : Place F) {v : Valuation F ℤᵐ⁰} (hv : Function.Surjective v)
    (hO : v.valuationSubring = O.1) (x : F) : O.ord x = -WithZero.log (v x) := by
  have h : ∃ v : Valuation F ℤᵐ⁰, Function.Surjective v ∧ v.valuationSubring = O.1 := ⟨v, hv, hO⟩
  simp only [ord, h, ↓reduceDIte]
  rw [eq_of_valuationSubring_eq h.choose_spec.1 hv (h.choose_spec.2.trans hO.symm)]

end Place

namespace Chart

variable (f : F) [IsTransc f] [FiniteDimensional ℂ⟮f⟯ F]

/-- the place of a prime of `B_f` -/
noncomputable def place (q : HeightOneSpectrum (B f)) : Place F :=
  ⟨(q.valuation F).valuationSubring, fun c => by
      rw [Valuation.mem_valuationSubring_iff]
      exact q.valuation_le_one (K := F) (algebraMap (A f) (B f) (algebraMap ℂ (A f) c)),
    by
      intro h
      obtain ⟨π, hπ⟩ := q.valuation_exists_uniformizer F
      have hπ0 : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
      have : π⁻¹ ∈ (q.valuation F).valuationSubring := h ▸ ValuationSubring.mem_top _
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
        WithZero.exp_le_one_iff] at this
      omega⟩

theorem ord_place (q : HeightOneSpectrum (B f)) (x : F) :
    (place f q).ord x = -WithZero.log (q.valuation F x) :=
  Place.ord_eq _ (q.valuation_surjective F) rfl x

variable {f}

omit [IsTransc f] [FiniteDimensional ℂ⟮f⟯ F] in
theorem mem_of_mem_A (O : Place F) (hfO : f ∈ O.1) (a : A f) : O.1.valuation (a : F) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff]
  let S : Subalgebra ℂ F := { O.1.toSubring with algebraMap_mem' := O.2.1 }
  have hle : A f ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hfO)
  exact hle a.2

omit [IsTransc f] [FiniteDimensional ℂ⟮f⟯ F] in
theorem mem_of_mem_B (O : Place F) (hfO : f ∈ O.1) (b : B f) : O.1.valuation (b : F) ≤ 1 :=
  valuation_le_one_of_isIntegral' O.1 (R := A f) (mem_of_mem_A O hfO) b.2

/-- **a place containing `f` is the localization of `B_f` at its center** -/
theorem exists_chart (O : Place F) (hfO : f ∈ O.1) :
    ∃ q : HeightOneSpectrum (B f), place f q = O ∧
      ∀ b : B f, b ∈ q.asIdeal ↔ O.1.valuation (b : F) < 1 := by
  have hB := mem_of_mem_B O hfO
  let φ : B f →+* O.1 := (algebraMap (B f) F).codRestrict O.1.toSubring
    (fun b => (O.1.valuation_le_one_iff _).mp (hB b))
  let Q : Ideal (B f) := (IsLocalRing.maximalIdeal O.1).comap φ
  have hQ : ∀ b : B f, b ∈ Q ↔ O.1.valuation (b : F) < 1 := fun b =>
    O.1.valuation_lt_one_iff (φ b)
  have hQ0 : Q ≠ ⊥ := by
    intro hQb
    apply O.2.2
    have hA1 : ∀ a : A f, a ≠ 0 → O.1.valuation (a : F) = 1 := fun a ha => by
      refine le_antisymm (mem_of_mem_A O hfO a) (not_lt.mp fun hlt => ?_)
      have : algebraMap (A f) (B f) a ∈ Q := (hQ _).mpr hlt
      rw [hQb, Ideal.mem_bot] at this
      exact ha (FaithfulSMul.algebraMap_injective (A f) (B f) (by rw [this, map_zero]))
    have hK : ∀ x : ℂ⟮f⟯, O.1.valuation (algebraMap ℂ⟮f⟯ F x) ≤ 1 := fun x => by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A f) x
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      rw [map_div₀, map_div₀]
      change O.1.valuation (a : F) / O.1.valuation (b : F) ≤ 1
      rw [hA1 b hb0, div_one]
      exact mem_of_mem_A O hfO a
    refine eq_top_iff.mpr fun y _ => (O.1.valuation_le_one_iff y).mp ?_
    exact valuation_le_one_of_isIntegral' O.1 hK (Algebra.IsIntegral.isIntegral (R := ℂ⟮f⟯) y)
  let q : HeightOneSpectrum (B f) := ⟨Q, by change (Ideal.comap φ _).IsPrime; infer_instance, hQ0⟩
  refine ⟨q, ?_, hQ⟩
  apply Subtype.ext
  change (q.valuation F).valuationSubring = O.1
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ O.2.2
  intro x hx
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
    Valuation.mem_valuationSubring_iff] at hx
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer q x hx
  have hd1 : O.1.valuation (algebraMap (B f) F d) = 1 :=
    le_antisymm (hB d) (not_lt.mp fun hlt => d.2 ((hQ d).mpr hlt))
  rw [← O.1.valuation_le_one_iff]
  have := congrArg O.1.valuation hnd
  rw [map_mul, hd1, mul_one] at this
  rw [this]; exact hB n

variable (f)

theorem valuation_f_lt_one_iff (q : HeightOneSpectrum (B f)) :
    q.valuation F f < 1 ↔ algebraMap (A f) (B f) (gen f) ∈ q.asIdeal := by
  have h : q.valuation F f = q.valuation F (algebraMap (B f) F (algebraMap (A f) (B f) (gen f))) := rfl
  rw [h]
  exact q.valuation_lt_one_iff_mem (K := F) _

/-- a prime of `B_f` at which `f` vanishes lies over `(f)` -/
theorem mem_primesOver (q : HeightOneSpectrum (B f)) (hq : q.valuation F f < 1) :
    q.asIdeal ∈ (p f).primesOver (B f) := by
  refine ⟨q.isPrime, ⟨?_⟩⟩
  have hgen : gen f ∈ q.asIdeal.under (A f) := (valuation_f_lt_one_iff f q).mp hq
  refine (p_isMaximal f).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
  rw [p_eq_span, Ideal.span_le, Set.singleton_subset_iff]
  exact hgen

/-- a prime over `(f)` as a point of the height-one spectrum -/
def toQ (q : (p f).primesOver (B f)) : HeightOneSpectrum (B f) :=
  ⟨q.1, q.2.1, by
    intro h0
    have hgen : gen f ∈ q.1.under (A f) := by
      rw [← q.2.2.over, p_eq_span]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap, h0, Ideal.mem_bot] at hgen
    exact gen_ne_zero f (FaithfulSMul.algebraMap_injective (A f) (B f) (by rw [hgen, map_zero]))⟩

theorem ord_place_toQ (q : (p f).primesOver (B f)) :
    (place f (toQ f q)).ord f = q.1.ramificationIdx (A f) := by
  have : (toQ f q).asIdeal.LiesOver (p f) := q.2.2
  rw [ord_place, valuation_f, WithZero.log_exp, neg_neg]
  rfl

theorem ord_place_toQ_pos (q : (p f).primesOver (B f)) : 0 < (place f (toQ f q)).ord f := by
  have : (toQ f q).asIdeal.LiesOver (p f) := q.2.2
  have hlt : (toQ f q).valuation F f < 1 := by
    rw [valuation_f_lt_one_iff, ← Ideal.mem_comap]
    change gen f ∈ q.1.under (A f)
    rw [← q.2.2.over, p_eq_span]; exact Ideal.mem_span_singleton_self _
  rw [ord_place]
  rw [valuation_f, WithZero.exp_lt_one_iff] at hlt
  rw [valuation_f, WithZero.log_exp]; omega

/-- every zero of `f` comes from a prime over `(f)` -/
theorem exists_toQ (P : Place F) (hP : ∃ v : Valuation F ℤᵐ⁰, Function.Surjective v ∧ v.valuationSubring = P.1)
    (hpos : 0 < P.ord f) : ∃ q : (p f).primesOver (B f), place f (toQ f q) = P := by
  obtain ⟨v, hv, hO⟩ := hP
  have hf0 : f ≠ 0 := fun h => gen_ne_zero f (Subtype.ext h)
  have hvf : v f < 1 := by
    rw [P.ord_eq hv hO, neg_pos, WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff v).mpr hf0)] at hpos
    simpa using hpos
  have hfO : f ∈ P.1 := by rw [← hO, Valuation.mem_valuationSubring_iff]; exact hvf.le
  obtain ⟨q, hq, -⟩ := exists_chart P hfO
  have hqf : q.valuation F f < 1 := by
    rw [← hq, ord_place, neg_pos,
      WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).mpr hf0)] at hpos
    simpa using hpos
  exact ⟨⟨q.asIdeal, mem_primesOver f q hqf⟩, by rw [← hq]; rfl⟩

end Chart

section Assembly

variable {z : F} (hz : Transcendental ℂ z) [FiniteDimensional ℂ⟮z⟯ F]
include hz

theorem finiteDimensional_of (f : F) (hf : Transcendental ℂ f) : FiniteDimensional ℂ⟮f⟯ F :=
  finiteDimensional_of_transcendental hz ‹_› hf

/-- every place carries a surjective valuation to `ℤᵐ⁰` -/
theorem exists_normalized (O : Place F) :
    ∃ v : Valuation F ℤᵐ⁰, Function.Surjective v ∧ v.valuationSubring = O.1 := by
  have key : ∀ f : F, Transcendental ℂ f → f ∈ O.1 →
      ∃ v : Valuation F ℤᵐ⁰, Function.Surjective v ∧ v.valuationSubring = O.1 := fun f hf hfO => by
    have : IsTransc f := ⟨hf⟩
    have := finiteDimensional_of hz f hf
    obtain ⟨q, hq, -⟩ := Chart.exists_chart O hfO
    exact ⟨q.valuation F, q.valuation_surjective F, congrArg Subtype.val hq⟩
  rcases O.1.mem_or_inv_mem z with h | h
  · exact key z hz h
  · exact key z⁻¹ (fun h' => hz (by simpa using h'.inv)) h

theorem ord_mul' (P : Place F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord (x * y) = P.ord x + P.ord y := by
  obtain ⟨v, hv, hO⟩ := exists_normalized hz P
  rw [P.ord_eq hv hO, P.ord_eq hv hO, P.ord_eq hv hO, map_mul,
    WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx) ((Valuation.ne_zero_iff v).mpr hy)]
  ring

theorem ord_algebraMap' (P : Place F) (c : ℂ) (hc : c ≠ 0) : P.ord (algebraMap ℂ F c) = 0 := by
  obtain ⟨v, hv, hO⟩ := exists_normalized hz P
  have h1 : v (algebraMap ℂ F c) ≤ 1 := by
    rw [← Valuation.mem_valuationSubring_iff, hO]; exact P.2.1 c
  have h2 : v (algebraMap ℂ F c)⁻¹ ≤ 1 := by
    rw [← map_inv₀, ← Valuation.mem_valuationSubring_iff, hO]; exact P.2.1 c⁻¹
  have hne : v (algebraMap ℂ F c) ≠ 0 := (Valuation.ne_zero_iff v).mpr ((map_ne_zero _).mpr hc)
  rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr hne)] at h2
  rw [P.ord_eq hv hO, le_antisymm h1 h2]; rfl

theorem ord_eq_zero_of_not_transcendental (P : Place F) {g : F} (hg : g ≠ 0)
    (ht : ¬ Transcendental ℂ g) : P.ord g = 0 := by
  obtain ⟨c, rfl⟩ := FunctionFieldPlaces.eq_algebraMap_of_not_transcendental ht
  exact ord_algebraMap' hz P c (fun h => hg (by rw [h, map_zero]))

theorem finite_zeros (g : F) (hg : Transcendental ℂ g) : {P : Place F | 0 < P.ord g}.Finite := by
  have : IsTransc g := ⟨hg⟩
  have := finiteDimensional_of hz g hg
  refine (Set.finite_range fun q : (Chart.p g).primesOver (Chart.B g) => Chart.place g (Chart.toQ g q)).subset ?_
  intro P hP
  obtain ⟨q, hq⟩ := Chart.exists_toQ g P (exists_normalized hz P) hP
  exact ⟨q, hq⟩

theorem finite_support' (g : F) (hg : g ≠ 0) : (Function.support fun P : Place F => P.ord g).Finite := by
  by_cases ht : Transcendental ℂ g
  · have hgi : Transcendental ℂ g⁻¹ := fun h => ht (by simpa using h.inv)
    refine ((finite_zeros hz g ht).union (finite_zeros hz g⁻¹ hgi)).subset ?_
    intro P hP
    have hinv : P.ord g⁻¹ = -P.ord g := by
      have := ord_mul' hz P g g⁻¹ hg (inv_ne_zero hg)
      rw [mul_inv_cancel₀ hg, ← map_one (algebraMap ℂ F), ord_algebraMap' hz P 1 one_ne_zero] at this
      omega
    simp only [Function.mem_support, Set.mem_union, Set.mem_ofPred_eq, hinv] at hP ⊢
    omega
  · convert Set.finite_empty
    ext P
    simp [ord_eq_zero_of_not_transcendental hz P hg ht]

theorem deg_zeros' (f : F) (hf : Transcendental ℂ f) (s : Finset (Place F))
    (hs : ∀ P, P.ord f ≠ 0 → P ∈ s) :
    ∑ P ∈ s.filter (fun P => 0 < P.ord f), P.ord f = Module.finrank ℂ⟮f⟯ F := by
  have : IsTransc f := ⟨hf⟩
  have := finiteDimensional_of hz f hf
  rw [← Chart.sum_ramificationIdx f]
  push_cast
  symm
  refine Finset.sum_bij (fun q _ => Chart.place f (Chart.toQ f q)) ?_ ?_ ?_ ?_
  · intro q _
    have := Chart.ord_place_toQ_pos f q
    exact Finset.mem_filter.mpr ⟨hs _ this.ne', this⟩
  · intro q₁ _ q₂ _ h
    have h1 := HeightOneSpectrum.valuationSubring_valuation_injective F (congrArg Subtype.val h)
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h1)
  · intro P hP
    obtain ⟨q, hq⟩ := Chart.exists_toQ f P (exists_normalized hz P) (Finset.mem_filter.mp hP).2
    exact ⟨q, Finset.mem_univ _, hq⟩
  · intro q _
    exact (Chart.ord_place_toQ f q).symm

/-- the places of a function field of one variable, with the fundamental equality -/
noncomputable def functionFieldPlaces : FunctionFieldPlaces F (Place F) where
  ord P x := P.ord x
  ord_mul := ord_mul' hz
  ord_algebraMap := ord_algebraMap' hz
  finite_support := finite_support' hz
  finiteDimensional := finiteDimensional_of hz
  deg_zeros := deg_zeros' hz

end Assembly

/-- **L1 (`FundamentalEquality`) PROVED** -/
theorem fundamentalEquality : FundamentalEquality.{u} := fun F _ _ _ hz _ =>
  ⟨Place F, ⟨functionFieldPlaces hz⟩⟩

end CirclePlan.Curve
