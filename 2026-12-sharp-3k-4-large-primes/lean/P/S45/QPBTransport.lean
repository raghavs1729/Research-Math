import Mathlib

/-!
# S45/QPBTransport — moving a datum `(Ω, ι, ψb, w)` into the algebraic closure of `F`

the per-point lemmas (`QP.simple_S`, `QInt.integral_S`) are stated for an embedding `ψb : k̄ → F̄` over
`g : k → F` and a valuation of `F̄`; a datum of `SDatum` has an arbitrary field `Ω`. **`exists_transport`**:
given `ι : F → Ω`, `ψ : k̄ → Ω` over `ι ∘ g` and a valuation `w` of `Ω`, there are an embedding `j : F̄ → Ω̄` over `ι`,
an embedding `ψ' : k̄ → F̄` with `j ∘ ψ' = ψ` (in `Ω̄`), and a valuation subring `A` of `Ω̄` whose trace on `Ω` is the
`≤ 1`-ring of `w`. So `v = A.valuation ∘ j` is a valuation of `F̄`, and every statement `v(·) ≤ 1` about images of
`F` and `k̄` is the same statement for `w`.
-/

noncomputable section

namespace Circle.S45.Sep

open Polynomial
open scoped WithZero

/-- a valuation subring of `Ω̄` whose trace on `Ω` is the `≤ 1`-ring of `w` -/
theorem exists_valuationSubring_over {Ω : Type*} [Field Ω] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation Ω Γ) (E : Type*) [Field E] (e : Ω →+* E) :
    ∃ A : ValuationSubring E, ∀ x : Ω, e x ∈ A ↔ w x ≤ 1 := by
  set R := w.valuationSubring
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (e.comp R.subtype)
  refine ⟨A, fun x => ⟨fun hx => ?_, fun hx => hA ⟨x, hx⟩⟩⟩
  by_contra hw
  push Not at hw
  have hx0 : x ≠ 0 := by rintro rfl; simp at hw
  have hinv : w x⁻¹ ≤ 1 := by
    rw [map_inv₀]; exact (inv_le_one₀ (lt_trans zero_lt_one hw)).2 hw.le
  have hunit : IsUnit ((e.comp R.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one (⟨e x, hx⟩ : A) ?_
    apply Subtype.ext
    simp [hx0]
  have hu := (IsLocalHom.map_nonunit (f := (e.comp R.subtype).codRestrict A.toSubring hA) _ hunit)
  obtain ⟨u, hu'⟩ := hu
  have h1 : w x⁻¹ * w ((u⁻¹ : Rˣ) : R) = 1 := by
    have := congrArg (fun r : R => w (r : Ω)) u.mul_inv
    simp only [hu'] at this
    simpa using this
  have h2 : w ((u⁻¹ : Rˣ) : R) ≤ 1 := ((u⁻¹ : Rˣ) : R).2
  have h3 : 1 ≤ w x⁻¹ := by
    calc (1 : Γ) = w x⁻¹ * w ((u⁻¹ : Rˣ) : R) := h1.symm
      _ ≤ w x⁻¹ := mul_le_of_le_one_right' h2
  rw [map_inv₀] at h3
  exact absurd (one_le_inv₀ (lt_trans zero_lt_one hw) |>.1 h3) (not_le.2 hw)

/-- **the transport of a datum** into the algebraic closure of `F` -/
theorem exists_transport {k F : Type*} [Field k] [Field F] (g : k →+* F) {Ω : Type*} [Field Ω] (ι : F →+* Ω)
    (ψ : AlgebraicClosure k →+* Ω) (hc : ∀ y : k, ψ (algebraMap k _ y) = ι (g y))
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ) :
    ∃ (j : AlgebraicClosure F →+* AlgebraicClosure Ω) (ψ' : AlgebraicClosure k →+* AlgebraicClosure F)
      (A : ValuationSubring (AlgebraicClosure Ω)),
      (∀ f : F, j (algebraMap F _ f) = algebraMap Ω _ (ι f)) ∧
      (∀ x, j (ψ' x) = algebraMap Ω _ (ψ x)) ∧
      (∀ y : k, ψ' (algebraMap k _ y) = algebraMap F _ (g y)) ∧
      ∀ x : Ω, algebraMap Ω _ x ∈ A ↔ w x ≤ 1 := by
  classical
  set e := algebraMap Ω (AlgebraicClosure Ω)
  let _ : Algebra F (AlgebraicClosure Ω) := (e.comp ι).toAlgebra
  let j : AlgebraicClosure F →+* AlgebraicClosure Ω :=
    (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F) (M := AlgebraicClosure Ω)).toRingHom
  have hj : ∀ f : F, j (algebraMap F _ f) = e (ι f) := fun f =>
    (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F) (M := AlgebraicClosure Ω)).commutes f
  have hrange : ∀ x : AlgebraicClosure k, e (ψ x) ∈ j.range := by
    intro x
    obtain ⟨p, hp0, hpx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k) x)
    set q := p.map ((algebraMap F (AlgebraicClosure F)).comp g)
    have hq0 : q ≠ 0 := Polynomial.map_ne_zero hp0
    refine (IsAlgClosed.splits q).mem_range_of_isRoot hq0 ?_
    rw [Polynomial.map_map, Polynomial.IsRoot]
    have hcomp : j.comp ((algebraMap F (AlgebraicClosure F)).comp g) =
        (e.comp ψ).comp (algebraMap k (AlgebraicClosure k)) := by
      ext y; simp [hj, hc]
    rw [hcomp, Polynomial.eval_map]
    have := Polynomial.hom_eval₂ p (algebraMap k (AlgebraicClosure k)) (e.comp ψ) x
    rw [← Polynomial.aeval_def, hpx, map_zero] at this
    exact this.symm
  have hjinj : Function.Injective j := j.injective
  let eq := RingEquiv.ofBijective j.rangeRestrict ⟨fun a b h => hjinj (congrArg Subtype.val h),
    j.rangeRestrict_surjective⟩
  let ψ' : AlgebraicClosure k →+* AlgebraicClosure F :=
    eq.symm.toRingHom.comp ((e.comp ψ).codRestrict j.range hrange)
  have hψ' : ∀ x, j (ψ' x) = e (ψ x) := by
    intro x
    have : eq (ψ' x) = ((e.comp ψ).codRestrict j.range hrange) x := by simp [ψ']
    exact congrArg Subtype.val this
  obtain ⟨A, hA⟩ := exists_valuationSubring_over w (AlgebraicClosure Ω) e
  refine ⟨j, ψ', A, hj, hψ', fun y => hjinj ?_, hA⟩
  rw [hψ', hc, hj]


/-- units of a valuation subring -/
theorem vs_isUnit_iff {L : Type*} [Field L] {A : ValuationSubring L} (a : A) (ha : (a : L) ≠ 0) :
    IsUnit a ↔ (a : L)⁻¹ ∈ A := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : (a : L) * (((u⁻¹ : Aˣ) : A) : L) = 1 := by
      rw [← hu]
      exact congrArg Subtype.val u.mul_inv
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact Subtype.property _
  · intro h
    exact IsUnit.of_mul_eq_one (⟨_, h⟩ : A) (Subtype.ext (by simp [ha]))

/-- **a refinement lying over a given valuation subring**: if `O_V ⊆ O_W ∩ K`, there is a valuation subring
`O ⊆ O_W` of `L` with `O ∩ K = O_V` (`O = {y ∈ O_W : ȳ ∈ B}`, `B` a valuation subring of the residue field of `O_W`
dominating the image of `O_V`) -/
theorem exists_refinement {K L : Type*} [Field K] [Field L] (i : K →+* L) (OW : ValuationSubring L)
    (OV : ValuationSubring K) (h : OV ≤ OW.comap i) :
    ∃ O : ValuationSubring L, O ≤ OW ∧ O.comap i = OV := by
  classical
  set res := IsLocalRing.residue OW
  let f : OV →+* IsLocalRing.ResidueField OW :=
    res.comp ((i.comp OV.subtype).codRestrict OW.toSubring fun x => h x.2)
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  let S : Subring L := (B.toSubring.comap res).map OW.subtype
  have memS : ∀ y : L, y ∈ S ↔ ∃ hy : y ∈ OW, res ⟨y, hy⟩ ∈ B := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    · rintro ⟨hy, hr⟩
      exact ⟨⟨y, hy⟩, hr, rfl⟩
  have hunitW : ∀ (y : L) (hy : y ∈ OW) (hyi : y⁻¹ ∈ OW), y ≠ 0 →
      res ⟨y⁻¹, hyi⟩ = (res ⟨y, hy⟩)⁻¹ := by
    intro y hy hyi hy0
    have hm : (⟨y, hy⟩ : OW) * ⟨y⁻¹, hyi⟩ = 1 := Subtype.ext (by simp [hy0])
    have := congrArg res hm
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_right this
  -- `ȳ = 0` iff `y⁻¹ ∉ O_W` (for `y ∈ O_W`, `y ≠ 0`)
  have hres0 : ∀ (y : L) (hy : y ∈ OW), y ≠ 0 → (res ⟨y, hy⟩ = 0 ↔ y⁻¹ ∉ OW) := by
    intro y hy hy0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      vs_isUnit_iff _ hy0]
  let O : ValuationSubring L :=
    { toSubring := S
      mem_or_inv_mem' := by
        intro y
        by_cases hy : y ∈ OW
        · by_cases hr : res ⟨y, hy⟩ ∈ B
          · exact Or.inl ((memS y).2 ⟨hy, hr⟩)
          · right
            have hr0 : res ⟨y, hy⟩ ≠ 0 := fun h0 => hr (h0 ▸ B.zero_mem)
            have hy0 : y ≠ 0 := by
              rintro rfl
              exact hr0 (map_zero res)
            have hyi : y⁻¹ ∈ OW := by
              by_contra hc
              exact hr0 ((hres0 y hy hy0).2 hc)
            refine (memS _).2 ⟨hyi, ?_⟩
            rw [hunitW y hy hyi hy0]
            exact (B.mem_or_inv_mem _).resolve_left hr
        · right
          have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ OW.zero_mem)
          have hyi : y⁻¹ ∈ OW := (OW.mem_or_inv_mem y).resolve_left hy
          refine (memS _).2 ⟨hyi, ?_⟩
          have : res ⟨y⁻¹, hyi⟩ = 0 := (hres0 _ hyi (inv_ne_zero hy0)).2 (by rwa [inv_inv])
          rw [this]; exact B.zero_mem }
  refine ⟨O, fun y hy => ((memS y).1 hy).1, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    obtain ⟨hxW, hxB⟩ := (memS _).1 hx
    by_contra hxV
    have hx0 : x ≠ 0 := fun h0 => hxV (h0 ▸ OV.zero_mem)
    have hxi : x⁻¹ ∈ OV := (OV.mem_or_inv_mem x).resolve_left hxV
    have hxiW : (i x)⁻¹ ∈ OW := by rw [← map_inv₀]; exact h hxi
    have hix0 : i x ≠ 0 := (map_ne_zero i).2 hx0
    have hfx : f ⟨x⁻¹, hxi⟩ = (res ⟨i x, hxW⟩)⁻¹ := by
      rw [← hunitW (i x) hxW hxiW hix0]
      show res _ = res _
      congr 1
      exact Subtype.ext (by simp [RingHom.codRestrict])
    have hne : res ⟨i x, hxW⟩ ≠ 0 := fun h0 => (hres0 _ hxW hix0).1 h0 hxiW
    have hunit : IsUnit ((f.codRestrict B.toSubring hB) ⟨x⁻¹, hxi⟩) := by
      refine IsUnit.of_mul_eq_one (⟨res ⟨i x, hxW⟩, hxB⟩ : B) ?_
      apply Subtype.ext
      show f ⟨x⁻¹, hxi⟩ * res ⟨i x, hxW⟩ = 1
      rw [hfx, inv_mul_cancel₀ hne]
    have hu := IsLocalHom.map_nonunit (f := f.codRestrict B.toSubring hB) _ hunit
    rw [vs_isUnit_iff _ (inv_ne_zero hx0)] at hu
    exact hxV (by simpa using hu)
  · intro hx
    exact (memS _).2 ⟨h hx, hB ⟨x, hx⟩⟩

/-- **a discrete valuation ring has no proper overring**: if `v : F → ℤᵐ⁰` is surjective and the valuation
subring `B ⊇ O_v` misses some element, then `B = O_v` (here: `B ⊆ O_v`) -/
theorem le_one_of_mem_of_surj {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (hv : Function.Surjective v)
    (B : ValuationSubring F) (hle : v.valuationSubring ≤ B) {y : F} (hy : y ∉ B) :
    ∀ x ∈ B, v x ≤ 1 := by
  intro x hx
  by_contra hlt
  push Not at hlt
  apply hy
  have hA : ∀ z, v z ≤ 1 → z ∈ B := fun z hz => hle ((Valuation.mem_valuationSubring_iff _ _).2 hz)
  obtain ⟨π, hπ⟩ := hv (WithZero.exp (-1))
  have hπB : π ∈ B := hA π (by rw [hπ]; exact WithZero.exp_le_one_iff.2 (by norm_num))
  have hx0 : v x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hlt)
  by_cases hy0 : y = 0
  · rw [hy0]; exact B.zero_mem
  have hvy0 : v y ≠ 0 := (Valuation.ne_zero_iff v).2 hy0
  set m := WithZero.log (v x)
  set k := WithZero.log (v y)
  have hvx : v x = WithZero.exp m := (WithZero.exp_log hx0).symm
  have hvy : v y = WithZero.exp k := (WithZero.exp_log hvy0).symm
  have hm : 0 < m := by rw [hvx] at hlt; exact WithZero.one_lt_exp_iff.1 hlt
  set a : ℕ := k.toNat
  set b : ℕ := ((a : ℤ) * m - k).toNat
  have hb : (b : ℤ) = a * m - k := by
    have h1 : (k : ℤ) ≤ a := Int.self_le_toNat k
    have h2 : (a : ℤ) ≤ a * m := by
      have : (0 : ℤ) ≤ a := Int.natCast_nonneg _
      nlinarith
    exact Int.toNat_of_nonneg (by linarith)
  have hπ0 : π ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hxa : x ^ a * π ^ b ≠ 0 := mul_ne_zero (pow_ne_zero _ (fun h0 => hx0 (by rw [h0, map_zero])))
    (pow_ne_zero _ hπ0)
  have hu : v (y / (x ^ a * π ^ b)) = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hvy, hvx, hπ, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
      ← WithZero.exp_add, ← WithZero.exp_sub, WithZero.exp_eq_one, nsmul_eq_mul, nsmul_eq_mul]
    rw [hb]; ring
  rw [← div_mul_cancel₀ y hxa]
  exact mul_mem (hA _ hu.le) (mul_mem (pow_mem hx _) (pow_mem hπB _))

/-- **an element of `O` algebraic over `ℂ[z₀]` is congruent to a constant** (`O ⊇ ℂ`, `z₀ − 1 ∈ m_O`,
`z₀` transcendental): reduce a polynomial relation modulo `m_O` after dividing by the largest power of `z₀ − 1` -/
theorem exists_const_near {L : Type*} [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    (hC : ∀ c : ℂ, algebraMap ℂ L c ∈ O) {z₀ : L} (hzt : Transcendental ℂ z₀)
    (hz : O.valuation (z₀ - 1) < 1) {y : L} (hy : y ∈ O)
    (halg : IsAlgebraic (Algebra.adjoin ℂ {z₀}) y) : ∃ c : ℂ, O.valuation (y - algebraMap ℂ L c) < 1 := by
  classical
  set V := O.valuation
  set t := z₀ - 1
  have hVle : ∀ x ∈ O, V x ≤ 1 := fun x hx => (ValuationSubring.valuation_le_one_iff _ _).2 hx
  have hVc : ∀ c : ℂ, c ≠ 0 → V (algebraMap ℂ L c) = 1 := by
    intro c hc
    have h1 := hVle _ (hC c)
    have h2 := hVle _ (hC c⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have h0 : V (algebraMap ℂ L c) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hc)
    exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2)
  have hz₀O : z₀ ∈ O := by
    have : z₀ = t + 1 := by simp [t]
    rw [this]; exact add_mem ((ValuationSubring.valuation_le_one_iff _ _).1 hz.le) (one_mem _)
  have hpolyO : ∀ F : Polynomial ℂ, Polynomial.aeval z₀ F ∈ O := by
    intro F
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hC _) (pow_mem hz₀O _)
  have hshift : ∀ G : Polynomial ℂ, V (Polynomial.aeval z₀ G - algebraMap ℂ L (G.eval 1)) < 1 := by
    intro G
    have hroot : (G - Polynomial.C (G.eval 1)).IsRoot 1 := by simp
    set H := (G - Polynomial.C (G.eval 1)) /ₘ (Polynomial.X - Polynomial.C 1)
    have e : (Polynomial.X - Polynomial.C 1) * H = G - Polynomial.C (G.eval 1) :=
      (Polynomial.mul_divByMonic_eq_iff_isRoot).2 hroot
    have e2 : Polynomial.aeval z₀ G - algebraMap ℂ L (G.eval 1) = t * Polynomial.aeval z₀ H := by
      have := congrArg (Polynomial.aeval z₀) e
      rw [map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
        map_one] at this
      rw [← this]
    rw [e2, map_mul]
    exact mul_lt_one_of_lt_of_le hz (hVle _ (hpolyO _))
  have hunitG : ∀ G : Polynomial ℂ, G.eval 1 ≠ 0 → V (Polynomial.aeval z₀ G) = 1 := by
    intro G hG
    have e : Polynomial.aeval z₀ G = (Polynomial.aeval z₀ G - algebraMap ℂ L (G.eval 1)) +
        algebraMap ℂ L (G.eval 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hVc _ hG]; exact hshift G), hVc _ hG]
  obtain ⟨P, hP0, hPy⟩ := halg
  -- the coefficients as polynomials in `z₀`
  have hF : ∀ i, ∃ F : Polynomial ℂ, Polynomial.aeval z₀ F = ((P.coeff i : Algebra.adjoin ℂ {z₀}) : L) := by
    intro i
    have : ((P.coeff i : Algebra.adjoin ℂ {z₀}) : L) ∈ (Polynomial.aeval z₀ : Polynomial ℂ →ₐ[ℂ] L).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (P.coeff i).2
    obtain ⟨F, hF⟩ := this
    exact ⟨F, hF⟩
  choose F hFe using hF
  have hFne : ∀ i, P.coeff i ≠ 0 → F i ≠ 0 := by
    intro i hi h0
    apply hi
    apply Subtype.ext
    rw [← hFe, h0, map_zero]; rfl
  set N := P.natDegree + 1
  set S := (Finset.range N).filter (fun i => P.coeff i ≠ 0)
  have hlead : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have hSne : S.Nonempty :=
    ⟨P.natDegree, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), hlead⟩⟩
  set k : ℕ → ℕ := fun i => (F i).rootMultiplicity 1
  set G : ℕ → Polynomial ℂ := fun i => F i /ₘ (Polynomial.X - Polynomial.C 1) ^ k i
  have hFG : ∀ i, F i = (Polynomial.X - Polynomial.C 1) ^ k i * G i := fun i =>
    (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq (F i) 1).symm
  have hG1 : ∀ i ∈ S, (G i).eval 1 ≠ 0 := fun i hi =>
    Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero 1 (hFne i (Finset.mem_filter.1 hi).2)
  have hcoef : ∀ i, ((P.coeff i : Algebra.adjoin ℂ {z₀}) : L) = t ^ k i * Polynomial.aeval z₀ (G i) := by
    intro i
    rw [← hFe, hFG, map_mul, map_pow]
    simp [t]
  obtain ⟨j, hjS, hjmin⟩ := Finset.exists_min_image S k hSne
  -- the relation divided by `t^{k j}`
  have ht0 : t ≠ 0 := by
    intro h0
    have h1 : z₀ = 1 := sub_eq_zero.1 h0
    apply hzt
    rw [h1]; exact isAlgebraic_one
  have hrel : ∑ i ∈ S, t ^ (k i - k j) * Polynomial.aeval z₀ (G i) * y ^ i = 0 := by
    have h1 : Polynomial.aeval y P = ∑ i ∈ Finset.range N, ((P.coeff i : Algebra.adjoin ℂ {z₀}) : L) * y ^ i := by
      rw [Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]; rfl
    rw [hPy] at h1
    have h2 : ∑ i ∈ Finset.range N, ((P.coeff i : Algebra.adjoin ℂ {z₀}) : L) * y ^ i =
        ∑ i ∈ S, ((P.coeff i : Algebra.adjoin ℂ {z₀}) : L) * y ^ i := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hiS => ?_).symm
      have h0 : P.coeff i = 0 := by
        by_contra hc; exact hiS (Finset.mem_filter.2 ⟨hi, hc⟩)
      rw [h0]; simp
    rw [h2] at h1
    have h3 : ∑ i ∈ S, ((P.coeff i : Algebra.adjoin ℂ {z₀}) : L) * y ^ i =
        t ^ k j * ∑ i ∈ S, t ^ (k i - k j) * Polynomial.aeval z₀ (G i) * y ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hcoef, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hjmin i hi)]
    rw [h3] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ ht0)
  -- the reduced polynomial over `ℂ`
  set S' := S.filter (fun i => k i = k j)
  set R : Polynomial ℂ := ∑ i ∈ S', Polynomial.C ((G i).eval 1) * Polynomial.X ^ i
  have hRj : R.coeff j = (G j).eval 1 := by
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    have hjS' : j ∈ S' := Finset.mem_filter.2 ⟨hjS, rfl⟩
    simp [hjS']
  have hR0 : R ≠ 0 := fun h => hG1 j hjS (by rw [← hRj, h, Polynomial.coeff_zero])
  have hRy : V (Polynomial.aeval y R) < 1 := by
    have e : Polynomial.aeval y R = ∑ i ∈ S, ((if k i = k j then algebraMap ℂ L ((G i).eval 1) else 0) -
        t ^ (k i - k j) * Polynomial.aeval z₀ (G i)) * y ^ i := by
      rw [Finset.sum_congr rfl (fun i _ => sub_mul _ _ _), Finset.sum_sub_distrib]
      rw [show ∑ i ∈ S, t ^ (k i - k j) * Polynomial.aeval z₀ (G i) * y ^ i = 0 from hrel, sub_zero]
      simp only [R, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ite_mul, zero_mul]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [e]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le ?_ (hVle _ (pow_mem hy _))
    split_ifs with h
    · rw [h, Nat.sub_self, pow_zero, one_mul, ← Valuation.map_neg, neg_sub]
      exact hshift _
    · have hlt : k j < k i := lt_of_le_of_ne (hjmin i hi) (Ne.symm h)
      rw [zero_sub, Valuation.map_neg, map_mul, map_pow]
      refine mul_lt_one_of_lt_of_le ?_ (hVle _ (hpolyO _))
      exact pow_lt_one₀ zero_le hz (by omega)
  -- `R` splits
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := R))
  have hev : Polynomial.aeval y R = algebraMap ℂ L R.leadingCoeff *
      (R.roots.map fun α => y - algebraMap ℂ L α).prod := by
    conv_lhs => rw [← hsplit]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun α _ => by simp
  rw [hev, map_mul, hVc _ (Polynomial.leadingCoeff_ne_zero.2 hR0), one_mul, map_multiset_prod,
    Multiset.map_map] at hRy
  by_contra hcon
  push Not at hcon
  have hall : ∀ α ∈ R.roots, (V ∘ fun α => y - algebraMap ℂ L α) α = 1 := fun α _ =>
    le_antisymm (hVle _ (sub_mem hy (hC α))) (hcon α)
  rw [Multiset.map_congr rfl hall, Multiset.map_const', Multiset.prod_replicate, one_pow] at hRy
  exact lt_irrefl _ hRy

end Circle.S45.Sep
