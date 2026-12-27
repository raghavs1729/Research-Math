import P.S45.HahnSplit
import P.S45.Transfer
import P.Circle.ValStatements

/-!
# S45/PuiseuxReg — B4.10 (a): no poles of `∂_u ∂_w log f` at `z = z₀ ≠ 0` (mixednorm.md l.183–207)

`puiseux_regular_of` proves `puiseux_regular` (`Circle/ValStatements.lean`) for every
`z₀` (the hypothesis `z₀ ≠ 0` is not used).

Proof. Send `ℂ(z,x)` into Hahn series in `t` over `K̄` by `z ↦ z₀ + t`, `x ↦ x` (`J`, values in power
series); this map has values in the Laurent series in `t`, so by Newton–Puiseux it extends to an
embedding `ι : K̄ → HahnSeries ℚ K̄` (`exists_embedding`). On Hahn series `∂_u` acts coefficientwise
(`dmap`), and `ι` intertwines the two (`Transfer.intertwine`); a coefficientwise derivation does not
lower the `t`-order, so `ι(∂_u ∂_w log g)` has order `≥ 0` for every `g ≠ 0`. Conjugation commutes with
`∂_u`, and the `t`-order of `J` on `ℂ(z,x)` is the `(z − z₀)`-adic order, so `Transfer.le_one_of_conj`
gives `v(∂_u ∂_w log f) ≤ 1` for every extension `v` of the `(z − z₀)`-adic order.
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

attribute [-instance] HahnSeries.powerSeriesAlgebra

/-- `ℂ[z,x] → K̄` -/
def pb : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂 :=
  (algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp (algebraMap _ (Kzx m₁ m₂ m₃))

theorem pb_eq (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : pb f = polyBar f := rfl

theorem pb_C (c : ℂ) : pb (C c : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = algebraMap ℂ 𝕂 c := by
  show algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap _ _ (C c)) = _
  rw [IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂,
    IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃),
    MvPolynomial.algebraMap_eq]

theorem pb_injective : Function.Injective (pb : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂) :=
  (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective.comp (IsFractionRing.injective _ _)

/-- `ℂ[x] → K̄`, `x ↦ x̄` -/
def evx : MvPolynomial (Idx m₁ m₂ m₃) ℂ →+* 𝕂 := eval₂Hom (algebraMap ℂ 𝕂) xBar

theorem evx_eq : (evx : MvPolynomial (Idx m₁ m₂ m₃) ℂ →+* 𝕂) = pb.comp (rename some).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a => ?_)
  · simp only [evx, coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C, pb_C]
  · simp only [evx, coe_eval₂Hom, eval₂_X, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    rfl

theorem evx_injective : Function.Injective (evx : MvPolynomial (Idx m₁ m₂ m₃) ℂ →+* 𝕂) := by
  rw [evx_eq]
  exact pb_injective.comp (rename_injective _ (Option.some_injective _))

variable (m₁ m₂ m₃) in
/-- `z ↦ z₀ + t`, `x ↦ x̄`, into power series over `K̄` -/
def jps (z₀ : ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* PowerSeries 𝕂 :=
  eval₂Hom (PowerSeries.C.comp (algebraMap ℂ 𝕂))
    (fun o => Option.elim o (PowerSeries.C (algebraMap ℂ 𝕂 z₀) + PowerSeries.X)
      (fun a => PowerSeries.C (xBar a)))

/-- the constant term of `jps z₀ r` is `r(z₀, x̄)` -/
theorem constantCoeff_jps (z₀ : ℂ) :
    (PowerSeries.constantCoeff).comp (jps m₁ m₂ m₃ z₀) =
      evx.comp ((Polynomial.evalRingHom (C z₀)).comp
        (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toRingEquiv.toRingHom) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
  · simp [jps, evx]
  · cases o with
    | none => simp [jps, evx]
    | some a => simp [jps, evx]

/-- `s = z − z₀` -/
def sz (z₀ : ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ := X none - C z₀

theorem jps_sz (z₀ : ℂ) : jps m₁ m₂ m₃ z₀ (sz z₀) = PowerSeries.X := by
  simp [jps, sz]

/-- `r = (z − z₀)^n q` with `q(z₀, x) ≠ 0` -/
theorem exists_decomp (z₀ : ℂ) {r : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hr : r ≠ 0) :
    ∃ (n : ℕ) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ), r = sz z₀ ^ n * q ∧ ¬ sz z₀ ∣ q ∧
      PowerSeries.constantCoeff (jps m₁ m₂ m₃ z₀ q) ≠ 0 := by
  set E := optionEquivLeft ℂ (Idx m₁ m₂ m₃)
  have hP : E r ≠ 0 := by rwa [ne_eq, AddEquivClass.map_eq_zero_iff]
  obtain ⟨Q, hPQ, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (E r) hP (C z₀)
  have hEs : E (sz z₀) = Polynomial.X - Polynomial.C (C z₀) := by
    simp [E, sz]
  refine ⟨Polynomial.rootMultiplicity (C z₀) (E r), E.symm Q, ?_, ?_, ?_⟩
  · apply E.injective
    rw [map_mul, map_pow, hEs, AlgEquiv.apply_symm_apply, ← hPQ]
  · rintro ⟨c, hc⟩
    apply hQ
    refine ⟨E c, ?_⟩
    rw [← hEs, ← map_mul, ← hc, AlgEquiv.apply_symm_apply]
  · have h1 := congrArg (fun φ => φ (E.symm Q)) (constantCoeff_jps (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) z₀)
    simp only [RingHom.coe_comp, Function.comp_apply] at h1
    rw [h1]
    intro h0
    have h2 := evx_injective (h0.trans (map_zero _).symm)
    apply hQ
    rw [Polynomial.dvd_iff_isRoot]
    change Polynomial.eval (C z₀) (E (E.symm Q)) = 0 at h2
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2

variable (m₁ m₂ m₃) in
/-- `ℂ[z,x] → K̄((t))` -/
def jL (z₀ : ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* LaurentSeries 𝕂 :=
  (HahnSeries.ofPowerSeries ℤ 𝕂).comp (jps m₁ m₂ m₃ z₀)

theorem jps_decomp (z₀ : ℂ) {r q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {n : ℕ} (h : r = sz z₀ ^ n * q) :
    jps m₁ m₂ m₃ z₀ r = PowerSeries.X ^ n * jps m₁ m₂ m₃ z₀ q := by
  rw [h, map_mul, map_pow, jps_sz]

theorem jL_injective (z₀ : ℂ) : Function.Injective (jL m₁ m₂ m₃ z₀) := by
  refine (injective_iff_map_eq_zero _).2 fun r hr0 => ?_
  by_contra hr
  obtain ⟨n, q, hrq, -, hq⟩ := exists_decomp z₀ hr
  have hq0 : jps m₁ m₂ m₃ z₀ q ≠ 0 := by
    intro h0; rw [h0, map_zero] at hq; exact hq rfl
  have h1 : jps m₁ m₂ m₃ z₀ r ≠ 0 := by
    rw [jps_decomp z₀ hrq]
    exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hq0
  apply h1
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero]; exact hr0

variable (m₁ m₂ m₃) in
/-- `ℂ(z,x) → K̄((t))`, `z ↦ z₀ + t` -/
def j₀ (z₀ : ℂ) : Kzx m₁ m₂ m₃ →+* LaurentSeries 𝕂 := IsFractionRing.lift (jL_injective z₀)

theorem j₀_alg (z₀ : ℂ) (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    j₀ m₁ m₂ m₃ z₀ (algebraMap _ _ r) = jL m₁ m₂ m₃ z₀ r :=
  IsFractionRing.lift_algebraMap _ _

variable (m₁ m₂ m₃) in
/-- `ℂ[z,x] → HahnSeries ℚ K̄` -/
def JH (z₀ : ℂ) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* HahnSeries ℚ 𝕂 :=
  (phi 𝕂 1 one_pos).comp (jL m₁ m₂ m₃ z₀)

theorem phi_one_coeff (x : LaurentSeries 𝕂) (n : ℤ) : (phi 𝕂 1 one_pos x).coeff (n : ℚ) = x.coeff n := by
  have h : divHom 1 n = (n : ℚ) := by rw [divHom_apply, Nat.cast_one, div_one]
  rw [← h]
  exact HahnSeries.embDomain_coeff

theorem phi_one_coeff_neg (x : LaurentSeries 𝕂) (hx : ∀ n : ℤ, n < 0 → x.coeff n = 0) (q : ℚ)
    (hq : q < 0) : (phi 𝕂 1 one_pos x).coeff q = 0 := by
  by_cases hr : q ∈ Set.range (divHom 1)
  · obtain ⟨n, rfl⟩ := hr
    have h : divHom 1 n = (n : ℚ) := by rw [divHom_apply, Nat.cast_one, div_one]
    rw [h] at hq ⊢
    rw [phi_one_coeff]
    exact hx n (by exact_mod_cast hq)
  · exact HahnSeries.embDomain_of_notMem_range hr

theorem pos_of_coeff {F : Type*} [Field F] (x : HahnSeries ℚ F) (hx : ∀ q : ℚ, q < 0 → x.coeff q = 0) :
    Pos x := by
  unfold Pos
  by_contra h
  rw [not_le] at h
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
  rw [← hg] at h
  exact HahnSeries.coeff_orderTop_ne hg.symm (hx g (by exact_mod_cast h))

/-- a power series with nonzero constant term has order `0` -/
theorem orderTop_phi_ps {Q : PowerSeries 𝕂} (hQ : PowerSeries.constantCoeff Q ≠ 0) :
    (phi 𝕂 1 one_pos (HahnSeries.ofPowerSeries ℤ 𝕂 Q)).orderTop = 0 := by
  refine le_antisymm ?_ (pos_of_coeff _ fun q hq => phi_one_coeff_neg _ (fun n hn => ?_) q hq)
  · have h0 : (phi 𝕂 1 one_pos (HahnSeries.ofPowerSeries ℤ 𝕂 Q)).coeff ((0 : ℤ) : ℚ) ≠ 0 := by
      rw [phi_one_coeff, PowerSeries.coeff_coe, if_neg (lt_irrefl 0)]
      simpa using hQ
    have := HahnSeries.orderTop_le_of_coeff_ne_zero h0
    simpa using this
  · rw [PowerSeries.coeff_coe, if_pos hn]

theorem JH_sz (z₀ : ℂ) : JH m₁ m₂ m₃ z₀ (sz z₀) = HahnSeries.single 1 1 := by
  rw [JH, jL, RingHom.comp_apply, RingHom.comp_apply, jps_sz, HahnSeries.ofPowerSeries_X]
  rw [phi, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
  congr 1
  rw [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, divHom_apply]; simp

/-- the `t`-order of `J r` is the `(z − z₀)`-adic order of `r` -/
theorem orderTop_JH (z₀ : ℂ) {r q : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {n : ℕ} (h : r = sz z₀ ^ n * q)
    (hq : PowerSeries.constantCoeff (jps m₁ m₂ m₃ z₀ q) ≠ 0) :
    (JH m₁ m₂ m₃ z₀ r).orderTop = (n : ℚ) := by
  rw [h, map_mul, map_pow, JH_sz, HahnSeries.orderTop_mul, HahnSeries.single_pow, one_pow,
    HahnSeries.orderTop_single one_ne_zero]
  have : (JH m₁ m₂ m₃ z₀ q).orderTop = 0 := orderTop_phi_ps hq
  rw [this, add_zero, nsmul_eq_mul, mul_one]

theorem JH_C (z₀ : ℂ) (c : ℂ) :
    JH m₁ m₂ m₃ z₀ (C c) = HahnSeries.C (algebraMap ℂ 𝕂 c) := by
  simp [JH, jL, jps, phi, HahnSeries.ofPowerSeries_C]

theorem JH_X_none (z₀ : ℂ) :
    JH m₁ m₂ m₃ z₀ (X none) = HahnSeries.C (algebraMap ℂ 𝕂 z₀) + HahnSeries.single 1 1 := by
  have h : (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = sz z₀ + C z₀ := by rw [sz]; ring
  rw [h, map_add, JH_sz, JH_C, add_comm]

theorem JH_X_some (z₀ : ℂ) (a : Idx m₁ m₂ m₃) :
    JH m₁ m₂ m₃ z₀ (X (some a)) = HahnSeries.C (xBar a) := by
  simp [JH, jL, jps, phi, HahnSeries.ofPowerSeries_C]

/-- quotient rule -/
theorem der_div {R A : Type*} [CommRing R] [Field A] [Algebra R A] (d : Derivation R A A) (x : A)
    {y : A} (hy : y ≠ 0) : d (x / y) = (d x * y - x * d y) / y ^ 2 := by
  have h := d.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

/-- `∂_u` commutes with the map to Hahn series on polynomials -/
theorem dmap_JH {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (z₀ : ℂ) (u : Idx m₁ m₂ m₃)
    (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    dmap (Dx u) (JH m₁ m₂ m₃ z₀ r) = JH m₁ m₂ m₃ z₀ (pderiv (some u) r) := by
  induction r using MvPolynomial.induction_on with
  | C c => rw [JH_C, dmap_C, Derivation.map_algebraMap, map_zero, pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, dmap_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, dmap_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul]
    congr 1
    congr 1
    cases i with
    | none =>
      simp [JH_X_none, dmap_add, dmap_single, pderiv_X]
    | some a =>
      rw [JH_X_some, dmap_C]
      have h1 : Dx u (xBar a) = pb (pderiv (some u) (X (some a))) := hDx u (X (some a))
      rw [h1, pderiv_X, Pi.single_apply]
      split_ifs
      · rw [map_one, map_one, map_one]
      · rw [map_zero, map_zero, map_zero]

theorem Dx_pb {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (u : Idx m₁ m₂ m₃)
    (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Dx u (pb r) = pb (pderiv (some u) r) := hDx u r

theorem pb_mem_range (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    pb r ∈ (algebraMap (Kzx m₁ m₂ m₃) 𝕂).fieldRange := ⟨_, rfl⟩

/-- `∂_u` preserves `ℂ(z,x)` -/
theorem Dx_mem_range {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (u : Idx m₁ m₂ m₃)
    (c : Kzx m₁ m₂ m₃) : Dx u (algebraMap _ 𝕂 c) ∈ (algebraMap (Kzx m₁ m₂ m₃) 𝕂).fieldRange := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
  have hb0 : pb b ≠ 0 := (map_ne_zero_iff _ pb_injective).2 (nonZeroDivisors.ne_zero hb)
  rw [map_div₀]
  change Dx u (pb a / pb b) ∈ _
  rw [der_div _ _ hb0, Dx_pb hDx, Dx_pb hDx]
  exact div_mem (sub_mem (mul_mem (pb_mem_range _) (pb_mem_range _))
    (mul_mem (pb_mem_range _) (pb_mem_range _))) (pow_mem (pb_mem_range _) _)

/-- conjugation commutes with `∂_u` -/
theorem Dx_conj {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (u : Idx m₁ m₂ m₃)
    (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂) (y : 𝕂) : Dx u (σ y) = σ (Dx u y) := by
  refine Transfer.intertwine (K := Kzx m₁ m₂ m₃) (σ : 𝕂 →+* 𝕂) (Dx u) (Dx u) (fun c => ?_) y
  obtain ⟨c', hc'⟩ := Dx_mem_range hDx u c
  change Dx u (σ (algebraMap _ 𝕂 c)) = σ (Dx u (algebraMap _ 𝕂 c))
  rw [σ.commutes, ← hc', σ.commutes]

/-- **B4.10 (a)**: `∂_u ∂_w log f` has no pole along `z = z₀` -/
theorem puiseux_regular_of (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (hDx : PdExt Dx) (z₀ : ℂ)
    (v : Valuation 𝕂 Γq) (hv : IsPadicExt (X none - C z₀) v) (f : 𝕂) (hf : f ≠ 0)
    (u w : Idx m₁ m₂ m₃) : v (Dx u (Dx w f / f)) ≤ 1 := by
  obtain ⟨ι, hι⟩ := exists_embedding (L := 𝕂) 1 one_pos (j₀ m₁ m₂ m₃ z₀)
  have hιp : ∀ r, ι (pb r) = JH m₁ m₂ m₃ z₀ r := fun r => by
    show ι (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ)
      (Kzx m₁ m₂ m₃) r)) = _
    rw [hι, j₀_alg]; rfl
  have hJne : ∀ r : MvPolynomial (ZX m₁ m₂ m₃) ℂ, r ≠ 0 → JH m₁ m₂ m₃ z₀ r ≠ 0 := fun r hr => by
    rw [← hιp]; exact (map_ne_zero ι).2 ((map_ne_zero_iff _ pb_injective).2 hr)
  -- the intertwining
  have hint : ∀ a (y : 𝕂), dmapDer (Dx a) (ι y) = ι (Dx a y) := by
    intro a
    refine Transfer.intertwine (K := Kzx m₁ m₂ m₃) (R := ℂ) ι (Dx a) (dmapDer (Dx a)) fun c => ?_
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hb0 : pb q ≠ 0 := (map_ne_zero_iff _ pb_injective).2 hq0
    rw [map_div₀]
    change dmapDer (Dx a) (ι (pb p / pb q)) = ι (Dx a (pb p / pb q))
    rw [der_div _ _ hb0, map_div₀, der_div _ _ ((map_ne_zero ι).2 hb0), Dx_pb hDx, Dx_pb hDx]
    simp only [map_div₀, map_sub, map_mul, map_pow, hιp, dmapDer_apply, dmap_JH hDx]
  -- the test on conjugates
  refine Transfer.le_one_of_conj (K := Kzx m₁ m₂ m₃) ι (posRing 𝕂) v ?_ _ fun σ => ?_
  · intro c hc
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    by_cases ha : a = 0
    · rw [ha, map_zero, zero_div, map_zero, map_zero]; exact zero_le
    obtain ⟨n, a', rfl, ha'd, ha'⟩ := exists_decomp z₀ ha
    obtain ⟨m, b', rfl, hb'd, hb'⟩ := exists_decomp z₀ hb0
    have hb'0 : b' ≠ 0 := by rintro rfl; exact hb0 (by rw [mul_zero])
    have ha'0 : a' ≠ 0 := by rintro rfl; exact ha (by rw [mul_zero])
    rw [map_div₀] at hc ⊢
    change ι (pb _ / pb _) ∈ posRing 𝕂 at hc
    change v (pb _ / pb _) ≤ 1
    rw [map_div₀, hιp, hιp] at hc
    -- the orders
    have hoa := orderTop_JH z₀ (rfl : sz z₀ ^ n * a' = _) ha'
    have hob := orderTop_JH z₀ (rfl : sz z₀ ^ m * b' = _) hb'
    have hJb := hJne _ hb0
    have hmn : m ≤ n := by
      have h1 : JH m₁ m₂ m₃ z₀ (sz z₀ ^ n * a') =
          (JH m₁ m₂ m₃ z₀ (sz z₀ ^ n * a') / JH m₁ m₂ m₃ z₀ (sz z₀ ^ m * b')) *
            JH m₁ m₂ m₃ z₀ (sz z₀ ^ m * b') := (div_mul_cancel₀ _ hJb).symm
      have h2 := congrArg HahnSeries.orderTop h1
      rw [HahnSeries.orderTop_mul, hoa, hob] at h2
      have h3 : ((m : ℚ) : WithTop ℚ) ≤ ((n : ℚ) : WithTop ℚ) := by
        rw [h2]; exact le_add_of_nonneg_left hc
      exact_mod_cast WithTop.coe_le_coe.1 h3
    have e1 : v (polyBar (sz z₀ ^ n * a')) = expNeg n := hv a' n ha'0 ha'd
    have e2 : v (polyBar (sz z₀ ^ m * b')) = expNeg m := hv b' m hb'0 hb'd
    rw [map_div₀, pb_eq, pb_eq, e1, e2]
    rw [div_le_one₀ (by simp [expNeg]), expNeg, expNeg, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
      neg_le_neg_iff]
    exact_mod_cast hmn
  · rw [mem_posRing, ← Dx_conj hDx u σ, map_div₀ σ, ← Dx_conj hDx w σ, ← hint, map_div₀, ← hint]
    have hg : ι (σ f) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero σ).2 hf)
    exact dmap_mem_pos _ (logDer_mem_pos _ hg)

/-- the original statement `puiseux_regular` -/
theorem puiseux_regular_proof (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂)
    (hDx : PdExt Dx) (z₀ : ℂ) (_hz₀ : z₀ ≠ 0) (v : Valuation 𝕂 Γq)
    (hv : IsPadicExt (X none - C z₀) v) (f : 𝕂) (hf : f ≠ 0) (u w : Idx m₁ m₂ m₃) :
    v (Dx u (Dx w f / f)) ≤ 1 :=
  puiseux_regular_of Dx hDx z₀ v hv f hf u w

end S45

end Circle
