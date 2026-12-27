import P.S45.PuiseuxReg

/-!
# S45/PoleOrder — B4.9, first piece: poles of `∂_u ∂_w log f` along `D` have order at most two
(mixednorm.md l.21–60; w2-a7.tex l.406–408: "`d log S_λ = q dΠ/Π + o(Π^{-1})`, so a pole of `m_λ` has order
at most two")

`pole_order_le_two_of`: let `D ∈ ℂ[z,x]` be irreducible and `ξ ∈ K̄` a point of `D = 0` in the `x_a`-direction:
`D(z, x_{≠a}, ξ) = 0`, `∂_a D(z, x_{≠a}, ξ) ≠ 0`, and `r(z, x_{≠a}, ξ) ≠ 0` whenever `D ∤ r`. Then for every
extension `v` of the `D`-adic order to `K̄` and every `f ≠ 0`, `v(D² ∂_u ∂_w log f) ≤ 1`.

Proof. `x_a ↦ ξ + t`, `x_b ↦ x̄_b`, `z ↦ z̄` sends `ℂ[z,x]` into power series over `K̄`; the `t`-order is the
`D`-adic order (`orderTop_JD`), and the map extends to `ι : K̄ → HahnSeries ℚ K̄`. The derivation
`θ_b = D·∂_b` goes to `Θ_b = ι(D)·∂_b^{coef} + φ_b·t d/dt` with `φ_b = ι(D)([b = a] − ∂_b ξ)/t` of order `≥ 0`
(`Theta_JD`); both summands are log-integral, so `Θ_b g / g` has order `≥ 0`. With
`D² ∂_u (∂_w f / f) = θ_u(θ_w f / f) − ∂_u D · θ_w f / f` and the conjugation argument of `S45/Transfer`, done.
The point `ξ` (a simple root of `D` in `x_a` over `\overline{ℂ(z, x_{≠a})}`, Gauss's lemma) is a hypothesis here.
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

attribute [-instance] HahnSeries.powerSeriesAlgebra

section Euler

variable {F : Type*} [Field F] [CharZero F] [Algebra ℂ F]

/-- the Euler operator `t d/dt` on Hahn series: `t^q ↦ q t^q` -/
def thetaT (f : HahnSeries ℚ F) : HahnSeries ℚ F where
  coeff q := (q : F) * f.coeff q
  isPWO_support' := f.isPWO_support.mono fun q hq h => hq (by
    show (q : F) * f.coeff q = 0
    rw [h, mul_zero])

@[simp] theorem thetaT_coeff (f : HahnSeries ℚ F) (q : ℚ) : (thetaT f).coeff q = (q : F) * f.coeff q :=
  rfl

theorem support_thetaT (f : HahnSeries ℚ F) : (thetaT f).support ⊆ f.support :=
  fun q hq h => hq (by rw [thetaT_coeff, h, mul_zero])

theorem thetaT_mul (f g : HahnSeries ℚ F) : thetaT (f * g) = f * thetaT g + g * thetaT f := by
  ext q
  rw [HahnSeries.coeff_add, thetaT_coeff, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support (support_thetaT g), mul_comm g,
    HahnSeries.coeff_mul_left' f.isPWO_support (support_thetaT f), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨-, -, hq⟩ := Finset.mem_addAntidiagonal.1 hij
  rw [thetaT_coeff, thetaT_coeff, ← hq]
  push_cast
  ring

/-- `t d/dt` as a derivation -/
def thetaTDer : Derivation ℂ (HahnSeries ℚ F) (HahnSeries ℚ F) :=
  Derivation.mk'
    { toFun := thetaT
      map_add' := fun f g => by ext q; simp [mul_add]
      map_smul' := fun c f => by
        ext q
        simp only [thetaT_coeff, HahnSeries.coeff_smul, RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def]; ring }
    (fun f g => by rw [smul_eq_mul, smul_eq_mul]; exact thetaT_mul f g)

@[simp] theorem thetaTDer_apply (f : HahnSeries ℚ F) : thetaTDer f = thetaT f := rfl

theorem orderTop_thetaT (f : HahnSeries ℚ F) : f.orderTop ≤ (thetaT f).orderTop := by
  by_cases hf : thetaT f = 0
  · rw [hf, HahnSeries.orderTop_zero]; exact le_top
  have hf' : f ≠ 0 := by rintro rfl; apply hf; ext q; simp
  rw [HahnSeries.orderTop_of_ne_zero hf, HahnSeries.orderTop_of_ne_zero hf', WithTop.coe_le_coe]
  exact Set.IsWF.min_le_min_of_subset (support_thetaT f)

theorem thetaT_mem_pos {f : HahnSeries ℚ F} (hf : Pos f) : Pos (thetaT f) :=
  le_trans hf (orderTop_thetaT f)

theorem logT_mem_pos {g : HahnSeries ℚ F} (hg : g ≠ 0) : Pos (thetaT g / g) := by
  unfold Pos
  rw [div_eq_mul_inv]
  calc (0 : WithTop ℚ) = g.orderTop + g⁻¹.orderTop := (orderTop_inv hg).symm
    _ ≤ (thetaT g).orderTop + g⁻¹.orderTop := add_le_add_left (orderTop_thetaT g) _
    _ ≤ (thetaT g * g⁻¹).orderTop := HahnSeries.orderTop_add_le_mul

theorem thetaT_add (f g : HahnSeries ℚ F) : thetaT (f + g) = thetaT f + thetaT g := by
  ext q; simp [mul_add]

theorem thetaT_C (c : F) : thetaT (HahnSeries.C c : HahnSeries ℚ F) = 0 := by
  ext q
  simp only [thetaT_coeff, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_zero]
  split_ifs with h <;> simp [h]

theorem thetaT_single_one : thetaT (HahnSeries.single (1 : ℚ) (1 : F)) = HahnSeries.single 1 1 := by
  ext q
  simp only [thetaT_coeff, HahnSeries.coeff_single]
  split_ifs with h <;> simp [h]

end Euler

variable (m₁ m₂ m₃) in
/-- `x_a ↦ ξ + t`, `x_b ↦ x̄_b`, `z ↦ z̄`, into power series over `K̄` -/
def jxi (a : Idx m₁ m₂ m₃) (ξ : 𝕂) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* PowerSeries 𝕂 :=
  eval₂Hom (PowerSeries.C.comp (algebraMap ℂ 𝕂)) fun o => Option.elim o (PowerSeries.C (zBar m₁ m₂ m₃))
    fun b => if b = a then PowerSeries.C ξ + PowerSeries.X else PowerSeries.C (xBar b)

variable (m₁ m₂ m₃) in
/-- evaluation at `x_a = ξ` -/
def evxi (a : Idx m₁ m₂ m₃) (ξ : 𝕂) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂 :=
  eval₂Hom (algebraMap ℂ 𝕂) fun o => Option.elim o (zBar m₁ m₂ m₃) fun b => if b = a then ξ else xBar b

theorem constantCoeff_jxi (a : Idx m₁ m₂ m₃) (ξ : 𝕂) :
    (PowerSeries.constantCoeff).comp (jxi m₁ m₂ m₃ a ξ) = evxi m₁ m₂ m₃ a ξ := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
  · simp [jxi, evxi]
  · cases o with
    | none => simp [jxi, evxi]
    | some b => by_cases h : b = a <;> simp [jxi, evxi, h]

theorem coeff_one_mul (φ ψ : PowerSeries 𝕂) :
    PowerSeries.coeff 1 (φ * ψ) = PowerSeries.constantCoeff φ * PowerSeries.coeff 1 ψ +
      PowerSeries.coeff 1 φ * PowerSeries.constantCoeff ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- the `t`-coefficient is the derivative in `x_a` at `ξ` -/
theorem coeff_one_jxi (a : Idx m₁ m₂ m₃) (ξ : 𝕂) (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    PowerSeries.coeff 1 (jxi m₁ m₂ m₃ a ξ r) = evxi m₁ m₂ m₃ a ξ (pderiv (some a) r) := by
  classical
  have h0 : ∀ r, PowerSeries.constantCoeff (jxi m₁ m₂ m₃ a ξ r) = evxi m₁ m₂ m₃ a ξ r := fun r =>
    congrArg (fun φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂 => φ r) (constantCoeff_jxi a ξ)
  induction r using MvPolynomial.induction_on with
  | C c => simp [jxi]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, coeff_one_mul, hp, h0, h0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul]
    cases i with
    | none =>
      simp [jxi, evxi, pderiv_X]; ring
    | some b =>
      by_cases h : b = a
      · subst h; simp [jxi, evxi, pderiv_X]; ring
      · simp [jxi, evxi, pderiv_X, h]; ring

variable (m₁ m₂ m₃) in
/-- `ℂ[z,x] → HahnSeries ℚ K̄` at the point `ξ` -/
def JD (a : Idx m₁ m₂ m₃) (ξ : 𝕂) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* HahnSeries ℚ 𝕂 :=
  (phi 𝕂 1 one_pos).comp ((HahnSeries.ofPowerSeries ℤ 𝕂).comp (jxi m₁ m₂ m₃ a ξ))

theorem pos_phi_ps (Q : PowerSeries 𝕂) : Pos (phi 𝕂 1 one_pos (HahnSeries.ofPowerSeries ℤ 𝕂 Q)) :=
  pos_of_coeff _ fun q hq => phi_one_coeff_neg _ (fun n hn => by
    rw [PowerSeries.coeff_coe, if_pos hn]) q hq

theorem le_orderTop_ofQ {F : Type*} [Field F] (x : HahnSeries ℚ F) (k : ℚ)
    (h : ∀ q : ℚ, q < k → x.coeff q = 0) : (k : WithTop ℚ) ≤ x.orderTop := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hg] at hlt
  exact HahnSeries.coeff_orderTop_ne hg.symm (h g (by exact_mod_cast hlt))

/-- a power series with `c₀ = 0`, `c₁ ≠ 0` has order `1` -/
theorem orderTop_phi_ps_one {Q : PowerSeries 𝕂} (h0 : PowerSeries.constantCoeff Q = 0)
    (h1 : PowerSeries.coeff 1 Q ≠ 0) :
    (phi 𝕂 1 one_pos (HahnSeries.ofPowerSeries ℤ 𝕂 Q)).orderTop = (1 : ℚ) := by
  refine le_antisymm ?_ (le_orderTop_ofQ _ 1 fun q hq => ?_)
  · have hc : (phi 𝕂 1 one_pos (HahnSeries.ofPowerSeries ℤ 𝕂 Q)).coeff ((1 : ℤ) : ℚ) ≠ 0 := by
      rw [phi_one_coeff, PowerSeries.coeff_coe, if_neg (by norm_num)]
      simpa using h1
    have := HahnSeries.orderTop_le_of_coeff_ne_zero hc
    simpa using this
  · by_cases hr : q ∈ Set.range (divHom 1)
    · obtain ⟨n, rfl⟩ := hr
      have e : divHom 1 n = (n : ℚ) := by rw [divHom_apply, Nat.cast_one, div_one]
      rw [e] at hq ⊢
      rw [phi_one_coeff, PowerSeries.coeff_coe]
      have hn : n ≤ 0 := by
        have : (n : ℚ) < 1 := hq
        exact_mod_cast (Int.lt_add_one_iff.1 (by exact_mod_cast this))
      split_ifs with hneg
      · rfl
      · have : n = 0 := le_antisymm hn (not_lt.1 hneg)
        subst this
        simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    · exact HahnSeries.embDomain_of_notMem_range hr

theorem orderTop_pow' {F : Type*} [Field F] (x : HahnSeries ℚ F) (n : ℕ) :
    (x ^ n).orderTop = n • x.orderTop := by
  induction n with
  | zero => rw [pow_zero, HahnSeries.orderTop_one, zero_smul]
  | succ n ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

/-- the `t`-order at the point `ξ` is the `D`-adic order -/
theorem orderTop_JD {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {a : Idx m₁ m₂ m₃} {ξ : 𝕂}
    (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
    (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) {r r' : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {n : ℕ}
    (h : r = D ^ n * r') (hr' : ¬ D ∣ r') : (JD m₁ m₂ m₃ a ξ r).orderTop = (n : ℚ) := by
  have h0 : ∀ r, PowerSeries.constantCoeff (jxi m₁ m₂ m₃ a ξ r) = evxi m₁ m₂ m₃ a ξ r := fun r =>
    congrArg (fun φ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* 𝕂 => φ r) (constantCoeff_jxi a ξ)
  have hD1 : (JD m₁ m₂ m₃ a ξ D).orderTop = (1 : ℚ) :=
    orderTop_phi_ps_one (by rw [h0]; exact hDξ) (by rw [coeff_one_jxi]; exact hDa)
  have hr0 : (JD m₁ m₂ m₃ a ξ r').orderTop = 0 := orderTop_phi_ps (by rw [h0]; exact hξ r' hr')
  rw [h, map_mul, map_pow, HahnSeries.orderTop_mul, orderTop_pow', hD1, hr0, add_zero,
    ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]

theorem JD_C (a : Idx m₁ m₂ m₃) (ξ : 𝕂) (c : ℂ) :
    JD m₁ m₂ m₃ a ξ (C c) = HahnSeries.C (algebraMap ℂ 𝕂 c) := by
  simp [JD, jxi, phi, HahnSeries.ofPowerSeries_C]

theorem JD_X_none (a : Idx m₁ m₂ m₃) (ξ : 𝕂) :
    JD m₁ m₂ m₃ a ξ (X none) = HahnSeries.C (zBar m₁ m₂ m₃) := by
  simp [JD, jxi, phi, HahnSeries.ofPowerSeries_C]

theorem JD_X_ne {a c : Idx m₁ m₂ m₃} (ξ : 𝕂) (hc : c ≠ a) :
    JD m₁ m₂ m₃ a ξ (X (some c)) = HahnSeries.C (xBar c) := by
  simp [JD, jxi, phi, HahnSeries.ofPowerSeries_C, hc]

theorem JD_X_a (a : Idx m₁ m₂ m₃) (ξ : 𝕂) :
    JD m₁ m₂ m₃ a ξ (X (some a)) = HahnSeries.C ξ + HahnSeries.single 1 1 := by
  have hj : jxi m₁ m₂ m₃ a ξ (X (some a)) = PowerSeries.C ξ + PowerSeries.X := by simp [jxi]
  rw [JD, RingHom.comp_apply, RingHom.comp_apply, hj, map_add, map_add, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X, phi, HahnSeries.embDomainRingHom_C, HahnSeries.embDomainRingHom_apply,
    HahnSeries.embDomain_single]
  congr 1
  rw [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk, divHom_apply]; simp

theorem Dx_zBar' {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) (b : Idx m₁ m₂ m₃) :
    Dx b (zBar m₁ m₂ m₃) = 0 := by
  have h := Dx_pb hDx b (X none)
  rw [pderiv_X, Pi.single_apply, if_neg (Option.some_ne_none b).symm, map_zero] at h
  exact h

/-- `θ_b = D·∂_b` on `K̄` -/
def thD (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂)
    (b : Idx m₁ m₂ m₃) : Derivation ℂ 𝕂 𝕂 := pb D • Dx b

theorem thD_apply (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂)
    (b : Idx m₁ m₂ m₃) (y : 𝕂) : thD D Dx b y = pb D * Dx b y := rfl

/-- `D² ∂_u (∂_w f / f) = θ_u(θ_w f / f) − ∂_u D · θ_w f / f` -/
theorem pole_identity {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (u w : Idx m₁ m₂ m₃) (f : 𝕂) :
    pb D ^ 2 * Dx u (Dx w f / f) =
      thD D Dx u (thD D Dx w f / f) - pb (pderiv (some u) D) * (thD D Dx w f / f) := by
  rw [thD_apply, thD_apply, mul_div_assoc, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Dx_pb hDx]
  ring

/-- `φ_b = ι(D) t⁻¹ ([b = a] − ∂_b ξ)` -/
def phiB (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (a : Idx m₁ m₂ m₃) (ξ : 𝕂) (b : Idx m₁ m₂ m₃) : HahnSeries ℚ 𝕂 :=
  (JD m₁ m₂ m₃ a ξ D * (HahnSeries.single (1 : ℚ) (1 : 𝕂))⁻¹) *
    HahnSeries.C ((if b = a then 1 else 0) - Dx b ξ)

/-- `Θ_b = ι(D)·∂_b^{coef} + φ_b·t d/dt` -/
def ThB (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (a : Idx m₁ m₂ m₃) (ξ : 𝕂) (b : Idx m₁ m₂ m₃) : Derivation ℂ (HahnSeries ℚ 𝕂) (HahnSeries ℚ 𝕂) :=
  JD m₁ m₂ m₃ a ξ D • dmapDer (Dx b) + phiB Dx D a ξ b • thetaTDer

theorem ThB_apply (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (a : Idx m₁ m₂ m₃) (ξ : 𝕂) (b : Idx m₁ m₂ m₃) (y : HahnSeries ℚ 𝕂) :
    ThB Dx D a ξ b y = JD m₁ m₂ m₃ a ξ D * dmap (Dx b) y + phiB Dx D a ξ b * thetaT y := rfl

theorem single_one_ne : (HahnSeries.single (1 : ℚ) (1 : 𝕂)) ≠ 0 := by
  simp

/-- `Θ_b` on the generators -/
theorem ThB_X {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃) (ξ : 𝕂) (b : Idx m₁ m₂ m₃)
    (i : ZX m₁ m₂ m₃) :
    ThB Dx D a ξ b (JD m₁ m₂ m₃ a ξ (X i)) = JD m₁ m₂ m₃ a ξ (D * pderiv (some b) (X i)) := by
  rw [ThB_apply, map_mul]
  cases i with
  | none =>
    rw [JD_X_none, dmap_C, Dx_zBar' hDx, thetaT_C, pderiv_X, Pi.single_apply,
      if_neg (Option.some_ne_none b).symm, map_zero, map_zero, mul_zero, mul_zero, add_zero]
  | some c =>
    by_cases hc : c = a
    · subst hc
      rw [JD_X_a, dmap_add, dmap_C, dmap_single, Derivation.map_one_eq_zero, HahnSeries.single_eq_zero,
        add_zero, thetaT_add, thetaT_C, thetaT_single_one, zero_add]
      have ht := single_one_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
      have e1 : phiB Dx D c ξ b * HahnSeries.single 1 1 =
          JD m₁ m₂ m₃ c ξ D * HahnSeries.C ((if b = c then 1 else 0) - Dx b ξ) := by
        rw [phiB]; field_simp
      have e2 : JD m₁ m₂ m₃ c ξ (pderiv (some b) (X (some c))) =
          HahnSeries.C (if b = c then (1 : 𝕂) else 0) := by
        rw [pderiv_X, Pi.single_apply]
        by_cases hb : b = c
        · subst hb; simp
        · rw [if_neg (fun h => hb (Option.some_injective _ h).symm), if_neg hb]; simp
      rw [e1, e2, ← mul_add, ← map_add, add_sub_cancel]
    · have hx : Dx b (xBar c) = pb (pderiv (some b) (X (some c))) := Dx_pb hDx b (X (some c))
      rw [JD_X_ne ξ hc, dmap_C, thetaT_C, mul_zero, add_zero, hx, pderiv_X, Pi.single_apply]
      by_cases hb : c = b
      · subst hb; simp
      · rw [if_neg (fun h => hb (Option.some_injective _ h))]; simp

/-- `Θ_b` commutes with the map on polynomials -/
theorem ThB_JD {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃) (ξ : 𝕂) (b : Idx m₁ m₂ m₃)
    (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ThB Dx D a ξ b (JD m₁ m₂ m₃ a ξ r) = JD m₁ m₂ m₃ a ξ (D * pderiv (some b) r) := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    rw [JD_C, pderiv_C, mul_zero, map_zero]
    exact Derivation.map_algebraMap _ c
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, mul_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, ThB_X hDx, smul_eq_mul, smul_eq_mul, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    simp only [map_mul, map_add, mul_add]
    ring

/-- **B4.9, first piece**: `v(D² ∂_u ∂_w log f) ≤ 1` for every extension `v` of the `D`-adic order -/
theorem pole_order_le_two_of (Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂) (hDx : PdExt Dx)
    {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hD : Irreducible D) (a : Idx m₁ m₂ m₃) (ξ : 𝕂)
    (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
    (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) (v : Valuation 𝕂 Γq) (hv : IsPadicExt D v)
    {f : 𝕂} (hf : f ≠ 0) (u w : Idx m₁ m₂ m₃) :
    v (polyBar D ^ 2 * Dx u (Dx w f / f)) ≤ 1 := by
  classical
  have hdec : ∀ r : MvPolynomial (ZX m₁ m₂ m₃) ℂ, r ≠ 0 →
      ∃ (n : ℕ) (r' : MvPolynomial (ZX m₁ m₂ m₃) ℂ), r = D ^ n * r' ∧ ¬ D ∣ r' := fun r hr => by
    obtain ⟨c, hc, hnd⟩ := (FiniteMultiplicity.of_not_isUnit hD.not_isUnit hr).exists_eq_pow_mul_and_not_dvd
    exact ⟨_, c, hc, hnd⟩
  have hord : ∀ (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : ℕ) (r' : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      r = D ^ n * r' → ¬ D ∣ r' →
      (JD m₁ m₂ m₃ a ξ r).orderTop = (n : ℚ) := fun r n r' h h' => orderTop_JD hDξ hDa hξ h h'
  have hJne : ∀ r : MvPolynomial (ZX m₁ m₂ m₃) ℂ, r ≠ 0 → JD m₁ m₂ m₃ a ξ r ≠ 0 := by
    intro r hr h0
    obtain ⟨n, r', h1, h2⟩ := hdec r hr
    have := hord r n r' h1 h2
    rw [h0, HahnSeries.orderTop_zero] at this
    exact WithTop.top_ne_coe this
  set jL := (HahnSeries.ofPowerSeries ℤ 𝕂).comp (jxi m₁ m₂ m₃ a ξ)
  have hinj : Function.Injective jL := (injective_iff_map_eq_zero _).2 fun r hr => by
    by_contra h
    apply hJne r h
    show phi 𝕂 1 one_pos (jL r) = 0
    rw [hr, map_zero]
  obtain ⟨ι, hι⟩ := exists_embedding (L := 𝕂) 1 one_pos
    (IsFractionRing.lift (K := Kzx m₁ m₂ m₃) hinj)
  have hιp : ∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r := fun r => by
    show ι (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ)
      (Kzx m₁ m₂ m₃) r)) = _
    rw [hι, IsFractionRing.lift_algebraMap]; rfl
  -- the intertwining
  have hint : ∀ b (y : 𝕂), ThB Dx D a ξ b (ι y) = ι (thD D Dx b y) := by
    intro b
    refine Transfer.intertwine (K := Kzx m₁ m₂ m₃) (R := ℂ) ι (thD D Dx b) (ThB Dx D a ξ b)
      fun c => ?_
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
    have hb0 : pb q ≠ 0 := (map_ne_zero_iff _ pb_injective).2 (nonZeroDivisors.ne_zero hq)
    rw [map_div₀]
    change ThB Dx D a ξ b (ι (pb p / pb q)) = ι (thD D Dx b (pb p / pb q))
    have hthp : ∀ r, thD D Dx b (pb r) = pb (D * pderiv (some b) r) := fun r => by
      rw [thD_apply, Dx_pb hDx, map_mul]
    rw [der_div _ _ hb0, map_div₀ ι, der_div _ _ ((map_ne_zero ι).2 hb0), hthp, hthp]
    simp only [map_div₀, map_sub, map_mul, map_pow, hιp, ThB_JD hDx]
  have hconj : ∀ b (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂) y, σ (thD D Dx b y) = thD D Dx b (σ y) := by
    intro b σ y
    rw [thD_apply, thD_apply, map_mul, Dx_conj hDx]
    congr 1
    exact σ.commutes _
  -- positivity in Hahn series
  have hD1 : (JD m₁ m₂ m₃ a ξ D).orderTop = (1 : ℚ) := by
    have := hord D 1 1 (by rw [pow_one, mul_one]) (fun h => hD.not_isUnit (isUnit_of_dvd_one h))
    simpa using this
  have hphi : ∀ b, Pos (phiB Dx D a ξ b) := by
    intro b
    refine pos_mul ?_ (pos_C _)
    have ht : (HahnSeries.single (1 : ℚ) (1 : 𝕂)).orderTop = (1 : ℚ) :=
      HahnSeries.orderTop_single one_ne_zero
    have hti := orderTop_inv (single_one_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
    rw [ht] at hti
    unfold Pos
    rw [HahnSeries.orderTop_mul, hD1]
    calc (0 : WithTop ℚ) = ((1 : ℚ) : WithTop ℚ) + (HahnSeries.single (1 : ℚ) (1 : 𝕂))⁻¹.orderTop :=
          hti.symm
      _ ≤ _ := le_rfl
  have hJDpos : ∀ r, Pos (JD m₁ m₂ m₃ a ξ r) := fun r => pos_phi_ps _
  have hΘpos : ∀ b p, Pos p → Pos (ThB Dx D a ξ b p) := fun b p hp => by
    rw [ThB_apply]
    exact pos_add (pos_mul (hJDpos D) (dmap_mem_pos _ hp)) (pos_mul (hphi b) (thetaT_mem_pos hp))
  have hΘlog : ∀ b (g : HahnSeries ℚ 𝕂), g ≠ 0 → Pos (ThB Dx D a ξ b g / g) := fun b g hg => by
    rw [ThB_apply, add_div, mul_div_assoc, mul_div_assoc]
    exact pos_add (pos_mul (hJDpos D) (logDer_mem_pos _ hg)) (pos_mul (hphi b) (logT_mem_pos hg))
  -- the test on conjugates
  refine Transfer.le_one_of_conj (K := Kzx m₁ m₂ m₃) ι (posRing 𝕂) v ?_ _ fun σ => ?_
  · intro c hc
    obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
    have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
    by_cases hP0 : P = 0
    · rw [hP0, map_zero, zero_div, map_zero, map_zero]; exact zero_le
    obtain ⟨n, P', hPP, hP'⟩ := hdec P hP0
    obtain ⟨m, Q', hQQ, hQ'⟩ := hdec Q hQ0
    have hP'0 : P' ≠ 0 := by rintro rfl; exact hP0 (by rw [hPP, mul_zero])
    have hQ'0 : Q' ≠ 0 := by rintro rfl; exact hQ0 (by rw [hQQ, mul_zero])
    rw [map_div₀] at hc ⊢
    change ι (pb P / pb Q) ∈ posRing 𝕂 at hc
    change v (pb P / pb Q) ≤ 1
    rw [map_div₀, hιp, hιp, mem_posRing] at hc
    have hJQ := hJne Q hQ0
    have hmn : m ≤ n := by
      have h1 : JD m₁ m₂ m₃ a ξ P = (JD m₁ m₂ m₃ a ξ P / JD m₁ m₂ m₃ a ξ Q) * JD m₁ m₂ m₃ a ξ Q :=
        (div_mul_cancel₀ _ hJQ).symm
      have h2 := congrArg HahnSeries.orderTop h1
      rw [HahnSeries.orderTop_mul, hord P n P' hPP hP', hord Q m Q' hQQ hQ'] at h2
      have h3 : ((m : ℚ) : WithTop ℚ) ≤ ((n : ℚ) : WithTop ℚ) := by
        rw [h2]; exact le_add_of_nonneg_left hc
      exact_mod_cast WithTop.coe_le_coe.1 h3
    have e1 : v (polyBar (D ^ n * P')) = expNeg n := hv P' n hP'0 hP'
    have e2 : v (polyBar (D ^ m * Q')) = expNeg m := hv Q' m hQ'0 hQ'
    rw [← hPP] at e1
    rw [← hQQ] at e2
    rw [map_div₀, pb_eq, pb_eq, e1, e2, div_le_one₀ (by simp [expNeg]), expNeg, expNeg,
      WithZero.coe_le_coe, Multiplicative.ofAdd_le, neg_le_neg_iff]
    exact_mod_cast hmn
  · have hg : ι (σ f) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero σ).2 hf)
    have hσy : σ (polyBar D ^ 2 * Dx u (Dx w f / f)) =
        polyBar D ^ 2 * Dx u (Dx w (σ f) / σ f) := by
      rw [map_mul, map_pow, ← Dx_conj hDx, map_div₀, ← Dx_conj hDx]
      congr 2
      exact σ.commutes _
    rw [mem_posRing, hσy, ← pb_eq, pole_identity hDx, map_sub, map_mul, hιp, sub_eq_add_neg]
    have e : ι (thD D Dx w (σ f) / σ f) = ThB Dx D a ξ w (ι (σ f)) / ι (σ f) := by
      rw [map_div₀ ι, hint]
    have e' : ι (thD D Dx u (thD D Dx w (σ f) / σ f)) =
        ThB Dx D a ξ u (ThB Dx D a ξ w (ι (σ f)) / ι (σ f)) := by
      rw [← hint, e]
    rw [e', e]
    exact pos_add (hΘpos u _ (hΘlog w _ hg)) (pos_neg (pos_mul (hJDpos _) (hΘlog w _ hg)))

end S45

end Circle
