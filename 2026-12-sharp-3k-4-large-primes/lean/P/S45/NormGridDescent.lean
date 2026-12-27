import P.S45.NormGridPolar
import P.S3.OrbitTransport

/-!
# S45/NormGridDescent — the rotation `T ↦ ζ^n T` on `ℂ(T)` and its fixed field

* `σR n : ℂ(T) → ℂ(T)`, `f(T) ↦ f(ζ^n T)`; `σR a ∘ σR b = σR (a+b)`, `σR Q = id`;
* `toKT ∘ σR n = σn n ∘ toKT` (`σn` on `ℂ(T,x)`);
* **fixed field**: `σR 1 r = r` ⇒ `r = n(T^Q)/d(T^Q)` (norm of the denominator, as `fixed_mem_range`).
-/

open MvPolynomial Circle S3 S3.O15
open CirclePlan.Poly.CyclicNorm (rot_rot rot_one rot_prod expand_contract_of_rot_eq)

local notation "crot" => CirclePlan.Poly.CyclicNorm.rot

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

section Rot

variable (Q : ℕ) [NeZero Q]

theorem zeta_ne_zero'' : zeta Q ≠ 0 := Complex.exp_ne_zero _

/-- `f ↦ f(ζ^n T)` on `ℂ[T]` -/
def rotH (n : ℕ) : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.compRingHom (Polynomial.C (zeta Q ^ n) * Polynomial.X)

theorem rotH_apply (n : ℕ) (f : Polynomial ℂ) : rotH Q n f = crot (zeta Q ^ n) f := rfl

theorem rotH_injective (n : ℕ) : Function.Injective (rotH Q n) := by
  intro f g h
  have hz : zeta Q ^ n ≠ 0 := pow_ne_zero _ (zeta_ne_zero'' Q)
  have := congrArg (crot (zeta Q ^ n)⁻¹) h
  rw [rotH_apply, rotH_apply, rot_rot, rot_rot, mul_inv_cancel₀ hz, rot_one, rot_one] at this
  exact this

theorem alg_rotH_injective (n : ℕ) :
    Function.Injective ((algebraMap (Polynomial ℂ) RF).comp (rotH Q n)) :=
  (IsFractionRing.injective (Polynomial ℂ) RF).comp (rotH_injective Q n)

/-- `σR n : f(T) ↦ f(ζ^n T)` on `ℂ(T)` -/
def σR (n : ℕ) : RF →+* RF := IsFractionRing.lift (alg_rotH_injective Q n)

theorem σR_alg (n : ℕ) (f : Polynomial ℂ) :
    σR Q n (algebraMap (Polynomial ℂ) RF f) = algebraMap (Polynomial ℂ) RF (crot (zeta Q ^ n) f) :=
  IsFractionRing.lift_algebraMap _ _

theorem σR_C (n : ℕ) (z : ℂ) : σR Q n (RatFunc.C z) = RatFunc.C z := by
  rw [← RatFunc.algebraMap_C, σR_alg]; simp [CirclePlan.Poly.CyclicNorm.rot]

theorem σR_X (n : ℕ) : σR Q n (RatFunc.X) = RatFunc.C (zeta Q ^ n) * RatFunc.X := by
  rw [← RatFunc.algebraMap_X, σR_alg]; simp [CirclePlan.Poly.CyclicNorm.rot, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

theorem σR_comp (a b : ℕ) (r : RF) : σR Q a (σR Q b r) = σR Q (a + b) r := by
  have : (σR Q a).comp (σR Q b) = σR Q (a + b) :=
    IsFractionRing.ringHom_ext (A := Polynomial ℂ) fun f => by
      simp only [RingHom.comp_apply, σR_alg, rot_rot, ← pow_add, add_comm b a]
  exact congrArg (fun F : RF →+* RF => F r) this

theorem σR_Q (r : RF) : σR Q Q r = r := by
  have : σR Q Q = RingHom.id RF :=
    IsFractionRing.ringHom_ext (A := Polynomial ℂ) fun f => by
      simp only [σR_alg, zeta_pow_self, rot_one, RingHom.id_apply]
  rw [this]; rfl

theorem σR_zero (r : RF) : σR Q 0 r = r := by
  have : σR Q 0 = RingHom.id RF :=
    IsFractionRing.ringHom_ext (A := Polynomial ℂ) fun f => by
      simp only [σR_alg, pow_zero, rot_one, RingHom.id_apply]
  rw [this]; rfl

theorem σR_zpow_X (n : ℕ) (e : ℤ) :
    σR Q n ((RatFunc.X : RF) ^ e) = RatFunc.C (zeta Q ^ n) ^ e * RatFunc.X ^ e := by
  rw [map_zpow₀, σR_X, mul_zpow]

/-- `toKT ∘ σR n = σn n ∘ toKT` -/
theorem toKT_σR (n : ℕ) (r : RF) :
    toKT (σR Q n r) = Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n (toKT r) := by
  have : (toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom.comp (σR Q n) =
      (Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n).comp (toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom :=
    IsFractionRing.ringHom_ext (A := Polynomial ℂ) fun f => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σR_alg, toKT_algebraMap]
      rw [CirclePlan.Poly.CyclicNorm.rot, Polynomial.aeval_comp]
      have hc : (Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n).comp (algebraMap ℂ (Trio.KT m₁ m₂ m₃)) =
          algebraMap ℂ (Trio.KT m₁ m₂ m₃) := RingHom.ext fun z => Orb.σn_const Q n z
      rw [Polynomial.aeval_def Trio.varT f, Polynomial.hom_eval₂, hc, Orb.σn_varT, Polynomial.aeval_def]
      simp [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  exact congrArg (fun F : RF →+* Trio.KT m₁ m₂ m₃ => F r) this

/-- **the fixed field of `σR 1`** -/
theorem fixed_RF {r : RF} (hfix0 : σR Q 1 r = r) :
    ∃ n d : Polynomial ℂ, d ≠ 0 ∧
      r = algebraMap _ RF (Polynomial.expand ℂ Q n) / algebraMap _ RF (Polynomial.expand ℂ Q d) := by
  have hprim : IsPrimitiveRoot (zeta Q) Q := zeta_isPrimitiveRoot
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  set den := r.denom
  set num := r.num
  have hden0 : den ≠ 0 := r.denom_ne_zero
  have hrot0 : ∀ j, crot (zeta Q ^ j) den ≠ 0 := fun j h =>
    hden0 (rotH_injective Q j (by rw [rotH_apply, h, map_zero]))
  set Nd := ∏ j ∈ Finset.range Q, crot (zeta Q ^ j) den
  obtain ⟨k, hk⟩ : ∃ k, Q = k + 1 := ⟨Q - 1, by omega⟩
  set d'' := ∏ j ∈ Finset.range k, crot (zeta Q ^ (j + 1)) den
  have hNd : Nd = d'' * den := by
    simp only [Nd, d'', hk, Finset.prod_range_succ', pow_zero, rot_one]
  have hNd0 : Nd ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hrot0 j
  have halg : ∀ p : Polynomial ℂ, p ≠ 0 → algebraMap (Polynomial ℂ) RF p ≠ 0 := fun p hp =>
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) RF)).2 hp
  have hr : r = algebraMap _ RF num / algebraMap _ RF den := (RatFunc.num_div_denom r).symm
  have hmul : r * algebraMap _ RF Nd = algebraMap _ RF (num * d'') := by
    rw [hNd, map_mul, map_mul, hr]
    field_simp [halg den hden0]
  have hfixN : crot (zeta Q) Nd = Nd := by
    simp only [Nd, rot_prod, rot_rot, ← pow_succ]
    exact Orb.prod_shift Q (fun j => crot (zeta Q ^ j) den) (by simp only [zeta_pow_self, pow_zero])
  have hfix : crot (zeta Q) (num * d'') = num * d'' := by
    have h1 := congrArg (σR Q 1) hmul
    rw [map_mul, hfix0, σR_alg, σR_alg, pow_one, hfixN, hmul] at h1
    exact ((IsFractionRing.injective (Polynomial ℂ) RF) h1).symm
  refine ⟨Polynomial.contract Q (num * d''), Polynomial.contract Q Nd, fun h => hNd0 ?_, ?_⟩
  · rw [← expand_contract_of_rot_eq hprim hQ hfixN, h, map_zero]
  · rw [expand_contract_of_rot_eq hprim hQ hfix, expand_contract_of_rot_eq hprim hQ hfixN, ← hmul]
    field_simp [halg Nd hNd0]

end Rot

/-! ### the rotation on `ℂ(T)[x]` -/

section RotX

variable (Q : ℕ) [NeZero Q]

local notation "RX" => MvPolynomial (Idx m₁ m₂ m₃) RF
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- `σR n` on the coefficients of `ℂ(T)[x]` -/
def σX (n : ℕ) : RX →+* RX := MvPolynomial.map (σR Q n)

theorem ρ₀_σX (n : ℕ) (F : RX) : ρ₀ (σX Q n F) = Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n (ρ₀ F) := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [σX, MvPolynomial.map_C, ρ₀_C, ρ₀_C, toKT_σR]
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]
  | mul_X F a hF =>
    have hx : ρ₀ (X a : RX) = Trio.varX a := by rw [ρ₀, coe_eval₂Hom, eval₂_X]
    rw [map_mul (σX Q n), show σX Q n (X a) = X a from MvPolynomial.map_X _ _, map_mul, map_mul, hF, hx,
      map_mul, Orb.σn_varX]

theorem σX_comp (a b : ℕ) (F : RX) : σX Q a (σX Q b F) = σX Q (a + b) F := by
  rw [σX, σX, σX, MvPolynomial.map_map]
  exact congrArg (fun f : RF →+* RF => MvPolynomial.map f F) (RingHom.ext fun r => σR_comp Q a b r)

theorem σX_Q (F : RX) : σX Q Q F = F := by
  rw [σX, show σR Q Q = RingHom.id RF from RingHom.ext fun r => σR_Q Q r, MvPolynomial.map_id]

theorem σX_zero (F : RX) : σX Q 0 F = F := by
  rw [σX, show σR Q 0 = RingHom.id RF from RingHom.ext fun r => σR_zero Q r, MvPolynomial.map_id]

/-- the average `Σ_{j<Q} σ^j(T^{−e} F)` -/
def avg (e : ℕ) (F : RX) : RX :=
  ∑ j ∈ Finset.range Q, σX Q j (MvPolynomial.C ((RatFunc.X : RF) ^ (-(e : ℤ))) * F)

theorem σX_avg (e : ℕ) (F : RX) : σX Q 1 (avg Q e F) = avg Q e F := by
  simp only [avg, map_sum, σX_comp]
  rw [← Orb.sum_shift Q (fun j => σX Q j (MvPolynomial.C ((RatFunc.X : RF) ^ (-(e : ℤ))) * F))
    (by simp only [σX_Q, σX_zero])]
  exact Finset.sum_congr rfl fun j _ => by rw [add_comm]

theorem coeff_avg_fixed (e : ℕ) (F : RX) (m : Idx m₁ m₂ m₃ →₀ ℕ) :
    σR Q 1 ((avg Q e F).coeff m) = (avg Q e F).coeff m := by
  have := congrArg (fun G : RX => G.coeff m) (σX_avg Q e F)
  simpa [σX, MvPolynomial.coeff_map] using this

theorem sum_roots (j : ℕ) (hj : j < Q) :
    ∑ e ∈ Finset.range Q, ((zeta Q ^ j)⁻¹) ^ e = if j = 0 then (Q : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp
  · have hprim : IsPrimitiveRoot (zeta Q) Q := zeta_isPrimitiveRoot
    have h1 : (zeta Q ^ j)⁻¹ ≠ 1 := by
      intro h
      have : zeta Q ^ j = 1 := by rw [← inv_inv (zeta Q ^ j), h, inv_one]
      exact h0 (Nat.eq_zero_of_dvd_of_lt (hprim.dvd_of_pow_eq_one j this) hj)
    rw [geom_sum_eq h1, inv_pow, ← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow, inv_one, sub_self,
      zero_div]

/-- **the decomposition** `F = Σ_{e<Q} (T^e/Q) avg_e F` -/
theorem sum_avg (F : RX) :
    ∑ e ∈ Finset.range Q, MvPolynomial.C ((RatFunc.X : RF) ^ (e : ℤ) / (Q : RF)) * avg Q e F = F := by
  simp only [avg, Finset.mul_sum, σX, map_mul, MvPolynomial.map_C, σR_zpow_X]
  rw [Finset.sum_comm]
  have hX : (RatFunc.X : RF) ≠ 0 := RatFunc.X_ne_zero
  have hQ : (Q : RF) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  have key : ∀ j ∈ Finset.range Q, ∑ e ∈ Finset.range Q,
      MvPolynomial.C ((RatFunc.X : RF) ^ (e : ℤ) / (Q : RF)) *
        (MvPolynomial.C (RatFunc.C (zeta Q ^ j) ^ (-(e : ℤ))) * MvPolynomial.C (RatFunc.X ^ (-(e : ℤ))) *
          MvPolynomial.map (σR Q j) F) =
      MvPolynomial.C (RatFunc.C (if j = 0 then (Q : ℂ) else 0) / (Q : RF)) * MvPolynomial.map (σR Q j) F := by
    intro j hj
    rw [← sum_roots Q j (Finset.mem_range.1 hj), map_sum, Finset.sum_div, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    have h1 : RatFunc.C (zeta Q ^ j) ^ (-(e : ℤ)) = (RatFunc.C ((zeta Q ^ j)⁻¹ ^ e) : RF) := by
      rw [zpow_neg, zpow_natCast, ← map_pow, ← map_inv₀, inv_pow]
    rw [h1, zpow_neg, zpow_natCast]
    field_simp
  rw [Finset.sum_congr rfl key, Finset.sum_eq_single 0]
  · rw [show σR Q 0 = RingHom.id RF from RingHom.ext fun r => σR_zero Q r, MvPolynomial.map_id]
    simp only [ite_true, map_natCast]
    rw [div_self hQ, map_one, one_mul]
  · intro j _ hj
    simp only [hj, ite_false, map_zero, zero_div, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne Q))) h

/-! ### clearing `T^Q`-denominators -/

theorem substX_aeval (P : Polynomial ℂ) :
    substX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (Polynomial.aeval (MvPolynomial.X none) P) =
      MvPolynomial.C (algebraMap _ RF (Polynomial.expand ℂ Q P)) := by
  rw [← Polynomial.aeval_algHom_apply, substX, aeval_X]
  simp only [Option.elim]
  rw [show (MvPolynomial.C (RatFunc.X ^ Q) : RX) = algebraMap RF RX (RatFunc.X ^ Q) from rfl,
    Polynomial.aeval_algebraMap_apply, ← RatFunc.algebraMap_X, ← map_pow, Polynomial.aeval_algebraMap_apply,
    Polynomial.expand_eq_comp_X_pow, Polynomial.comp_eq_aeval]
  rfl

end RotX

section Good

variable (Q : ℕ) [NeZero Q]

local notation "RX" => MvPolynomial (Idx m₁ m₂ m₃) RF
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- `F` has a multiple by some `D(T^Q) ≠ 0` which is a substituted polynomial `Y(T^Q, x)` -/
def GoodX (F : RX) : Prop :=
  ∃ D : Polynomial ℂ, D ≠ 0 ∧ ∃ Y : Rx,
    MvPolynomial.C (algebraMap _ RF (Polynomial.expand ℂ Q D)) * F = substX Q Y

theorem alg_expand_ne {D : Polynomial ℂ} (hD : D ≠ 0) : algebraMap _ RF (Polynomial.expand ℂ Q D) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) RF)).2
    ((Polynomial.expand_ne_zero (Nat.pos_of_ne_zero (NeZero.ne Q))).2 hD)

theorem substX_rename_monomial (m : Idx m₁ m₂ m₃ →₀ ℕ) :
    substX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (rename some (monomial m (1 : ℂ))) = monomial m (1 : RF) := by
  rw [substX, aeval_rename, aeval_monomial, map_one, one_mul, MvPolynomial.monomial_eq, map_one, one_mul]
  rfl

theorem goodX_monomial (m : Idx m₁ m₂ m₃ →₀ ℕ) {r : RF} (hr : σR Q 1 r = r) :
    GoodX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (monomial m r) := by
  obtain ⟨n, d, hd, hrr⟩ := fixed_RF Q hr
  refine ⟨d, hd, rename some (monomial m (1 : ℂ)) * Polynomial.aeval (MvPolynomial.X none) n, ?_⟩
  rw [map_mul (substX Q), substX_aeval, substX_rename_monomial, hrr, MvPolynomial.C_mul_monomial,
    mul_comm (monomial m (1 : RF)) _, MvPolynomial.C_mul_monomial, mul_one,
    mul_div_cancel₀ _ (alg_expand_ne Q hd)]

theorem goodX_zero : GoodX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q 0 :=
  ⟨1, one_ne_zero, 0, by rw [mul_zero, map_zero]⟩

theorem goodX_add {F G : RX} (hF : GoodX Q F) (hG : GoodX Q G) : GoodX Q (F + G) := by
  obtain ⟨D₁, h₁, Y₁, e₁⟩ := hF
  obtain ⟨D₂, h₂, Y₂, e₂⟩ := hG
  refine ⟨D₁ * D₂, mul_ne_zero h₁ h₂, Polynomial.aeval (MvPolynomial.X none) D₂ * Y₁ +
    Polynomial.aeval (MvPolynomial.X none) D₁ * Y₂, ?_⟩
  simp only [map_add, map_mul, substX_aeval]
  rw [← e₁, ← e₂]
  ring

theorem goodX_of_fixed (F : RX) (h : ∀ m, σR Q 1 (F.coeff m) = F.coeff m) : GoodX Q F := by
  rw [F.as_sum]
  exact Finset.sum_induction _ (GoodX Q) (fun _ _ => goodX_add Q) (goodX_zero Q)
    fun m _ => goodX_monomial Q m (h m)

theorem goodVec (V : Idx m₁ m₂ m₃ → RX) (h : ∀ a, GoodX Q (V a)) :
    ∃ D : Polynomial ℂ, D ≠ 0 ∧ ∃ Y : Idx m₁ m₂ m₃ → Rx,
      ∀ a, MvPolynomial.C (algebraMap _ RF (Polynomial.expand ℂ Q D)) * V a = substX Q (Y a) := by
  classical
  choose D hD Y hY using h
  refine ⟨∏ a, D a, Finset.prod_ne_zero_iff.2 fun a _ => hD a,
    fun a => Polynomial.aeval (MvPolynomial.X none) (∏ b ∈ Finset.univ.erase a, D b) * Y a, fun a => ?_⟩
  rw [map_mul, substX_aeval, ← hY a, ← Finset.mul_prod_erase _ D (Finset.mem_univ a), map_mul, map_mul,
    map_mul]
  ring

end Good

/-! ### descent with `ℂ(T)`-coefficients -/

section DescentRF

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

local notation "RX" => MvPolynomial (Idx m₁ m₂ m₃) RF
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "KTT" => Trio.KT m₁ m₂ m₃

/-- the field of a section in `ℂ(T)[x]` -/
def Wt (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃) : RX :=
  ∑ u ∈ T.digitsOfArc Q clO a, ιc T Q clO (c a u) * MvPolynomial.C ((RatFunc.X : RF) ^ u)

include hne in
theorem ρ₀_Wt (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃) :
    ρ₀ (Wt T Q c a) = T.fieldX Q clO c a := by
  rw [Wt, map_sum, Trio.fieldX]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, ρ₀_ιc T Q clO hne, ρ₀_C, toKT_zpow_X]

theorem σn_pow_mem {Rsp : SeparatedResponse m₁ m₂ m₃} {L dF k : ℕ}
    (hstab : ∀ w ∈ T.GammaSpan Rsp Q clO L dF k, (fun a => Orb.σn Q 1 (w a)) ∈ T.GammaSpan Rsp Q clO L dF k)
    (j : ℕ) : ∀ w ∈ T.GammaSpan Rsp Q clO L dF k, (fun a => Orb.σn Q j (w a)) ∈ T.GammaSpan Rsp Q clO L dF k := by
  induction j with
  | zero => intro w hw; simpa only [Orb.σn_zero] using hw
  | succ j ih =>
    intro w hw
    have := hstab _ (ih w hw)
    simpa only [Orb.σn_comp, add_comm 1 j] using this

include hne in
/-- **descent with `ℂ(T)`-coefficients**: at a `σ`-stable twisted span, the field of every section is
`Σ_{e<Q} φ_e(T) Y_e(T^Q, x)` with `φ_e ∈ ℂ(T)` and polynomial fields `Y_e ∈ posPlane` -/
theorem descent_RF {Rsp : SeparatedResponse m₁ m₂ m₃} {L dF k : ℕ}
    (hstab : ∀ w ∈ T.GammaSpan Rsp Q clO L dF k, (fun a => Orb.σn Q 1 (w a)) ∈ T.GammaSpan Rsp Q clO L dF k)
    {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc : c ∈ T.GammaSet Rsp Q clO L dF k) :
    ∃ (Yd : Fin Q → Idx m₁ m₂ m₃ → Rx) (φd : Fin Q → RF),
      (∀ e, (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Yd e a)) ∈ T.posPlane Rsp Q clO L dF k) ∧
      CombRel T Q Yd c φd := by
  classical
  have hgood : ∀ e : Fin Q, ∃ D : Polynomial ℂ, D ≠ 0 ∧ ∃ Y : Idx m₁ m₂ m₃ → Rx,
      ∀ a, MvPolynomial.C (algebraMap _ RF (Polynomial.expand ℂ Q D)) * avg Q e (Wt T Q c a) =
        substX Q (Y a) :=
    fun e => goodVec Q _ fun a => goodX_of_fixed Q _ (coeff_avg_fixed Q e _)
  choose D hD Y hY using hgood
  have hρavg : ∀ (e : ℕ) a, ρ₀ (avg Q e (Wt T Q c a)) =
      ∑ j ∈ Finset.range Q, Orb.σn Q j ((Trio.varT : KTT) ^ (-(e : ℤ)) * T.fieldX Q clO c a) := by
    intro e a
    rw [avg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ρ₀_σX, map_mul, ρ₀_C, toKT_zpow_X, ρ₀_Wt T Q hne]
  have hW : T.fieldX Q clO c ∈ T.GammaSpan Rsp Q clO L dF k := Submodule.subset_span ⟨c, hc, rfl⟩
  have hsubst : ∀ e a, algebraMap Rx KTT (substTQ Q (Y e a)) =
      toKT (algebraMap _ RF (Polynomial.expand ℂ Q (D e))) * ρ₀ (avg Q e (Wt T Q c a)) := by
    intro e a
    have h1 := congrArg (fun F : Rx →+* KTT => F (Y e a)) (ρ₀_substX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    rw [← IK.psiQ_algebraMap, ← h1, ← hY e a, map_mul, ρ₀_C]
  refine ⟨Y, fun e => RatFunc.X ^ ((e : ℕ) : ℤ) / ((Q : RF) * algebraMap _ RF (Polynomial.expand ℂ Q (D e))),
    fun e => ?_, fun a => ?_⟩
  · refine Submodule.subset_span ⟨Y e, rfl, ?_⟩
    have : (fun a => algebraMap Rx KTT (substTQ Q (Y e a))) =
        toKT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (algebraMap _ RF (Polynomial.expand ℂ Q (D e))) •
          ∑ j ∈ Finset.range Q, (fun a => Orb.σn Q j ((((Trio.varT : KTT) ^ (-((e : ℕ) : ℤ)) : KTT) •
            (T.fieldX Q clO c : Idx m₁ m₂ m₃ → KTT)) a)) := by
      funext a
      rw [hsubst, hρavg]
      simp [Finset.sum_apply]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => σn_pow_mem T Q hstab j _ ?_)
    exact Submodule.smul_mem _ _ hW
  · rw [← ρ₀_Wt T Q hne, ← sum_avg Q (Wt T Q c a), map_sum,
      ← Fin.sum_univ_eq_sum_range (fun e => ρ₀ (MvPolynomial.C ((RatFunc.X : RF) ^ (e : ℤ) / (Q : RF)) *
        avg Q e (Wt T Q c a))) Q]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsubst, map_mul, ρ₀_C, ← mul_assoc, ← map_mul]
    congr 2
    have := alg_expand_ne Q (hD e)
    have hQ : (Q : RF) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
    field_simp

end DescentRF

end NG

end S45

end Circle
