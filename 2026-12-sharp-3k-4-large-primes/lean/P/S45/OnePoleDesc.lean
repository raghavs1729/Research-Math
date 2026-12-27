import P.S45.PoleTU
import P.S3.PolarIIDesc

/-!
# S45/OnePoleDesc — the section's field over `ℂ(T,x)` as a `ℂ(T)`-combination of polynomial kernel fields

Source: w2-a6.tex `lem:w2-posfields` ("the generic fibre of `𝓕` is `P(z) ⊗ ℂ(T)`"), used in w2-a7.tex l.649–652
("it is polynomial in `p` with coefficients rational on `C_Q`").

`fieldX_descent`: if `det G ≠ 0` and the section's field `Y = fieldX c` is a kernel field (`KernelT`), there are a
nonzero `B ∈ ℂ[z]` and polynomial kernel fields `R_i(z,x)` (`i < Q`) with
`Y_a = Σ_{i<Q} Q⁻¹ T^{-i} R_{i,a}(T^Q, x) / B(T^Q)`.
Proof: `(Gᵀ)⁻¹` has entries in `ℂ[T]_{D}` (`pOfX_poly`), so `D(T)^e Y` is polynomial for `D = T det G(T)`
(`fieldX_den`); `D^e` divides `B(T^Q)` for `B = lc · ∏_{D^e(r)=0} (z − r^Q)` (`exists_expand_mul`); the averages
`Σ_j σ^j(T^i B(T^Q) Y)` are `σ`-fixed polynomials, hence `R_i(T^Q, x)` (`fixedPoly`), and
`Y = Q⁻¹ Σ_i T^{-i} Σ_j σ^j(T^i Y)` (`avg_expand`); the kernel equation passes to the averages.
-/

open MvPolynomial Finset
open scoped Matrix

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "KT" => Trio.KT m₁ m₂ m₃

/-- polynomials in `T` inside `ℂ(T,x)` -/
def evT : Polynomial ℂ →+* KT :=
  (algebraMap Rx KT).comp (Polynomial.aeval (X none : Rx)).toRingHom

theorem evT_eq (p : Polynomial ℂ) : (evT p : KT) = algebraMap Rx KT (Polynomial.aeval (X none : Rx) p) := rfl

theorem evT_X : (evT Polynomial.X : KT) = Trio.varT := by
  rw [evT_eq, Polynomial.aeval_X]; rfl

theorem evT_C (z : ℂ) : (evT (Polynomial.C z) : KT) = algebraMap ℂ KT z := by
  rw [evT_eq, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

theorem varT_ne : (Trio.varT : KT) ≠ 0 := S3.IK.varT_ne_zero

/-- a shift making all digits nonnegative -/
theorem exists_shift (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] :
    ∃ M : ℕ, ∀ a, ∀ u ∈ T.digitsOfArc Q clA a, 0 ≤ (M : ℤ) + u := by
  refine ⟨univ.sup fun a => (T.digitsOfArc Q clA a).sup fun u => u.natAbs, fun a u hu => ?_⟩
  have h1 : u.natAbs ≤ (T.digitsOfArc Q clA a).sup fun u => u.natAbs :=
    Finset.le_sup (f := fun u : ℤ => u.natAbs) hu
  have h2 : ((T.digitsOfArc Q clA a).sup fun u => u.natAbs) ≤
      univ.sup fun a => (T.digitsOfArc Q clA a).sup fun u => u.natAbs :=
    Finset.le_sup (f := fun a => (T.digitsOfArc Q clA a).sup fun u : ℤ => u.natAbs) (mem_univ a)
  have h3 : -((u.natAbs : ℕ) : ℤ) ≤ u := by rw [Int.natCast_natAbs]; exact neg_abs_le u
  have h4 : ((u.natAbs : ℕ) : ℤ) ≤ ((univ.sup fun a => (T.digitsOfArc Q clA a).sup fun u => u.natAbs : ℕ) : ℤ) := by
    exact_mod_cast h1.trans h2
  linarith

/-- `T^M G(T)` with polynomial entries -/
def Gpoly (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (M : ℕ) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Polynomial ℂ) := fun a' a =>
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q clA a,
      Polynomial.C (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q clA (listOf a) u) *
        Polynomial.X ^ ((M : ℤ) + u).toNat
  else 0

theorem Gpoly_map (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] {M : ℕ}
    (hM : ∀ a, ∀ u ∈ T.digitsOfArc Q clA a, 0 ≤ (M : ℤ) + u) (a' a : Idx m₁ m₂ m₃) :
    evT (Gpoly T Q M a' a) = (Trio.varT : KT) ^ M * T.Gmat Q clA a' a := by
  unfold Gpoly Trio.Gmat
  split_ifs
  · rw [map_sum, Finset.mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [map_mul, map_pow, evT_C, evT_X, ← zpow_natCast (Trio.varT : KT) ((M : ℤ) + u).toNat,
      Int.toNat_of_nonneg (hM a u hu), zpow_add₀ varT_ne, zpow_natCast]
    ring
  · simp

/-- `D(T) p(T,x)` is polynomial, `D = det(T^M G(T))ᵀ` -/
theorem pOfX_poly (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hdet : (T.Gmat Q clA).det ≠ 0) :
    ∃ (D : Polynomial ℂ) (P : Idx m₁ m₂ m₃ → Rx), D ≠ 0 ∧
      ∀ b, evT D * T.pOfX Q clA b = algebraMap Rx KT (P b) := by
  classical
  obtain ⟨M, hM⟩ := exists_shift T Q
  set G' := Gpoly T Q M with hG'
  set A' : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) KT := (G'.transpose).map evT with hA'def
  have hA' : A' = ((Trio.varT : KT) ^ M) • (T.Gmat Q clA).transpose := by
    ext i j
    simp only [hA'def, Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact Gpoly_map T Q hM j i
  have hGp : (T.Gmat Q clA).transpose *ᵥ T.pOfX Q clA = Trio.varX := by
    rw [Trio.pOfX, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (by rwa [Matrix.det_transpose])), Matrix.one_mulVec]
  have hA'p : A' *ᵥ T.pOfX Q clA = ((Trio.varT : KT) ^ M) • Trio.varX := by
    rw [hA', Matrix.smul_mulVec, hGp]
  have hadj := congrArg (fun v => A'.adjugate *ᵥ v) hA'p
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hadj
  have hdetA : A'.det = evT (G'.transpose.det) := by
    rw [hA'def, RingHom.map_det]; rfl
  have hadjA : A'.adjugate = (G'.transpose.adjugate).map evT := by
    rw [hA'def]; exact (RingHom.map_adjugate evT _).symm
  refine ⟨G'.transpose.det, fun b => ∑ a, Polynomial.aeval (X none : Rx) ((G'.transpose).adjugate b a) *
    X none ^ M * X (some a), ?_, fun b => ?_⟩
  · intro h0
    have h1 : A'.det = 0 := by rw [hdetA, h0, map_zero]
    rw [hA', Matrix.det_smul, Matrix.det_transpose] at h1
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ varT_ne)) hdet h1
  · have hb : A'.det * T.pOfX Q clA b = (Trio.varT : KT) ^ M * (A'.adjugate *ᵥ Trio.varX) b := by
      have := congrFun hadj b
      simpa only [Pi.smul_apply, smul_eq_mul] using this
    rw [← hdetA, hb, hadjA]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_pow, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [evT_eq]
    show (algebraMap Rx KT (X none)) ^ M * (algebraMap Rx KT _ * algebraMap Rx KT (X (some a))) = _
    ring

/-- elements with a power of `evT Dt` as denominator -/
def Sden (Dt : Polynomial ℂ) : Subalgebra ℂ KT where
  carrier := {f | ∃ e : ℕ, ∃ P : Rx, evT Dt ^ e * f = algebraMap Rx KT P}
  mul_mem' := by
    rintro f g ⟨e₁, P₁, h₁⟩ ⟨e₂, P₂, h₂⟩
    exact ⟨e₁ + e₂, P₁ * P₂, by rw [map_mul, ← h₁, ← h₂]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro f g ⟨e₁, P₁, h₁⟩ ⟨e₂, P₂, h₂⟩
    refine ⟨e₁ + e₂, Polynomial.aeval (X none : Rx) Dt ^ e₂ * P₁ + Polynomial.aeval (X none : Rx) Dt ^ e₁ * P₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← evT_eq, ← h₁, ← h₂]; ring
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' z := ⟨0, MvPolynomial.C z, by
    rw [pow_zero, one_mul, IsScalarTower.algebraMap_apply ℂ Rx KT, MvPolynomial.algebraMap_eq]⟩

theorem mem_Sden_alg (Dt : Polynomial ℂ) (f : Rx) : algebraMap Rx KT f ∈ Sden Dt :=
  ⟨0, f, by rw [pow_zero, one_mul]⟩

/-- **the section's field has a polynomial denominator in `T`** -/
theorem fieldX_den (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hdet : (T.Gmat Q clA).det ≠ 0)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    ∃ (p : Polynomial ℂ) (V : Idx m₁ m₂ m₃ → Rx), p ≠ 0 ∧
      ∀ a, evT p * T.fieldX Q clA c a = algebraMap Rx KT (V a) := by
  classical
  obtain ⟨D, P, hD, hP⟩ := pOfX_poly T Q hdet
  obtain ⟨Dt, hDt⟩ : ∃ Dt : Polynomial ℂ, Dt = Polynomial.X * D := ⟨_, rfl⟩
  have hDt0 : Dt ≠ 0 := by rw [hDt]; exact mul_ne_zero Polynomial.X_ne_zero hD
  have hTinv : (Trio.varT : KT)⁻¹ ∈ Sden Dt :=
    ⟨1, Polynomial.aeval (X none : Rx) D, by
      rw [pow_one, hDt, map_mul, evT_X, ← evT_eq, mul_comm (Trio.varT : KT), mul_assoc,
        mul_inv_cancel₀ varT_ne, mul_one]⟩
  have hT : (Trio.varT : KT) ∈ Sden Dt := mem_Sden_alg Dt (X none)
  have hp : ∀ b, T.pOfX Q clA b ∈ Sden Dt := fun b =>
    ⟨1, X none * P b, by
      rw [pow_one, hDt, map_mul, evT_X, mul_assoc, hP b, map_mul]; rfl⟩
  have hzpow : ∀ u : ℤ, (Trio.varT : KT) ^ u ∈ Sden Dt := by
    intro u
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg u
    · rw [zpow_natCast]; exact pow_mem hT n
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hTinv n
  have haeval : ∀ q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, aeval (T.pOfX Q clA) q ∈ Sden Dt := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C z => rw [aeval_C]; exact (Sden Dt).algebraMap_mem z
    | add p q hp' hq' => rw [map_add]; exact add_mem hp' hq'
    | mul_X p b hp' => rw [map_mul, aeval_X]; exact mul_mem hp' (hp b)
  have hmem : ∀ a, T.fieldX Q clA c a ∈ Sden Dt := fun a =>
    sum_mem fun u _ => mul_mem (haeval _) (hzpow u)
  choose e V hV using hmem
  refine ⟨Dt ^ (∑ a, e a), fun a => Polynomial.aeval (X none : Rx) Dt ^ (∑ b, e b - e a) * V a,
    pow_ne_zero _ hDt0, fun a => ?_⟩
  have hle : e a ≤ ∑ b, e b := Finset.single_le_sum (fun b _ => Nat.zero_le (e b)) (mem_univ a)
  show evT (Dt ^ (∑ b, e b)) * _ = algebraMap Rx KT (Polynomial.aeval (X none : Rx) Dt ^ (∑ b, e b - e a) * V a)
  rw [map_mul (algebraMap Rx KT), map_pow (algebraMap Rx KT), ← evT_eq, ← hV a, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle, map_pow]

/-- **a polynomial divides a polynomial in `T^Q`** -/
theorem exists_expand_mul (p : Polynomial ℂ) (hp : p ≠ 0) (Q : ℕ) :
    ∃ B r : Polynomial ℂ, B ≠ 0 ∧ Polynomial.expand ℂ Q B = p * r := by
  classical
  have hroots : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hp' := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  set B0 := (p.roots.map fun r => Polynomial.X - Polynomial.C (r ^ Q)) |>.prod with hB0
  have hdvd : (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod ∣ Polynomial.expand ℂ Q B0 := by
    rw [hB0, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_dvd_prod_of_dvd _ _ fun r _ => ?_
    simp only [Function.comp_apply, map_sub, Polynomial.expand_X, Polynomial.expand_C]
    have := sub_dvd_pow_sub_pow (Polynomial.X : Polynomial ℂ) (Polynomial.C r) Q
    rwa [← Polynomial.C_pow] at this
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨Polynomial.C p.leadingCoeff * B0, r, ?_, ?_⟩
  · refine mul_ne_zero (Polynomial.C_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hp)) ?_
    rw [hB0]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨r', _, hr'⟩ := Multiset.mem_map.1 h
    exact Polynomial.X_sub_C_ne_zero _ hr'
  · rw [map_mul, Polynomial.expand_C, hr, ← mul_assoc, hp']

/-- `σ^j` fixes the polynomials in `T^Q` -/
theorem rotN_substTQ (Q : ℕ) [NeZero Q] (j : ℕ) (f : Rx) :
    S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j (substTQ Q f) = substTQ Q f := by
  have : (S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j).comp
      (aeval (R := ℂ) fun o : ZX m₁ m₂ m₃ => Option.elim o (X none ^ Q) (fun a => X (some a)) :
        Rx →ₐ[ℂ] Rx).toRingHom =
      (aeval (R := ℂ) fun o : ZX m₁ m₂ m₃ => Option.elim o (X none ^ Q) (fun a => X (some a)) :
        Rx →ₐ[ℂ] Rx).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
        MvPolynomial.algebraMap_eq, S3.Orb.rotN_C]
    · rcases o with _ | a
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Option.elim]
        rw [map_pow, S3.Orb.rotN_X_none, mul_pow, ← MvPolynomial.C_pow, ← pow_mul, mul_comm j Q, pow_mul,
          zeta_pow_self, one_pow, MvPolynomial.C_1, one_mul]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Option.elim,
          S3.Orb.rotN_X_some]
  exact congrArg (fun F : Rx →+* Rx => F f) this

theorem σn_psiQ_alg (Q : ℕ) [NeZero Q] (j : ℕ) (f : Rx) :
    S3.Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j (algebraMap Rx KT (substTQ Q f)) =
      algebraMap Rx KT (substTQ Q f) := by
  rw [S3.Orb.σn_alg, rotN_substTQ]

/-- `σ^j` fixes `ω(T^Q, x)` -/
theorem σn_omega (Q : ℕ) [NeZero Q] (T : Trio m₁ m₂ m₃) (j : ℕ) (v w : Idx m₁ m₂ m₃) :
    S3.Orb.σn Q j (contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX v w) =
      contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX v w := by
  have hz : S3.Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j ((Trio.varT : KT) ^ Q) = (Trio.varT : KT) ^ Q := by
    rw [map_pow, S3.Orb.σn_varT, mul_pow, ← map_pow, ← pow_mul, mul_comm j Q, pow_mul, zeta_pow_self, one_pow,
      map_one, one_mul]
  simp only [contract, map_sum, map_mul, S3.Orb.σn_varX, PInt.tauZ_map, hz]

/-- **descent of the section's field** -/
theorem fieldX_descent (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hdet : (T.Gmat Q clA).det ≠ 0)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hK : KernelT T Q (T.fieldX Q clA c)) :
    ∃ (B : Polynomial ℂ) (R : ℕ → Idx m₁ m₂ m₃ → Rx), B ≠ 0 ∧ (∀ i, PolyKernelField T (R i)) ∧
      ∀ a, T.fieldX Q clA c a = ∑ i ∈ range Q, (Q : KT)⁻¹ * Trio.varT ^ (-(i : ℤ)) *
        S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (R i a) /
          algebraMap Rx (Kzx m₁ m₂ m₃) (Polynomial.aeval (X none : Rx) B)) := by
  classical
  obtain ⟨p, V, hp, hV⟩ := fieldX_den T Q hdet c
  obtain ⟨B, r, hB, hBr⟩ := exists_expand_mul p hp Q
  set Bz : Rx := Polynomial.aeval (X none : Rx) B with hBz
  have hH : evT (Polynomial.expand ℂ Q B) = algebraMap Rx KT (substTQ Q Bz) := by
    rw [evT_eq, Polynomial.expand_aeval]
    congr 1
    rw [hBz, substTQ, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
  have hBz0 : Bz ≠ 0 := by
    intro h0
    apply hB
    apply Polynomial.toMvPolynomial_injective (R := ℂ) (none : ZX m₁ m₂ m₃)
    rw [map_zero]; exact h0
  have hH0 : algebraMap Rx KT (substTQ Q Bz) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Rx KT)).2 fun h =>
      hBz0 (S3.IK.substTQ_injective Q (by rw [h, S3.Orb.substTQ_zero]))
  set W : Idx m₁ m₂ m₃ → Rx := fun a => Polynomial.aeval (X none : Rx) r * V a with hWdef
  have hW : ∀ a, algebraMap Rx KT (substTQ Q Bz) * T.fieldX Q clA c a = algebraMap Rx KT (W a) := by
    intro a
    rw [← hH, hBr, map_mul, mul_comm (evT p), mul_assoc, hV a, hWdef, map_mul, ← evT_eq]
  have hfix : ∀ (i : ℕ) a, S3.Orb.rotN Q 1 (∑ j ∈ range Q, S3.Orb.rotN Q j (X none ^ i * W a)) =
      ∑ j ∈ range Q, S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j (X none ^ i * W a) := by
    intro i a
    rw [map_sum]
    simp only [S3.Orb.rotN_comp]
    rw [← S3.Orb.sum_shift Q (fun j => S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j (X none ^ i * W a))
      (by simp only [S3.Orb.rotN_Q, S3.Orb.rotN_zero])]
    exact sum_congr rfl fun j _ => by rw [add_comm]
  choose R hR using fun (i : ℕ) a => S3.Orb.fixedPoly Q (hfix i a)
  have hσ : ∀ (j i : ℕ) a, S3.Orb.σn Q j ((Trio.varT : KT) ^ i * T.fieldX Q clA c a) *
      algebraMap Rx KT (substTQ Q Bz) = algebraMap Rx KT (S3.Orb.rotN Q j (X none ^ i * W a)) := by
    intro j i a
    rw [← σn_psiQ_alg Q j Bz, ← map_mul, ← S3.Orb.σn_alg]
    congr 1
    rw [mul_assoc, mul_comm (T.fieldX Q clA c a), hW a]
    show (algebraMap Rx KT (X none)) ^ i * algebraMap Rx KT (W a) = _
    rw [← map_pow, ← map_mul]
  have hpsi : ∀ (i : ℕ) a, S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (R i a)) =
      ∑ j ∈ range Q, S3.Orb.σn Q j ((Trio.varT : KT) ^ i * T.fieldX Q clA c a) *
        algebraMap Rx KT (substTQ Q Bz) := by
    intro i a
    rw [S3.IK.psiQ_algebraMap, hR i a, map_sum]
    exact sum_congr rfl fun j _ => (hσ j i a).symm
  have hBpsi : S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) Bz) = algebraMap Rx KT (substTQ Q Bz) :=
    S3.IK.psiQ_algebraMap Q Bz
  refine ⟨B, R, hB, fun i => ?_, fun a => ?_⟩
  · -- the kernel equation
    show (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (R i a)) ∈ Hgen T
    rw [Hgen, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext w
    apply (S3.IK.psiQ Q).injective
    rw [Pi.zero_apply, map_zero, RingHom.map_mulVec]
    have hom : (omegaGen T).map (S3.IK.psiQ Q) = contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX := by
      ext v u
      simp only [Matrix.map_apply, omegaGen, contract, map_sum, map_mul, PInt.tauZ_map, S3.IK.psiQ_z,
        S3.IK.psiQ_x]
    have hvec : (fun a => S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (R i a))) =
        algebraMap Rx KT (substTQ Q Bz) •
          ∑ j ∈ range Q, fun a => S3.Orb.σn Q j ((Trio.varT : KT) ^ i * T.fieldX Q clA c a) := by
      funext a
      rw [hpsi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have hcomp : (Function.comp (S3.IK.psiQ Q) fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (R i a)) =
        fun a => S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (R i a)) := rfl
    rw [hcomp, hvec, hom, Matrix.mulVec_smul, Matrix.mulVec_sum]
    have hj : ∀ j, contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX *ᵥ
        (fun a => S3.Orb.σn Q j ((Trio.varT : KT) ^ i * T.fieldX Q clA c a)) = 0 := by
      intro j
      funext v
      have h1 := RingHom.map_mulVec (S3.Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j)
        (contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX) (fun a => (Trio.varT : KT) ^ i * T.fieldX Q clA c a) v
      have hmap : (contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX).map (S3.Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j) =
          contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX := by
        ext v' u'; exact σn_omega Q T j v' u'
      have h0 : (contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX *ᵥ
          fun a => (Trio.varT : KT) ^ i * T.fieldX Q clA c a) = 0 := by
        have : (fun a => (Trio.varT : KT) ^ i * T.fieldX Q clA c a) = (Trio.varT : KT) ^ i • T.fieldX Q clA c := rfl
        rw [this, Matrix.mulVec_smul]
        have hK' : contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX *ᵥ T.fieldX Q clA c = 0 := hK
        rw [hK', smul_zero]
      rw [h0, Pi.zero_apply, map_zero, hmap] at h1
      rw [Pi.zero_apply]
      exact h1.symm
    simp only [hj, Finset.sum_const_zero, smul_zero, Pi.zero_apply]
  · conv_lhs => rw [S3.Orb.avg_expand Q (T.fieldX Q clA c a)]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [map_div₀, hBpsi, eq_div_iff hH0, hpsi, Finset.sum_mul]

end Sep

end S45

end Circle
