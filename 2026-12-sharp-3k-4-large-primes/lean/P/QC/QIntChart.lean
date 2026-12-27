import P.QC.QIntDefs

/-!
# QC/QIntChart — (I5e) `ChartCompare`: the chart `polarSubE` at a place of `F` over a point of `𝒮`

At a place `w` of `F = Frac ℂ(P)[T,T⁻¹]` with `w(T) = 1`, `w(det G) < 1` there is `ξ ∈ 𝒮` with `w(T − ξ) < 1`.
The substitution `ψ` factors through the chart: `ψ = ρ_c ∘ polarSubE` with `ρ_c : ℂ[s,v,t] → F`
(`s ↦ T^Q − 1`, `t_l ↦ U_l/(T^Q − 1)`, `v ↦ x − U e + c e`), which is integral and reduces modulo the place to the
evaluation of `red0` at a point `pt_c` of `ℂ(P)`; for generic `c ∈ ℂ³` a given nonzero polynomial does not vanish
at `pt_c`, since `(P, c) ↦ pt_c` is an invertible complex linear map.
-/

open Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Circle.QInt.Chart

open QC2 QBun Circle.QC

/-! ## Laurent polynomials over a field -/

section Gen

open LaurentPolynomial

variable {K : Type*} [Field K]

theorem evL_C (ξ : Kˣ) (c : K) : evL ξ (C c : K[T;T⁻¹]) = c := by
  rw [evL, LaurentPolynomial.eval₂_C, RingHom.id_apply]

theorem evL_T1 (ξ : Kˣ) : evL ξ (T 1 : K[T;T⁻¹]) = ξ := by
  rw [evL, eval₂_T, zpow_one]

theorem evL_lin (ξ η : Kˣ) : evL ξ (T 1 - C (η : K) : K[T;T⁻¹]) = ξ - η := by
  rw [map_sub, evL_T1, evL_C]

theorem evL_piS (S : Finset Kˣ) {ξ : Kˣ} (h : ξ ∈ S) : evL ξ (piS S) = 0 := by
  rw [piS, map_prod]
  exact Finset.prod_eq_zero h (by rw [evL_lin, sub_self])

/-- `T^n − 1 = (T − ξ) q` with `q(ξ) = n ξ^{n-1}` -/
theorem geom (ξ : Kˣ) (n : ℕ) (h : (ξ : K) ^ n = 1) :
    ∃ q : K[T;T⁻¹], T (n : ℤ) - 1 = (T 1 - C (ξ : K)) * q ∧ evL ξ q = n * (ξ : K) ^ (n - 1) := by
  refine ⟨∑ i ∈ Finset.range n, T 1 ^ i * C (ξ : K) ^ (n - 1 - i), ?_, ?_⟩
  · rw [mul_comm, geom_sum₂_mul, T_pow, mul_one, ← map_pow, h, map_one]
  · have hi : ∀ i ∈ Finset.range n, evL ξ (T 1 ^ i * C (ξ : K) ^ (n - 1 - i)) = (ξ : K) ^ (n - 1) := by
      intro i hi
      rw [map_mul, map_pow, map_pow, evL_T1, evL_C, ← pow_add]
      congr 1
      have := Finset.mem_range.1 hi
      omega
    rw [map_sum, Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Gen

/-! ## the valuation on Laurent polynomials -/

/-- `ℂ(P)[T,T⁻¹] → F` -/
abbrev aL {m₁ m₂ m₃ : ℕ} : LaurentPolynomial (Fp m₁ m₂ m₃) →+* FT m₁ m₂ m₃ :=
  algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)

section Val

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem lt1 {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul' (le_refl x) hy) hx

theorem lt1' {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 := by
  rw [mul_comm]; exact lt1 hy hx

theorem cong_mul {F : Type*} [CommRing F] (w : Valuation F Γ) {a a' b b' : F}
    (ha : w (a - a') < 1) (hb : w (b - b') < 1) (ha' : w a' ≤ 1) (hb' : w b' ≤ 1) :
    w (a * b - a' * b') < 1 := by
  have e : a * b - a' * b' = (a - a') * (b - b') + ((a - a') * b' + a' * (b - b')) := by ring
  rw [e]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)))
  · rw [map_mul]; exact lt1 ha hb.le
  · rw [map_mul]; exact lt1 ha hb'
  · rw [map_mul]; exact lt1' ha' hb

theorem cong_add {F : Type*} [CommRing F] (w : Valuation F Γ) {a a' b b' : F}
    (ha : w (a - a') < 1) (hb : w (b - b') < 1) : w (a + b - (a' + b')) < 1 := by
  have e : a + b - (a' + b') = (a - a') + (b - b') := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)

theorem cong_le {F : Type*} [CommRing F] (w : Valuation F Γ) {a a' : F}
    (ha : w (a - a') < 1) (ha' : w a' ≤ 1) : w a ≤ 1 := by
  have e : a = (a - a') + a' := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le ha.le ha')

variable {m₁ m₂ m₃ : ℕ} (w : Valuation (FT m₁ m₂ m₃) Γ)

theorem wT (hT : w TF = 1) (n : ℤ) : w (aL (LaurentPolynomial.T n)) = 1 := by
  have hk : ∀ k : ℕ, w (aL (LaurentPolynomial.T (k : ℤ))) = 1 := by
    intro k
    have : (aL (LaurentPolynomial.T (k : ℤ)) : FT m₁ m₂ m₃) = TF ^ k := by
      rw [TF, ← map_pow, LaurentPolynomial.T_pow, mul_one]
    rw [this, map_pow, hT, one_pow]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hk k
  · have e : (aL (LaurentPolynomial.T (-(k : ℤ))) : FT m₁ m₂ m₃) * aL (LaurentPolynomial.T (k : ℤ)) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
    have := congrArg w e
    rwa [map_mul, hk, mul_one, map_one] at this

theorem wL (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (hT : w TF = 1) (p : LaurentPolynomial (Fp m₁ m₂ m₃)) :
    w (aL p) ≤ 1 := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (w.map_add _ _).trans (max_le hp hq)
  | C_mul_T n a => rw [map_mul, map_mul, wT w hT, mul_one]; exact hw a

/-- the residue principle -/
theorem resid (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (hT : w TF = 1) (ξ : (Fp m₁ m₂ m₃)ˣ)
    (hξ : w (TF - cF (ξ : Fp m₁ m₂ m₃)) < 1) (p : LaurentPolynomial (Fp m₁ m₂ m₃)) :
    w (aL p - cF (evL ξ p)) < 1 := by
  have h0 : evL ξ (p - LaurentPolynomial.C (evL ξ p)) = 0 := by rw [map_sub, evL_C, sub_self]
  obtain ⟨g, hg⟩ := dvd_X_sub_of_eval ξ h0
  have e : aL p - cF (evL ξ p) = (TF - cF (ξ : Fp m₁ m₂ m₃)) * aL g := by
    rw [TF, cF, cF, ← map_sub, ← map_sub, ← map_mul, hg]
  rw [e, map_mul]
  exact lt1 hξ (wL w hw hT g)

theorem GF_det (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] :
    (GF QM Q).det = aL (Gm QM Q).det := by
  rw [RingHom.map_det]; rfl

/-- **(A)** a point of `𝒮` under the place -/
theorem pointA (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (hT : w TF = 1) (hdet : w (GF QM Q).det < 1) :
    ∃ s, s < Q / 4 ∧
      w (TF - cF ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s : (Fp m₁ m₂ m₃)ˣ) : Fp m₁ m₂ m₃)) < 1 := by
  classical
  have hlat : ∀ b : Idx m₁ m₂ m₃, ∃ n : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃),
      ∀ a, (if b = a then piS (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q) else 0) =
        ∑ a', n a' * Gm QM Q a' a := by
    intro b
    refine full_lattice QM Q hG _ fun l s hs => ?_
    rw [Finset.sum_ite_eq, ← evL_ptS]
    split_ifs
    · exact evL_piS _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hs))
    · exact map_zero _
  choose N hN using hlat
  have hmat : (Matrix.of N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃))) * Gm QM Q =
      piS (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q) • 1 := by
    ext b a
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [← hN b a, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hd := congrArg (fun M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (LaurentPolynomial (Fp m₁ m₂ m₃)) =>
    w (aL M.det)) hmat
  simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, map_mul, map_pow] at hd
  rw [← GF_det] at hd
  have hπ : w (aL (piS (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q))) < 1 := by
    by_contra hc
    have h1 : w (aL (piS (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q))) = 1 :=
      le_antisymm (wL w hw hT _) (not_lt.1 hc)
    rw [h1, one_pow] at hd
    exact absurd (lt1' (wL w hw hT _) hdet) (by rw [hd]; exact lt_irrefl _)
  by_contra hc
  push Not at hc
  refine absurd hπ (not_lt.2 (le_of_eq ?_))
  rw [piS, map_prod, map_prod]
  symm
  refine Finset.prod_eq_one fun ξ hξ => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hξ
  refine le_antisymm ?_ ?_
  · exact wL w hw hT _
  · have := hc s (Finset.mem_range.1 hs)
    rwa [TF, cF, ← map_sub] at this

end Val


/-! ## the grid over `ℂ` -/

local notation "LT" => LaurentPolynomial.T
local notation "LC" => LaurentPolynomial.C

section Cplx

variable {K K' : Type*} [Field K] [Field K']

/-- change of coefficients -/
def mapL (g : K →+* K') : LaurentPolynomial K →+* LaurentPolynomial K' := AddMonoidAlgebra.mapRingHom ℤ g

theorem mapL_C (g : K →+* K') (r : K) : mapL g (LC r) = LC (g r) := by
  rw [mapL, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single]; rfl

theorem mapL_T (g : K →+* K') (n : ℤ) : mapL g (LT n) = LT n := by
  rw [mapL, LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, map_one]; rfl

theorem evL_Tn (ξ : Kˣ) (n : ℤ) : evL ξ (LT n : LaurentPolynomial K) = (ξ : K) ^ n := by
  rw [evL, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]

theorem evL_mapL (g : K →+* K') (ξ : Kˣ) (ξ' : K'ˣ) (h : (ξ' : K') = g ξ) (f : LaurentPolynomial K) :
    evL ξ' (mapL g f) = g (evL ξ f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, map_mul, map_mul, mapL_C, mapL_T, evL_C, evL_C, evL_Tn, evL_Tn, h, map_zpow₀]

end Cplx

section Data

variable {m₁ m₂ m₃ : ℕ}

/-- `T − ξ_s` -/
abbrev linS (Q : ℕ) [NeZero Q] (s : ℕ) : LaurentPolynomial (Fp m₁ m₂ m₃) :=
  LT 1 - LC ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s : (Fp m₁ m₂ m₃)ˣ) : Fp m₁ m₂ m₃)

/-- the grid over `ℂ` -/
def gC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : Idx m₁ m₂ m₃) : LaurentPolynomial ℂ :=
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q (fun _ => true) a,
      LC (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q (fun _ => true) (listOf a) u) * LT u
  else 0

theorem mapL_gC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a' a : Idx m₁ m₂ m₃) :
    mapL (algebraMap ℂ (Fp m₁ m₂ m₃)) (gC T Q a' a) = gLaurent T Q a' a := by
  rw [gC, gLaurent]
  split_ifs
  · rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_mul, mapL_C, mapL_T]
  · exact map_zero _

/-- the row sums over a list vanish on `𝒮` -/
theorem rows_vanish (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (s : ℕ) (hs : s < Q / 4) (a' : Idx m₁ m₂ m₃) (l : Fin 3) :
    evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s)
      (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gLaurent QM.T Q a' a) = 0 := by
  classical
  by_cases h : listOf a' = l
  · have := (lgrid QM Q l (hG l)).rows (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s)
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 hs)) ⟨a', h⟩
    rw [Finset.sum_subtype (p := fun a : Idx m₁ m₂ m₃ => listOf a = l)
      (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l) (by simp) (fun a => gLaurent QM.T Q a' a)]
    exact this
  · rw [Finset.sum_eq_zero, map_zero]
    intro a ha
    exact Gm_off QM Q (a' := a') (a := a) (by rw [(Finset.mem_filter.1 ha).2]; exact h)

theorem zeta_pow_Q (Q : ℕ) [NeZero Q] (s : ℕ) : (zeta Q ^ (s : ℤ)) ^ Q = 1 := by
  rw [zpow_natCast, ← pow_mul, mul_comm, pow_mul, (QC.isPrimitiveRoot_zeta Q).pow_eq_one, one_pow]

/-- the complex data at `ξ = ζ^s` -/
theorem exists_data (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (s : ℕ) (hs : s < Q / 4) :
    ∃ (γ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (θ : Idx m₁ m₂ m₃ → Fin 3 → ℂ)
      (ρ' : Idx m₁ m₂ m₃ → Fin 3 → LaurentPolynomial (Fp m₁ m₂ m₃)) (q : LaurentPolynomial (Fp m₁ m₂ m₃))
      (q0 : ℂ), q0 ≠ 0 ∧
      (∀ a' a, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (gLaurent QM.T Q a' a) =
        algebraMap ℂ (Fp m₁ m₂ m₃) (γ a' a)) ∧
      (∀ a' l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gLaurent QM.T Q a' a =
        linS Q s * ρ' a' l) ∧
      (∀ a' l, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (ρ' a' l) = algebraMap ℂ (Fp m₁ m₂ m₃) (θ a' l)) ∧
      LT (Q : ℤ) - 1 = linS Q s * q ∧
      evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q = algebraMap ℂ (Fp m₁ m₂ m₃) q0 := by
  classical
  have hz : zeta Q ^ (s : ℤ) ≠ 0 := zpow_ne_zero _ ((QC.isPrimitiveRoot_zeta Q).ne_zero (NeZero.ne Q))
  have hcomp : ∀ f : LaurentPolynomial ℂ,
      evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (mapL (algebraMap ℂ (Fp m₁ m₂ m₃)) f) =
        algebraMap ℂ (Fp m₁ m₂ m₃) (evL (Units.mk0 _ hz) f) := fun f => evL_mapL _ _ _ rfl f
  have hlin : mapL (algebraMap ℂ (Fp m₁ m₂ m₃)) (LT 1 - LC ((Units.mk0 _ hz : ℂˣ) : ℂ)) = linS Q s := by
    rw [map_sub, mapL_C, mapL_T]; rfl
  have hrow : ∀ (a' : Idx m₁ m₂ m₃) (l : Fin 3), evL (Units.mk0 _ hz)
      (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gC QM.T Q a' a) = 0 := by
    intro a' l
    apply (algebraMap ℂ (Fp m₁ m₂ m₃)).injective
    rw [← hcomp, map_sum, map_zero, Finset.sum_congr rfl fun a _ => mapL_gC QM.T Q a' a]
    exact rows_vanish QM Q hG s hs a' l
  choose rC hrC using fun (a' : Idx m₁ m₂ m₃) (l : Fin 3) => dvd_X_sub_of_eval _ (hrow a' l)
  obtain ⟨qC, hqC, hqe⟩ := geom (Units.mk0 _ hz : ℂˣ) Q (zeta_pow_Q Q s)
  refine ⟨fun a' a => QM.T.gAt Q (fun _ => true) s a' a, fun a' l => evL (Units.mk0 _ hz) (rC a' l),
    fun a' l => mapL (algebraMap ℂ (Fp m₁ m₂ m₃)) (rC a' l), mapL (algebraMap ℂ (Fp m₁ m₂ m₃)) qC,
    (Q : ℂ) * (zeta Q ^ (s : ℤ)) ^ (Q - 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne Q)) (pow_ne_zero _ hz)
  · intro a' a
    rw [evL_ptS, evS_gLaurent]
  · intro a' l
    rw [← hlin, ← map_mul, ← hrC, map_sum]
    exact Finset.sum_congr rfl fun a _ => (mapL_gC QM.T Q a' a).symm
  · intro a' l
    exact hcomp _
  · rw [← hlin, ← map_mul, ← hqC, map_sub, mapL_T, map_one]
  · rw [hcomp, hqe]; rfl

/-- the kernel of the reduction: constants `P` with `P·G(ξ) = 0` and `P·θ = 0` vanish -/
theorem kerL (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (s : ℕ) (hs : s < Q / 4) (ρ' : Idx m₁ m₂ m₃ → Fin 3 → LaurentPolynomial (Fp m₁ m₂ m₃))
    (hρ : ∀ a' l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gLaurent QM.T Q a' a =
        linS Q s * ρ' a' l)
    (Pk : Idx m₁ m₂ m₃ → Fp m₁ m₂ m₃)
    (h1 : ∀ a, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (∑ a', LC (Pk a') * gLaurent QM.T Q a' a) = 0)
    (h2 : ∀ l, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (∑ a', LC (Pk a') * ρ' a' l) = 0) :
    ∀ a', Pk a' = 0 := by
  classical
  have hlin : (linS Q s : LaurentPolynomial (Fp m₁ m₂ m₃)) ≠ 0 := lin_ne_zero _
  choose y hy using fun a => dvd_X_sub_of_eval _ (h1 a)
  have hsum : ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a =
      ∑ a', LC (Pk a') * ρ' a' l := by
    intro l
    apply mul_left_cancel₀ hlin
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun a _ => (hy a).symm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.mul_sum, hρ]; ring
  have hvan : ∀ l : Fin 3, ∀ s', s' < Q / 4 →
      QC2.evS Q s' (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0 := by
    intro l s' hs'
    rw [hsum l, ← evL_ptS]
    by_cases hp : ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s' = ptS Q s
    · rw [hp]; exact h2 l
    · have hne : evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s') (linS Q s) ≠ 0 := by
        rw [evL_lin]; exact fun h => hp (Units.ext (sub_eq_zero.1 h))
      have h0 : evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s') (linS Q s) *
          evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s') (∑ a', LC (Pk a') * ρ' a' l) = 0 := by
        rw [← map_mul, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [show linS Q s * (LC (Pk a') * ρ' a' l) = LC (Pk a') * (linS Q s * ρ' a' l) by ring, ← hρ, map_mul,
          rows_vanish QM Q hG s' hs' a' l, mul_zero]
      exact (mul_eq_zero.1 h0).resolve_left hne
  obtain ⟨n, hn⟩ := full_lattice QM Q hG y hvan
  obtain ⟨A0, Ai, d0, di, f1, f2, f3, f4, -⟩ := full_frames QM Q hG
  have hv : Matrix.vecMul (fun a' => LC (Pk a') - linS Q s * n a') (Gm QM Q) = 0 := by
    funext a
    have e1 : ∑ a', (LC (Pk a') - linS Q s * n a') * Gm QM Q a' a =
        (∑ a', LC (Pk a') * gLaurent QM.T Q a' a) - linS Q s * ∑ a', n a' * Gm QM Q a' a := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a' _ => by simp only [Gm, Matrix.of_apply]; ring
    show ∑ a', (LC (Pk a') - linS Q s * n a') * Gm QM Q a' a = 0
    rw [e1, ← hn a, hy a, sub_self]
  have hv2 := congrArg (fun u => Matrix.vecMul u
    (Matrix.of fun a b => LT (-Bz QM Q a) * A0 a b : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) _)) hv
  simp only [Matrix.vecMul_vecMul, f1, Matrix.zero_vecMul] at hv2
  intro a'
  have h3 := congrFun hv2 a'
  rw [Matrix.vecMul_smul, Matrix.vecMul_one] at h3
  have h4 : LC (Pk a') - linS Q s * n a' = 0 := (mul_eq_zero.1 h3).resolve_left f3
  have h5 := congrArg (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s)) h4
  rw [map_sub, map_mul, evL_C, evL_lin, sub_self, zero_mul, sub_zero, map_zero] at h5
  exact h5

end Data

/-! ## the ring map `ρ_c` -/

section Rho

open MvPolynomial

variable {m₁ m₂ m₃ : ℕ}

theorem cF_add (a b : Fp m₁ m₂ m₃) : cF (a + b) = cF a + cF b := by rw [cF, map_add, map_add]; rfl

theorem cF_mul (a b : Fp m₁ m₂ m₃) : cF (a * b) = cF a * cF b := by rw [cF, map_mul, map_mul]; rfl

theorem cF_zero : cF (0 : Fp m₁ m₂ m₃) = 0 := by rw [cF, map_zero, map_zero]

/-- `ℂ → F` -/
def kap : ℂ →+* FT m₁ m₂ m₃ := aL.comp (LaurentPolynomial.C.comp (algebraMap ℂ (Fp m₁ m₂ m₃)))

theorem kap_eq (k : ℂ) : (kap k : FT m₁ m₂ m₃) = cF (algebraMap ℂ (Fp m₁ m₂ m₃) k) := rfl

/-- the list sums of `x = G(T)ᵗP` -/
def uL (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (l : Fin 3) : LaurentPolynomial (Fp m₁ m₂ m₃) :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gvec QM Q pvec a

/-- the images of `s`, `v`, `t` -/
def gen (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ℂ) : SV m₁ m₂ m₃ → FT m₁ m₂ m₃
  | none => aL (LT (Q : ℤ) - 1)
  | some (Sum.inl a) => aL (gvec QM Q pvec a) - aL (uL QM Q (listOf a)) * kap (eVec (listOf a) a) +
      kap (c (listOf a) * eVec (listOf a) a)
  | some (Sum.inr l) => aL (uL QM Q l) / aL (LT (Q : ℤ) - 1)

/-- `ρ_c : ℂ[s,v,t] → F` -/
def rho (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ℂ) :
    MvPolynomial (SV m₁ m₂ m₃) ℂ →+* FT m₁ m₂ m₃ := eval₂Hom kap (gen QM Q c)

theorem rho_C (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ℂ) (r : ℂ) :
    rho QM Q c (C r) = kap r := eval₂Hom_C _ _ _

theorem rho_X (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ℂ) (i : SV m₁ m₂ m₃) :
    rho QM Q c (X i) = gen QM Q c i := eval₂Hom_X' _ _ _

theorem exists_list (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) : ∃ a₀ : Idx m₁ m₂ m₃, listOf a₀ = l := by
  obtain ⟨h1, h2, h3⟩ := QM.counts
  fin_cases l
  · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩

theorem sum_gen (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ℂ) (l : Fin 3) :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), gen QM Q c (some (Sum.inl b)) =
      kap (c l) := by
  obtain ⟨a₀, ha₀⟩ := exists_list QM l
  have h : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), gen QM Q c (some (Sum.inl b)) =
      aL (gvec QM Q pvec b) - aL (uL QM Q l) * kap (eVec l b) + kap (c l) * kap (eVec l b) := by
    intro b hb
    have hl := (Finset.mem_filter.1 hb).2
    subst hl
    rw [← map_mul]; rfl
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← map_sum, ← map_sum, sum_eVec ha₀, map_one, mul_one, mul_one,
    show uL QM Q l = ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gvec QM Q pvec a from rfl,
    sub_self, zero_add]

/-- **(B)** `ρ_c ∘ polarSubE = ψ` on polynomials -/
theorem rho_polar (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ℂ)
    (hs0 : (aL (LT (Q : ℤ) - 1) : FT m₁ m₂ m₃) ≠ 0) (p : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    rho QM Q c (polarSubE p) = aL (QC.sigmaH QM.T Q p) := by
  have key : (rho QM Q c).comp (polarSubE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom =
      aL.comp (QC.sigmaH QM.T Q) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · have e1 : polarSubE (C r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = C r := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
      have e2 : QC.sigmaH QM.T Q (C r) = LC (algebraMap ℂ (Fp m₁ m₂ m₃) r) := by
        rw [QC.sigmaH, ← MvPolynomial.algebraMap_eq]
        exact AlgHom.commutes _ r
      show rho QM Q c (polarSubE (C r)) = aL (QC.sigmaH QM.T Q (C r))
      rw [e1, e2, rho_C]; rfl
    · show rho QM Q c (polarSubE (X o)) = aL (QC.sigmaH QM.T Q (X o))
      rcases o with _ | a
      · have e1 : polarSubE (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 1 + X none := aeval_X _ _
        rw [e1, sigmaH_none, map_add, map_one, rho_X]
        show 1 + aL (LT (Q : ℤ) - 1) = _
        rw [map_sub, map_one]; ring
      · have e1 : polarSubE (X (some a) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = X (some (Sum.inl a)) +
            (X none * X (some (Sum.inr (listOf a))) -
              ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (some (Sum.inl b))) *
                C (eVec (listOf a) a) := aeval_X _ _
        rw [e1, sigmaH_some, map_add, map_mul, map_sub, map_mul, map_sum]
        simp only [rho_X, rho_C]
        rw [sum_gen]
        show aL (gvec QM Q pvec a) - aL (uL QM Q (listOf a)) * kap (eVec (listOf a) a) +
            kap (c (listOf a) * eVec (listOf a) a) +
            (aL (LT (Q : ℤ) - 1) * (aL (uL QM Q (listOf a)) / aL (LT (Q : ℤ) - 1)) - kap (c (listOf a))) *
              kap (eVec (listOf a) a) = _
        rw [mul_div_cancel₀ _ hs0, map_mul]; ring
  exact RingHom.congr_fun key p

theorem psi_rho (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) (c : Fin 3 → ℂ)
    (hs0 : (aL (LT (Q : ℤ) - 1) : FT m₁ m₂ m₃) ≠ 0) (f : Kzx m₁ m₂ m₃) (N Dn : MvPolynomial (SV m₁ m₂ m₃) ℂ)
    (h : ι f * algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃) Dn =
      algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃) N) :
    psiK QM Q hG f * rho QM Q c Dn = rho QM Q c N := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) f
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hpd : algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃) (polarSubE d) ≠ 0 := by
    intro h0
    exact hd0 (polarSubE_injective
      ((IsFractionRing.injective (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) (by rw [h0, map_zero, map_zero])))
  rw [map_div₀, ι_alg, ι_alg, div_mul_eq_mul_div, div_eq_iff hpd, ← map_mul, ← map_mul] at h
  have h' := IsFractionRing.injective (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃) h
  have h2 := congrArg (rho QM Q c) h'
  rw [map_mul, map_mul, rho_polar QM Q c hs0, rho_polar QM Q c hs0] at h2
  have hσ : aL (QC.sigmaH QM.T Q d) ≠ 0 := by
    rw [← psiK_alg QM Q hG]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd0)
  rw [map_div₀, psiK_alg, psiK_alg, div_mul_eq_mul_div, div_eq_iff hσ]
  exact h2

/-! ## reduction modulo the place -/

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation (FT m₁ m₂ m₃) Γ)

theorem val_cF1 (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) {k : Fp m₁ m₂ m₃} (hk : k ≠ 0) : w (cF k) = 1 := by
  refine le_antisymm (hw k) ?_
  have e : cF k * cF k⁻¹ = (1 : FT m₁ m₂ m₃) := by
    rw [← cF_mul, mul_inv_cancel₀ hk, cF, map_one, map_one]
  have e2 := congrArg w e
  rw [map_mul, map_one] at e2
  calc (1 : Γ) = w (cF k) * w (cF k⁻¹) := e2.symm
    _ ≤ w (cF k) * 1 := mul_le_mul' le_rfl (hw _)
    _ = w (cF k) := mul_one _

theorem unit_of_cong (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) {a : FT m₁ m₂ m₃} {k : Fp m₁ m₂ m₃} (hk : k ≠ 0)
    (h : w (a - cF k) < 1) : w a = 1 := by
  refine le_antisymm (cong_le w h (hw k)) (not_lt.1 fun hlt => ?_)
  have h1 : w (cF k) < 1 := by
    have e : cF k = a - (a - cF k) := by ring
    rw [e]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hlt h)
  rw [val_cF1 w hw hk] at h1
  exact lt_irrefl _ h1

/-- **(C)** `ρ_c` reduces to the evaluation at the residues of the generators -/
theorem red_claim (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Fin 3 → ℂ)
    (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (pt : SV m₁ m₂ m₃ → Fp m₁ m₂ m₃)
    (hgen : ∀ i, w (gen QM Q c i - cF (pt i)) < 1) (p : MvPolynomial (SV m₁ m₂ m₃) ℂ) :
    w (rho QM Q c p - cF (eval₂Hom (algebraMap ℂ (Fp m₁ m₂ m₃)) pt p)) < 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rho_C, eval₂Hom_C, kap_eq, sub_self, map_zero]; exact zero_lt_one
  | add p q hp hq => rw [map_add, map_add, cF_add]; exact cong_add w hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, cF_mul, rho_X, eval₂Hom_X']
    exact cong_mul w hp (hgen i) (hw _) (hw _)

/-- the residues of the generators -/
def ptR (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (s : ℕ) (c : Fin 3 → ℂ)
    (u' : Fin 3 → LaurentPolynomial (Fp m₁ m₂ m₃)) (q : LaurentPolynomial (Fp m₁ m₂ m₃)) :
    SV m₁ m₂ m₃ → Fp m₁ m₂ m₃
  | none => 0
  | some (Sum.inl a) => evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (gvec QM Q pvec a) +
      algebraMap ℂ (Fp m₁ m₂ m₃) (c (listOf a) * eVec (listOf a) a)
  | some (Sum.inr l) => evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (u' l) /
      evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q

theorem gen_resid (hw : ∀ k : Fp m₁ m₂ m₃, w (cF k) ≤ 1) (hT : w TF = 1) (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ)
    [NeZero Q] (s : ℕ)
    (hξ : w (TF - cF ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s : (Fp m₁ m₂ m₃)ˣ) : Fp m₁ m₂ m₃)) < 1)
    (c : Fin 3 → ℂ) (u' : Fin 3 → LaurentPolynomial (Fp m₁ m₂ m₃)) (q : LaurentPolynomial (Fp m₁ m₂ m₃))
    (hu : ∀ l, uL QM Q l = linS Q s * u' l) (hq : LT (Q : ℤ) - 1 = linS Q s * q)
    (hq0 : evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q ≠ 0) :
    ∀ i, w (gen QM Q c i - cF (ptR QM Q s c u' q i)) < 1 := by
  have hres := resid w hw hT (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) hξ
  have hξ' : w (aL (linS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s)) < 1 := by
    have := hξ
    rwa [TF, cF, ← map_sub] at this
  have hU : ∀ l, w (aL (uL QM Q l)) < 1 := fun l => by
    rw [hu, map_mul, map_mul]; exact lt1 hξ' (wL w hw hT _)
  rintro (_ | a | l)
  · show w (aL (LT (Q : ℤ) - 1) - cF 0) < 1
    rw [cF_zero, sub_zero, hq, map_mul, map_mul]
    exact lt1 hξ' (wL w hw hT _)
  · show w (aL (gvec QM Q pvec a) - aL (uL QM Q (listOf a)) * kap (eVec (listOf a) a) +
        kap (c (listOf a) * eVec (listOf a) a) -
        cF (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (gvec QM Q pvec a) +
          algebraMap ℂ (Fp m₁ m₂ m₃) (c (listOf a) * eVec (listOf a) a))) < 1
    rw [cF_add, kap_eq, kap_eq]
    have e : ∀ A B C D E : FT m₁ m₂ m₃, A - B * C + D - (E + D) = (A - E) - B * C := by intros; ring
    rw [e]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt (hres _) ?_)
    rw [map_mul]; exact lt1 (hU _) (hw _)
  · show w (aL (uL QM Q l) / aL (LT (Q : ℤ) - 1) -
        cF (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (u' l) /
          evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q)) < 1
    have hlin0 : (aL (linS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) : FT m₁ m₂ m₃) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (lin_ne_zero _)
    have hwq : w (aL q) = 1 := unit_of_cong w hw hq0 (hres q)
    have hq1 : (aL q : FT m₁ m₂ m₃) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hwq; exact zero_ne_one hwq
    have hc : cF (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (u' l) /
        evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q) *
        cF (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q) =
        cF (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (u' l)) := by
      rw [← cF_mul, div_mul_cancel₀ _ hq0]
    have E : aL (uL QM Q l) / aL (LT (Q : ℤ) - 1) -
        cF (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (u' l) /
          evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q) =
        (aL q)⁻¹ * ((aL (u' l) - cF (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (u' l))) -
          cF (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (u' l) /
            evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q) *
            (aL q - cF (evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q))) := by
      rw [hu, hq, map_mul, map_mul, mul_div_mul_left _ _ hlin0, mul_sub (cF _), hc]
      field_simp
      ring
    rw [E, map_mul, map_inv₀, hwq, inv_one, one_mul]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt (hres _) ?_)
    rw [map_mul]; exact lt1' (hw _) (hres _)

end Rho

/-! ## generic `c` -/

section Generic

open MvPolynomial

variable {m₁ m₂ m₃ : ℕ}

/-- the point `pt_c` as linear forms in `P` -/
def ptP (γ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (θ' : Idx m₁ m₂ m₃ → Fin 3 → ℂ) (c : Fin 3 → ℂ) :
    Idx m₁ m₂ m₃ ⊕ Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ
  | Sum.inl a => ∑ a', X a' * C (γ a' a) + C (c (listOf a) * eVec (listOf a) a)
  | Sum.inr l => ∑ a', X a' * C (θ' a' l)

/-- the linear map `(P, c) ↦ pt_c` -/
def Lam (γ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (θ' : Idx m₁ m₂ m₃ → Fin 3 → ℂ) :
    (Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) where
  toFun x := fun j => match j with
    | Sum.inl a => ∑ a', x (Sum.inl a') * γ a' a + x (Sum.inr (listOf a)) * eVec (listOf a) a
    | Sum.inr l => ∑ a', x (Sum.inl a') * θ' a' l
  map_add' x y := by
    funext j
    rcases j with a | l
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    funext j
    rcases j with a | l
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum, mul_assoc]
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem eval_ptP (γ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (θ' : Idx m₁ m₂ m₃ → Fin 3 → ℂ)
    (x : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (j : Idx m₁ m₂ m₃ ⊕ Fin 3) :
    eval (fun a => x (Sum.inl a)) (ptP γ θ' (fun l => x (Sum.inr l)) j) = Lam γ θ' x j := by
  rcases j with a | l
  · simp [ptP, Lam]
  · simp [ptP, Lam]

/-- **(D)** injectivity of `(P, c) ↦ pt_c` -/
theorem Lam_inj (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (s : ℕ) (hs : s < Q / 4) (γ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (θ : Idx m₁ m₂ m₃ → Fin 3 → ℂ)
    (ρ' : Idx m₁ m₂ m₃ → Fin 3 → LaurentPolynomial (Fp m₁ m₂ m₃)) (q0 : ℂ) (hq0 : q0 ≠ 0)
    (hγ : ∀ a' a, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (gLaurent QM.T Q a' a) =
        algebraMap ℂ (Fp m₁ m₂ m₃) (γ a' a))
    (hρ : ∀ a' l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gLaurent QM.T Q a' a =
        linS Q s * ρ' a' l)
    (hθ : ∀ a' l, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (ρ' a' l) =
        algebraMap ℂ (Fp m₁ m₂ m₃) (θ a' l)) :
    Function.Injective (Lam γ (fun a' l => θ a' l / q0)) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hinl : ∀ a, ∑ a', x (Sum.inl a') * γ a' a + x (Sum.inr (listOf a)) * eVec (listOf a) a = 0 :=
    fun a => congrFun hx (Sum.inl a)
  have hinr : ∀ l, ∑ a', x (Sum.inl a') * (θ a' l / q0) = 0 := fun l => congrFun hx (Sum.inr l)
  have hγ0 : ∀ a' l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), γ a' a = 0 := by
    intro a' l
    apply (algebraMap ℂ (Fp m₁ m₂ m₃)).injective
    rw [map_sum, map_zero, ← Finset.sum_congr rfl fun a _ => hγ a' a, ← map_sum]
    exact rows_vanish QM Q hG s hs a' l
  have hc : ∀ l, x (Sum.inr l) = 0 := by
    intro l
    obtain ⟨a₀, ha₀⟩ := exists_list QM l
    have h : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        (∑ a', x (Sum.inl a') * γ a' a + x (Sum.inr l) * eVec l a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hl := (Finset.mem_filter.1 ha).2
      subst hl
      exact hinl a
    rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, sum_eVec ha₀, mul_one,
      Finset.sum_eq_zero (fun a' _ => by rw [← Finset.mul_sum, hγ0, mul_zero]), zero_add] at h
    exact h
  have h1 : ∀ a, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s)
      (∑ a', LC (algebraMap ℂ (Fp m₁ m₂ m₃) (x (Sum.inl a'))) * gLaurent QM.T Q a' a) = 0 := by
    intro a
    simp only [map_sum, map_mul, evL_C, hγ]
    simp only [← map_mul, ← map_sum]
    have := hinl a
    rw [hc, zero_mul, add_zero] at this
    rw [this, map_zero]
  have h2 : ∀ l, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s)
      (∑ a', LC (algebraMap ℂ (Fp m₁ m₂ m₃) (x (Sum.inl a'))) * ρ' a' l) = 0 := by
    intro l
    simp only [map_sum, map_mul, evL_C, hθ]
    simp only [← map_mul, ← map_sum]
    have h := hinr l
    simp only [← mul_div_assoc] at h
    rw [← Finset.sum_div, div_eq_zero_iff] at h
    rw [h.resolve_right hq0, map_zero]
  have hp := kerL QM Q hG s hs ρ' hρ (fun a' => algebraMap ℂ (Fp m₁ m₂ m₃) (x (Sum.inl a'))) h1 h2
  funext j
  rcases j with a | l
  · exact (algebraMap ℂ (Fp m₁ m₂ m₃)).injective ((hp a).trans (map_zero _).symm)
  · exact hc l

theorem exists_c (D0 : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (hD : D0 ≠ 0)
    (γ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (θ' : Idx m₁ m₂ m₃ → Fin 3 → ℂ)
    (hinj : Function.Injective (Lam γ θ')) : ∃ c : Fin 3 → ℂ, aeval (ptP γ θ' c) D0 ≠ 0 := by
  obtain ⟨y, hy⟩ : ∃ y : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, eval y D0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (MvPolynomial.funext fun x => by rw [h x, map_zero])
  obtain ⟨x, rfl⟩ := (LinearMap.injective_iff_surjective.1 hinj) y
  refine ⟨fun l => x (Sum.inr l), fun h0 => hy ?_⟩
  have key : (eval (fun a => x (Sum.inl a))).comp (aeval (ptP γ θ' fun l => x (Sum.inr l))).toRingHom =
      eval (Lam γ θ' x) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp
    · simp [eval_ptP]
  have e := RingHom.congr_fun key D0
  rw [← e]
  show eval _ (aeval _ D0) = 0
  rw [h0, map_zero]

/-- the residue point is the polynomial point -/
theorem pt_eq (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (s : ℕ) (c : Fin 3 → ℂ)
    (γ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (θ : Idx m₁ m₂ m₃ → Fin 3 → ℂ)
    (ρ' : Idx m₁ m₂ m₃ → Fin 3 → LaurentPolynomial (Fp m₁ m₂ m₃)) (q : LaurentPolynomial (Fp m₁ m₂ m₃))
    (q0 : ℂ)
    (hγ : ∀ a' a, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (gLaurent QM.T Q a' a) =
        algebraMap ℂ (Fp m₁ m₂ m₃) (γ a' a))
    (hθ : ∀ a' l, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (ρ' a' l) =
        algebraMap ℂ (Fp m₁ m₂ m₃) (θ a' l))
    (hqe : evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q = algebraMap ℂ (Fp m₁ m₂ m₃) q0)
    (D : MvPolynomial (SV m₁ m₂ m₃) ℂ) :
    eval₂Hom (algebraMap ℂ (Fp m₁ m₂ m₃))
        (ptR QM Q s c (fun l => ∑ a', LC (pvec a') * ρ' a' l) q) D =
      algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃)
        (aeval (ptP γ (fun a' l => θ a' l / q0) c) (red0 D)) := by
  have hC : ∀ k : ℂ, algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) (C k) =
      algebraMap ℂ (Fp m₁ m₂ m₃) k := fun k =>
    (IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) k).symm
  have key : eval₂Hom (algebraMap ℂ (Fp m₁ m₂ m₃))
        (ptR QM Q s c (fun l => ∑ a', LC (pvec a') * ρ' a' l) q) =
      ((algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃)).comp
        (aeval (ptP γ (fun a' l => θ a' l / q0) c)).toRingHom).comp
          (red0 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · show _ = algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃)
        (aeval (ptP γ (fun a' l => θ a' l / q0) c) (red0 (C r : MvPolynomial (SV m₁ m₂ m₃) ℂ)))
      rw [eval₂Hom_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply]
    · show _ = algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃)
        (aeval (ptP γ (fun a' l => θ a' l / q0) c) (red0 (X i : MvPolynomial (SV m₁ m₂ m₃) ℂ)))
      rw [eval₂Hom_X']
      rcases i with _ | a | l
      · have e1 : red0 (X none : MvPolynomial (SV m₁ m₂ m₃) ℂ) = 0 := aeval_X _ _
        rw [e1, map_zero, map_zero]; rfl
      · have e1 : red0 (X (some (Sum.inl a)) : MvPolynomial (SV m₁ m₂ m₃) ℂ) = X (Sum.inl a) := aeval_X _ _
        rw [e1, aeval_X]
        show evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (gvec QM Q pvec a) +
          algebraMap ℂ (Fp m₁ m₂ m₃) (c (listOf a) * eVec (listOf a) a) =
          algebraMap _ _ (∑ a', X a' * C (γ a' a) + C (c (listOf a) * eVec (listOf a) a))
        simp only [gvec, map_sum, map_mul, map_add, evL_C, hγ, hC]
        rfl
      · have e1 : red0 (X (some (Sum.inr l)) : MvPolynomial (SV m₁ m₂ m₃) ℂ) = X (Sum.inr l) := aeval_X _ _
        rw [e1, aeval_X]
        show evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) (∑ a', LC (pvec a') * ρ' a' l) /
          evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q =
          algebraMap _ _ (∑ a', X a' * C (θ a' l / q0))
        simp only [map_sum, map_mul, evL_C, hθ, hC, hqe, map_div₀, Finset.sum_div, mul_div_assoc]
        rfl
  exact RingHom.congr_fun key D

end Generic

/-! ## the theorem -/

/-- **(I5e)** the chart at a point of `𝒮` -/
theorem _root_.Circle.QInt.chartCompare : Circle.QInt.ChartCompare := by
  intro m₁ m₂ m₃ QM Q _ hG Γ _ w hw hT hdet f hf
  obtain ⟨g, N, Dn, hD0, hfD, -⟩ := hf
  classical
  obtain ⟨s, hs, hξ⟩ := pointA w QM Q hG hw hT hdet
  obtain ⟨γ, θ, ρ', q, q0, hq0, hγ, hρ, hθ, hq, hqe⟩ := exists_data QM Q hG s hs
  have hu : ∀ l, uL QM Q l = linS Q s * ∑ a', LC (pvec a') * ρ' a' l := by
    intro l
    rw [uL, Finset.mul_sum]
    simp only [gvec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.mul_sum, hρ]; ring
  have hqev : evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) q ≠ 0 := by
    rw [hqe]; exact (map_ne_zero _).2 hq0
  have hs0 : (aL (LT (Q : ℤ) - 1) : FT m₁ m₂ m₃) ≠ 0 := by
    rw [hq]
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (mul_ne_zero (lin_ne_zero _) ?_)
    intro h0
    rw [h0, map_zero] at hqev
    exact hqev rfl
  obtain ⟨c, hc⟩ := exists_c (red0 Dn) hD0 γ (fun a' l => θ a' l / q0)
    (Lam_inj QM Q hG s hs γ θ ρ' q0 hq0 hγ hρ hθ)
  have hgen := gen_resid w hw hT QM Q s hξ c _ q hu hq hqev
  have hpt := pt_eq QM Q s c γ θ ρ' q q0 hγ hθ hqe
  have hDn := red_claim w QM Q c hw _ hgen Dn
  have hN := red_claim w QM Q c hw _ hgen N
  have hne : MvPolynomial.eval₂Hom (algebraMap ℂ (Fp m₁ m₂ m₃))
      (ptR QM Q s c (fun l => ∑ a', LC (pvec a') * ρ' a' l) q) Dn ≠ 0 := by
    rw [hpt]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hc
  have h1 : w (rho QM Q c Dn) = 1 := unit_of_cong w hw hne hDn
  have h2 : w (rho QM Q c N) ≤ 1 := cong_le w hN (hw _)
  have h3 := congrArg w (psi_rho QM Q hG c hs0 f N Dn hfD)
  rw [map_mul, h1, mul_one] at h3
  rw [h3]
  exact h2

end Circle.QInt.Chart

#print axioms Circle.QInt.chartCompare
