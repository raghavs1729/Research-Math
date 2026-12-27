import P.QC.SubstInj
import P.QC.LaurentDeg
import P.S5.PsiWinC

/-!
# QC/Zeros — the substituted Pfaffians vanish at the closed-grid points (for Q24)

`w3-orbit.tex`, proof of `lem:w3-detH`: at `ξ ∈ 𝒮`, `x(ξ) ∈ E` and `ω(1, x) = ι_x J = 0` on `E`, so every entry
of `ω(T^Q, x(T))` vanishes at `ξ`; a Pfaffian of order `2r` then vanishes to order `r`, while `(T^Q − 1)^{r−1}`
vanishes to order exactly `r − 1`. With row indexing (`QC/GridDet`), `𝒮 = {q^k : k < Q/4}`.

* `evL_subst_omegaPoly` — every entry of `σ(ω̃)` vanishes at `ξ = q^k`, `k < Q/4`;
* `evL_subst_G` — if `pf(ω̃_e) = (z − 1)^{r−1} G` with `r ≥ 1`, then `σ(G)` vanishes at `ξ`.
-/

open MvPolynomial LaurentPolynomial Finset Matrix

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)

/-- `ξ` as a unit of `ℂ(p)` -/
def uF (ξ : ℂˣ) : (Fp m₁ m₂ m₃)ˣ := Units.map (algebraMap ℂ (Fp m₁ m₂ m₃)).toMonoidHom ξ

theorem uF_val (ξ : ℂˣ) : ((uF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ξ : (Fp m₁ m₂ m₃)ˣ) : Fp m₁ m₂ m₃) =
    algebraMap ℂ (Fp m₁ m₂ m₃) ξ := rfl

theorem uF_zpow (ξ : ℂˣ) (n : ℤ) : (((uF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) ξ) ^ n : (Fp m₁ m₂ m₃)ˣ) : Fp m₁ m₂ m₃) =
    algebraMap ℂ (Fp m₁ m₂ m₃) ((ξ ^ n : ℂˣ) : ℂ) := by
  rw [uF, ← map_zpow]; rfl

/-- the point `(ξ^Q, x(ξ))` over `ℂ(p)` -/
def ptF (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ξ : ℂˣ) : ZX m₁ m₂ m₃ → Fp m₁ m₂ m₃ :=
  fun o => Option.elim o (algebraMap ℂ (Fp m₁ m₂ m₃) ((ξ : ℂ) ^ Q)) fun a =>
    ∑ a', algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) (MvPolynomial.X a') *
      algebraMap ℂ (Fp m₁ m₂ m₃) (gval T Q ξ a' a)

theorem evL_gLaurent (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ξ : ℂˣ) (a' a : Idx m₁ m₂ m₃) :
    evL (uF ξ) (gLaurent T Q a' a) = algebraMap ℂ (Fp m₁ m₂ m₃) (gval T Q ξ a' a) := by
  simp only [gLaurent, gval]
  split_ifs
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, evL, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, uF_zpow, map_mul]
    rfl
  · rw [map_zero, map_zero]

theorem evL_substLaurent (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (ξ : ℂˣ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    evL (uF ξ) (substLaurent T Q f) = MvPolynomial.eval₂ (algebraMap ℂ (Fp m₁ m₂ m₃)) (ptF T Q ξ) f := by
  unfold substLaurent
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, MvPolynomial.eval₂_C, LaurentPolynomial.algebraMap_apply, evL, LaurentPolynomial.eval₂_C]
    rfl
  | add f g hf hg => rw [map_add, map_add, hf, hg, MvPolynomial.eval₂_add]
  | mul_X f o hf =>
    rw [map_mul, map_mul, hf, MvPolynomial.eval₂_mul, aeval_X, MvPolynomial.eval₂_X]
    congr 1
    rcases o with _ | a
    · show evL (uF ξ) (LaurentPolynomial.T (Q : ℤ)) = _
      rw [evL, LaurentPolynomial.eval₂_T, uF_zpow]
      simp [ptF]
    · show evL (uF ξ) (∑ a', LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃)
        (MvPolynomial.X a' : MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * gLaurent T Q a' a) = _
      simp only [ptF, Option.elim_some, map_sum, map_mul, evL_gLaurent]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [evL, LaurentPolynomial.eval₂_C]
      rfl

/-- `ι_x(u_A ∧ u_B ∧ u_C) = 0` when all list sums of `x` vanish -/
theorem contract_one_eq_zero {F : Type*} [Field F] (x : Idx m₁ m₂ m₃ → F)
    (hx : ∀ l : Fin 3, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), x a = 0)
    (v w : Idx m₁ m₂ m₃) : contract (altExtend fun _ _ _ => (1 : F)) x v w = 0 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have e0 : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0), x a = ∑ i, x (Sum.inl i) := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [listOf]
  have e1 : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 1), x a =
      ∑ j, x (Sum.inr (Sum.inl j)) := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [listOf]
  have e2 : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 2), x a =
      ∑ k, x (Sum.inr (Sum.inr k)) := by
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [listOf]
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
  simp only [contract, Fintype.sum_sum_type]
  rcases v with i | j | k <;> rcases w with i' | j' | k' <;>
    simp [altExtend, Finset.sum_neg_distrib, h0, h1, h2]

/-- **the entries of `σ(ω̃)` vanish at `ξ = q^k`, `k < Q/4`** -/
theorem evL_subst_omegaPoly (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    {k : ℕ} (hk : k < Q / 4) (v w : Idx m₁ m₂ m₃) :
    evL (uF (Units.mk0 (zeta Q ^ k) (pow_ne_zero _ ((isPrimitiveRoot_zeta Q).ne_zero (NeZero.ne Q)))))
      (substLaurent QM.T Q (S5.omegaPoly QM.T v w)) = 0 := by
  classical
  set ξ : ℂˣ := Units.mk0 (zeta Q ^ k) (pow_ne_zero _ ((isPrimitiveRoot_zeta Q).ne_zero (NeZero.ne Q)))
  have hq := isPrimitiveRoot_zeta Q
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [evL_substLaurent]
  set φ := MvPolynomial.eval₂Hom (algebraMap ℂ (Fp m₁ m₂ m₃)) (ptF QM.T Q ξ)
  have hφ : ∀ f, MvPolynomial.eval₂ (algebraMap ℂ (Fp m₁ m₂ m₃)) (ptF QM.T Q ξ) f = φ f := fun f => rfl
  have hz : φ (MvPolynomial.X none) = 1 := by
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    simp only [ptF, Option.elim_none, ξ, Units.val_mk0]
    rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, map_one]
  rw [hφ, S5.omegaPoly, map_sum]
  have e : ∀ u, φ (MvPolynomial.X (some u) * S5.tauPoly QM.T u v w) =
      ptF QM.T Q ξ (some u) * altExtend (fun _ _ _ => (1 : Fp m₁ m₂ m₃)) u v w := by
    intro u
    have hx : φ (MvPolynomial.X (some u)) = ptF QM.T Q ξ (some u) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    rw [map_mul, hx, S5.tauPoly, S5.map_altExtendR φ]
    congr 1
    have : (fun i j k => φ (MvPolynomial.X none ^ (S5.kMax QM.T - QM.T.K i j k).toNat)) =
        fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : Fp m₁ m₂ m₃) := by
      funext i j k; rw [map_pow, hz, one_pow]
    rw [this]
  simp only [e]
  refine contract_one_eq_zero (fun a => ptF QM.T Q ξ (some a)) (fun l => ?_) v w
  obtain ⟨m, e, B, E, hBE, hord, hwrap, hdig, hU, hj, hR⟩ := hG l
  simp only [ptF, Option.elim_some]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a' _ => ?_
  rw [← Finset.mul_sum, ← map_sum]
  by_cases ha' : listOf a' = l
  · have hmv := gMat_mulVec_one e hq hQ B E hBE hord hwrap (n := k) (by rw [hR]; exact hk)
    have h1 := congrFun hmv ⟨a', ha'⟩
    rw [zpow_natCast, show zeta Q ^ k = ((ξ : ℂˣ) : ℂ) from rfl,
      ← gval_eq_gMat QM Q l e B E hdig hU hj ξ] at h1
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.zero_apply] at h1
      rw [Finset.sum_subtype (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l)
        (p := fun a => listOf a = l) (fun a => by simp)]
      rw [h1, map_zero, mul_zero]
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [gval, if_neg (fun h => ha' (h.trans (Finset.mem_filter.1 ha).2))], map_zero, mul_zero]

/-- the substitution as a ring homomorphism -/
def sigmaH (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* Lp :=
  (aeval (fun o => Option.elim o (LaurentPolynomial.T (Q : ℤ)) fun a =>
    ∑ a', LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃)
      (MvPolynomial.X a' : MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * gLaurent T Q a' a) :
    MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] Lp).toRingHom

theorem sigmaH_apply (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    sigmaH T Q f = substLaurent T Q f := rfl

theorem T_sub_C_ne_zero (c : Fp m₁ m₂ m₃) : (LaurentPolynomial.T 1 - LaurentPolynomial.C c : Lp) ≠ 0 := by
  intro h
  have := congrArg (fun f : Lp => f.coeff 1) h
  simp at this

/-- **`σ(G)` vanishes at `ξ = q^k`, `k < Q/4`**, when `pf(ω̃_e) = (z − 1)^{r−1} G`, `r ≥ 1` -/
theorem evL_subst_G (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    {k : ℕ} (hk : k < Q / 4) {r : ℕ} (hr : 1 ≤ r) (e : Fin (2 * r) → Idx m₁ m₂ m₃)
    (G : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hPG : pf ((S5.omegaPoly QM.T).submatrix e e) = (MvPolynomial.X none - 1) ^ (r - 1) * G) :
    evL (uF (Units.mk0 (zeta Q ^ k) (pow_ne_zero _ ((isPrimitiveRoot_zeta Q).ne_zero (NeZero.ne Q)))))
      (substLaurent QM.T Q G) = 0 := by
  classical
  set ξ : ℂˣ := Units.mk0 (zeta Q ^ k) (pow_ne_zero _ ((isPrimitiveRoot_zeta Q).ne_zero (NeZero.ne Q)))
  set ξ' : (Fp m₁ m₂ m₃)ˣ := uF ξ
  have hq := isPrimitiveRoot_zeta Q
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  set σ := sigmaH QM.T Q
  set M := ((S5.omegaPoly QM.T).submatrix e e).map σ
  have hM : ∀ i j, evL ξ' (M i j) = 0 := fun i j => evL_subst_omegaPoly QM Q hG hk (e i) (e j)
  choose M' hM' using fun i j => dvd_X_sub_of_eval ξ' (hM i j)
  set d : Lp := LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ' : Fp m₁ m₂ m₃)
  have hMs : M = d • Matrix.of M' := by ext i j; rw [hM' i j]; rfl
  have hpf : pf M = (LaurentPolynomial.T (Q : ℤ) - 1) ^ (r - 1) * σ G := by
    rw [pf_map, hPG, map_mul, map_pow, map_sub, map_one]
    congr 2
    rw [sigmaH_apply, substLaurent, aeval_X]; rfl
  rw [hMs, pf_smul, show 2 * r / 2 = r by omega] at hpf
  -- `T^Q − 1 = h (T − ξ)`
  set h : Lp := ∑ i ∈ Finset.range Q, LaurentPolynomial.T 1 ^ i *
    LaurentPolynomial.C (ξ' : Fp m₁ m₂ m₃) ^ (Q - 1 - i)
  have hξQ : (ξ' : Fp m₁ m₂ m₃) ^ Q = 1 := by
    rw [uF_val, ← map_pow]
    simp only [ξ, Units.val_mk0]
    rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow, map_one]
  have hfac : LaurentPolynomial.T (Q : ℤ) - 1 = h * d := by
    rw [Commute.geom_sum₂_mul (Commute.all _ _), ← map_pow, hξQ, map_one, T_pow, mul_one]
  have hevh : evL ξ' h ≠ 0 := by
    simp only [h, map_sum, map_mul, map_pow, evL, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C,
      zpow_one, RingHom.id_apply]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [← pow_add, show i + (Q - 1 - i) = Q - 1 by have := Finset.mem_range.1 hi; omega]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_ne_zero ?_ (pow_ne_zero _ (Units.ne_zero _))
    rw [← map_natCast (algebraMap ℂ (Fp m₁ m₂ m₃))]
    exact (map_ne_zero_iff _ (algebraMap ℂ (Fp m₁ m₂ m₃)).injective).2 (by exact_mod_cast hQ.ne')
  have hd : d ≠ 0 := T_sub_C_ne_zero _
  -- cancel `(T − ξ)^{r−1}`
  have key : d ^ (r - 1) * (h ^ (r - 1) * σ G) = d ^ (r - 1) * (d * pf (Matrix.of M')) := by
    rw [hfac, mul_pow] at hpf
    rw [show d ^ (r - 1) * (d * pf (Matrix.of M')) = d ^ r * pf (Matrix.of M') by
      rw [← mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]]
    rw [hpf]; ring
  have key2 := mul_left_cancel₀ (pow_ne_zero _ hd) key
  have hev := congrArg (evL ξ') key2
  rw [map_mul, map_mul, map_pow] at hev
  have hevd : evL ξ' d = 0 := by
    simp only [d, map_sub, evL, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, zpow_one,
      RingHom.id_apply, sub_self]
  rw [hevd, zero_mul] at hev
  exact (mul_eq_zero.1 hev).resolve_left (pow_ne_zero _ hevh)

end Circle.QC
