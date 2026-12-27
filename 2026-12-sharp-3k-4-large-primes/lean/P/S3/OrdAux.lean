import P.S3.OrdExtend
import P.S3.PolarStrong

/-!
# S3/OrdAux — bookkeeping for `OrdOne`: reductions, the projected chart, `t_l + α_l ≠ 0`, Taylor along `e_l`

* `ev_cong`: evaluating a polynomial at integral arguments is integral, congruent to the evaluation at the
  reductions;
* `poly_cong`: a polynomial of `ℂ[s,v,t]` is congruent to its reduction `red0`;
* `rRespE_ne_zero`: `t_l + α_l(π v) ≠ 0` (the shift `t_l ↦ t_l + 1` moves it by `1`);
* `dvd_sub_proj`: `u_l ∣ B − B(x − u_l(x) e_l)`;
* `atOne_ne_zero`: a Laurent-primitive `f` has `f(1, ·) ≠ 0`;
* `ordSub_eq`: on `f` involving only list `l`, `ordSub l = polarSubE`;
* `iota_omega`: `ι ω(z,x) = ω` in the projected chart.
-/

open MvPolynomial Circle

noncomputable section

namespace S3

namespace PV

variable {m₁ m₂ m₃ : ℕ}

local notation "v" => (val : Valuation (Ω _ _ _) _)

theorem val_C (c : ℂ) (hc : c ≠ 0) : val (algebraMap ℂ (Ω m₁ m₂ m₃) c) = 1 := by
  have : algebraMap ℂ (Ω m₁ m₂ m₃) c = φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (C c)) := by
    rw [IsScalarTower.algebraMap_apply ℂ (Kst m₁ m₂ m₃) (Ω m₁ m₂ m₃),
      IsScalarTower.algebraMap_apply ℂ (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃), MvPolynomial.algebraMap_eq]
  rw [this]; exact val_poly_unit (by simp [red0, hc])

theorem ψ_C (c : ℂ) : ψ (algebraMap ℂ (Kvt m₁ m₂ m₃) c) = algebraMap ℂ (Ω m₁ m₂ m₃) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃), RingHom.comp_apply, emb_alg,
    MvPolynomial.algebraMap_eq, rename_C, IsScalarTower.algebraMap_apply ℂ (Kst m₁ m₂ m₃) (Ω m₁ m₂ m₃),
    IsScalarTower.algebraMap_apply ℂ (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃), MvPolynomial.algebraMap_eq]

/-- products of congruences -/
theorem mul_cong {a a' b b' : Ω m₁ m₂ m₃} (ha : val a ≤ 1) (hb' : val b' ≤ 1)
    (h1 : val (a - a') < 1) (h2 : val (b - b') < 1) : val (a * b - a' * b') < 1 := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc val a * val (b - b') ≤ 1 * val (b - b') := mul_le_mul' ha le_rfl
      _ = val (b - b') := one_mul _
      _ < 1 := h2
  · rw [map_mul]
    calc val (a - a') * val b' ≤ val (a - a') * 1 := mul_le_mul' le_rfl hb'
      _ = val (a - a') := mul_one _
      _ < 1 := h1

theorem int_of_cong {a b : Ω m₁ m₂ m₃} (hb : val b ≤ 1) (h : val (a - b) < 1) : val a ≤ 1 := by
  have : a = (a - b) + b := by ring
  rw [this]; exact le_trans (Valuation.map_add _ _ _) (max_le h.le hb)

/-- **evaluation at congruent integral arguments** -/
theorem ev_cong (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) {z : Ω m₁ m₂ m₃} {w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃}
    {zb : Kvt m₁ m₂ m₃} {wb : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃}
    (hz' : val (z - ψ zb) < 1) (hw' : ∀ a, val (w a - ψ (wb a)) < 1) :
    val (evΩ f z w - ψ (aeval (fun o => Option.elim o zb wb) f)) < 1 := by
  have hz : val z ≤ 1 := int_of_cong (val_ψ_le _) hz'
  have hw : ∀ a, val (w a) ≤ 1 := fun a => int_of_cong (val_ψ_le _) (hw' a)
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [evΩ, aeval_C, aeval_C, ψ_C, sub_self, map_zero]; exact zero_lt_one
  | add p q hp hq =>
    rw [evΩ, map_add, map_add, map_add]
    have e : aeval (fun o => Option.elim o z w) p + aeval (fun o => Option.elim o z w) q -
        (ψ (aeval (fun o => Option.elim o zb wb) p) + ψ (aeval (fun o => Option.elim o zb wb) q)) =
        (evΩ p z w - ψ (aeval (fun o => Option.elim o zb wb) p)) +
        (evΩ q z w - ψ (aeval (fun o => Option.elim o zb wb) q)) := by rw [evΩ, evΩ]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hp hq)
  | mul_X p o hp =>
    rw [evΩ, map_mul, map_mul, map_mul, aeval_X, aeval_X]
    have hpi : val (evΩ p z w) ≤ 1 := int_of_cong (val_ψ_le _) hp
    rcases o with _ | a
    · exact mul_cong hpi (val_ψ_le _) hp hz'
    · exact mul_cong hpi (val_ψ_le _) hp (hw' a)

/-- a polynomial is congruent to its reduction -/
theorem poly_cong (p : Rst m₁ m₂ m₃) :
    val (φ (algebraMap _ (Kst m₁ m₂ m₃) p) - ψ (algebraMap _ (Kvt m₁ m₂ m₃) (red0 p))) < 1 := by
  rw [RingHom.comp_apply, emb_alg, ← map_sub, ← map_sub]
  exact val_poly_lt (by rw [map_sub, red0_rename, sub_self])

/-! ## `t_l + α_l ≠ 0` -/

/-- the shift `t_l ↦ t_l + 1` -/
def shiftP (l : Fin 3) (e : ℂ) : Rvt m₁ m₂ m₃ →ₐ[ℂ] Rvt m₁ m₂ m₃ :=
  aeval fun o => match o with
    | Sum.inl a => X (Sum.inl a)
    | Sum.inr k => if k = l then X (Sum.inr k) + C e else X (Sum.inr k)

theorem shiftP_comp (l : Fin 3) (e e' : ℂ) (p : Rvt m₁ m₂ m₃) :
    shiftP l e (shiftP l e' p) = shiftP l (e + e') p := by
  have : (shiftP l e).comp (shiftP l e') = (shiftP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l (e + e')) := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with a | k
    · simp [shiftP]
    · by_cases hk : k = l
      · simp [shiftP, hk, map_add]; ring
      · simp [shiftP, hk]
  exact congrArg (fun F => F p) this

theorem shiftP_zero (l : Fin 3) (p : Rvt m₁ m₂ m₃) : shiftP l 0 p = p := by
  have : (shiftP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l 0) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with a | k
    · simp [shiftP]
    · by_cases hk : k = l <;> simp [shiftP, hk]
  rw [this]; rfl

theorem shiftP_injective (l : Fin 3) : Function.Injective (shiftP (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l 1) := by
  intro p q h
  have := congrArg (shiftP l (-1)) h
  rwa [shiftP_comp, shiftP_comp, neg_add_cancel, shiftP_zero, shiftP_zero] at this

/-- the shift on `ℂ(v,t)` -/
def shiftK (l : Fin 3) : Kvt m₁ m₂ m₃ →+* Kvt m₁ m₂ m₃ :=
  IsFractionRing.lift (A := Rvt m₁ m₂ m₃)
    (g := (algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)).comp (shiftP l 1).toRingHom)
    ((IsFractionRing.injective _ _).comp (shiftP_injective l))

theorem shiftK_alg (l : Fin 3) (p : Rvt m₁ m₂ m₃) :
    shiftK l (algebraMap _ _ p) = algebraMap _ (Kvt m₁ m₂ m₃) (shiftP l 1 p) :=
  IsFractionRing.lift_algebraMap _ p

/-- **`t_l + α_l(π v) ≠ 0`** -/
theorem rRespE_ne_zero (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) :
    rRespE T Rsp l ≠ 0 := by
  intro h
  -- every `v`-polynomial is fixed by the shift
  have hfix : ∀ p : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, (∀ c ∈ p.support, ∀ k, c (Sum.inr k) = 0) →
      shiftP l 1 p = p := by
    intro p hp
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply p]
    simp only [shiftP, MvPolynomial.aeval_def]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    rcases i with a | k
    · simp [shiftP]
    · exact absurd (hp c (MvPolynomial.mem_support_iff.2 hc) k) (Finsupp.mem_support_iff.1 hi)
  have hvv : ∀ q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, ∀ (vv : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ),
      (∀ a, shiftP l 1 (vv a) = vv a) → shiftP l 1 (aeval vv q) = aeval vv q := by
    intro q vv hv
    rw [comp_aeval_apply]; refine congrArg (fun g => aeval g q) ?_; funext a; exact hv a
  have hX : ∀ a, shiftP l 1 (X (Sum.inl a) : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) = X (Sum.inl a) :=
    fun a => by simp [shiftP]
  let vv : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun a =>
    X (Sum.inl a) - (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b)) *
      C (eVec (listOf a) a)
  have hvvfix : ∀ a, shiftP l 1 (vv a) = vv a := fun a => by
    simp only [vv, map_sub, map_mul, map_sum, hX, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    simp [shiftP]
  have sX : shiftP l 1 (X (Sum.inr l) : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) = X (Sum.inr l) + C 1 := by
    simp [shiftP]
  have sC : ∀ c : ℂ, shiftP l 1 (C c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) = C c := fun c => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hvv' : ∀ q, shiftP l 1 (aeval (fun a => X (Sum.inl a) - (∑ b ∈ Finset.univ.filter
      (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b)) * C (eVec (listOf a) a)) q) =
      aeval (fun a => X (Sum.inl a) - (∑ b ∈ Finset.univ.filter
      (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b)) * C (eVec (listOf a) a)) q :=
    fun q => hvv q _ hvvfix
  have key : shiftK l (rRespE T Rsp l) = rRespE T Rsp l + 1 := by
    simp only [rRespE, map_add, map_sub, map_div₀, map_sum, map_mul, shiftK_alg, sX, sC, hvv', hX,
      map_one, C_1]
    ring
  rw [h, map_zero, zero_add] at key
  exact zero_ne_one key

/-! ## Taylor along `e_l` -/

/-- `B(x − u_l(x) e_l)` -/
def projL (l : Fin 3) : MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  aeval fun a => X a - uPoly l * C (eVec l a)

theorem dvd_sub_proj (l : Fin 3) (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : uPoly l ∣ B - projL l B := by
  let I := Ideal.span {uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l}
  have : (Ideal.Quotient.mkₐ ℂ I).comp (projL l) = Ideal.Quotient.mkₐ ℂ I := by
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, projL, aeval_X, map_sub, map_mul]
    have hu : Ideal.Quotient.mk I (uPoly l) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
    rw [Ideal.Quotient.mkₐ_eq_mk, hu, zero_mul, sub_zero]
  have h := congrArg (fun F => F B) this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  exact h.symm

/-! ## `f(1, ·) ≠ 0` -/

theorem atOne_eq_eval (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    atOne f = Polynomial.eval 1 (optionEquivLeft ℂ (Idx m₁ m₂ m₃) f) := by
  have : (aeval (fun o => Option.elim o 1 X) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] _) =
      ((Polynomial.aeval (1 : MvPolynomial (Idx m₁ m₂ m₃) ℂ)).restrictScalars ℂ).comp
        (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o; rcases o with _ | a
    · simp [optionEquivLeft_X_none]
    · simp [optionEquivLeft_X_some]
  rw [atOne, this]
  simp [Polynomial.coe_aeval_eq_eval]

theorem atOne_ne_zero {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : LaurentPrimitive f) : atOne f ≠ 0 := by
  intro h
  rw [atOne_eq_eval] at h
  have hd : (Polynomial.X - Polynomial.C 1) ∣ optionEquivLeft ℂ (Idx m₁ m₂ m₃) f :=
    Polynomial.dvd_iff_isRoot.2 h
  apply hf.2 1 one_ne_zero
  obtain ⟨q, hq⟩ := hd
  refine ⟨(optionEquivLeft ℂ (Idx m₁ m₂ m₃)).symm q, ?_⟩
  apply (optionEquivLeft ℂ (Idx m₁ m₂ m₃)).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, hq, map_sub, optionEquivLeft_X_none, map_one]
  simp

/-! ## the two charts agree on `f_l`; `ω` in the chart -/

theorem ordSub_eq {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f) :
    ordSub l f = polarSubE f := by
  simp only [ordSub, polarSubE, MvPolynomial.aeval_def]
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  rcases i with _ | a
  · rfl
  · have hl := hf c (MvPolynomial.mem_support_iff.2 hc) a (Finsupp.mem_support_iff.1 hi)
    simp only [Option.elim]
    rw [hl]

theorem iota_omega (T : Trio m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) :
    ι (omegaGen T a b) = contract (T.tauZ zsE) xsE a b := by
  simp only [omegaGen, contract, map_sum, map_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tauZ_map, ι_genPt, ι_genPt]
  rfl

theorem rank_chart (T : Trio m₁ m₂ m₃) :
    (contract (T.tauZ zsE) xsE).rank = (omegaGen T).rank := by
  have : contract (T.tauZ (zsE : Kst m₁ m₂ m₃)) xsE = (omegaGen T).map ι := by
    ext a b; rw [Matrix.map_apply, iota_omega]
  rw [this, S45.rank_map_field]

end PV

end S3
