import P.S3.PolarBRank
import P.S3.PolarBIdem
import Mathlib.RingTheory.Etale.Kaehler

/-!
# S3/PolarBDeriv — `∂/∂t_l` on `ℂ(v,t)`, and the reduced operator `B₀ = M̄_J⁻¹ (ι_{re} J)_J`

* `exists_dt`: derivations `D_l` of `ℂ(v,t)` extending `∂/∂t_l` (the localization `ℂ[v,t] → ℂ(v,t)` is
  formally étale; as `S45.exists_pdExt`);
* `dt_rResp`: `D_l r_m = δ_{lm}` (`r_m = t_m + α_m(π v)`); `dt_Mbar`: `D_l M̄ = ι_{e_l} J`;
* **`B0_idem`**: for `k` with `M̄ k = 0` and list sums `r`, and a principal block `J` with `det M̄_J ≠ 0` and
  `|J| = rank M̄`, the matrix `B₀ = M̄_J⁻¹ (ι_k J)_J` is idempotent of rank two. Proof: `idem_B0` with `Y e_l = D_l k`
  (differentiate `M̄ k = 0`: `M̄ D_l k = −(ι_{e_l} J) k = ι_k J e_l`), and the kernel sums of `M̄`
  (`kernel_sums`, the line response).
-/

open MvPolynomial Circle Matrix

noncomputable section

namespace S3.PB

open PV PII PI

variable {m₁ m₂ m₃ : ℕ}

local notation "Ks" => Kst m₁ m₂ m₃
local notation "Kv" => Kvt m₁ m₂ m₃
local notation "Rv" => Rvt m₁ m₂ m₃

/-! ## the derivations -/

instance etale_poly_Kvt : Algebra.FormallyEtale Rv Kv :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

theorem exists_dt : ∃ Dt : Fin 3 → Derivation ℂ Kv Kv,
    ∀ l (p : Rv), Dt l (algebraMap Rv Kv p) = algebraMap Rv Kv (pderiv (Sum.inr l) p) := by
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale ℂ Rv Kv
  let δ : Fin 3 → Derivation ℂ Rv Kv := fun l => (Algebra.linearMap Rv Kv).compDer (pderiv (Sum.inr l))
  refine ⟨fun l => (hb.lift (δ l).liftKaehlerDifferential).compDer (KaehlerDifferential.D ℂ Kv), fun l p => ?_⟩
  show (hb.lift (δ l).liftKaehlerDifferential) (KaehlerDifferential.D ℂ Kv (algebraMap Rv Kv p)) = _
  rw [← KaehlerDifferential.map_D ℂ ℂ Rv Kv, hb.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
  rfl

section D

/-- `Dt` extends `∂/∂t_l` -/
def DtExt (Dt : Fin 3 → Derivation ℂ (Kvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)) : Prop :=
  ∀ l (p : Rvt m₁ m₂ m₃), Dt l (algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) p) =
    algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (pderiv (Sum.inr l) p)

variable {Dt : Fin 3 → Derivation ℂ (Kvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)}

theorem dt_aeval_v (hDt : DtExt Dt) (l : Fin 3) (vv : Idx m₁ m₂ m₃ → Rv) (hv : ∀ a, pderiv (Sum.inr l) (vv a) = 0)
    (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Dt l (algebraMap Rv Kv (aeval vv p)) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C vv c, ← IsScalarTower.algebraMap_apply ℂ Rv Kv c, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add (aeval (R := ℂ) vv), map_add (algebraMap Rv Kv), map_add (Dt l), hp, hq, add_zero]
  | mul_X p a hp =>
    rw [map_mul (aeval (R := ℂ) vv), aeval_X, map_mul (algebraMap Rv Kv), Derivation.leibniz, hp, hDt, hv, map_zero,
      smul_zero, smul_zero, add_zero]

theorem dt_div_zero (l : Fin 3) {a b : Kv} (ha : Dt l a = 0) (hb : Dt l b = 0) : Dt l (a / b) = 0 := by
  rcases eq_or_ne b 0 with hb0 | hb0
  · rw [hb0, div_zero, map_zero]
  have h := (Dt l).leibniz (a / b) b
  rw [div_mul_cancel₀ _ hb0, ha, hb, smul_zero, zero_add, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left hb0

theorem pderiv_vv (l : Fin 3) (a : Idx m₁ m₂ m₃) :
    pderiv (Sum.inr l) (X (Sum.inl a) - (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
      X (Sum.inl b)) * C (eVec (listOf a) a) : Rv) = 0 := by
  simp [pderiv_X, Pi.single_apply]

/-- `D_l r_m = δ_{lm}` -/
theorem dt_rResp (hDt : DtExt Dt) (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (l m : Fin 3) :
    Dt l (rRespE T Rsp m) = if l = m then 1 else 0 := by
  have hv := pderiv_vv (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l
  simp only [rRespE]
  rw [map_sub, map_add, hDt, dt_div_zero l (dt_aeval_v hDt l _ hv _) (dt_aeval_v hDt l _ hv _),
    map_sum]
  rw [Finset.sum_eq_zero fun a _ => by
    rw [← map_mul, hDt]
    simp [pderiv_X, Pi.single_apply]]
  simp only [pderiv_X, Pi.single_apply, Sum.inr.injEq, add_zero, sub_zero]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- `D_l M̄_{ab} = (ι_{e_l} J)_{ab}` -/
theorem dt_Mbar (hDt : DtExt Dt) (T : Trio m₁ m₂ m₃) (l : Fin 3) (a b : Idx m₁ m₂ m₃) :
    Dt l (MbK T a b) = contract Jform (fun u => algebraMap ℂ Kv (eVec l u)) a b := by
  show Dt l (algebraMap Rv Kv (Mbar T a b)) = _
  rw [hDt, contract, Mbar, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hpi : pderiv (Sum.inr l) (piV u : Rv) = 0 := by
    rw [piV, red0_polarSubE]; exact pderiv_vv l u
  rw [map_add, Derivation.leibniz, Derivation.leibniz, hpi, teP, Derivation.leibniz]
  simp only [pderiv_C, pderiv_X, smul_zero, zero_add, add_zero, smul_eq_mul, Pi.single_apply, Sum.inr.injEq]
  rw [← map_C_altE (F := Kv)]
  split_ifs with h
  · subst h
    simp [algC_Kvt, mul_comm]
  · have he : eVec l u = 0 := by
      rcases u with i | i | i <;> fin_cases l <;> simp_all [eVec, listOf]
    simp [he]

end D

/-! ## `J`-function facts -/

theorem Jform_swap13 {F : Type*} [Field F] (u a b : Idx m₁ m₂ m₃) :
    (Jform : Idx m₁ m₂ m₃ → _ → _ → F) u a b = -Jform b a u := by
  rcases u with i | i | i <;> rcases a with j | j | j <;> rcases b with k | k | k <;> simp [Jform, altExtend]

theorem Jform_list3 {F : Type*} [Field F] (c a u b : Idx m₁ m₂ m₃) (h : listOf u = listOf b) :
    (Jform : Idx m₁ m₂ m₃ → _ → _ → F) c a u = Jform c a b := by
  rcases c with i | i | i <;> rcases a with j | j | j <;> rcases u with k | k | k <;>
    rcases b with k' | k' | k' <;> simp_all [Jform, altExtend, listOf]

theorem sum_eVec_univ {l : Fin 3} (hm : ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    ∑ u : Idx m₁ m₂ m₃, eVec l u = 1 := by
  obtain ⟨a₀, ha₀⟩ := hm
  rw [← sum_eVec ha₀, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Idx m₁ m₂ m₃ => listOf u = l)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun u => ¬ listOf u = l) fun u hu => by
    have := (Finset.mem_filter.1 hu).2
    rcases u with i | i | i <;> fin_cases l <;> simp_all [eVec, listOf], add_zero]

/-- `Σ_u e_{l(b)}(u) J(c,a,u) = J(c,a,b)` -/
theorem sum_eVec_J3 {F : Type*} [Field F] [Algebra ℂ F] (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (c a b : Idx m₁ m₂ m₃) :
    ∑ u, algebraMap ℂ F (eVec (listOf b) u) * (Jform : Idx m₁ m₂ m₃ → _ → _ → F) c a u = Jform c a b := by
  have : ∀ u, algebraMap ℂ F (eVec (listOf b) u) * (Jform : Idx m₁ m₂ m₃ → _ → _ → F) c a u =
      algebraMap ℂ F (eVec (listOf b) u) * Jform c a b := fun u => by
    by_cases h : listOf u = listOf b
    · rw [Jform_list3 c a u b h]
    · have he : eVec (listOf b) u = 0 := by
        rcases u with i | i | i <;> rcases b with j | j | j <;> simp_all [eVec, listOf]
      rw [he, map_zero, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun u _ => this u, ← Finset.sum_mul, ← map_sum, sum_eVec_univ (hm _), map_one, one_mul]

end S3.PB
