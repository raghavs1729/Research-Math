import P.QC.QSRho
import P.QC.QSLin

/-!
# QC/QSHyp — the hypotheses of `approx_core` for `ρ` at a point of `𝒮`

* `ev ∘ ρ = ρ̄ ∘ red0` with `ρ̄ : ℂ[v,t] → ℂ[P]` linear (`v ↦ G(ξ)ᵗP`, `t ↦ τᵗP`);
* `θ` (`v ↦ πv + s t e`): idempotent, `ρ ∘ θ = ρ`, fixes the image of `polarSubE`;
* `κ : ℂ[P] → ℂ[v,t]` from `proj_inverse`: `ρ̄ ∘ κ = id`, `κ ∘ ρ̄ = red0 ∘ θ`;
* density (`hdens`) and divisibility (`hdiv`).
-/

open MvPolynomial Circle Circle.QC S3 QBun

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

namespace QSums

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Fq" => Fp m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "A" => MvPolynomial (SV m₁ m₂ m₃) ℂ
local notation "A0" => MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ
local notation "PP" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-! ## the kernel of `red0` -/

theorem red0_C' (c : ℂ) : red0 (C c : A) = C c := by
  rw [red0, aeval_C]; rfl

theorem red0_none : red0 (X none : A) = 0 := by rw [red0, aeval_X]; rfl

theorem red0_some (i : Idx m₁ m₂ m₃ ⊕ Fin 3) : red0 (X (some i) : A) = X i := by rw [red0, aeval_X]; rfl

theorem red0_rename' (p : A0) : red0 (rename some p : A) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [rename_C, red0_C']
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, red0_some]

theorem red0_decomp (g : A) : ∃ q : A, g = rename some (red0 g) + X none * q := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨0, by rw [red0_C', rename_C, mul_zero, add_zero]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    rw [map_add, map_add, mul_add]
    calc p + q = (rename some (red0 p) + X none * a) + (rename some (red0 q) + X none * b) := by rw [← ha, ← hb]
      _ = _ := by ring
  | mul_X p o hp =>
    obtain ⟨a, ha⟩ := hp
    rcases o with _ | i
    · exact ⟨p, by rw [map_mul, red0_none, mul_zero, map_zero, zero_add, mul_comm]⟩
    · refine ⟨a * X (some i), ?_⟩
      rw [map_mul, red0_some, map_mul, rename_X]
      calc p * X (some i) = (rename some (red0 p) + X none * a) * X (some i) := by rw [← ha]
        _ = _ := by ring

theorem dvd_of_red0 {g : A} (h : red0 g = 0) : (X none : A) ∣ g := by
  obtain ⟨q, hq⟩ := red0_decomp g
  rw [h, map_zero, zero_add] at hq
  exact ⟨q, hq⟩

theorem red0_of_dvd {g : A} (h : (X none : A) ∣ g) : red0 g = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, red0_none, zero_mul]

/-! ## `θ` -/

/-- `θ : v ↦ πv + s t e` -/
def theta : MvPolynomial (SV m₁ m₂ m₃) ℂ →+* MvPolynomial (SV m₁ m₂ m₃) ℂ :=
  (aeval (fun o : SV m₁ m₂ m₃ => match o with
    | none => (X none : A)
    | some (Sum.inl a) => polarSubE (X (some a) : SZ)
    | some (Sum.inr l) => X (some (Sum.inr l))) : A →ₐ[ℂ] A).toRingHom

theorem theta_C (c : ℂ) : theta (C c : A) = C c := by
  rw [theta, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem theta_none : theta (X none : A) = X none := by
  rw [theta, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]

theorem theta_inl (a : Idx m₁ m₂ m₃) : theta (X (some (Sum.inl a)) : A) = polarSubE (X (some a) : SZ) := by
  rw [theta, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]

theorem theta_inr (l : Fin 3) : theta (X (some (Sum.inr l)) : A) = X (some (Sum.inr l)) := by
  rw [theta, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]

theorem polarSubE_X (a : Idx m₁ m₂ m₃) : polarSubE (X (some a) : SZ) = X (some (Sum.inl a)) +
    (X none * X (some (Sum.inr (listOf a))) -
      ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (some (Sum.inl b))) *
        C (eVec (listOf a) a) := by
  rw [polarSubE, aeval_X]

theorem sum_theta (a : Idx m₁ m₂ m₃) :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), theta (X (some (Sum.inl b)) : A) =
      X none * X (some (Sum.inr (listOf a))) := by
  have e : ∀ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
      theta (X (some (Sum.inl b)) : A) = X (some (Sum.inl b)) +
        (X none * X (some (Sum.inr (listOf a))) -
          ∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = listOf a), X (some (Sum.inl b'))) *
            C (eVec (listOf a) b) := by
    intro b hb
    rw [theta_inl, polarSubE_X, (Finset.mem_filter.1 hb).2]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, S3.sum_eVec rfl, map_one]
  ring

theorem theta_theta (g : A) : theta (theta g) = theta g := by
  have h : (theta (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp theta = theta := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · rw [RingHom.comp_apply, theta_C, theta_C]
    · rw [RingHom.comp_apply]
      rcases o with _ | a | l
      · rw [theta_none, theta_none]
      · rw [theta_inl, polarSubE_X, map_add, map_mul, map_sub, map_mul, map_sum, sum_theta, theta_none,
          theta_inr, sub_self, zero_mul, add_zero, theta_inl, polarSubE_X]
      · rw [theta_inr, theta_inr]
  exact congrFun (congrArg DFunLike.coe h) g

theorem theta_polarSubE (f : SZ) : theta (polarSubE f) = polarSubE f := by
  have h : (theta (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp (polarSubE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom =
      (polarSubE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, theta_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rcases o with _ | a
      · rw [polarSubE, aeval_X, map_add, map_one, theta_none]
      · rw [← theta_inl, theta_theta]
  exact congrFun (congrArg DFunLike.coe h) f

section Pt

variable (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (r : ℕ)

theorem rho_theta (hG : ∀ l, ListGrid QM Q l) (hr : r < Q / 4) (g : A) :
    rho QM Q r (theta g) = rho QM Q r g := by
  have h : (rho QM Q r).comp theta = rho QM Q r := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · rw [RingHom.comp_apply, theta_C]
    · rw [RingHom.comp_apply]
      rcases o with _ | a | l
      · rw [theta_none]
      · rw [theta_inl, rho_polarSubE QM Q r hG hr, rho_X, substLaurent, aeval_X]; rfl
      · rw [theta_inr]
  exact congrFun (congrArg DFunLike.coe h) g

/-! ## `ρ̄` -/

/-- the grid matrix at `ξ` -/
def Gam (a' a : Idx m₁ m₂ m₃) : ℂ := QM.T.gAt Q (fun _ => true) r a' a

/-- the derivative of the list sums at `ξ`, divided by `Q ξ^{Q−1}` -/
def tau (a' : Idx m₁ m₂ m₃) (l : Fin 3) : ℂ := evL (zc Q r) (q0 QM Q r a' l) / evL (zc Q r) (h0 Q r)

/-- `ρ̄ : ℂ[v,t] → ℂ[P]` -/
def rhobar : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ →+* MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  (aeval (Sum.elim (fun a => ∑ a', (X a' : PP) * C (Gam QM Q r a' a))
    (fun l => ∑ a', (X a' : PP) * C (tau QM Q r a' l))) : A0 →ₐ[ℂ] PP).toRingHom

theorem rhobar_C (c : ℂ) : rhobar QM Q r (C c) = C c := by
  rw [rhobar, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; rfl

theorem rhobar_inl (a : Idx m₁ m₂ m₃) :
    rhobar QM Q r (X (Sum.inl a)) = ∑ a', (X a' : PP) * C (Gam QM Q r a' a) := by
  rw [rhobar, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]; rfl

theorem rhobar_inr (l : Fin 3) :
    rhobar QM Q r (X (Sum.inr l)) = ∑ a', (X a' : PP) * C (tau QM Q r a' l) := by
  rw [rhobar, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]; rfl

theorem alg_C (c : ℂ) : algebraMap PP Fq (C c) = algebraMap ℂ Fq c := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- **`ev ∘ ρ = ρ̄ ∘ red0`** -/
theorem ev_rho (g : A) : ev Q r (rho QM Q r g) = algebraMap PP Fq (rhobar QM Q r (red0 g)) := by
  have h : (ev Q r).comp (rho QM Q r) =
      ((algebraMap PP Fq).comp (rhobar QM Q r)).comp (red0 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [rho_C, ev_io, red0_C', rhobar_C, alg_C]
      exact QC2.evS_C Q r _
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rcases o with _ | a | l
      · rw [rho_X, gen, ev_piO, red0_none, map_zero, map_zero]
      · rw [rho_X, gen, ev_io, red0_some, rhobar_inl, map_sum, map_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [map_mul, map_mul, QC2.evS_C, QC2.evS_gLaurent, alg_C, Gam]
      · rw [rho_X, gen, map_mul, ev_io, ev_hinv, red0_some, rhobar_inr, map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [map_mul, map_mul, QC2.evS_C, evS_jj, alg_C, tau, map_div₀, div_eq_mul_inv, mul_assoc]
  exact congrFun (congrArg DFunLike.coe h) g

/-! ## `κ` -/

variable (μ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (ν : Matrix (Idx m₁ m₂ m₃) (Fin 3) ℂ)

/-- `κ : ℂ[P] → ℂ[v,t]` -/
def kappa : MvPolynomial (Idx m₁ m₂ m₃) ℂ →+* MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ :=
  (aeval (fun a' => ∑ b, (C (μ a' b) : A0) * X (Sum.inl b) + ∑ l, (C (ν a' l) : A0) * X (Sum.inr l)) :
    PP →ₐ[ℂ] A0).toRingHom

theorem kappa_C (c : ℂ) : kappa μ ν (C c) = C c := by
  rw [kappa, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; rfl

theorem kappa_X (a' : Idx m₁ m₂ m₃) : kappa μ ν (X a') =
    ∑ b, (C (μ a' b) : A0) * X (Sum.inl b) + ∑ l, (C (ν a' l) : A0) * X (Sum.inr l) := by
  rw [kappa, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]

theorem rhobar_kappa
    (h1 : ∀ b a', ∑ a, Gam QM Q r b a * μ a' a + ∑ l, tau QM Q r b l * ν a' l = if a' = b then 1 else 0)
    (p : PP) : rhobar QM Q r (kappa μ ν p) = p := by
  classical
  have h : (rhobar QM Q r).comp (kappa μ ν) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a' => ?_)
    · rw [RingHom.comp_apply, kappa_C, rhobar_C]; rfl
    · rw [RingHom.comp_apply, RingHom.id_apply, kappa_X, map_add, map_sum, map_sum]
      have ea : ∀ b, rhobar QM Q r ((C (μ a' b) : A0) * X (Sum.inl b)) =
          ∑ c, (X c : PP) * C (Gam QM Q r c b * μ a' b) := by
        intro b
        rw [map_mul, rhobar_C, rhobar_inl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [map_mul]; ring
      have el : ∀ l, rhobar QM Q r ((C (ν a' l) : A0) * X (Sum.inr l)) =
          ∑ c, (X c : PP) * C (tau QM Q r c l * ν a' l) := by
        intro l
        rw [map_mul, rhobar_C, rhobar_inr, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [map_mul]; ring
      have s1 : ∑ b, ∑ c, (X c : PP) * C (Gam QM Q r c b * μ a' b) =
          ∑ c, (X c : PP) * C (∑ b, Gam QM Q r c b * μ a' b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => by rw [map_sum, Finset.mul_sum]
      have s2 : ∑ l, ∑ c, (X c : PP) * C (tau QM Q r c l * ν a' l) =
          ∑ c, (X c : PP) * C (∑ l, tau QM Q r c l * ν a' l) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => by rw [map_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun b _ => ea b, Finset.sum_congr rfl fun l _ => el l, s1, s2,
        ← Finset.sum_add_distrib, Finset.sum_eq_single a']
      · rw [← mul_add, ← map_add, h1 a' a', if_pos rfl, map_one, mul_one]
      · intro c _ hc
        rw [← mul_add, ← map_add, h1 c a', if_neg (Ne.symm hc), map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact congrFun (congrArg DFunLike.coe h) p

theorem kappa_lin (c : Idx m₁ m₂ m₃ → ℂ) : kappa μ ν (∑ x, (X x : PP) * C (c x)) =
    ∑ b, (C (∑ x, μ x b * c x) : A0) * X (Sum.inl b) + ∑ l, (C (∑ x, ν x l * c x) : A0) * X (Sum.inr l) := by
  have e : ∀ x, kappa μ ν ((X x : PP) * C (c x)) =
      ∑ b, (C (μ x b * c x) : A0) * X (Sum.inl b) + ∑ l, (C (ν x l * c x) : A0) * X (Sum.inr l) := by
    intro x
    rw [map_mul, kappa_X, kappa_C, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  rw [map_sum, Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [map_sum, Finset.sum_mul]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [map_sum, Finset.sum_mul]

theorem kappa_rhobar
    (h2 : ∀ a b, ∑ a', μ a' b * Gam QM Q r a' a =
      (if a = b then 1 else 0) - (if listOf a = listOf b then eVec (listOf a) a else 0))
    (h3 : ∀ a l, ∑ a', ν a' l * Gam QM Q r a' a = 0)
    (h4 : ∀ b l, ∑ a', μ a' b * tau QM Q r a' l = 0)
    (h5 : ∀ l l', ∑ a', ν a' l' * tau QM Q r a' l = if l = l' then 1 else 0)
    (g : A0) : kappa μ ν (rhobar QM Q r g) = red0 (theta (rename some g : A)) := by
  classical
  have h : (kappa μ ν).comp (rhobar QM Q r) =
      ((red0 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).toRingHom.comp theta).comp
        (rename (some : (Idx m₁ m₂ m₃ ⊕ Fin 3) → SV m₁ m₂ m₃)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun o => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [rhobar_C, kappa_C, rename_C, theta_C, red0_C']
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rcases o with a | l
      · rw [rename_X, theta_inl, polarSubE_X, rhobar_inl, kappa_lin, map_add, map_mul, map_sub, map_mul,
          map_sum, red0_none, zero_mul, zero_sub, red0_some, red0_C']
        simp only [red0_some, h2, h3, map_zero, zero_mul, Finset.sum_const_zero, add_zero, map_sub, sub_mul,
          Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb), map_zero, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, map_one, one_mul, neg_mul, ← sub_eq_add_neg]
        congr 1
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : listOf b = listOf a
        · rw [if_pos hb, if_pos hb.symm]; ring
        · rw [if_neg hb, if_neg (fun h => hb h.symm), map_zero, zero_mul, zero_mul]
      · rw [rename_X, theta_inr, red0_some, rhobar_inr, kappa_lin]
        simp only [h4, h5, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single l (fun b _ hb => by rw [if_neg (Ne.symm hb), map_zero, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, map_one, one_mul]
  exact congrFun (congrArg DFunLike.coe h) g

/-! ## density and divisibility -/

theorem hdens
    (h1 : ∀ b a', ∑ a, Gam QM Q r b a * μ a' a + ∑ l, tau QM Q r b l * ν a' l = if a' = b then 1 else 0)
    (b : OO m₁ m₂ m₃ Q r) :
    ∃ f D : A, ¬ piO Q r ∣ rho QM Q r D ∧ piO Q r ∣ rho QM Q r D * b - rho QM Q r f := by
  have hds : ∃ x y : PP, y ∈ nonZeroDivisors PP ∧ algebraMap PP Fq x / algebraMap PP Fq y = ev Q r b :=
    IsFractionRing.div_surjective _ _
  obtain ⟨N₀, D₀, hD, hc⟩ := hds
  have hD0 : algebraMap PP Fq D₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective PP Fq)).2 (nonZeroDivisors.ne_zero hD)
  refine ⟨rename some (kappa μ ν N₀), rename some (kappa μ ν D₀), ?_, ?_⟩
  · rw [piO_dvd_iff, ev_rho, red0_rename', rhobar_kappa QM Q r μ ν h1]
    exact hD0
  · rw [piO_dvd_iff, map_sub, map_mul, ev_rho, ev_rho, red0_rename', red0_rename',
      rhobar_kappa QM Q r μ ν h1, rhobar_kappa QM Q r μ ν h1, ← hc, mul_div_cancel₀ _ hD0, sub_self]

theorem hdiv
    (h2 : ∀ a b, ∑ a', μ a' b * Gam QM Q r a' a =
      (if a = b then 1 else 0) - (if listOf a = listOf b then eVec (listOf a) a else 0))
    (h3 : ∀ a l, ∑ a', ν a' l * Gam QM Q r a' a = 0)
    (h4 : ∀ b l, ∑ a', μ a' b * tau QM Q r a' l = 0)
    (h5 : ∀ l l', ∑ a', ν a' l' * tau QM Q r a' l = if l = l' then 1 else 0)
    (g : A) (hθ : theta g = g) (hπ : piO Q r ∣ rho QM Q r g) : (X none : A) ∣ g := by
  have e := (piO_dvd_iff Q r _).1 hπ
  rw [ev_rho] at e
  have e2 : rhobar QM Q r (red0 g) = 0 := IsFractionRing.injective PP Fq (e.trans (map_zero _).symm)
  have e3 := kappa_rhobar QM Q r μ ν h2 h3 h4 h5 (red0 g)
  rw [e2, map_zero] at e3
  obtain ⟨q, hq⟩ := red0_decomp g
  have e4 : red0 (theta g) = red0 (theta (rename some (red0 g) : A)) := by
    conv_lhs => rw [hq]
    rw [map_add, map_mul, theta_none, map_add, map_mul, red0_none, zero_mul, add_zero]
  apply dvd_of_red0
  rw [← hθ, e4, ← e3]

/-! ## the hypotheses of `proj_inverse` -/

theorem gam_rows (hG : ∀ l, ListGrid QM Q l) (hr : r < Q / 4) (a' : Idx m₁ m₂ m₃) (l : Fin 3) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), Gam QM Q r a' a = 0 := by
  apply (algebraMap ℂ Fq).injective
  rw [map_sum, map_zero, ← rows_vanish QM Q hG hr a' l, map_sum]
  exact Finset.sum_congr rfl fun a _ => (QC2.evS_gLaurent QM Q r a' a).symm

theorem evS_lin_self : QC2.evS Q r (LaurentPolynomial.T 1 -
    LaurentPolynomial.C ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r : Fqˣ) : Fq) : Lp) = 0 := by
  rw [map_sub, QC2.evS_T, QC2.evS_C, zpow_one, sub_eq_zero]; rfl

theorem evS_lin_ne {s : ℕ} (hs : s < Q / 4) (hr : r < Q / 4) (hsr : s ≠ r) : QC2.evS Q s (LaurentPolynomial.T 1 -
    LaurentPolynomial.C ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r : Fqˣ) : Fq) : Lp) ≠ 0 := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [map_sub, QC2.evS_T, QC2.evS_C, zpow_one, ptS_val, zc, Units.val_mk0, ← map_sub, map_ne_zero, sub_ne_zero,
    zpow_natCast, zpow_natCast]
  intro h
  exact hsr ((isPrimitiveRoot_zeta Q).pow_inj (by omega) (by omega) h)

/-- **`Φ(P) = (PΓ, Pτ)` is injective** (from the lattice at `𝒮` and the frame at `0`) -/
theorem gam_inj (hG : ∀ l, ListGrid QM Q l) (hr : r < Q / 4) (n : Idx m₁ m₂ m₃ → ℂ)
    (h1 : ∀ a, ∑ a', n a' * Gam QM Q r a' a = 0) (h2 : ∀ l, ∑ a', n a' * tau QM Q r a' l = 0) : n = 0 := by
  classical
  let lin : Lp := LaurentPolynomial.T 1 - LaurentPolynomial.C ((ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r : Fqˣ) : Fq)
  let w : Idx m₁ m₂ m₃ → Lp := fun a => ∑ a', LaurentPolynomial.C (algebraMap ℂ Fq (n a')) * gLaurent QM.T Q a' a
  have hw : ∀ a, evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) (w a) = 0 := fun a => by
    rw [evL_ptS]
    simp only [w, map_sum, map_mul, QC2.evS_C, QC2.evS_gLaurent]
    rw [← map_zero (algebraMap ℂ Fq), ← h1 a, map_sum]
    exact Finset.sum_congr rfl fun a' _ => by rw [map_mul, Gam]
  choose y hy using fun a => dvd_X_sub_of_eval (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r) (hw a)
  have hy' : ∀ a, w a = lin * y a := hy
  have hlist : ∀ l, lin * ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a =
      ∑ a', LaurentPolynomial.C (algebraMap ℂ Fq (n a')) *
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), gLaurent QM.T Q a' a := by
    intro l
    rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ => (hy' a).symm]
    simp only [w]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a' _ => (Finset.mul_sum _ _ _).symm
  have hZ : ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a =
      ∑ a', LaurentPolynomial.C (algebraMap ℂ Fq (n a')) * jj (q0 QM Q r a' l) := by
    intro l
    apply mul_left_cancel₀ (lin_ne_zero (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q r))
    rw [hlist l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← jj_S0, q0_spec QM Q r hG hr, map_mul, map_sub, jj_T, jj_C, ptS_val]
    ring
  have hsum : ∀ l : Fin 3, ∀ s, s < Q / 4 →
      QC2.evS Q s (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0 := by
    intro l s hs
    by_cases e : s = r
    · subst e
      rw [hZ, map_sum]
      have e1 : ∀ a', evL (zc Q s) (q0 QM Q s a' l) = tau QM Q s a' l * evL (zc Q s) (h0 Q s) := fun a' => by
        rw [tau, div_mul_cancel₀ _ (evL_h0_ne Q s)]
      have e2 : ∀ a' ∈ (Finset.univ : Finset (Idx m₁ m₂ m₃)),
          QC2.evS Q s (LaurentPolynomial.C (algebraMap ℂ Fq (n a')) * jj (q0 QM Q s a' l)) =
            algebraMap ℂ Fq (n a' * tau QM Q s a' l) * algebraMap ℂ Fq (evL (zc Q s) (h0 Q s)) := fun a' _ => by
        rw [map_mul, QC2.evS_C, evS_jj, e1, map_mul, map_mul, mul_assoc]
      rw [Finset.sum_congr rfl e2, ← Finset.sum_mul, ← map_sum, h2 l, map_zero, zero_mul]
    · have h3 : QC2.evS Q s (lin * ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0 := by
        rw [hlist l, map_sum]
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [map_mul, rows_vanish QM Q hG hs, mul_zero]
      rw [map_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left (evS_lin_ne Q r hs hr e)
  obtain ⟨n', hn'⟩ := full_lattice QM Q hG y hsum
  obtain ⟨X0, _, d0, _, hX0, _, hd0, _⟩ := full_frames QM Q hG
  let v : Idx m₁ m₂ m₃ → Lp := fun a' => LaurentPolynomial.C (algebraMap ℂ Fq (n a')) - lin * n' a'
  have hv : Matrix.vecMul v (Gm QM Q) = 0 := by
    funext a
    have h4 := hy' a
    rw [hn' a, Finset.mul_sum] at h4
    simp only [Matrix.vecMul, dotProduct, v, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [sub_eq_zero]
    refine Eq.trans ?_ (h4.trans (Finset.sum_congr rfl fun a' _ => (mul_assoc _ _ _).symm))
    rfl
  have hv2 : d0 • v = 0 := by
    have h5 : Matrix.vecMul v (d0 • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Lp)) = 0 := by
      rw [← hX0, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
    rwa [Matrix.vecMul_smul, Matrix.vecMul_one] at h5
  have hv3 : v = 0 := (smul_eq_zero.1 hv2).resolve_left hd0
  funext a'
  have h6 := congrArg (QC2.evS Q r) (sub_eq_zero.1 (congrFun hv3 a'))
  rw [map_mul, QC2.evS_C, evS_lin_self, zero_mul] at h6
  exact (algebraMap ℂ Fq).injective (h6.trans (map_zero _).symm)

end Pt

end QSums
