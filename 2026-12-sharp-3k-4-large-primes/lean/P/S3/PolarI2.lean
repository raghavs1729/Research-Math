import P.S3.PolarI1
import P.S3.OrdOneProof

/-!
# S3/PolarI2 — B3.14 (i), first half: reductions of regular sections lie in the kernel of `M̄`

In the projected chart `z = 1 + s`, `x = π v + s t e`: `ω(z,x) = s (M̄ + O(s))` with
`M̄ = ι_{te} J + ι_{πv} S_neg` (`Mbar`, a matrix of polynomials in `(v, t)`), because `ι_{πv} J = 0` and
`τ_{1+s} = J + s S_neg + O(s²)` entrywise (`tau_expand`). Hence for a regular section `Y'` (in the span of the
substituted fields of `𝒰 ⊆ H`, entries regular with reductions `ȳ`), `ω Y' = 0` gives `M̄ ȳ = 0`
(`Mbar_reduction`). All congruences are taken in `Ω` modulo the maximal ideal of `V` (`S3/OrdField`).
-/

open MvPolynomial Circle

noncomputable section

namespace S3

namespace PI

open PV

variable {m₁ m₂ m₃ : ℕ}

/-- `(π v)_u` as a polynomial -/
abbrev piV (u : Idx m₁ m₂ m₃) : Rvt m₁ m₂ m₃ := red0 (polarSubE (X (some u) : MvPolynomial (ZX m₁ m₂ m₃) ℂ))

/-- `t_{l(u)} e_{l(u)}(u)` -/
def teP (u : Idx m₁ m₂ m₃) : Rvt m₁ m₂ m₃ := X (Sum.inr (listOf u)) * C (eVec (listOf u) u)

/-- **`M̄ = ι_{te} J + ι_{πv} S_neg`** -/
def Mbar (T : Trio m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) : Rvt m₁ m₂ m₃ :=
  ∑ u, (teP u * C ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a b) + piV u * C (T.Sneg (F := ℂ) u a b))

theorem map_altExtend {F F' : Type*} [Field F] [Field F'] (ρ : F →+* F') (g : Fin m₁ → Fin m₂ → Fin m₃ → F)
    (a b c : Idx m₁ m₂ m₃) : ρ (altExtend g a b c) = altExtend (fun i j k => ρ (g i j k)) a b c := by
  rcases a with i | i | i <;> rcases b with j | j | j <;> rcases c with k | k | k <;> simp [altExtend]

theorem xsE_split (u : Idx m₁ m₂ m₃) :
    polarSubE (X (some u) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) =
      rename some (piV u) + X none * rename some (teP u) := by
  rw [piV, red0_polarSubE, teP, polarSubE, aeval_X]
  simp only [map_add, map_sub, map_mul, map_sum, rename_X, rename_C, Option.elim]
  ring

theorem ψ_alg (p : Rvt m₁ m₂ m₃) :
    ψ (algebraMap _ (Kvt m₁ m₂ m₃) p) = φ (algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (rename some p)) := by
  rw [RingHom.comp_apply, emb_alg]

theorem φ_xsE (u : Idx m₁ m₂ m₃) :
    φ (xsE u) = ψ (algebraMap _ (Kvt m₁ m₂ m₃) (piV u)) + sΩ * ψ (algebraMap _ (Kvt m₁ m₂ m₃) (teP u)) := by
  rw [ψ_alg, ψ_alg, xsE, subVecE, xsE_split, map_add, map_mul, map_add, map_mul]

theorem φ_zsE : φ (zsE : Kst m₁ m₂ m₃) = 1 + sΩ := by
  rw [zsE]; simp [polarSubE]

/-- `(1 + s)^n = 1 + n s + s² ρ`, `ρ` integral, for natural `n` -/
theorem one_add_pow_nat (n : ℕ) : ∃ ρ : Ω m₁ m₂ m₃, val ρ ≤ 1 ∧
    (1 + sΩ) ^ n = 1 + (n : Ω m₁ m₂ m₃) * sΩ + sΩ ^ 2 * ρ := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨ρ, hρ, h⟩ := ih
    refine ⟨ρ * (1 + sΩ) + (n : Ω m₁ m₂ m₃), ?_, ?_⟩
    · have hs : val (1 + (sΩ : Ω m₁ m₂ m₃)) ≤ 1 :=
        le_trans (Valuation.map_add _ _ _) (max_le (by simp) val_s_lt.le)
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; calc val ρ * val (1 + sΩ) ≤ 1 * 1 := mul_le_mul' hρ hs
          _ = 1 := one_mul 1
      · rw [show ((n : Ω m₁ m₂ m₃)) = algebraMap ℂ (Ω m₁ m₂ m₃) n by simp]
        rcases eq_or_ne (n : ℂ) 0 with h0 | h0
        · rw [h0, map_zero, map_zero]; simp
        · rw [val_C _ h0]
    · rw [pow_succ, h]; push_cast; ring

theorem one_add_unit : val (1 + (sΩ : Ω m₁ m₂ m₃)) = 1 := by
  rw [add_comm]; rw [Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact val_s_lt), map_one]

/-- `(1 + s)^n = 1 + n s + s² ρ`, `ρ` integral, for integral `n` -/
theorem one_add_zpow (n : ℤ) : ∃ ρ : Ω m₁ m₂ m₃, val ρ ≤ 1 ∧
    (1 + sΩ) ^ n = 1 + (n : Ω m₁ m₂ m₃) * sΩ + sΩ ^ 2 * ρ := by
  rcases n with n | n
  · obtain ⟨ρ, hρ, h⟩ := one_add_pow_nat (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) n
    exact ⟨ρ, hρ, by rw [Int.ofNat_eq_coe, zpow_natCast, h]; push_cast; ring⟩
  · obtain ⟨B, hB, h⟩ := one_add_pow_nat (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (n + 1)
    have hu : (1 + sΩ : Ω m₁ m₂ m₃) ^ (n + 1) ≠ 0 := by
      intro h0; have := congrArg val h0; rw [map_pow, one_add_unit, one_pow, map_zero] at this
      exact one_ne_zero this
    set N : Ω m₁ m₂ m₃ := ((n + 1 : ℕ) : Ω m₁ m₂ m₃)
    refine ⟨(N ^ 2 - B + N * sΩ * B) / (1 + sΩ) ^ (n + 1), ?_, ?_⟩
    · rw [map_div₀, map_pow, one_add_unit, one_pow, div_one]
      have hN : val N ≤ 1 := by
        rw [show N = algebraMap ℂ (Ω m₁ m₂ m₃) ((n + 1 : ℕ) : ℂ) by simp [N]]
        exact (le_of_eq (val_C _ (by exact_mod_cast Nat.succ_ne_zero n)))
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le (by rw [map_pow]; exact pow_le_one₀ (by simp) hN) hB)) ?_)
      rw [map_mul, map_mul]
      calc val N * val (sΩ : Ω m₁ m₂ m₃) * val B ≤ 1 * 1 * 1 :=
            mul_le_mul' (mul_le_mul' hN val_s_lt.le) hB
        _ = 1 := by simp
    · rw [Int.negSucc_eq, zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      field_simp
      rw [h, show N = (n : Ω m₁ m₂ m₃) + 1 by simp [N]]
      push_cast
      ring

/-- **`τ_{1+s} = J + s S_neg + s² ρ`** entrywise -/
theorem tau_expand (T : Trio m₁ m₂ m₃) (a b c : Idx m₁ m₂ m₃) : ∃ ρ : Ω m₁ m₂ m₃, val ρ ≤ 1 ∧
    T.tauZ (1 + sΩ) a b c = algebraMap ℂ _ ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) a b c) +
      sΩ * algebraMap ℂ _ (T.Sneg (F := ℂ) a b c) + sΩ ^ 2 * ρ := by
  have hpos : ∀ i j k, ∃ ρ : Ω m₁ m₂ m₃, val ρ ≤ 1 ∧ (1 + sΩ) ^ (-T.K i j k) =
      algebraMap ℂ (Ω m₁ m₂ m₃) 1 + sΩ * algebraMap ℂ _ (algebraMap ℝ ℂ (-(T.K i j k : ℝ))) + sΩ ^ 2 * ρ := by
    intro i j k
    obtain ⟨ρ, hρ, h⟩ := one_add_zpow (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (-(T.K i j k))
    exact ⟨ρ, hρ, by rw [h]; simp; ring⟩
  have hneg : ∀ i j k, ∃ ρ : Ω m₁ m₂ m₃, val ρ ≤ 1 ∧ -(1 + sΩ) ^ (-T.K i j k) =
      algebraMap ℂ (Ω m₁ m₂ m₃) (-1) + sΩ * algebraMap ℂ _ (-algebraMap ℝ ℂ (-(T.K i j k : ℝ))) +
        sΩ ^ 2 * ρ := by
    intro i j k
    obtain ⟨ρ, hρ, h⟩ := one_add_zpow (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (-(T.K i j k))
    exact ⟨-ρ, by rwa [Valuation.map_neg], by rw [h]; simp; ring⟩
  rcases a with i | i | i <;> rcases b with j | j | j <;> rcases c with k | k | k <;>
    simp only [Trio.tauZ, Jform, Trio.Sneg, altExtend] <;>
    first
    | exact hpos _ _ _
    | exact hneg _ _ _
    | exact ⟨0, by simp, by simp⟩

theorem algC_Kvt (c : ℂ) : algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (C c) = algebraMap ℂ (Kvt m₁ m₂ m₃) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃), MvPolynomial.algebraMap_eq]

theorem sum_piV (l : Fin 3) :
    ∑ u ∈ Finset.univ.filter (fun u : Idx m₁ m₂ m₃ => listOf u = l), piV u = 0 := by
  by_cases h : ∃ a₀ : Idx m₁ m₂ m₃, listOf a₀ = l
  · obtain ⟨a₀, ha₀⟩ := h
    rw [Finset.sum_congr rfl fun u hu => by rw [piV, red0_polarSubE, (Finset.mem_filter.1 hu).2]]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum MvPolynomial.C, sum_eVec ha₀, C_1, mul_one,
      sub_self]
  · push_neg at h
    rw [Finset.filter_false_of_mem fun u _ => h u, Finset.sum_empty]

theorem val_algC (c : ℂ) : val (algebraMap ℂ (Ω m₁ m₂ m₃) c) ≤ 1 := by
  rcases eq_or_ne c 0 with h | h
  · rw [h, map_zero, map_zero]; simp
  · rw [val_C _ h]

/-- **`ω = s (M̄ + s ι)`** entrywise, `ι` integral -/
theorem omega_expand (T : Trio m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) : ∃ ι : Ω m₁ m₂ m₃, val ι ≤ 1 ∧
    φ (contract (T.tauZ zsE) xsE a b) = sΩ * (ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b)) + sΩ * ι) := by
  choose ρ hρ hτ using fun u => tau_expand T u a b
  set P : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun u => ψ (algebraMap _ (Kvt m₁ m₂ m₃) (piV u))
  set Tt : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun u => ψ (algebraMap _ (Kvt m₁ m₂ m₃) (teP u))
  set Jc : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun u =>
    algebraMap ℂ (Ω m₁ m₂ m₃) ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a b)
  set Sc : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun u => algebraMap ℂ (Ω m₁ m₂ m₃) (T.Sneg (F := ℂ) u a b)
  have h1 : φ (contract (T.tauZ zsE) xsE a b) = ∑ u, (P u + sΩ * Tt u) * (Jc u + sΩ * Sc u + sΩ ^ 2 * ρ u) := by
    simp only [contract, map_sum, map_mul, tauZ_map, φ_zsE]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [φ_xsE, hτ u]
  have hJ0 : ∑ u, P u * Jc u = 0 := by
    have : ∀ u, Jc u = (Jform : Idx m₁ m₂ m₃ → _ → _ → Ω m₁ m₂ m₃) u a b := fun u => by
      simp only [Jc, Jform]; rw [map_altExtend]; simp
    simp only [this]
    refine contract_J_zero P (fun l => ?_) a b
    rw [listSum_apply, show (∑ u ∈ Finset.univ.filter (fun u : Idx m₁ m₂ m₃ => listOf u = l), P u) =
      ψ (algebraMap _ (Kvt m₁ m₂ m₃) (∑ u ∈ Finset.univ.filter (fun u : Idx m₁ m₂ m₃ => listOf u = l), piV u))
      by simp only [P, map_sum], sum_piV, map_zero, map_zero]
  have hM : ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b)) = ∑ u, (Tt u * Jc u + P u * Sc u) := by
    simp only [Mbar, map_sum, map_add, map_mul, algC_Kvt, ψ_C]
    rfl
  refine ⟨∑ u, (Tt u * Sc u + P u * ρ u + sΩ * Tt u * ρ u), ?_, ?_⟩
  · refine Valuation.map_sum_le _ fun u _ => ?_
    have hP : val (P u) ≤ 1 := val_ψ_le _
    have hT : val (Tt u) ≤ 1 := val_ψ_le _
    have hS : val (Sc u) ≤ 1 := val_algC _
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul]; exact mul_le_one' hT hS
    · rw [map_mul]; exact mul_le_one' hP (hρ u)
    · rw [map_mul, map_mul]; exact mul_le_one' (mul_le_one' val_s_lt.le hT) (hρ u)
  · rw [h1, hM]
    have e : ∀ u, (P u + sΩ * Tt u) * (Jc u + sΩ * Sc u + sΩ ^ 2 * ρ u) =
        P u * Jc u + sΩ * ((Tt u * Jc u + P u * Sc u) + sΩ * (Tt u * Sc u + P u * ρ u + sΩ * Tt u * ρ u)) :=
      fun u => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hJ0, zero_add]

/-- **reductions of regular sections lie in `ker M̄`** -/
theorem Mbar_reduction (T : Trio m₁ m₂ m₃)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (hU : 𝒰 ≤ Hgen T)
    (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (hY : Y' ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields 𝒰))
    (yb : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃) (hyb : ∀ a, RegRed (Y' a) (yb a)) (a : Idx m₁ m₂ m₃) :
    ∑ b, algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b) * yb b = 0 := by
  -- `ω Y' = 0`
  have hker : ∀ Z ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields 𝒰),
      ∑ b, contract (T.tauZ zsE) xsE a b * Z b = 0 := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Y, hYU, rfl⟩ := hx
      have h0 := congrFun (hU hYU) a
      simp only [Hgen, LinearMap.mem_ker, Matrix.mulVecLin_apply] at h0
      have := congrArg ι (congrFun (show (omegaGen T).mulVec (fun b => algebraMap _ (Kzx m₁ m₂ m₃) (Y b)) = 0
        from hU hYU) a)
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, iota_omega, ι_alg, Pi.zero_apply,
        map_zero] at this
      simpa [subVecE] using this
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show ∑ b, contract (T.tauZ zsE) xsE a b * (c * x b) = c * ∑ b, contract (T.tauZ zsE) xsE a b * x b by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring, hx, mul_zero]
  choose ι hι hω using fun b => omega_expand T a b
  have h1 : ∑ b, (ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b)) + sΩ * ι b) * φ (Y' b) = 0 := by
    have := congrArg φ (hker Y' hY)
    simp only [map_sum, map_mul, hω, map_zero, mul_assoc] at this
    rw [← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left sΩ_ne
  have h1' : ∑ b, ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b)) * φ (Y' b) = -(sΩ * ∑ b, ι b * φ (Y' b)) := by
    rw [eq_neg_iff_add_eq_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← h1]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : val (ψ (∑ b, algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b) * yb b)) < 1 := by
    have e : ψ (∑ b, algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b) * yb b) =
        ∑ b, ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b)) * (ψ (yb b) - φ (Y' b)) -
          sΩ * ∑ b, ι b * φ (Y' b) := by
      rw [sub_eq_add_neg, ← h1', ← Finset.sum_add_distrib, map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · refine Valuation.map_sum_lt _ one_ne_zero fun b _ => ?_
      rw [map_mul]
      have h3 : val (ψ (yb b) - φ (Y' b)) < 1 := by
        rw [← Valuation.map_neg, neg_sub]; exact (regRed_val (hyb b)).2
      calc val (ψ (algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b))) * val (ψ (yb b) - φ (Y' b))
          ≤ 1 * val (ψ (yb b) - φ (Y' b)) := mul_le_mul' (val_ψ_le _) le_rfl
        _ < 1 := by rw [one_mul]; exact h3
    · rw [map_mul]
      have h4 : val (∑ b, ι b * φ (Y' b)) ≤ 1 :=
        Valuation.map_sum_le _ fun b _ => by rw [map_mul]; exact mul_le_one' (hι b) (regRed_val (hyb b)).1
      calc val (sΩ : Ω m₁ m₂ m₃) * val (∑ b, ι b * φ (Y' b)) ≤ val (sΩ : Ω m₁ m₂ m₃) * 1 :=
            mul_le_mul' le_rfl h4
        _ < 1 := by rw [mul_one]; exact val_s_lt
  by_contra hne
  rw [val_ψ_unit hne] at h2
  exact lt_irrefl _ h2

end PI

end S3
