import P.S3.PolarBReg
import P.S3.PolarI4

/-!
# S3/PolarBExp — `ω/s` and `τ(Y')` are regular at `s = 0`, with reductions `M̄` and `ι_{Ȳ} J`

In the projected chart (`z = 1 + s`, `x = π v + s t e`):
* `regRed_zpow`, `regRed_zpow_sub`: `z^n` is regular with reduction `1`, and `(z^n − 1)/s` with reduction `n`;
* `regRed_tau`, `regRed_tauJ`: entrywise `τ_z` reduces to `J`, and `(τ_z − J)/s` to `S_neg`;
* **`regRed_omega_div`**: `ω_{ab}/s` is regular with reduction `M̄_{ab}` (`ω = s(M̄ + O(s))` in `RegRed` form);
* **`regRed_tauY`**: for `Y'` with regular entries, `τ(Y')_{ab}` is regular with reduction `(ι_{Ȳ} J)_{ab}`.
-/

open MvPolynomial Circle Matrix

noncomputable section

namespace S3.PB

open PV PII PI

variable {m₁ m₂ m₃ : ℕ}

local notation "Ks" => Kst m₁ m₂ m₃
local notation "Kv" => Kvt m₁ m₂ m₃

theorem zsE_eq : (zsE : Ks) = 1 + svE := by
  simp [zsE, svE, polarSubE]

theorem regRed_const (c : ℂ) : RegRed (algebraMap ℂ Ks c) (algebraMap ℂ Kv c) := by
  have := regRed_alg (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (C c)
  rw [show red0 (C c : Rst m₁ m₂ m₃) = C c by simp [red0]] at this
  rwa [IsScalarTower.algebraMap_apply ℂ (Rst m₁ m₂ m₃) Ks, IsScalarTower.algebraMap_apply ℂ (Rvt m₁ m₂ m₃) Kv,
    MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]

theorem regRed_intCast (n : ℤ) : RegRed (n : Ks) (n : Kv) := by
  simpa using regRed_const (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (n : ℂ)

theorem regRed_zsE : RegRed (zsE : Ks) 1 := by
  rw [zsE_eq]; simpa using PI.regRed_add regRed_one regRed_svE

theorem zsE_ne : (zsE : Ks) ≠ 0 := fun h => by
  have := regRed_zsE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  rw [h] at this
  exact one_ne_zero (regRed_unique this PI.regRed_zero)

theorem regRed_zpow (n : ℤ) : RegRed ((zsE : Ks) ^ n) 1 := by
  rcases n with n | n
  · simpa using regRed_pow regRed_zsE n
  · rw [zpow_negSucc]
    simpa using regRed_inv (regRed_pow regRed_zsE (n + 1)) (by simp)

theorem regRed_pow_sub (n : ℕ) : RegRed (((zsE : Ks) ^ n - 1) / svE) (n : Kv) := by
  have e : ((zsE : Ks) ^ n - 1) / svE = ∑ i ∈ Finset.range n, (zsE : Ks) ^ i := by
    rw [div_eq_iff svE_ne, ← geom_sum_mul, zsE_eq, add_sub_cancel_left]
  rw [e]
  have := regRed_sum (Finset.range n) (fun i => (zsE : Ks) ^ i) (fun _ => (1 : Kv))
    (fun i _ => by simpa using regRed_pow regRed_zsE i)
  simpa using this

theorem regRed_zpow_sub (n : ℤ) : RegRed (((zsE : Ks) ^ n - 1) / svE) (n : Kv) := by
  rcases n with n | n
  · simpa using regRed_pow_sub n
  · have hz : (zsE : Ks) ^ (n + 1) ≠ 0 := pow_ne_zero _ zsE_ne
    have e : ((zsE : Ks) ^ (Int.negSucc n) - 1) / svE =
        -((((zsE : Ks) ^ (n + 1) - 1) / svE) / (zsE : Ks) ^ (n + 1)) := by
      rw [zpow_negSucc]
      field_simp [svE_ne]
      ring
    rw [e]
    have h1 := regRed_neg (regRed_div (regRed_pow_sub (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (n + 1))
      (regRed_pow regRed_zsE (n + 1)) (by simp))
    simpa [Int.negSucc_eq] using h1

/-- `τ_z` reduces to `J` entrywise -/
theorem regRed_tau (T : Trio m₁ m₂ m₃) (u a b : Idx m₁ m₂ m₃) :
    RegRed (T.tauZ (zsE : Ks) u a b) ((Jform : Idx m₁ m₂ m₃ → _ → _ → Kv) u a b) := by
  rcases u with i | i | i <;> rcases a with j | j | j <;> rcases b with k | k | k <;>
    simp only [Trio.tauZ, Jform, altExtend] <;>
    first
    | exact PI.regRed_zero
    | exact regRed_zpow _
    | exact regRed_neg (regRed_zpow _)

/-- `(τ_z − J)/s` reduces to `S_neg` entrywise -/
theorem regRed_tauJ (T : Trio m₁ m₂ m₃) (u a b : Idx m₁ m₂ m₃) :
    RegRed ((T.tauZ (zsE : Ks) u a b - (Jform : Idx m₁ m₂ m₃ → _ → _ → Ks) u a b) / svE)
      (algebraMap ℂ Kv (T.Sneg (F := ℂ) u a b)) := by
  have hn : ∀ n : ℤ, RegRed (((zsE : Ks) ^ (-n) - 1) / svE) (algebraMap ℂ Kv (algebraMap ℝ ℂ (-(n : ℝ)))) := by
    intro n
    have := regRed_zpow_sub (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (-n)
    simpa using this
  have hn' : ∀ n : ℤ, RegRed ((-(zsE : Ks) ^ (-n) - -1) / svE)
      (algebraMap ℂ Kv (-algebraMap ℝ ℂ (-(n : ℝ)))) := by
    intro n
    have := regRed_neg (hn n)
    rw [map_neg]
    convert this using 1
    ring
  rcases u with i | i | i <;> rcases a with j | j | j <;> rcases b with k | k | k <;>
    simp only [Trio.tauZ, Trio.Sneg, Jform, altExtend] <;>
    first
    | simpa using PI.regRed_zero
    | exact hn _
    | exact hn' _

theorem xsE_eq (u : Idx m₁ m₂ m₃) :
    (xsE u : Ks) = emb (algebraMap _ Kv (piV u)) + svE * emb (algebraMap _ Kv (teP u)) := by
  rw [emb_alg, emb_alg, xsE, subVecE, xsE_split, map_add, map_mul]
  rfl

/-- **`ω/s` is regular with reduction `M̄`** -/
theorem regRed_omega_div (T : Trio m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) :
    RegRed (contract (T.tauZ (zsE : Ks)) xsE a b / svE) (algebraMap _ Kv (Mbar T a b)) := by
  set P : Idx m₁ m₂ m₃ → Kv := fun u => algebraMap _ Kv (piV u)
  set Tt : Idx m₁ m₂ m₃ → Kv := fun u => algebraMap _ Kv (teP u)
  have hJ0 : ∑ u, emb (P u) * (Jform : Idx m₁ m₂ m₃ → _ → _ → Ks) u a b = 0 := by
    have h := contract_J_zero (F := Kv) P (fun l => by
      rw [Circle.listSum_apply]
      simp only [P]
      rw [← map_sum, sum_piV, map_zero]) a b
    have h2 := congrArg emb h
    rw [map_zero] at h2
    rw [← h2, contract, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, Jform, Jform, map_altExtend]
    simp
  have e : contract (T.tauZ (zsE : Ks)) xsE a b / svE =
      ∑ u, (emb (P u) * ((T.tauZ (zsE : Ks) u a b - (Jform : Idx m₁ m₂ m₃ → _ → _ → Ks) u a b) / svE) +
        emb (Tt u) * T.tauZ (zsE : Ks) u a b) := by
    rw [contract, div_eq_iff svE_ne, Finset.sum_mul]
    have : ∑ u, xsE u * T.tauZ (zsE : Ks) u a b =
        ∑ u, (emb (P u) * ((T.tauZ (zsE : Ks) u a b - (Jform : Idx m₁ m₂ m₃ → _ → _ → Ks) u a b) / svE) +
          emb (Tt u) * T.tauZ (zsE : Ks) u a b) * svE + ∑ u, emb (P u) * Jform u a b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [xsE_eq]
      field_simp [svE_ne]
      ring
    rw [this, hJ0, add_zero]
  rw [e]
  have hM : algebraMap _ Kv (Mbar T a b) =
      ∑ u, (P u * algebraMap ℂ Kv (T.Sneg (F := ℂ) u a b) + Tt u * (Jform : Idx m₁ m₂ m₃ → _ → _ → Kv) u a b) := by
    simp only [Mbar, map_sum, map_add, map_mul, algC_Kvt, P, Tt]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Jform, Jform, map_altExtend]
    simp only [map_one]
    ring
  rw [hM]
  exact regRed_sum _ _ _ fun u _ =>
    PI.regRed_add (regRed_mul (regRed_emb _) (regRed_tauJ T u a b)) (regRed_mul (regRed_emb _) (regRed_tau T u a b))

/-- **`τ(Y')` is regular with reduction `ι_{Ȳ} J`** -/
theorem regRed_tauY (T : Trio m₁ m₂ m₃) (Y' : Idx m₁ m₂ m₃ → Ks) (yb : Idx m₁ m₂ m₃ → Kv)
    (hY : ∀ u, RegRed (Y' u) (yb u)) (a b : Idx m₁ m₂ m₃) :
    RegRed (contract (T.tauZ (zsE : Ks)) Y' a b) (contract Jform yb a b) :=
  regRed_sum _ _ _ fun u _ => regRed_mul (hY u) (regRed_tau T u a b)

end S3.PB
