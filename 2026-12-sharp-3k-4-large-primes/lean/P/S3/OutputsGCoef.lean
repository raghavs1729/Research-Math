import P.S3.OutputsGInj

/-!
# Circle.OGrid — Grid/Coef — Fourier coefficients of vectors of `V_X`, decidability of the run

`ell s = ζ^s`, `sk k = 1 + k` (moved from `SimulCore.lean`). `coefL u`: the coefficient at digit `u`; `eq_sum_coef`: the expansion of `Y ∈ V_X` in the characters
`χ_u`, `u ∈ X`. (Moved here from `ShiftGrid.lean`, with `decSrun` from `Claim3.lean`, to keep import
chains short.)
-/

open Finset Module

noncomputable section

namespace Circle.OGrid

variable (Q : ℕ) [NeZero Q]

/-- `ℓ_s = ζ^s` -/
def ell (s : ZMod Q) : ℂ := zeta Q ^ s.val

/-- the run frequency `1 + k` -/
def sk {R : ℕ} (k : Fin R) : ZMod Q := ((1 + k.1 : ℕ) : ZMod Q)

theorem ell_ne_zero (s : ZMod Q) : ell Q s ≠ 0 := pow_ne_zero _ (zeta_ne_zero Q)

theorem ell_inj {s t : ZMod Q} (h : ell Q s = ell Q t) : s = t :=
  ZMod.val_injective Q ((zeta_prim Q).pow_inj (ZMod.val_lt s) (ZMod.val_lt t) h)

theorem sk_val {R : ℕ} (hRQ : R < Q) (k : Fin R) : (sk Q k).val = 1 + k.1 := by
  rw [sk, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem zeta_pow_val_intCast (s : ZMod Q) (U : ℤ) :
    zeta Q ^ (s.val * (U : ZMod Q).val) = ell Q s ^ U := by
  have hQ1 : ell Q s ^ (Q : ℤ) = 1 := by
    rw [zpow_natCast, ell, ← pow_mul, mul_comm, pow_mul, (zeta_prim Q).pow_eq_one, one_pow]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((U : ZMod Q).val : ℤ) U Q).1 (by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  have hU : U = ((U : ZMod Q).val : ℤ) + Q * k := by omega
  conv_rhs => rw [hU]
  rw [zpow_add₀ (ell_ne_zero Q s), zpow_mul, hQ1, one_zpow, mul_one, zpow_natCast, ell, ← pow_mul]

/-- the Fourier coefficient at digit `u` -/
def coefL (u : ZMod Q) : (ZMod Q → ℂ) →ₗ[ℂ] ℂ where
  toFun Y := (1 / (Q : ℂ)) * ∑ s, Y s * zeta Q ^ (s.val * (-u).val)
  map_add' Y Y' := by simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c Y := by simp [Finset.mul_sum, mul_assoc, mul_left_comm]

theorem coefL_fourierOn (X0 : Finset (ZMod Q)) (y : X0 → ℂ) (u : ZMod Q) :
    coefL Q u (fourierOn Q X0 y) = ext Q X0 y u := by
  have hQ : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  simp only [coefL, LinearMap.coe_mk, AddHom.coe_mk, fourier_coeff]
  field_simp

/-- Fourier expansion of a vector of `V_X` -/
theorem eq_sum_coef (X0 : Finset (ZMod Q)) {Y : ZMod Q → ℂ} (hY : Y ∈ Vspace Q X0) :
    Y = ∑ u, coefL Q u Y • chi Q u ∧ ∀ u ∉ X0, coefL Q u Y = 0 := by
  obtain ⟨y, rfl⟩ := hY
  refine ⟨?_, fun u hu => by rw [coefL_fourierOn]; simp [ext, hu]⟩
  funext s
  rw [fourierOn_eq_sum_ext, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [coefL_fourierOn, chi]

variable (R : ℕ)

instance decSrun : DecidablePred (· ∈ Srun Q R) := fun s =>
  decidable_of_iff (1 ≤ s.val ∧ s.val ≤ R) (by simp [Srun])

end Circle.OGrid
