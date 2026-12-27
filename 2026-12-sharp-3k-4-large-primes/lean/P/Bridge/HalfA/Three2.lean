import P.Bridge.HalfA.Three
import P.Bridge.HalfA.Sparse

-- ===== ThreeDivCharges =====

/-!
# THREERESIDUES, all `D_X ≡ 0 (mod 3)` and `q = 3D` (l.34–57): charges and overlaps

Write `q = 3Δ` (`Δ` is the source's `D`). All three sides are active (origins). Charges of row `X`
against `Y` are units of `σ_Z` (`sig_chg`). In `σ_X` the charges of rows `Y` (against `Z`) and `Z`
(against `Y`) overlap in at most `(k_Y + k_Z − Δ − 1)₊` units (`sig_overlap`, l.42).
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem sig_chg (hq : 0 ≤ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {k : ℤ}
    (hR : c.Row X k) : ((c.chg k Y).card : ℤ) ≤ c.sig Z := by
  classical
  have h := slack_ge hq X Y Z hXY hXZ hYZ ((c.chg k Y).image (fun i => 3 * i)) (by
    intro t ht
    simp only [mem_image] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    exact chg_units X Y hR i hi)
  rwa [card_image_of_injective _ (fun a b h => by omega)] at h

theorem sig_overlap (hq : 0 ≤ c.q) (h3q : (3 : ℤ) ∣ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {kY kZ : ℤ} (hRY : c.Row Y kY) (hRZ : c.Row Z kZ) :
    ∃ v : ℤ, 0 ≤ v ∧ v ≤ max 0 (kY + kZ - c.q / 3 - 1) ∧
      ((c.chg kY Z).card : ℤ) + (c.chg kZ Y).card - v ≤ c.sig X := by
  classical
  obtain ⟨Δ, hΔ⟩ := h3q
  have hqd : c.q / 3 = Δ := by omega
  rw [hqd]
  set A := (c.chg kY Z).image (fun i => 3 * i)
  set B := (c.chg kZ Y).image (fun j => c.q - 3 * j)
  have hA : A.card = (c.chg kY Z).card := card_image_of_injective _ (fun a b h => by omega)
  have hB : B.card = (c.chg kZ Y).card := card_image_of_injective _ (fun a b h => by omega)
  have hAB : A ∩ B ⊆ (Icc (Δ - kZ + 1) (kY - 1)).image (fun i => 3 * i) := by
    intro t ht
    simp only [A, B, mem_inter, mem_image, chg, mem_filter, mem_Icc] at ht
    obtain ⟨⟨i, ⟨⟨hi1, hi2⟩, -⟩, rfl⟩, ⟨j, ⟨⟨hj1, hj2⟩, -⟩, hj⟩⟩ := ht
    exact mem_image.2 ⟨i, mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
  have hv := card_le_card hAB
  have hv2 := card_image_le (s := Icc (Δ - kZ + 1) (kY - 1)) (f := fun i => 3 * i)
  rw [Int.card_Icc] at hv2
  have hsl := slack_ge hq Y Z X hYZ hXY.symm hXZ.symm (A ∪ B) (by
    intro t ht
    rcases mem_union.1 ht with h | h
    · simp only [A, mem_image] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact chg_units Y Z hRY i hi
    · simp only [B, mem_image] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨a1, a2, a3, a4⟩ := chg_units Z Y hRZ j hj
      refine ⟨by omega, by omega, a4, by rw [show c.q - (c.q - 3 * j) = 3 * j by ring]; exact a3⟩)
  have hu := card_union_add_card_inter A B
  refine ⟨((A ∩ B).card : ℤ), Int.natCast_nonneg _, ?_, ?_⟩
  · have : ((A ∩ B).card : ℤ) ≤ ((kY - 1 + 1 - (Δ - kZ + 1)).toNat : ℤ) := by exact_mod_cast hv.trans hv2
    rcases le_total 0 (kY + kZ - Δ - 1) with h | h
    · rw [max_eq_right h]; rw [Int.toNat_of_nonneg (by omega)] at this; omega
    · rw [max_eq_left h]; rw [Int.toNat_of_nonpos (by omega)] at this; simpa using this
  · rw [← hA, ← hB]; push_cast at hu ⊢; omega

/-- Every side is active when `3 ∣ q` (the origin `0` is an outlier). -/
theorem rows_of_div (hq : 0 ≤ c.q) (h3q : (3 : ℤ) ∣ c.q) (X : Fin 3) : ∃ k, c.Row X k :=
  exists_row X 0 (c.zero_mem X) hq (by simpa using h3q)

/-- The maxima of the low multiples: `K ≠ 2Δ` (l.40). -/
theorem K_ne (hq : 0 ≤ c.q) (h3q : (3 : ℤ) ∣ c.q) {k0 k1 k2 : ℤ} (hR0 : c.Row 0 k0) (hR1 : c.Row 1 k1)
    (hR2 : c.Row 2 k2) : k0 + k1 + k2 ≠ 2 * (c.q / 3) := by
  intro h
  obtain ⟨Δ, hΔ⟩ := h3q
  exact c.avoid _ hR0.mem _ hR1.mem _ hR2.mem ⟨0, by omega⟩

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeDivLow =====

/-!
# THREERESIDUES, `q = 3Δ`, case `K < 2Δ` (l.36–45)

`c_elim`: from (1) with the row charges and (4): `C = 0`, `k_X ≥ u_X + 1`, `3u_X ≤ U + 1 − e_X`.
`fin_lt`: (5) with (3) excludes `K < 2Δ`.
-/

namespace BridgePlan.HalfA

theorem c_elim (u0 u1 u2 k0 k1 k2 c0 c1 c2 s0 s1 s2 e0 e1 e2 : ℤ)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (x0 : k0 - 1 ≤ s1 + s2) (x1 : k1 - 1 ≤ s2 + s0) (x2 : k2 - 1 ≤ s0 + s1)
    (B0 : s1 + s2 + 2 * c0 + c1 + c2 + e0 ≤ u1 + u2 - u0 + 1)
    (B1 : s2 + s0 + 2 * c1 + c2 + c0 + e1 ≤ u2 + u0 - u1 + 1)
    (B2 : s0 + s1 + 2 * c2 + c0 + c1 + e2 ≤ u0 + u1 - u2 + 1)
    (t0 : u0 + 1 - c1 - c2 ≤ k0) (t1 : u1 + 1 - c2 - c0 ≤ k1) (t2 : u2 + 1 - c0 - c1 ≤ k2)
    (_n0 : k0 ≠ u0) (_n1 : k1 ≠ u1) (_n2 : k2 ≠ u2) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ u0 + 1 ≤ k0 ∧ u1 + 1 ≤ k1 ∧ u2 + 1 ≤ k2 ∧
      3 * u0 ≤ u0 + u1 + u2 + 1 - e0 ∧ 3 * u1 ≤ u0 + u1 + u2 + 1 - e1 ∧
      3 * u2 ≤ u0 + u1 + u2 + 1 - e2 := by
  have h2C : 2 * (c0 + c1 + c2) ≤ 3 := by linarith
  have a0 : c1 + c2 ≤ 1 := by omega
  have a1 : c2 + c0 ≤ 1 := by omega
  have a2 : c0 + c1 ≤ 1 := by omega
  have k0' : u0 + 1 ≤ k0 := by omega
  have k1' : u1 + 1 ≤ k1 := by omega
  have k2' : u2 + 1 ≤ k2 := by omega
  have hC : 4 * (c0 + c1 + c2) ≤ 3 := by linarith
  refine ⟨by omega, by omega, by omega, k0', k1', k2', by linarith, by linarith, by linarith⟩


theorem fin_lt (u0 u1 u2 k0 k1 k2 S E Dq v0 v1 v2 : ℤ)
    (hS : k0 + k1 + k2 - 3 - (v0 + v1 + v2) ≤ S)
    (T : 2 * S + E ≤ u0 + u1 + u2 + 3) (hE : 0 ≤ E)
    (k0' : u0 + 1 ≤ k0) (k1' : u1 + 1 ≤ k1) (k2' : u2 + 1 ≤ k2)
    (m0 : 3 * u0 ≤ u0 + u1 + u2 + 1) (m1 : 3 * u1 ≤ u0 + u1 + u2 + 1) (m2 : 3 * u2 ≤ u0 + u1 + u2 + 1)
    (hmax : 2 ≤ u0 ∨ 2 ≤ u1 ∨ 2 ≤ u2) (hodd : (u0 + u1 + u2) % 2 = 1)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2)
    (kq0 : k0 ≤ Dq) (kq1 : k1 ≤ Dq) (kq2 : k2 ≤ Dq) (hlt : k0 + k1 + k2 < 2 * Dq)
    (v0n : 0 ≤ v0) (v1n : 0 ≤ v1) (v2n : 0 ≤ v2)
    (v0m : v0 ≤ max 0 (k1 + k2 - Dq - 1)) (v1m : v1 ≤ max 0 (k2 + k0 - Dq - 1))
    (v2m : v2 ≤ max 0 (k0 + k1 - Dq - 1)) : False := by
  rcases le_total 0 (k1 + k2 - Dq - 1) with h0 | h0 <;>
  rcases le_total 0 (k2 + k0 - Dq - 1) with h1 | h1 <;>
  rcases le_total 0 (k0 + k1 - Dq - 1) with h2 | h2 <;>
  simp only [max_eq_left, max_eq_right, h0, h1, h2] at v0m v1m v2m <;>
  omega

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem hmax3 (hS : c.SizeHyp 3) : 2 ≤ c.uu 3 0 ∨ 2 ≤ c.uu 3 1 ∨ 2 ≤ c.uu 3 2 := by
  obtain ⟨i, hi⟩ := exists_max c
  have := hS.lasthole i hi
  fin_cases i <;> simp at this <;> omega

theorem U_odd (hq : 0 < c.q) (hS : c.SizeHyp 3) (ho : ∀ i, c.oo 3 i = 0) :
    (c.uu 3 0 + c.uu 3 1 + c.uu 3 2) % 2 = 1 := by
  obtain ⟨m, hm⟩ := hS.D_odd
  rw [D_three hq ho 0, D_three hq ho 1, D_three hq ho 2] at hm
  omega

/-- The per-side facts shared by both cases of `q = 3Δ`. -/
theorem div_common (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (ho : ∀ i, c.oo 3 i = 0) {k0 k1 k2 : ℤ} (hR0 : c.Row 0 k0) (hR1 : c.Row 1 k1) (hR2 : c.Row 2 k2) :
    (∀ i, c.Cm N 3 i = ∅) ∧ c.uu 3 0 + 1 ≤ k0 ∧ c.uu 3 1 + 1 ≤ k1 ∧ c.uu 3 2 + 1 ≤ k2 ∧
      3 * c.uu 3 0 ≤ c.uu 3 0 + c.uu 3 1 + c.uu 3 2 + 1 - c.ee 0 ∧
      3 * c.uu 3 1 ≤ c.uu 3 0 + c.uu 3 1 + c.uu 3 2 + 1 - c.ee 1 ∧
      3 * c.uu 3 2 ≤ c.uu 3 0 + c.uu 3 1 + c.uu 3 2 + 1 - c.ee 2 := by
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have hq0 := hq.le
  have a01 := sig_chg hq0 0 1 2 d01 d02 d12 hR0
  have a02 := sig_chg hq0 0 2 1 d02 d01 d12.symm hR0
  have a12 := sig_chg hq0 1 2 0 d12 d01.symm d02.symm hR1
  have a10 := sig_chg hq0 1 0 2 d01.symm d12 d02 hR1
  have a20 := sig_chg hq0 2 0 1 d02.symm d12.symm d01 hR2
  have a21 := sig_chg hq0 2 1 0 d12.symm d02.symm d01.symm hR2
  have r0 := row_split 0 1 2 d01 d02 d12 hR0
  have r1 := row_split 1 2 0 d12 d01.symm d02.symm hR1
  have r2 := row_split 2 0 1 d02.symm d12.symm d01 hR2
  obtain ⟨n0, t0⟩ := tip_bound hN 0 1 2 d01 d02 d12 hR0 (D_three hq ho 0)
  obtain ⟨n1, t1⟩ := tip_bound hN 1 2 0 d12 d01.symm d02.symm hR1 (D_three hq ho 1)
  obtain ⟨n2, t2⟩ := tip_bound hN 2 0 1 d02.symm d12.symm d01 hR2 (D_three hq ho 2)
  have B0 := bform hN hdiv 0 1 2 d01 d02 d12
  have B1 := bform hN hdiv 1 2 0 d12 d01.symm d02.symm
  have B2 := bform hN hdiv 2 0 1 d02.symm d12.symm d01
  have ha : c.aa = 0 := by unfold aa; omega
  have z0 := zz_eq hN hdiv hS 0; have z1 := zz_eq hN hdiv hS 1; have z2 := zz_eq hN hdiv hS 2
  have b0 := bb_nonneg' (c := c) (N := N) 0; have b1 := bb_nonneg' (c := c) (N := N) 1
  have b2 := bb_nonneg' (c := c) (N := N) 2
  have dd0 := dd_nonneg hN 0; have dd1 := dd_nonneg hN 1; have dd2 := dd_nonneg hN 2
  have o0 := ho 0; have o1 := ho 1; have o2 := ho 2
  unfold gg at B0 B1 B2
  have := c_elim (c.uu 3 0) (c.uu 3 1) (c.uu 3 2) k0 k1 k2 (c.Cm N 3 0).card (c.Cm N 3 1).card
    (c.Cm N 3 2).card (c.sig 0) (c.sig 1) (c.sig 2) (c.ee 0) (c.ee 1) (c.ee 2)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (hS.e_nonneg 0) (hS.e_nonneg 1) (hS.e_nonneg 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) t0 t1 t2 n0 n1 n2
  obtain ⟨c0, c1, c2, h1, h2, h3, h4, h5, h6⟩ := this
  refine ⟨fun i => ?_, h1, h2, h3, h4, h5, h6⟩
  have : ((c.Cm N 3 i).card : ℤ) = 0 := by
    match i with
    | ⟨0, _⟩ => exact c0
    | ⟨1, _⟩ => exact c1
    | ⟨2, _⟩ => exact c2
  exact card_eq_zero.1 (by exact_mod_cast this)

/-- **THREERESIDUES l.42–45**: `q = 3Δ` with `K < 2Δ` is impossible. -/
theorem three_zero_div_lt (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (h3q : (3 : ℤ) ∣ c.q) (ho : ∀ i, c.oo 3 i = 0) {k0 k1 k2 : ℤ} (hR0 : c.Row 0 k0)
    (hR1 : c.Row 1 k1) (hR2 : c.Row 2 k2) (hlt : k0 + k1 + k2 < 2 * (c.q / 3)) : False := by
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have hq0 := hq.le
  obtain ⟨hC, k0', k1', k2', m0, m1, m2⟩ := div_common hN hdiv hS hq ho hR0 hR1 hR2
  have a01 := sig_chg hq0 0 1 2 d01 d02 d12 hR0
  have a10 := sig_chg hq0 1 0 2 d01.symm d12 d02 hR1
  have a02 := sig_chg hq0 0 2 1 d02 d01 d12.symm hR0
  have a20 := sig_chg hq0 2 0 1 d02.symm d12.symm d01 hR2
  have r0 := row_split 0 1 2 d01 d02 d12 hR0
  have r1 := row_split 1 2 0 d12 d01.symm d02.symm hR1
  have r2 := row_split 2 0 1 d02.symm d12.symm d01 hR2
  obtain ⟨v0, v0n, v0m, g0⟩ := sig_overlap hq0 h3q 0 1 2 d01 d02 d12 hR1 hR2
  obtain ⟨v1, v1n, v1m, g1⟩ := sig_overlap hq0 h3q 1 2 0 d12 d01.symm d02.symm hR2 hR0
  obtain ⟨v2, v2n, v2m, g2⟩ := sig_overlap hq0 h3q 2 0 1 d02.symm d12.symm d01 hR0 hR1
  have T := budget_sum (by norm_num : (0 : ℤ) < 3) hN hdiv
  have ha : c.aa = 0 := by unfold aa; omega
  have z0 := zz_eq hN hdiv hS 0; have z1 := zz_eq hN hdiv hS 1; have z2 := zz_eq hN hdiv hS 2
  rw [hC 0] at z0; rw [hC 1] at z1; rw [hC 2] at z2
  have b0 := bb_nonneg' (c := c) (N := N) 0; have b1 := bb_nonneg' (c := c) (N := N) 1
  have b2 := bb_nonneg' (c := c) (N := N) 2
  have dd0 := dd_nonneg hN 0; have dd1 := dd_nonneg hN 1; have dd2 := dd_nonneg hN 2
  have o0 := ho 0; have o1 := ho 1; have o2 := ho 2
  unfold gg at T
  simp only [card_empty, Nat.cast_zero, zero_add] at z0 z1 z2
  have kq0 := hR0.le_q; have kq1 := hR1.le_q; have kq2 := hR2.le_q
  obtain ⟨Δ, hΔ⟩ := h3q
  have hqd : c.q / 3 = Δ := by omega
  rw [hqd] at hlt v0m v1m v2m
  exact fin_lt (c.uu 3 0) (c.uu 3 1) (c.uu 3 2) k0 k1 k2 (c.sig 0 + c.sig 1 + c.sig 2)
    (c.ee 0 + c.ee 1 + c.ee 2) Δ v0 v1 v2 (by linarith) (by linarith)
    (by have := hS.e_nonneg 0; have := hS.e_nonneg 1; have := hS.e_nonneg 2; linarith)
    k0' k1' k2' (by linarith [hS.e_nonneg 0]) (by linarith [hS.e_nonneg 1]) (by linarith [hS.e_nonneg 2])
    (hmax3 hS) (U_odd hq hS ho) (hN.uu_nonneg (by norm_num) 0) (hN.uu_nonneg (by norm_num) 1)
    (hN.uu_nonneg (by norm_num) 2) (by omega) (by omega) (by omega) hlt v0n v1n v2n v0m v1m v2m

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeDivSplit =====

/-!
# THREERESIDUES, `q = 3Δ`: the exact count of `σ` (l.47–48)

`P_W = {i ∈ [0, Δ] : 3i ∈ S_W}` (low multiples, `P_W ⊆ [0, Δ − k_W]` by the row), `nm_W` the low points
of `W` through `q` off the multiples, `σ'_Z = 2Δ − |nm_X| − |nm_Y| ≥ 0`, and
`σ_Z = Δ + 1 − |P_X| − |P_Y| + σ'_Z`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

def Pm (c : LiftCfg p) (W : Fin 3) : Finset ℤ := (Icc 0 (c.q / 3)).filter (fun i => 3 * i ∈ c.S W)
def nm (c : LiftCfg p) (W : Fin 3) : Finset ℤ := (c.Sl W).filter (fun x => ¬ (3 : ℤ) ∣ x)
def sgp (c : LiftCfg p) (Z : Fin 3) : ℤ := 2 * (c.q / 3) - (c.nm (Z + 1)).card - (c.nm (Z + 2)).card

theorem Sl_split (hq : 0 ≤ c.q) (h3q : (3 : ℤ) ∣ c.q) (W : Fin 3) :
    ((c.Sl W).card : ℤ) = (c.Pm W).card + (c.nm W).card := by
  classical
  obtain ⟨Δ, hΔ⟩ := h3q
  have hqd : c.q / 3 = Δ := by omega
  have hm : (c.Sl W).filter (fun x => (3 : ℤ) ∣ x) = (c.Pm W).image (fun i => 3 * i) := by
    ext x
    simp only [Sl, Pm, mem_filter, mem_image, mem_Icc, hqd]
    constructor
    · rintro ⟨⟨hx, hxq⟩, ⟨t, rfl⟩⟩
      have := (c.sub W _ hx).1
      exact ⟨t, ⟨⟨by omega, by omega⟩, hx⟩, rfl⟩
    · rintro ⟨t, ⟨⟨h0, h1⟩, hx⟩, rfl⟩
      exact ⟨⟨hx, by omega⟩, ⟨t, rfl⟩⟩
  have h1 := card_filter_add_card_filter_not (s := c.Sl W) (fun x => (3 : ℤ) ∣ x)
  rw [hm, card_image_of_injective _ (fun a b h => by omega)] at h1
  unfold nm; omega

theorem Pm_le (h3q : (3 : ℤ) ∣ c.q) (W : Fin 3) {k : ℤ} (hR : c.Row W k) :
    ((c.Pm W).card : ℤ) ≤ c.q / 3 - k + 1 := by
  classical
  obtain ⟨Δ, hΔ⟩ := h3q
  have hqd : c.q / 3 = Δ := by omega
  rw [hqd]
  have hsub : c.Pm W ⊆ Icc 0 (Δ - k) := by
    intro i hi
    simp only [Pm, mem_filter, mem_Icc, hqd] at hi ⊢
    refine ⟨hi.1.1, ?_⟩
    by_contra hlt; push Not at hlt
    have := hR.min (Δ - i) (by omega) (by omega)
    rw [show c.q - 3 * (Δ - i) = 3 * i by omega] at this
    exact this hi.2
  have := card_le_card hsub
  rw [Int.card_Icc] at this
  have hk := hR.le_q
  omega

theorem card_nonmult (Δ : ℤ) (hΔ : 0 ≤ Δ) :
    (((Icc 0 (3 * Δ)).filter (fun x => ¬ (3 : ℤ) ∣ x)).card : ℤ) = 2 * Δ := by
  classical
  have hm : (Icc 0 (3 * Δ)).filter (fun x => (3 : ℤ) ∣ x) = (Icc 0 Δ).image (fun i => 3 * i) := by
    ext x
    simp only [mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨t, rfl⟩⟩; exact ⟨t, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨t, rfl⟩⟩
  have h1 := card_filter_add_card_filter_not (s := Icc 0 (3 * Δ)) (fun x => (3 : ℤ) ∣ x)
  rw [hm, card_image_of_injective _ (fun a b h => by omega)] at h1
  have h2 := Int.card_Icc 0 (3 * Δ)
  have h3 := Int.card_Icc 0 Δ
  omega

theorem sgp_nonneg (hq : 0 ≤ c.q) (h3q : (3 : ℤ) ∣ c.q) (Z : Fin 3) : 0 ≤ c.sgp Z := by
  classical
  obtain ⟨Δ, hΔ⟩ := h3q
  have hqd : c.q / 3 = Δ := by omega
  set A := c.nm (Z + 1)
  set B := (c.nm (Z + 2)).image (fun z => c.q - z)
  have hB : B.card = (c.nm (Z + 2)).card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hsub : A ∪ B ⊆ (Icc 0 (3 * Δ)).filter (fun x => ¬ (3 : ℤ) ∣ x) := by
    intro t ht
    simp only [A, B, nm, Sl, mem_union, mem_filter, mem_image, mem_Icc] at ht ⊢
    rcases ht with ⟨⟨h1, h2⟩, h3⟩ | ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    · exact ⟨⟨(c.sub _ t h1).1, by omega⟩, h3⟩
    · have := (c.sub _ x h1).1
      refine ⟨⟨by omega, by omega⟩, fun ⟨s, hs⟩ => h3 ⟨Δ - s, by omega⟩⟩
  have hd : Disjoint A B := by
    rw [disjoint_left]; intro t ht ht'
    simp only [A, B, nm, Sl, mem_filter, mem_image] at ht ht'
    obtain ⟨x, ⟨⟨hx, _⟩, _⟩, rfl⟩ := ht'
    exact c.avoid' Z (c.zero_mem Z) ht.1.1 hx (by rw [show 0 + (c.q - x) + x - c.q = 0 by ring]; simp)
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, hB] at this
  have hc := card_nonmult Δ (by omega)
  have hA : A.card = (c.nm (Z + 1)).card := rfl
  unfold sgp; rw [hqd]; omega

theorem sig_eq (hq : 0 ≤ c.q) (h3q : (3 : ℤ) ∣ c.q) (Z : Fin 3) :
    c.sig Z = c.q / 3 + 1 - (c.Pm (Z + 1)).card - (c.Pm (Z + 2)).card + c.sgp Z := by
  have h1 := Sl_split hq h3q (Z + 1)
  have h2 := Sl_split hq h3q (Z + 2)
  obtain ⟨Δ, hΔ⟩ := h3q
  have hqd : c.q / 3 = Δ := by omega
  have hqp : c.qp = c.q + 1 := by unfold qp; omega
  unfold sig sgp; rw [hqp, hqd]; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeDivHigh =====

/-!
# THREERESIDUES, `q = 3Δ`, case `K > 2Δ` (l.47–56)

With `a_X = Δ − k_X + 1 − |P_X| ≥ 0`: `J + 3δ + 4A + 2S' + 4b + 2d₀ + e = 6` (`δ = K − 2Δ ≥ 1`), so
`A = b = 0`, and (6) `3u_X + j_X + g_Y + g_Z + e_X = U + 2 − δ` (`g = σ' + d`) leaves two sides `Y, Z`
with equal `u`, equal `k`, `σ'_Y = σ'_Z = d_Y = d_Z = 0`, and `e_Y = e_Z = 0` or
`e_X = 0, e_Y = e_Z = 1` (`fin_gt`, `div_gt`).
-/

namespace BridgePlan.HalfA

set_option maxHeartbeats 4000000 in
theorem fin_gt (u0 u1 u2 k0 k1 k2 Δ a0 a1 a2 sp0 sp1 sp2 d0 d1 d2 b0 b1 b2 e0 e1 e2 : ℤ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hs0 : 0 ≤ sp0) (hs1 : 0 ≤ sp1) (hs2 : 0 ≤ sp2)
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (B0 : (k2 + k0 - Δ - 1 + a2 + a0 + sp1) + d1 + (k0 + k1 - Δ - 1 + a0 + a1 + sp2) + d2
      + 2 * b0 + b1 + b2 + e0 = u1 + u2 - u0 + 1)
    (B1 : (k0 + k1 - Δ - 1 + a0 + a1 + sp2) + d2 + (k1 + k2 - Δ - 1 + a1 + a2 + sp0) + d0
      + 2 * b1 + b2 + b0 + e1 = u2 + u0 - u1 + 1)
    (B2 : (k1 + k2 - Δ - 1 + a1 + a2 + sp0) + d0 + (k2 + k0 - Δ - 1 + a2 + a0 + sp1) + d1
      + 2 * b2 + b0 + b1 + e2 = u0 + u1 - u2 + 1)
    (k0' : u0 + 1 ≤ k0) (k1' : u1 + 1 ≤ k1) (k2' : u2 + 1 ≤ k2)
    (hodd : (u0 + u1 + u2) % 2 = 1) (hgt : 2 * Δ < k0 + k1 + k2) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧
    ((u1 = u2 ∧ k1 = k2 ∧ sp1 = 0 ∧ sp2 = 0 ∧ d1 = 0 ∧ d2 = 0 ∧
        ((e1 = 0 ∧ e2 = 0) ∨ (e0 = 0 ∧ e1 = 1 ∧ e2 = 1))) ∨
     (u2 = u0 ∧ k2 = k0 ∧ sp2 = 0 ∧ sp0 = 0 ∧ d2 = 0 ∧ d0 = 0 ∧
        ((e2 = 0 ∧ e0 = 0) ∨ (e1 = 0 ∧ e2 = 1 ∧ e0 = 1))) ∨
     (u0 = u1 ∧ k0 = k1 ∧ sp0 = 0 ∧ sp1 = 0 ∧ d0 = 0 ∧ d1 = 0 ∧
        ((e0 = 0 ∧ e1 = 0) ∨ (e2 = 0 ∧ e0 = 1 ∧ e1 = 1)))) := by
  have hA : a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
    have : 4 * (a0 + a1 + a2) ≤ 3 := by linarith
    omega
  have hb : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
    have : 4 * (b0 + b1 + b2) ≤ 3 := by linarith
    omega
  obtain ⟨rfl, rfl, rfl⟩ := hA
  obtain ⟨rfl, rfl, rfl⟩ := hb
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  obtain ⟨j0, rfl⟩ : ∃ j0, k0 = u0 + 1 + j0 := ⟨k0 - u0 - 1, by omega⟩
  obtain ⟨j1, rfl⟩ : ∃ j1, k1 = u1 + 1 + j1 := ⟨k1 - u1 - 1, by omega⟩
  obtain ⟨j2, rfl⟩ : ∃ j2, k2 = u2 + 1 + j2 := ⟨k2 - u2 - 1, by omega⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, Δ = (u0 + u1 + u2 + 3 + j0 + j1 + j2 - δ) / 2 ∧
      2 * Δ = u0 + u1 + u2 + 3 + j0 + j1 + j2 - δ := ⟨u0 + u1 + u2 + 3 + j0 + j1 + j2 - 2 * Δ, by omega, by omega⟩
  obtain ⟨-, hδ⟩ := hδ
  have T : j0 + j1 + j2 + 3 * δ + 2 * (sp0 + sp1 + sp2) + 2 * (d0 + d1 + d2) + (e0 + e1 + e2) = 6 := by
    linarith
  have E0 : 3 * u0 + j0 + (sp1 + d1) + (sp2 + d2) + e0 + δ = u0 + u1 + u2 + 2 := by linarith
  have E1 : 3 * u1 + j1 + (sp2 + d2) + (sp0 + d0) + e1 + δ = u0 + u1 + u2 + 2 := by linarith
  have E2 : 3 * u2 + j2 + (sp0 + d0) + (sp1 + d1) + e2 + δ = u0 + u1 + u2 + 2 := by linarith
  have hJ : (j0 + j1 + j2 + δ) % 2 = 0 := by omega
  have hδ1 : 1 ≤ δ := by linarith
  clear B0 B1 B2 hgt hδ
  have hj0 : 0 ≤ j0 := by linarith
  have hj1 : 0 ≤ j1 := by linarith
  have hj2 : 0 ≤ j2 := by linarith
  clear k0' k1' k2'
  have hd : δ = 1 ∨ δ = 2 := by omega
  rcases hd with rfl | rfl
  · omega
  · omega

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The facts left by `K > 2Δ`, for the side `i` and the two equal sides `i+1, i+2`. -/
def GtFacts (c : LiftCfg p) (N : ℤ) (k : Fin 3 → ℤ) (i : Fin 3) : Prop :=
  c.uu 3 (i + 1) = c.uu 3 (i + 2) ∧ k (i + 1) = k (i + 2) ∧ c.sgp (i + 1) = 0 ∧ c.sgp (i + 2) = 0 ∧
    c.dd N (i + 1) = 0 ∧ c.dd N (i + 2) = 0 ∧
    ((c.ee (i + 1) = 0 ∧ c.ee (i + 2) = 0) ∨ (c.ee i = 0 ∧ c.ee (i + 1) = 1 ∧ c.ee (i + 2) = 1))

theorem div_gt (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (h3q : (3 : ℤ) ∣ c.q) (ho : ∀ i, c.oo 3 i = 0) (k : Fin 3 → ℤ) (hR : ∀ i, c.Row i (k i))
    (hgt : 2 * (c.q / 3) < k 0 + k 1 + k 2) :
    (∀ i, ((c.Pm i).card : ℤ) = c.q / 3 - k i + 1) ∧ (∀ i, c.bb N 3 i = 0) ∧
      (∀ i, c.Cm N 3 i = ∅) ∧ ∃ i, c.GtFacts N k i := by
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have hq0 := hq.le
  obtain ⟨hC, k0', k1', k2', -, -, -⟩ := div_common hN hdiv hS hq ho (hR 0) (hR 1) (hR 2)
  have B0 := bform hN hdiv 0 1 2 d01 d02 d12
  have B1 := bform hN hdiv 1 2 0 d12 d01.symm d02.symm
  have B2 := bform hN hdiv 2 0 1 d02.symm d12.symm d01
  have ha : c.aa = 0 := by unfold aa; omega
  have z0 := zz_eq hN hdiv hS 0; have z1 := zz_eq hN hdiv hS 1; have z2 := zz_eq hN hdiv hS 2
  rw [hC 0] at z0; rw [hC 1] at z1; rw [hC 2] at z2
  simp only [card_empty, Nat.cast_zero, zero_add] at z0 z1 z2
  have s0 := sig_eq hq0 h3q 0; have s1 := sig_eq hq0 h3q 1; have s2 := sig_eq hq0 h3q 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at s0 s1 s2
  have p0 := Pm_le h3q 0 (hR 0); have p1 := Pm_le h3q 1 (hR 1); have p2 := Pm_le h3q 2 (hR 2)
  have o0 := ho 0; have o1 := ho 1; have o2 := ho 2
  unfold gg at B0 B1 B2
  have F := fin_gt (c.uu 3 0) (c.uu 3 1) (c.uu 3 2) (k 0) (k 1) (k 2) (c.q / 3)
    (c.q / 3 - k 0 + 1 - (c.Pm 0).card) (c.q / 3 - k 1 + 1 - (c.Pm 1).card)
    (c.q / 3 - k 2 + 1 - (c.Pm 2).card) (c.sgp 0) (c.sgp 1) (c.sgp 2) (c.dd N 0) (c.dd N 1) (c.dd N 2)
    (c.bb N 3 0) (c.bb N 3 1) (c.bb N 3 2) (c.ee 0) (c.ee 1) (c.ee 2)
    (by linarith) (by linarith) (by linarith)
    (sgp_nonneg hq0 h3q 0) (sgp_nonneg hq0 h3q 1) (sgp_nonneg hq0 h3q 2)
    (dd_nonneg hN 0) (dd_nonneg hN 1) (dd_nonneg hN 2)
    (bb_nonneg' 0) (bb_nonneg' 1) (bb_nonneg' 2) (hS.e_nonneg 0) (hS.e_nonneg 1) (hS.e_nonneg 2)
    (by linarith) (by linarith) (by linarith) k0' k1' k2' (U_odd hq hS ho) hgt
  obtain ⟨a0, a1, a2, b0, b1, b2, hcase⟩ := F
  have e0 : ((c.Pm 0).card : ℤ) = c.q / 3 - k 0 + 1 := by linarith
  have e1 : ((c.Pm 1).card : ℤ) = c.q / 3 - k 1 + 1 := by linarith
  have e2 : ((c.Pm 2).card : ℤ) = c.q / 3 - k 2 + 1 := by linarith
  refine ⟨fun i => ?_, fun i => ?_, hC, ?_⟩
  · match i with
    | ⟨0, _⟩ => exact e0
    | ⟨1, _⟩ => exact e1
    | ⟨2, _⟩ => exact e2
  · match i with
    | ⟨0, _⟩ => exact b0
    | ⟨1, _⟩ => exact b1
    | ⟨2, _⟩ => exact b2
  · rcases hcase with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeDivSame =====

/-!
# THREERESIDUES, `q = 3Δ`, `K > 2Δ`: the two equal sides coincide (l.57)

Low multiples: `P_W = [0, Δ − k_W]` exactly; low non-multiples: both are the reflected complement of
the third side (`σ' = 0`); after `q`, in the middle and at the top as in DENSEFOUR.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem sides_equal_low (hN : c.Cut N) (i : Fin 3) (hL : c.L (i + 1) = c.L (i + 2))
    (hlow0 : ∀ x, 0 ≤ x → x ≤ c.q → (x ∈ c.S (i + 1) ↔ x ∈ c.S (i + 2))) (hd1 : c.dd N (i + 1) = 0)
    (hd2 : c.dd N (i + 2) = 0)
    (hlow : ∀ x, c.qp ≤ x → x ≤ N - c.m (i + 1) → (x ∈ c.S (i + 1) ↔ x ∈ c.S (i + 2)))
    (hhigh : c.defic (i + 1) 0 N = c.defic (i + 2) 0 N) : c.S (i + 1) = c.S (i + 2) := by
  have hm : c.m (i + 1) = c.m (i + 2) := by unfold m; rw [hL]
  have e11 := fin3_11 i; have e12 := fin3_12 i; have e21 := fin3_21 i; have e22 := fin3_22 i
  have hLi := hN.hL (i + 1)
  have hQ := hN.hQ
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  have hmem : ∀ j, ∀ x, c.L j - N ≤ x → x ≤ c.L j → (x ∈ c.S j ↔ c.L j - x ∈ c.defic j 0 N) := by
    intro j x h1 h2
    simp only [defic, mem_filter, mem_image]
    constructor
    · intro hx; exact ⟨⟨x, hx, rfl⟩, by omega, by omega⟩
    · rintro ⟨⟨y, hy, hyx⟩, -⟩; rwa [show x = y by omega]
  ext x
  by_cases hxr : x < 0 ∨ c.L (i + 1) < x
  · constructor
    · intro hx; have := c.sub _ x hx; omega
    · intro hx; have := c.sub _ x hx; omega
  push Not at hxr
  obtain ⟨hx0, hxL⟩ := hxr
  by_cases hxq : x ≤ c.q
  · exact hlow0 x hx0 hxq
  · push Not at hxq
    have hqp : c.qp ≤ x := by unfold qp; omega
    by_cases hxlow : x ≤ N - c.m (i + 1)
    · exact hlow x hqp hxlow
    · push Not at hxlow
      by_cases hxhi : c.L (i + 1) - N ≤ x
      · rw [hmem (i + 1) x hxhi hxL, hmem (i + 2) x (by rw [← hL]; exact hxhi) (by rw [← hL]; exact hxL),
          hhigh, hL]
      · push Not at hxhi
        have hxI1 : x ∈ c.Imid N (i + 1) := by simp only [Imid, mem_Icc]; constructor <;> omega
        have hxI2 : x ∈ c.Imid N (i + 2) := by
          simp only [Imid, mem_Icc]; rw [← hm, ← hL]; constructor <;> omega
        set y := p + c.q - c.L (i + 2) - x
        have hmi : c.m i = c.q' - c.L i := rfl
        have hm1 : c.m (i + 1) = c.q' - c.L (i + 1) := rfl
        have hyI : y ∈ c.Imid N i := by
          simp only [Imid, mem_Icc] at hxI1 ⊢; rw [hmi]; rw [hm1] at hxI1; constructor <;> omega
        have k1 := dd_zero_iff hN (i + 1) hd1 x (by rw [e11]; exact hxI2)
        have k2 := dd_zero_iff hN (i + 2) hd2 y (by rw [e21]; exact hyI)
        rw [e11, e12] at k1; rw [e21, e22] at k2
        rw [show p + c.q - c.L (i + 2) - y = x by simp only [y]; ring] at k2
        rw [k1, hL]
        constructor
        · intro hx hy; exact (k2.1 hy) hx
        · intro hy; by_contra hx; exact hy (k2.2 hx)


theorem sgp_zero_iff (hq : 0 ≤ c.q) (h3q : (3 : ℤ) ∣ c.q) (Z : Fin 3) (h0 : c.sgp Z = 0) (x : ℤ)
    (hx0 : 0 ≤ x) (hxq : x ≤ c.q) (hx3 : ¬ (3 : ℤ) ∣ x) : x ∈ c.S (Z + 1) ↔ c.q - x ∉ c.S (Z + 2) := by
  classical
  obtain ⟨Δ, hΔ⟩ := h3q
  have hqd : c.q / 3 = Δ := by omega
  set A := c.nm (Z + 1)
  set B := (c.nm (Z + 2)).image (fun z => c.q - z)
  have hB : B.card = (c.nm (Z + 2)).card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hA : A.card = (c.nm (Z + 1)).card := rfl
  have hc := card_nonmult Δ (by omega)
  have key := mem_iff_of_fill (A := A) (B := B) (I := (Icc 0 (3 * Δ)).filter (fun x => ¬ (3 : ℤ) ∣ x))
    (by intro t ht; simp only [A, nm, Sl, mem_filter, mem_Icc] at ht ⊢
        exact ⟨⟨(c.sub _ t ht.1.1).1, by omega⟩, ht.2⟩)
    (by intro t ht; simp only [B, nm, Sl, mem_image, mem_filter, mem_Icc] at ht ⊢
        obtain ⟨z, ⟨⟨hz, hzq⟩, h3⟩, rfl⟩ := ht; have := (c.sub _ z hz).1
        exact ⟨⟨by omega, by omega⟩, fun ⟨s, hs⟩ => h3 ⟨Δ - s, by omega⟩⟩)
    (by rw [disjoint_left]; intro t ht ht'
        simp only [A, B, nm, Sl, mem_filter, mem_image] at ht ht'
        obtain ⟨z, ⟨⟨hz, _⟩, _⟩, hzt⟩ := ht'
        exact c.avoid' Z (c.zero_mem Z) ht.1.1 hz (by rw [show 0 + t + z - c.q = 0 by omega]; simp))
    (by unfold sgp at h0; rw [hqd] at h0; omega)
    x (by simp only [mem_filter, mem_Icc]; exact ⟨⟨hx0, by omega⟩, hx3⟩)
  simp only [A, B, nm, Sl, mem_filter, mem_image] at key
  constructor
  · intro hxs hz
    exact (key.1 ⟨⟨hxs, hxq⟩, hx3⟩) ⟨c.q - x, ⟨⟨hz, by omega⟩, fun ⟨s, hs⟩ => hx3 ⟨Δ - s, by omega⟩⟩, by ring⟩
  · intro hz
    refine (key.2 ?_).1.1
    rintro ⟨z, ⟨⟨hz', _⟩, _⟩, hzx⟩
    exact hz (by rw [show c.q - x = z by omega]; exact hz')

theorem Pm_full (h3q : (3 : ℤ) ∣ c.q) (W : Fin 3) {k : ℤ} (hR : c.Row W k)
    (hP : ((c.Pm W).card : ℤ) = c.q / 3 - k + 1) (t : ℤ) (ht0 : 0 ≤ t) (ht : t ≤ c.q / 3) :
    3 * t ∈ c.S W ↔ t ≤ c.q / 3 - k := by
  classical
  obtain ⟨Δ, hΔ⟩ := h3q
  have hqd : c.q / 3 = Δ := by omega
  rw [hqd] at hP ht ⊢
  have hsub : c.Pm W ⊆ Icc 0 (Δ - k) := by
    intro i hi
    simp only [Pm, mem_filter, mem_Icc, hqd] at hi ⊢
    refine ⟨hi.1.1, ?_⟩
    by_contra hlt; push Not at hlt
    have := hR.min (Δ - i) (by omega) (by omega)
    rw [show c.q - 3 * (Δ - i) = 3 * i by omega] at this
    exact this hi.2
  have hk := hR.le_q
  have heq : c.Pm W = Icc 0 (Δ - k) :=
    eq_of_subset_of_card_le hsub (by have := Int.card_Icc 0 (Δ - k); omega)
  constructor
  · intro h
    have : t ∈ c.Pm W := by simp only [Pm, mem_filter, mem_Icc, hqd]; exact ⟨⟨ht0, ht⟩, h⟩
    rw [heq, mem_Icc] at this; exact this.2
  · intro h
    have : t ∈ c.Pm W := by rw [heq, mem_Icc]; exact ⟨ht0, h⟩
    simp only [Pm, mem_filter] at this; exact this.2

theorem defic_eq_mult (hdiv : c.DivCut N 3) (W : Fin 3) (hC : c.Cm N 3 W = ∅) (v : ℤ) :
    v ∈ c.defic W 0 N ↔ 0 ≤ v ∧ v ≤ N ∧ (3 : ℤ) ∣ v := by
  constructor
  · intro hv
    have h3 := hdiv W v hv
    simp only [defic, mem_filter] at hv
    exact ⟨hv.2.1, hv.2.2, h3⟩
  · rintro ⟨h0, h1, ⟨t, rfl⟩⟩
    by_contra hv
    have : t ∈ c.Cm N 3 W := by
      simp only [Cm, mem_filter, mem_Icc]
      exact ⟨⟨by omega, (Int.le_ediv_iff_mul_le (by norm_num)).2 (by linarith)⟩, hv⟩
    rw [hC] at this; simp at this

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeDivEnd =====

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- **THREERESIDUES l.47–57** (finite form): `q = 3Δ`, `K > 2Δ` leaves two equal lifted sides `i+1, i+2`
with `e_{i+1} = e_{i+2} = 0`, or `e_i = 0` and `e_{i+1} = e_{i+2} = 1`. -/
theorem gt_same (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (h3q : (3 : ℤ) ∣ c.q) (ho : ∀ i, c.oo 3 i = 0) (k : Fin 3 → ℤ) (hR : ∀ i, c.Row i (k i))
    (hgt : 2 * (c.q / 3) < k 0 + k 1 + k 2) :
    ∃ i, c.S (i + 1) = c.S (i + 2) ∧
      ((c.ee (i + 1) = 0 ∧ c.ee (i + 2) = 0) ∨ (c.ee i = 0 ∧ c.ee (i + 1) = 1 ∧ c.ee (i + 2) = 1)) := by
  obtain ⟨hP, hb, hC, i, hu, hk, sp1, sp2, d1, d2, he⟩ := div_gt hN hdiv hS hq h3q ho k hR hgt
  refine ⟨i, ?_, he⟩
  have hq0 := hq.le
  have hL : c.L (i + 1) = c.L (i + 2) := by
    apply L_eq_of_D; rw [D_three hq ho, D_three hq ho, hu]
  have hm : c.m (i + 1) = c.m (i + 2) := by unfold m; rw [hL]
  have e11 := fin3_11 i; have e12 := fin3_12 i; have e21 := fin3_21 i; have e22 := fin3_22 i
  apply sides_equal_low hN i hL _ d1 d2
  · intro x hx1 hx2
    rw [low_iff (by norm_num) hN (i + 1) (dense_three hN hdiv hS _) (hb _) x hx1 hx2,
      low_iff (by norm_num) hN (i + 2) (dense_three hN hdiv hS _) (hb _) x hx1 (by rw [← hm]; exact hx2), hm]
  · ext v; rw [defic_eq_mult hdiv _ (hC _), defic_eq_mult hdiv _ (hC _)]
  · intro x hx0 hxq
    by_cases h3 : (3 : ℤ) ∣ x
    · obtain ⟨t, rfl⟩ := h3
      obtain ⟨Δ, hΔ⟩ := h3q
      have hqd : c.q / 3 = Δ := by omega
      rw [Pm_full ⟨Δ, hΔ⟩ (i + 1) (hR _) (hP _) t (by omega) (by omega),
        Pm_full ⟨Δ, hΔ⟩ (i + 2) (hR _) (hP _) t (by omega) (by omega), hk]
    · have n3 : ¬ (3 : ℤ) ∣ c.q - x := fun h => h3 (by simpa using dvd_sub h3q h)
      have a1 := sgp_zero_iff hq0 h3q (i + 1) sp1 x hx0 hxq h3
      have a2 := sgp_zero_iff hq0 h3q (i + 2) sp2 (c.q - x) (by omega) (by omega) n3
      rw [e11, e12] at a1; rw [e21, e22, show c.q - (c.q - x) = x by ring] at a2
      rw [a1]
      constructor
      · intro h hc; exact (a2.1 hc) h
      · intro h; by_contra hx; exact h (a2.2 hx)

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeZeroExtremal =====

/-!
# THREERESIDUES, all `D ≡ 0 (mod 3)` (l.14–57), for a lifted extremal failure

Assembly of `three_zero_all`, `three_zero_two` (`3 ∤ q`), `three_zero_div_lt`, `K_ne` and `gt_same` with
the corrections (`q = 3Δ`).
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

/-- Side `W` has an outlier: a low point `x ≤ q` with `x ≡ q (mod 3)`. -/
def LiftCfg.Active {p : ℕ} (c : LiftCfg p) (W : Fin 3) : Prop :=
  ∃ x ∈ c.S W, x ≤ c.q ∧ (3 : ℤ) ∣ c.q - x

/-- **THREERESIDUES l.14–57**: with all `D_X ≡ 0 (mod 3)`, an exact cut at divisor three, `q > 0` and two
distinct active sides, a lifted extremal failure (`r ≥ 10`) is impossible. -/
theorem three_zero_extremal (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N : ℤ) (hN : c.Cut N) (hdiv : c.DivCut N 3) (hq : 0 < c.q) (ho : ∀ i, c.oo 3 i = 0)
    (X Y : Fin 3) (hXY : X ≠ Y) (hX : c.Active X) (hY : c.Active Y) : False := by
  have hS := sizeHyp_of_extremal hL3 hE c hc hr (by norm_num) hN hdiv
  have hrow : ∀ W, c.Active W → ∃ k, c.Row W k := fun W ⟨x, hx, hxq, h3⟩ => LiftCfg.exists_row W x hx hxq h3
  by_cases h3q : (3 : ℤ) ∣ c.q
  · choose k hk using fun W => LiftCfg.rows_of_div hq.le h3q W
    rcases lt_trichotomy (k 0 + k 1 + k 2) (2 * (c.q / 3)) with h | h | h
    · exact LiftCfg.three_zero_div_lt hN hdiv hS hq h3q ho (hk 0) (hk 1) (hk 2) h
    · exact LiftCfg.K_ne hq.le h3q (hk 0) (hk 1) (hk 2) h
    · obtain ⟨i, hsame, he⟩ := LiftCfg.gt_same hN hdiv hS hq h3q ho k hk h
      exact corrections_contra hE c hc (by omega) i hsame he
  · have h3rd : ∀ X Y : Fin 3, X ≠ Y → ∃ Z, X ≠ Z ∧ Y ≠ Z := by decide
    obtain ⟨Z, hXZ, hYZ⟩ := h3rd X Y hXY
    obtain ⟨kX, hkX⟩ := hrow X hX
    obtain ⟨kY, hkY⟩ := hrow Y hY
    by_cases hZ : c.Active Z
    · obtain ⟨kZ, hkZ⟩ := hrow Z hZ
      have hall : ∀ W, ∃ k, c.Row W k := by
        intro W
        have : W = X ∨ W = Y ∨ W = Z := by
          fin_cases W <;> fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp at hXY hXZ hYZ ⊢
        rcases this with rfl | rfl | rfl
        · exact ⟨_, hkX⟩
        · exact ⟨_, hkY⟩
        · exact ⟨_, hkZ⟩
      obtain ⟨k0, h0⟩ := hall 0; obtain ⟨k1, h1⟩ := hall 1; obtain ⟨k2, h2⟩ := hall 2
      exact LiftCfg.three_zero_all hN hdiv hS hq h3q ho h0 h1 h2
    · exact LiftCfg.three_zero_two hN hdiv hS hq h3q ho X Y Z hXY hXZ hYZ hkX hkY
        (fun x hx hxq h3 => hZ ⟨x, hx, hxq, h3⟩)

end BridgePlan.HalfA
