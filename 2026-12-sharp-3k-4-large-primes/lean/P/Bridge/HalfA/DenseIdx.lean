import P.Bridge.HalfA.Endpoint2

-- ===== DenseIndex =====

/-!
# ENDPOINT (E6), I8: two dense ends have indices `h = k = 3` (TIPS l.65–69)

A collision `s` of the pair opposite side `i` has `0 ≤ s ≤ D_i`, its low summands are multiples of `h`
and its high deficits multiples of `k`, so `h ∣ s`, `k ∣ D_i − s`. Hence every common divisor of `h, k`
divides `D_i` (one collision per pair), at least one `D ≥ 2J` (`J = lcm(h, k)`, three collisions on the
pair opposite a largest side; all pairs if `e = 0`), and with `T ≤ 6 + 2 Σ ⌊D/J⌋` only `h = k = 3`
survives (`Σ D` is odd).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

-- ===== DenseCharge =====

/-- Points `t ∈ [0, D]` with `h ∣ t`, `k ∣ D − t`: two of them differ by a common multiple, so at most
`⌊D/J⌋ + 1` for `J` dividing every common multiple of `h` and `k`. -/
theorem ap_count {h k J D : ℤ} (hD : 0 ≤ D) (hJ : 0 < J) (hJd : ∀ t, h ∣ t → k ∣ t → J ∣ t) :
    ((((Icc 0 D).filter (fun t => h ∣ t ∧ k ∣ D - t))).card : ℤ) ≤ D / J + 1 := by
  set A := (Icc 0 D).filter (fun t => h ∣ t ∧ k ∣ D - t)
  rcases A.eq_empty_or_nonempty with hA | hA
  · rw [hA, card_empty]; push_cast
    have := Int.ediv_nonneg hD hJ.le; omega
  · set t0 := A.min' hA
    have ht0 : t0 ∈ A := min'_mem A hA
    have ht0' : ∀ t ∈ A, t0 ≤ t := fun t ht => min'_le A t ht
    simp only [A, mem_filter, mem_Icc] at ht0
    have := card_le_card_of_injOn (fun t => (t - t0) / J) (s := A) (t := Icc 0 (D / J)) (fun t ht => by
        have hle := ht0' t ht
        simp only [A, coe_filter, mem_Icc, Set.mem_setOf_eq, coe_Icc, Set.mem_Icc, mem_coe, mem_filter] at ht ⊢
        exact ⟨Int.ediv_nonneg (by omega) hJ.le, Int.ediv_le_ediv hJ (by omega)⟩)
      (fun t ht t' ht' he => by
        have k1 := ht0' t ht; have k2 := ht0' t' ht'
        simp only [A, coe_filter, Set.mem_setOf_eq, mem_coe, mem_filter, mem_Icc] at ht ht'
        have d1 : J ∣ t - t0 := hJd _ (dvd_sub ht.2.1 ht0.2.1) (by
          have := dvd_sub ht0.2.2 ht.2.2; rwa [show D - t0 - (D - t) = t - t0 by ring] at this)
        have d2 : J ∣ t' - t0 := hJd _ (dvd_sub ht'.2.1 ht0.2.1) (by
          have := dvd_sub ht0.2.2 ht'.2.2; rwa [show D - t0 - (D - t') = t' - t0 by ring] at this)
        obtain ⟨a, ha⟩ := d1; obtain ⟨b, hb⟩ := d2
        simp only [ha, hb, Int.mul_ediv_cancel_left _ hJ.ne'] at he
        have : t - t0 = t' - t0 := by rw [ha, hb, he]
        linarith)
    have h2 : ((Icc 0 (D / J)).card : ℤ) = D / J + 1 := by
      rw [Int.card_Icc]; have : 0 ≤ D / J := Int.ediv_nonneg (by omega) hJ.le; omega
    omega

/-- TIPS (2) at two dense ends, side `0`: `E₀ ≤ ⌊D₁/J⌋ + ⌊D₂/J⌋ + 2`. -/
theorem charge_dense0 {h k J N : ℤ} (hJ : 0 < J) (hJd : ∀ t, h ∣ t → k ∣ t → J ∣ t)
    (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) (hN1 : c.D 1 ≤ N) (hN2 : c.D 2 ≤ N)
    (hq : c.D 1 + c.D 2 < c.q) (hq' : c.D 1 + c.D 2 < c.q')
    (hlo : ∀ i, ∀ x ∈ c.S i, x ≤ N → h ∣ x) (hhi : ∀ i, ∀ v ∈ c.V i, v ≤ N → k ∣ v) :
    c.E 0 ≤ c.D 1 / J + c.D 2 / J + 2 := by
  have h0 := c.charge_two0 hD1 hD2 hq hq'
  have k : ∀ (Z : Fin 3) (D : ℤ), D ≤ N → c.chS Z D ⊆ (Icc 0 D).filter (fun t => h ∣ t ∧ k ∣ D - t) :=
    fun Z D hDN t ht => by
      simp only [chS, mem_filter, mem_Icc] at ht ⊢
      exact ⟨ht.1, hlo Z t ht.2.1 (by omega), hhi Z _ ht.2.2 (by omega)⟩
  have a := (card_le_card (k 2 _ hN1)); have b := (card_le_card (k 1 _ hN2))
  have a' := ap_count hD1 hJ hJd; have b' := ap_count hD2 hJ hJd
  push_cast at *; omega

/-- **Both ends dense, charge sum** (TIPS l.67): `T ≤ 6 + 2 (⌊D₀/J⌋ + ⌊D₁/J⌋ + ⌊D₂/J⌋)`. -/
theorem dense_dense_sum {h k J N : ℤ} (hJ : 0 < J) (hJd : ∀ t, h ∣ t → k ∣ t → J ∣ t)
    (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hlo : ∀ i, ∀ x ∈ c.S i, x ≤ N → h ∣ x) (hhi : ∀ i, ∀ v ∈ c.V i, v ≤ N → k ∣ v) :
    c.E 0 + c.E 1 + c.E 2 ≤ 6 + 2 * (c.D 0 / J + c.D 1 / J + c.D 2 / J) := by
  have key : ∀ c' : LiftCfg p, (∀ i, 0 ≤ c'.D i ∧ c'.D i ≤ N) → c'.q = c.q → c'.q' = c.q' →
      (∀ i, ∀ x ∈ c'.S i, x ≤ N → h ∣ x) → (∀ i, ∀ v ∈ c'.V i, v ≤ N → k ∣ v) →
      c'.E 0 ≤ c'.D 1 / J + c'.D 2 / J + 2 := by
    intro c' hD' hqq hqq' hlo' hhi'
    have := hD' 1; have := hD' 2
    exact c'.charge_dense0 hJ hJd (hD' 1).1 (hD' 2).1 (hD' 1).2 (hD' 2).2 (by rw [hqq]; omega)
      (by rw [hqq']; omega) hlo' hhi'
  have a := key c hD rfl rfl hlo hhi
  have b := key c.rot (fun i => by rw [rot_D]; exact hD _) rfl (rot_q' c) (fun i => hlo (i + 1))
    (fun i => by rw [rot_V]; exact hhi (i + 1))
  have d := key c.rot.rot (fun i => by rw [rot_D, rot_D]; exact hD _) rfl (by rw [rot_q', rot_q'])
    (fun i => hlo (i + 1 + 1)) (fun i => by rw [rot_V, rot_V]; exact hhi (i + 1 + 1))
  simp only [rot_E, rot_D] at b d
  change c.E 1 ≤ c.D 2 / J + c.D 0 / J + 2 at b
  change c.E 2 ≤ c.D 0 / J + c.D 1 / J + 2 at d
  linarith

-- ===== DenseIndexProof =====

/-- Collisions of the pair opposite side `i`. -/
def colS (c : LiftCfg p) (i : Fin 3) : Finset ℤ :=
  (c.S (i + 1) + c.S (i + 2)).filter (fun s => s + (p : ℤ) ∈ c.S (i + 1) + c.S (i + 2))

/-- A collision lies in `[0, D_i]` with `h ∣ s` and `k ∣ D_i − s`. -/
theorem colS_sub {h k N : ℤ} (i : Fin 3) (hDN : c.D i ≤ N)
    (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → h ∣ x) (hhi : ∀ j, ∀ v ∈ c.V j, v ≤ N → k ∣ v) :
    c.colS i ⊆ (Icc 0 (c.D i)).filter (fun t => h ∣ t ∧ k ∣ c.D i - t) := by
  intro s hs
  simp only [colS, mem_filter, Finset.mem_add] at hs
  obtain ⟨⟨y, hy, z, hz, rfl⟩, ⟨y', hy', z', hz', hyz⟩⟩ := hs
  have hDi := c.D_eq i
  have b1 := c.sub _ y hy; have b2 := c.sub _ z hz; have b3 := c.sub _ y' hy'; have b4 := c.sub _ z' hz'
  simp only [mem_filter, mem_Icc]
  refine ⟨⟨by omega, by omega⟩, dvd_add (hlo _ y hy (by omega)) (hlo _ z hz (by omega)), ?_⟩
  have e1 : c.L (i + 1) - y' ∈ c.V (i + 1) := mem_image.2 ⟨y', hy', rfl⟩
  have e2 : c.L (i + 2) - z' ∈ c.V (i + 2) := mem_image.2 ⟨z', hz', rfl⟩
  have := dvd_add (hhi _ _ e1 (by omega)) (hhi _ _ e2 (by omega))
  rwa [show c.L (i + 1) - y' + (c.L (i + 2) - z') = c.D i - (y + z) by omega] at this

/-- **Index three at two dense ends** (TIPS l.65–69). -/
theorem dense_index_three {h k N e : ℤ} (hh : 2 ≤ h) (hk : 2 ≤ k) (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N)
    (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → h ∣ x) (hhi : ∀ j, ∀ v ∈ c.V j, v ≤ N → k ∣ v)
    (hcoll : ∀ i, (c.colS i).Nonempty) (h3 : ∃ i0, 3 ≤ (c.colS i0).card)
    (h3e : e = 0 → ∀ i, 3 ≤ (c.colS i).card)
    (he : 0 ≤ e ∧ e % 2 = 0) (htot : c.D 0 + c.D 1 + c.D 2 = 2 * (c.E 0 + c.E 1 + c.E 2) - 9 - e) :
    h = 3 ∧ k = 3 := by
  set J := lcm h k with hJdef
  have hJ : 0 < J := by rw [hJdef, ← Int.coe_lcm]; exact_mod_cast Int.lcm_pos (by omega) (by omega)
  have hJd : ∀ t, h ∣ t → k ∣ t → J ∣ t := fun t a b => lcm_dvd a b
  have hhJ : h ∣ J := dvd_lcm_left h k
  have hkJ : k ∣ J := dvd_lcm_right h k
  clear_value J
  have hsum := c.dense_dense_sum hJ hJd hD hq hq' hlo hhi
  -- counts of collisions
  have cnt : ∀ i, ((c.colS i).card : ℤ) ≤ c.D i / J + 1 := fun i => by
    have := card_le_card (c.colS_sub i (hD i).2 hlo hhi)
    have := ap_count (hD i).1 hJ hJd (h := h) (k := k) (D := c.D i)
    omega
  -- every common divisor of `h` and `k` divides each `D`
  have cdiv : ∀ g : ℤ, g ∣ h → g ∣ k → ∀ i, g ∣ c.D i := fun g gh gk i => by
    obtain ⟨s, hs⟩ := hcoll i
    have := c.colS_sub i (hD i).2 hlo hhi hs
    simp only [mem_filter] at this
    have := dvd_add (gh.trans this.2.1) (gk.trans this.2.2)
    rwa [show s + (c.D i - s) = c.D i by ring] at this
  have fl : ∀ i, J * (c.D i / J) ≤ c.D i := fun i => by
    have := Int.emod_add_mul_ediv (c.D i) J; have := Int.emod_nonneg (c.D i) hJ.ne'; linarith
  have fl0 : ∀ i, 0 ≤ c.D i / J := fun i => Int.ediv_nonneg (hD i).1 hJ.le
  obtain ⟨i0, hi0⟩ := h3
  have big : 2 ≤ c.D i0 / J := by have := cnt i0; omega
  have f0 := fl 0; have f1 := fl 1; have f2 := fl 2
  have z0 := fl0 0; have z1 := fl0 1; have z2 := fl0 2
  generalize c.E 0 + c.E 1 + c.E 2 = T at *
  -- `J ≤ 4`
  have hJ4 : J ≤ 4 := by
    by_contra hJ5
    push Not at hJ5
    have hbigD : 2 * J ≤ c.D i0 := by have := fl i0; nlinarith
    have hsumD : 2 * J ≤ c.D 0 + c.D 1 + c.D 2 := by
      have := (hD 0).1; have := (hD 1).1; have := (hD 2).1
      fin_cases i0 <;> simp at hbigD <;> linarith
    have key : J * T ≤ 6 * J + 2 * (c.D 0 + c.D 1 + c.D 2) := by nlinarith
    rcases eq_or_lt_of_le (show (5 : ℤ) ≤ J by omega) with h5 | h6
    · subst h5
      rcases eq_or_lt_of_le he.1 with he0 | he2
      · have hall := h3e he0.symm
        have a0 := cnt 0; have a1 := cnt 1; have a2 := cnt 2
        have b0 := hall 0; have b1 := hall 1; have b2 := hall 2
        rw [← he0] at htot
        omega
      · omega
    · nlinarith
  -- small `J`: `h`, `k` divide `J ≤ 4`
  have hhle : h ≤ J := Int.le_of_dvd hJ hhJ
  have hkle : k ≤ J := Int.le_of_dvd hJ hkJ
  have hodd : ¬ (2 : ℤ) ∣ c.D 0 + c.D 1 + c.D 2 := by omega
  have two : ¬ ((2 : ℤ) ∣ h ∧ (2 : ℤ) ∣ k) := fun ⟨a, b⟩ =>
    hodd (dvd_add (dvd_add (cdiv 2 a b 0) (cdiv 2 a b 1)) (cdiv 2 a b 2))
  have hJcases : J = 2 ∨ J = 3 ∨ J = 4 := by omega
  rcases hJcases with hJ2 | hJ3 | hJ4'
  · rw [hJ2] at hhJ hkJ hhle hkle
    exfalso; apply two
    have e1 : h = 2 := by omega
    have e2 : k = 2 := by omega
    rw [e1, e2]; exact ⟨dvd_refl _, dvd_refl _⟩
  · rw [hJ3] at hhJ hkJ hhle hkle
    have : h = 3 := by
      rcases (show h = 2 ∨ h = 3 by omega) with h2 | h3
      · rw [h2] at hhJ; norm_num at hhJ
      · exact h3
    have : k = 3 := by
      rcases (show k = 2 ∨ k = 3 by omega) with h2 | h3
      · rw [h2] at hkJ; norm_num at hkJ
      · exact h3
    exact ⟨by assumption, by assumption⟩
  · rw [hJ4'] at hhJ hkJ hhle hkle
    exfalso; apply two
    constructor
    · rcases (show h = 2 ∨ h = 3 ∨ h = 4 by omega) with h2 | h3 | h4
      · rw [h2]
      · rw [h3] at hhJ; norm_num at hhJ
      · rw [h4]; norm_num
    · rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with h2 | h3 | h4
      · rw [h2]
      · rw [h3] at hkJ; norm_num at hkJ
      · rw [h4]; norm_num

end LiftCfg

end BridgePlan.HalfA
