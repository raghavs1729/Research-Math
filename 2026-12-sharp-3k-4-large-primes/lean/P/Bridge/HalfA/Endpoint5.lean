import P.Bridge.HalfA.Endpoint2
import P.Bridge.HalfA.Endpoint4

-- ===== TwoSparse =====

/-!
# ENDPOINT (E6), I6: both ends sparse (TIPS "Sparse ends", ENDPOINT l.83)

Integer addition: the low sums of `X, Z` through `M` and `D_Y` minus the high sums through `M` are
missing positions `q − s` of `Y` with `s ∈ [D_Y − N, N]` (for `2M ≤ N`, `D_Y ≤ N`). Hence
`H_Y ≥ max(l_X + l_Z, u_X + u_Z) − 1`, and with `reflect_ends0` summed over the three rotations
`T ≤ 6 + 2 Σ_X (n_X(N) − n_X(M))`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- Low points of `Y` through `M`. -/
def loC (c : LiftCfg p) (Y : Fin 3) (M : ℤ) : Finset ℤ := (c.S Y).filter (fun x => x ≤ M)

/-- High deficits of `Y` through `M`. -/
def hiC (c : LiftCfg p) (Y : Fin 3) (M : ℤ) : Finset ℤ := (c.V Y).filter (fun v => v ≤ M)

theorem nEnds_eq (Y : Fin 3) (N : ℤ) : c.nEnds Y N = (c.loC Y N).card + (c.hiC Y N).card := rfl

theorem loC_nonempty (Y : Fin 3) {M : ℤ} (hM : 0 ≤ M) : (c.loC Y M).Nonempty :=
  ⟨0, mem_filter.2 ⟨c.zero_mem Y, hM⟩⟩

theorem hiC_nonempty (Y : Fin 3) {M : ℤ} (hM : 0 ≤ M) : (c.hiC Y M).Nonempty :=
  ⟨0, mem_filter.2 ⟨mem_image.2 ⟨c.L Y, c.L_mem Y, sub_self _⟩, hM⟩⟩

theorem D_eq3 (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) : c.D Y = c.L X + c.L Z - p := by
  have := sum3 c.L X Y Z hXY hXZ hYZ
  unfold D P; linarith

/-- Low sums are missing positions. -/
theorem missH_low (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {M N : ℤ} (hM : 0 ≤ M)
    (hMN : 2 * M ≤ N) (hDN : c.D Y ≤ N) :
    ((c.loC X M).card : ℤ) + (c.loC Z M).card - 1 ≤ (c.missH Y (c.D Y) N).card := by
  have hsub : c.loC X M + c.loC Z M ⊆ c.missH Y (c.D Y) N := by
    intro s hs
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_add.1 hs
    simp only [loC, mem_filter] at hx hz
    have hx0 := (c.sub X x hx.1).1
    have hz0 := (c.sub Z z hz.1).1
    simp only [missH, mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, fun hy => ?_⟩
    exact c.avoid_three (Ne.symm hXY) hYZ hXZ hy hx.1 hz.1 (by ring)
  have h1 := cauchy_davenport_add_of_linearOrder_isCancelAdd (loC_nonempty (c := c) X hM) (loC_nonempty (c := c) Z hM)
  have h2 := card_le_card hsub
  have h3 : 1 ≤ (c.loC X M).card := card_pos.2 (loC_nonempty X hM)
  omega

/-- `D_Y` minus high sums are missing positions. -/
theorem missH_high (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {M N : ℤ} (hM : 0 ≤ M)
    (hMN : 2 * M ≤ N) (hDN : c.D Y ≤ N) :
    ((c.hiC X M).card : ℤ) + (c.hiC Z M).card - 1 ≤ (c.missH Y (c.D Y) N).card := by
  have hD := c.D_eq3 X Y Z hXY hXZ hYZ
  have hsub : (c.hiC X M + c.hiC Z M).image (fun w => c.D Y - w) ⊆ c.missH Y (c.D Y) N := by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hs
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hw
    simp only [hiC, V, mem_filter, mem_image] at hu hv
    obtain ⟨⟨x, hx, rfl⟩, hu⟩ := hu
    obtain ⟨⟨z, hz, rfl⟩, hv⟩ := hv
    have hx1 := (c.sub X x hx).2
    have hz1 := (c.sub Z z hz).2
    simp only [missH, mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, fun hy => ?_⟩
    apply c.avoid_any X Y Z hXY hXZ hYZ hx hy hz
    rw [show x + (c.q - (c.D Y - (c.L X - x + (c.L Z - z)))) + z - c.q = (p : ℤ) by rw [hD]; ring]
  have h1 := cauchy_davenport_add_of_linearOrder_isCancelAdd (hiC_nonempty (c := c) X hM) (hiC_nonempty (c := c) Z hM)
  have h2 := card_le_card hsub
  rw [card_image_of_injective _ (sub_right_injective)] at h2
  have h3 : 1 ≤ (c.hiC X M).card := card_pos.2 (hiC_nonempty X hM)
  omega

/-- `2 H_Y ≥ n_X(M) + n_Z(M) − 2`. -/
theorem missH_two (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {M N : ℤ} (hM : 0 ≤ M)
    (hMN : 2 * M ≤ N) (hDN : c.D Y ≤ N) :
    c.nEnds X M + c.nEnds Z M - 2 ≤ 2 * ((c.missH Y (c.D Y) N).card : ℤ) := by
  have := c.missH_low X Y Z hXY hXZ hYZ hM hMN hDN
  have := c.missH_high X Y Z hXY hXZ hYZ hM hMN hDN
  rw [nEnds_eq, nEnds_eq]; omega

/-- Side `0` of the two-sparse estimate: `2 E₀ ≤ 4 + n₁ + n₂ − 2 n₀ + 2t₀ + t₁ + t₂` (`t = n(N) − n(M)`). -/
theorem two_sparse0 {M N : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hM : 0 ≤ M) (hMN : 2 * M ≤ N)
    (hq : 2 * N < c.q) (hq' : 2 * N < c.q') :
    2 * c.E 0 ≤ 4 + c.nEnds 1 N + c.nEnds 2 N - 2 * c.nEnds 0 N + 2 * (c.nEnds 0 N - c.nEnds 0 M) +
      (c.nEnds 1 N - c.nEnds 1 M) + (c.nEnds 2 N - c.nEnds 2 M) := by
  have h0 := c.reflect_ends0 (hD 1).1 (hD 2).1 (hD 1).2 (hD 2).2 hq hq'
  have h1 := c.missH_two 0 1 2 (by decide) (by decide) (by decide) hM hMN (hD 1).2
  have h2 := c.missH_two 0 2 1 (by decide) (by decide) (by decide) hM hMN (hD 2).2
  linarith

theorem rot_missH (Y : Fin 3) (D N : ℤ) : c.rot.missH Y D N = c.missH (Y + 1) D N := rfl
theorem rot_nEnds (Y : Fin 3) (N : ℤ) : c.rot.nEnds Y N = c.nEnds (Y + 1) N := rfl

/-- **Both ends sparse** (TIPS "Sparse ends", ENDPOINT l.83): `T ≤ 6 + 2 Σ_X (n_X(N) − n_X(M))`. -/
theorem two_sparse {M N : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hM : 0 ≤ M) (hMN : 2 * M ≤ N)
    (hq : 2 * N < c.q) (hq' : 2 * N < c.q') :
    c.E 0 + c.E 1 + c.E 2 ≤ 6 + 2 * ((c.nEnds 0 N - c.nEnds 0 M) + (c.nEnds 1 N - c.nEnds 1 M) +
      (c.nEnds 2 N - c.nEnds 2 M)) := by
  have a := two_sparse0 hD hM hMN hq hq'
  have b := two_sparse0 (c := c.rot) (fun i => by rw [rot_D]; exact hD _) hM hMN (by rw [show c.rot.q = c.q from rfl]; exact hq) (by rw [rot_q']; exact hq')
  have d := two_sparse0 (c := c.rot.rot) (fun i => by rw [rot_D, rot_D]; exact hD _) hM hMN
    (by rw [show c.rot.rot.q = c.q from rfl]; exact hq) (by rw [rot_q', rot_q']; exact hq')
  simp only [rot_E, rot_nEnds] at b d
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at b d
  linarith

-- ===== OneSparse =====

/-- Strip holes in `s`-coordinates. -/
theorem strip_eq (Y : Fin 3) {D : ℤ} (hD : 0 ≤ D) :
    (holes (c.S Y) (c.q - D) c.q : ℤ) = ((Icc 0 D).filter (fun s => c.q - s ∉ c.S Y)).card := by
  unfold holes
  have : (Icc (c.q - D) c.q).filter (· ∉ c.S Y) = ((Icc 0 D).filter (fun s => c.q - s ∉ c.S Y)).image
      (fun s => c.q - s) := by
    ext w; simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨c.q - w, ⟨⟨by omega, by omega⟩, by simpa using h3⟩, by ring⟩
    · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
  rw [this, card_image_of_injective _ (sub_right_injective)]

/-- `D_Y` minus high sums through `M`, counted in any window `[a, b] ⊇ [D_Y − 2M, D_Y]`. -/
theorem high_sums (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {M a b : ℤ} (hM : 0 ≤ M)
    (ha : a ≤ c.D Y - 2 * M) (hb : c.D Y ≤ b) :
    ((c.hiC X M).card : ℤ) + (c.hiC Z M).card - 1 ≤ ((Icc a b).filter (fun s => c.q - s ∉ c.S Y)).card := by
  have hD := c.D_eq3 X Y Z hXY hXZ hYZ
  have hsub : (c.hiC X M + c.hiC Z M).image (fun w => c.D Y - w) ⊆ (Icc a b).filter (fun s => c.q - s ∉ c.S Y) := by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hs
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hw
    simp only [hiC, V, mem_filter, mem_image] at hu hv
    obtain ⟨⟨x, hx, rfl⟩, hu⟩ := hu
    obtain ⟨⟨z, hz, rfl⟩, hv⟩ := hv
    have hx1 := (c.sub X x hx).2
    have hz1 := (c.sub Z z hz).2
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, fun hy => ?_⟩
    apply c.avoid_any X Y Z hXY hXZ hYZ hx hy hz
    rw [show x + (c.q - (c.D Y - (c.L X - x + (c.L Z - z)))) + z - c.q = (p : ℤ) by rw [hD]; ring]
  have h1 := cauchy_davenport_add_of_linearOrder_isCancelAdd (hiC_nonempty (c := c) X hM) (hiC_nonempty (c := c) Z hM)
  have h2 := card_le_card hsub
  rw [card_image_of_injective _ (sub_right_injective)] at h2
  have h3 : 1 ≤ (c.hiC X M).card := card_pos.2 (hiC_nonempty X hM)
  omega

/-- Points of a side through `D`, all divisible by `h`: at most `D / h + 1`. -/
theorem card_div_le (Y : Fin 3) {h D : ℤ} (hh : 0 < h) (hD : 0 ≤ D)
    (hdiv : ∀ x ∈ c.S Y, x ≤ D → h ∣ x) : (((c.S Y).filter (fun x => x ≤ D)).card : ℤ) ≤ D / h + 1 := by
  have := card_le_card_of_injOn (fun x => x / h) (s := (c.S Y).filter (fun x => x ≤ D)) (t := Icc 0 (D / h))
    (fun x hx => by
      simp only [mem_coe, mem_filter, mem_Icc] at hx ⊢
      have := (c.sub Y x hx.1).1
      exact ⟨Int.ediv_nonneg this hh.le, Int.ediv_le_ediv hh hx.2⟩)
    (fun x hx x' hx' he => by
      simp only [mem_coe, mem_filter] at hx hx'
      obtain ⟨k, rfl⟩ := hdiv x hx.1 hx.2
      obtain ⟨k', rfl⟩ := hdiv x' hx'.1 hx'.2
      simp only [Int.mul_ediv_cancel_left _ hh.ne'] at he
      rw [he])
  have h2 : ((Icc 0 (D / h)).card : ℤ) = D / h + 1 := by
    rw [Int.card_Icc]; have : 0 ≤ D / h := Int.ediv_nonneg hD hh.le; omega
  omega

/-- Missing positions `q − s` of `Y` in the high window `s ∈ [D_Y − N, D_Y]`. -/
def hiH (c : LiftCfg p) (Y : Fin 3) (N : ℤ) : Finset ℤ := (Icc (c.D Y - N) (c.D Y)).filter (fun s => c.q - s ∉ c.S Y)

/-- High sums force high holes: `u_X(M) + u_Z(M) − 1 ≤ |hiH Y N|` (`2M ≤ N`). -/
theorem hiH_ge (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {M N : ℤ} (hM : 0 ≤ M)
    (hMN : 2 * M ≤ N) : ((c.hiC X M).card : ℤ) + (c.hiC Z M).card - 1 ≤ (c.hiH Y N).card :=
  c.high_sums X Y Z hXY hXZ hYZ hM (by omega) le_rfl

/-- **TIPS (4), first inequality**, side `0`, when the points through `N` of the low end are multiples of
`h`: `E₀ ≤ 2 + ⌊D₁/h⌋ + ⌊D₂/h⌋ + u₁(N) + u₂(N) − |hiH 1 N| − |hiH 2 N|`. -/
theorem one_sparse0 {h N : ℤ} (hh : 0 < h) (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N)
    (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hdiv : ∀ i, ∀ x ∈ c.S i, x ≤ N → h ∣ x) :
    c.E 0 ≤ 2 + c.D 1 / h + c.D 2 / h + (c.hiC 1 N).card + (c.hiC 2 N).card - (c.hiH 1 N).card -
      (c.hiH 2 N).card := by
  have hD1 := hD 1
  have hD2 := hD 2
  have h1 := c.tips_one hD1.1 hD2.1
  rw [strip_eq 1 hD1.1, strip_eq 2 hD2.1] at h1
  have hlo := c.slack_low_N hD1.1 hD2.1 hD1.2 hD2.2 hq hq'
  have hhi := c.slack_high_N hD1.1 hD2.1 hD1.2 hD2.2 hq hq'
  have m1 : ((Icc 0 (c.D 1)).filter (fun s => c.q - s ∉ c.S 1 ∧ s ∉ c.S 2)).card ≤
      ((Icc 0 N).filter (fun s => c.q - s ∉ c.S 1 ∧ s ∉ c.S 2)).card :=
    card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl hD1.2))
  have m2 : ((Icc 0 (c.D 2)).filter (fun s => c.q - s ∉ c.S 2 ∧ s ∉ c.S 1)).card ≤
      ((Icc 0 N).filter (fun s => c.q - s ∉ c.S 2 ∧ s ∉ c.S 1)).card :=
    card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl hD2.2))
  have l1 := low_exc (c := c) 1 2 (c.D 1)
  have l2 := low_exc (c := c) 2 1 (c.D 2)
  have d1 := c.card_div_le 2 hh hD1.1 (fun x hx hxD => hdiv 2 x hx (hxD.trans hD1.2))
  have d2 := c.card_div_le 1 hh hD2.1 (fun x hx hxD => hdiv 1 x hx (hxD.trans hD2.2))
  have e1 := high_exc (c := c) 1 2 (c.D 1) N
  have e2 := high_exc (c := c) 2 1 (c.D 2) N
  rw [show (c.V 2).filter (fun v => v ≤ N) = c.hiC 2 N from rfl] at e1
  rw [show (c.V 1).filter (fun v => v ≤ N) = c.hiC 1 N from rfl] at e2
  change _ ≤ _ + ((c.hiC 2 N).card : ℤ) at e1
  unfold hiH
  push_cast at m1 m2
  linarith

/-- **TIPS (4), second inequality**, side `0`: `E₀ ≤ u₁(M) + u₂(M)` when `D₁, D₂ ≤ M`. -/
theorem one_sparse0' {M : ℤ} (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) (hM1 : c.D 1 ≤ M) (hM2 : c.D 2 ≤ M)
    (hq : c.D 1 + c.D 2 < c.q) (hq' : c.D 1 + c.D 2 < c.q') :
    c.E 0 ≤ ((c.hiC 1 M).card : ℤ) + (c.hiC 2 M).card := by
  have h := c.charge_two0 hD1 hD2 hq hq'
  have k : ∀ (Z : Fin 3) (D : ℤ), D ≤ M → (c.chS Z D).card ≤ (c.hiC Z M).card := fun Z D hDM =>
    card_le_card_of_injOn (fun t => D - t) (fun t ht => by
      simp only [chS, coe_filter, mem_Icc, Set.mem_setOf_eq, hiC, mem_coe, mem_filter] at ht ⊢
      exact ⟨ht.2.2, by omega⟩) (fun t _ t' _ he => by simp only at he; linarith)
  have := k 2 _ hM1
  have := k 1 _ hM2
  push_cast at *; linarith

theorem rot_hiC (Y : Fin 3) (M : ℤ) : c.rot.hiC Y M = c.hiC (Y + 1) M := rfl
theorem rot_hiH (Y : Fin 3) (N : ℤ) : c.rot.hiH Y N = c.hiH (Y + 1) N := by
  unfold hiH; rw [rot_D]; rfl

/-- TIPS (4), both inequalities, every side `X` (with `Y = X + 1`, `Z = X + 2`). -/
theorem one_sparse_all {h M N : ℤ} (hh : 0 < h) (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ M) (hMN : M ≤ N)
    (hq : 2 * N < c.q) (hq' : 2 * N < c.q') (hdiv : ∀ i, ∀ x ∈ c.S i, x ≤ N → h ∣ x) (X : Fin 3) :
    c.E X ≤ 2 + c.D (X + 1) / h + c.D (X + 2) / h + (c.hiC (X + 1) N).card + (c.hiC (X + 2) N).card -
      (c.hiH (X + 1) N).card - (c.hiH (X + 2) N).card ∧
    c.E X ≤ ((c.hiC (X + 1) M).card : ℤ) + (c.hiC (X + 2) M).card := by
  have hDN : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N := fun i => ⟨(hD i).1, (hD i).2.trans hMN⟩
  have key : ∀ c' : LiftCfg p, (∀ i, 0 ≤ c'.D i ∧ c'.D i ≤ M) → c'.q = c.q → c'.q' = c.q' →
      (∀ i, ∀ x ∈ c'.S i, x ≤ N → h ∣ x) →
      c'.E 0 ≤ 2 + c'.D 1 / h + c'.D 2 / h + (c'.hiC 1 N).card + (c'.hiC 2 N).card -
        (c'.hiH 1 N).card - (c'.hiH 2 N).card ∧
      c'.E 0 ≤ ((c'.hiC 1 M).card : ℤ) + (c'.hiC 2 M).card := by
    intro c' hD' hqq hqq' hdiv'
    have hDN' : ∀ i, 0 ≤ c'.D i ∧ c'.D i ≤ N := fun i => ⟨(hD' i).1, (hD' i).2.trans hMN⟩
    refine ⟨one_sparse0 hh hDN' (by rw [hqq]; exact hq) (by rw [hqq']; exact hq') hdiv', ?_⟩
    have := hD' 1; have := hD' 2
    exact one_sparse0' (hD' 1).1 (hD' 2).1 (hD' 1).2 (hD' 2).2 (by rw [hqq]; omega) (by rw [hqq']; omega)
  fin_cases X
  · exact key c hD rfl rfl hdiv
  · have := key c.rot (fun i => by rw [rot_D]; exact hD _) rfl (rot_q' c) (fun i => hdiv (i + 1))
    simp only [rot_E, rot_D, rot_hiC, rot_hiH] at this
    exact this
  · have := key c.rot.rot (fun i => by rw [rot_D, rot_D]; exact hD _) rfl (by rw [rot_q', rot_q'])
      (fun i => hdiv (i + 1 + 1))
    simp only [rot_E, rot_D, rot_hiC, rot_hiH] at this
    exact this

-- ===== ParityCounts =====


/-!
# ENDPOINT (E6), I7 with `h = 2`: the parity counts (ENDPOINT l.91–97)

When the points of the low end through `N` are even, a charge `t ∈ S_XZ` gives the upper deficit
`D_XZ − t` of `Z` with the parity of `D_XZ`. Deficits through `N` failing this test (`bad`) are losses:
`Σ_Y (|bad_Y(D_{Y+1})| + |bad_Y(D_{Y+2})|) ≤ 2U − T`. Odd-odd and odd-zero high sums are disjoint.
-/

theorem hiC_nonempty_mem (Y : Fin 3) {M : ℤ} (hM : 0 ≤ M) : (0 : ℤ) ∈ c.hiC Y M :=
  mem_filter.2 ⟨mem_image.2 ⟨c.L Y, c.L_mem Y, sub_self _⟩, hM⟩

/-- Deficits of `Z` through `N` passing the test of `D`: `v ≤ D`, `v ≡ D (mod 2)`. -/
def good (c : LiftCfg p) (Z : Fin 3) (D N : ℤ) : Finset ℤ := (c.hiC Z N).filter (fun v => v ≤ D ∧ 2 ∣ D - v)

/-- Deficits of `Z` through `N` failing the test of `D`. -/
def bad (c : LiftCfg p) (Z : Fin 3) (D N : ℤ) : Finset ℤ := (c.hiC Z N).filter (fun v => ¬ (v ≤ D ∧ 2 ∣ D - v))

theorem good_add_bad (Z : Fin 3) (D N : ℤ) :
    ((c.good Z D N).card : ℤ) + (c.bad Z D N).card = (c.hiC Z N).card := by
  unfold good bad; exact_mod_cast card_filter_add_card_filter_not _

theorem chS_le_good (Z : Fin 3) {D N : ℤ} (hDN : D ≤ N) (hdiv : ∀ x ∈ c.S Z, x ≤ D → 2 ∣ x) :
    (c.chS Z D).card ≤ (c.good Z D N).card :=
  card_le_card_of_injOn (fun t => D - t) (fun t ht => by
    simp only [chS, coe_filter, mem_Icc, Set.mem_setOf_eq, good, hiC, mem_coe, mem_filter] at ht ⊢
    refine ⟨⟨ht.2.2, by omega⟩, by omega, ?_⟩
    rw [show D - (D - t) = t by ring]; exact hdiv t ht.2.1 ht.1.2) (fun t _ t' _ he => by simp only at he; linarith)

/-- TIPS (2) with parity, side `0`. -/
theorem charge_par0 {N : ℤ} (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) (hN1 : c.D 1 ≤ N) (hN2 : c.D 2 ≤ N)
    (hq : c.D 1 + c.D 2 < c.q) (hq' : c.D 1 + c.D 2 < c.q') (hdiv : ∀ i, ∀ x ∈ c.S i, x ≤ N → 2 ∣ x) :
    c.E 0 ≤ ((c.good 2 (c.D 1) N).card : ℤ) + (c.good 1 (c.D 2) N).card := by
  have h := c.charge_two0 hD1 hD2 hq hq'
  have := c.chS_le_good 2 hN1 (fun x hx hxD => hdiv 2 x hx (hxD.trans hN1))
  have := c.chS_le_good 1 hN2 (fun x hx hxD => hdiv 1 x hx (hxD.trans hN2))
  push_cast at *; linarith

theorem rot_good (Y : Fin 3) (D N : ℤ) : c.rot.good Y D N = c.good (Y + 1) D N := rfl
theorem rot_bad (Y : Fin 3) (D N : ℤ) : c.rot.bad Y D N = c.bad (Y + 1) D N := rfl

/-- **Losses** (ENDPOINT l.91): `Σ_Y (|bad_Y(D_{Y+1})| + |bad_Y(D_{Y+2})|) ≤ 2U − T`. -/
theorem losses_le {N : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hdiv : ∀ i, ∀ x ∈ c.S i, x ≤ N → 2 ∣ x) :
    ((c.bad 0 (c.D 1) N).card + (c.bad 0 (c.D 2) N).card + (c.bad 1 (c.D 2) N).card + (c.bad 1 (c.D 0) N).card
      + (c.bad 2 (c.D 0) N).card + (c.bad 2 (c.D 1) N).card : ℤ) ≤
      2 * (((c.hiC 0 N).card : ℤ) + (c.hiC 1 N).card + (c.hiC 2 N).card) - (c.E 0 + c.E 1 + c.E 2) := by
  have key : ∀ c' : LiftCfg p, (∀ i, 0 ≤ c'.D i ∧ c'.D i ≤ N) → c'.q = c.q → c'.q' = c.q' →
      (∀ i, ∀ x ∈ c'.S i, x ≤ N → 2 ∣ x) →
      c'.E 0 ≤ ((c'.good 2 (c'.D 1) N).card : ℤ) + (c'.good 1 (c'.D 2) N).card := by
    intro c' hD' hqq hqq' hdiv'
    have := hD' 1; have := hD' 2
    exact c'.charge_par0 (hD' 1).1 (hD' 2).1 (hD' 1).2 (hD' 2).2 (by rw [hqq]; omega) (by rw [hqq']; omega) hdiv'
  have a := key c hD rfl rfl hdiv
  have b := key c.rot (fun i => by rw [rot_D]; exact hD _) rfl (rot_q' c) (fun i => hdiv (i + 1))
  have d := key c.rot.rot (fun i => by rw [rot_D, rot_D]; exact hD _) rfl (by rw [rot_q', rot_q'])
    (fun i => hdiv (i + 1 + 1))
  simp only [rot_E, rot_D, rot_good] at b d
  change c.E 1 ≤ ((c.good 0 (c.D 2) N).card : ℤ) + (c.good 2 (c.D 0) N).card at b
  change c.E 2 ≤ ((c.good 1 (c.D 0) N).card : ℤ) + (c.good 0 (c.D 1) N).card at d
  have := c.good_add_bad 0 (c.D 1) N; have := c.good_add_bad 0 (c.D 2) N
  have := c.good_add_bad 1 (c.D 2) N; have := c.good_add_bad 1 (c.D 0) N
  have := c.good_add_bad 2 (c.D 0) N; have := c.good_add_bad 2 (c.D 1) N
  linarith

/-- Two tests of different parity: every deficit fails one. -/
theorem hiC_le_bad (Y : Fin 3) {D D' N : ℤ} (hpar : ¬ (2 ∣ D - D')) :
    ((c.hiC Y N).card : ℤ) ≤ (c.bad Y D N).card + (c.bad Y D' N).card := by
  have hsub : c.hiC Y N ⊆ c.bad Y D N ∪ c.bad Y D' N := by
    intro v hv
    simp only [bad, mem_union, mem_filter]
    by_contra h
    push Not at h
    have h1 := h.1 hv
    have h2 := h.2 hv
    exact hpar (by have := dvd_sub h1.2 h2.2; rwa [show D - v - (D' - v) = D - D' by ring] at this)
  have := (card_le_card hsub).trans (card_union_le _ _)
  exact_mod_cast this

/-- Even deficits of `Y` through `N`. -/
def evenC (c : LiftCfg p) (Y : Fin 3) (N : ℤ) : Finset ℤ := (c.hiC Y N).filter (fun v => 2 ∣ v)

/-- Odd deficits of `Y` through `M`. -/
def oddC (c : LiftCfg p) (Y : Fin 3) (M : ℤ) : Finset ℤ := (c.hiC Y M).filter (fun v => ¬ 2 ∣ v)

/-- Two odd tests: every even deficit fails both. -/
theorem even_le_bad (Y : Fin 3) {D D' N : ℤ} (hD : ¬ 2 ∣ D) (hD' : ¬ 2 ∣ D') :
    2 * ((c.evenC Y N).card : ℤ) ≤ (c.bad Y D N).card + (c.bad Y D' N).card := by
  have k : ∀ E : ℤ, ¬ 2 ∣ E → c.evenC Y N ⊆ c.bad Y E N := fun E hE v hv => by
    simp only [evenC, bad, mem_filter] at hv ⊢
    refine ⟨hv.1, fun h => hE ?_⟩
    have := dvd_add h.2 hv.2; rwa [show E - v + v = E by ring] at this
  have := card_le_card (k D hD); have := card_le_card (k D' hD')
  push_cast; omega

theorem zero_mem_evenC (Y : Fin 3) {N : ℤ} (hN : 0 ≤ N) : (0 : ℤ) ∈ c.evenC Y N :=
  mem_filter.2 ⟨(hiC_nonempty_mem Y hN), dvd_zero _⟩

theorem hiC_split (Y : Fin 3) (M : ℤ) :
    ((c.hiC Y M).card : ℤ) = (c.oddC Y M).card + ((c.hiC Y M).filter (fun v => 2 ∣ v)).card := by
  unfold oddC
  have := card_filter_add_card_filter_not (s := c.hiC Y M) (fun v => 2 ∣ v)
  omega

theorem hiC_mono (Y : Fin 3) {M N : ℤ} (hMN : M ≤ N) : c.hiC Y M ⊆ c.hiC Y N := fun v hv => by
  simp only [hiC, mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.trans hMN⟩

/-- Through the halved cut: `u_Y(M) ≤ x_Y + |even_Y(N)|`. -/
theorem hiC_le_odd_even (Y : Fin 3) {M N : ℤ} (hMN : M ≤ N) :
    ((c.hiC Y M).card : ℤ) ≤ (c.oddC Y M).card + (c.evenC Y N).card := by
  have := c.hiC_split Y M
  have : ((c.hiC Y M).filter (fun v => 2 ∣ v)).card ≤ (c.evenC Y N).card :=
    card_le_card (filter_subset_filter _ (c.hiC_mono Y hMN))
  omega

/-- High sums through `M` lie in the high holes of the third side. -/
theorem sums_sub_hiH (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {M N : ℤ}
    (hMN : 2 * M ≤ N) : (c.hiC X M + c.hiC Z M).image (fun w => c.D Y - w) ⊆ c.hiH Y N := by
  have hD := c.D_eq3 X Y Z hXY hXZ hYZ
  intro s hs
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hs
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hw
  simp only [hiC, V, mem_filter, mem_image] at hu hv
  obtain ⟨⟨x, hx, rfl⟩, hu⟩ := hu
  obtain ⟨⟨z, hz, rfl⟩, hv⟩ := hv
  have hx1 := (c.sub X x hx).2
  have hz1 := (c.sub Z z hz).2
  simp only [hiH, mem_filter, mem_Icc]
  refine ⟨⟨by omega, by omega⟩, fun hy => ?_⟩
  apply c.avoid_any X Y Z hXY hXZ hYZ hx hy hz
  rw [show x + (c.q - (c.D Y - (c.L X - x + (c.L Z - z)))) + z - c.q = (p : ℤ) by rw [hD]; ring]

/-- **Odd-odd and odd-zero sums** (ENDPOINT l.95): `x + z − 1 + x ≤ |hiH Y N|` for odd deficits
`x = |oddC X M|`, `z = |oddC Z M|`, both positive. -/
theorem odd_sums (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {M N : ℤ} (hM : 0 ≤ M)
    (hMN : 2 * M ≤ N) (hx : (c.oddC X M).Nonempty) (hz : (c.oddC Z M).Nonempty) :
    ((c.oddC X M).card : ℤ) + (c.oddC Z M).card - 1 + (c.oddC X M).card ≤ (c.hiH Y N).card := by
  set A := c.oddC X M
  set B := c.oddC Z M
  have hAX : A ⊆ c.hiC X M := filter_subset _ _
  have hBZ : B ⊆ c.hiC Z M := filter_subset _ _
  have h0 : (0 : ℤ) ∈ c.hiC Z M := hiC_nonempty_mem Z hM
  have hsub : (A + B) ∪ (A + {0}) ⊆ c.hiC X M + c.hiC Z M :=
    union_subset (add_subset_add hAX hBZ) (add_subset_add hAX (singleton_subset_iff.2 h0))
  have hdisj : Disjoint (A + B) (A + {0}) := by
    rw [disjoint_left]; intro w hw hw'
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hw
    obtain ⟨a', ha', b', hb', he⟩ := mem_add.1 hw'
    rw [mem_singleton] at hb'
    simp only [A, B, oddC, mem_filter] at ha hb ha'
    have h1 : 2 ∣ a + b := by omega
    exact ha'.2 (by rw [hb', add_zero] at he; rw [he]; exact h1)
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hx hz
  have hA0 : (A + {0}).card = A.card := by simp
  have h2 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hA0] at h2
  have h3 := card_le_card (c.sums_sub_hiH X Y Z hXY hXZ hYZ hMN)
  rw [card_image_of_injective _ (sub_right_injective)] at h3
  have h4 : 1 ≤ A.card := card_pos.2 hx
  omega

/-- **One sparse end** (ENDPOINT l.85–97): the low end dense of index `h` (points through `N` multiples of
`h`), the high end sparse with cut `N`, `η` its tail count in `(M, N]`; with the TIPS setup identities the
counts are contradictory. -/
theorem one_sparse_end {h M N W : ℤ} (hh : 2 ≤ h) (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ M) (hM : 0 ≤ M)
    (hMN : 2 * M ≤ N) (hq : 2 * N < c.q) (hq' : 2 * N < c.q') (hdiv : ∀ i, ∀ x ∈ c.S i, x ≤ N → h ∣ x)
    (hW : 3 ≤ W ∧ W + 3 ≤ c.E 0 + c.E 1 + c.E 2 ∧ 7 ≤ c.E 0 + c.E 1 + c.E 2)
    (hη : 100 * ((((c.hiC 0 N).card : ℤ) - (c.hiC 0 M).card) + (((c.hiC 1 N).card : ℤ) - (c.hiC 1 M).card) +
      (((c.hiC 2 N).card : ℤ) - (c.hiC 2 M).card)) ≤ W)
    {e : ℤ} (he : 0 ≤ e ∧ e % 2 = 0) (htied : e = 0 → 2 ≤ c.D 0 ∧ 2 ≤ c.D 1 ∧ 2 ≤ c.D 2)
    (htot : c.D 0 + c.D 1 + c.D 2 = 2 * (c.E 0 + c.E 1 + c.E 2) - 9 - e)
    (hpair : c.D 1 + c.D 2 ≤ (c.E 0 + c.E 1 + c.E 2) + c.E 0 - 6 ∧
      c.D 0 + c.D 2 ≤ (c.E 0 + c.E 1 + c.E 2) + c.E 1 - 6 ∧ c.D 0 + c.D 1 ≤ (c.E 0 + c.E 1 + c.E 2) + c.E 2 - 6) :
    False := by
  have hMN' : M ≤ N := by omega
  have hDN : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N := fun i => ⟨(hD i).1, (hD i).2.trans hMN'⟩
  have A := c.one_sparse_all (by omega) hD hMN' hq hq' hdiv
  have A0 := A 0; have A1 := A 1; have A2 := A 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at A0 A1 A2
  have mono : ∀ i, ((c.hiC i M).card : ℤ) ≤ (c.hiC i N).card := fun i => by
    exact_mod_cast card_le_card (c.hiC_mono i hMN')
  have m0 := mono 0; have m1 := mono 1; have m2 := mono 2
  have H0 := c.hiH_ge 1 0 2 (by decide) (by decide) (by decide) hM hMN
  have H1 := c.hiH_ge 0 1 2 (by decide) (by decide) (by decide) hM hMN
  have H2 := c.hiH_ge 0 2 1 (by decide) (by decide) (by decide) hM hMN
  have hb : ∀ i, 1 ≤ (c.evenC i N).card := fun i => card_pos.2 ⟨0, c.zero_mem_evenC i (by omega)⟩
  have hb0 : (1 : ℤ) ≤ (c.evenC 0 N).card := by exact_mod_cast hb 0
  have hb1 : (1 : ℤ) ≤ (c.evenC 1 N).card := by exact_mod_cast hb 1
  have hb2 : (1 : ℤ) ≤ (c.evenC 2 N).card := by exact_mod_cast hb 2
  clear hb mono
  have o0 := c.hiC_le_odd_even 0 hMN'
  have o2 := c.hiC_le_odd_even 2 hMN'
  have hL : h = 2 → ((c.bad 0 (c.D 1) N).card + (c.bad 0 (c.D 2) N).card + (c.bad 1 (c.D 2) N).card +
      (c.bad 1 (c.D 0) N).card + (c.bad 2 (c.D 0) N).card + (c.bad 2 (c.D 1) N).card : ℤ) ≤
      2 * (((c.hiC 0 N).card : ℤ) + (c.hiC 1 N).card + (c.hiC 2 N).card) - (c.E 0 + c.E 1 + c.E 2) := by
    intro h2; subst h2; exact c.losses_le hDN hq hq' hdiv
  have p1 : ¬ 2 ∣ c.D 2 - c.D 0 → ((c.hiC 1 N).card : ℤ) ≤ (c.bad 1 (c.D 2) N).card + (c.bad 1 (c.D 0) N).card :=
    c.hiC_le_bad 1
  have p2 : ¬ 2 ∣ c.D 0 - c.D 1 → ((c.hiC 2 N).card : ℤ) ≤ (c.bad 2 (c.D 0) N).card + (c.bad 2 (c.D 1) N).card :=
    c.hiC_le_bad 2
  have p0 : ¬ 2 ∣ c.D 1 - c.D 2 → ((c.hiC 0 N).card : ℤ) ≤ (c.bad 0 (c.D 1) N).card + (c.bad 0 (c.D 2) N).card :=
    c.hiC_le_bad 0
  have q0 : ¬ 2 ∣ c.D 1 → ¬ 2 ∣ c.D 2 → 2 * ((c.evenC 0 N).card : ℤ) ≤ (c.bad 0 (c.D 1) N).card +
      (c.bad 0 (c.D 2) N).card := c.even_le_bad 0
  have q1 : ¬ 2 ∣ c.D 2 → ¬ 2 ∣ c.D 0 → 2 * ((c.evenC 1 N).card : ℤ) ≤ (c.bad 1 (c.D 2) N).card +
      (c.bad 1 (c.D 0) N).card := c.even_le_bad 1
  have q2 : ¬ 2 ∣ c.D 0 → ¬ 2 ∣ c.D 1 → 2 * ((c.evenC 2 N).card : ℤ) ≤ (c.bad 2 (c.D 0) N).card +
      (c.bad 2 (c.D 1) N).card := c.even_le_bad 2
  have hodd : 0 < ((c.oddC 0 M).card : ℤ) → 0 < ((c.oddC 2 M).card : ℤ) →
      ((c.oddC 0 M).card : ℤ) + (c.oddC 2 M).card - 1 + (c.oddC 0 M).card ≤ (c.hiH 1 N).card := fun hx hz =>
    c.odd_sums 0 1 2 (by decide) (by decide) (by decide) hM hMN
      (card_pos.1 (by exact_mod_cast hx)) (card_pos.1 (by exact_mod_cast hz))
  obtain ⟨A00, A01⟩ := A0
  obtain ⟨A10, A11⟩ := A1
  obtain ⟨A20, A21⟩ := A2
  have n01 : (0 : ℤ) ≤ (c.bad 0 (c.D 1) N).card := by positivity
  have n02 : (0 : ℤ) ≤ (c.bad 0 (c.D 2) N).card := by positivity
  have n12 : (0 : ℤ) ≤ (c.bad 1 (c.D 2) N).card := by positivity
  have n10 : (0 : ℤ) ≤ (c.bad 1 (c.D 0) N).card := by positivity
  have n20 : (0 : ℤ) ≤ (c.bad 2 (c.D 0) N).card := by positivity
  have n21 : (0 : ℤ) ≤ (c.bad 2 (c.D 1) N).card := by positivity
  clear A hdiv hq hq' hDN
  generalize ((c.hiC 0 N).card : ℤ) = u at *
  generalize ((c.hiC 1 N).card : ℤ) = v at *
  generalize ((c.hiC 2 N).card : ℤ) = w at *
  generalize ((c.hiC 0 M).card : ℤ) = u' at *
  generalize ((c.hiC 1 M).card : ℤ) = v' at *
  generalize ((c.hiC 2 M).card : ℤ) = w' at *
  generalize ((c.hiH 0 N).card : ℤ) = H at *
  generalize ((c.hiH 1 N).card : ℤ) = I at *
  generalize ((c.hiH 2 N).card : ℤ) = J at *
  generalize ((c.evenC 0 N).card : ℤ) = b0 at *
  generalize ((c.evenC 1 N).card : ℤ) = b1 at *
  generalize ((c.evenC 2 N).card : ℤ) = b2 at *
  generalize ((c.oddC 0 M).card : ℤ) = x at *
  generalize ((c.oddC 2 M).card : ℤ) = z at *
  generalize ((c.bad 0 (c.D 1) N).card : ℤ) = r01 at *
  generalize ((c.bad 0 (c.D 2) N).card : ℤ) = r02 at *
  generalize ((c.bad 1 (c.D 2) N).card : ℤ) = r12 at *
  generalize ((c.bad 1 (c.D 0) N).card : ℤ) = r10 at *
  generalize ((c.bad 2 (c.D 0) N).card : ℤ) = r20 at *
  generalize ((c.bad 2 (c.D 1) N).card : ℤ) = r21 at *
  generalize c.E 0 = E at *
  generalize c.E 1 = F at *
  generalize c.E 2 = G at *
  have hd0 := (hD 0).1; have hd1 := (hD 1).1; have hd2 := (hD 2).1
  generalize c.D 0 = d at *
  generalize c.D 1 = f at *
  generalize c.D 2 = g at *
  exact SparseNum.one_sparse_flat (W := W) (T := E + F + G) (U := u + v + w) (e := e) (h := h)
    (η := (u - u') + (v - v') + (w - w')) (i := u - u') (j := v - v') (k := w - w')
    (b := b0 + b1 + b2) (x := x) (z := z) (d := d) (f := f) (g := g) (E := E) (F := F) (G := G)
    (u := u) (v := v) (w := w) (H := H) (I := I) (J := J)
    ⟨hW.1, hW.2.1, hW.2.2, ⟨by omega, hη⟩⟩ hh ⟨hd0, hd1, hd2⟩ he htied htot hpair rfl rfl
    ⟨rfl, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    ⟨by linarith, by linarith, by linarith⟩
    (fun h2 hM1 => by
      have hL' := hL h2
      refine ⟨fun hd => ?_, fun hf => ?_, fun hg => ?_⟩
      · have := p1 (by omega); have := p2 (by omega); omega
      · have := p0 (by omega); have := p2 (by omega); omega
      · have := p0 (by omega); have := p1 (by omega); omega)
    (fun h2 hM3 => by
      have hL' := hL h2
      have := q0 (by omega) (by omega); have := q1 (by omega) (by omega); have := q2 (by omega) (by omega)
      omega)
    (fun _ _ => ⟨by omega, by omega, by omega⟩)
    (fun _ _ hx hz => hodd hx hz)

/-- **Both ends sparse** (ENDPOINT l.83) as a contradiction: `T ≤ 6 + 2η` against `T ≥ max(7, W + 3)`,
`100 η ≤ W` (`η` the points of both ends in `(M, N]`). -/
theorem two_sparse_end {M N W : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hM : 0 ≤ M) (hMN : 2 * M ≤ N)
    (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hW : 3 ≤ W ∧ W + 3 ≤ c.E 0 + c.E 1 + c.E 2 ∧ 7 ≤ c.E 0 + c.E 1 + c.E 2)
    (hη : 100 * ((c.nEnds 0 N - c.nEnds 0 M) + (c.nEnds 1 N - c.nEnds 1 M) + (c.nEnds 2 N - c.nEnds 2 M)) ≤ W) :
    False := by
  have := c.two_sparse hD hM hMN hq hq'
  omega


end LiftCfg

end BridgePlan.HalfA
