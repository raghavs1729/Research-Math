import P.Bridge.HalfA.Total
import P.Bridge.HalfA.Region

-- ===== ClassSlack =====

/-!
# Reflection of class profiles (LIMITFORMS l.43, "Reflection about Q exchanges the limit with its
complement, including the reflection of residues")

Finite: for `Y, Z ⊆ ℕ` avoiding the sum `Q ≥ 0`, the reflection slack is the number of holes
`v ∈ [0, Q]` with `v ∉ Y`, `Q − v ∉ Z`. Classes `r` of `Y` and `r'` of `Z` with `g ∣ Q − r − r'` avoid
the sum `(Q − r − r')/g`, and their slack is at most the total slack (the holes inject by `k ↦ r + gk`).
Limit: the class profiles satisfy the reflection relation at scale `κ/g`.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

theorem slack_holes (Y Z : Finset ℤ) {Q : ℤ} (hQ : 0 ≤ Q) (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Z, 0 ≤ z)
    (hd : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) :
    Q + 1 - ((Y.filter (· ≤ Q)).card : ℤ) - ((Z.filter (· ≤ Q)).card : ℤ) =
      ((Icc 0 Q).filter (fun v => v ∉ Y ∧ Q - v ∉ Z)).card := by
  classical
  set A := Icc 0 Q
  have h1 : A.filter (· ∈ Y) = Y.filter (· ≤ Q) := by
    ext v; simp only [A, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, hv⟩; exact ⟨hv, h⟩
    · rintro ⟨hv, h⟩; exact ⟨⟨hY v hv, h⟩, hv⟩
  have h2 : A.filter (fun v => Q - v ∈ Z) = (Z.filter (· ≤ Q)).image (fun z => Q - z) := by
    ext v; simp only [A, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h0, h⟩, hv⟩; exact ⟨Q - v, ⟨hv, by omega⟩, by ring⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      have := hZ z hz
      exact ⟨⟨by omega, by omega⟩, by simpa using hz⟩
  have h2' : (A.filter (fun v => Q - v ∈ Z)).card = (Z.filter (· ≤ Q)).card := by
    rw [h2, card_image_of_injective _ (sub_right_injective)]
  have h3 : (A.card : ℤ) = Q + 1 := by
    simp only [A, Int.card_Icc]; omega
  have hp1 := card_filter_add_card_filter_not (s := A) (fun v => v ∈ Y)
  have hp2 := card_filter_add_card_filter_not (s := A.filter (fun v => v ∉ Y)) (fun v => Q - v ∈ Z)
  have h4 : (A.filter (fun v => v ∉ Y)).filter (fun v => Q - v ∈ Z) = A.filter (fun v => Q - v ∈ Z) := by
    rw [filter_filter]; apply filter_congr
    intro v _
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨fun hv => hd v hv (Q - v) h (by ring), h⟩
  have h5 : (A.filter (fun v => v ∉ Y)).filter (fun v => ¬ Q - v ∈ Z) =
      A.filter (fun v => v ∉ Y ∧ Q - v ∉ Z) := by rw [filter_filter]
  rw [h4, h5, h2'] at hp2
  rw [h1] at hp1
  omega

/-- **Class slack ≤ total slack.** -/
theorem cls_slack_le (Y Z : Finset ℤ) {Q g r r' : ℤ} (hQ : 0 ≤ Q) (hg : 0 < g) (hr0 : 0 ≤ r) (hrg : r < g)
    (hr0' : 0 ≤ r') (hrg' : r' < g) (hdiv : g ∣ Q - r - r') (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Z, 0 ≤ z)
    (hd : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) :
    (Q - r - r') / g + 1 - (((cls Y g r).filter (· ≤ (Q - r - r') / g)).card : ℤ) -
        (((cls Z g r').filter (· ≤ (Q - r - r') / g)).card : ℤ) ≤
      Q + 1 - ((Y.filter (· ≤ Q)).card : ℤ) - ((Z.filter (· ≤ Q)).card : ℤ) := by
  classical
  obtain ⟨m, hm⟩ := hdiv
  have hQc : (Q - r - r') / g = m := by rw [hm, Int.mul_ediv_cancel_left _ hg.ne']
  rw [hQc, slack_holes Y Z hQ hY hZ hd]
  rcases lt_or_ge m 0 with hm0 | hm0
  · have : m + 1 ≤ 0 := by omega
    have := Nat.cast_nonneg (α := ℤ) ((cls Y g r).filter (· ≤ m)).card
    have := Nat.cast_nonneg (α := ℤ) ((cls Z g r').filter (· ≤ m)).card
    have := Nat.cast_nonneg (α := ℤ) ((Icc 0 Q).filter (fun v => v ∉ Y ∧ Q - v ∉ Z)).card
    omega
  have hdm : ∀ k ∈ cls Y g r, ∀ k' ∈ cls Z g r', k + k' ≠ m := by
    have := cls_avoid Y Z hg.ne' hd ⟨m, hm⟩
    rwa [hQc] at this
  rw [slack_holes _ _ hm0 (cls_nonneg hg hr0 hrg hY) (cls_nonneg hg hr0' hrg' hZ) hdm]
  have : ((Icc 0 m).filter (fun k => k ∉ cls Y g r ∧ m - k ∉ cls Z g r')).card ≤
      ((Icc 0 Q).filter (fun v => v ∉ Y ∧ Q - v ∉ Z)).card := by
    refine card_le_card_of_injOn (fun k => r + g * k) (fun k hk => ?_) (fun k _ k' _ h => ?_)
    · simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hk ⊢
      obtain ⟨⟨h0, h1⟩, hy, hz⟩ := hk
      refine ⟨⟨by nlinarith, by nlinarith⟩, fun h => hy ((mem_cls hg.ne').2 h), fun h => hz ?_⟩
      rw [mem_cls hg.ne']
      convert h using 1; linarith
    · simp only at h
      have : g * k = g * k' := by linarith
      exact mul_left_cancel₀ hg.ne' this
  exact_mod_cast this

/-- **Reflection of class profiles.** -/
theorem class_reflect {Y Z : ℕ → Finset ℤ} {p : ℕ → ℕ} (hPY : Profile Y p) (hPZ : Profile Z p)
    {g r r' : ℤ} (hg : 0 < g) (hr0 : 0 ≤ r) (hrg : r < g) (hr0' : 0 ≤ r') (hrg' : r' < g)
    (Qn : ℕ → ℤ) {κ : ℝ} (hκ : 0 < κ) (hQ : Tendsto (fun n => (Qn n : ℝ) / p n) Uf (𝓝 κ))
    (hd : ∀ᶠ n in Uf, ∀ y ∈ Y n, ∀ z ∈ Z n, y + z ≠ Qn n)
    (hσ : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
      ((Qn n + 1 - ((Y n).filter (· ≤ Qn n)).card - ((Z n).filter (· ≤ Qn n)).card : ℤ) : ℝ) ≤ ε * p n)
    (hdiv : ∀ᶠ n in Uf, g ∣ Qn n - r - r') {x : ℝ} (hx0 : 0 ≤ x) (hxκ : x ≤ κ / g) :
    dens (fun n => cls (Y n) g r) p x + (dens (fun n => cls (Z n) g r') p (κ / g) -
      dens (fun n => cls (Z n) g r') p (κ / g - x)) = x := by
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  set Qc : ℕ → ℤ := fun n => (Qn n - r - r') / g
  -- eventually `Qn ≥ 2g`
  have hQbig : ∀ᶠ n in Uf, 2 * g ≤ Qn n := by
    have h1 : ∀ᶠ n in Uf, κ / 2 < (Qn n : ℝ) / p n := (tendsto_order.1 hQ).1 _ (by linarith)
    filter_upwards [h1, inv_small hPY (show 0 < κ / 2 / (2 * g) by positivity)] with n h1 h2
    have hp : (0 : ℝ) < p n := by
      by_contra h; push_neg at h
      have : κ / 2 / (2 * g) * p n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
    rw [lt_div_iff₀ hp] at h1
    have h3 : (2 * g : ℝ) ≤ κ / 2 * p n := by
      have : (2 * g : ℝ) * 1 ≤ (2 * g) * (κ / 2 / (2 * g) * p n) := by
        apply mul_le_mul_of_nonneg_left h2; positivity
      have e : (2 * g : ℝ) * (κ / 2 / (2 * g) * p n) = κ / 2 * p n := by field_simp
      linarith
    have : (2 * g : ℝ) ≤ Qn n := by linarith
    exact_mod_cast this
  have hQc : ∀ᶠ n in Uf, (Qc n : ℝ) = ((Qn n : ℝ) - r - r') / g := by
    filter_upwards [hdiv] with n h
    obtain ⟨m, hm⟩ := h
    simp only [Qc]
    rw [hm, Int.mul_ediv_cancel_left _ hg.ne']
    have : ((Qn n : ℝ) - r - r') = g * m := by exact_mod_cast hm
    rw [this]; field_simp
  have hQ' : Tendsto (fun n => (Qc n : ℝ) / p n) Uf (𝓝 (κ / g)) := by
    have h := (hQ.div_const (g : ℝ)).sub (tendsto_inv_p hPY ((r + r') / g))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hQc] with n hn
    rw [hn]; field_simp; ring
  refine reflect_profile (cls_profile hPY hg hr0 hrg) (cls_profile hPZ hg hr0' hrg') Qc (by positivity) hQ' ?_ ?_
    (fun ε hε => ?_) hx0 hxκ
  · filter_upwards [hQbig] with n h
    exact Int.ediv_nonneg (by omega) hg.le
  · filter_upwards [hd, hdiv] with n hdn hdv
    exact cls_avoid _ _ hg.ne' hdn hdv
  · filter_upwards [hσ ε hε, hQbig, hdiv, hd, hPY.sub, hPZ.sub] with n h hb hdv hdn hsY hsZ
    have := cls_slack_le (Y n) (Z n) (by omega) hg hr0 hrg hr0' hrg' hdv (fun y hy => (hsY y hy).1)
      (fun z hz => (hsZ z hz).1) hdn
    have : ((Qc n + 1 - (((cls (Y n) g r).filter (· ≤ Qc n)).card : ℤ) -
        (((cls (Z n) g r').filter (· ≤ Qc n)).card : ℤ) : ℤ) : ℝ) ≤
        ((Qn n + 1 - ((Y n).filter (· ≤ Qn n)).card - ((Z n).filter (· ≤ Qn n)).card : ℤ) : ℝ) := by
      exact_mod_cast this
    exact this.trans h

end BridgePlan.HalfA


-- ===== ClassConv =====

/-!
# Full class increments in class and original coordinates

The class `cls Y g r` is indexed by `k` with `r + g k ∈ Y`. A full increment of its profile on `[s, u]`
(class coordinates, scale `p`) is the same as `o(p)` holes of the class `r` of `Y` in `[g s p, g u p]`
(`ClassFull Y p g r (g s) (g u)`), up to one boundary point.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

theorem classFull_of_full {Y : ℕ → Finset ℤ} {p : ℕ → ℕ} {g r : ℤ} (hg : 0 < g) (hr0 : 0 ≤ r) (hrg : r < g)
    (hP : Profile (fun n => cls (Y n) g r) p) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u)
    (h : u - s ≤ dens (fun n => cls (Y n) g r) p u - dens (fun n => cls (Y n) g r) p s) :
    ClassFull Y p g r (g * s) (g * u) := by
  classical
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  intro ε hε
  filter_upwards [full_of_dens hP hs hsu h (ε / 2) (by positivity), inv_small hP (show 0 < ε / 2 by positivity)]
    with n hn hinv
  set A := ⌈s * p n⌉
  set B := ⌊u * p n⌋
  set T := cls (Y n) g r
  have h1 : (holesCls (Y n) g r ⌈(g : ℝ) * s * p n⌉ ⌊(g : ℝ) * u * p n⌋).card ≤ (Icc (A - 1) B \ T).card := by
    refine card_le_card_of_injOn (fun v => (v - r) / g) (fun v hv => ?_) (fun v hv v' hv' hvv => ?_)
    · simp only [holesCls, coe_filter, mem_Icc, Set.mem_setOf_eq] at hv
      obtain ⟨⟨hv1, hv2⟩, ⟨m, hm⟩, hvY⟩ := hv
      have hk : (v - r) / g = m := by rw [hm, Int.mul_ediv_cancel_left _ hg.ne']
      simp only [coe_sdiff, coe_Icc, Set.mem_diff, Set.mem_Icc, mem_coe]
      rw [hk]
      have hv1' : (g : ℝ) * s * p n ≤ v := Int.ceil_le.1 hv1
      have hv2' : (v : ℝ) ≤ (g : ℝ) * u * p n := Int.le_floor.1 hv2
      have hvm : (v : ℝ) = r + g * m := by have : v = r + g * m := by linarith
                                           exact_mod_cast this
      have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
      have hrg' : (r : ℝ) < g := by exact_mod_cast hrg
      refine ⟨⟨?_, ?_⟩, fun hT => hvY ?_⟩
      · have : s * p n < m + 1 := by
          have : (g : ℝ) * (s * p n) < g * (m + 1) := by nlinarith
          exact lt_of_mul_lt_mul_left this hgr.le
        have : A ≤ m + 1 := Int.ceil_le.2 (by push_cast; exact this.le)
        omega
      · apply Int.le_floor.2
        have : (g : ℝ) * m ≤ g * (u * p n) := by nlinarith
        exact le_of_mul_le_mul_left this hgr
      · have := (mem_cls hg.ne').1 hT
        convert this using 1; linarith
    · simp only [holesCls, coe_filter, mem_Icc, Set.mem_setOf_eq] at hv hv'
      obtain ⟨-, ⟨m, hm⟩, -⟩ := hv
      obtain ⟨-, ⟨m', hm'⟩, -⟩ := hv'
      simp only at hvv
      rw [hm, hm', Int.mul_ediv_cancel_left _ hg.ne', Int.mul_ediv_cancel_left _ hg.ne'] at hvv
      have : v - r = v' - r := by rw [hm, hm', hvv]
      linarith
  have h2 : Icc (A - 1) B \ T ⊆ insert (A - 1) (Icc A B \ T) := by
    intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert] at hk ⊢
    by_cases hkA : k = A - 1
    · left; exact hkA
    · right; exact ⟨⟨by omega, hk.1.2⟩, hk.2⟩
  have h3 := (card_le_card h2).trans (card_insert_le _ _)
  have h4 : ((holesCls (Y n) g r ⌈(g : ℝ) * s * p n⌉ ⌊(g : ℝ) * u * p n⌋).card : ℝ) ≤
      ((Icc A B \ T).card : ℝ) + 1 := by exact_mod_cast h1.trans h3
  have : (1 : ℝ) ≤ ε / 2 * p n := hinv
  linarith

theorem filter_floor_eq'' (S : Finset ℤ) (x y : ℝ) :
    S.filter (fun z : ℤ => x < (z : ℝ) ∧ (z : ℝ) ≤ y) = S.filter (fun z => ⌊x⌋ < z ∧ z ≤ ⌊y⌋) := by
  ext z; simp only [Finset.mem_filter, Int.floor_lt, Int.le_floor]

theorem full_of_classFull {Y : ℕ → Finset ℤ} {p : ℕ → ℕ} {g r : ℤ} (hg : 0 < g) (hr0 : 0 ≤ r) (hrg : r < g)
    (hP : Profile (fun n => cls (Y n) g r) p) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u)
    (hfull : ClassFull Y p g r (g * s) (g * u)) :
    dens (fun n => cls (Y n) g r) p u - dens (fun n => cls (Y n) g r) p s = u - s := by
  classical
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  refine le_antisymm (dens_lip hP hs hsu) (le_of_forall_pos_le_add fun ε hε => ?_)
  have hlim := (dens_tendsto hP (hs.trans hsu)).sub (dens_tendsto hP hs)
  have hev : ∀ᶠ n in Uf, u - s - ε ≤ ratio (fun n => cls (Y n) g r) p u n - ratio (fun n => cls (Y n) g r) p s n := by
    filter_upwards [hfull (ε / 2) (by positivity), inv_small hP (show 0 < ε / 4 by positivity)] with n hn hinv
    have hp : (0 : ℝ) < p n := by
      by_contra h; push_neg at h
      have : ε / 4 * p n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
    have hpn : 0 < p n := by exact_mod_cast hp
    rw [ratio_sub n hpn hsu, filter_floor_eq'']
    set A := ⌊s * p n⌋
    set B := ⌊u * p n⌋
    set T := cls (Y n) g r
    set H := holesCls (Y n) g r ⌈(g : ℝ) * s * p n⌉ ⌊(g : ℝ) * u * p n⌋
    have hsplit := card_filter_add_card_filter_not (s := Ioc A B) (fun k => k ∈ T)
    have hf : (Ioc A B).filter (fun k => k ∈ T) = T.filter (fun z => A < z ∧ z ≤ B) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ioc]; tauto
    have hI : ((Ioc A B).card : ℤ) = B - A := by
      have hAB : A ≤ B := Int.floor_mono (mul_le_mul_of_nonneg_right hsu hp.le)
      simp only [Int.card_Ioc]; omega
    have hout : ((Ioc A B).filter (fun k => k ∉ T)).card ≤ (insert (r + g * B) H).card := by
      refine card_le_card_of_injOn (fun k => r + g * k) (fun k hk => ?_) (fun k _ k' _ h => ?_)
      · simp only [coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hk
        obtain ⟨⟨hk1, hk2⟩, hkT⟩ := hk
        simp only [coe_insert, Set.mem_insert_iff, mem_coe]
        by_cases hkB : k = B
        · left; rw [hkB]
        · right
          have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
          have hrg' : (r : ℝ) < g := by exact_mod_cast hrg
          have hk1' : s * p n < k := by
            have := Int.floor_lt.1 (show A < k from hk1); exact_mod_cast this
          have hk2' : ((k : ℤ) : ℝ) + 1 ≤ u * p n := by
            have : k + 1 ≤ B := by omega
            have := Int.le_floor.1 this; push_cast at this ⊢; exact this
          simp only [H, holesCls, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ⟨k, by ring⟩, fun hY => hkT ((mem_cls hg.ne').2 hY)⟩
          · push_cast; nlinarith
          · push_cast; nlinarith
      · simp only at h
        exact mul_left_cancel₀ hg.ne' (by linarith)
    have hcard := (card_insert_le (r + g * B) H)
    rw [hf] at hsplit
    have hAr : (A : ℝ) ≤ s * p n := Int.floor_le _
    have hBr : u * p n < (B : ℝ) + 1 := Int.lt_floor_add_one _
    have hmain : ((B - A : ℤ) : ℝ) ≤ ((T.filter (fun z => A < z ∧ z ≤ B)).card : ℝ) + H.card + 1 := by
      have : (B - A : ℤ) ≤ ((T.filter (fun z => A < z ∧ z ≤ B)).card : ℤ) + H.card + 1 := by omega
      exact_mod_cast this
    push_cast at hmain
    rw [le_div_iff₀ hp]
    have : (1 : ℝ) ≤ ε / 4 * p n := hinv
    nlinarith
  have := ge_of_tendsto hlim hev
  linarith

end BridgePlan.HalfA


-- ===== ShiftTransfer =====

/-!
# A realized small shift moves full class pieces (LIMITFORMS l.51)

Class functions `c r = dens (cls Y g (r mod g))`. A shift sequence `u_n ≥ 0`, `u_n = o(p)`, `u_n ≡ ρ (mod g)`,
with `Y + u + Z` avoiding `Q` (`Q/p → κ`, `o(p)` slack) moves full pieces of `c r` into full pieces of
`c (r + ρ)`, shrunk by `δ` at both ends (`t + δ < κ/g`).
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

theorem shift_transfer {Y Z : ℕ → Finset ℤ} {p : ℕ → ℕ} (hPY : Profile Y p) (hPZ : Profile Z p)
    (Qn un : ℕ → ℤ) {κ : ℝ} (hQ : Tendsto (fun n => (Qn n : ℝ) / p n) Uf (𝓝 κ))
    (hd : ∀ᶠ n in Uf, ∀ y ∈ Y n, ∀ z ∈ Z n, y + z ≠ Qn n)
    (hdu : ∀ᶠ n in Uf, ∀ y ∈ Y n, ∀ z ∈ Z n, y + un n + z ≠ Qn n)
    (hu0 : ∀ᶠ n in Uf, 0 ≤ un n) (hu : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (un n : ℝ) ≤ ε * p n)
    (hσ : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
      ((Qn n + 1 - ((Y n).filter (· ≤ Qn n)).card - ((Z n).filter (· ≤ Qn n)).card : ℤ) : ℝ) ≤ ε * p n)
    {g ρ : ℤ} (hg : 0 < g) (hρ : ∀ᶠ n in Uf, g ∣ un n - ρ) :
    ∀ r s t δ, 0 ≤ s → 0 < δ → s + 2 * δ ≤ t → t + δ < κ / g →
      dens (fun n => cls (Y n) g (r % g)) p t - dens (fun n => cls (Y n) g (r % g)) p s = t - s →
      dens (fun n => cls (Y n) g ((r + ρ) % g)) p (t - δ) -
        dens (fun n => cls (Y n) g ((r + ρ) % g)) p (s + δ) = (t - δ) - (s + δ) := by
  intro r s t δ hs hδ hst htκ hfull
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hr0 : 0 ≤ r % g := Int.emod_nonneg _ hg.ne'
  have hrg : r % g < g := Int.emod_lt_of_pos _ hg
  have hr0' : 0 ≤ (r + ρ) % g := Int.emod_nonneg _ hg.ne'
  have hrg' : (r + ρ) % g < g := Int.emod_lt_of_pos _ hg
  have hCF := classFull_of_full hg hr0 hrg (cls_profile hPY hg hr0 hrg) hs (by linarith) hfull.ge
  have hrr : ∀ᶠ n in Uf, g ∣ r % g + un n - (r + ρ) % g := by
    filter_upwards [hρ] with n h
    have e1 := Int.emod_add_mul_ediv r g
    have e2 := Int.emod_add_mul_ediv (r + ρ) g
    obtain ⟨m, hm⟩ := h
    exact ⟨m - r / g + (r + ρ) / g, by linear_combination hm + e1 - e2⟩
  have hκ' : g * t + g * δ < κ := by
    have := mul_lt_mul_of_pos_left htκ hgr
    rw [mul_div_cancel₀ _ hgr.ne'] at this; linarith
  have h2 := class_shift_full hPY hPZ Qn un hQ hd hdu hu0 hu hσ hrr (by positivity : (0 : ℝ) ≤ g * s)
    (by nlinarith) (by positivity : (0 : ℝ) < g * δ) hκ' hCF
  rw [show (g : ℝ) * s + g * δ = g * (s + δ) by ring, show (g : ℝ) * t - g * δ = g * (t - δ) by ring] at h2
  exact full_of_classFull hg hr0' hrg' (cls_profile hPY hg hr0' hrg') (by linarith) (by linarith) h2

end BridgePlan.HalfA
