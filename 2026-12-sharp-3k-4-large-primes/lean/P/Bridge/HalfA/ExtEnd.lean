import P.Bridge.HalfA.Endpoint2
import P.Bridge.HalfA.ExtHeight

-- ===== ExteriorCounts =====

/-!
# ENDPOINT exterior: counts in the extended domains and the endgame (ENDPOINT l.24–29, 65–71)

Exterior case `P < q < p`, `a = q − P`, `b = p − q`. At the low end `Y`, `Z` avoid `a + D_X`, at the high end
their deficits avoid `b + D_X`; translates by points of `X` at the opposite end still avoid. Counts in the
extended domains `[0, a + 4W]`, `[0, b + 4W]`, slack, and with every end full through `N` the integer
`3k − 4` theorem puts each side near its two endpoints; the height then contradicts `NoIntIsoStmt`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

/-- Pair counts through `R ≥ Q` when the pair avoids the sum `Q`. -/
theorem pair_upper (Y Z : Finset ℤ) {Q R : ℤ} (hQ : 0 ≤ Q) (hQR : Q ≤ R) (hY : ∀ y ∈ Y, 0 ≤ y)
    (hZ : ∀ z ∈ Z, 0 ≤ z) (hd : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) :
    ((Y.filter (· ≤ R)).card : ℤ) + (Z.filter (· ≤ R)).card ≤ Q + 1 + 2 * (R - Q) := by
  have h := disj_count Y Z Q hQ hY hZ hd
  have e : ∀ V : Finset ℤ, ((V.filter (· ≤ R)).card : ℤ) ≤ (V.filter (· ≤ Q)).card + (R - Q) := by
    intro V
    have hsub : V.filter (· ≤ R) ⊆ V.filter (· ≤ Q) ∪ Ioc Q R := by
      intro x hx; simp only [mem_filter, mem_union, mem_Ioc] at hx ⊢
      by_cases h : x ≤ Q
      · left; exact ⟨hx.1, h⟩
      · right; exact ⟨by omega, hx.2⟩
    have := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ((Ioc Q R).card : ℤ) = R - Q := by rw [Int.card_Ioc]; omega
    have : ((V.filter (· ≤ R)).card : ℤ) ≤ (V.filter (· ≤ Q)).card + (Ioc Q R).card := by exact_mod_cast this
    linarith
  have := e Y; have := e Z
  linarith

/-- Two adjacent points in a large subset of `[0, N]`. -/
theorem adjacent_of_large {S : Finset ℤ} {N : ℤ} (hN : 0 ≤ N) (hS : ∀ s ∈ S, 0 ≤ s ∧ s ≤ N)
    (hc : N + 3 ≤ 2 * (S.card : ℤ)) :
    ∃ n₀ ∈ S, n₀ + 1 ∈ S := by
  classical
  by_contra h
  push Not at h
  -- `S` and `S + 1` are disjoint subsets of `[0, N + 1]`
  have hdisj : Disjoint S (S.image (fun s => s + 1)) := by
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx'
    exact h s hs hx
  have hsub : S ∪ S.image (fun s => s + 1) ⊆ Icc 0 (N + 1) := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · have := hS x hx; exact mem_Icc.2 ⟨this.1, by omega⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      have := hS s hs; exact mem_Icc.2 ⟨by omega, by omega⟩
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective 1), Int.card_Icc] at h1
  omega

/-- **X7 at one end**: `Y`, `Z` avoid `Q`, translates of `Y` by `−u` (`u ∈ X'`, the opposite end) still avoid
`Q − Z`, slack `≤ σ` on `[0, Q]`, `0 ∈ Y`, `S = X' ∩ [0, N]` large: every point of `Y` through `R ≥ Q`
is at most `|Y ∩ [0, R]| + σ + (R − Q) + N − |S|`. -/
theorem end_near (hG : IntThreeKStmt) {Y Z X' : Finset ℤ} {Q R N σ : ℤ} (hQ : 0 ≤ Q) (hQR : Q ≤ R) (hN : 0 ≤ N)
    (hY : ∀ y ∈ Y, 0 ≤ y) (hZ : ∀ z ∈ Z, 0 ≤ z) (hX' : ∀ u ∈ X', 0 ≤ u) (hY0 : (0 : ℤ) ∈ Y)
    (hd : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) (htr : ∀ y ∈ Y, ∀ u ∈ X', ∀ z ∈ Z, y - u + z ≠ Q)
    (hsl : Q + 1 - ((Y.filter (· ≤ Q)).card : ℤ) - ((Z.filter (· ≤ Q)).card : ℤ) ≤ σ)
    (hfull : N + 3 ≤ 2 * ((X'.filter (· ≤ N)).card : ℤ))
    (hr : σ + (R - Q) + N - ((X'.filter (· ≤ N)).card : ℤ) ≤
      min ((Y.filter (· ≤ R)).card : ℤ) ((X'.filter (· ≤ N)).card : ℤ) - 4) :
    ∀ y ∈ Y, y ≤ R → y ≤ ((Y.filter (· ≤ R)).card : ℤ) + (σ + (R - Q) + N - ((X'.filter (· ≤ N)).card : ℤ)) := by
  classical
  set V := Y.filter (· ≤ R)
  set S := X'.filter (· ≤ N)
  have hSrange : ∀ s ∈ S, 0 ≤ s ∧ s ≤ N := fun s hs => ⟨hX' s (mem_filter.1 hs).1, (mem_filter.1 hs).2⟩
  obtain ⟨n₀, hn₀, hn₁⟩ := adjacent_of_large hN hSrange hfull
  set U1 := (Icc 0 Q).filter (fun w => Q - w ∉ Z)
  have hU1 : (U1.card : ℤ) = Q + 1 - ((Z.filter (· ≤ Q)).card : ℤ) := by
    have h1 : (Icc 0 Q).filter (fun w => Q - w ∈ Z) = (Z.filter (· ≤ Q)).image (fun z => Q - z) := by
      ext w; simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨Q - w, ⟨h3, by omega⟩, by ring⟩
      · rintro ⟨z, ⟨hz, hzQ⟩, rfl⟩; exact ⟨⟨by omega, by linarith [hZ z hz]⟩, by simpa using hz⟩
    have h2 := card_filter_add_card_filter_not (s := Icc 0 Q) (fun w => Q - w ∈ Z)
    rw [h1, card_image_of_injective _ (sub_right_injective)] at h2
    have h3 : ((Icc 0 Q).card : ℤ) = Q + 1 := by rw [Int.card_Icc]; omega
    have : (((Z.filter (· ≤ Q)).card + U1.card : ℕ) : ℤ) = (Icc 0 Q).card := by exact_mod_cast h2
    push_cast at this; linarith
  have hsub : V + S.image (fun s => -s) ⊆ U1 ∪ Ico (-N) 0 ∪ Ioc Q R := by
    intro w hw
    obtain ⟨v, hv, b, hb, rfl⟩ := mem_add.1 hw
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
    have hvV := mem_filter.1 hv
    have huS := mem_filter.1 hu
    have hv0 := hY v hvV.1
    have hu0 := hX' u huS.1
    by_cases h1 : v + -u < 0
    · exact mem_union_left _ (mem_union_right _ (mem_Ico.2 ⟨by linarith [huS.2], h1⟩))
    · by_cases h2 : Q < v + -u
      · exact mem_union_right _ (mem_Ioc.2 ⟨h2, by linarith [hvV.2]⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_Icc.2 ⟨by linarith, by linarith⟩,
          fun hz => htr v hvV.1 u huS.1 _ hz (by ring)⟩))
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hIco : ((Ico (-N) 0).card : ℤ) = N := by rw [Int.card_Ico]; omega
  have hIoc : ((Ioc Q R).card : ℤ) = R - Q := by rw [Int.card_Ioc]; omega
  have hYQ : ((Y.filter (· ≤ Q)).card : ℤ) ≤ V.card := by
    have : Y.filter (· ≤ Q) ⊆ V := fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hQR⟩
    exact_mod_cast card_le_card this
  have hcard' : ((V + S.image (fun s => -s)).card : ℤ) ≤ V.card + S.card +
      (σ + (R - Q) + N - S.card) := by
    have : ((V + S.image (fun s => -s)).card : ℤ) ≤ U1.card + (Ico (-N) 0).card + (Ioc Q R).card := by
      exact_mod_cast hcard
    linarith
  intro y hy hyR
  exact ends_by hG (mem_filter.2 ⟨hY0, by linarith⟩) hn₀ hn₁ hcard' hr y (mem_filter.2 ⟨hy, hyR⟩)

-- ===== ExteriorAvoidance =====

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

theorem L_sum_eq (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    c.L X + c.L Y + c.L Z = c.P + p := by
  have := sum3 c.L X Y Z hXY hXZ hYZ; unfold P; linarith

/-- Low end of the exterior: `y + z ≠ (q − P) + D_X`, and `y − u + z ≠ (q − P) + D_X` for deficits `u` of `X`. -/
theorem ext_low_avoid {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {y z u : ℤ} (hy : y ∈ c.S Y)
    (hz : z ∈ c.S Z) (hu : u ∈ c.V X) : y - u + z ≠ (c.q - c.P) + c.D X := by
  intro h
  obtain ⟨x, hx, rfl⟩ := mem_V.1 hu
  have hP : c.D X = c.P - c.L X := rfl
  apply c.avoid_any X Y Z hXY hXZ hYZ hx hy hz
  rw [show x + y + z - c.q = 0 by linarith]; exact dvd_zero _

/-- High end of the exterior: deficits satisfy `v_Y − u + v_Z ≠ (p − q) + D_X` for low points `u` of `X`. -/
theorem ext_high_avoid {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {v w u : ℤ} (hv : v ∈ c.V Y)
    (hw : w ∈ c.V Z) (hu : u ∈ c.S X) : v - u + w ≠ ((p : ℤ) - c.q) + c.D X := by
  intro h
  obtain ⟨y, hy, rfl⟩ := mem_V.1 hv
  obtain ⟨z, hz, rfl⟩ := mem_V.1 hw
  have hP : c.D X = c.P - c.L X := rfl
  have hL := c.L_sum_eq X Y Z hXY hXZ hYZ
  apply c.avoid_any X Y Z hXY hXZ hYZ hu hy hz
  rw [show u + y + z - c.q = 0 by linarith]; exact dvd_zero _

end LiftCfg

-- ===== ExteriorSides =====

theorem filter_le_add (V : Finset ℤ) {Q R : ℤ} (hQR : Q ≤ R) :
    ((V.filter (· ≤ R)).card : ℤ) ≤ (V.filter (· ≤ Q)).card + (R - Q) := by
  have hsub : V.filter (· ≤ R) ⊆ V.filter (· ≤ Q) ∪ Ioc Q R := by
    intro x hx; simp only [mem_filter, mem_union, mem_Ioc] at hx ⊢
    by_cases h : x ≤ Q
    · left; exact ⟨hx.1, h⟩
    · right; exact ⟨by omega, hx.2⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : ((Ioc Q R).card : ℤ) = R - Q := by rw [Int.card_Ioc]; omega
  have : ((V.filter (· ≤ R)).card : ℤ) ≤ (V.filter (· ≤ Q)).card + (Ioc Q R).card := by exact_mod_cast this
  linarith

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- Every point of a side lies at most `a + 4W`, or its deficit at most `b + 4W`. -/
theorem ext_cover {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {W : ℤ} (hW : 0 ≤ W)
    (hD : c.D X ≤ 2 * W ∧ c.D Z ≤ 2 * W) :
    (c.sz Y : ℤ) ≤ ((c.S Y).filter (· ≤ (c.q - c.P) + 4 * W)).card +
      ((c.V Y).filter (· ≤ ((p : ℤ) - c.q) + 4 * W)).card := by
  classical
  obtain ⟨hD1, hD2⟩ := hD
  have hL := c.L_sum_eq X Y Z hXY hXZ hYZ
  have hDX : c.D X = c.P - c.L X := rfl
  have hDZ : c.D Z = c.P - c.L Z := rfl
  have hsub : c.S Y ⊆ (c.S Y).filter (· ≤ (c.q - c.P) + 4 * W) ∪
      ((c.V Y).filter (· ≤ ((p : ℤ) - c.q) + 4 * W)).image (fun v => c.L Y - v) := by
    intro s hs
    by_cases h : s ≤ (c.q - c.P) + 4 * W
    · exact mem_union_left _ (mem_filter.2 ⟨hs, h⟩)
    · apply mem_union_right
      push Not at h
      refine mem_image.2 ⟨c.L Y - s, mem_filter.2 ⟨mem_image.2 ⟨s, hs, rfl⟩, by linarith⟩, by ring⟩
  have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  unfold sz; exact_mod_cast this

end LiftCfg

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

theorem sz_pair {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    c.sz Y + c.sz Z = ((c.q - c.P) + ((p : ℤ) - c.q)) + c.E X + c.D X := by
  have h1 := sum3 c.sz X Y Z hXY hXZ hYZ
  have hE : c.E X = c.L X - c.sz X - c.r := rfl
  have hD : c.D X = c.P - c.L X := rfl
  have hr : c.r = p - c.sz 0 - c.sz 1 - c.sz 2 := rfl
  linarith

/-- Pair counts in the low extended domain. -/
theorem ext_low_pair {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {W : ℤ}
    (hD : 0 ≤ c.D X ∧ c.D X ≤ 4 * W) (hPq : c.P < c.q) :
    ((c.S Y).filter (· ≤ (c.q - c.P) + 4 * W)).card + (((c.S Z).filter (· ≤ (c.q - c.P) + 4 * W)).card : ℤ) ≤
      (c.q - c.P) + c.D X + 1 + 2 * (4 * W - c.D X) := by
  have := pair_upper (c.S Y) (c.S Z) (Q := (c.q - c.P) + c.D X) (R := (c.q - c.P) + 4 * W) (by omega) (by omega)
    (fun y hy => (c.sub Y y hy).1) (fun z hz => (c.sub Z z hz).1)
    (fun y hy z hz h => c.ext_low_avoid hXY hXZ hYZ hy hz (zero_mem_V X) (by linarith))
  linarith

/-- Pair counts in the high extended domain. -/
theorem ext_high_pair {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {W : ℤ}
    (hD : 0 ≤ c.D X ∧ c.D X ≤ 4 * W) (hqp : c.q < p) :
    ((c.V Y).filter (· ≤ ((p : ℤ) - c.q) + 4 * W)).card + (((c.V Z).filter (· ≤ ((p : ℤ) - c.q) + 4 * W)).card : ℤ) ≤
      ((p : ℤ) - c.q) + c.D X + 1 + 2 * (4 * W - c.D X) := by
  have := pair_upper (c.V Y) (c.V Z) (Q := ((p : ℤ) - c.q) + c.D X) (R := ((p : ℤ) - c.q) + 4 * W) (by omega)
    (by omega) (fun v hv => (V_range hv).1) (fun v hv => (V_range hv).1)
    (fun v hv w hw h => c.ext_high_avoid hXY hXZ hYZ hv hw (c.zero_mem X) (by linarith))
  linarith

end LiftCfg

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- **Every point of a side is near one of its two endpoints** (ENDPOINT l.67–69), when the opposite ends of
`X` are nearly full through `N`. -/
theorem side_near (hG : IntThreeKStmt) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {W N : ℤ}
    (hW3 : 3 ≤ W) (hEl : ∀ i, 3 - W ≤ c.E i) (hDb : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * W - 3)
    (hPq : c.P < c.q) (hqp : c.q < p) (hN : 1000000 * W ≤ N) (ha : 1000000 * N ≤ c.q - c.P)
    (hb : 1000000 * N ≤ (p : ℤ) - c.q)
    (hfS : N + 1 - N / 1000 ≤ (((c.S X).filter (· ≤ N)).card : ℤ))
    (hfV : N + 1 - N / 1000 ≤ (((c.V X).filter (· ≤ N)).card : ℤ)) :
    ∀ s ∈ c.S Y, s ≤ (c.q - c.P) / 2 + 40 * W + N / 1000 ∨
      c.L Y - (((p : ℤ) - c.q) / 2 + 40 * W + N / 1000) ≤ s := by
  set a := c.q - c.P with ha_def
  set b := (p : ℤ) - c.q with hb_def
  -- atoms for the divisions
  have ka := Int.emod_add_mul_ediv a 2; have ka0 := Int.emod_nonneg a (by norm_num : (2 : ℤ) ≠ 0)
  have ka1 := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 2)
  have kb := Int.emod_add_mul_ediv b 2; have kb0 := Int.emod_nonneg b (by norm_num : (2 : ℤ) ≠ 0)
  have kb1 := Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 2)
  have kN := Int.emod_add_mul_ediv N 1000; have kN0 := Int.emod_nonneg N (by norm_num : (1000 : ℤ) ≠ 0)
  have kN1 := Int.emod_lt_of_pos N (by norm_num : (0 : ℤ) < 1000)
  generalize a % 2 = ra at ka ka0 ka1
  generalize b % 2 = rb at kb kb0 kb1
  generalize N % 1000 = rN at kN kN0 kN1
  have hD4 : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 4 * W := fun i => ⟨(hDb i).1, by linarith [(hDb i).2]⟩
  have hD2 : ∀ i, c.D i ≤ 2 * W := fun i => by linarith [(hDb i).2]
  have pYZ := c.ext_low_pair hXY hXZ hYZ (hD4 X) hPq
  have pXZ := c.ext_low_pair hXY.symm hYZ hXZ (hD4 Y) hPq
  have pXY := c.ext_low_pair hXZ.symm hYZ.symm hXY (hD4 Z) hPq
  have qYZ := c.ext_high_pair hXY hXZ hYZ (hD4 X) hqp
  have qXZ := c.ext_high_pair hXY.symm hYZ hXZ (hD4 Y) hqp
  have qXY := c.ext_high_pair hXZ.symm hYZ.symm hXY (hD4 Z) hqp
  have cX := c.ext_cover hXY.symm hYZ hXZ (by linarith) ⟨hD2 Y, hD2 Z⟩
  have cY := c.ext_cover hXY hXZ hYZ (by linarith) ⟨hD2 X, hD2 Z⟩
  have cZ := c.ext_cover hXZ hXY hYZ.symm (by linarith) ⟨hD2 X, hD2 Y⟩
  have sYZ := c.sz_pair hXY hXZ hYZ
  have sXZ := c.sz_pair hXY.symm hYZ hXZ
  have sXY := c.sz_pair hXZ.symm hYZ.symm hXY
  have eX := hEl X; have eY := hEl Y; have eZ := hEl Z
  have dX := hDb X; have dY := hDb Y; have dZ := hDb Z
  set lX := (((c.S X).filter (· ≤ a + 4 * W)).card : ℤ)
  set lY := (((c.S Y).filter (· ≤ a + 4 * W)).card : ℤ)
  set lZ := (((c.S Z).filter (· ≤ a + 4 * W)).card : ℤ)
  set hX := (((c.V X).filter (· ≤ b + 4 * W)).card : ℤ)
  set hY := (((c.V Y).filter (· ≤ b + 4 * W)).card : ℤ)
  set hZ := (((c.V Z).filter (· ≤ b + 4 * W)).card : ℤ)
  -- the extended counts
  have lYZ : a - 9 * W + 2 ≤ lY + lZ := by linarith
  have hYZ' : b - 9 * W + 2 ≤ hY + hZ := by linarith
  have lY_lo : 2 * lY ≥ a - 30 * W := by linarith
  have hY_lo : 2 * hY ≥ b - 30 * W := by linarith
  have lY_hi : 2 * lY ≤ a + 25 * W := by linarith
  have hY_hi : 2 * hY ≤ b + 25 * W := by linarith
  -- the slacks of `(Y, Z)` at both ends
  have fY := filter_le_add (c.S Y) (show a + c.D X ≤ a + 4 * W by linarith)
  have fZ := filter_le_add (c.S Z) (show a + c.D X ≤ a + 4 * W by linarith)
  have gY := filter_le_add (c.V Y) (show b + c.D X ≤ b + 4 * W by linarith)
  have gZ := filter_le_add (c.V Z) (show b + c.D X ≤ b + 4 * W by linarith)
  have slo : a + c.D X + 1 - (((c.S Y).filter (· ≤ a + c.D X)).card : ℤ) -
      (((c.S Z).filter (· ≤ a + c.D X)).card : ℤ) ≤ 17 * W := by linarith
  have shi : b + c.D X + 1 - (((c.V Y).filter (· ≤ b + c.D X)).card : ℤ) -
      (((c.V Z).filter (· ≤ b + c.D X)).card : ℤ) ≤ 17 * W := by linarith
  -- low end of `Y`
  have hlow := end_near hG (Y := c.S Y) (Z := c.S Z) (X' := c.V X) (Q := a + c.D X) (R := a + 4 * W) (N := N)
    (σ := 17 * W) (by linarith) (by linarith) (by linarith) (fun y hy => (c.sub Y y hy).1)
    (fun z hz => (c.sub Z z hz).1) (fun u hu => (V_range hu).1) (c.zero_mem Y)
    (fun y hy z hz h => c.ext_low_avoid hXY hXZ hYZ hy hz (zero_mem_V X) (by linarith))
    (fun y hy u hu z hz => c.ext_low_avoid hXY hXZ hYZ hy hz hu) slo (by linarith)
    (by rw [le_sub_iff_add_le, le_min_iff]; constructor <;> linarith)
  -- high end of `Y`
  have hhigh := end_near hG (Y := c.V Y) (Z := c.V Z) (X' := c.S X) (Q := b + c.D X) (R := b + 4 * W) (N := N)
    (σ := 17 * W) (by linarith) (by linarith) (by linarith) (fun v hv => (V_range hv).1)
    (fun v hv => (V_range hv).1) (fun u hu => (c.sub X u hu).1) (zero_mem_V Y)
    (fun v hv w hw h => c.ext_high_avoid hXY hXZ hYZ hv hw (c.zero_mem X) (by linarith))
    (fun v hv u hu w hw => c.ext_high_avoid hXY hXZ hYZ hv hw hu) shi (by linarith)
    (by rw [le_sub_iff_add_le, le_min_iff]; constructor <;> linarith)
  intro s hs
  have hLY := c.L_sum_eq X Y Z hXY hXZ hYZ
  have hDX : c.D X = c.P - c.L X := rfl
  have hDZ : c.D Z = c.P - c.L Z := rfl
  by_cases hsa : s ≤ a + 4 * W
  · left
    have := hlow s hs hsa
    linarith
  · right
    push Not at hsa
    have hv : c.L Y - s ∈ c.V Y := mem_image.2 ⟨s, hs, rfl⟩
    have hvb : c.L Y - s ≤ b + 4 * W := by linarith
    have := hhigh _ hv hvb
    linarith

/-- **The exterior slacks** (ENDPOINT l.29–33): for the pair `(Y, Z)` opposite `X`, at most `17W` positions of
`[0, a + D_X]` (low) and of `[0, b + D_X]` (high deficits) are missed by `Y` and the reflected `Z`. -/
theorem ext_slacks {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {W : ℤ}
    (hW3 : 3 ≤ W) (hEl : ∀ i, 3 - W ≤ c.E i) (hDb : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * W - 3)
    (hPq : c.P < c.q) (hqp : c.q < p) :
    (c.q - c.P) + c.D X + 1 - (((c.S Y).filter (· ≤ (c.q - c.P) + c.D X)).card : ℤ) -
      (((c.S Z).filter (· ≤ (c.q - c.P) + c.D X)).card : ℤ) ≤ 17 * W ∧
    ((p : ℤ) - c.q) + c.D X + 1 - (((c.V Y).filter (· ≤ ((p : ℤ) - c.q) + c.D X)).card : ℤ) -
      (((c.V Z).filter (· ≤ ((p : ℤ) - c.q) + c.D X)).card : ℤ) ≤ 17 * W := by
  set a := c.q - c.P with ha_def
  set b := (p : ℤ) - c.q with hb_def
  have hD4 : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 4 * W := fun i => ⟨(hDb i).1, by linarith [(hDb i).2]⟩
  have hD2 : ∀ i, c.D i ≤ 2 * W := fun i => by linarith [(hDb i).2]
  have pYZ := c.ext_low_pair hXY hXZ hYZ (hD4 X) hPq
  have pXZ := c.ext_low_pair hXY.symm hYZ hXZ (hD4 Y) hPq
  have pXY := c.ext_low_pair hXZ.symm hYZ.symm hXY (hD4 Z) hPq
  have qYZ := c.ext_high_pair hXY hXZ hYZ (hD4 X) hqp
  have qXZ := c.ext_high_pair hXY.symm hYZ hXZ (hD4 Y) hqp
  have qXY := c.ext_high_pair hXZ.symm hYZ.symm hXY (hD4 Z) hqp
  have cX := c.ext_cover hXY.symm hYZ hXZ (by linarith) ⟨hD2 Y, hD2 Z⟩
  have cY := c.ext_cover hXY hXZ hYZ (by linarith) ⟨hD2 X, hD2 Z⟩
  have cZ := c.ext_cover hXZ hXY hYZ.symm (by linarith) ⟨hD2 X, hD2 Y⟩
  have sYZ := c.sz_pair hXY hXZ hYZ
  have sXZ := c.sz_pair hXY.symm hYZ hXZ
  have sXY := c.sz_pair hXZ.symm hYZ.symm hXY
  have eX := hEl X; have eY := hEl Y; have eZ := hEl Z
  have dX := hDb X; have dY := hDb Y; have dZ := hDb Z
  have fY := filter_le_add (c.S Y) (show a + c.D X ≤ a + 4 * W by linarith)
  have fZ := filter_le_add (c.S Z) (show a + c.D X ≤ a + 4 * W by linarith)
  have gY := filter_le_add (c.V Y) (show b + c.D X ≤ b + 4 * W by linarith)
  have gZ := filter_le_add (c.V Z) (show b + c.D X ≤ b + 4 * W by linarith)
  constructor <;> linarith

end LiftCfg

-- ===== ExteriorEndgame =====

open LowDensity

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- **The exterior endgame** (ENDPOINT X7–X8): a side `X` nearly full through `N` at both ends, with
`10⁶W ≤ N`, `10⁶N ≤ a, b`, contradicts `NoIntIsoStmt` given the integer `3k − 4` theorem. -/
theorem exterior_endgame (hG : IntThreeKStmt) (hni : NoIntIsoStmt) [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (hc : c.IsLiftOf (side A B C)) (hr : 1 ≤ trioR A B C) (X : Fin 3) {W N : ℤ}
    (hW3 : 3 ≤ W) (hEl : ∀ i, 3 - W ≤ c.E i) (hDb : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * W - 3)
    (hPq : c.P < c.q) (hqp : c.q < p) (hN : 1000000 * W ≤ N) (ha : 1000000 * N ≤ c.q - c.P)
    (hb : 1000000 * N ≤ (p : ℤ) - c.q)
    (hfS : N + 1 - N / 1000 ≤ (((c.S X).filter (· ≤ N)).card : ℤ))
    (hfV : N + 1 - N / 1000 ≤ (((c.V X).filter (· ≤ N)).card : ℤ)) : False := by
  set α := (c.q - c.P) / 2 + 40 * W + N / 1000
  set β := ((p : ℤ) - c.q) / 2 + 40 * W + N / 1000
  obtain ⟨d1, d2, d12⟩ := LiftCfg.distinct3 X
  have n1 := c.side_near hG (X := X) (Y := X + 1) (Z := X + 2) d1 d2 d12 hW3 hEl hDb hPq hqp hN ha hb hfS hfV
  have n2 := c.side_near hG (X := X) (Y := X + 2) (Z := X + 1) d2 d1 d12.symm hW3 hEl hDb hPq hqp hN ha hb hfS
    hfV
  have hloc : ∀ j, j ≠ X → ∀ s ∈ c.S j, s ≤ α ∨ c.L j - β ≤ s := by
    intro j hj s hs
    have hj' : j = X + 1 ∨ j = X + 2 := by fin_cases X <;> fin_cases j <;> simp_all <;> decide
    rcases hj' with rfl | rfl
    · exact n1 s hs
    · exact n2 s hs
  have hL1 := c.L_sum_eq X (X + 1) (X + 2) d1 d2 d12
  have hD0 : c.D X = c.P - c.L X := rfl
  have hD1 : c.D (X + 1) = c.P - c.L (X + 1) := rfl
  have hD2 : c.D (X + 2) = c.P - c.L (X + 2) := rfl
  have e0 := hDb X; have e1 := hDb (X + 1); have e2 := hDb (X + 2)
  have ka := Int.emod_add_mul_ediv (c.q - c.P) 2; have ka0 := Int.emod_nonneg (c.q - c.P) (by norm_num : (2 : ℤ) ≠ 0)
  have ka1 := Int.emod_lt_of_pos (c.q - c.P) (by norm_num : (0 : ℤ) < 2)
  have kb := Int.emod_add_mul_ediv ((p : ℤ) - c.q) 2
  have kb0 := Int.emod_nonneg ((p : ℤ) - c.q) (by norm_num : (2 : ℤ) ≠ 0)
  have kb1 := Int.emod_lt_of_pos ((p : ℤ) - c.q) (by norm_num : (0 : ℤ) < 2)
  have kN := Int.emod_add_mul_ediv N 1000; have kN0 := Int.emod_nonneg N (by norm_num : (1000 : ℤ) ≠ 0)
  have kN1 := Int.emod_lt_of_pos N (by norm_num : (0 : ℤ) < 1000)
  generalize (c.q - c.P) % 2 = ra at ka ka0 ka1
  generalize ((p : ℤ) - c.q) % 2 = rb at kb kb0 kb1
  generalize N % 1000 = rN at kN kN0 kN1
  have hmin := min_choice (c.L (X + 1)) (c.L (X + 2))
  have hmax := max_choice (c.L (X + 1)) (c.L (X + 2))
  refine exterior_height_false hni hE c hc hr X (α := α) (β := β) hloc ?_ ?_ ?_ ?_ ?_
  · constructor <;> linarith
  · rcases hmin with h | h <;> rw [h] <;> linarith
  · rcases hmin with h | h <;> rcases hmax with h' | h' <;> rw [h, h'] <;> linarith
  · rcases hmin with h | h <;> rcases hmax with h' | h' <;> rw [h, h'] <;> linarith
  · rcases hmax with h' | h' <;> rw [h'] <;> linarith

end LiftCfg

end BridgePlan.HalfA
