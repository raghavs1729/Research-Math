import P.Bridge.HalfA.Dense

-- ===== ThreeBasic =====

/-!
# THREERESIDUES: slack units, rows and the tip bound (THREERESIDUES l.9–24)

* `slack_ge`: for distinct sides `X, Y, Z` and `0 ≤ q`, any set `T ⊆ [0, q]` of positions `t` with
  `t ∉ S_Y` and `q − t ∉ S_X` has `|T| ≤ σ_Z` (a "unit of reflected slack, row `X`, partner `Y`").
* `Row`: for side `X`, an index `k ≥ 1` with `q − 3k ∈ S_X` and `q − 3i ∉ S_X` for `0 ≤ i < k`
  (so `3k` is the least multiple of three absent from `J_X = [0, q] \ (q − S_X)`).
* `row_split`: for `0 < i < k`, `3i ∉ S_Y` or `3(k − i) ∉ S_Z`; so the two charge sets of row `X`
  have total size at least `k − 1` (l.24).
* `tip_bound`: if `D_X = 3 u_X` (`a = 0`, `o_X = 0`), then `k_X ≠ u_X` and `k_X ≥ u_X + 1 − c_Y − c_Z`
  (l.21–22, (4)).
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem sig_symm (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    c.sig Z = c.qp - (c.Sl X).card - (c.Sl Y).card := by
  unfold sig
  rcases two_cases Z X Y hXZ.symm hYZ.symm hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · ring

/-- Units of reflected slack (THREERESIDUES l.68). -/
theorem slack_ge (hq : 0 ≤ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (T : Finset ℤ) (hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ c.q ∧ t ∉ c.S Y ∧ c.q - t ∉ c.S X) :
    (T.card : ℤ) ≤ c.sig Z := by
  classical
  rw [sig_symm X Y Z hXY hXZ hYZ]
  have hqp : c.qp = c.q + 1 := by unfold qp; omega
  set A := c.Sl Y
  set B := (c.Sl X).image (fun x => c.q - x)
  have hB : B.card = (c.Sl X).card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hsub : A ∪ B ∪ T ⊆ Icc 0 c.q := by
    intro t ht
    simp only [A, B, Sl, mem_union, mem_filter, mem_image, mem_Icc] at ht ⊢
    rcases ht with (⟨h1, h2⟩ | ⟨x, ⟨h1, h2⟩, rfl⟩) | h
    · exact ⟨(c.sub Y t h1).1, h2⟩
    · have := (c.sub X x h1).1; omega
    · exact ⟨(hT t h).1, (hT t h).2.1⟩
  have d1 : Disjoint A B := by
    rw [disjoint_left]; intro t ht ht'
    simp only [A, B, Sl, mem_filter, mem_image] at ht ht'
    obtain ⟨x, ⟨hx, _⟩, rfl⟩ := ht'
    exact avoid_any Z X Y hXZ.symm hYZ.symm hXY (c.zero_mem Z) hx ht.1
      (by rw [show 0 + x + (c.q - x) - c.q = 0 by ring]; simp)
  have d2 : Disjoint (A ∪ B) T := by
    rw [disjoint_left]; intro t ht htT
    obtain ⟨-, -, h1, h2⟩ := hT t htT
    simp only [A, B, Sl, mem_union, mem_filter, mem_image] at ht
    rcases ht with ⟨h, _⟩ | ⟨x, ⟨hx, _⟩, hxt⟩
    · exact h1 h
    · exact h2 (by rw [← hxt, show c.q - (c.q - x) = x by ring]; exact hx)
  have := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hB, Int.card_Icc] at this
  omega

/-- A row of THREERESIDUES (l.20): `3k` is the least multiple of three absent from `J_X`. -/
structure Row (c : LiftCfg p) (X : Fin 3) (k : ℤ) : Prop where
  one_le : 1 ≤ k
  le_q : 3 * k ≤ c.q
  mem : c.q - 3 * k ∈ c.S X
  min : ∀ i, 0 ≤ i → i < k → c.q - 3 * i ∉ c.S X

/-- An active side has a row (`3k` the least multiple of three absent from `J_X`; `k ≥ 1` since
`q ∉ S_X` by the occupied origins). -/
theorem exists_row (X : Fin 3) (x : ℤ) (hx : x ∈ c.S X) (hxq : x ≤ c.q) (h3 : (3 : ℤ) ∣ c.q - x) :
    ∃ k, c.Row X k := by
  classical
  obtain ⟨d, hd⟩ := h3
  have hx0 := (c.sub X x hx).1
  have hex : ∃ n : ℕ, c.q - 3 * (n : ℤ) ∈ c.S X := ⟨d.toNat, by rw [Int.toNat_of_nonneg (by omega)]; rw [show c.q - 3 * d = x by omega]; exact hx⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, c.q - 3 * (n : ℤ) ∈ c.S X ∧ ∀ i : ℕ, i < n → c.q - 3 * (i : ℤ) ∉ c.S X :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hq0 : c.q ∉ c.S X := by
    obtain ⟨Y, Z, hXY, hXZ, hYZ⟩ : ∃ Y Z : Fin 3, X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z :=
      ⟨X + 1, X + 2, (distinct3 X).1, (distinct3 X).2.1, (distinct3 X).2.2⟩
    intro h
    exact avoid_any X Y Z hXY hXZ hYZ h (c.zero_mem Y) (c.zero_mem Z) (by simp)
  have hn1 : 1 ≤ n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    rw [this] at hn; simp at hn; exact hq0 hn
  have hle := (c.sub X _ hn).1
  refine ⟨n, by exact_mod_cast hn1, by omega, hn, fun i hi0 hi => ?_⟩
  have := hmin i.toNat (by omega)
  rwa [Int.toNat_of_nonneg hi0] at this

/-- The two charge sets of row `X` (l.24): `3i ∉ S_Y` (a unit of `σ_Z`) and `3(k−i) ∉ S_Z`. -/
def chg (c : LiftCfg p) (k : ℤ) (Y : Fin 3) : Finset ℤ := (Icc 1 (k - 1)).filter (fun i => 3 * i ∉ c.S Y)

theorem row_split (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {k : ℤ} (hR : c.Row X k) :
    k - 1 ≤ ((c.chg k Y).card : ℤ) + (c.chg k Z).card := by
  classical
  have hcov : Icc 1 (k - 1) ⊆ c.chg k Y ∪ (c.chg k Z).image (fun i => k - i) := by
    intro i hi
    rw [mem_Icc] at hi
    by_cases hy : 3 * i ∈ c.S Y
    · apply mem_union_right
      refine mem_image.2 ⟨k - i, ?_, by ring⟩
      simp only [chg, mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun hz => ?_⟩
      exact avoid_any X Y Z hXY hXZ hYZ hR.mem hy hz
        (by rw [show c.q - 3 * k + 3 * i + 3 * (k - i) - c.q = 0 by ring]; simp)
    · exact mem_union_left _ (by simp only [chg, mem_filter, mem_Icc]; exact ⟨⟨hi.1, hi.2⟩, hy⟩)
  have := card_le_card hcov
  have h2 := card_union_le (c.chg k Y) ((c.chg k Z).image (fun i => k - i))
  have h3 : ((c.chg k Z).image (fun i => k - i)).card = (c.chg k Z).card :=
    card_image_of_injective _ (fun a b h => by omega)
  rw [Int.card_Icc] at this
  omega

/-- Charges of row `X` against partner `Y` are units of `σ_Z` at positions `3i` in `Y`-coordinates. -/
theorem chg_units (X Y : Fin 3) {k : ℤ} (hR : c.Row X k) (i : ℤ) (hi : i ∈ c.chg k Y) :
    0 ≤ 3 * i ∧ 3 * i ≤ c.q ∧ 3 * i ∉ c.S Y ∧ c.q - 3 * i ∉ c.S X := by
  simp only [chg, mem_filter, mem_Icc] at hi
  have := hR.le_q
  exact ⟨by omega, by omega, hi.2, hR.min i (by omega) (by omega)⟩

/-- **The tip bound** (THREERESIDUES (4), l.21–22) for `D_X = 3 u_X`. -/
theorem tip_bound (hN : c.Cut N) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    {k : ℤ} (hR : c.Row X k) (hD : c.D X = 3 * c.uu 3 X) :
    k ≠ c.uu 3 X ∧ c.uu 3 X + 1 - (c.Cm N 3 Y).card - (c.Cm N 3 Z).card ≤ k := by
  classical
  have h3 : (0 : ℤ) < 3 := by norm_num
  have hu := uu_le h3 hN X
  have hDX := c.D_eq X
  have hLX : c.L X ≤ c.L X := le_refl _
  -- the forbidden high sum `3(u − k)`
  have key : ∀ j, 0 ≤ j → j ≤ c.uu 3 X - k → j ∈ c.Cm N 3 Y ∨ c.uu 3 X - k - j ∈ c.Cm N 3 Z := by
    intro j hj0 hj1
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [Cm, mem_filter, mem_Icc, not_and, not_not] at h1 h2
    have hk := hR.one_le
    have m1 := h1 ⟨hj0, by omega⟩
    have m2 := h2 ⟨by omega, by omega⟩
    simp only [defic, mem_filter, mem_image] at m1 m2
    obtain ⟨⟨y, hy, hy'⟩, -⟩ := m1
    obtain ⟨⟨z, hz, hz'⟩, -⟩ := m2
    have hDXe : c.D X = c.L Y + c.L Z - p := by
      rcases two_cases X Y Z hXY hXZ hYZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hDX
      · rw [hDX]; ring
    exact avoid_any X Y Z hXY hXZ hYZ hR.mem hy hz ⟨1, by omega⟩
  constructor
  · intro he
    have := key 0 le_rfl (by omega)
    simp only [Cm, mem_filter] at this
    rcases this with h | h
    · exact h.2 (by simpa using zero_mem_defic hN Y)
    · rw [show c.uu 3 X - k - 0 = 0 by omega] at h; exact h.2 (by simpa using zero_mem_defic hN Z)
  · by_contra hlt
    push Not at hlt
    set t := c.uu 3 X - k
    have hcov : Icc 0 t ⊆ c.Cm N 3 Y ∪ (c.Cm N 3 Z).image (fun j => t - j) := by
      intro j hj
      rw [mem_Icc] at hj
      rcases key j hj.1 hj.2 with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_image.2 ⟨t - j, h, by ring⟩)
    have := card_le_card hcov
    have h2 := card_union_le (c.Cm N 3 Y) ((c.Cm N 3 Z).image (fun j => t - j))
    have h3' : ((c.Cm N 3 Z).image (fun j => t - j)).card = (c.Cm N 3 Z).card :=
      card_image_of_injective _ (fun a b h => by omega)
    rw [Int.card_Icc] at this
    omega

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeZero =====

/-!
# THREERESIDUES, all `D_X ≡ 0 (mod 3)` and `3 ∤ q` (l.14–32)

Setting: exact cut `N` with all deficits through `N` multiples of three, `F = ∅` (DENSEFOUR at three,
`dense_three`), `q > 0`, `D_X = 3u_X`. Two distinct sides `X, Y` are active (have rows `k_X, k_Y`).
* all three active: the charges of distinct rows never coincide (`3 ∤ q`), so `S ≥ Σ(k − 1) ≥ U − 2C`,
  and (3) gives `U + e ≤ 3`, impossible;
* `Z` inactive: the missing multiples of three on `X, Y` give extra units, `σ_X + σ_Y ≥ k_X + k_Y − 2`;
  by (1) `u_Z ≤ 1`, so `e ≥ 2`, and (3) gives `u_X + u_Y ≤ 2`, contradicting (1) at the largest side.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The budget (1) of THREERESIDUES: `B_Y + B_Z = u_Y + u_Z − u_X + 1 − a − e_X − o_X`. -/
theorem bform (hN : c.Cut N) (hdiv : c.DivCut N 3) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) :
    c.gg N Y + c.gg N Z + 2 * c.zz N 3 X + c.zz N 3 Y + c.zz N 3 Z + c.ee X + c.oo 3 X =
      c.uu 3 Y + c.uu 3 Z - c.uu 3 X + 1 - c.aa := by
  have b := budget (by norm_num : (0 : ℤ) < 3) hN hdiv X
  have h1 := sum3 (c.uu 3) X Y Z hXY hXZ hYZ
  have h2 := sum3 (c.zz N 3) X Y Z hXY hXZ hYZ
  rcases two_cases X Y Z hXY hXZ hYZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem zz_eq (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (i : Fin 3) :
    c.zz N 3 i = (c.Cm N 3 i).card + c.bb N 3 i := by
  unfold zz; rw [dense_three hN hdiv hS i]; simp

theorem bb_nonneg' (i : Fin 3) : 0 ≤ c.bb N 3 i := Int.natCast_nonneg _

/-- Charges of rows `X` and `Y` in `σ_Z` are distinct when `3 ∤ q` (l.28). -/
theorem sig_pair_nondiv (hq : 0 ≤ c.q) (h3q : ¬ (3 : ℤ) ∣ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y)
    (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {kX kY : ℤ} (hRX : c.Row X kX) (hRY : c.Row Y kY) :
    ((c.chg kX Y).card : ℤ) + (c.chg kY X).card ≤ c.sig Z := by
  classical
  set A := (c.chg kX Y).image (fun i => 3 * i)
  set B := (c.chg kY X).image (fun j => c.q - 3 * j)
  have hA : A.card = (c.chg kX Y).card := card_image_of_injective _ (fun a b h => by omega)
  have hB : B.card = (c.chg kY X).card := card_image_of_injective _ (fun a b h => by omega)
  have hd : Disjoint A B := by
    rw [disjoint_left]; intro t ht ht'
    simp only [A, B, mem_image] at ht ht'
    obtain ⟨i, -, rfl⟩ := ht; obtain ⟨j, -, hj⟩ := ht'
    exact h3q ⟨i + j, by omega⟩
  have := slack_ge hq X Y Z hXY hXZ hYZ (A ∪ B) (by
    intro t ht
    rcases mem_union.1 ht with h | h
    · simp only [A, mem_image] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact chg_units X Y hRX i hi
    · simp only [B, mem_image] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨a1, a2, a3, a4⟩ := chg_units Y X hRY j hj
      refine ⟨by omega, by omega, a4, by rw [show c.q - (c.q - 3 * j) = 3 * j by ring]; exact a3⟩)
  rw [card_union_of_disjoint hd, hA, hB] at this
  exact_mod_cast this

/-- Missing multiples of three through `q` on side `X`. -/
def mis (c : LiftCfg p) (X : Fin 3) : Finset ℤ := (Icc 0 (c.q / 3)).filter (fun j => 3 * j ∉ c.S X)

theorem chg_sub_mis (Y : Fin 3) {k : ℤ} (X : Fin 3) (hR : c.Row X k) : c.chg k Y ⊆ c.mis Y := by
  intro i hi
  simp only [chg, mis, mem_filter, mem_Icc] at hi ⊢
  have := hR.le_q
  exact ⟨⟨by omega, by omega⟩, hi.2⟩

/-- Extra units against an inactive side `Z` (l.30): `σ_Y ≥ a_X + |chg_X Z|`. -/
theorem sig_inactive (hq : 0 ≤ c.q) (h3q : ¬ (3 : ℤ) ∣ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y)
    (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {kX : ℤ} (hRX : c.Row X kX)
    (hZ : ∀ x ∈ c.S Z, x ≤ c.q → ¬ (3 : ℤ) ∣ c.q - x) :
    ((c.mis X).card : ℤ) + (c.chg kX Z).card ≤ c.sig Y := by
  classical
  set A := (c.mis X).image (fun j => 3 * j)
  set B := (c.chg kX Z).image (fun i => c.q - 3 * i)
  have hA : A.card = (c.mis X).card := card_image_of_injective _ (fun a b h => by omega)
  have hB : B.card = (c.chg kX Z).card := card_image_of_injective _ (fun a b h => by omega)
  have hd : Disjoint A B := by
    rw [disjoint_left]; intro t ht ht'
    simp only [A, B, mem_image] at ht ht'
    obtain ⟨i, -, rfl⟩ := ht; obtain ⟨j, -, hj⟩ := ht'
    exact h3q ⟨i + j, by omega⟩
  have := slack_ge hq Z X Y hXZ.symm hYZ.symm hXY (A ∪ B) (by
    intro t ht
    rcases mem_union.1 ht with h | h
    · simp only [A, mis, mem_image, mem_filter, mem_Icc] at h
      obtain ⟨j, ⟨⟨hj0, hj1⟩, hj⟩, rfl⟩ := h
      have : 3 * (c.q / 3) ≤ c.q := Int.mul_ediv_self_le (by norm_num)
      refine ⟨by omega, by omega, hj, fun hz => hZ _ hz (by omega) ⟨j, by ring⟩⟩
    · simp only [B, mem_image] at h
      obtain ⟨i, hi, rfl⟩ := h
      obtain ⟨a1, a2, a3, a4⟩ := chg_units X Z hRX i hi
      refine ⟨by omega, by omega, a4, by rw [show c.q - (c.q - 3 * i) = 3 * i by ring]; exact a3⟩)
  rw [card_union_of_disjoint hd, hA, hB] at this
  exact_mod_cast this


theorem D_three (hq : 0 < c.q) (ho : ∀ i, c.oo 3 i = 0) (i : Fin 3) : c.D i = 3 * c.uu 3 i := by
  have h := Int.mul_ediv_add_emod (c.D i + c.aa) 3
  have ha : c.aa = 0 := by unfold aa; omega
  have := ho i; unfold oo at this; unfold uu; rw [ha] at h ⊢; omega

/-- The largest side has `u ≥ 2`; every side of maximal size too (LASTHOLE, as in `SizeHyp`). -/
theorem max_facts (hS : c.SizeHyp 3) : ∃ i, (∀ j, c.sz j ≤ c.sz i) ∧
    ∀ W, c.sz W < c.sz i ∨ 2 ≤ c.uu 3 W := by
  obtain ⟨i, hi⟩ := exists_max c
  refine ⟨i, hi, fun W => ?_⟩
  rcases lt_or_eq_of_le (hi W) with h | h
  · exact Or.inl h
  · exact Or.inr (hS.lasthole W (fun j => (hi j).trans (le_of_eq h.symm)))

/-- **THREERESIDUES l.28**: with `3 ∤ q`, all three sides cannot be active. -/
theorem three_zero_all (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (h3q : ¬ (3 : ℤ) ∣ c.q) (ho : ∀ i, c.oo 3 i = 0) {k0 k1 k2 : ℤ} (hR0 : c.Row 0 k0)
    (hR1 : c.Row 1 k1) (hR2 : c.Row 2 k2) : False := by
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have s0 := sig_pair_nondiv hq.le h3q 1 2 0 d12 d01.symm d02.symm hR1 hR2
  have s1 := sig_pair_nondiv hq.le h3q 2 0 1 d02.symm d12.symm d01 hR2 hR0
  have s2 := sig_pair_nondiv hq.le h3q 0 1 2 d01 d02 d12 hR0 hR1
  have r0 := row_split 0 1 2 d01 d02 d12 hR0
  have r1 := row_split 1 2 0 d12 d01.symm d02.symm hR1
  have r2 := row_split 2 0 1 d02.symm d12.symm d01 hR2
  have t0 := (tip_bound hN 0 1 2 d01 d02 d12 hR0 (D_three hq ho 0)).2
  have t1 := (tip_bound hN 1 2 0 d12 d01.symm d02.symm hR1 (D_three hq ho 1)).2
  have t2 := (tip_bound hN 2 0 1 d02.symm d12.symm d01 hR2 (D_three hq ho 2)).2
  have T := budget_sum (by norm_num : (0 : ℤ) < 3) hN hdiv
  have ha : c.aa = 0 := by unfold aa; omega
  have z0 := zz_eq hN hdiv hS 0; have z1 := zz_eq hN hdiv hS 1; have z2 := zz_eq hN hdiv hS 2
  have b0 := bb_nonneg' (c := c) (N := N) 0; have b1 := bb_nonneg' (c := c) (N := N) 1
  have b2 := bb_nonneg' (c := c) (N := N) 2
  have dd0 := dd_nonneg hN 0; have dd1 := dd_nonneg hN 1; have dd2 := dd_nonneg hN 2
  have hU := U_plus_E (by norm_num : (0 : ℤ) < 3) hN hS
  have o0 := ho 0; have o1 := ho 1; have o2 := ho 2
  unfold gg at T
  omega

/-- **THREERESIDUES l.30–32**: with `3 ∤ q`, two active sides `X, Y` and an inactive `Z` are
impossible. -/
theorem three_zero_two (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (h3q : ¬ (3 : ℤ) ∣ c.q) (ho : ∀ i, c.oo 3 i = 0) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {kX kY : ℤ} (hRX : c.Row X kX) (hRY : c.Row Y kY)
    (hZ : ∀ x ∈ c.S Z, x ≤ c.q → ¬ (3 : ℤ) ∣ c.q - x) : False := by
  have sY := sig_inactive hq.le h3q X Y Z hXY hXZ hYZ hRX hZ
  have sX := sig_inactive hq.le h3q Y X Z hXY.symm hYZ hXZ hRY hZ
  have mX := card_le_card (chg_sub_mis X Y hRY)
  have mY := card_le_card (chg_sub_mis Y X hRX)
  have rX := row_split X Y Z hXY hXZ hYZ hRX
  have rY := row_split Y X Z hXY.symm hYZ hXZ hRY
  have tX := (tip_bound hN X Y Z hXY hXZ hYZ hRX (D_three hq ho X)).2
  have tY := (tip_bound hN Y X Z hXY.symm hYZ hXZ hRY (D_three hq ho Y)).2
  have BZ := bform hN hdiv Z X Y hXZ.symm hYZ.symm hXY
  have BX := bform hN hdiv X Y Z hXY hXZ hYZ
  have BY := bform hN hdiv Y X Z hXY.symm hYZ hXZ
  have T := budget_sum (by norm_num : (0 : ℤ) < 3) hN hdiv
  rw [← sum3 (c.uu 3) X Y Z hXY hXZ hYZ, ← sum3 (c.zz N 3) X Y Z hXY hXZ hYZ,
    ← sum3 (c.gg N) X Y Z hXY hXZ hYZ, ← sum3 c.ee X Y Z hXY hXZ hYZ,
    ← sum3 (c.oo 3) X Y Z hXY hXZ hYZ] at T
  have ha : c.aa = 0 := by unfold aa; omega
  have zX := zz_eq hN hdiv hS X; have zY := zz_eq hN hdiv hS Y; have zZ := zz_eq hN hdiv hS Z
  have bX := bb_nonneg' (c := c) (N := N) X; have bY := bb_nonneg' (c := c) (N := N) Y
  have bZ := bb_nonneg' (c := c) (N := N) Z
  have dX := dd_nonneg hN X; have dY := dd_nonneg hN Y; have dZ := dd_nonneg hN Z
  have sZ := sig_nonneg (c := c) Z
  have oX := ho X; have oY := ho Y; have oZ := ho Z
  have eX := hS.e_nonneg X; have eY := hS.e_nonneg Y; have eZ := hS.e_nonneg Z
  have hev : Even (c.ee X + c.ee Y + c.ee Z) := by rw [sum3 c.ee X Y Z hXY hXZ hYZ]; exact hS.e_even
  obtain ⟨m, hm⟩ := hev
  obtain ⟨i, hi, hl⟩ := max_facts hS
  have lX := hl X; have lY := hl Y; have lZ := hl Z
  have hiX := hi X; have hiY := hi Y; have hiZ := hi Z
  have hi3 : c.sz i = c.sz X ∨ c.sz i = c.sz Y ∨ c.sz i = c.sz Z := by
    have : i = X ∨ i = Y ∨ i = Z := by
      fin_cases i <;> fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp at hXY hXZ hYZ ⊢
    rcases this with rfl | rfl | rfl <;> simp
  have u0 := hN.uu_nonneg (by norm_num : (0 : ℤ) < 3) X
  have u1 := hN.uu_nonneg (by norm_num : (0 : ℤ) < 3) Y
  have u2 := hN.uu_nonneg (by norm_num : (0 : ℤ) < 3) Z
  unfold gg at T BX BY BZ
  unfold ee at eX eY eZ hm BX BY BZ T
  omega

end LiftCfg

end BridgePlan.HalfA
