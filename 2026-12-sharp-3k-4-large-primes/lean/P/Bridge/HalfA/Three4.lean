import P.Bridge.HalfA.Three

-- ===== ThreeResBasic =====

/-!
# THREERESIDUES with residues `o_X = D_X mod 3` (l.59–63): offset rows and the tip bound

For `q > 0` (`a = 0`), `D_X = 3u_X + o_X`. An outlier of `X` is a low point `x ≤ q` with
`x ≡ q − o_X (mod 3)`; its reflection `q − x` has residue `o_X`. `RowO X o k`: `w = 3k + o` is the first
position of residue `o` absent from `J_X = [0, q] \ (q − S_X)`. The tip bound (4) holds as before:
`k ≠ u_X`, `k ≥ u_X + 1 − c_Y − c_Z`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

structure RowO (c : LiftCfg p) (X : Fin 3) (o k : ℤ) : Prop where
  nonneg : 0 ≤ k
  le_q : 3 * k + o ≤ c.q
  mem : c.q - (3 * k + o) ∈ c.S X
  min : ∀ i, 0 ≤ i → i < k → c.q - (3 * i + o) ∉ c.S X

theorem exists_rowO (X : Fin 3) (o : ℤ) (ho : 0 ≤ o) (ho3 : o < 3) (x : ℤ) (hx : x ∈ c.S X) (hxq : x ≤ c.q)
    (h3 : (3 : ℤ) ∣ c.q - o - x) : ∃ k, c.RowO X o k := by
  classical
  obtain ⟨d, hd⟩ := h3
  have hx0 := (c.sub X x hx).1
  have hex : ∃ n : ℕ, c.q - (3 * (n : ℤ) + o) ∈ c.S X :=
    ⟨d.toNat, by rw [Int.toNat_of_nonneg (by omega), show c.q - (3 * d + o) = x by omega]; exact hx⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, c.q - (3 * (n : ℤ) + o) ∈ c.S X ∧
      ∀ i : ℕ, i < n → c.q - (3 * (i : ℤ) + o) ∉ c.S X :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hle := (c.sub X _ hn).1
  refine ⟨n, by positivity, by omega, hn, fun i hi0 hi => ?_⟩
  have := hmin i.toNat (by omega)
  rwa [Int.toNat_of_nonneg hi0] at this

/-- **The tip bound** (4) with residues (l.63). -/
theorem tip_boundO (hN : c.Cut N) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    {o k : ℤ} (hR : c.RowO X o k) (hD : c.D X = 3 * c.uu 3 X + o) :
    k ≠ c.uu 3 X ∧ c.uu 3 X + 1 - (c.Cm N 3 Y).card - (c.Cm N 3 Z).card ≤ k := by
  classical
  have h3 : (0 : ℤ) < 3 := by norm_num
  have hu := uu_le h3 hN X
  have hDX := c.D_eq X
  have key : ∀ j, 0 ≤ j → j ≤ c.uu 3 X - k → j ∈ c.Cm N 3 Y ∨ c.uu 3 X - k - j ∈ c.Cm N 3 Z := by
    intro j hj0 hj1
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    simp only [Cm, mem_filter, mem_Icc, not_and, not_not] at h1 h2
    have hk := hR.nonneg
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

theorem D_res (hq : 0 < c.q) (i : Fin 3) : c.D i = 3 * c.uu 3 i + c.oo 3 i := by
  have h := Int.mul_ediv_add_emod (c.D i + c.aa) 3
  have ha : c.aa = 0 := by unfold aa; omega
  unfold uu oo; rw [ha] at h ⊢; omega

theorem oo_lt (i : Fin 3) : c.oo 3 i < 3 := Int.emod_lt_of_pos _ (by norm_num)

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeResLists =====

/-!
# Unit lists against an inactive side (THREERESIDUES l.120)

`X, Y` active with rows `w_X = 3k_X + o_X`, `w_Y = 3k_Y + o_Y`, `Z` inactive. For `0 ≤ i < k_X` either
`o_X + 3i ∉ S_Z` (`lA`: a unit of `σ_Y` at that position) or `o_X + 3i ∈ S_Z` (`lB`), and then
`3(k_X − i) ∉ S_Y`, a unit of `σ_X` at position `q − 3(k_X − i)` (all in `Z`-coordinates).
`UU kX oX kY oY` collects the units of `σ_Y`: `|UU| ≤ σ_Y`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

def lA (c : LiftCfg p) (k o : ℤ) (Z : Fin 3) : Finset ℤ := (Icc 0 (k - 1)).filter (fun i => o + 3 * i ∉ c.S Z)
def lB (c : LiftCfg p) (k o : ℤ) (Z : Fin 3) : Finset ℤ := (Icc 0 (k - 1)).filter (fun i => o + 3 * i ∈ c.S Z)
def UU (c : LiftCfg p) (kX oX kY oY : ℤ) (Z : Fin 3) : Finset ℤ :=
  (c.lA kX oX Z).image (fun i => oX + 3 * i) ∪ (c.lB kY oY Z).image (fun i => c.q - 3 * (kY - i))

theorem lA_lB (k o : ℤ) (Z : Fin 3) (hk : 0 ≤ k) : ((c.lA k o Z).card : ℤ) + (c.lB k o Z).card = k := by
  classical
  have := card_filter_add_card_filter_not (s := Icc 0 (k - 1)) (fun i => o + 3 * i ∈ c.S Z)
  rw [Int.card_Icc] at this
  unfold lA lB; omega

/-- Z inactive: no low point `x ≤ q` with `3 ∣ q − x` (for `o_Z = 0`). -/
def Inact (c : LiftCfg p) (Z : Fin 3) : Prop := ∀ x ∈ c.S Z, x ≤ c.q → ¬ (3 : ℤ) ∣ c.q - x

theorem UU_units (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {oX kX oY kY : ℤ}
    (hoX : 0 ≤ oX) (hoY : 0 ≤ oY) (hRX : c.RowO X oX kX) (hRY : c.RowO Y oY kY) (hZ : c.Inact Z) (t : ℤ)
    (ht : t ∈ c.UU kX oX kY oY Z) : 0 ≤ t ∧ t ≤ c.q ∧ t ∉ c.S Z ∧ c.q - t ∉ c.S X := by
  rcases mem_union.1 ht with h | h
  · simp only [lA, mem_image, mem_filter, mem_Icc] at h
    obtain ⟨i, ⟨⟨hi0, hi1⟩, hz⟩, rfl⟩ := h
    have := hRX.le_q
    have hm := hRX.min i hi0 (by omega)
    rw [show 3 * i + oX = oX + 3 * i by ring] at hm
    exact ⟨by omega, by omega, hz, hm⟩
  · simp only [lB, mem_image, mem_filter, mem_Icc] at h
    obtain ⟨i, ⟨⟨hi0, hi1⟩, hz⟩, rfl⟩ := h
    have hle := hRY.le_q
    have hy0 := (c.sub Y _ hRY.mem).1
    refine ⟨by omega, by omega, fun hz' => hZ _ hz' (by omega) ⟨kY - i, by ring⟩, ?_⟩
    rw [show c.q - (c.q - 3 * (kY - i)) = 3 * (kY - i) by ring]
    intro hx
    exact avoid_any X Y Z hXY hXZ hYZ hx hRY.mem hz ⟨0, by ring⟩

theorem sig_UU (hq : 0 ≤ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    {oX kX oY kY : ℤ} (hoX : 0 ≤ oX) (hoY : 0 ≤ oY) (hRX : c.RowO X oX kX) (hRY : c.RowO Y oY kY) (hZ : c.Inact Z) :
    ((c.UU kX oX kY oY Z).card : ℤ) ≤ c.sig Y :=
  slack_ge hq X Z Y hXZ hXY hYZ.symm _ (UU_units X Y Z hXY hXZ hYZ hoX hoY hRX hRY hZ)

/-- `|UU| = |lA_X| + |lB_Y| − overlap`, and the overlap is empty unless `o_X ≡ q (mod 3)`. -/
theorem UU_card (kX oX kY oY : ℤ) (Z : Fin 3) :
    ((c.UU kX oX kY oY Z).card : ℤ) = (c.lA kX oX Z).card + (c.lB kY oY Z).card -
      (((c.lA kX oX Z).image (fun i => oX + 3 * i)) ∩
        ((c.lB kY oY Z).image (fun i => c.q - 3 * (kY - i)))).card := by
  have h := card_union_add_card_inter ((c.lA kX oX Z).image (fun i => oX + 3 * i))
    ((c.lB kY oY Z).image (fun i => c.q - 3 * (kY - i)))
  rw [card_image_of_injective _ (fun a b h => by omega),
    card_image_of_injective _ (fun a b h => by omega)] at h
  unfold UU; omega

theorem UU_inter_empty (kX oX kY oY : ℤ) (Z : Fin 3) (hr : ¬ (3 : ℤ) ∣ c.q - oX) :
    ((c.lA kX oX Z).image (fun i => oX + 3 * i)) ∩
      ((c.lB kY oY Z).image (fun i => c.q - 3 * (kY - i))) = ∅ := by
  ext t
  simp only [mem_inter, mem_image, notMem_empty, iff_false, not_and]
  rintro ⟨i, -, rfl⟩ ⟨j, -, hj⟩
  exact hr ⟨i + kY - j, by omega⟩

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeResInactZero =====

/-!
# Two active rows against an inactive `Z` with `o_Z = 0` (THREERESIDUES l.118–135): the unit counts

With `o_X ≡ q (mod 3)`: `lB_X = ∅` (`o_X + 3i ∈ S_Z` would be an outlier of `Z`), the overlap of the
`σ_Y` lists is at most `(k_X + k_Y − Δ)₊` (`Δ = ⌊q/3⌋`); for `o_Y = 0` there are `(k_X + k_Y − Δ − 1)₊`
further units in `σ_Z` (`extra_zero`); for `o_Y = 3 − r` the positions `z = o_Y + 3i`, `i ∈ I`, give a
unit of `σ_Z` or lie in `lA_Y` (`extra_b`).
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem lB_empty (X Z : Fin 3) {oX kX : ℤ} (hRX : c.RowO X oX kX) (hZ : c.Inact Z)
    (h3 : (3 : ℤ) ∣ c.q - oX) : c.lB kX oX Z = ∅ := by
  ext i
  simp only [lB, mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
  intro hi0 hz
  have := hRX.le_q
  obtain ⟨d, hd⟩ := h3
  exact hZ _ hz (by omega) ⟨d - i, by omega⟩

theorem ov_bound {oX kX kY oY : ℤ} (Z : Fin 3) (ho0 : 0 ≤ oX) (ho3 : oX < 3) (h3 : (3 : ℤ) ∣ c.q - oX) :
    ((((c.lA kX oX Z).image (fun i => oX + 3 * i)) ∩
        ((c.lB kY oY Z).image (fun j => c.q - 3 * (kY - j)))).card : ℤ) ≤ max 0 (kX + kY - c.q / 3) := by
  classical
  obtain ⟨d, hd⟩ := h3
  have hqd : c.q / 3 = d := by omega
  have hsub : ((c.lA kX oX Z).image (fun i => oX + 3 * i)) ∩
      ((c.lB kY oY Z).image (fun j => c.q - 3 * (kY - j))) ⊆
      (Icc (d - kY) (kX - 1)).image (fun i => oX + 3 * i) := by
    intro t ht
    simp only [lA, lB, mem_inter, mem_image, mem_filter, mem_Icc] at ht
    obtain ⟨⟨i, ⟨⟨hi0, hi1⟩, -⟩, rfl⟩, ⟨j, ⟨⟨hj0, hj1⟩, -⟩, hj⟩⟩ := ht
    exact mem_image.2 ⟨i, mem_Icc.2 ⟨by omega, hi1⟩, rfl⟩
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := Icc (d - kY) (kX - 1)) (f := fun i => oX + 3 * i)
  rw [Int.card_Icc] at h2
  rw [hqd]
  have : ((((c.lA kX oX Z).image (fun i => oX + 3 * i)) ∩
        ((c.lB kY oY Z).image (fun j => c.q - 3 * (kY - j)))).card : ℤ) ≤ ((kX - 1 + 1 - (d - kY)).toNat : ℤ) := by
    exact_mod_cast h1.trans h2
  rcases le_total 0 (kX + kY - d) with h | h
  · rw [max_eq_right h]; rw [Int.toNat_of_nonneg (by omega)] at this; omega
  · rw [max_eq_left h]; rw [Int.toNat_of_nonpos (by omega)] at this; simpa using this

theorem extra_zero (hq : 0 ≤ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    {oX kX kY : ℤ} (hRX : c.RowO X oX kX) (hRY : c.RowO Y 0 kY) (ho0 : 0 ≤ oX) (ho3 : oX < 3)
    (h3 : (3 : ℤ) ∣ c.q - oX) : max 0 (kX + kY - c.q / 3 - 1) ≤ c.sig Z := by
  classical
  obtain ⟨d, hd⟩ := h3
  have hqd : c.q / 3 = d := by omega
  rw [hqd]
  have hkX := hRX.le_q; have hkY := hRY.le_q; have hk0 := hRX.nonneg
  have hT := slack_ge hq X Y Z hXY hXZ hYZ ((Icc (d - kX + 1) (kY - 1)).image (fun j => c.q - 3 * j)) (by
    intro t ht
    simp only [mem_image, mem_Icc] at ht
    obtain ⟨j, ⟨hj0, hj1⟩, rfl⟩ := ht
    have m1 := hRY.min j (by omega) (by omega)
    have m2 := hRX.min (d - j) (by omega) (by omega)
    refine ⟨by omega, by omega, by simpa using m1, ?_⟩
    rw [show c.q - (c.q - 3 * j) = c.q - (3 * (d - j) + oX) by omega]; exact m2)
  rw [card_image_of_injective _ (fun a b h => by omega), Int.card_Icc] at hT
  rcases le_total 0 (kX + kY - d - 1) with h | h
  · rw [max_eq_right h]; rw [Int.toNat_of_nonneg (by omega)] at hT; omega
  · rw [max_eq_left h]; exact sig_nonneg Z

/-- The extra units for `o_Y = 3 − r` (l.133). `I = [H − k_Y + 1, t − 1] ∩ [0, ∞)`, `H = (q − 2o_Y)/3`. -/
theorem extra_b (hq : 0 ≤ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    {oY kY H lo hi : ℤ} (hRY : c.RowO Y oY kY) (hoY : 0 ≤ oY) (hoY3 : oY < 3) (hH : c.q = 3 * H + 2 * oY)
    (hlo : H - kY + 1 ≤ lo) (hhi : hi ≤ kY - 1) :
    ((Icc lo hi).card : ℤ) ≤ c.sig Z + ((c.lA kY oY Z).filter (fun i => i ≤ hi)).card := by
  classical
  have hkY := hRY.le_q
  have hP := card_filter_add_card_filter_not (s := Icc lo hi) (fun i => c.q - (oY + 3 * i) ∈ c.S X)
  have h1 : ((Icc lo hi).filter (fun i => c.q - (oY + 3 * i) ∈ c.S X)) ⊆
      (c.lA kY oY Z).filter (fun i => i ≤ hi) := by
    intro i hi'
    simp only [mem_filter, mem_Icc, lA] at hi' ⊢
    refine ⟨⟨⟨by omega, by omega⟩, fun hz => ?_⟩, hi'.1.2⟩
    exact avoid_any X Y Z hXY hXZ hYZ hi'.2 (c.zero_mem Y) hz ⟨0, by ring⟩
  have h2 := slack_ge hq X Y Z hXY hXZ hYZ
    (((Icc lo hi).filter (fun i => ¬ c.q - (oY + 3 * i) ∈ c.S X)).image (fun i => oY + 3 * i)) (by
    intro t ht
    simp only [mem_image, mem_filter, mem_Icc] at ht
    obtain ⟨i, ⟨⟨hi0, hi1⟩, hx⟩, rfl⟩ := ht
    have m := hRY.min (H - i) (by omega) (by omega)
    rw [show c.q - (3 * (H - i) + oY) = oY + 3 * i by omega] at m
    exact ⟨by omega, by omega, m, hx⟩)
  rw [card_image_of_injective _ (fun a b h => by omega)] at h2
  have := card_le_card h1
  omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- Charges of row `Y` with index `j ≥ t = k_X + k_Y − Δ` do not meet the `lA_X` units (l.129, 133). -/
theorem UU_ge {oX kX kY oY : ℤ} (Z : Fin 3) (ho0 : 0 ≤ oX) (ho3 : oX < 3) (h3 : (3 : ℤ) ∣ c.q - oX) :
    ((c.lA kX oX Z).card : ℤ) + ((c.lB kY oY Z).filter (fun j => kX + kY - c.q / 3 ≤ j)).card ≤
      (c.UU kX oX kY oY Z).card := by
  classical
  obtain ⟨d, hd⟩ := h3
  have hqd : c.q / 3 = d := by omega
  rw [hqd]
  have hsub : (c.lA kX oX Z).image (fun i => oX + 3 * i) ∪
      ((c.lB kY oY Z).filter (fun j => kX + kY - d ≤ j)).image (fun j => c.q - 3 * (kY - j)) ⊆
      c.UU kX oX kY oY Z := by
    intro t ht
    unfold UU
    rcases mem_union.1 ht with h | h
    · exact mem_union_left _ h
    · simp only [mem_image, mem_filter] at h
      obtain ⟨j, ⟨hj, -⟩, rfl⟩ := h
      exact mem_union_right _ (mem_image.2 ⟨j, hj, rfl⟩)
  have hd' : Disjoint ((c.lA kX oX Z).image (fun i => oX + 3 * i))
      (((c.lB kY oY Z).filter (fun j => kX + kY - d ≤ j)).image (fun j => c.q - 3 * (kY - j))) := by
    rw [disjoint_left]; intro t ht ht'
    simp only [lA, mem_image, mem_filter, mem_Icc] at ht ht'
    obtain ⟨i, ⟨⟨hi0, hi1⟩, -⟩, rfl⟩ := ht
    obtain ⟨j, ⟨-, hj⟩, hj'⟩ := ht'
    omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hd', card_image_of_injective _ (fun a b h => by omega),
    card_image_of_injective _ (fun a b h => by omega)] at this
  exact_mod_cast this

/-- Splitting row `Y` at index `t`: `|lA ∩ (t,..)| + |lB ∩ [t,..)| ≤ (k − t)₊`-ish. -/
theorem split_at (k o t : ℤ) (Z : Fin 3) (ht : 0 ≤ t) :
    (((c.lA k o Z).filter (fun j => ¬ j ≤ t - 1)).card : ℤ) + ((c.lB k o Z).filter (fun j => t ≤ j)).card
      ≤ max 0 (k - t) := by
  classical
  have hsub : (c.lA k o Z).filter (fun j => ¬ j ≤ t - 1) ∪ (c.lB k o Z).filter (fun j => t ≤ j) ⊆
      Icc t (k - 1) := by
    intro j hj
    simp only [lA, lB, mem_union, mem_filter, mem_Icc] at hj ⊢
    omega
  have hd : Disjoint ((c.lA k o Z).filter (fun j => ¬ j ≤ t - 1)) ((c.lB k o Z).filter (fun j => t ≤ j)) := by
    rw [disjoint_left]; intro j h1 h2
    simp only [lA, lB, mem_filter] at h1 h2
    exact h1.1.2 h2.1.2
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, Int.card_Icc] at this
  have : ((((c.lA k o Z).filter (fun j => ¬ j ≤ t - 1)).card + ((c.lB k o Z).filter (fun j => t ≤ j)).card : ℕ) : ℤ)
      ≤ ((k - 1 + 1 - t).toNat : ℤ) := by exact_mod_cast this
  push_cast at this
  rcases le_total 0 (k - t) with h | h
  · rw [max_eq_right h]; rw [Int.toNat_of_nonneg (by omega)] at this; omega
  · rw [max_eq_left h]; rw [Int.toNat_of_nonpos (by omega)] at this; omega

theorem lA_split (k o t : ℤ) (Z : Fin 3) :
    ((c.lA k o Z).card : ℤ) = ((c.lA k o Z).filter (fun j => j ≤ t - 1)).card +
      ((c.lA k o Z).filter (fun j => ¬ j ≤ t - 1)).card := by
  have := card_filter_add_card_filter_not (s := c.lA k o Z) (fun j => j ≤ t - 1)
  omega

theorem lB_split (k o t : ℤ) (Z : Fin 3) :
    ((c.lB k o Z).card : ℤ) = ((c.lB k o Z).filter (fun j => t ≤ j)).card +
      ((c.lB k o Z).filter (fun j => ¬ t ≤ j)).card := by
  have := card_filter_add_card_filter_not (s := c.lB k o Z) (fun j => t ≤ j)
  omega

theorem lB_low (k o t : ℤ) (Z : Fin 3) (ht : 0 ≤ t) :
    (((c.lB k o Z).filter (fun j => ¬ t ≤ j)).card : ℤ) ≤ t := by
  classical
  have hsub : (c.lB k o Z).filter (fun j => ¬ t ≤ j) ⊆ Icc 0 (t - 1) := by
    intro j hj; simp only [lB, mem_filter, mem_Icc] at hj ⊢; omega
  have := card_le_card hsub
  rw [Int.card_Icc] at this
  have : (((c.lB k o Z).filter (fun j => ¬ t ≤ j)).card : ℤ) ≤ ((t - 1 + 1 - 0).toNat : ℤ) := by
    exact_mod_cast this
  rw [Int.toNat_of_nonneg (by omega)] at this; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeResInactZeroEnd =====

namespace BridgePlan.HalfA
theorem inz_b2i (uX uY uZ kX kY cX cY cZ sX sY sZ eX eY eZ oX D : ℤ)
    (hc : 0 ≤ cX ∧ 0 ≤ cY ∧ 0 ≤ cZ) (he : 0 ≤ eX ∧ 0 ≤ eY ∧ 0 ≤ eZ) (hu : 0 ≤ uZ)
    (UB : sX + sY + cX + cY + 2 * cZ + eZ ≤ uX + uY - uZ + 1)
    (T : 2 * (sX + sY + sZ) + 4 * (cX + cY + cZ) + (eX + eY + eZ) + oX ≤ uX + uY + uZ + 3)
    (tX : uX + 1 - cY - cZ ≤ kX) (tY : uY + 1 - cX - cZ ≤ kY)
    (hmax : 1 ≤ eX + eY + eZ ∨ (2 ≤ uX ∧ 2 ≤ uY ∧ 2 ≤ uZ)) (hev : (eX + eY + eZ) % 2 = 0)
    (ho : 1 ≤ oX) (kXD : kX ≤ D) (kYD : kY ≤ D)
    (G : kX + kY - max 0 (kX + kY - D) ≤ sX + sY) (hZ : max 0 (kX + kY - D - 1) ≤ sZ) : False := by
  rcases le_total 0 (kX + kY - D) with h | h <;>
  rcases le_total 0 (kX + kY - D - 1) with h' | h' <;>
  simp only [max_eq_left, max_eq_right, h, h'] at G hZ <;> omega

theorem inz_b2ii (uX uY uZ kX kY cX cY cZ sX sY sZ eX eY eZ oX oY D H t A0 BL I : ℤ)
    (hc : 0 ≤ cX ∧ 0 ≤ cY ∧ 0 ≤ cZ) (he : 0 ≤ eX ∧ 0 ≤ eY ∧ 0 ≤ eZ) (hu : 0 ≤ uZ)
    (UB : sX + sY + cX + cY + 2 * cZ + eZ ≤ uX + uY - uZ + 1)
    (T : 2 * (sX + sY + sZ) + 4 * (cX + cY + cZ) + (eX + eY + eZ) + oX + oY ≤ uX + uY + uZ + 3)
    (tX : uX + 1 - cY - cZ ≤ kX) (tY : uY + 1 - cX - cZ ≤ kY)
    (ho : oX + oY = 3) (hq : 3 * D + oX = 3 * H + 2 * oY) (ho1 : 1 ≤ oX) (ho2 : oX ≤ 2)
    (kXD : kX ≤ D) (kYH : kY ≤ H) (ht : t = kX + kY - D)
    (G0 : kX + kY - max 0 t ≤ sX + sY)
    (G1 : kX + kY - BL ≤ sX + sY) (hlow : A0 + BL ≤ t)
    (hI : t - max 0 (H - kY + 1) ≤ I) (hIs : I ≤ sZ + A0) (hsZ : 0 ≤ sZ) : False := by
  rcases le_total 0 t with h | h <;>
  rcases le_total 0 (H - kY + 1) with h' | h' <;>
  simp only [max_eq_left, max_eq_right, h, h'] at G0 hI <;> omega

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem low_split (k o t : ℤ) (Z : Fin 3) (ht : 0 ≤ t) :
    (((c.lA k o Z).filter (fun j => j ≤ t - 1)).card : ℤ) + ((c.lB k o Z).filter (fun j => ¬ t ≤ j)).card ≤ t := by
  classical
  have hsub : (c.lA k o Z).filter (fun j => j ≤ t - 1) ∪ (c.lB k o Z).filter (fun j => ¬ t ≤ j) ⊆
      Icc 0 (t - 1) := by
    intro j hj
    simp only [lA, lB, mem_union, mem_filter, mem_Icc] at hj ⊢
    omega
  have hd : Disjoint ((c.lA k o Z).filter (fun j => j ≤ t - 1)) ((c.lB k o Z).filter (fun j => ¬ t ≤ j)) := by
    rw [disjoint_left]; intro j h1 h2
    simp only [lA, lB, mem_filter] at h1 h2
    exact h1.1.2 h2.1.2
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, Int.card_Icc] at this
  have : ((((c.lA k o Z).filter (fun j => j ≤ t - 1)).card + ((c.lB k o Z).filter (fun j => ¬ t ≤ j)).card : ℕ) : ℤ)
      ≤ ((t - 1 + 1 - 0).toNat : ℤ) := by exact_mod_cast this
  push_cast at this
  rw [Int.toNat_of_nonneg (by omega)] at this; omega

/-- (1) for the inactive side: `σ_X + σ_Y + c_X + c_Y + 2c_Z + e_Z ≤ u_X + u_Y − u_Z + 1`. -/
theorem ub_inact (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hoZ : c.oo 3 Z = 0) :
    c.sig X + c.sig Y + (c.Cm N 3 X).card + (c.Cm N 3 Y).card + 2 * (c.Cm N 3 Z).card + c.ee Z ≤
      c.uu 3 X + c.uu 3 Y - c.uu 3 Z + 1 := by
  have B := bform hN hdiv Z X Y hXZ.symm hYZ.symm hXY
  have ha : c.aa = 0 := by unfold aa; omega
  have z0 := zz_eq hN hdiv hS X; have z1 := zz_eq hN hdiv hS Y; have z2 := zz_eq hN hdiv hS Z
  have b0 := bb_nonneg' (c := c) (N := N) X; have b1 := bb_nonneg' (c := c) (N := N) Y
  have b2 := bb_nonneg' (c := c) (N := N) Z
  have d0 := dd_nonneg hN X; have d1 := dd_nonneg hN Y
  unfold gg at B
  linarith

/-- (3′): `2S + 4C + e + Σo ≤ U + 3`. -/
theorem tot_res (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    2 * (c.sig X + c.sig Y + c.sig Z) + 4 * ((c.Cm N 3 X).card + (c.Cm N 3 Y).card + (c.Cm N 3 Z).card)
      + (c.ee X + c.ee Y + c.ee Z) + (c.oo 3 X + c.oo 3 Y + c.oo 3 Z) ≤
      c.uu 3 X + c.uu 3 Y + c.uu 3 Z + 3 := by
  have T := budget_sum (by norm_num : (0 : ℤ) < 3) hN hdiv
  rw [← sum3 (c.uu 3) X Y Z hXY hXZ hYZ, ← sum3 (c.zz N 3) X Y Z hXY hXZ hYZ,
    ← sum3 (c.gg N) X Y Z hXY hXZ hYZ, ← sum3 c.ee X Y Z hXY hXZ hYZ,
    ← sum3 (c.oo 3) X Y Z hXY hXZ hYZ] at T
  have ha : c.aa = 0 := by unfold aa; omega
  have z0 := zz_eq hN hdiv hS X; have z1 := zz_eq hN hdiv hS Y; have z2 := zz_eq hN hdiv hS Z
  have b0 := bb_nonneg' (c := c) (N := N) X; have b1 := bb_nonneg' (c := c) (N := N) Y
  have b2 := bb_nonneg' (c := c) (N := N) Z
  have d0 := dd_nonneg hN X; have d1 := dd_nonneg hN Y; have d2 := dd_nonneg hN Z
  unfold gg at T
  linarith

theorem allmax (hS : c.SizeHyp 3) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    (1 ≤ c.ee X + c.ee Y + c.ee Z ∨ (2 ≤ c.uu 3 X ∧ 2 ≤ c.uu 3 Y ∧ 2 ≤ c.uu 3 Z)) ∧
      (c.ee X + c.ee Y + c.ee Z) % 2 = 0 := by
  have hs := sum3 c.ee X Y Z hXY hXZ hYZ
  obtain ⟨m, hm⟩ := hS.e_even
  refine ⟨?_, by omega⟩
  have eX := hS.e_nonneg X; have eY := hS.e_nonneg Y; have eZ := hS.e_nonneg Z
  by_cases h0 : c.ee X + c.ee Y + c.ee Z = 0
  · right
    have hall : ∀ W, (W = X ∨ W = Y ∨ W = Z) → ∀ j, c.sz j ≤ c.sz W := by
      intro W hW j
      have : j = X ∨ j = Y ∨ j = Z := by
        fin_cases j <;> fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp at hXY hXZ hYZ ⊢
      unfold ee at eX eY eZ h0
      rcases hW with rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl <;> omega
    exact ⟨hS.lasthole X (hall X (Or.inl rfl)), hS.lasthole Y (hall Y (Or.inr (Or.inl rfl))),
      hS.lasthole Z (hall Z (Or.inr (Or.inr rfl)))⟩
  · left; omega

/-- **THREERESIDUES l.118–135** with `o_X ≡ q (mod 3)`. -/
theorem inact_zero_X (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hoZ : c.oo 3 Z = 0)
    {kX kY : ℤ} (hRX : c.RowO X (c.oo 3 X) kX) (hRY : c.RowO Y (c.oo 3 Y) kY) (hZ : c.Inact Z)
    (h3X : (3 : ℤ) ∣ c.q - c.oo 3 X) : False := by
  have oX0 := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) X
  have oY0 := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) Y
  have oX3 := oo_lt (c := c) X; have oY3 := oo_lt (c := c) Y
  have hq3 : ¬ (3 : ℤ) ∣ c.q := fun h => hZ 0 (c.zero_mem Z) hq.le (by simpa using h)
  have UB := ub_inact hN hdiv hS hq X Y Z hXY hXZ hYZ hoZ
  have T := tot_res hN hdiv hS hq X Y Z hXY hXZ hYZ
  rw [hoZ] at T
  obtain ⟨nX, tX⟩ := tip_boundO hN X Y Z hXY hXZ hYZ hRX (D_res hq X)
  obtain ⟨nY, tY⟩ := tip_boundO hN Y X Z hXY.symm hYZ hXZ hRY (D_res hq Y)
  obtain ⟨hmax, hev⟩ := allmax hS X Y Z hXY hXZ hYZ
  have cX := (Int.natCast_nonneg (c.Cm N 3 X).card); have cY := (Int.natCast_nonneg (c.Cm N 3 Y).card)
  have cZ := (Int.natCast_nonneg (c.Cm N 3 Z).card)
  have eX := hS.e_nonneg X; have eY := hS.e_nonneg Y; have eZ := hS.e_nonneg Z
  have uZ : 0 ≤ c.uu 3 Z := hN.uu_nonneg (by norm_num : (0:ℤ) < 3) Z
  have sZ := sig_nonneg (c := c) Z
  have sY := sig_UU hq.le X Y Z hXY hXZ hYZ oX0 oY0 hRX hRY hZ
  have sX := sig_UU hq.le Y X Z hXY.symm hYZ hXZ oY0 oX0 hRY hRX hZ
  have lXe := lB_empty X Z hRX hZ h3X
  have abX := lA_lB (c := c) kX (c.oo 3 X) Z hRX.nonneg
  have abY := lA_lB (c := c) kY (c.oo 3 Y) Z hRY.nonneg
  rw [lXe, card_empty, Nat.cast_zero, add_zero] at abX
  have cUX := UU_card (c := c) kY (c.oo 3 Y) kX (c.oo 3 X) Z
  rw [lXe] at cUX
  simp only [image_empty, inter_empty, card_empty, Nat.cast_zero, sub_zero, add_zero] at cUX
  have cUY := UU_card (c := c) kX (c.oo 3 X) kY (c.oo 3 Y) Z
  have ov := ov_bound (c := c) (kX := kX) (kY := kY) (oY := c.oo 3 Y) Z oX0 oX3 h3X
  have hkX := hRX.le_q; have hkY := hRY.le_q
  obtain ⟨D, hD⟩ : ∃ D, c.q = 3 * D + c.oo 3 X := ⟨(c.q - c.oo 3 X) / 3, by omega⟩
  have hqd : c.q / 3 = D := by omega
  rw [hqd] at ov
  have G0 : kX + kY - max 0 (kX + kY - D) ≤ c.sig X + c.sig Y := by linarith
  by_cases h3Y : (3 : ℤ) ∣ c.q - c.oo 3 Y
  · -- both residues are `r`: `G ≥ k_X + k_Y`
    have lYe := lB_empty Y Z hRY hZ h3Y
    rw [lYe] at abY cUY
    simp only [card_empty, Nat.cast_zero, add_zero, image_empty, inter_empty, sub_zero] at abY cUY
    have g1 : kX + kY ≤ c.sig X + c.sig Y := by linarith
    linarith
  · have hoX1 : 1 ≤ c.oo 3 X := by omega
    by_cases hoY : c.oo 3 Y = 0
    · rw [hoY] at hRY
      have ez := extra_zero hq.le X Y Z hXY hXZ hYZ hRX hRY oX0 oX3 h3X
      rw [hqd] at ez
      have k1 : kX ≤ D := by omega
      have k2 : kY ≤ D := by omega
      have T' : 2 * (c.sig X + c.sig Y + c.sig Z) + 4 * ((c.Cm N 3 X).card + (c.Cm N 3 Y).card + (c.Cm N 3 Z).card : ℤ)
          + (c.ee X + c.ee Y + c.ee Z) + c.oo 3 X ≤ c.uu 3 X + c.uu 3 Y + c.uu 3 Z + 3 := by
        rw [hoY] at T; linarith
      exact inz_b2i (c.uu 3 X) (c.uu 3 Y) (c.uu 3 Z) kX kY _ _ _ (c.sig X) (c.sig Y) (c.sig Z)
        (c.ee X) (c.ee Y) (c.ee Z) (c.oo 3 X) D ⟨cX, cY, cZ⟩ ⟨eX, eY, eZ⟩ uZ UB
        T' tX tY hmax hev hoX1 k1 k2 G0 ez
    · have hoXY : c.oo 3 X + c.oo 3 Y = 3 := by
        clear UB T sY sX cUX cUY ov G0 tX tY abX abY
        obtain ⟨d, hd⟩ := h3X
        have e1 : c.oo 3 X = 1 ∨ c.oo 3 X = 2 := by omega
        have e2 : c.oo 3 Y = 1 ∨ c.oo 3 Y = 2 := by omega
        rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
        · exact (h3Y ⟨d, by omega⟩).elim
        · omega
        · omega
        · exact (h3Y ⟨d, by omega⟩).elim
      obtain ⟨H, hH⟩ : ∃ H, c.q = 3 * H + 2 * c.oo 3 Y := ⟨D + c.oo 3 X - 2, by omega⟩
      by_cases ht0 : kX + kY - D ≤ 0
      · rw [max_eq_left ht0] at G0; linarith
      push Not at ht0
      have hmt : max 0 (kX + kY - D) = kX + kY - D := max_eq_right ht0.le
      have ug := UU_ge (c := c) (kX := kX) (kY := kY) (oY := c.oo 3 Y) Z oX0 oX3 h3X
      rw [hqd] at ug
      have spl := lA_split (c := c) kY (c.oo 3 Y) (kX + kY - D) Z
      have lsp := lB_split (c := c) kY (c.oo 3 Y) (kX + kY - D) Z
      have lws := low_split (c := c) kY (c.oo 3 Y) (kX + kY - D) Z ht0.le
      have kYH : kY ≤ H := by omega
      have eb := extra_b hq.le X Y Z hXY hXZ hYZ hRY oY0 oY3 hH
        (lo := max 0 (H - kY + 1)) (hi := kX + kY - D - 1) (le_max_right _ _) (by omega)
      rw [Int.card_Icc] at eb
      have hI : kX + kY - D - max 0 (H - kY + 1) ≤ ((kX + kY - D - 1 + 1 - max 0 (H - kY + 1)).toNat : ℤ) := by
        have := Int.self_le_toNat (kX + kY - D - 1 + 1 - max 0 (H - kY + 1)); omega
      have T' : 2 * (c.sig X + c.sig Y + c.sig Z) + 4 * ((c.Cm N 3 X).card + (c.Cm N 3 Y).card + (c.Cm N 3 Z).card : ℤ)
          + (c.ee X + c.ee Y + c.ee Z) + c.oo 3 X + c.oo 3 Y ≤ c.uu 3 X + c.uu 3 Y + c.uu 3 Z + 3 := by
        linarith
      rw [hmt] at G0
      exact inz_b2ii (c.uu 3 X) (c.uu 3 Y) (c.uu 3 Z) kX kY _ _ _ (c.sig X) (c.sig Y) (c.sig Z)
        (c.ee X) (c.ee Y) (c.ee Z) (c.oo 3 X) (c.oo 3 Y) D H (kX + kY - D)
        (((c.lA kY (c.oo 3 Y) Z).filter (fun j => j ≤ kX + kY - D - 1)).card)
        (((c.lB kY (c.oo 3 Y) Z).filter (fun j => ¬ kX + kY - D ≤ j)).card)
        ((kX + kY - D - 1 + 1 - max 0 (H - kY + 1)).toNat)
        ⟨cX, cY, cZ⟩ ⟨eX, eY, eZ⟩ uZ UB T' tX tY hoXY (by omega) hoX1 (by omega) (by omega) kYH rfl
        (by rw [max_eq_right ht0.le]; exact G0) (by linarith) lws hI eb sZ

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- **THREERESIDUES l.118–135**: two active rows against an inactive side with `o_Z = 0` are
impossible. -/
theorem inact_zero (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hoZ : c.oo 3 Z = 0)
    {kX kY : ℤ} (hRX : c.RowO X (c.oo 3 X) kX) (hRY : c.RowO Y (c.oo 3 Y) kY) (hZ : c.Inact Z) :
    False := by
  by_cases h3X : (3 : ℤ) ∣ c.q - c.oo 3 X
  · exact inact_zero_X hN hdiv hS hq X Y Z hXY hXZ hYZ hoZ hRX hRY hZ h3X
  by_cases h3Y : (3 : ℤ) ∣ c.q - c.oo 3 Y
  · exact inact_zero_X hN hdiv hS hq Y X Z hXY.symm hYZ hXZ hoZ hRY hRX hZ h3Y
  have oX0 := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) X
  have oY0 := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) Y
  have UB := ub_inact hN hdiv hS hq X Y Z hXY hXZ hYZ hoZ
  obtain ⟨-, tX⟩ := tip_boundO hN X Y Z hXY hXZ hYZ hRX (D_res hq X)
  obtain ⟨-, tY⟩ := tip_boundO hN Y X Z hXY.symm hYZ hXZ hRY (D_res hq Y)
  have eZ := hS.e_nonneg Z
  have uZ : 0 ≤ c.uu 3 Z := hN.uu_nonneg (by norm_num : (0:ℤ) < 3) Z
  have sY := sig_UU hq.le X Y Z hXY hXZ hYZ oX0 oY0 hRX hRY hZ
  have sX := sig_UU hq.le Y X Z hXY.symm hYZ hXZ oY0 oX0 hRY hRX hZ
  have abX := lA_lB (c := c) kX (c.oo 3 X) Z hRX.nonneg
  have abY := lA_lB (c := c) kY (c.oo 3 Y) Z hRY.nonneg
  have cUY := UU_card (c := c) kX (c.oo 3 X) kY (c.oo 3 Y) Z
  have cUX := UU_card (c := c) kY (c.oo 3 Y) kX (c.oo 3 X) Z
  rw [UU_inter_empty _ _ _ _ Z h3X] at cUY
  rw [UU_inter_empty _ _ _ _ Z h3Y] at cUX
  simp only [card_empty, Nat.cast_zero, sub_zero] at cUX cUY
  linarith

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeResClass =====

/-!
# THREERESIDUES, inactive `Z` with `o_Z = c ≠ 0` and `3 ∤ q` (l.137–153): residue-class counts

`q = 3m + 2c − 3`: the `m` positions `c + 3j` (`0 ≤ j < m`) through `q` form a class closed under
reflection (`q − (c + 3j) = c + 3(m − 1 − j)`), all absent from `Z`. `cc W` = indices of the class
present in `W`. Two sums of representations: `reps` (l.149).
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- `Z` is inactive for residue `o`: no low point `x ≤ q` with `x ≡ q − o (mod 3)`. -/
def InactO (c : LiftCfg p) (Z : Fin 3) (o : ℤ) : Prop := ∀ x ∈ c.S Z, x ≤ c.q → ¬ (3 : ℤ) ∣ c.q - o - x

/-- Indices `j < m` with `c₀ + 3j ∈ S_W`. -/
def cc (c : LiftCfg p) (W : Fin 3) (c₀ m : ℤ) : Finset ℤ := (Icc 0 (m - 1)).filter (fun j => c₀ + 3 * j ∈ c.S W)

/-- Indices `j < m` whose reflected position is absent from `W`. -/
theorem cls_refl_count (W : Fin 3) (c₀ m : ℤ) (hm : 0 ≤ m) (hq : c.q = 3 * m + 2 * c₀ - 3) :
    (((Icc 0 (m - 1)).filter (fun j => c.q - (c₀ + 3 * j) ∉ c.S W)).card : ℤ) = m - (c.cc W c₀ m).card := by
  classical
  have h1 : ((Icc 0 (m - 1)).filter (fun j => c.q - (c₀ + 3 * j) ∉ c.S W)) =
      ((Icc 0 (m - 1)).filter (fun j => c₀ + 3 * j ∉ c.S W)).image (fun j => m - 1 - j) := by
    ext j
    simp only [mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨h0, h1⟩, h⟩
      refine ⟨m - 1 - j, ⟨⟨by omega, by omega⟩, ?_⟩, by ring⟩
      rwa [show c₀ + 3 * (m - 1 - j) = c.q - (c₀ + 3 * j) by omega]
    · rintro ⟨i, ⟨⟨h0, h1⟩, h⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rwa [show c.q - (c₀ + 3 * (m - 1 - i)) = c₀ + 3 * i by omega]
  rw [h1, card_image_of_injective _ (fun a b h => by omega)]
  have := card_filter_add_card_filter_not (s := Icc 0 (m - 1)) (fun j => c₀ + 3 * j ∈ c.S W)
  rw [Int.card_Icc] at this
  unfold cc; omega

/-- The class is reflection-disjoint between two sides `X, Y` (third side `Z ∋ 0`):
`s = m − x_c − y_c` positions are units of `σ_Z`. -/
theorem class_units_Z (hq0 : 0 ≤ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (c₀ m : ℤ) (hc0 : 0 ≤ c₀) (hm : 0 ≤ m) (hq : c.q = 3 * m + 2 * c₀ - 3) :
    m - (c.cc X c₀ m).card - (c.cc Y c₀ m).card ≤
      (((Icc 0 (m - 1)).filter (fun j => c₀ + 3 * j ∉ c.S Y ∧ c.q - (c₀ + 3 * j) ∉ c.S X)).card : ℤ) := by
  classical
  have hr := cls_refl_count (c := c) X c₀ m hm hq
  have hsub : (Icc 0 (m - 1)).filter (fun j => c.q - (c₀ + 3 * j) ∉ c.S X) ⊆
      (Icc 0 (m - 1)).filter (fun j => c₀ + 3 * j ∉ c.S Y ∧ c.q - (c₀ + 3 * j) ∉ c.S X) ∪ c.cc Y c₀ m := by
    intro j hj
    simp only [cc, mem_union, mem_filter] at hj ⊢
    by_cases hy : c₀ + 3 * j ∈ c.S Y
    · exact Or.inr ⟨hj.1, hy⟩
    · exact Or.inl ⟨hj.1, hy, hj.2⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  have : ((((Icc 0 (m - 1)).filter (fun j => c.q - (c₀ + 3 * j) ∉ c.S X)).card : ℕ) : ℤ) ≤
      (((Icc 0 (m - 1)).filter (fun j => c₀ + 3 * j ∉ c.S Y ∧ c.q - (c₀ + 3 * j) ∉ c.S X)).card : ℤ) +
        (c.cc Y c₀ m).card := by exact_mod_cast this
  omega

/-- Two disjoint sets of slack units. -/
theorem slack_two (hq : 0 ≤ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (T₁ T₂ : Finset ℤ) (hd : Disjoint T₁ T₂)
    (hT : ∀ t ∈ T₁ ∪ T₂, 0 ≤ t ∧ t ≤ c.q ∧ t ∉ c.S Y ∧ c.q - t ∉ c.S X) :
    (T₁.card : ℤ) + T₂.card ≤ c.sig Z := by
  have := slack_ge hq X Y Z hXY hXZ hYZ (T₁ ∪ T₂) hT
  rwa [card_union_of_disjoint hd, Nat.cast_add] at this

/-- **Representations** (l.76, 149): if `Py, Pz ⊆ [0, k)` miss at most `f` indices in total, every
`f ≤ j ≤ 2k − 2 − f` is a sum `i + i'` with `i ∈ Py`, `i' ∈ Pz`. -/
theorem reps (Py Pz : Finset ℤ) (k f j : ℤ) (hk : 1 ≤ k) (hPy : Py ⊆ Icc 0 (k - 1))
    (hPz : Pz ⊆ Icc 0 (k - 1))
    (hf : (k - Py.card) + (k - Pz.card) ≤ f) (hj1 : f ≤ j) (hj2 : j ≤ 2 * k - 2 - f) :
    ∃ i ∈ Py, j - i ∈ Pz := by
  classical
  by_contra hno
  push Not at hno
  set Rg := Icc (max 0 (j - k + 1)) (min j (k - 1))
  have hbad : Rg ⊆ (Icc 0 (k - 1) \ Py) ∪ ((Icc 0 (k - 1) \ Pz).image (fun i' => j - i')) := by
    intro i hi
    simp only [Rg, mem_Icc] at hi
    by_cases hy : i ∈ Py
    · apply mem_union_right
      refine mem_image.2 ⟨j - i, mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hno i hy⟩, by ring⟩
    · exact mem_union_left _ (mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hy⟩)
  have h1 := (card_le_card hbad).trans (card_union_le _ _)
  have h2 := card_image_le (s := Icc 0 (k - 1) \ Pz) (f := fun i' => j - i')
  have h3 := card_sdiff_of_subset hPy
  have h4 := card_sdiff_of_subset hPz
  have hk' : ((Icc 0 (k - 1)).card : ℤ) = k := by rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have hPyc := card_le_card hPy; have hPzc := card_le_card hPz
  have hPyc' : (Py.card : ℤ) ≤ k := by rw [← hk']; exact_mod_cast hPyc
  have hPzc' : (Pz.card : ℤ) ≤ k := by rw [← hk']; exact_mod_cast hPzc
  have hR : (Rg.card : ℤ) = min j (k - 1) + 1 - max 0 (j - k + 1) := by
    simp only [Rg]; rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  have : (Rg.card : ℤ) ≤ ((Icc 0 (k - 1) \ Py).card : ℤ) + ((Icc 0 (k - 1) \ Pz).card : ℤ) := by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  rw [h3, h4, Nat.cast_sub hPyc, Nat.cast_sub hPzc, hk', hR] at this
  omega

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeResNz =====

namespace BridgePlan.HalfA

/-- budget part: from units and (8) -/
theorem nz_budget (uX uY uZ kX kY cX cY cZ sX sY sZ eX eY eZ a b c0 m xc yc FXY FXZ FYX FYZ : ℤ)
    (hc : 0 ≤ cX ∧ 0 ≤ cY ∧ 0 ≤ cZ) (he : 0 ≤ eX ∧ 0 ≤ eY ∧ 0 ≤ eZ)
    (hF : 0 ≤ FXY ∧ 0 ≤ FXZ ∧ 0 ≤ FYX ∧ 0 ≤ FYZ) (hc0 : 0 ≤ c0)
    (UB : sX + sY + cX + cY + 2 * cZ + eZ + c0 ≤ uX + uY - uZ + 1)
    (T : 2 * (sX + sY + sZ) + 4 * (cX + cY + cZ) + (eX + eY + eZ) + a + b + c0 ≤ uX + uY + uZ + 3)
    (tX : uX + 1 - cY - cZ ≤ kX) (tY : uY + 1 - cX - cZ ≤ kY)
    (lX : m - yc + FYZ ≤ sX) (lY : m - xc + FXZ ≤ sY) (lZ : m - xc - yc + FXY + FYX ≤ sZ) :
    3 * m + 5 * (m - xc - yc) + 2 * (FXY + FXZ + FYX + FYZ) ≤ 2 * (kX + kY) - a - b - c0 := by
  obtain ⟨h1, h2, h3⟩ := hc; obtain ⟨h4, h5, h6⟩ := he; obtain ⟨h7, h8, h9, h10⟩ := hF
  linarith

theorem nz_final (kX kY a b c0 m xc yc fX fY : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc0 : 1 ≤ c0)
    (hfX : 0 ≤ fX) (hfY : 0 ≤ fY) (hs : 0 ≤ m - xc - yc)
    (B : 3 * m + 5 * (m - xc - yc) + 2 * (fX + fY) ≤ 2 * (kX + kY) - a - b - c0)
    (kXm : kX ≤ m) (kYm : kY ≤ m)
    (xX : xc ≤ m - kX + fX + 1) (xY : yc ≤ m - kY + fY + 1) : False := by
  linarith

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem lA_units (X W : Fin 3) {o k : ℤ} (ho : 0 ≤ o) (hR : c.RowO X o k) (i : ℤ) (hi : i ∈ c.lA k o W) :
    0 ≤ o + 3 * i ∧ o + 3 * i ≤ c.q ∧ o + 3 * i ∉ c.S W ∧ c.q - (o + 3 * i) ∉ c.S X := by
  simp only [lA, mem_filter, mem_Icc] at hi
  have := hR.le_q
  have hm := hR.min i hi.1.1 (by omega)
  rw [show 3 * i + o = o + 3 * i by ring] at hm
  exact ⟨by omega, by omega, hi.2, hm⟩

theorem ub_inactO (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    c.sig X + c.sig Y + (c.Cm N 3 X).card + (c.Cm N 3 Y).card + 2 * (c.Cm N 3 Z).card + c.ee Z + c.oo 3 Z ≤
      c.uu 3 X + c.uu 3 Y - c.uu 3 Z + 1 := by
  have B := bform hN hdiv Z X Y hXZ.symm hYZ.symm hXY
  have ha : c.aa = 0 := by unfold aa; omega
  have z0 := zz_eq hN hdiv hS X; have z1 := zz_eq hN hdiv hS Y; have z2 := zz_eq hN hdiv hS Z
  have b0 := bb_nonneg' (c := c) (N := N) X; have b1 := bb_nonneg' (c := c) (N := N) Y
  have b2 := bb_nonneg' (c := c) (N := N) Z
  have d0 := dd_nonneg hN X; have d1 := dd_nonneg hN Y
  unfold gg at B
  linarith

/-- With `o = 0`, a row with `k ≥ 1` charges at least `k − 1` units (l.70). -/
theorem lA_zero_split (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {k : ℤ}
    (hR : c.RowO X 0 k) (hk : 1 ≤ k) : k - 1 ≤ ((c.lA k 0 Y).card : ℤ) + (c.lA k 0 Z).card := by
  have hR' : c.Row X k := ⟨hk, by have := hR.le_q; omega, by simpa using hR.mem,
    fun i h0 h1 => by simpa using hR.min i h0 h1⟩
  have hs := row_split X Y Z hXY hXZ hYZ hR'
  have h1 : c.chg k Y ⊆ c.lA k 0 Y := by
    intro i hi; simp only [chg, lA, mem_filter, mem_Icc] at hi ⊢; exact ⟨⟨by omega, hi.1.2⟩, by simpa using hi.2⟩
  have h2 : c.chg k Z ⊆ c.lA k 0 Z := by
    intro i hi; simp only [chg, lA, mem_filter, mem_Icc] at hi ⊢; exact ⟨⟨by omega, hi.1.2⟩, by simpa using hi.2⟩
  have := card_le_card h1; have := card_le_card h2
  omega

/-- `x_c ≤ m − k_X` when `o_X = c₀` (l.145). -/
theorem cc_le_of_eq (X : Fin 3) {c₀ m k : ℤ} (hc3 : c₀ ≤ 2) (hq : c.q = 3 * m + 2 * c₀ - 3) (hR : c.RowO X c₀ k) :
    ((c.cc X c₀ m).card : ℤ) ≤ m - k := by
  classical
  have hsub : c.cc X c₀ m ⊆ Icc 0 (m - 1 - k) := by
    intro j hj
    simp only [cc, mem_filter, mem_Icc] at hj ⊢
    refine ⟨hj.1.1, ?_⟩
    by_contra hlt; push Not at hlt
    have := hR.min (m - 1 - j) (by omega) (by omega)
    rw [show c.q - (3 * (m - 1 - j) + c₀) = c₀ + 3 * j by omega] at this
    exact this hj.2
  have := card_le_card hsub
  rw [Int.card_Icc] at this
  have hk := hR.le_q; have hk0 := hR.nonneg
  have : ((c.cc X c₀ m).card : ℤ) ≤ ((m - 1 - k + 1 - 0).toNat : ℤ) := by exact_mod_cast this
  have := Int.self_le_toNat (m - 1 - k + 1 - 0)
  rcases le_total 0 (m - 1 - k + 1 - 0) with h | h
  · rw [Int.toNat_of_nonneg h] at *; omega
  · rw [Int.toNat_of_nonpos h] at *; omega

/-- `x_c ≤ f_X + l` when `o_X = r` (l.149), given the budget bound `2k_X − f_X ≥ m + 1 − l`. -/
theorem cc_le_of_r (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {c₀ m k r l : ℤ}
    (hq : c.q = 3 * m + 2 * c₀ - 3) (hl : 2 * r = c₀ + 3 * l) (hl0 : 0 ≤ l) (hR : c.RowO X r k) (hk : 1 ≤ k)
    (hbud : m + 1 - l ≤ 2 * k - ((c.lA k r Y).card + (c.lA k r Z).card)) :
    ((c.cc X c₀ m).card : ℤ) ≤ (c.lA k r Y).card + (c.lA k r Z).card + l := by
  classical
  set f : ℤ := (c.lA k r Y).card + (c.lA k r Z).card
  have abY := lA_lB (c := c) k r Y (by omega)
  have abZ := lA_lB (c := c) k r Z (by omega)
  have hsub : c.cc X c₀ m ⊆ Icc (m - l - f) (m - 1) := by
    intro j' hj'
    simp only [cc, mem_filter, mem_Icc] at hj' ⊢
    refine ⟨?_, hj'.1.2⟩
    by_contra hlt; push Not at hlt
    obtain ⟨i, hi, hi'⟩ := reps (c.lB k r Y) (c.lB k r Z) k f (m - 1 - j' - l) hk
      (fun i hi => by simp only [lB, mem_filter] at hi; exact hi.1)
      (fun i hi => by simp only [lB, mem_filter] at hi; exact hi.1)
      (by simp only [f]; omega) (by omega) (by omega)
    simp only [lB, mem_filter] at hi hi'
    exact avoid_any X Y Z hXY hXZ hYZ hj'.2 hi.2 hi'.2 ⟨0, by omega⟩
  have := card_le_card hsub
  rw [Int.card_Icc] at this
  have : ((c.cc X c₀ m).card : ℤ) ≤ ((m - 1 + 1 - (m - l - f)).toNat : ℤ) := by exact_mod_cast this
  have := Int.self_le_toNat (m - 1 + 1 - (m - l - f))
  rcases le_total 0 (m - 1 + 1 - (m - l - f)) with h | h
  · rw [Int.toNat_of_nonneg h] at *; omega
  · rw [Int.toNat_of_nonpos h] at *; omega

theorem cc_disj (hq0 : 0 ≤ c.q) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (c₀ m : ℤ) (hm : 0 ≤ m) (hq : c.q = 3 * m + 2 * c₀ - 3) :
    ((c.cc X c₀ m).card : ℤ) + (c.cc Y c₀ m).card ≤ m := by
  classical
  have hsub : (c.cc X c₀ m).image (fun j => m - 1 - j) ∪ c.cc Y c₀ m ⊆ Icc 0 (m - 1) := by
    intro j hj
    simp only [cc, mem_union, mem_image, mem_filter, mem_Icc] at hj ⊢
    rcases hj with ⟨i, ⟨⟨h0, h1⟩, _⟩, rfl⟩ | ⟨⟨h0, h1⟩, _⟩
    · constructor <;> omega
    · exact ⟨h0, h1⟩
  have hd : Disjoint ((c.cc X c₀ m).image (fun j => m - 1 - j)) (c.cc Y c₀ m) := by
    rw [disjoint_left]; intro j h1 h2
    simp only [cc, mem_image, mem_filter] at h1 h2
    obtain ⟨i, ⟨-, hi⟩, rfl⟩ := h1
    exact avoid_any Z X Y hXZ.symm hYZ.symm hXY (c.zero_mem Z) hi h2.2 ⟨0, by omega⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, card_image_of_injective _ (fun a b h => by omega), Int.card_Icc] at this
  have : (((c.cc X c₀ m).card + (c.cc Y c₀ m).card : ℕ) : ℤ) ≤ ((m - 1 + 1 - 0).toNat : ℤ) := by
    exact_mod_cast this
  rw [Int.toNat_of_nonneg (by omega)] at this
  push_cast at this; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== ThreeResNzEnd =====

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The class `c₀ + 3j` gives units of `σ_X` (`Z`-coordinates) for an inactive `Z`. -/
theorem class_units (X Y Z : Fin 3) {c₀ m : ℤ} (hm : 0 ≤ m) (hc0 : 0 ≤ c₀) (hq : c.q = 3 * m + 2 * c₀ - 3)
    (hZ : c.InactO Z c₀) (j : ℤ) (hj : j ∈ (Icc 0 (m - 1)).filter (fun j => c.q - (c₀ + 3 * j) ∉ c.S Y)) :
    0 ≤ c₀ + 3 * j ∧ c₀ + 3 * j ≤ c.q ∧ c₀ + 3 * j ∉ c.S Z ∧ c.q - (c₀ + 3 * j) ∉ c.S Y := by
  simp only [mem_filter, mem_Icc] at hj
  exact ⟨by omega, by omega, fun hz => hZ _ hz (by omega) ⟨m - 1 - j, by omega⟩, hj.2⟩

/-- **THREERESIDUES l.143**: `o_X = 0` is impossible against an inactive `Z` with `o_Z = c₀ ≠ 0`. -/
theorem inact_nz_zero (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {m : ℤ} (hm : 0 ≤ m)
    (hc1 : 1 ≤ c.oo 3 Z) (hqm : c.q = 3 * m + 2 * c.oo 3 Z - 3)
    {kX kY : ℤ} (hRX : c.RowO X 0 kX) (hRY : c.RowO Y (c.oo 3 Y) kY) (hZ : c.InactO Z (c.oo 3 Z))
    (hoX : c.oo 3 X = 0) : False := by
  classical
  set c₀ := c.oo 3 Z
  have hc3 := oo_lt (c := c) Z
  have hb0 := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) Y
  have hq0 := hq.le
  have hkX1 : 1 ≤ kX := by
    by_contra h; push Not at h
    have : kX = 0 := by have := hRX.nonneg; omega
    have hm' := hRX.mem; rw [this] at hm'; simp at hm'
    exact avoid_any X Y Z hXY hXZ hYZ hm' (c.zero_mem Y) (c.zero_mem Z) (by simp)
  set CX := ((Icc 0 (m - 1)).filter (fun j => c.q - (c₀ + 3 * j) ∉ c.S Y)).image (fun j => c₀ + 3 * j)
  set CY := ((Icc 0 (m - 1)).filter (fun j => c.q - (c₀ + 3 * j) ∉ c.S X)).image (fun j => c₀ + 3 * j)
  set CZ := ((Icc 0 (m - 1)).filter (fun j => c₀ + 3 * j ∉ c.S Y ∧ c.q - (c₀ + 3 * j) ∉ c.S X)).image
    (fun j => c₀ + 3 * j)
  have cCX : (CX.card : ℤ) = m - (c.cc Y c₀ m).card := by
    rw [card_image_of_injective _ (fun a b h => by omega)]; exact cls_refl_count Y c₀ m hm hqm
  have cCY : (CY.card : ℤ) = m - (c.cc X c₀ m).card := by
    rw [card_image_of_injective _ (fun a b h => by omega)]; exact cls_refl_count X c₀ m hm hqm
  have cCZ : m - (c.cc X c₀ m).card - (c.cc Y c₀ m).card ≤ (CZ.card : ℤ) := by
    rw [card_image_of_injective _ (fun a b h => by omega)]
    exact class_units_Z hq0 X Y Z hXY hXZ hYZ c₀ m (by omega) hm hqm
  -- `σ_X ≥ |CX|`
  have sX : (CX.card : ℤ) ≤ c.sig X := slack_ge hq0 Y Z X hYZ hXY.symm hXZ.symm CX (by
    intro t ht; simp only [CX, mem_image] at ht; obtain ⟨j, hj, rfl⟩ := ht
    exact class_units X Y Z hm (by omega) hqm hZ j hj)
  -- `σ_Y ≥ |CY| + |lA_X Z|`
  have sY := slack_two hq0 X Z Y hXZ hXY hYZ.symm CY ((c.lA kX 0 Z).image (fun i => 0 + 3 * i)) (by
      rw [disjoint_left]; intro t h1 h2
      simp only [CY, mem_image] at h1 h2
      obtain ⟨j, -, rfl⟩ := h1; obtain ⟨i, -, hi⟩ := h2; omega) (by
    intro t ht
    rcases mem_union.1 ht with h | h
    · simp only [CY, mem_image] at h; obtain ⟨j, hj, rfl⟩ := h
      exact class_units Y X Z hm (by omega) hqm hZ j hj
    · simp only [mem_image] at h; obtain ⟨i, hi, rfl⟩ := h
      exact lA_units X Z le_rfl hRX i hi)
  -- `σ_Z ≥ |CZ| + |lA_X Y|`
  have sZ := slack_two hq0 X Y Z hXY hXZ hYZ CZ ((c.lA kX 0 Y).image (fun i => 0 + 3 * i)) (by
      rw [disjoint_left]; intro t h1 h2
      simp only [CZ, mem_image] at h1 h2
      obtain ⟨j, -, rfl⟩ := h1; obtain ⟨i, -, hi⟩ := h2; omega) (by
    intro t ht
    rcases mem_union.1 ht with h | h
    · simp only [CZ, mem_image, mem_filter, mem_Icc] at h; obtain ⟨j, ⟨⟨h0, h1⟩, hy, hx⟩, rfl⟩ := h
      exact ⟨by omega, by omega, hy, hx⟩
    · simp only [mem_image] at h; obtain ⟨i, hi, rfl⟩ := h
      exact lA_units X Y le_rfl hRX i hi)
  have hLZ : ((c.lA kX 0 Z).image (fun i => 0 + 3 * i)).card = (c.lA kX 0 Z).card :=
    card_image_of_injective _ (fun a b h => by omega)
  have hLY : ((c.lA kX 0 Y).image (fun i => 0 + 3 * i)).card = (c.lA kX 0 Y).card :=
    card_image_of_injective _ (fun a b h => by omega)
  rw [hLZ] at sY; rw [hLY] at sZ
  have spl := lA_zero_split X Y Z hXY hXZ hYZ hRX hkX1
  have UB := ub_inactO hN hdiv hS hq X Y Z hXY hXZ hYZ
  have T := tot_res hN hdiv hS hq X Y Z hXY hXZ hYZ
  obtain ⟨-, tX⟩ := tip_boundO hN X Y Z hXY hXZ hYZ hRX (by rw [D_res hq X, hoX])
  obtain ⟨-, tY⟩ := tip_boundO hN Y X Z hXY.symm hYZ hXZ hRY (D_res hq Y)
  have hdisj := cc_disj hq0 X Y Z hXY hXZ hYZ c₀ m hm hqm
  have B := nz_budget (c.uu 3 X) (c.uu 3 Y) (c.uu 3 Z) kX kY _ _ _ (c.sig X) (c.sig Y) (c.sig Z)
    (c.ee X) (c.ee Y) (c.ee Z) 0 (c.oo 3 Y) c₀ m (c.cc X c₀ m).card (c.cc Y c₀ m).card
    (c.lA kX 0 Y).card (c.lA kX 0 Z).card 0 0
    ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    ⟨hS.e_nonneg X, hS.e_nonneg Y, hS.e_nonneg Z⟩
    ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, le_rfl, le_rfl⟩ (by omega) UB (by rw [hoX] at T; linarith)
    tX tY (by linarith) (by linarith) (by linarith)
  have hkX := hRX.le_q; have hkY := hRY.le_q
  omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- Extra units of row `X` when `o_X = r ≡ q`: positions `r + 3i` (`i < k_X`) missing on side `W`. -/
def ex (c : LiftCfg p) (on : Prop) [Decidable on] (k o : ℤ) (W : Fin 3) : Finset ℤ :=
  if on then (c.lA k o W).image (fun i => o + 3 * i) else ∅

theorem ex_card (on : Prop) [Decidable on] (k o : ℤ) (W : Fin 3) :
    ((c.ex on k o W).card : ℤ) = if on then ((c.lA k o W).card : ℤ) else 0 := by
  unfold ex; split_ifs
  · rw [card_image_of_injective _ (fun a b h => by omega)]
  · simp

theorem ex_mem (on : Prop) [Decidable on] {k o t : ℤ} {W : Fin 3} (ht : t ∈ c.ex on k o W) :
    on ∧ ∃ i ∈ c.lA k o W, t = o + 3 * i := by
  unfold ex at ht; split_ifs at ht with h
  · simp only [mem_image] at ht; obtain ⟨i, hi, rfl⟩ := ht; exact ⟨h, i, hi, rfl⟩
  · simp at ht

/-- **THREERESIDUES l.145–153**: both active residues nonzero. -/
theorem inact_nz_main (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) {m r l : ℤ} (hm : 0 ≤ m)
    (hc1 : 1 ≤ c.oo 3 Z) (hqm : c.q = 3 * m + 2 * c.oo 3 Z - 3) (hr : c.oo 3 Z + r = 3)
    (hl : 2 * r = c.oo 3 Z + 3 * l) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    {kX kY : ℤ} (hRX : c.RowO X (c.oo 3 X) kX) (hRY : c.RowO Y (c.oo 3 Y) kY)
    (hZ : c.InactO Z (c.oo 3 Z))
    (haX : c.oo 3 X = c.oo 3 Z ∨ c.oo 3 X = r) (haY : c.oo 3 Y = c.oo 3 Z ∨ c.oo 3 Y = r) : False := by
  classical
  set c₀ := c.oo 3 Z
  set a := c.oo 3 X
  set b := c.oo 3 Y
  have hc3 := oo_lt (c := c) Z
  have hq0 := hq.le
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  set CX := ((Icc 0 (m - 1)).filter (fun j => c.q - (c₀ + 3 * j) ∉ c.S Y)).image (fun j => c₀ + 3 * j)
  set CY := ((Icc 0 (m - 1)).filter (fun j => c.q - (c₀ + 3 * j) ∉ c.S X)).image (fun j => c₀ + 3 * j)
  set CZ := ((Icc 0 (m - 1)).filter (fun j => c₀ + 3 * j ∉ c.S Y ∧ c.q - (c₀ + 3 * j) ∉ c.S X)).image
    (fun j => c₀ + 3 * j)
  have cCX : (CX.card : ℤ) = m - (c.cc Y c₀ m).card := by
    rw [card_image_of_injective _ (fun a b h => by omega)]; exact cls_refl_count Y c₀ m hm hqm
  have cCY : (CY.card : ℤ) = m - (c.cc X c₀ m).card := by
    rw [card_image_of_injective _ (fun a b h => by omega)]; exact cls_refl_count X c₀ m hm hqm
  have cCZ : m - (c.cc X c₀ m).card - (c.cc Y c₀ m).card ≤ (CZ.card : ℤ) := by
    rw [card_image_of_injective _ (fun a b h => by omega)]
    exact class_units_Z hq0 X Y Z hXY hXZ hYZ c₀ m (by omega) hm hqm
  set EXZ := c.ex (a = r) kX a Z
  set EXY := c.ex (a = r) kX a Y
  set EYZ := c.ex (b = r) kY b Z
  set EYX := (c.ex (b = r) kY b X).image (fun t => c.q - t)
  have cEYX : EYX.card = (c.ex (b = r) kY b X).card := card_image_of_injective _ (fun a b h => by omega)
  -- `σ_X ≥ |CX| + |EYZ|`
  have sX := slack_two hq0 Y Z X hYZ hXY.symm hXZ.symm CX EYZ (by
      rw [disjoint_left]; intro t h1 h2
      simp only [CX, mem_image] at h1; obtain ⟨j, -, rfl⟩ := h1
      obtain ⟨hon, i, -, hi⟩ := ex_mem _ h2; omega) (by
    intro t ht
    rcases mem_union.1 ht with h | h
    · simp only [CX, mem_image] at h; obtain ⟨j, hj, rfl⟩ := h
      exact class_units X Y Z hm (by omega) hqm hZ j hj
    · obtain ⟨-, i, hi, rfl⟩ := ex_mem _ h; exact lA_units Y Z (by omega) hRY i hi)
  -- `σ_Y ≥ |CY| + |EXZ|`
  have sY := slack_two hq0 X Z Y hXZ hXY hYZ.symm CY EXZ (by
      rw [disjoint_left]; intro t h1 h2
      simp only [CY, mem_image] at h1; obtain ⟨j, -, rfl⟩ := h1
      obtain ⟨hon, i, -, hi⟩ := ex_mem _ h2; omega) (by
    intro t ht
    rcases mem_union.1 ht with h | h
    · simp only [CY, mem_image] at h; obtain ⟨j, hj, rfl⟩ := h
      exact class_units Y X Z hm (by omega) hqm hZ j hj
    · obtain ⟨-, i, hi, rfl⟩ := ex_mem _ h; exact lA_units X Z (by omega) hRX i hi)
  -- `σ_Z ≥ |CZ| + |EXY| + |EYX|`
  have sZ := slack_ge hq0 X Y Z hXY hXZ hYZ (CZ ∪ EXY ∪ EYX) (by
    intro t ht
    rcases mem_union.1 ht with h | h
    · rcases mem_union.1 h with h | h
      · simp only [CZ, mem_image, mem_filter, mem_Icc] at h; obtain ⟨j, ⟨⟨h0, h1⟩, hy, hx⟩, rfl⟩ := h
        exact ⟨by omega, by omega, hy, hx⟩
      · obtain ⟨-, i, hi, rfl⟩ := ex_mem _ h; exact lA_units X Y (by omega) hRX i hi
    · simp only [EYX, mem_image] at h; obtain ⟨t', ht', rfl⟩ := h
      obtain ⟨-, i, hi, rfl⟩ := ex_mem _ ht'
      obtain ⟨h1, h2, h3, h4⟩ := lA_units Y X (by omega) hRY i hi
      exact ⟨by omega, by omega, h4, by rw [show c.q - (c.q - (b + 3 * i)) = b + 3 * i by ring]; exact h3⟩)
  have d1 : Disjoint CZ EXY := by
    rw [disjoint_left]; intro t h1 h2
    simp only [CZ, mem_image] at h1; obtain ⟨j, -, rfl⟩ := h1
    obtain ⟨hon, i, -, hi⟩ := ex_mem _ h2; omega
  have d2 : Disjoint (CZ ∪ EXY) EYX := by
    rw [disjoint_left]; intro t h1 h2
    simp only [EYX, mem_image] at h2; obtain ⟨t', ht', rfl⟩ := h2
    obtain ⟨hon, i, -, rfl⟩ := ex_mem _ ht'
    rcases mem_union.1 h1 with h | h
    · simp only [CZ, mem_image] at h; obtain ⟨j, -, hj⟩ := h; omega
    · obtain ⟨hon', i', -, hi'⟩ := ex_mem _ h; omega
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, cEYX] at sZ
  push_cast at sZ
  have UB := ub_inactO hN hdiv hS hq X Y Z hXY hXZ hYZ
  have T := tot_res hN hdiv hS hq X Y Z hXY hXZ hYZ
  obtain ⟨-, tX⟩ := tip_boundO hN X Y Z hXY hXZ hYZ hRX (D_res hq X)
  obtain ⟨-, tY⟩ := tip_boundO hN Y X Z hXY.symm hYZ hXZ hRY (D_res hq Y)
  have hdisj := cc_disj hq0 X Y Z hXY hXZ hYZ c₀ m hm hqm
  have eXZ := ex_card (c := c) (a = r) kX a Z
  have eXY := ex_card (c := c) (a = r) kX a Y
  have eYZ := ex_card (c := c) (b = r) kY b Z
  have eYX := ex_card (c := c) (b = r) kY b X
  have B := nz_budget (c.uu 3 X) (c.uu 3 Y) (c.uu 3 Z) kX kY _ _ _ (c.sig X) (c.sig Y) (c.sig Z)
    (c.ee X) (c.ee Y) (c.ee Z) a b c₀ m (c.cc X c₀ m).card (c.cc Y c₀ m).card
    (EXY.card) (EXZ.card) ((c.ex (b = r) kY b X).card) (EYZ.card)
    ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    ⟨hS.e_nonneg X, hS.e_nonneg Y, hS.e_nonneg Z⟩
    ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩ (by omega)
    UB (by linarith) tX tY (by linarith) (by linarith) (by linarith)
  have hkX := hRX.le_q; have hkY := hRY.le_q; have hkX0 := hRX.nonneg; have hkY0 := hRY.nonneg
  have hkXm : kX ≤ m := by omega
  have hkYm : kY ≤ m := by omega
  have hs0 : (0 : ℤ) ≤ m - (c.cc X c₀ m).card - (c.cc Y c₀ m).card := by omega
  -- the class bounds
  have xX : ((c.cc X c₀ m).card : ℤ) ≤ m - kX + (EXY.card + EXZ.card) + 1 := by
    rcases haX with h | h
    · have := cc_le_of_eq X (by omega) hqm (show c.RowO X c₀ kX by rw [← h]; exact hRX)
      have : (0 : ℤ) ≤ EXY.card + EXZ.card := by positivity
      omega
    · have hne : a = r := h
      rw [if_pos hne] at eXY eXZ
      have hk1 : 1 ≤ kX := by
        by_contra h0; push Not at h0
        have : kX = 0 := by omega
        have : EXY.card = 0 := by
          have := lA_lB (c := c) kX a Y (by omega); have := Int.natCast_nonneg (c.lB kX a Y).card; omega
        have : EXZ.card = 0 := by
          have := lA_lB (c := c) kX a Z (by omega); have := Int.natCast_nonneg (c.lB kX a Z).card; omega
        have : ((c.cc X c₀ m).card : ℤ) ≤ m := by have := Int.natCast_nonneg (c.cc Y c₀ m).card; omega
        omega
      have := cc_le_of_r X Y Z hXY hXZ hYZ hqm (by rw [← hne]; omega) hl0
        (show c.RowO X r kX by rw [← hne]; exact hRX) hk1 (by
          have : (0 : ℤ) ≤ EYZ.card + (c.ex (b = r) kY b X).card := by positivity
          rw [← hne, ← eXY, ← eXZ]; linarith)
      rw [← hne] at this; linarith
  have xY : ((c.cc Y c₀ m).card : ℤ) ≤ m - kY + ((c.ex (b = r) kY b X).card + EYZ.card) + 1 := by
    rcases haY with h | h
    · have := cc_le_of_eq Y (by omega) hqm (show c.RowO Y c₀ kY by rw [← h]; exact hRY)
      have : (0 : ℤ) ≤ (c.ex (b = r) kY b X).card + EYZ.card := by positivity
      omega
    · have hne : b = r := h
      rw [if_pos hne] at eYX eYZ
      have hk1 : 1 ≤ kY := by
        by_contra h0; push Not at h0
        have : kY = 0 := by omega
        have : (c.ex (b = r) kY b X).card = 0 := by
          have := lA_lB (c := c) kY b X (by omega); have := Int.natCast_nonneg (c.lB kY b X).card; omega
        have : EYZ.card = 0 := by
          have := lA_lB (c := c) kY b Z (by omega); have := Int.natCast_nonneg (c.lB kY b Z).card; omega
        have : ((c.cc Y c₀ m).card : ℤ) ≤ m := by have := Int.natCast_nonneg (c.cc X c₀ m).card; omega
        omega
      have := cc_le_of_r Y X Z hXY.symm hYZ hXZ hqm (by rw [← hne]; omega) hl0
        (show c.RowO Y r kY by rw [← hne]; exact hRY) hk1 (by
          have : (0 : ℤ) ≤ EXY.card + EXZ.card := by positivity
          rw [← hne, ← eYX, ← eYZ]; linarith)
      rw [← hne] at this; linarith
  exact nz_final kX kY a b c₀ m (c.cc X c₀ m).card (c.cc Y c₀ m).card (EXY.card + EXZ.card)
    ((c.ex (b = r) kY b X).card + EYZ.card) ha1 hb1 hc1 (by positivity) (by positivity) (by omega)
    (by linarith) (by omega) (by omega) xX xY

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- **THREERESIDUES l.137–153**: two active rows against an inactive side with `o_Z ≠ 0` and
`3 ∤ q` are impossible. -/
theorem inact_nz (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (hq : 0 < c.q)
    (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) (hoZ : c.oo 3 Z ≠ 0) (h3q : ¬ (3 : ℤ) ∣ c.q)
    {kX kY : ℤ} (hRX : c.RowO X (c.oo 3 X) kX) (hRY : c.RowO Y (c.oo 3 Y) kY)
    (hZ : c.InactO Z (c.oo 3 Z)) : False := by
  have hc0 := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) Z
  have hc3 := oo_lt (c := c) Z
  have ha0 := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) X
  have ha3 := oo_lt (c := c) X
  have hb0 := oo_nonneg (c := c) (by norm_num : (0:ℤ) < 3) Y
  have hb3 := oo_lt (c := c) Y
  have h1 : c.q % 3 ≠ 0 := fun h => h3q (Int.dvd_of_emod_eq_zero h)
  have h2 : (c.q - c.oo 3 Z - 0) % 3 ≠ 0 := fun h =>
    hZ 0 (c.zero_mem Z) hq.le (Int.dvd_of_emod_eq_zero h)
  have hc12 : c.oo 3 Z = 1 ∨ c.oo 3 Z = 2 := by omega
  obtain ⟨m, hqm, r, l, hr, hl, hl0, hl1⟩ : ∃ m, c.q = 3 * m + 2 * c.oo 3 Z - 3 ∧ ∃ r l,
      c.oo 3 Z + r = 3 ∧ 2 * r = c.oo 3 Z + 3 * l ∧ 0 ≤ l ∧ l ≤ 1 := by
    rcases hc12 with h | h
    · exact ⟨(c.q + 1) / 3, by omega, 2, 1, by omega, by omega, by omega, by omega⟩
    · exact ⟨(c.q - 1) / 3, by omega, 1, 0, by omega, by omega, by omega, by omega⟩
  have hm : 0 ≤ m := by omega
  by_cases hX0 : c.oo 3 X = 0
  · rw [hX0] at hRX
    exact inact_nz_zero hN hdiv hS hq X Y Z hXY hXZ hYZ hm (by omega) hqm hRX hRY hZ hX0
  by_cases hY0 : c.oo 3 Y = 0
  · rw [hY0] at hRY
    exact inact_nz_zero hN hdiv hS hq Y X Z hXY.symm hYZ hXZ hm (by omega) hqm hRY hRX hZ hY0
  exact inact_nz_main hN hdiv hS hq X Y Z hXY hXZ hYZ hm (by omega) hqm hr hl hl0 hl1 hRX hRY hZ
    (by omega) (by omega)

end LiftCfg

end BridgePlan.HalfA
