import P.Bridge.HalfB.FiveF

/-!
# Block `HalfB`: Lemma w8b-oneside (one set with outliers), finite form

w8b-s4.tex, Lemma w8b-oneside. In a lifted extremal failure let the sides `Y, Z` have only core points
(`4y ≤ p + 4w`) and high points (`y ≥ L − w`), let `x ∈ X` lie in `[(1/4 + 2a/p)p − w, (1/2 − 2a/p)p + w]`
with no point of `X` in `(x, x + w]` (`x` is the largest outlier), `|2L − p| ≤ 2w`, `|q| ≤ w`,
`8w < a`. Then `(X ∖ {x}, Y ∪ {w_Y}, Z ∪ {w_Z})` with `w_Y = p + q − x − L_Z`, `w_Z = p + q − x − L_Y`
still avoids the forbidden lift, which (I6) (`exch_contra`, from B1's `no_earlier_containing_two`)
excludes.
-/

open Finset LowDensity

namespace BridgePlan.HalfB

variable {p : ℕ} [Fact p.Prime]

/-- The arithmetic of the claim: a forbidden sum would use `x' ∈ X ∖ {x}`. -/
theorem oneside_arith {p q w a x LX LY LZ x' y z k : ℤ} (hw : 0 ≤ w) (ha : 8 * w < a)
    (hLX : |2 * LX - p| ≤ 2 * w) (hLY : |2 * LY - p| ≤ 2 * w) (hLZ : |2 * LZ - p| ≤ 2 * w)
    (hq : |q| ≤ w) (hx1 : p + 8 * a - 4 * w ≤ 4 * x) (hx2 : 2 * x ≤ p - 4 * a + 2 * w)
    (hx'0 : 0 ≤ x') (hx'L : x' ≤ LX) (hx'ne : x' ≠ x) (hmax : x < x' → x + w < x')
    -- `y` is an element of `Y` (core or high) or `w_Y`; `z` likewise
    (hy : (0 ≤ y ∧ y ≤ LY ∧ (4 * y ≤ p + 4 * w ∨ LY - w ≤ y) ∧ y ≠ p + q - x - LZ) ∨
      y = p + q - x - LZ)
    (hz : (0 ≤ z ∧ z ≤ LZ ∧ (4 * z ≤ p + 4 * w ∨ LZ - w ≤ z) ∧ z ≠ p + q - x - LY) ∨
      z = p + q - x - LY)
    (hnew : y = p + q - x - LZ ∨ z = p + q - x - LY) (hk : x' + y + z - q = p * k) : False := by
  rw [abs_le] at hLX hLY hLZ hq
  have hp : 0 < p := by omega
  rcases hy with ⟨y0, yL, hy | hy, yne⟩ | hy <;> rcases hz with ⟨z0, zL, hz | hz, zne⟩ | hz <;>
    (try (rcases hnew with h | h <;> omega)) <;>
    (rcases (show k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with hk' | hk' | hk' | hk'
     · have : p * k ≤ p * (-1) := mul_le_mul_of_nonneg_left hk' hp.le
       omega
     · subst hk'; omega
     · subst hk'
       rcases lt_trichotomy x x' with h | h | h
       · have := hmax h; omega
       · omega
       · omega
     · have : p * 2 ≤ p * k := mul_le_mul_of_nonneg_left hk' hp.le
       omega)

/-- **Lemma w8b-oneside**, finite form. -/
theorem oneside [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    {w a x : ℤ} (hw : 0 ≤ w) (ha : 8 * w < a) (hL : ∀ i, |2 * c.L i - p| ≤ 2 * w) (hq : |c.q| ≤ w)
    (hYc : ∀ y ∈ c.S Y, 4 * y ≤ p + 4 * w ∨ c.L Y - w ≤ y)
    (hZc : ∀ z ∈ c.S Z, 4 * z ≤ p + 4 * w ∨ c.L Z - w ≤ z)
    (hx : x ∈ c.S X) (hx1 : p + 8 * a - 4 * w ≤ 4 * x) (hx2 : 2 * x ≤ p - 4 * a + 2 * w)
    (hmax : ∀ x' ∈ c.S X, x < x' → x + w < x') : False := by
  have hLX := hL X; have hLY := hL Y; have hLZ := hL Z
  have hLX' := hLX; have hLY' := hLY; have hLZ' := hLZ; have hq' := hq
  rw [abs_le] at hLX' hLY' hLZ' hq'
  set wY := (p : ℤ) + c.q - x - c.L Z with hwY
  set wZ := (p : ℤ) + c.q - x - c.L Y with hwZ
  -- `w_Y ∉ Y`, `w_Z ∉ Z`
  have hxb := c.sub X x hx
  have notY : wY ∉ c.S Y := by
    intro hy
    exact c.toConfig.avoid_perm hXY hYZ hXZ hx hy (c.L_mem Z) ⟨1, by rw [hwY]; simp only [HalfAI.LiftCfg.toConfig]; ring⟩
  have notZ : wZ ∉ c.S Z := by
    intro hz
    exact c.toConfig.avoid_perm hXY hYZ hXZ hx (c.L_mem Y) hz ⟨1, by rw [hwZ]; simp only [HalfAI.LiftCfg.toConfig]; ring⟩
  have hcard : 2 ≤ (c.S X).card := by
    have h0 := c.zero_mem X
    have hne : x ≠ 0 := by omega
    calc 2 = ({0, x} : Finset ℤ).card := by rw [card_pair hne.symm]
      _ ≤ (c.S X).card := card_le_card (by
          intro v hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact h0
          · exact hx)
  apply exch_contra h c hl hYZ hXZ.symm hXY.symm (z0 := x) hx hcard notY (by omega) (by omega) notZ
    (by omega) (by omega)
  intro x' hx' hx'ne y hy z hz ⟨k, hk⟩
  have hx'b := c.sub X x' hx'
  rcases hy with hy | rfl <;> rcases hz with hz | rfl
  · -- an old triple
    exact c.toConfig.avoid_perm hXY hYZ hXZ hx' hy hz ⟨k, by simp only [HalfAI.LiftCfg.toConfig]; linarith⟩
  · have hyb := c.sub Y y hy
    exact oneside_arith (q := c.q) (x := x) (LX := c.L X) (LY := c.L Y) (LZ := c.L Z) (k := k) hw ha
      hLX hLY hLZ hq hx1 hx2 hx'b.1 hx'b.2 hx'ne (hmax x' hx')
      (Or.inl ⟨hyb.1, hyb.2, hYc y hy, fun e => notY (by rw [hwY, ← e]; exact hy)⟩) (Or.inr rfl) (Or.inr rfl) (by linarith)
  · have hzb := c.sub Z z hz
    exact oneside_arith (q := c.q) (x := x) (LX := c.L X) (LY := c.L Y) (LZ := c.L Z) (k := k) hw ha
      hLX hLY hLZ hq hx1 hx2 hx'b.1 hx'b.2 hx'ne (hmax x' hx') (Or.inr rfl)
      (Or.inl ⟨hzb.1, hzb.2, hZc z hz, fun e => notZ (by rw [hwZ, ← e]; exact hz)⟩) (Or.inl rfl) (by linarith)
  · exact oneside_arith (q := c.q) (x := x) (LX := c.L X) (LY := c.L Y) (LZ := c.L Z) (k := k) hw ha
      hLX hLY hLZ hq hx1 hx2 hx'b.1 hx'b.2 hx'ne (hmax x' hx') (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
      (by linarith)

end BridgePlan.HalfB
