import P.Bridge.Contact.Grid

/-!
# §8 part B2a: the grid data from closeness data at one prime

`CloseData p`: normalized sides `Y q ⊆ ZMod p` whose points have integer lifts `z` with `4z/p` within
`δ` of one of the intervals `I_k = [kε, kε + w_k]`, which come within `δ` of both ends of every
`I_k`, and which contain every residue with `4z/p` in the middle half of `I_k` (full interiors).
For small `δ` and large `p` this gives a `GridData p` (integer lifts `L q k`, cuts at the middles),
hence a contradiction by `GridData.false`.
-/

open Finset LowDensity

namespace BridgePlan.Contact

set_option linter.unusedSectionVars false

/-- closeness data at one prime -/
structure CloseData (p : ℕ) [Fact p.Prime] where
  Y : Fin 3 → Finset (ZMod p)
  ε : ℤ
  w : Fin 3 → ℝ
  δ : ℝ
  hε : ε = 1 ∨ ε = -1
  wpos : ∀ k, 0 < w k
  wsum : w 0 + w 1 + w 2 = 1
  wneg : ε = -1 → 2 * w 0 + w 1 = 1 ∧ w 1 + 2 * w 2 = 1
  δpos : 0 < δ
  δsmall : ∀ k, 16 * δ ≤ w k
  δsep : ∀ k, 4 * δ < 1 - w k
  pbig : ∀ k, 64 ≤ w k * p
  adm : Admissible (Y 0) (Y 1) (Y 2)
  r2 : 2 ≤ trioR (Y 0) (Y 1) (Y 2)
  near : ∀ q, ∀ a ∈ Y q, ∃ k : Fin 3, ∃ z : ℤ, (z : ZMod p) = a ∧
    ((k : ℕ) * ε - δ) * p ≤ 4 * (z : ℝ) ∧ 4 * (z : ℝ) ≤ ((k : ℕ) * ε + w k + δ) * p
  dense0 : ∀ q (k : Fin 3), ∃ z : ℤ, (z : ZMod p) ∈ Y q ∧ |4 * (z : ℝ) - (k : ℕ) * ε * p| ≤ δ * p
  dense1 : ∀ q (k : Fin 3), ∃ z : ℤ, (z : ZMod p) ∈ Y q ∧
    |4 * (z : ℝ) - ((k : ℕ) * ε + w k) * p| ≤ δ * p
  full : ∀ q (k : Fin 3) (z : ℤ), ((k : ℕ) * ε + w k / 4) * p ≤ 4 * (z : ℝ) →
    4 * (z : ℝ) ≤ ((k : ℕ) * ε + 3 * w k / 4) * p → (z : ZMod p) ∈ Y q

namespace CloseData

variable {p : ℕ} [Fact p.Prime] (D : CloseData p)

omit D in
lemma p_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

lemma w_lt_one (k : Fin 3) : D.w k < 1 := by
  have := D.wpos 0; have := D.wpos 1; have := D.wpos 2; have := D.wsum
  fin_cases k <;> simp <;> linarith

/-- the integer lifts of side `q` near `I_k` -/
noncomputable def L (q k : Fin 3) : Finset ℤ :=
  (Finset.Icc ⌈((k : ℕ) * D.ε - D.δ) * p / 4⌉ ⌊((k : ℕ) * D.ε + D.w k + D.δ) * p / 4⌋).filter
    (fun z => (z : ZMod p) ∈ D.Y q)

lemma mem_L {q k : Fin 3} {z : ℤ} : z ∈ D.L q k ↔ (z : ZMod p) ∈ D.Y q ∧
    ((k : ℕ) * D.ε - D.δ) * p ≤ 4 * (z : ℝ) ∧ 4 * (z : ℝ) ≤ ((k : ℕ) * D.ε + D.w k + D.δ) * p := by
  simp only [L, Finset.mem_filter, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, by linarith, by linarith⟩
  · rintro ⟨h3, h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- the cut -/
noncomputable def c (k : Fin 3) : ℤ := ⌊((k : ℕ) * D.ε + D.w k / 2) * p / 4⌋

lemma c_bounds (k : Fin 3) : ((k : ℕ) * D.ε + D.w k / 2) * p - 4 < 4 * (D.c k : ℝ) ∧
    4 * (D.c k : ℝ) ≤ ((k : ℕ) * D.ε + D.w k / 2) * p := by
  have h1 := Int.floor_le (((k : ℕ) * D.ε + D.w k / 2) * p / 4)
  have h2 := Int.lt_floor_add_one (((k : ℕ) * D.ε + D.w k / 2) * p / 4)
  simp only [c]
  constructor <;> linarith

lemma c_mem (q k : Fin 3) : D.c k ∈ D.L q k := by
  obtain ⟨h1, h2⟩ := D.c_bounds k
  have hp := D.pbig k
  have hw := D.wpos k
  have hδ := D.δpos
  have hpp : (0 : ℝ) < p := p_pos
  rw [mem_L]
  refine ⟨D.full q k _ (by nlinarith) (by nlinarith), by nlinarith, by nlinarith⟩

lemma sep_arith {d a b δ : ℝ} {j : ℤ} (ha : a < 1) (hb : b < 1) (hδ0 : 0 < δ) (hδ : 4 * δ < 1 - a)
    (hδ' : 4 * δ < 1 - b) (h1 : d - a - 2 * δ ≤ 4 * j) (h2 : 4 * j ≤ d + b + 2 * δ)
    (hd : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2) : j = 0 ∧ d = 0 := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith
  · subst hj
    refine ⟨rfl, ?_⟩
    simp at h1 h2
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> linarith

lemma inj (q k k' : Fin 3) (z z' : ℤ) (hz : z ∈ D.L q k) (hz' : z' ∈ D.L q k')
    (he : (z : ZMod p) = z') : k = k' ∧ z = z' := by
  rw [mem_L] at hz hz'
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z z' p).1 he
  have hpp : (0 : ℝ) < p := p_pos
  have hjr : (z' : ℝ) - z = p * j := by exact_mod_cast hj
  set d : ℝ := ((k' : ℕ) - (k : ℕ)) * D.ε
  have h1 : d - D.w k - 2 * D.δ ≤ 4 * j := by
    have : (d - D.w k - 2 * D.δ) * p ≤ (4 * j) * p := by
      simp only [d]; nlinarith [hz.2.1, hz.2.2, hz'.2.1, hz'.2.2]
    exact le_of_mul_le_mul_right this hpp
  have h2 : 4 * j ≤ d + D.w k' + 2 * D.δ := by
    have : (4 * j) * p ≤ (d + D.w k' + 2 * D.δ) * p := by
      simp only [d]; nlinarith [hz.2.1, hz.2.2, hz'.2.1, hz'.2.2]
    exact le_of_mul_le_mul_right this hpp
  have hd : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by
    simp only [d]
    rcases D.hε with h | h <;> rw [h] <;> fin_cases k <;> fin_cases k' <;> norm_num
  obtain ⟨hj0, hd0⟩ := sep_arith (D.w_lt_one k) (D.w_lt_one k') D.δpos (D.δsep k) (D.δsep k') h1 h2 hd
  have hε0 : (D.ε : ℝ) ≠ 0 := by rcases D.hε with h | h <;> rw [h] <;> norm_num
  have hkk : ((k' : ℕ) : ℝ) = (k : ℕ) := by
    have := mul_eq_zero.1 hd0
    rcases this with h | h
    · linarith
    · exact absurd h hε0
  refine ⟨Fin.ext (by exact_mod_cast hkk.symm), ?_⟩
  rw [hj0] at hj; simp at hj; linarith

lemma onto (q : Fin 3) (a : ZMod p) (ha : a ∈ D.Y q) : ∃ k, ∃ z ∈ D.L q k, (z : ZMod p) = a := by
  obtain ⟨k, z, hz, h1, h2⟩ := D.near q a ha
  exact ⟨k, z, D.mem_L.2 ⟨by rw [hz]; exact ha, h1, h2⟩, hz⟩

lemma lo_bounds (q k : Fin 3) :
    ((k : ℕ) * D.ε - D.δ) * p ≤ 4 * ((D.L q k).min' ⟨D.c k, D.c_mem q k⟩ : ℝ) ∧
    4 * ((D.L q k).min' ⟨D.c k, D.c_mem q k⟩ : ℝ) ≤ ((k : ℕ) * D.ε + D.δ) * p := by
  have hm := (D.mem_L.1 (Finset.min'_mem (D.L q k) ⟨D.c k, D.c_mem q k⟩))
  obtain ⟨z, hz, hz'⟩ := D.dense0 q k
  have hzL : z ∈ D.L q k := D.mem_L.2 ⟨hz, by rw [abs_le] at hz'; linarith [hz'.1],
    by rw [abs_le] at hz'; linarith [hz'.2, D.wpos k, show (0:ℝ) ≤ D.w k * p from
      mul_nonneg (D.wpos k).le p_pos.le]⟩
  have := Finset.min'_le (D.L q k) z hzL
  have : ((D.L q k).min' ⟨D.c k, D.c_mem q k⟩ : ℝ) ≤ z := by exact_mod_cast this
  rw [abs_le] at hz'
  exact ⟨hm.2.1, by linarith [hz'.2]⟩

lemma hi_bounds (q k : Fin 3) :
    ((k : ℕ) * D.ε + D.w k - D.δ) * p ≤ 4 * ((D.L q k).max' ⟨D.c k, D.c_mem q k⟩ : ℝ) ∧
    4 * ((D.L q k).max' ⟨D.c k, D.c_mem q k⟩ : ℝ) ≤ ((k : ℕ) * D.ε + D.w k + D.δ) * p := by
  have hm := (D.mem_L.1 (Finset.max'_mem (D.L q k) ⟨D.c k, D.c_mem q k⟩))
  obtain ⟨z, hz, hz'⟩ := D.dense1 q k
  have hwp : (0 : ℝ) ≤ D.w k * p := mul_nonneg (D.wpos k).le p_pos.le
  have hzL : z ∈ D.L q k := D.mem_L.2 ⟨hz, by rw [abs_le] at hz'; linarith [hz'.1],
    by rw [abs_le] at hz'; linarith [hz'.2]⟩
  have := Finset.le_max' (D.L q k) z hzL
  have : (z : ℝ) ≤ ((D.L q k).max' ⟨D.c k, D.c_mem q k⟩ : ℝ) := by exact_mod_cast this
  rw [abs_le] at hz'
  exact ⟨by linarith [hz'.1], hm.2.2⟩

lemma low (κ : Fin 3 → Fin 3) (n : ℤ)
    (hκ : D.ε * ((κ 0 : ℕ) + (κ 1 : ℕ) + (κ 2 : ℕ) : ℤ) = 4 * n) (q : Fin 3) :
    n * p - ∑ q', (D.L q' (κ q')).min' ⟨D.c (κ q'), D.c_mem q' (κ q')⟩ ≤
      D.c (κ q) - (D.L q (κ q)).min' ⟨D.c (κ q), D.c_mem q (κ q)⟩ := by
  have hpp : (0 : ℝ) < p := p_pos
  have b0 := D.lo_bounds 0 (κ 0)
  have b1 := D.lo_bounds 1 (κ 1)
  have b2 := D.lo_bounds 2 (κ 2)
  have bq := D.lo_bounds q (κ q)
  have hc := D.c_bounds (κ q)
  have hδp : 16 * (D.δ * p) ≤ D.w (κ q) * p := by nlinarith [D.δsmall (κ q)]
  have hwp := D.pbig (κ q)
  have hκr : (D.ε : ℝ) * ((κ 0 : ℕ) + (κ 1 : ℕ) + (κ 2 : ℕ)) = 4 * n := by exact_mod_cast hκ
  rw [Fin.sum_univ_three]
  have : (4 : ℝ) * ((n * p - ((D.L 0 (κ 0)).min' ⟨D.c (κ 0), D.c_mem 0 (κ 0)⟩ +
      (D.L 1 (κ 1)).min' ⟨D.c (κ 1), D.c_mem 1 (κ 1)⟩ + (D.L 2 (κ 2)).min' ⟨D.c (κ 2), D.c_mem 2 (κ 2)⟩)
      : ℤ) : ℝ) ≤ 4 * ((D.c (κ q) - (D.L q (κ q)).min' ⟨D.c (κ q), D.c_mem q (κ q)⟩ : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast (le_of_mul_le_mul_left this (by norm_num : (0 : ℝ) < 4))

lemma up (κ : Fin 3 → Fin 3) (n : ℤ)
    (hκ : ∑ q, ((D.ε : ℝ) * (κ q : ℕ) + D.w (κ q)) = 4 * n) (q : Fin 3) :
    -(n * p) + ∑ q', (D.L q' (κ q')).max' ⟨D.c (κ q'), D.c_mem q' (κ q')⟩ ≤
      (D.L q (κ q)).max' ⟨D.c (κ q), D.c_mem q (κ q)⟩ - D.c (κ q) := by
  have hpp : (0 : ℝ) < p := p_pos
  have b0 := D.hi_bounds 0 (κ 0)
  have b1 := D.hi_bounds 1 (κ 1)
  have b2 := D.hi_bounds 2 (κ 2)
  have bq := D.hi_bounds q (κ q)
  have hc := D.c_bounds (κ q)
  have hδp : 16 * (D.δ * p) ≤ D.w (κ q) * p := by nlinarith [D.δsmall (κ q)]
  rw [Fin.sum_univ_three] at hκ ⊢
  have : (4 : ℝ) * ((-(n * p) + ((D.L 0 (κ 0)).max' ⟨D.c (κ 0), D.c_mem 0 (κ 0)⟩ +
      (D.L 1 (κ 1)).max' ⟨D.c (κ 1), D.c_mem 1 (κ 1)⟩ + (D.L 2 (κ 2)).max' ⟨D.c (κ 2), D.c_mem 2 (κ 2)⟩)
      : ℤ) : ℝ) ≤ 4 * (((D.L q (κ q)).max' ⟨D.c (κ q), D.c_mem q (κ q)⟩ - D.c (κ q) : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast (le_of_mul_le_mul_left this (by norm_num : (0 : ℝ) < 4))

/-- the grid data of closeness data -/
noncomputable def toGrid : GridData p where
  Y := D.Y
  L := D.L
  c := D.c
  ε := D.ε
  w := D.w
  hε := D.hε
  wsum := D.wsum
  wneg := D.wneg
  adm := D.adm
  r2 := D.r2
  hc := D.c_mem
  mem := fun q k z hz => (D.mem_L.1 hz).1
  inj := D.inj
  onto := D.onto
  low := D.low
  up := D.up

/-- **closeness data do not exist** -/
theorem false (D : CloseData p) : False := GridData.false D.toGrid

end CloseData

end BridgePlan.Contact
