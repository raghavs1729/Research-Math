import P.Bridge.HalfB.Half2

/-!
# Block `HalfB`: the half turn, Lemma w8b-six (helpers)

w8b-s5.tex, Lemma w8b-six, in deficit form ("every set meets both others": `m_X < t_Y` for all
`X ≠ Y`). Helpers:
* `pair_nums`: Lemma w8b-pair (c): the three numbers `n₁ = P_X − ρ_Y − h_Z + 1`,
  `n₂ = P_X − ρ_Z − h_Y + 1`, `n₃ = m_X + 1 − h_Y − h_Z + ρ_Y + ρ_Z` are nonnegative with sum
  `g_X = 3h_X − U + 1 − σ_X − (a − a_X) − e_X − d_Y − d_Z`.
* `outcome`: when `n₁ = n₂ = 0`: `H_Y, H_Z` progressions from `0` with one step, or `H_Y = H_Z` with
  `ρ_Y = ρ_Z = 1`.
* `np_three`: three progressions from `0` with one step contradict `S5.np` (Lemma w8b-tips).
* `rho_diff`: `n₂ = n₃ = 0`, `h_Y = h_Z`, `ρ_Z = ρ_Y + 1` is impossible (step `1`).
* `holes_eq`: when `n₁ = 0`, the holes of `X` in `[0, N − m_X]` are `H_Z + R_Y − m_X`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config APz

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

theorem fin3_cases {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (i : Fin 3) :
    i = X ∨ i = Y ∨ i = Z := by
  fin_cases i <;> fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp_all

namespace S5

variable (hS : S5 K N)
include hS

/-- **Lemma w8b-pair (c)**: the three numbers. -/
theorem pair_nums {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hY : K.m X < K.t N Y) (hZ : K.m X < K.t N Z) :
    0 ≤ K.P N X - cnt (K.H N Y) (K.m X) - K.h N Z + 1 ∧
    0 ≤ K.P N X - cnt (K.H N Z) (K.m X) - K.h N Y + 1 ∧
    0 ≤ K.m X + 1 - K.h N Y - K.h N Z + cnt (K.H N Y) (K.m X) + cnt (K.H N Z) (K.m X) ∧
    (K.P N X - cnt (K.H N Y) (K.m X) - K.h N Z + 1) + (K.P N X - cnt (K.H N Z) (K.m X) - K.h N Y + 1)
      + (K.m X + 1 - K.h N Y - K.h N Z + cnt (K.H N Y) (K.m X) + cnt (K.H N Z) (K.m X)) =
      3 * K.h N X - K.U N + 1 - K.sg X - (K.Ap N - K.Pp N X) - K.e X - K.d N Y - K.d N Z := by
  have c1 := hS.pair_cd hXZ hYZ.symm hXY hY
  have c2 := hS.pair_cd hXY hYZ hXZ hZ
  have l := hS.pair_low hXY hYZ hXZ
  have hm := hS.m_eq' hXY hYZ hXZ
  have fX := five_a hS.hc X
  have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
    have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
  have hSg : Sg (K := K) = K.sg X + K.sg Y + K.sg Z := by
    have := sum3 (fun i => K.sg i) hXY hYZ hXZ; simp only [Sg]; linarith
  refine ⟨by linarith, by linarith, by linarith, by rw [hU]; linarith⟩

/-- When `n₁ = n₂ = 0`. -/
theorem outcome {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hY : K.m X < K.t N Y) (hZ : K.m X < K.t N Z)
    (h1 : K.P N X = cnt (K.H N Y) (K.m X) + K.h N Z - 1)
    (h2 : K.P N X = cnt (K.H N Z) (K.m X) + K.h N Y - 1) :
    (∃ g > 0, K.H N Y = ap 0 g (K.H N Y).card ∧ K.H N Z = ap 0 g (K.H N Z).card) ∨
      (K.H N Y = K.H N Z ∧ cnt (K.H N Y) (K.m X) = 1 ∧ cnt (K.H N Z) (K.m X) = 1) := by
  have hn := hS.n_nn
  have r1 := Primary.cnt_pos (t_mem (K := K) hn Y) hY
  have r2 := Primary.cnt_pos (t_mem (K := K) hn Z) hZ
  by_cases hr : 2 ≤ cnt (K.H N Y) (K.m X) ∨ 2 ≤ cnt (K.H N Z) (K.m X)
  · exact Or.inl (hS.pair_c_ap hXY hYZ hXZ hY hZ h1 h2 hr)
  · push Not at hr
    exact Or.inr ⟨hS.pair_c_one hXY hYZ hXZ hY hZ h1 h2 (by omega) (by omega), by omega, by omega⟩

/-- Three progressions from `0` with one step contradict Lemma w8b-tips. -/
theorem np_three {g : ℤ} (hg : 0 < g) (h : ∀ i, K.H N i = ap 0 g (K.H N i).card) : False := by
  apply hS.np g (by omega)
  intro i v
  rw [h i, mem_ap0 hg]
  rfl

/-- Two pairs of progressions sharing a set of at least two elements. -/
theorem np_two {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) {g g' : ℤ} (hg : 0 < g)
    (hg' : 0 < g') (hX : K.H N X = ap 0 g (K.H N X).card) (hY : K.H N Y = ap 0 g (K.H N Y).card)
    (hY' : K.H N Y = ap 0 g' (K.H N Y).card) (hZ : K.H N Z = ap 0 g' (K.H N Z).card) : False := by
  have h2 : 2 ≤ (K.H N Y).card := by have := hS.h_two Y; simp only [Config.h] at this; omega
  have : g = g' := ap_step_eq hg hg' h2 (by rw [← hY, ← hY'])
  subst this
  apply hS.np_three hg
  intro i
  rcases fin3_cases hXY hYZ hXZ i with rfl | rfl | rfl
  · exact hX
  · exact hY
  · exact hZ

/-- `ρ_Z = ρ_Y + 1` with `n₂ = n₃ = 0` and `h_Y = h_Z` is impossible. -/
theorem rho_diff {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hY : K.m X < K.t N Y) (hZ : K.m X < K.t N Z) (hh : K.h N Y = K.h N Z)
    (hρ : cnt (K.H N Z) (K.m X) = cnt (K.H N Y) (K.m X) + 1)
    (h2 : K.P N X = cnt (K.H N Z) (K.m X) + K.h N Y - 1)
    (h3 : K.m X + 1 = K.h N Y + K.h N Z - cnt (K.H N Y) (K.m X) - cnt (K.H N Z) (K.m X)) :
    False := by
  classical
  have hn := hS.n_nn
  have r1 := Primary.cnt_pos (t_mem (K := K) hn Y) hY
  obtain ⟨-, c2⟩ := hS.sums_eq hXZ hYZ.symm hXY hZ h2
  set RZ := (K.H N Z).filter (fun w => K.m X < w)
  have eRZ : (RZ.card : ℤ) = cnt (K.H N Z) (K.m X) := rfl
  have hY2 := hS.h_two Y
  have hhY : K.h N Y = ((K.H N Y).card : ℤ) := rfl
  obtain ⟨d, hd, a0, b0, hHY, -⟩ := ap_of_common (K.H N Y) RZ (by omega) (by omega) (by omega)
  have hHY0 := ap_zero hd hHY (zero_mem_H hn Y) (fun w hw => H_nonneg hw)
  -- the elements of `H_Y` at most `m_X`
  set Lo := (K.H N Y).filter (fun w => ¬ K.m X < w) with hLo
  set k : ℕ := Lo.card with hk
  have hkc : (k : ℤ) + cnt (K.H N Y) (K.m X) = K.h N Y := by
    have := card_filter_add_card_filter_not (s := K.H N Y) (fun w => K.m X < w)
    unfold cnt; simp only [Config.h, hk, hLo]; push_cast; omega
  have hk2 : 2 ≤ (k : ℤ) := by
    have := hS.m_pos X
    omega
  -- `d (k − 1) ≤ m_X`
  have hle : d * ((k : ℤ) - 1) ≤ K.m X := by
    by_contra hc; push Not at hc
    have hs : Lo ⊆ ap 0 d (k - 1) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
      rw [hHY0] at hw1
      obtain ⟨j, hj, rfl⟩ := mem_ap.1 hw1
      refine mem_ap.2 ⟨j, ?_, rfl⟩
      by_contra hj'; push Not at hj'
      have : ((k - 1 : ℕ) : ℤ) ≤ j := by exact_mod_cast hj'
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at this
      have : d * ((k : ℤ) - 1) ≤ d * j := mul_le_mul_of_nonneg_left this hd.le
      push Not at hw2; linarith
    have := card_le_card hs
    rw [card_ap hd] at this
    omega
  have hmem : d * ((k : ℤ) - 1) ∈ K.H N Y := by
    rw [hHY0]; exact mem_ap.2 ⟨k - 1, by omega, by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring⟩
  have hne : d * ((k : ℤ) - 1) ≠ K.m X := by
    intro h
    exact hS.FFp hXY hYZ hXZ (mem_add.2 ⟨_, hmem, 0, zero_mem_H hn Z, by rw [h]; ring⟩)
  have hd1 : d = 1 := by
    have : d * ((k : ℤ) - 1) < 2 * ((k : ℤ) - 1) := by omega
    have : d < 2 := lt_of_mul_lt_mul_right this (by omega)
    omega
  subst hd1
  -- `m_X ∈ H_Y`
  have : K.m X ∈ K.H N Y := by
    rw [hHY0]
    have := le_t (K := K) (t_mem hn Y) 
    have ht : K.t N Y ∈ ap 0 1 (K.H N Y).card := by rw [← hHY0]; exact t_mem hn Y
    obtain ⟨j, hj, hj'⟩ := mem_ap.1 ht
    have hm0 := hS.m_pos X
    exact mem_ap.2 ⟨(K.m X).toNat, by omega, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  exact hS.FFp hXY hYZ hXZ (mem_add.2 ⟨_, this, 0, zero_mem_H hn Z, by ring⟩)

/-- When `n₁ = 0`, every hole of `X` in `[0, N − m_X]` is a sum of `H_Z + R_Y` minus `m_X`. -/
theorem holes_eq {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hY : K.m X < K.t N Y) (h1 : K.P N X = cnt (K.H N Y) (K.m X) + K.h N Z - 1) (w : ℤ)
    (hw0 : 0 ≤ w) (hwN : w ≤ N - K.m X) :
    w ∉ K.S X ↔ w + K.m X ∈ K.H N Z + (K.H N Y).filter (fun v => K.m X < v) := by
  classical
  obtain ⟨e1, c1⟩ := hS.sums_eq hXY hYZ hXZ hY h1
  have hsub : ((K.H N Y + K.H N Z).filter (fun s => K.m X < s)).image (fun s => s - K.m X) ⊆
      (Icc 0 (N - K.m X)) \ K.S X := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
    have hs1' : s ∈ K.FF N X := by rw [K.FF_eq N hXY hYZ hXZ]; exact hs1
    have := FF_le hS.hc hs1'
    exact mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, FF_hole hs1'⟩
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injective _ sub_left_injective, ← e1]
    have : ((Icc 0 (N - K.m X) \ K.S X).card : ℤ) = K.P N X := rfl
    have : ((K.H N Z + (K.H N Y).filter (fun v => K.m X < v)).card : ℤ) ≥
      ((Icc 0 (N - K.m X) \ K.S X).card : ℤ) := by omega
    exact_mod_cast this)
  rw [e1]
  constructor
  · intro hw
    have : w ∈ ((K.H N Y + K.H N Z).filter (fun s => K.m X < s)).image (fun s => s - K.m X) := by
      rw [heq]; exact mem_sdiff.2 ⟨mem_Icc.2 ⟨hw0, hwN⟩, hw⟩
    obtain ⟨s, hs, hse⟩ := mem_image.1 this
    rwa [show w + K.m X = s by omega]
  · intro hs
    have : w ∈ ((K.H N Y + K.H N Z).filter (fun s => K.m X < s)).image (fun s => s - K.m X) :=
      mem_image.2 ⟨_, hs, by ring⟩
    rw [heq] at this
    exact (mem_sdiff.1 this).2

end S5

end BridgePlan.HalfB
