import P.Bridge.HalfB.Half3

/-!
# Block `HalfB`: the half turn, Lemma w8b-six

w8b-s5.tex, Lemma w8b-six: it is impossible that every set meets both others (`m_X < t_Y` for all
`X ≠ Y`), in the Stage 5 setting with `e = 0`.
* `eq_of_parts'`: two sides with the same `L`, the same points in the low window, the same interior
  and the same high deficits are equal.
* `six_h1`: counts `h, h, h + 1`; `six_out`: counts `h, h, h`, for one set `X`; `ap_kill`;
  `six_ident`: the identification when all `H` are equal; **`six`**.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config APz

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

namespace S5

variable (hS : S5 K N)
include hS

/-- Two sides with equal parts are equal. -/
theorem eq_of_parts' {Y Z : Fin 3} (hL : K.L Y = K.L Z)
    (hlow : ∀ s, 0 ≤ s → s ≤ N - K.m Y → (s ∈ K.S Y ↔ s ∈ K.S Z))
    (hV : ∀ w ∈ K.J N, w ∈ K.V N Y ↔ w ∈ K.V N Z) (hH : ∀ v, v ∈ K.H N Y ↔ v ∈ K.H N Z) :
    K.S Y = K.S Z := by
  have hQ := K.L_sub_Qs Y
  have hwin := hS.hc.Qs_ge
  ext s
  by_cases hs0 : 0 ≤ s ∧ s ≤ K.L Y
  swap
  · constructor
    · intro h; have := K.sub Y h; simp only [mem_Icc] at this; exact absurd this hs0
    · intro h; have := K.sub Z h; simp only [mem_Icc] at this; exact absurd ⟨this.1, by omega⟩ hs0
  obtain ⟨s0, sL⟩ := hs0
  by_cases c3 : s ≤ N - K.m Y
  · exact hlow s s0 c3
  by_cases c4 : s ≤ K.L Y - N - 1
  · have hJ : K.L Y - s ∈ K.J N := by simp only [Config.J, mem_Icc]; omega
    rw [← mem_V_iff s0 sL hJ, ← mem_V_iff (n := N) (i := Z) s0 (by omega)
      (by rw [← hL]; exact hJ), ← hL]
    exact hV _ hJ
  · have hnN : K.L Y - s ≤ N := by omega
    rw [← mem_H_iff' (n := N) s0 sL hnN, ← mem_H_iff' (n := N) (i := Z) s0 (by omega)
      (by rw [← hL]; exact hnN), ← hL]
    exact hH _

/-- Counts `h, h, h + 1`. -/
theorem six_h1 {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hall : ∀ V W : Fin 3, V ≠ W → K.m V < K.t N W) (hh : K.h N X = K.h N Y)
    (hZ : K.h N Z = K.h N X + 1) : False := by
  have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
    have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
  have nn : ∀ V : Fin 3, 0 ≤ K.sg V ∧ 0 ≤ K.e V ∧ 0 ≤ K.d N V ∧ K.Pp N V ≤ K.Ap N := fun V =>
    ⟨sg_nonneg hS.hc V, hS.e0 V, d_nonneg (K := K) N V, hS.Pp_le_Ap V⟩
  obtain ⟨a1, a2, a3, a4⟩ := hS.pair_nums hXY hYZ hXZ (hall _ _ hXY) (hall _ _ hXZ)
  obtain ⟨b1, b2, b3, b4⟩ := hS.pair_nums hXY.symm hXZ hYZ (hall _ _ hXY.symm) (hall _ _ hYZ)
  have := nn X; have := nn Y; have := nn Z
  have hcard : ∀ {V W : Fin 3}, K.h N V ≠ K.h N W → K.H N V ≠ K.H N W := fun h e => h (by
    simp only [Config.h]; rw [e])
  rcases hS.outcome hXY hYZ hXZ (hall _ _ hXY) (hall _ _ hXZ) (by linarith) (by linarith) with
    ⟨g, hg, hY1, hZ1⟩ | ⟨e, -, -⟩
  · rcases hS.outcome hXY.symm hXZ hYZ (hall _ _ hXY.symm) (hall _ _ hYZ) (by linarith)
      (by linarith) with ⟨g', hg', hX2, hZ2⟩ | ⟨e, -, -⟩
    · exact hS.np_two hYZ hXZ.symm hXY.symm hg hg' hY1 hZ1 hZ2 hX2
    · exact hcard (by omega) e
  · exact hcard (by omega) e

/-- Counts `h, h, h`: for one set `X`, `n₁ = n₂ = 0` and the outcome of Lemma w8b-pair (c). -/
theorem six_out {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hall : ∀ V W : Fin 3, V ≠ W → K.m V < K.t N W) (hhY : K.h N Y = K.h N X)
    (hhZ : K.h N Z = K.h N X) :
    K.P N X = cnt (K.H N Y) (K.m X) + K.h N Z - 1 ∧ K.P N X = cnt (K.H N Z) (K.m X) + K.h N Y - 1 ∧
    ((∃ g > 0, K.H N Y = ap 0 g (K.H N Y).card ∧ K.H N Z = ap 0 g (K.H N Z).card) ∨
      (K.H N Y = K.H N Z ∧ cnt (K.H N Y) (K.m X) = 1 ∧ cnt (K.H N Z) (K.m X) = 1)) := by
  have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
    have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
  obtain ⟨a1, a2, a3, a4⟩ := hS.pair_nums hXY hYZ hXZ (hall _ _ hXY) (hall _ _ hXZ)
  have := sg_nonneg hS.hc X; have := hS.e0 X; have := d_nonneg (K := K) N Y
  have := d_nonneg (K := K) N Z; have := hS.Pp_le_Ap X
  have hle : (K.P N X - cnt (K.H N Y) (K.m X) - K.h N Z + 1) +
      (K.P N X - cnt (K.H N Z) (K.m X) - K.h N Y + 1) +
      (K.m X + 1 - K.h N Y - K.h N Z + cnt (K.H N Y) (K.m X) + cnt (K.H N Z) (K.m X)) ≤ 1 := by
    rw [a4, hU]; linarith
  by_cases e1 : cnt (K.H N Z) (K.m X) = cnt (K.H N Y) (K.m X) + 1
  · exfalso
    exact hS.rho_diff hXY hYZ hXZ (hall _ _ hXY) (hall _ _ hXZ) (by omega) e1 (by omega) (by omega)
  by_cases e2 : cnt (K.H N Y) (K.m X) = cnt (K.H N Z) (K.m X) + 1
  · exfalso
    exact hS.rho_diff hXZ hYZ.symm hXY (hall _ _ hXZ) (hall _ _ hXY) (by omega) e2 (by omega)
      (by omega)
  have h1 : K.P N X = cnt (K.H N Y) (K.m X) + K.h N Z - 1 := by omega
  have h2 : K.P N X = cnt (K.H N Z) (K.m X) + K.h N Y - 1 := by omega
  exact ⟨h1, h2, hS.outcome hXY hYZ hXZ (hall _ _ hXY) (hall _ _ hXZ) h1 h2⟩

/-- A progression pair for `X` and any outcome for `Y` contradict Lemma w8b-tips. -/
theorem ap_kill {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) {g : ℤ} (hg : 0 < g)
    (hY : K.H N Y = ap 0 g (K.H N Y).card) (hZ : K.H N Z = ap 0 g (K.H N Z).card)
    (hout : (∃ g > 0, K.H N Z = ap 0 g (K.H N Z).card ∧ K.H N X = ap 0 g (K.H N X).card) ∨
      (K.H N Z = K.H N X)) : False := by
  rcases hout with ⟨g', hg', hZ', hX'⟩ | e
  · exact hS.np_two hYZ hXZ.symm hXY.symm hg hg' hY hZ hZ' hX'
  · apply hS.np_three hg
    intro i
    rcases fin3_cases hXY hYZ hXZ i with rfl | rfl | rfl
    · rw [← e]; exact hZ
    · exact hY
    · exact hZ

/-- The identification when all `H` are equal (counts `h, h, h`, all `ρ = 1`). -/
theorem six_ident {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hall : ∀ V W : Fin 3, V ≠ W → K.m V < K.t N W) (hH : K.H N Y = K.H N Z)
    (hm : K.m Y = K.m Z) (hdY : K.d N Y = 0) (hdZ : K.d N Z = 0) (heY : K.e Y = 0)
    (hY1 : K.P N Y = cnt (K.H N X) (K.m Y) + K.h N Z - 1)
    (hZ1 : K.P N Z = cnt (K.H N X) (K.m Z) + K.h N Y - 1) : False := by
  have hL : K.L Y = K.L Z := by have := K.L_sub_Qs Y; have := K.L_sub_Qs Z; omega
  have hlow : ∀ s, 0 ≤ s → s ≤ N - K.m Y → (s ∈ K.S Y ↔ s ∈ K.S Z) := by
    intro s h0 hs
    have e1 := hS.holes_eq hXY.symm hXZ hYZ (hall _ _ hXY.symm) hY1 s h0 hs
    have e2 := hS.holes_eq hXZ.symm hXY hYZ.symm (hall _ _ hXZ.symm) hZ1 s h0 (by omega)
    rw [← hm] at e2; rw [← hH] at e1
    constructor
    · intro h; by_contra h'; exact (e1.2 (e2.1 h')) h
    · intro h; by_contra h'; exact (e2.2 (e1.1 h')) h
  have hV : ∀ w ∈ K.J N, w ∈ K.V N Y ↔ w ∈ K.V N Z := by
    intro w hw
    rw [refl' (K := K) hYZ.symm hXY.symm hXZ.symm hdZ hw, refl' (K := K) hYZ hXZ.symm hXY.symm hdY hw]
  have hSS := hS.eq_of_parts' hL hlow hV (fun v => by rw [hH])
  exact hS.ident Y Z hYZ hSS (Or.inl heY)

/-- `m_Y = m_Z` in the identification of Lemma w8b-six. -/
theorem six_m {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hall : ∀ V W : Fin 3, V ≠ W → K.m V < K.t N W) (hhY : K.h N Y = K.h N X) (hhZ : K.h N Z = K.h N X)
    (rY1 : cnt (K.H N X) (K.m Y) = 1) (rY2 : cnt (K.H N Z) (K.m Y) = 1)
    (rZ1 : cnt (K.H N X) (K.m Z) = 1) (rZ2 : cnt (K.H N Y) (K.m Z) = 1)
    (pY : K.P N Y = cnt (K.H N X) (K.m Y) + K.h N Z - 1)
    (pY' : K.P N Y = cnt (K.H N Z) (K.m Y) + K.h N X - 1)
    (pZ : K.P N Z = cnt (K.H N X) (K.m Z) + K.h N Y - 1)
    (pZ' : K.P N Z = cnt (K.H N Y) (K.m Z) + K.h N X - 1)
    (eY : K.e Y = 0) (eZ : K.e Z = 0) (dY : K.d N Y = 0) (dZ : K.d N Z = 0) : K.m Y = K.m Z := by
  obtain ⟨-, -, -, a4⟩ := hS.pair_nums hXY.symm hXZ hYZ (hall _ _ hXY.symm) (hall _ _ hYZ)
  obtain ⟨-, -, -, b4⟩ := hS.pair_nums hXZ.symm hXY hYZ.symm (hall _ _ hXZ.symm) (hall _ _ hYZ.symm)
  have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
    have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
  have fY := five_a hS.hc Y; have fZ := five_a hS.hc Z
  rw [rY1, rY2] at a4; rw [rZ1, rZ2] at b4
  rw [rY1] at pY; rw [rZ1] at pZ
  linarith

/-- **Lemma w8b-six**: not every set meets both others (with `e = 0`). -/
theorem six (he : esum (K := K) = 0) (hall : ∀ V W : Fin 3, V ≠ W → K.m V < K.t N W) : False := by
  have e0 : ∀ l, K.e l = 0 := by
    have := hS.e0 0; have := hS.e0 1; have := hS.e0 2
    simp only [esum] at he
    intro l; fin_cases l <;> simp <;> omega
  -- `3 h_X ≥ U − 1`
  have g3 : ∀ {X Y Z : Fin 3}, X ≠ Y → Y ≠ Z → X ≠ Z →
      K.h N X + K.h N Y + K.h N Z - 1 ≤ 3 * K.h N X := by
    intro X Y Z hXY hYZ hXZ
    obtain ⟨a1, a2, a3, a4⟩ := hS.pair_nums hXY hYZ hXZ (hall _ _ hXY) (hall _ _ hXZ)
    have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
      have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
    have := sg_nonneg hS.hc X; have := hS.e0 X; have := d_nonneg (K := K) N Y
    have := d_nonneg (K := K) N Z; have := hS.Pp_le_Ap X
    linarith
  have c0 := g3 (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide)
  have c1 := g3 (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide)
  have c2 := g3 (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide)
  -- counts `h, h, h + 1`
  by_cases hne : ¬ (K.h N 0 = K.h N 1 ∧ K.h N 1 = K.h N 2)
  · have : (K.h N 0 = K.h N 1 ∧ K.h N 2 = K.h N 0 + 1) ∨ (K.h N 1 = K.h N 2 ∧ K.h N 0 = K.h N 1 + 1) ∨
        (K.h N 2 = K.h N 0 ∧ K.h N 1 = K.h N 2 + 1) := by omega
    rcases this with ⟨e, f⟩ | ⟨e, f⟩ | ⟨e, f⟩
    · exact hS.six_h1 (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide) hall e f
    · exact hS.six_h1 (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide) hall e f
    · exact hS.six_h1 (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide) hall e f
  push Not at hne
  obtain ⟨e01, e12⟩ := hne
  obtain ⟨p0, q0, o0⟩ := hS.six_out (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide)
    hall (by omega) (by omega)
  obtain ⟨p1, q1, o1⟩ := hS.six_out (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide)
    hall (by omega) (by omega)
  obtain ⟨p2, q2, o2⟩ := hS.six_out (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide)
    hall (by omega) (by omega)
  have kill : ∀ {X Y Z : Fin 3}, X ≠ Y → Y ≠ Z → X ≠ Z →
      ((∃ g > 0, K.H N Y = ap 0 g (K.H N Y).card ∧ K.H N Z = ap 0 g (K.H N Z).card) ∨
        (K.H N Y = K.H N Z ∧ cnt (K.H N Y) (K.m X) = 1 ∧ cnt (K.H N Z) (K.m X) = 1)) →
      ((∃ g > 0, K.H N Z = ap 0 g (K.H N Z).card ∧ K.H N X = ap 0 g (K.H N X).card) ∨
        (K.H N Z = K.H N X ∧ cnt (K.H N Z) (K.m Y) = 1 ∧ cnt (K.H N X) (K.m Y) = 1)) →
      K.H N Y = K.H N Z := by
    intro X Y Z hXY hYZ hXZ oX oY
    rcases oX with ⟨g, hg, hY, hZ⟩ | ⟨e, -, -⟩
    · exfalso
      exact hS.ap_kill hXY hYZ hXZ hg hY hZ (by
        rcases oY with h | ⟨e, -, -⟩
        · exact Or.inl h
        · exact Or.inr e)
    · exact e
  have H12 := kill (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide) o0 o1
  have H20 := kill (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide) o1 o2
  -- all `ρ = 1`
  have r0 : cnt (K.H N 1) (K.m 0) = 1 ∧ cnt (K.H N 2) (K.m 0) = 1 := by
    rcases o0 with ⟨g, hg, hY, hZ⟩ | ⟨-, a, b⟩
    · exact (hS.ap_kill (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide) hg hY hZ
        (by rcases o1 with h | ⟨e, -, -⟩; exacts [Or.inl h, Or.inr e])).elim
    · exact ⟨a, b⟩
  have r1 : cnt (K.H N 2) (K.m 1) = 1 ∧ cnt (K.H N 0) (K.m 1) = 1 := by
    rcases o1 with ⟨g, hg, hY, hZ⟩ | ⟨-, a, b⟩
    · exact (hS.ap_kill (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide) hg hY hZ
        (by rcases o2 with h | ⟨e, -, -⟩; exacts [Or.inl h, Or.inr e])).elim
    · exact ⟨a, b⟩
  have r2 : cnt (K.H N 0) (K.m 2) = 1 ∧ cnt (K.H N 1) (K.m 2) = 1 := by
    rcases o2 with ⟨g, hg, hY, hZ⟩ | ⟨-, a, b⟩
    · exact (hS.ap_kill (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide) hg hY hZ
        (by rcases o0 with h | ⟨e, -, -⟩; exacts [Or.inl h, Or.inr e])).elim
    · exact ⟨a, b⟩
  -- at most one `d` is positive; the two sets with `d = 0` are identified
  have dd : ∀ {X Y Z : Fin 3}, X ≠ Y → Y ≠ Z → X ≠ Z → K.d N Y + K.d N Z ≤ 1 := by
    intro X Y Z hXY hYZ hXZ
    obtain ⟨a1, a2, a3, a4⟩ := hS.pair_nums hXY hYZ hXZ (hall _ _ hXY) (hall _ _ hXZ)
    have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
      have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
    have hhX : K.h N X = K.h N 0 := by fin_cases X <;> simp <;> omega
    have hhY : K.h N Y = K.h N 0 := by fin_cases Y <;> simp <;> omega
    have hhZ : K.h N Z = K.h N 0 := by fin_cases Z <;> simp <;> omega
    have := sg_nonneg hS.hc X; have := hS.e0 X; have := hS.Pp_le_Ap X
    linarith
  have d0 := dd (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide)
  have d1 := dd (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide)
  have d2 := dd (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide)
  have dn0 := d_nonneg (K := K) N 0; have dn1 := d_nonneg (K := K) N 1
  have dn2 := d_nonneg (K := K) N 2
  have hd : (K.d N 1 = 0 ∧ K.d N 2 = 0) ∨ (K.d N 2 = 0 ∧ K.d N 0 = 0) ∨
      (K.d N 0 = 0 ∧ K.d N 1 = 0) := by
    clear * - d0 d1 d2 dn0 dn1 dn2; omega
  rcases hd with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact hS.six_ident (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide) hall H12
      (hS.six_m (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide) hall (by omega)
        (by omega) r1.2 r1.1 r2.1 r2.2 q1 (by rw [p1]) p2 (by rw [q2]) (e0 1) (e0 2) a b)
      a b (e0 1) q1 p2
  · exact hS.six_ident (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide) hall H20
      (hS.six_m (X := 1) (Y := 2) (Z := 0) (by decide) (by decide) (by decide) hall (by omega)
        (by omega) r2.2 r2.1 r0.1 r0.2 q2 (by rw [p2]) p0 (by rw [q0]) (e0 2) (e0 0) a b)
      a b (e0 2) q2 p0
  · have H01 : K.H N 0 = K.H N 1 := by rw [← H20, H12]
    exact hS.six_ident (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide) hall H01
      (hS.six_m (X := 2) (Y := 0) (Z := 1) (by decide) (by decide) (by decide) hall (by omega)
        (by omega) r0.2 r0.1 r1.1 r1.2 q0 (by rw [p0]) p1 (by rw [q1]) (e0 0) (e0 1) a b)
      a b (e0 0) q0 p1

end S5

end BridgePlan.HalfB
