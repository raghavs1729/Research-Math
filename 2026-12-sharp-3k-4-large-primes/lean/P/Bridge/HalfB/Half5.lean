import P.Bridge.HalfB.Half4

/-!
# Block `HalfB`: the half turn, packaged forms of Lemma w8b-pair and the Shape I identification

Deficit form: `X` meets `Y` iff `m_Z < t_Y`; otherwise `t_Y < m_Z` (`tm_ne`).
* `paira`, `pairb`, `pairc`: Lemma w8b-pair (a), (b), (c) (`g_X ≥ 0`).
* `meet_each`: if `X, Y` meet each other, `h_X + h_Y ≤ α_Z` (`B_X` and `q − B_Y` are disjoint in an
  interval of `α_Z` half-integers).
* `shapeI_ident`: the identification in Shape I when `C` meets neither (`A = B`).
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

theorem tm_ne {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) : K.t N Y ≠ K.m Z := by
  intro h
  exact hS.FFp hXZ.symm hXY hYZ.symm (mem_add.2 ⟨0, zero_mem_H hS.n_nn X, _, t_mem hS.n_nn Y,
    by rw [h]; ring⟩)

theorem cnt_zero {V : Fin 3} {m : ℤ} (h : K.t N V < m) : cnt (K.H N V) m = 0 := by
  have := cnt_anti (K.H N V) h.le
  rw [cnt_top (fun w hw => le_t hw)] at this
  have := cnt_nonneg (K.H N V) m
  omega

/-- **Lemma w8b-pair (a)**. -/
theorem paira {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (tY : K.t N Y < K.m X) (tZ : K.t N Z < K.m X) :
    K.q + 2 + K.sg Y + K.sg Z + K.Pp N X + K.Ap N + K.e X + K.d N Y + K.d N Z ≤ 2 * K.h N X := by
  have l := hS.pair_low hXY hYZ hXZ
  rw [hS.cnt_zero tY, hS.cnt_zero tZ] at l
  have hm := hS.m_eq' hXY hYZ hXZ
  have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
    have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
  linarith

/-- **Lemma w8b-pair (b)**: `Y` meets `Z`, `Z` does not meet `Y`. -/
theorem pairb {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hZ : K.m X < K.t N Z) (tY : K.t N Y < K.m X) :
    K.h N Y + K.P N X + K.sg X - K.Pp N X + K.Ap N + K.e X + K.d N Y + K.d N Z ≤ 2 * K.h N X := by
  have l := hS.pair_low hXY hYZ hXZ
  rw [hS.cnt_zero tY] at l
  have c := hS.pair_cd hXY hYZ hXZ hZ
  have hm := hS.m_eq' hXY hYZ hXZ
  have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
    have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
  have hSg : Sg (K := K) = K.sg X + K.sg Y + K.sg Z := by
    have := sum3 (fun i => K.sg i) hXY hYZ hXZ; simp only [Sg]; linarith
  have fX := five_a hS.hc X
  linarith

/-- **Lemma w8b-pair (c)**: `g_X ≥ 0`. -/
theorem pairc {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hY : K.m X < K.t N Y) (hZ : K.m X < K.t N Z) :
    0 ≤ 3 * K.h N X - (K.h N X + K.h N Y + K.h N Z) + 1 - K.sg X - (K.Ap N - K.Pp N X) - K.e X -
      K.d N Y - K.d N Z := by
  obtain ⟨a1, a2, a3, a4⟩ := hS.pair_nums hXY hYZ hXZ hY hZ
  have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
    have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
  rw [hU] at a4; linarith

/-- If `X, Y` meet each other, `h_X + h_Y ≤ α_Z`. -/
theorem meet_each {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (h1 : K.m Z < K.t N Y) (h2 : K.m Z < K.t N X) : K.h N X + K.h N Y ≤ K.aa N Z := by
  have e := K.aa_eq N hXZ.symm hXY hYZ.symm
  have tY0 := H_nonneg (t_mem (K := K) hS.n_nn Y)
  have := refl_count (H1 := K.H N X) (H2 := K.H N Y) (S1 := K.H N X) (S2 := K.H N Y) (m := K.m Z)
    (lo := K.m Z - K.t N X) (hi := K.t N Y) (hS.FFp hXZ.symm hXY hYZ.symm) (Subset.refl _)
    (Subset.refl _) (fun v hv => by have := H_nonneg hv; have := le_t hv; constructor <;> omega)
    (fun v hv => by have := H_nonneg hv; have := le_t hv; constructor <;> omega) (by omega)
  have : K.h N X = ((K.H N X).card : ℤ) := rfl
  have : K.h N Y = ((K.H N Y).card : ℤ) := rfl
  omega

/-- `J_Y` as the reflected sums: if `X` meets `Z` (`m_Y < t_Z`), `α_Y = q̂`, `a_Y = 0` and
`h_X = P_Y`, then `J_Y = {t_X − v : v ∈ H_X}`. -/
theorem JJ_img {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hm : K.m Y < K.t N Z) (hα : K.aa N Y = K.q + 1) (hP : K.Pp N Y = 0)
    (hh : K.h N X = K.P N Y) : K.JJ Y = (K.H N X).image (fun v => K.t N X - v) := by
  have hn := hS.n_nn
  have e := K.aa_eq N hXY.symm hXZ hYZ
  have hsub : (K.H N X).image (fun v => K.t N X - v) ⊆ K.JJ Y := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    have hs : v + K.t N Z ∈ K.FF N Y := by
      rw [K.FF_eq N hXY.symm hXZ hYZ]; exact add_mem_add hv (t_mem hn Z)
    have := FF_hole hs
    have h0 := H_nonneg hv; have hle := le_t hv
    refine mem_JJ.2 ⟨by omega, by omega, ?_⟩
    rwa [show K.q - (K.t N X - v) = v + K.t N Z - K.m Y by omega]
  symm
  apply eq_of_subset_of_card_le hsub
  rw [card_image_of_injective _ sub_right_injective]
  have h1 := card_JJ hS.hc.q_nn Y
  have h2 := P_split hS.hc Y
  have : K.h N X = ((K.H N X).card : ℤ) := rfl
  have : ((K.JJ Y).card : ℤ) ≤ (K.H N X).card := by omega
  exact_mod_cast this

/-- **Shape I, `C` meets neither**: `A = B`. -/
theorem shapeI_ident {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : K.aa N a = K.q + 1) (hyb : K.aa N b = K.q + 1) (hA0 : K.Ap N = 0)
    (he : esum (K := K) = 0) (MAC : K.m b < K.t N c) (MBC : K.m a < K.t N c)
    (σa : K.sg a = 0) (σb : K.sg b = 0) (da : K.d N a = 0) (db : K.d N b = 0)
    (hha : K.h N a = K.P N b) (hhb : K.h N b = K.P N a) : False := by
  have hn := hS.n_nn
  have e0 : ∀ l, K.e l = 0 := by
    have := hS.e0 0; have := hS.e0 1; have := hS.e0 2
    simp only [esum] at he
    intro l; fin_cases l <;> simp <;> omega
  have Pz : ∀ l, K.Pp N l = 0 := by
    have := Pp_nonneg (K := K) N 0; have := Pp_nonneg (K := K) N 1; have := Pp_nonneg (K := K) N 2
    simp only [Ap] at hA0
    intro l; fin_cases l <;> simp <;> omega
  have Jb := hS.JJ_img hab hbc hac MAC hyb (Pz b) hha
  have Ja := hS.JJ_img hab.symm hac hbc MBC hxa (Pz a) hhb
  have Ja' : K.JJ a = K.Sq c := JJ_eq (by have := hS.q2; omega) hac hbc.symm hab σb
  have Jb' : K.JJ b = K.Sq c := JJ_eq (by have := hS.q2; omega) hbc hac.symm hab.symm σa
  have himg : (K.H N a).image (fun v => K.t N a - v) = (K.H N b).image (fun v => K.t N b - v) := by
    rw [← Jb, ← Ja, Ja', Jb']
  have mem1 : ∀ {X : Fin 3}, K.t N X ∈ (K.H N X).image (fun v => K.t N X - v) := fun {X} =>
    mem_image.2 ⟨0, zero_mem_H hn X, by ring⟩
  have tt : K.t N a = K.t N b := by
    have h1 := mem1 (X := a); rw [himg] at h1
    have h2 := mem1 (X := b); rw [← himg] at h2
    obtain ⟨v, hv, e1⟩ := mem_image.1 h1
    obtain ⟨w, hw, e2⟩ := mem_image.1 h2
    have := H_nonneg hv; have := H_nonneg hw; omega
  have hH : ∀ v, v ∈ K.H N a ↔ v ∈ K.H N b := by
    intro v
    constructor
    · intro hv
      have : K.t N a - v ∈ (K.H N b).image (fun v => K.t N b - v) := by
        rw [← himg]; exact mem_image.2 ⟨v, hv, rfl⟩
      obtain ⟨w, hw, e⟩ := mem_image.1 this
      rwa [show v = w by omega]
    · intro hv
      have : K.t N b - v ∈ (K.H N a).image (fun v => K.t N a - v) := by
        rw [himg]; exact mem_image.2 ⟨v, hv, rfl⟩
      obtain ⟨w, hw, e⟩ := mem_image.1 this
      rwa [show v = w by omega]
  have ea := K.aa_eq N hab hbc hac
  have eb := K.aa_eq N hab.symm hac hbc
  have hmm : K.m a = K.m b := by omega
  have hL : K.L a = K.L b := by have := K.L_sub_Qs a; have := K.L_sub_Qs b; omega
  have Jc1 : K.JJ c = K.Sq a := JJ_eq (by have := hS.q2; omega) hac.symm hab (Ne.symm hbc) σb
  have Jc2 : K.JJ c = K.Sq b := JJ_eq (by have := hS.q2; omega) hbc.symm hab.symm (Ne.symm hac) σa
  have full : ∀ i, ∀ s, K.q + 1 ≤ s → s ≤ N - K.m i → s ∈ K.S i := by
    intro i s h1 h2; by_contra hs
    have : s ∈ (Icc (K.q + 1) (N - K.m i)) \ K.S i := mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hs⟩
    have hP := Pz i; unfold Pp at hP
    have := card_pos.2 ⟨_, this⟩; omega
  have hlow : ∀ s, 0 ≤ s → s ≤ N - K.m a → (s ∈ K.S a ↔ s ∈ K.S b) := by
    intro s h0 hs
    by_cases hq : s ≤ K.q
    · have e : s ∈ K.Sq a ↔ s ∈ K.Sq b := by rw [← Jc1, ← Jc2]
      simp only [Sq, mem_filter] at e
      constructor
      · intro h; exact (e.1 ⟨h, hq⟩).1
      · intro h; exact (e.2 ⟨h, hq⟩).1
    · exact ⟨fun _ => full b s (by omega) (by omega), fun _ => full a s (by omega) hs⟩
  have hV : ∀ w ∈ K.J N, w ∈ K.V N a ↔ w ∈ K.V N b := by
    intro w hw
    rw [refl' (K := K) hab.symm hac hbc db hw, refl' (K := K) hab hbc hac da hw]
  exact hS.ident a b hab (hS.eq_of_parts' hL hlow hV hH) (Or.inl (e0 a))

end S5

end BridgePlan.HalfB
