import P.Bridge.HalfB.Half1

/-!
# Block `HalfB`: the half turn, Lemma w8b-oneclip

w8b-s5.tex, Lemma w8b-oneclip, in deficit form. Labels `α_a ≥ α_b ≥ α_c`; `M_V` is the largest `α`
of the two other sets (`M_a = α_b`, `M_b = M_c = α_a`); `V` is clipped iff `t_V < M_V` (Lemma
w8b-meet (a)); for an unclipped `V`, `n_V = |H_V ∩ (t_V − M_V, ∞)|` (the text's `N_V`) and Lemma
w8b-meet (c) is Lemma w8b-five (g) with `b = M_V`.
* `refl_count`: two sets reflected into each other about `m ∉ H₁ + H₂` within one interval.
* `cnt_le_add`: `|H ∩ (u, ∞)| ≤ |H ∩ (v, ∞)| + (v − u)`.
* `oneclip_end`: the final count of the proof, from (w8b-h3) for the clipped `X`.
* `oneclip_a`, `oneclip_b`, `oneclip_c`: (w8b-h3) in the three cases, and the lemma.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

theorem refl_count {H1 H2 S1 S2 : Finset ℤ} {m lo hi : ℤ} (hm : m ∉ H1 + H2) (h1 : S1 ⊆ H1)
    (h2 : S2 ⊆ H2) (hS1 : ∀ v ∈ S1, lo ≤ m - v ∧ m - v ≤ hi) (hS2 : ∀ v ∈ S2, lo ≤ v ∧ v ≤ hi)
    (hlo : lo ≤ hi + 1) : (S1.card : ℤ) + S2.card ≤ hi - lo + 1 := by
  have hd : Disjoint (S1.image (fun v => m - v)) S2 := by
    rw [disjoint_left]; intro x hx hx2
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact hm (by rw [show m = v + (m - v) by ring]; exact add_mem_add (h1 hv) (h2 hx2))
  have hs : S1.image (fun v => m - v) ∪ S2 ⊆ Icc lo hi := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hx; exact mem_Icc.2 (hS1 v hv)
    · exact mem_Icc.2 (hS2 x hx)
  have := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injective _ sub_right_injective] at this
  have : ((S1.card + S2.card : ℕ) : ℤ) ≤ (Icc lo hi).card := by exact_mod_cast this
  rw [icard hlo] at this; push_cast at this; omega

theorem cnt_le_add (H : Finset ℤ) {u v : ℤ} (huv : u ≤ v) : cnt H u ≤ cnt H v + (v - u) := by
  unfold cnt
  have e := card_filter_add_card_filter_not (s := H.filter (fun w => u < w)) (fun w => v < w)
  have e1 : (H.filter (fun w => u < w)).filter (fun w => v < w) = H.filter (fun w => v < w) := by
    ext w; simp only [mem_filter]; constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  have hs : (H.filter (fun w => u < w)).filter (fun w => ¬ v < w) ⊆ Icc (u + 1) v := by
    intro w hw; simp only [mem_filter] at hw; exact mem_Icc.2 ⟨by omega, by omega⟩
  have := card_le_card hs
  rw [e1] at e
  have : (((H.filter (fun w => u < w)).filter (fun w => ¬ v < w)).card : ℤ) ≤ (Icc (u + 1) v).card := by
    exact_mod_cast this
  rw [icard (by omega)] at this
  omega

namespace S5

variable (hS : S5 K N)
include hS

/-- The final count of Lemma w8b-oneclip, from (w8b-h3). -/
theorem oneclip_end {X Y Z V W : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hVW : (V = Y ∧ W = Z) ∨ (V = Z ∧ W = Y)) {MY MZ nY nZ : ℤ}
    (h3 : K.h N X + nY + nZ ≤ MY + MZ - K.aa N X + K.P N X)
    (gY : MY - 2 * nY ≤ K.ss N Y) (gZ : MZ - 2 * nZ ≤ K.ss N Z) (tY : MY ≤ K.t N Y)
    (tZ : MZ ≤ K.t N Z) (hW : K.h N X ≤ K.P N W) : False := by
  have ea := K.aa_eq N hXY hYZ hXZ
  have hm := hS.m_eq' hXY hYZ hXZ
  have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
    have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
  have hAp : K.Ap N = K.Pp N X + K.Pp N Y + K.Pp N Z := by
    have := sum3 (fun i => K.Pp N i) hXY hYZ hXZ; simp only [Ap]; linarith
  have hSg : Sg (K := K) = K.sg X + K.sg Y + K.sg Z := by
    have := sum3 (fun i => K.sg i) hXY hYZ hXZ; simp only [Sg]; linarith
  have fX := five_a hS.hc X; have fW := five_a hS.hc W
  have sY : K.ss N Y = K.d N Y + K.t N Y - 2 * K.h N Y + 2 := rfl
  have sZ : K.ss N Z = K.d N Z + K.t N Z - 2 * K.h N Z + 2 := rfl
  have := d_nonneg (K := K) N Y; have := d_nonneg (K := K) N Z
  have := hS.e0 X
  have := sg_nonneg hS.hc X; have := sg_nonneg hS.hc Y; have := sg_nonneg hS.hc Z
  have := Pp_nonneg (K := K) N X; have := Pp_nonneg (K := K) N Y; have := Pp_nonneg (K := K) N Z
  rcases hVW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

/-- **Lemma w8b-oneclip**, `a` the only clipped set. -/
theorem oneclip_a {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : K.aa N b ≤ K.aa N a) (h2 : K.aa N c ≤ K.aa N b) (hy0 : 0 ≤ K.aa N b)
    (ca : K.t N a < K.aa N b) (ub : K.aa N a ≤ K.t N b) (uc : K.aa N a ≤ K.t N c) : False := by
  have hn := hS.n_nn
  have eb := K.aa_eq N hab.symm hac hbc
  have ea := K.aa_eq N hab hbc hac
  -- `a` meets `c`
  have tcm : K.t N c ≠ K.m b := fun h => hS.FFp hab.symm hac hbc
    (mem_add.2 ⟨0, zero_mem_H hn a, _, t_mem hn c, by rw [h]; ring⟩)
  have hmc : K.m b < K.t N c := by omega
  -- (w8b-h3): `h_a + n_c ≤ α_a`
  have i1 := refl_count (H1 := K.H N a) (H2 := K.H N c) (S1 := K.H N a)
    (S2 := (K.H N c).filter (fun w => K.t N c - K.aa N a < w)) (m := K.m b)
    (lo := K.t N c - K.aa N a + 1) (hi := K.t N c) (hS.FFp hab.symm hac hbc) (Subset.refl _)
    (filter_subset _ _) (fun v hv => by have := H_nonneg hv; have := le_t hv; constructor <;> omega)
    (fun v hv => by have := (mem_filter.1 hv).2; have := le_t (mem_filter.1 hv).1; constructor <;> omega)
    (by omega)
  -- `n_b ≤ P_a`
  have i2 := cnt_le_ups (H := K.H N b) (t_mem hn c) (hS.FFp hab hbc hac) (u := K.t N b - K.aa N a)
    (by omega)
  have i3 := ups_le_P' hS.hc hab hbc hac (by have := hS.m_pos a; omega)
  have gb := hS.five_g'' hab.symm hac hbc (K.aa N a) (by omega) le_rfl (by omega) ub
  have gc := hS.five_g'' hac.symm hab hbc.symm (K.aa N a) (by omega) le_rfl h1 uc
  have hW := hS.meet_b hac hbc.symm hab hmc
  rw [uu_eq] at gb gc
  have : K.h N a = ((K.H N a).card : ℤ) := rfl
  have e2 : (((K.H N c).filter (fun w => K.t N c - K.aa N a < w)).card : ℤ) =
    cnt (K.H N c) (K.t N c - K.aa N a) := rfl
  exact hS.oneclip_end hab hbc hac (V := c) (W := b) (Or.inr ⟨rfl, rfl⟩)
    (MY := K.aa N a) (MZ := K.aa N a) (by split_ifs at hW <;> linarith) gb gc ub uc
    (by split_ifs at hW <;> linarith)

/-- **Lemma w8b-oneclip**, `b` the only clipped set. -/
theorem oneclip_b {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : K.aa N b ≤ K.aa N a) (h2 : K.aa N c ≤ K.aa N b) (hy0 : 0 ≤ K.aa N b)
    (cb : K.t N b < K.aa N a) (ua : K.aa N b ≤ K.t N a) (uc : K.aa N a ≤ K.t N c) : False := by
  have hn := hS.n_nn
  have ea := K.aa_eq N hab hbc hac
  have ec := K.aa_eq N hac.symm hab hbc.symm
  -- `b` meets `c`
  have tcm : K.t N c ≠ K.m a := fun h => hS.FFp hab hbc hac
    (mem_add.2 ⟨0, zero_mem_H hn b, _, t_mem hn c, by rw [h]; ring⟩)
  have hmc : K.m a < K.t N c := by omega
  have i1 := refl_count (H1 := K.H N b) (H2 := K.H N c) (S1 := K.H N b)
    (S2 := (K.H N c).filter (fun w => K.t N c - K.aa N a < w)) (m := K.m a)
    (lo := K.m a - K.t N b) (hi := K.t N c) (hS.FFp hab hbc hac) (Subset.refl _)
    (filter_subset _ _) (fun v hv => by have := H_nonneg hv; have := le_t hv; constructor <;> omega)
    (fun v hv => by have := (mem_filter.1 hv).2; have := le_t (mem_filter.1 hv).1; constructor <;> omega)
    (by omega)
  have i2 := cnt_le_ups (H := K.H N a) (t_mem hn c) (hS.FFp hab.symm hac hbc)
    (u := K.t N a - K.aa N b) (by have := K.aa_eq N hab.symm hac hbc; omega)
  have i3 := ups_le_P' hS.hc hab.symm hac hbc (by have := hS.m_pos b; omega)
  have ga := hS.five_g'' hab hbc hac (K.aa N b) hy0 le_rfl h2 ua
  have gc := hS.five_g'' hac.symm hab hbc.symm (K.aa N a) (by omega) le_rfl h1 uc
  have hW := hS.meet_b hbc hac.symm hab.symm hmc
  rw [uu_eq] at ga gc
  have : K.h N b = ((K.H N b).card : ℤ) := rfl
  have e2 : (((K.H N c).filter (fun w => K.t N c - K.aa N a < w)).card : ℤ) =
    cnt (K.H N c) (K.t N c - K.aa N a) := rfl
  exact hS.oneclip_end hab.symm hac hbc (V := c) (W := a) (Or.inr ⟨rfl, rfl⟩)
    (MY := K.aa N b) (MZ := K.aa N a) (by split_ifs at hW <;> linarith) ga gc ua uc
    (by split_ifs at hW <;> linarith)

/-- **Lemma w8b-oneclip**, `c` the only clipped set. -/
theorem oneclip_c {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : K.aa N b ≤ K.aa N a) (h2 : K.aa N c ≤ K.aa N b) (hy0 : 0 ≤ K.aa N b)
    (cc' : K.t N c < K.aa N a) (ua : K.aa N b ≤ K.t N a) (ub : K.aa N a ≤ K.t N b) : False := by
  have hn := hS.n_nn
  have ea := K.aa_eq N hab hbc hac
  have ec := K.aa_eq N hac.symm hab hbc.symm
  have eb := K.aa_eq N hab.symm hac hbc
  -- `c` meets `b`
  have tbm : K.t N b ≠ K.m a := fun h => hS.FFp hab hbc hac
    (mem_add.2 ⟨_, t_mem hn b, 0, zero_mem_H hn c, by rw [h]; ring⟩)
  have hmb : K.m a < K.t N b := by omega
  have i1 := refl_count (H1 := K.H N c) (H2 := K.H N b) (S1 := K.H N c)
    (S2 := (K.H N b).filter (fun w => K.t N b - K.aa N a < w)) (m := K.m a)
    (lo := K.m a - K.t N c) (hi := K.t N b) (by rw [add_comm]; exact hS.FFp hab hbc hac)
    (Subset.refl _) (filter_subset _ _)
    (fun v hv => by have := H_nonneg hv; have := le_t hv; constructor <;> omega)
    (fun v hv => by have := (mem_filter.1 hv).2; have := le_t (mem_filter.1 hv).1; constructor <;> omega)
    (by omega)
  -- `n_a ≤ P_c + α_b − α_c`
  have hnot : K.m c - K.t N b ∉ K.H N a := by
    intro h
    have : K.m c ∈ K.H N a + K.H N b := mem_add.2 ⟨_, h, _, t_mem hn b, by ring⟩
    exact hS.FFp hac.symm hab hbc.symm this
  have i2 := cnt_le_add (K.H N a) (u := K.t N a - K.aa N b) (v := K.m c - K.t N b - 1) (by omega)
  have hsk : cnt (K.H N a) (K.m c - K.t N b - 1) = cnt (K.H N a) (K.m c - K.t N b) := by
    have := cnt_skip (H := K.H N a) (u := K.m c - K.t N b - 1) (by rwa [sub_add_cancel])
    rwa [sub_add_cancel] at this
  rw [hsk] at i2
  have i4 := cnt_le_ups (H := K.H N a) (H' := K.H N b) (t_mem hn b)
    (hS.FFp hac.symm hab hbc.symm) (u := K.m c - K.t N b) (by omega)
  have i3 := ups_le_P' hS.hc hac.symm hab hbc.symm (by have := hS.m_pos c; omega)
  have ga := hS.five_g'' hab hbc hac (K.aa N b) hy0 le_rfl h2 ua
  have gb := hS.five_g'' hab.symm hac hbc (K.aa N a) (by omega) le_rfl (by omega) ub
  have hW := hS.meet_b hbc.symm hab.symm hac.symm hmb
  rw [uu_eq] at ga gb
  have : K.h N c = ((K.H N c).card : ℤ) := rfl
  have e2 : (((K.H N b).filter (fun w => K.t N b - K.aa N a < w)).card : ℤ) =
    cnt (K.H N b) (K.t N b - K.aa N a) := rfl
  exact hS.oneclip_end hac.symm hab hbc.symm (V := b) (W := a) (Or.inr ⟨rfl, rfl⟩)
    (MY := K.aa N b) (MZ := K.aa N a) (by split_ifs at hW <;> linarith) ga gb ua ub
    (by split_ifs at hW <;> linarith)

end S5

end BridgePlan.HalfB
