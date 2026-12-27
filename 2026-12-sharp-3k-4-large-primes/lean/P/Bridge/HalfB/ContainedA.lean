import P.Bridge.HalfB.Tail

/-!
# Block `HalfB`: Proposition w8b-contained, the top offsets on `[0, q]` and the longer first tail

w8b-s5.tex, proof of Proposition w8b-contained. `TT n i = T_i ∩ [0, q]` (top offsets `u` with
`t_i − u ∈ H_i`).
* `card_TT`: `|T_i ∩ [0, q]| = u_i(q̂)`.
* `TT_sub_JJ`: if `α_X = q̂`, then `T_Y ∩ [0, q] ⊆ J_X` (Lemma w8b-five (e), case `α_X = q̂`).
* `JJ_eq`: if `σ_Z = 0` (`Z` the third set), `J_X = S_Y ∩ [0, q]`.
* `long_sets`: the end of the case "a longer first tail": with `α_a = q̂ + 1`, `α_b = α_c = q̂`,
  `σ_b = σ_c = 0`, `2s_a = q̂ + 1`, `u_b(α_a) + u_c(α_a) = α_a`, `2u_b(α_a), 2u_c(α_a) ≤ q̂ + 1` and
  `u_a(q̂) = s_a`, a contradiction (the partition of `[0, q̂]` and the climb from `0 ∈ T_a`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

namespace Config

/-- `T_i ∩ [0, q]`. -/
def TT (K : Config p) (n : ℤ) (i : Fin 3) : Finset ℤ :=
  (Icc 0 K.q).filter (fun u => K.t n i - u ∈ K.H n i)

/-- `S_i ∩ [0, q]`. -/
def Sq (K : Config p) (i : Fin 3) : Finset ℤ := (K.S i).filter (fun v => v ≤ K.q)

theorem card_Sq (i : Fin 3) : ((K.Sq i).card : ℤ) = K.s i := rfl

theorem card_TT (n : ℤ) (i : Fin 3) : ((K.TT n i).card : ℤ) = K.uu n i (K.q + 1) := by
  rw [uu_eq]
  unfold cnt TT
  congr 1
  apply card_bij (fun u _ => K.t n i - u)
  · intro u hu
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    have := mem_Icc.1 hu1
    exact mem_filter.2 ⟨hu2, by omega⟩
  · intro u _ v _ h; simpa using h
  · intro w hw
    obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
    have := le_t hw1
    exact ⟨K.t n i - w, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by rwa [sub_sub_cancel]⟩,
      by ring⟩

theorem mem_JJ {i : Fin 3} {v : ℤ} : v ∈ K.JJ i ↔ 0 ≤ v ∧ v ≤ K.q ∧ K.q - v ∉ K.S i := by
  simp only [JJ, mem_filter, mem_Icc, and_assoc]

theorem JJ_sub_Icc {i : Fin 3} {v : ℤ} (h : v ∈ K.JJ i) : 0 ≤ v ∧ v ≤ K.q := by
  have := mem_JJ.1 h; exact ⟨this.1, this.2.1⟩

/-- **Lemma w8b-five (e)**, case `α_X = q̂`: `T_Y ∩ [0, q] ⊆ J_X`. -/
theorem TT_sub_JJ {n : ℤ} (hn : 0 ≤ n) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hα : K.aa n X = K.q + 1) : K.TT n Y ⊆ K.JJ X := by
  intro u hu
  obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
  obtain ⟨u0, uq⟩ := mem_Icc.1 hu1
  have e := K.aa_eq n hXY hYZ hXZ
  have hs : (K.t n Y - u) + K.t n Z ∈ K.FF n X := by
    rw [K.FF_eq n hXY hYZ hXZ]; exact add_mem_add hu2 (t_mem hn Z)
  have := FF_hole hs
  refine mem_JJ.2 ⟨u0, uq, ?_⟩
  rwa [show K.t n Y - u + K.t n Z - K.m X = K.q - u by omega] at this

/-- `J_X = S_Y ∩ [0, q]` when `σ_Z = 0`. -/
theorem JJ_eq (hq : 0 ≤ K.q) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hσ : K.sg Z = 0) : K.JJ X = K.Sq Y := by
  have hc := card_JJ_sub' hq hXY hYZ hXZ
  rw [hσ] at hc
  have h0 : K.JJ X \ K.S Y = ∅ := by rw [← card_eq_zero]; omega
  ext v
  constructor
  · intro hv
    have hvS : v ∈ K.S Y := by
      by_contra hn
      have : v ∈ K.JJ X \ K.S Y := mem_sdiff.2 ⟨hv, hn⟩
      rw [h0] at this; simp at this
    exact mem_filter.2 ⟨hvS, (JJ_sub_Icc hv).2⟩
  · intro hv
    obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
    exact S_sub_JJ' hXY hv1 hv2

/-- `cnt H (t − α) = cnt H (t − α + 1)` when `t − α + 1 ∉ H`. -/
theorem cnt_skip {H : Finset ℤ} {u : ℤ} (hu : u + 1 ∉ H) : cnt H u = cnt H (u + 1) := by
  unfold cnt; congr 2; ext w; simp only [mem_filter]
  constructor
  · rintro ⟨hw, h⟩
    refine ⟨hw, lt_of_le_of_ne (by omega) fun he => hu ?_⟩
    rw [he]; exact hw
  · rintro ⟨hw, h⟩; exact ⟨hw, by omega⟩

end Config

namespace S5

variable (hS : S5 K N)
include hS

/-- **The longer first tail is impossible** (set part). -/
theorem long_sets {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : K.aa N a = K.q + 2) (hyb : K.aa N b = K.q + 1) (hzc : K.aa N c = K.q + 1)
    (hσb : K.sg b = 0) (hσc : K.sg c = 0) (hsa : 2 * K.s a = K.q + 2)
    (hbc' : K.uu N b (K.aa N a) + K.uu N c (K.aa N a) = K.aa N a)
    (hb2 : 2 * K.uu N b (K.aa N a) ≤ K.q + 2) (hc2 : 2 * K.uu N c (K.aa N a) ≤ K.q + 2)
    (hua : K.uu N a (K.q + 1) = K.s a) : False := by
  classical
  have hn := hS.n_nn
  have hq := hS.q2
  -- `J_c = J_b = S_a ∩ [0, q]`
  have Jc : K.JJ c = K.Sq a := JJ_eq (by omega) hac.symm hab (Ne.symm hbc) hσb
  have Jb : K.JJ b = K.Sq a := JJ_eq (by omega) hab.symm hac hbc hσc
  -- `|T_b ∩ [0,q]| = u_b(α_a)`, using `q + 1 ∉ T_b`
  have hskip : ∀ {X Y Z : Fin 3}, X ≠ Y → Y ≠ Z → X ≠ Z → K.aa N X = K.q + 2 →
      K.uu N Y (K.aa N X) = ((K.TT N Y).card : ℤ) := by
    intro X Y Z hXY hYZ hXZ hα
    rw [card_TT, uu_eq, uu_eq, hα]
    have := hS.not_mem_top hXY.symm hXZ hYZ
    rw [hα] at this
    rw [cnt_skip (H := K.H N Y) (u := K.t N Y - (K.q + 2)) (by convert this using 2)]
    congr 1; ring
  have cb := hskip hab hbc hac hxa
  have cc := hskip hac (Ne.symm hbc) hab hxa
  have bS : (K.TT N b).card = (K.Sq a).card := by
    have : ((K.TT N b).card : ℤ) = (K.Sq a).card := by rw [card_Sq]; omega
    exact_mod_cast this
  have cS : (K.TT N c).card = (K.Sq a).card := by
    have : ((K.TT N c).card : ℤ) = (K.Sq a).card := by rw [card_Sq]; omega
    exact_mod_cast this
  -- `T_b ∩ [0,q] = S_a ∩ [0,q]`, `T_a ∩ [0,q] = S_a ∩ [0,q]`
  have Tb : K.TT N b = K.Sq a := by
    have hsub := TT_sub_JJ (K := K) hn (Ne.symm hbc) (Ne.symm hab) (Ne.symm hac) hzc
    rw [Jc] at hsub
    exact eq_of_subset_of_card_le hsub (by rw [bS])
  have Ta : K.TT N a = K.Sq a := by
    have hsub := TT_sub_JJ (K := K) hn (Ne.symm hab) hac hbc hyb
    rw [Jb] at hsub
    have : ((K.TT N a).card : ℤ) = (K.Sq a).card := by rw [card_TT, hua, card_Sq]
    exact eq_of_subset_of_card_le hsub (by exact_mod_cast this.symm.le)
  -- the partition of `[0, q̂]`
  have ea := K.aa_eq N hab hbc hac
  have hdisj : Disjoint (K.TT N b) ((K.TT N c).image (fun u => K.q + 1 - u)) := by
    rw [disjoint_left]; intro u hu hu'
    obtain ⟨u', hu'', rfl⟩ := mem_image.1 hu'
    have h1 := (mem_filter.1 hu).2; have h2 := (mem_filter.1 hu'').2
    have : K.m a ∈ K.H N b + K.H N c := mem_add.2 ⟨_, h1, _, h2, by omega⟩
    rw [← K.FF_eq N hab hbc hac] at this
    exact K.m_nmem N a this
  have hsub : K.TT N b ∪ (K.TT N c).image (fun u => K.q + 1 - u) ⊆ Icc 0 (K.q + 1) := by
    intro u hu
    rcases mem_union.1 hu with hu | hu
    · have := mem_Icc.1 (mem_filter.1 hu).1; exact mem_Icc.2 ⟨by omega, by omega⟩
    · obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
      have := mem_Icc.1 (mem_filter.1 hu').1; exact mem_Icc.2 ⟨by omega, by omega⟩
  have hfull : K.TT N b ∪ (K.TT N c).image (fun u => K.q + 1 - u) = Icc 0 (K.q + 1) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ sub_right_injective]
    have : ((Icc 0 (K.q + 1)).card : ℤ) = K.q + 2 := by rw [icard (by omega)]; ring
    have h1 : ((K.TT N b).card : ℤ) + (K.TT N c).card = K.q + 2 := by omega
    omega
  have hqm : K.q ∈ Icc 0 (K.q + 1) := mem_Icc.2 ⟨by omega, by omega⟩
  rw [← hfull] at hqm
  have h1c : K.t N c - 1 ∈ K.H N c := by
    rcases mem_union.1 hqm with h | h
    · rw [Tb] at h; exact absurd (mem_filter.1 h).1 (q_nmem a)
    · obtain ⟨u', hu', hu'e⟩ := mem_image.1 h
      have : u' = 1 := by omega
      subst this; exact (mem_filter.1 hu').2
  -- the climb
  have eb := K.aa_eq N (Ne.symm hab) hac hbc
  have climb : ∀ j : ℕ, (j : ℤ) ≤ K.q - 1 → (j : ℤ) ∈ K.TT N a := by
    intro j
    induction j with
    | zero =>
      intro _
      exact mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by omega⟩, by simpa using t_mem hn a⟩
    | succ j ih =>
      intro hj
      have hj' := ih (by push_cast at hj; omega)
      have hw := (mem_filter.1 hj').2
      have hs : (K.t N a - j) + (K.t N c - 1) ∈ K.FF N b := by
        rw [K.FF_eq N (Ne.symm hab) hac hbc]; exact add_mem_add hw h1c
      have hJ : ((j + 1 : ℕ) : ℤ) ∈ K.JJ b := by
        refine mem_JJ.2 ⟨by positivity, by push_cast at hj ⊢; omega, ?_⟩
        have := FF_hole hs
        push_cast
        rwa [show K.t N a - j + (K.t N c - 1) - K.m b = K.q - (j + 1) by omega] at this
      rw [Jb, ← Ta] at hJ
      exact hJ
  have hq1 := climb (K.q - 1).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at hq1
  have hw := (mem_filter.1 hq1).2
  have : K.m b ∈ K.H N a + K.H N c := mem_add.2 ⟨_, hw, _, h1c, by omega⟩
  rw [← K.FF_eq N (Ne.symm hab) hac hbc] at this
  exact K.m_nmem N b this

end S5

end BridgePlan.HalfB
