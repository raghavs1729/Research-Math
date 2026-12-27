import P.Bridge.HalfB.ContainedD
import P.Bridge.HalfB.APz

/-!
# Block `HalfB`: the half turn, Lemmas w8b-meet and w8b-pair in deficit form

w8b-s5.tex, Section "The half turn". The half-integer coordinates of the text (`B_X`, `b_X`, `l_X`)
are replaced by deficits: for a permutation `(X, Y, Z)`, `X` meets `Y` iff `m_Z < t_Y` (Lemma
w8b-meet (a)); `β + β' < q` for `β = l_X − v`, `β' = l_Y − v'` iff `v + v' > m_Z`.
* `meet_b`: if `X` meets `Y`, `h_X + [α_Z ≤ q] ≤ P_Z` (Lemma w8b-meet (b)).
* `pair_low`: `|H_Y ∩ [0, m_X]| + |H_Z ∩ [0, m_X]| ≤ m_X + 1`, with `ρ_V = |H_V ∩ (m_X, ∞)|`.
* `pair_cd`: if `Y` meets `Z`, `ρ_Z + h_Y − 1 ≤ P_X`.
* `m_eq'`: Lemma w8b-pos (a) for a permutation.
* `pair_c_ap`, `pair_c_one`: the end of Lemma w8b-pair (c): when the three numbers vanish, `H_Y, H_Z`
  are progressions from `0` with one step (if some `ρ ≥ 2`), or equal (if `ρ_Y = ρ_Z = 1`).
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

theorem FFp {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    K.m X ∉ K.H N Y + K.H N Z := by
  rw [← K.FF_eq N hXY hYZ hXZ]; exact K.m_nmem N X

/-- **Lemma w8b-meet (b)**: if `X` meets `Y` (`m_Z < t_Y`), `h_X + [α_Z ≤ q] ≤ P_Z`. -/
theorem meet_b {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (hm : K.m Z < K.t N Y) :
    K.h N X + (if K.aa N Z ≤ K.q then 1 else 0) ≤ K.P N Z := by
  have hn := hS.n_nn
  have h1 := cnt_le_ups (H := K.H N X) (t_mem hn Y) (hS.FFp hXZ.symm hXY hYZ.symm) (u := -1)
    (by omega)
  rw [cnt_neg_one (fun w hw => H_nonneg hw)] at h1
  have hm0 : 0 ≤ K.m Z := by have := hS.m_pos Z; omega
  have hh : K.h N X = ((K.H N X).card : ℤ) := rfl
  split_ifs with h
  · have := ups_le_P_ref hS.hc hXZ.symm hXY hYZ.symm hm0 h; omega
  · have := ups_le_P' hS.hc hXZ.symm hXY hYZ.symm hm0; omega

/-- `|H_Y ∩ [0, m_X]| + |H_Z ∩ [0, m_X]| ≤ m_X + 1`. -/
theorem pair_low {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    (K.h N Y - cnt (K.H N Y) (K.m X)) + (K.h N Z - cnt (K.H N Z) (K.m X)) ≤ K.m X + 1 := by
  have hn := hS.n_nn
  have hm := hS.FFp hXY hYZ hXZ
  have l := low_pair (fun w hw => H_nonneg hw) (fun w hw => H_nonneg hw)
    (by have := hS.m_pos X; omega) hm
  rw [cnt_pred (zero_mem_H hn Z) hm, cnt_pred (zero_mem_H hn Y) (by rw [add_comm]; exact hm)] at l
  exact l

/-- If `Y` meets `Z` (`m_X < t_Z`): `ρ_Z + h_Y − 1 ≤ P_X`. -/
theorem pair_cd {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (hm : K.m X < K.t N Z) :
    cnt (K.H N Z) (K.m X) + K.h N Y - 1 ≤ K.P N X := by
  have hn := hS.n_nn
  have hr : 1 ≤ cnt (K.H N Z) (K.m X) := Primary.cnt_pos (t_mem hn Z) hm
  have := cd_ups (H := K.H N Y) (fun w hw => H_nonneg hw) ⟨0, zero_mem_H hn Y⟩ hr
  have := ups_le_P' hS.hc hXY hYZ hXZ (by have := hS.m_pos X; omega)
  have hh : K.h N Y = ((K.H N Y).card : ℤ) := rfl
  omega

/-- Lemma w8b-pos (a) for a permutation. -/
theorem m_eq' {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    K.m X = K.U N + K.h N X - 3 - K.e X - K.d N Y - K.d N Z - K.sg Y - K.sg Z - K.Pp N X -
      K.Ap N - K.q := by
  have := D_identity hS.hc X
  have hm : K.m X = K.D X - K.q := rfl
  simp only [beta] at this
  rcases others hXY hYZ hXZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem h_two (i : Fin 3) : 2 ≤ K.h N i :=
  two_le_h_of_long hS.hc hS.q2 hS.long hS.e0 i

/-- The sums above `m_X` when the first two numbers of Lemma w8b-pair (c) vanish. -/
theorem sums_eq {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (hY : K.m X < K.t N Y)
    (h1 : K.P N X = cnt (K.H N Y) (K.m X) + K.h N Z - 1) :
    K.H N Z + (K.H N Y).filter (fun w => K.m X < w) = (K.H N Y + K.H N Z).filter (fun s => K.m X < s) ∧
      ((K.H N Z + (K.H N Y).filter (fun w => K.m X < w)).card : ℤ) =
        K.h N Z + cnt (K.H N Y) (K.m X) - 1 := by
  have hn := hS.n_nn
  have hsub : K.H N Z + (K.H N Y).filter (fun w => K.m X < w) ⊆
      (K.H N Y + K.H N Z).filter (fun s => K.m X < s) := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    have := H_nonneg ha
    exact mem_filter.2 ⟨by rw [show a + b = b + a by ring]; exact add_mem_add hb1 ha, by omega⟩
  have hup := ups_le_P' hS.hc hXY hYZ hXZ (by have := hS.m_pos X; omega)
  have hne : ((K.H N Y).filter (fun w => K.m X < w)).Nonempty := ⟨_, mem_filter.2 ⟨t_mem hn Y, hY⟩⟩
  have hcd := cd_card (H := K.H N Z) ⟨0, zero_mem_H (K := K) hn Z⟩ hne
  have e1 : ((K.H N Y).filter (fun w => K.m X < w)).card = cnt (K.H N Y) (K.m X) := rfl
  have hh : K.h N Z = ((K.H N Z).card : ℤ) := rfl
  unfold ups at hup
  have hc := card_le_card hsub
  have heq := eq_of_subset_of_card_le hsub (by
    have : (((K.H N Y + K.H N Z).filter (fun s => K.m X < s)).card : ℤ) ≤
      ((K.H N Z + (K.H N Y).filter (fun w => K.m X < w)).card : ℤ) := by rw [e1] at hcd; omega
    exact_mod_cast this)
  refine ⟨heq, ?_⟩
  have : ((K.H N Z + (K.H N Y).filter (fun w => K.m X < w)).card : ℤ) ≤
    ((K.H N Y + K.H N Z).filter (fun s => K.m X < s)).card := by exact_mod_cast hc
  rw [e1] at hcd; omega

/-- **Lemma w8b-pair (c)**, progression part, oriented (`ρ_Y ≥ 2`). -/
theorem pair_c_ap1 {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hY : K.m X < K.t N Y) (hZ : K.m X < K.t N Z)
    (h1 : K.P N X = cnt (K.H N Y) (K.m X) + K.h N Z - 1)
    (h2 : K.P N X = cnt (K.H N Z) (K.m X) + K.h N Y - 1) (hρ : 2 ≤ cnt (K.H N Y) (K.m X)) :
    ∃ g > 0, K.H N Y = ap 0 g (K.H N Y).card ∧ K.H N Z = ap 0 g (K.H N Z).card := by
  classical
  have hn := hS.n_nn
  obtain ⟨e1, c1⟩ := hS.sums_eq hXY hYZ hXZ hY h1
  obtain ⟨e2, c2⟩ := hS.sums_eq hXZ hYZ.symm hXY hZ h2
  rw [add_comm (K.H N Z) (K.H N Y)] at e2
  set RY := (K.H N Y).filter (fun w => K.m X < w)
  set RZ := (K.H N Z).filter (fun w => K.m X < w)
  have eRY : (RY.card : ℤ) = cnt (K.H N Y) (K.m X) := rfl
  have eRZ : (RZ.card : ℤ) = cnt (K.H N Z) (K.m X) := rfl
  have hZ2 := hS.h_two Z; have hY2 := hS.h_two Y
  have hhZ : K.h N Z = ((K.H N Z).card : ℤ) := rfl
  have hhY : K.h N Y = ((K.H N Y).card : ℤ) := rfl
  obtain ⟨d, hd, a0, b0, hHZ, hRY⟩ := ap_of_common (K.H N Z) RY (by omega) (by omega) (by omega)
  have hHZ0 := ap_zero hd hHZ (zero_mem_H hn Z) (fun w hw => H_nonneg hw)
  have hS1 : K.H N Z + RY = ap b0 d ((K.H N Z).card + RY.card - 1) := by
    rw [hHZ0, hRY]; conv_lhs => rw [ap_add (by omega) (by omega)]
    rw [card_ap hd, card_ap hd]
  have hrZ1 : 1 ≤ cnt (K.H N Z) (K.m X) := Primary.cnt_pos (t_mem hn Z) hZ
  rcases (show 2 ≤ RZ.card ∨ RZ.card = 1 by omega) with hz2 | hz1
  · obtain ⟨d', hd', a1, b1, hHY, hRZ⟩ := ap_of_common (K.H N Y) RZ (by omega) hz2 (by omega)
    have hHY0 := ap_zero hd' hHY (zero_mem_H hn Y) (fun w hw => H_nonneg hw)
    have hS2 : K.H N Y + RZ = ap b1 d' ((K.H N Y).card + RZ.card - 1) := by
      rw [hHY0, hRZ]; conv_lhs => rw [ap_add (by omega) (by omega)]
      rw [card_ap hd', card_ap hd']
    have hnn : (K.H N Z).card + RY.card - 1 = (K.H N Y).card + RZ.card - 1 := by omega
    have heq : ap b0 d ((K.H N Z).card + RY.card - 1) = ap b1 d' ((K.H N Z).card + RY.card - 1) := by
      rw [← hS1, e1, ← e2, hS2, hnn]
    have := ap_step_eq hd hd' (by omega) heq
    subst this
    exact ⟨d, hd, hHY0, hHZ0⟩
  · -- `R_Z = {t_Z}`
    have hRZ : RZ = {K.t N Z} := by
      obtain ⟨u, hu⟩ := card_eq_one.1 hz1
      have : K.t N Z ∈ RZ := mem_filter.2 ⟨t_mem hn Z, hZ⟩
      rw [hu] at this ⊢; rw [mem_singleton] at this; rw [this]
    have hHYe : K.H N Y = (ap b0 d ((K.H N Z).card + RY.card - 1)).image (· - K.t N Z) := by
      rw [← hS1, e1, ← e2, hRZ]
      ext v; simp only [mem_image, mem_add, mem_singleton]
      constructor
      · intro hv; exact ⟨v + K.t N Z, ⟨v, hv, _, rfl, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨w, hw, _, rfl, rfl⟩, rfl⟩; simpa using hw
    have himg : (ap b0 d ((K.H N Z).card + RY.card - 1)).image (· - K.t N Z) =
        ap (b0 - K.t N Z) d ((K.H N Z).card + RY.card - 1) := by
      ext v; simp only [mem_image, mem_ap]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, by ring⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨_, ⟨j, hj, rfl⟩, by ring⟩
    rw [himg] at hHYe
    have hc : (K.H N Y).card = (K.H N Z).card + RY.card - 1 := by
      rw [hHYe, card_ap hd]
    rw [← hc] at hHYe
    exact ⟨d, hd, ap_zero hd hHYe (zero_mem_H hn Y) (fun w hw => H_nonneg hw), hHZ0⟩

/-- **Lemma w8b-pair (c)**, progression part. -/
theorem pair_c_ap {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hY : K.m X < K.t N Y) (hZ : K.m X < K.t N Z)
    (h1 : K.P N X = cnt (K.H N Y) (K.m X) + K.h N Z - 1)
    (h2 : K.P N X = cnt (K.H N Z) (K.m X) + K.h N Y - 1)
    (hρ : 2 ≤ cnt (K.H N Y) (K.m X) ∨ 2 ≤ cnt (K.H N Z) (K.m X)) :
    ∃ g > 0, K.H N Y = ap 0 g (K.H N Y).card ∧ K.H N Z = ap 0 g (K.H N Z).card := by
  rcases hρ with h | h
  · exact hS.pair_c_ap1 hXY hYZ hXZ hY hZ h1 h2 h
  · obtain ⟨g, hg, a, b⟩ := hS.pair_c_ap1 hXZ hYZ.symm hXY hZ hY h2 h1 h
    exact ⟨g, hg, b, a⟩

/-- **Lemma w8b-pair (c)** with `ρ_Y = ρ_Z = 1`: `H_Y = H_Z`. -/
theorem pair_c_one {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hY : K.m X < K.t N Y) (hZ : K.m X < K.t N Z)
    (h1 : K.P N X = cnt (K.H N Y) (K.m X) + K.h N Z - 1)
    (h2 : K.P N X = cnt (K.H N Z) (K.m X) + K.h N Y - 1)
    (hρY : cnt (K.H N Y) (K.m X) = 1) (hρZ : cnt (K.H N Z) (K.m X) = 1) :
    K.H N Y = K.H N Z := by
  classical
  have hn := hS.n_nn
  obtain ⟨e1, -⟩ := hS.sums_eq hXY hYZ hXZ hY h1
  obtain ⟨e2, -⟩ := hS.sums_eq hXZ hYZ.symm hXY hZ h2
  rw [add_comm (K.H N Z) (K.H N Y)] at e2
  have one : ∀ {V : Fin 3}, K.m X < K.t N V → cnt (K.H N V) (K.m X) = 1 →
      (K.H N V).filter (fun w => K.m X < w) = {K.t N V} := by
    intro V hV hρ
    have hc : ((K.H N V).filter (fun w => K.m X < w)).card = 1 := by
      have : (((K.H N V).filter (fun w => K.m X < w)).card : ℤ) = 1 := hρ
      exact_mod_cast this
    obtain ⟨u, hu⟩ := card_eq_one.1 hc
    have : K.t N V ∈ (K.H N V).filter (fun w => K.m X < w) := mem_filter.2 ⟨t_mem hn V, hV⟩
    rw [hu] at this ⊢; rw [mem_singleton] at this; rw [this]
  rw [one hY hρY] at e1; rw [one hZ hρZ] at e2
  have heq : K.H N Z + {K.t N Y} = K.H N Y + {K.t N Z} := by rw [e1, e2]
  have hmin : ∀ {V W : Fin 3}, ∀ x ∈ K.H N V + {K.t N W}, K.t N W ≤ x := by
    intro V W x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hx
    rw [mem_singleton] at hb; have := H_nonneg ha; omega
  have hmem : ∀ {V W : Fin 3}, K.t N W ∈ K.H N V + {K.t N W} := fun {V W} =>
    mem_add.2 ⟨0, zero_mem_H hn V, _, mem_singleton_self _, by ring⟩
  have htt : K.t N Y = K.t N Z := by
    have a1 := hmin (V := Y) (W := Z) _ (heq ▸ (hmem (V := Z) (W := Y)))
    have a2 := hmin (V := Z) (W := Y) _ (heq.symm ▸ (hmem (V := Y) (W := Z)))
    omega
  rw [htt] at heq
  ext v
  constructor
  · intro hv
    have : v + K.t N Z ∈ K.H N Z + {K.t N Z} := by
      rw [heq]; exact mem_add.2 ⟨v, hv, _, mem_singleton_self _, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 this
    rw [mem_singleton] at hb; subst hb
    have : a = v := by linarith
    rwa [← this]
  · intro hv
    have : v + K.t N Z ∈ K.H N Y + {K.t N Z} := by
      rw [← heq]; exact mem_add.2 ⟨v, hv, _, mem_singleton_self _, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 this
    rw [mem_singleton] at hb; subst hb
    have : a = v := by linarith
    rwa [← this]

end S5

end BridgePlan.HalfB
