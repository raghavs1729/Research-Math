import P.Bridge.HalfB.Stage5

/-!
# Block `HalfB`: Proposition w8b-tail (the price of a tail)

w8b-s5.tex, Section "The price of a tail", Proposition w8b-tail, in the Stage 5 setting `S5`.
Labels `α_a ≥ α_b ≥ α_c` (`x, y, z`).
* `Pp_pos_iff'`: `a_X > 0` iff `α_X > q̂` (Lemma w8b-five (e), from `S5.forced`).
* `tail_a`: `a_b = a_c = 0`, `α_b ≤ q̂` (five (e), (f)).
* `cnt_gap`: `u_A(y) ≤ u_A(z) + (y − z) − 1_{y > z}` (`y − 1 ∉ T_A`).
* `hole_count` (the count of (tp8)): if `t_a < α_X ≤ q̂`, then `k = α_X − t_a ≥ 2` and
  `2P_X ≥ 2h_a + k − 2 − σ_X + 2ε_X`.
* `tail`: **Proposition w8b-tail**: `α_b = q̂`, `e = 0`, and either `α_a > q̂ = α_c`, `a = 1`, or
  `α_a = q̂ > α_c`, `a = 0`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

/-- Elements of `H` in `(u, u']`, `u < u'`, with `u + 1 ∉ H`: at most `u' − u − 1`. -/
theorem cnt_gap {H : Finset ℤ} {u u' : ℤ} (hlt : u < u') (hu : u + 1 ∉ H) :
    cnt H u ≤ cnt H u' + (u' - u) - 1 := by
  unfold cnt
  have e := card_filter_add_card_filter_not (s := H.filter (fun w => u < w)) (fun w => u' < w)
  have e1 : (H.filter (fun w => u < w)).filter (fun w => u' < w) = H.filter (fun w => u' < w) := by
    ext w; simp only [mem_filter]; constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  have hs : (H.filter (fun w => u < w)).filter (fun w => ¬ u' < w) ⊆ Icc (u + 2) u' := by
    intro w hw
    simp only [mem_filter] at hw
    obtain ⟨⟨hw, h1⟩, h2⟩ := hw
    refine mem_Icc.2 ⟨?_, by omega⟩
    rcases (show w = u + 1 ∨ u + 2 ≤ w by omega) with h | h
    · exact absurd (h ▸ hw) hu
    · exact h
  have := card_le_card hs
  rw [Int.card_Icc] at this
  rw [e1] at e
  have : ((u' + 1 - (u + 2)).toNat : ℤ) ≤ u' - u - 1 := by
    rcases le_or_gt 0 (u' + 1 - (u + 2)) with h | h
    · rw [Int.toNat_of_nonneg h]; omega
    · rw [Int.toNat_of_nonpos (by omega)]; omega
  omega

/-- Elements of a nonnegative `H` in `[0, u]`: `|H| ≤ cnt H u + u + 1` (`u ≥ −1`). -/
theorem card_le_cnt {H : Finset ℤ} (hnn : ∀ w ∈ H, 0 ≤ w) {u : ℤ} (hu : -1 ≤ u) :
    (H.card : ℤ) ≤ cnt H u + u + 1 := by
  unfold cnt
  have e := card_filter_add_card_filter_not (s := H) (fun w => u < w)
  have hs : H.filter (fun w => ¬ u < w) ⊆ Icc 0 u := by
    intro w hw; simp only [mem_filter] at hw; exact mem_Icc.2 ⟨hnn w hw.1, by omega⟩
  have h1 := card_le_card hs
  rw [Int.card_Icc] at h1
  have h2 : ((u + 1 - 0).toNat : ℤ) = u + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
  have : ((H.filter (fun w => ¬ u < w)).card : ℤ) ≤ ((u + 1 - 0).toNat : ℤ) := by exact_mod_cast h1
  omega

theorem icard {a b : ℤ} (h : a ≤ b + 1) : ((Icc a b).card : ℤ) = b + 1 - a := by
  rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]

namespace S5

variable (hS : S5 K N)
include hS

/-- **`a_X > 0` iff `α_X > q̂`** (Lemma w8b-five (e)). -/
theorem Pp_pos_iff' (i : Fin 3) : 0 < K.Pp N i ↔ K.q + 1 < K.aa N i := by
  have hn := hS.n_nn
  constructor
  · intro hP
    unfold Pp at hP
    obtain ⟨w', hw'⟩ := card_pos.1 (by exact_mod_cast hP)
    rw [mem_sdiff, mem_Icc] at hw'
    have := FF_le_tt (hS.forced i w' (by omega) hw'.1.2 hw'.2)
    simp only [aa]; omega
  · intro ha
    have hs := tt_mem (K := K) hn i
    have hle := FF_le hS.hc hs
    unfold Pp
    have : K.t N (j3 i) + K.t N (k3 i) - K.m i ∈ (Icc (K.q + 1) (N - K.m i)) \ K.S i := by
      rw [mem_sdiff, mem_Icc]
      refine ⟨⟨?_, by omega⟩, FF_hole hs⟩
      simp only [aa] at ha; omega
    have := card_pos.2 ⟨_, this⟩
    omega

theorem Pp_zero (i : Fin 3) (h : K.aa N i ≤ K.q + 1) : K.Pp N i = 0 := by
  have := Pp_nonneg (K := K) N i
  by_contra hc
  have := (hS.Pp_pos_iff' i).1 (by omega)
  omega

/-- `a_b = a_c = 0` and `α_b ≤ q̂`. -/
theorem tail_a {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : K.aa N b ≤ K.aa N a) (h2 : K.aa N c ≤ K.aa N b) :
    K.aa N b ≤ K.q + 1 ∧ K.Pp N b = 0 ∧ K.Pp N c = 0 := by
  have hb : K.aa N b ≤ K.q + 1 := by
    by_contra hc; push Not at hc
    exact hS.f a b hab (by omega) hc
  exact ⟨hb, hS.Pp_zero b hb, hS.Pp_zero c (by omega)⟩

/-- `u_a(v) ≤ P_X − ε_X` for `v ≤ α_X` (`ε_X = 1` iff `α_X ≤ q`). -/
theorem uu_le_P {a X Y : Fin 3} (haX : a ≠ X) (hXY : X ≠ Y) (haY : a ≠ Y) {v : ℤ}
    (hv : v ≤ K.aa N X) :
    K.uu N a v + (if K.aa N X ≤ K.q then 1 else 0) ≤ K.P N X := by
  have hn := hS.n_nn
  have h1 := uu_le_ups (K := K) hn haX.symm haY hXY (v := v) hv
  have hm : 0 ≤ K.m X := by have := hS.m_pos X; omega
  split_ifs with h
  · have := ups_le_P_ref hS.hc haX.symm haY hXY hm h; omega
  · have := ups_le_P' hS.hc haX.symm haY hXY hm; omega

/-- `α_X − 1 ∉ T_a`, i.e. `t_a − α_X + 1 ∉ H_a`. -/
theorem not_mem_top {a X Y : Fin 3} (haX : a ≠ X) (hXY : X ≠ Y) (haY : a ≠ Y) :
    K.t N a - K.aa N X + 1 ∉ K.H N a := by
  intro hm
  have e := K.aa_eq N haX.symm haY hXY
  have : K.m X ∈ K.H N a + K.H N Y := mem_add.2 ⟨_, hm, _, t_mem hS.n_nn Y, by omega⟩
  rw [← K.FF_eq N haX.symm haY hXY] at this
  exact K.m_nmem N X this

/-- The count of (tp8). -/
theorem hole_count {a X Y : Fin 3} (haX : a ≠ X) (hXY : X ≠ Y) (haY : a ≠ Y)
    (h1 : K.t N a < K.aa N X) (h2 : K.aa N X ≤ K.q + 1) :
    2 ≤ K.aa N X - K.t N a ∧
    2 * K.h N a + (K.aa N X - K.t N a) - 2 - K.sg X + 2 * (if K.aa N X ≤ K.q then 1 else 0) ≤
      2 * K.P N X := by
  classical
  have hn := hS.n_nn
  have hq := hS.hc.q_nn
  have e := K.aa_eq N haX.symm haY hXY
  set k := K.aa N X - K.t N a with hk
  -- `k ≥ 2`
  have tYm : K.t N Y ≠ K.m X := by
    intro h
    have : K.m X ∈ K.H N a + K.H N Y := mem_add.2 ⟨0, zero_mem_H hn a, _, t_mem hn Y, by omega⟩
    rw [← K.FF_eq N haX.symm haY hXY] at this
    exact K.m_nmem N X this
  have hk2 : 2 ≤ k := by omega
  refine ⟨hk2, ?_⟩
  have hwin := q_le_window hS.hc X
  have ta0 := H_nonneg (t_mem (K := K) hn a)
  -- (β): `2n ≤ k + σ_X` with `n = |S_X ∩ [0, k − 2]|`
  set SX := (K.S X).filter (fun v => v ≤ k - 2) with hSX
  have hnb : 2 * (SX.card : ℤ) ≤ k + K.sg X := by
    have hne : ((Icc (k - 1) K.q).filter (fun v => v ∉ K.JJ Y)).Nonempty :=
      ⟨K.q, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, q_notMem_JJ Y⟩⟩
    set w := ((Icc (k - 1) K.q).filter (fun v => v ∉ K.JJ Y)).min' hne with hw
    have hwm := min'_mem _ hne
    rw [← hw, mem_filter, mem_Icc] at hwm
    have hgap : ∀ v, k - 1 ≤ v → v < w → v ∈ K.JJ Y := by
      intro v h1 h2; by_contra hv
      have hle : w ≤ v := by
        rw [hw]; exact min'_le _ v (mem_filter.2 ⟨mem_Icc.2 ⟨h1, by omega⟩, hv⟩)
      omega
    set SA := (K.S a).filter (fun v => v ≤ w - 1)
    -- `T₁ = (S_X ∩ [0,k−2]) ∪ [k−1, w−1] ⊆ (S_a ∩ [0, w−1]) ∪ (J_Y ∖ S_a)`
    have hT1 : SX ∪ Icc (k - 1) (w - 1) ⊆ SA ∪ (K.JJ Y \ K.S a) := by
      intro v hv
      have hvJ : v ∈ K.JJ Y := by
        rcases mem_union.1 hv with hv | hv
        · obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
          exact S_sub_JJ' hXY.symm hv1 (by omega)
        · obtain ⟨hv1, hv2⟩ := mem_Icc.1 hv; exact hgap v hv1 (by omega)
      have hvw : v ≤ w - 1 := by
        rcases mem_union.1 hv with hv | hv
        · have := (mem_filter.1 hv).2; omega
        · exact (mem_Icc.1 hv).2
      by_cases hva : v ∈ K.S a
      · exact mem_union_left _ (mem_filter.2 ⟨hva, hvw⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨hvJ, hva⟩)
    have hd1 : Disjoint SX (Icc (k - 1) (w - 1)) := by
      rw [disjoint_left]; intro v h1 h2
      have := (mem_filter.1 h1).2; have := (mem_Icc.1 h2).1; omega
    have c1 := card_le_card hT1
    rw [card_union_of_disjoint hd1] at c1
    have c2 := card_union_le SA (K.JJ Y \ K.S a)
    have c3 : ((K.JJ Y \ K.S a).card : ℤ) = K.sg X := card_JJ_sub' hq haY.symm haX hXY.symm
    have c4 : ((Icc (k - 1) (w - 1)).card : ℤ) = w - k + 1 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
    -- `S_a ∩ [0, w−1]` and `w − S_X ∩ [0, k−2]` are disjoint in `[0, w]`
    have hdisj : Disjoint SA (SX.image (fun s => w - s)) := by
      rw [disjoint_left]; intro v h1 h2
      obtain ⟨s, hs, rfl⟩ := mem_image.1 h2
      obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
      obtain ⟨hv1, -⟩ := mem_filter.1 h1
      have hsb := K.sub X hs1; simp only [mem_Icc] at hsb
      have := sum_mem_JJ' (K := K) haY.symm haX hXY.symm hv1 hs1 (by omega)
      rw [sub_add_cancel] at this
      exact hwm.2 this
    have hsub2 : SA ∪ SX.image (fun s => w - s) ⊆ Icc 0 w := by
      intro v hv
      rcases mem_union.1 hv with hv | hv
      · obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
        have := K.sub a hv1; simp only [mem_Icc] at this; exact mem_Icc.2 ⟨this.1, by omega⟩
      · obtain ⟨s, hs, rfl⟩ := mem_image.1 hv
        obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
        have := K.sub X hs1; simp only [mem_Icc] at this; exact mem_Icc.2 ⟨by omega, by omega⟩
    have c5 : ((SA ∪ SX.image (fun s => w - s)).card : ℤ) ≤ (Icc 0 w).card := by
      exact_mod_cast card_le_card hsub2
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ sub_right_injective, icard (by omega)]
      at c5
    push_cast at c1 c2 c5
    omega
  -- (α): the holes of `X` in `[0, N − m_X]`
  set Hb := (Icc 0 (N - K.m X)) \ K.S X
  set A1 := (Icc 0 (k - 2)) \ K.S X
  set A2 := (K.H N a).image (fun w => w + K.t N Y - K.m X)
  set A3 : Finset ℤ := if K.aa N X ≤ K.q then {K.q} else ∅
  have hA1 : A1 ⊆ Hb := fun v hv => by
    obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
    exact mem_sdiff.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hv1).1, by have := (mem_Icc.1 hv1).2; omega⟩, hv2⟩
  have hA2 : A2 ⊆ Hb := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    have hs : w + K.t N Y ∈ K.FF N X := by
      rw [K.FF_eq N haX.symm haY hXY]; exact add_mem_add hw (t_mem hn Y)
    have := FF_le hS.hc hs; have := H_nonneg hw
    exact mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, FF_hole hs⟩
  have hA3 : A3 ⊆ Hb := fun v hv => by
    simp only [A3] at hv
    split_ifs at hv
    · rw [mem_singleton] at hv; subst hv
      exact mem_sdiff.2 ⟨mem_Icc.2 ⟨hq, hwin⟩, q_nmem X⟩
    · simp at hv
  have hA2r : ∀ v ∈ A2, k - 1 ≤ v ∧ v ≤ K.aa N X - 1 := fun v hv => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    have := H_nonneg hw; have := le_t hw; omega
  have d12 : Disjoint A1 A2 := by
    rw [disjoint_left]; intro v h1 h2
    have := (mem_Icc.1 (mem_sdiff.1 h1).1).2; have := (hA2r v h2).1; omega
  have d3 : Disjoint (A1 ∪ A2) A3 := by
    rw [disjoint_left]; intro v h1 h3
    simp only [A3] at h3
    split_ifs at h3 with hh
    · rw [mem_singleton] at h3; subst h3
      rcases mem_union.1 h1 with h | h
      · have := (mem_Icc.1 (mem_sdiff.1 h).1).2; omega
      · have := (hA2r _ h).2; omega
    · simp at h3
  have cH := card_le_card (union_subset (union_subset hA1 hA2) hA3)
  rw [card_union_of_disjoint d3, card_union_of_disjoint d12,
    card_image_of_injective _ (fun u v h => by simpa using h)] at cH
  have cA1 : (A1.card : ℤ) = (k - 1) - SX.card := by
    have h1 := card_sdiff_add_card_inter (Icc 0 (k - 2)) (K.S X)
    have h2 : Icc 0 (k - 2) ∩ K.S X = SX := by
      ext v; simp only [mem_inter, mem_Icc, SX, mem_filter]
      constructor
      · rintro ⟨⟨-, h⟩, hv⟩; exact ⟨hv, h⟩
      · rintro ⟨hv, h⟩; have := K.sub X hv; simp only [mem_Icc] at this; exact ⟨⟨this.1, h⟩, hv⟩
    rw [h2] at h1
    have : (((Icc 0 (k - 2)) \ K.S X).card : ℤ) + SX.card = (Icc 0 (k - 2)).card := by
      exact_mod_cast h1
    rw [icard (by omega)] at this
    simp only [A1]; omega
  have cA3 : (A3.card : ℤ) = if K.aa N X ≤ K.q then 1 else 0 := by
    simp only [A3]; split_ifs <;> simp
  have hP : (Hb.card : ℤ) = K.P N X := rfl
  have : ((A1.card + (K.H N a).card + A3.card : ℕ) : ℤ) ≤ Hb.card := by exact_mod_cast cH
  push_cast at this
  simp only [Config.h]
  omega

/-- The final arithmetic of Proposition w8b-tail. -/
theorem tail_arith (q x y z sa sb a e χ eB eC ind k da Ψ Sg : ℤ) (hq : 2 ≤ q)
    (hyx : y ≤ x) (hzy : z ≤ y) (hy2 : 2 ≤ y) (hyq : y ≤ q + 1)
    (hsa : 0 ≤ sa) (hsb : 0 ≤ sb) (ha0 : 0 ≤ a) (he0 : 0 ≤ e) (hepar : e % 2 = 0) (hχ : 0 ≤ χ)
    (hda : 0 ≤ da)
    (heB : (eB = 1 ∧ y ≤ q) ∨ (eB = 0 ∧ q < y)) (heC : (eC = 1 ∧ z ≤ q) ∨ (eC = 0 ∧ q < z))
    (hind : (ind = 1 ∧ z < y) ∨ (ind = 0 ∧ z = y)) (ha : 0 < a ↔ q + 1 < x)
    (hL : x + y + z - 2 * Ψ = 3 * (q + 1) - 3 + 2 * Sg + 4 * a + e)
    (hcase : sa + 2 * sb + 2 * a + e + χ + 3 * eB + eC + ind ≤ 3 ∨
      sa + 2 * a + e + χ + 2 * eB + 2 * eC + 2 * da ≤ 3 ∨
      (2 ≤ k ∧ 2 * sa + sb + 4 * a + 2 * e + 2 * χ + 6 * eB + 2 * eC + k + 4 * da ≤ 6)) :
    y = q + 1 ∧ e = 0 ∧ ((q + 1 < x ∧ z = q + 1 ∧ a = 1) ∨ (x = q + 1 ∧ z < q + 1 ∧ a = 0)) := by
  omega

/-- **Proposition w8b-tail** (the price of a tail). -/
theorem tail (hI : IntegerLemma) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : K.aa N b ≤ K.aa N a) (h2 : K.aa N c ≤ K.aa N b) :
    K.aa N b = K.q + 1 ∧ K.esum = 0 ∧
      ((K.q + 1 < K.aa N a ∧ K.aa N c = K.q + 1 ∧ K.Ap N = 1) ∨
        (K.aa N a = K.q + 1 ∧ K.aa N c < K.q + 1 ∧ K.Ap N = 0)) := by
  have hn := hS.n_nn
  obtain ⟨hyq, hPb, hPc⟩ := hS.tail_a hab hbc hac h1 h2
  have hχ := hS.primary_cfg hI hab hbc hac h1 (by omega)
  have hL := five_b_sum hS.hc
  rw [← sum3 (fun i => K.aa N i) hab hbc hac, ← sum3 (fun i => K.ss N i) hab hbc hac] at hL
  have hAp : K.Ap N = K.Pp N a + K.Pp N b + K.Pp N c := by
    have := sum3 (fun i => K.Pp N i) hab hbc hac; simp only [Ap]; linarith
  have hSg : K.Sg = K.sg a + K.sg b + K.sg c := by
    have := sum3 (fun i => K.sg i) hab hbc hac; simp only [Sg]; linarith
  have hes : K.esum = K.e a + K.e b + K.e c := by
    have := sum3 (fun i => K.e i) hab hbc hac; simp only [esum]; linarith
  have fa := five_a hS.hc a; have fb := five_a hS.hc b; have fc := five_a hS.hc c
  have sa := sg_nonneg hS.hc a; have sb := sg_nonneg hS.hc b; have sc := sg_nonneg hS.hc c
  have e0 : 0 ≤ K.esum := by have := hS.e0 a; have := hS.e0 b; have := hS.e0 c; omega
  have epar : K.esum % 2 = 0 := by
    have := hS.epar; have := sum3 (fun i => K.e i) hab hbc hac; simp only [esum]; omega
  have hq := hS.q2
  have Pa0 := Pp_nonneg (K := K) N a
  have hda := d_nonneg (K := K) N a
  have hssa : K.ss N a = K.d N a + K.t N a - 2 * K.h N a + 2 := rfl
  have ta0 := H_nonneg (t_mem (K := K) hn a)
  -- `y ≥ 2`
  have hy1 : 1 ≤ K.aa N b := by
    by_contra hy; push Not at hy
    have g := hS.five_g'' hab hbc hac 0 le_rfl (by omega) (by omega) ta0
    rw [uu_eq, sub_zero, cnt_top (fun w hw => le_t hw)] at g
    linarith
  have hy2 : 2 ≤ K.aa N b := by have := alpha_ne_one (K := K) hn b; omega
  -- the indicators
  have heB : ((if K.aa N b ≤ K.q then (1 : ℤ) else 0) = 1 ∧ K.aa N b ≤ K.q) ∨
      ((if K.aa N b ≤ K.q then (1 : ℤ) else 0) = 0 ∧ K.q < K.aa N b) := by
    split_ifs with h <;> [left; right] <;> exact ⟨rfl, by omega⟩
  have heC : ((if K.aa N c ≤ K.q then (1 : ℤ) else 0) = 1 ∧ K.aa N c ≤ K.q) ∨
      ((if K.aa N c ≤ K.q then (1 : ℤ) else 0) = 0 ∧ K.q < K.aa N c) := by
    split_ifs with h <;> [left; right] <;> exact ⟨rfl, by omega⟩
  have hind : ((if K.aa N c < K.aa N b then (1 : ℤ) else 0) = 1 ∧ K.aa N c < K.aa N b) ∨
      ((if K.aa N c < K.aa N b then (1 : ℤ) else 0) = 0 ∧ K.aa N c = K.aa N b) := by
    split_ifs with h <;> [left; right] <;> exact ⟨rfl, by omega⟩
  have uB := hS.uu_le_P hab hbc hac (v := K.aa N b) le_rfl
  have uC := hS.uu_le_P hac hbc.symm hab (v := K.aa N c) le_rfl
  have hcase : K.sg a + 2 * K.sg b + 2 * K.Pp N a + K.esum + (2 * K.P N a - K.aa N a +
        2 * (K.ss N b + K.ss N c)) + 3 * (if K.aa N b ≤ K.q then (1 : ℤ) else 0) +
        (if K.aa N c ≤ K.q then (1 : ℤ) else 0) + (if K.aa N c < K.aa N b then (1 : ℤ) else 0) ≤ 3 ∨
      K.sg a + 2 * K.Pp N a + K.esum + (2 * K.P N a - K.aa N a + 2 * (K.ss N b + K.ss N c)) +
        2 * (if K.aa N b ≤ K.q then (1 : ℤ) else 0) + 2 * (if K.aa N c ≤ K.q then (1 : ℤ) else 0) +
        2 * K.d N a ≤ 3 ∨
      (2 ≤ K.aa N b - K.t N a ∧ 2 * K.sg a + K.sg b + 4 * K.Pp N a + 2 * K.esum +
        2 * (2 * K.P N a - K.aa N a + 2 * (K.ss N b + K.ss N c)) +
        6 * (if K.aa N b ≤ K.q then (1 : ℤ) else 0) + 2 * (if K.aa N c ≤ K.q then (1 : ℤ) else 0) +
        (K.aa N b - K.t N a) + 4 * K.d N a ≤ 6) := by
    by_cases hyt : K.aa N b ≤ K.t N a
    · -- (tp7)
      left
      have g1 := hS.five_g'' hab hbc hac (K.aa N b) (by omega) le_rfl h2 hyt
      have g4 : K.uu N a (K.aa N b) ≤ K.uu N a (K.aa N c) + (K.aa N b - K.aa N c) -
          (if K.aa N c < K.aa N b then 1 else 0) := by
        split_ifs with hzy
        · rw [uu_eq, uu_eq]
          have := cnt_gap (H := K.H N a) (u := K.t N a - K.aa N b) (u' := K.t N a - K.aa N c)
            (by omega) (hS.not_mem_top hab hbc hac)
          linarith
        · have : K.aa N c = K.aa N b := by omega
          rw [this]; omega
      linarith
    · right
      push Not at hyt
      obtain ⟨hk, hB⟩ := hS.hole_count hab hbc hac hyt hyq
      by_cases hzt : K.t N a < K.aa N c
      · -- (tp9)
        left
        obtain ⟨-, hC⟩ := hS.hole_count hac hbc.symm hab hzt (by omega)
        linarith
      · -- (tp10)
        right
        push Not at hzt
        refine ⟨hk, ?_⟩
        have hc := card_le_cnt (H := K.H N a) (fun w hw => H_nonneg hw) (u := K.t N a - K.aa N c)
          (by omega)
        rw [← uu_eq] at hc
        have hh : K.h N a = ((K.H N a).card : ℤ) := rfl
        linarith
  rw [hPb, hPc] at hAp
  have := tail_arith hS K.q (K.aa N a) (K.aa N b) (K.aa N c) (K.sg a) (K.sg b) (K.Pp N a) (esum (K := K))
      (2 * K.P N a - K.aa N a + 2 * (K.ss N b + K.ss N c)) _ _ _ (K.aa N b - K.t N a) (K.d N a)
      (K.ss N a + K.ss N b + K.ss N c) (Sg (K := K)) hq h1 h2 hy2 hyq sa sb Pa0 e0 epar hχ hda heB heC hind
      (hS.Pp_pos_iff' a) (by rw [hAp] at hL; linarith) hcase
  rw [hAp]; simpa using this

end S5

end BridgePlan.HalfB