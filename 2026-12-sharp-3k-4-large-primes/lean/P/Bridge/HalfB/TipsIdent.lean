import P.Bridge.HalfB.TipsShort

/-!
# Block `HalfB`: Lemma w8b-tips, the identification of two `Good` short sets

Paper w8b-s4.tex, end of the proof of Lemma w8b-tips ("Identification"). For a `Good` row `X` (short,
`P⁺_X = 0`, `D_X = k_X − 1 = σ_Y + σ_Z`), with `w = D_X + 1`, the `w − 1` pairs `(a, w − a)` use every unit
of `(J_X ∖ S_Y) ∪ (J_X ∖ S_Z)` exactly once (`row_good`): `a ∈ S_Y ⟺ w − a ∉ S_Z` on `[1, w − 1]` and
`S_Y = S_Z = J_X` on `[w, q]`. With `d = 0` the interiors are reflections (`refl_of_d0`). Two `Good`
sets `X, Y = j3 X` with `h_X = h_Y` and `β_X = β_Y = 0` are then equal as sets of integers (`good_eq`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

/-- The data of a `Good` row. -/
structure GoodRow (K : Config p) (n : ℤ) (i : Fin 3) : Prop where
  short : K.D i < K.q
  Pp0 : K.Pp n i = 0
  Dk : K.D i = K.h n (j3 i) + K.h n (k3 i) - 1 - 1
  Dsg : K.D i = K.sg (j3 i) + K.sg (k3 i)

/-- **One row of the identification.** -/
theorem row_good {n : ℤ} (hc : K.CutHyp n) (hp : CommonProg K n 1) {i : Fin 3}
    (g : GoodRow K n i) :
    K.D i + 1 ∉ K.JJ i ∧ K.D i + 1 ≤ K.q ∧
    (∀ a, 1 ≤ a → a ≤ K.D i → (a ∈ K.S (j3 i) ↔ K.D i + 1 - a ∉ K.S (k3 i))) ∧
    (∀ v, K.D i + 1 ≤ v → v ≤ K.q →
      (v ∈ K.S (j3 i) ↔ v ∈ K.JJ i) ∧ (v ∈ K.S (k3 i) ↔ v ∈ K.JJ i)) := by
  classical
  have hq := hc.q_nn
  have hD0 := hc.D_nn i
  set D := K.D i with hDdef
  have hlow : ∀ v, 0 ≤ v → v ≤ D → v ∈ K.JJ i := fun v h1 h2 =>
    JJ_low hc hp i g.short h1 (by have := g.Dk; omega) h2
  obtain ⟨w', hw1, hw2, hw3, hw4⟩ := exists_w i g.short
  have hJ' : ∀ v, 0 ≤ v → v < w' → v ∈ K.JJ i := fun v h1 h2 => by
    rcases le_or_gt v D with h | h
    · exact hlow v h1 h
    · exact hw4 v h h2
  -- all pairs below `w'` are good, so `w' − 1 ≤ σ_Y + σ_Z = D`
  have hpc := K.pair_count hq i w' hw3 hw2
  have hall : (Icc 1 (w' - 1)).filter (fun a => a ∈ K.JJ i ∧ w' - a ∈ K.JJ i) = Icc 1 (w' - 1) := by
    apply filter_true_of_mem
    intro a ha; rw [mem_Icc] at ha
    exact ⟨hJ' a (by omega) (by omega), hJ' _ (by omega) (by omega)⟩
  rw [hall, Int.card_Icc] at hpc
  have hw : w' = D + 1 := by
    have : ((w' - 1 + 1 - 1).toNat : ℤ) = w' - 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
    have := g.Dsg; omega
  subst hw
  set w := D + 1
  refine ⟨hw3, hw2, ?_⟩
  -- the units
  set G := Icc (1 : ℤ) D
  set G1 := G.filter (fun a => a ∉ K.S (j3 i))
  set G2 := G.filter (fun a => w - a ∉ K.S (k3 i))
  have hGJ : ∀ a ∈ G, a ∈ K.JJ i ∧ w - a ∈ K.JJ i := by
    intro a ha; rw [mem_Icc] at ha
    exact ⟨hlow a (by omega) (by omega), hlow _ (by omega) (by omega)⟩
  have hcov : G ⊆ G1 ∪ G2 := by
    intro a ha
    by_cases h1 : a ∈ K.S (j3 i)
    · by_cases h2 : w - a ∈ K.S (k3 i)
      · exfalso
        rw [mem_Icc] at ha
        apply hw3
        have := K.sum_mem_JJ i h1 h2 (by omega)
        simpa using this
      · exact mem_union_right _ (mem_filter.2 ⟨ha, h2⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨ha, h1⟩)
  have s1 : G1 ⊆ K.JJ i \ K.S (j3 i) := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    exact mem_sdiff.2 ⟨(hGJ a ha1).1, ha2⟩
  have s2 : G2.image (fun a => w - a) ⊆ K.JJ i \ K.S (k3 i) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    exact mem_sdiff.2 ⟨(hGJ a ha1).2, ha2⟩
  have c2 : (G2.image (fun a => w - a)).card = G2.card :=
    card_image_of_injective _ (sub_right_injective)
  have cG : (G.card : ℤ) = D := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have e1 := K.card_JJ_sub_j hq i
  have e2 := K.card_JJ_sub_k hq i
  have hU := card_union_add_card_inter G1 G2
  have cc := card_le_card hcov
  have c1' := card_le_card s1
  have c2' := card_le_card s2
  have hDs := g.Dsg
  -- all inequalities are equalities
  have hinter : (G1 ∩ G2).card = 0 := by push_cast at *; omega
  have heq1 : G1 = K.JJ i \ K.S (j3 i) :=
    eq_of_subset_of_card_le s1 (by push_cast at *; omega)
  have heq2 : G2.image (fun a => w - a) = K.JJ i \ K.S (k3 i) :=
    eq_of_subset_of_card_le s2 (by push_cast at *; omega)
  have hdisj : ∀ a, a ∈ G1 → a ∉ G2 := by
    intro a h1 h2
    have : a ∈ G1 ∩ G2 := mem_inter.2 ⟨h1, h2⟩
    rw [card_eq_zero] at hinter
    rw [hinter] at this; simp at this
  constructor
  · intro a h1 h2
    have ha : a ∈ G := mem_Icc.2 ⟨h1, h2⟩
    constructor
    · intro hS
      have : a ∉ G1 := fun h => (mem_filter.1 h).2 hS
      rcases mem_union.1 (hcov ha) with h | h
      · exact absurd h this
      · exact (mem_filter.1 h).2
    · intro hS
      have h2' : a ∈ G2 := mem_filter.2 ⟨ha, hS⟩
      by_contra hn
      exact hdisj a (mem_filter.2 ⟨ha, hn⟩) h2'
  · intro v h1 h2
    constructor
    · constructor
      · intro hv; exact K.S_sub_JJ_j i hv h2
      · intro hv
        by_contra hn
        have : v ∈ G1 := by rw [heq1]; exact mem_sdiff.2 ⟨hv, hn⟩
        have := mem_Icc.1 (mem_filter.1 this).1
        omega
    · constructor
      · intro hv; exact K.S_sub_JJ_k i hv h2
      · intro hv
        by_contra hn
        have : v ∈ G2.image (fun a => w - a) := by rw [heq2]; exact mem_sdiff.2 ⟨hv, hn⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.1 this
        have := mem_Icc.1 (mem_filter.1 ha).1
        omega

/-- With `d_c = 0` the interiors of the other two sides are reflections of each other. -/
theorem refl_of_d0 {n : ℤ} {c : Fin 3} (hd : K.d n c = 0) {w : ℤ} (hw : w ∈ K.J n) :
    w ∈ K.V n (k3 c) ↔ K.Qs - w ∉ K.V n (j3 c) := by
  have hT := card_T (K := K) n c
  rw [hd] at hT
  have hT0 : (K.J n) \ (K.V n (k3 c) ∪ (K.V n (j3 c)).image (fun w => K.Qs - w)) = ∅ := by
    rw [← card_eq_zero]; omega
  have memV : ∀ {j : Fin 3} {w : ℤ}, w ∈ K.V n j ↔ w ∈ K.dfc j ∧ n + 1 ≤ w ∧ w ≤ K.Qs - n - 1 := by
    intro j w; simp only [V, J, mem_filter, mem_Icc]
  constructor
  · intro h1 h2
    have hz := (K.mem_dfc.1 (memV.1 h1).1).1
    have hy := (K.mem_dfc.1 (memV.1 h2).1).1
    apply K.avoid_cyc c (by simpa using K.L_mem c) hy hz
    have hs := K.sumL c
    exact ⟨1, by linarith⟩
  · intro h
    by_contra hn
    have : w ∈ (K.J n) \ (K.V n (k3 c) ∪ (K.V n (j3 c)).image (fun w => K.Qs - w)) := by
      refine mem_sdiff.2 ⟨hw, fun hu => ?_⟩
      rcases mem_union.1 hu with hu | hu
      · exact hn hu
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hu
        exact h (by simpa using hu)
    rw [hT0] at this; simp at this

theorem mem_V_iff {n : ℤ} {i : Fin 3} {s : ℤ} (h1 : 0 ≤ s) (h2 : s ≤ K.L i)
    (h3 : K.L i - s ∈ K.J n) : K.L i - s ∈ K.V n i ↔ s ∈ K.S i := by
  simp only [V, mem_filter, K.mem_dfc, sub_sub_cancel]
  constructor
  · rintro ⟨⟨h, -⟩, -⟩; exact h
  · intro h; exact ⟨⟨h, by omega, by omega⟩, h3⟩

theorem mem_H_iff' {n : ℤ} {i : Fin 3} {s : ℤ} (h1 : 0 ≤ s) (h2 : s ≤ K.L i) (h3 : K.L i - s ≤ n) :
    K.L i - s ∈ K.H n i ↔ s ∈ K.S i := by
  rw [K.mem_H, K.mem_dfc, sub_sub_cancel]
  constructor
  · rintro ⟨⟨h, -⟩, -⟩; exact h
  · intro h; exact ⟨⟨h, by omega, by omega⟩, h3⟩

/-- **Identification** (Lemma w8b-tips): two `Good` sets `X = i`, `Y = j3 i` with equal counts and
`β_X = β_Y = 0` are equal. -/
theorem good_eq {n : ℤ} (hc : K.CutHyp n) (hp : CommonProg K n 1) (i : Fin 3)
    (gX : GoodRow K n i) (gY : GoodRow K n (j3 i)) (hh : K.h n i = K.h n (j3 i))
    (hbX : K.beta n i = 0) (hbY : K.beta n (j3 i) = 0) (he : ∀ l, 0 ≤ K.e l) :
    K.S i = K.S (j3 i) := by
  have hd := fun l => d_nonneg (K := K) n l
  have dX : K.d n i = 0 := by
    have := hd i; have := hd (j3 i); have := hd (k3 i); have := he (j3 i)
    simp only [beta, j3_k3, k3_j3] at hbY; omega
  have dY : K.d n (j3 i) = 0 := by
    have := hd i; have := hd (j3 i); have := hd (k3 i); have := he i
    simp only [beta] at hbX; omega
  have hDX := gX.Dk
  have hDY := gY.Dk
  rw [j3_k3, k3_j3] at hDY
  have hDeq : K.D i = K.D (j3 i) := by omega
  have hLeq : K.L i = K.L (j3 i) := by
    have e1 : K.D i = K.L (j3 i) + K.L (k3 i) - p := rfl
    have e2 : K.D (j3 i) = K.L (k3 i) + K.L i - p := by
      simp only [D, j3_k3, k3_j3]
    omega
  have hmeq : K.m i = K.m (j3 i) := by simp only [m]; omega
  obtain ⟨-, hwq, rX1, rX2⟩ := row_good hc hp gX
  obtain ⟨-, -, rY1, rY2⟩ := row_good hc hp gY
  rw [j3_k3, k3_j3, ← hDeq] at rY1 rY2
  have hPX := gX.Pp0
  have hPY := gY.Pp0
  have hq := hc.q_nn
  have hDn := hc.D_le i
  have hQ : K.L i - K.Qs = - K.m i := K.L_sub_Qs i
  have hQ' : K.L (j3 i) - K.Qs = - K.m (j3 i) := K.L_sub_Qs (j3 i)
  have fullX : ∀ s, K.q + 1 ≤ s → s ≤ n - K.m i → s ∈ K.S i := by
    intro s h1 h2; by_contra hs
    have : s ∈ (Icc (K.q + 1) (n - K.m i)) \ K.S i := mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hs⟩
    unfold Pp at hPX
    have := card_pos.2 ⟨_, this⟩; omega
  have fullY : ∀ s, K.q + 1 ≤ s → s ≤ n - K.m (j3 i) → s ∈ K.S (j3 i) := by
    intro s h1 h2; by_contra hs
    have : s ∈ (Icc (K.q + 1) (n - K.m (j3 i))) \ K.S (j3 i) := mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hs⟩
    unfold Pp at hPY
    have := card_pos.2 ⟨_, this⟩; omega
  ext s
  by_cases hs0 : 0 ≤ s ∧ s ≤ K.L i
  swap
  · constructor
    · intro h; have := K.sub i h; simp only [mem_Icc] at this; exact absurd this hs0
    · intro h; have := K.sub _ h; simp only [mem_Icc] at this; exact absurd ⟨this.1, by omega⟩ hs0
  obtain ⟨s0, sL⟩ := hs0
  rcases eq_or_lt_of_le s0 with h0 | h0
  · subst h0; exact ⟨fun _ => K.zero_mem _, fun _ => K.zero_mem _⟩
  by_cases c1 : s ≤ K.D i
  · -- `[1, D]`
    have a1 := rX1 s (by omega) c1
    have a2 := rY1 (K.D i + 1 - s) (by omega) (by omega)
    rw [show K.D i + 1 - (K.D i + 1 - s) = s by ring] at a2
    constructor
    · intro hs; rw [a1]; intro hz; exact (a2.1 hz) hs
    · intro hs; rw [a1] at hs; by_contra hn; exact hs (a2.2 hn)
  by_cases c2 : s ≤ K.q
  · -- `[w, q]`
    have b1 := rX2 s (by omega) c2
    have b2 := rY2 s (by omega) c2
    rw [b1.1, ← b1.2, b2.1, ← b2.2]
  by_cases c3 : s ≤ n - K.m i
  · exact ⟨fun _ => fullY s (by omega) (by omega), fun _ => fullX s (by omega) c3⟩
  by_cases c4 : s ≤ K.L i - n - 1
  · -- the interior
    have hJ : K.L i - s ∈ K.J n := by simp only [J, mem_Icc]; omega
    rw [← mem_V_iff s0 sL hJ, ← mem_V_iff (n := n) (i := j3 i) s0 (by omega) (by rw [← hLeq]; exact hJ),
      ← hLeq]
    have rX := refl_of_d0 (K := K) dX (w := K.Qs - (K.L i - s)) (by simp only [J, mem_Icc] at hJ ⊢; omega)
    have rY := refl_of_d0 (K := K) dY hJ
    rw [j3_k3, k3_j3] at rY
    rw [rY, rX, sub_sub_cancel, not_not]
  · -- the high window
    have hn : K.L i - s ≤ n := by omega
    rw [← mem_H_iff' (n := n) s0 sL hn, ← mem_H_iff' (n := n) (i := j3 i) s0 (by omega) (by rw [← hLeq]; exact hn),
      ← hLeq, mem_H_of_prog hp, mem_H_of_prog hp, hh]

end BridgePlan.HalfB.Config
