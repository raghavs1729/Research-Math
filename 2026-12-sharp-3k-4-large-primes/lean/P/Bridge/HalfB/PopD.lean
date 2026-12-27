import P.Bridge.HalfB.PopC
import P.Bridge.HalfB.Groups

/-!
# Block `HalfB`: Lemma w8b-populated, step (4) (no points of `Y` far above the quarter)

w8b-s4.tex, Lemma w8b-populated (4). With `H' = H_X ∩ [1, G]`:
* `slack_window`: for an interior point `v` of `Y` with no `v − h` (`h ∈ H'`) in `Y`, the positions
  `v − h` are slack positions of the pair `(Y, Z)` (partner + `L_X − h` would be a forbidden sum), so
  `|H'| ≤ d_X`;
* `no_gap`: if `|H'| > d_X`, `Y` has a point in every window `[z − G, z)` below an interior point `y`;
* `step4`: `M` such windows spaced by `2G + 1` give `M` points pairwise more than `G` apart whose
  windows `u − H'` put at least `M |H'| − d_X` points of `Y` above `p/4`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

/-- The populated window `H_X ∩ [1, G]`. -/
def Hw (K : Config p) (n G : ℤ) (X : Fin 3) : Finset ℤ := (K.H n X).filter (fun v => 1 ≤ v ∧ v ≤ G)

theorem Hw_mem {n G : ℤ} {X : Fin 3} {h : ℤ} (hh : h ∈ K.Hw n G X) : 1 ≤ h ∧ h ≤ G ∧ h ∈ K.dfc X := by
  obtain ⟨hH, h1, h2⟩ := mem_filter.1 hh
  exact ⟨h1, h2, (K.mem_H.1 hH).1⟩

/-- A slack position of the pair `(Y, Z)`, in `Y`-coordinates. -/
theorem slack_pos {n : ℤ} {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) {v h : ℤ}
    (hv : v ∈ K.S Y) (hvL : v ≤ K.L Y - n - 1) (hh1 : 1 ≤ h) (hh : h ∈ K.dfc X)
    (hlow : n + 1 - K.m Y ≤ v - h) (hnot : v - h ∉ K.S Y) : K.L Y - (v - h) ∈ K.Dset n Y Z := by
  have hQ : K.L Y + K.m Y = K.Qs := by have := K.L_sub_Qs Y; linarith
  simp only [Dset, mem_filter, J, mem_Icc]
  refine ⟨⟨by omega, by omega⟩, fun hV => ?_, fun hV => ?_⟩
  · have := (K.mem_dfc.1 (mem_filter.1 hV).1).1
    exact hnot (by rwa [show K.L Y - (K.L Y - (v - h)) = v - h by ring] at this)
  · have hb := (mem_filter.1 hV).1
    have hya := K.sub Y hv
    simp only [mem_Icc] at hya
    have hvd : K.L Y - v ∈ K.dfc Y := K.mem_dfc.2 ⟨by simpa using hv, by omega, by omega⟩
    exact K.forbid hXY hYZ hXZ hvd hb hh (by ring)

theorem slack_window {n G : ℤ} {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) {v : ℤ}
    (hv : v ∈ K.S Y) (hvL : v ≤ K.L Y - n - 1) (hlow : n + 1 - K.m Y ≤ v - G)
    (hnot : ∀ h ∈ K.Hw n G X, v - h ∉ K.S Y) : ((K.Hw n G X).card : ℤ) ≤ K.d n X := by
  rw [← K.card_D n hXY hYZ hXZ]
  have : (K.Hw n G X).card ≤ (K.Dset n Y Z).card := by
    apply card_le_card_of_injOn (fun h => K.L Y - (v - h))
    · intro h hh
      have hh' := mem_coe.1 hh
      obtain ⟨h1, h2, h3⟩ := Hw_mem hh'
      exact mem_coe.2 (slack_pos hXY hYZ hXZ hv hvL h1 h3 (by linarith) (hnot h hh'))
    · intro a _ b _ e; simp only at e; linarith
  exact_mod_cast this

/-- A populated window gives a predecessor within `G` to every interior point of `Y`. -/
theorem step_of_big {n G : ℤ} {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (hbig : K.d n X < (K.Hw n G X).card) {v : ℤ} (hv : v ∈ K.S Y) (hvL : v ≤ K.L Y - n - 1)
    (hlow : n + 1 - K.m Y ≤ v - G) : ∃ h ∈ K.Hw n G X, v - h ∈ K.S Y := by
  by_contra hno
  push Not at hno
  have := slack_window hXY hYZ hXZ hv hvL hlow hno
  linarith

/-- **No gaps of length `G`** below `y`, if every point of `Y` in `[z, y]` has a predecessor within
`G`. -/
theorem no_gap {n G : ℤ} {X Y : Fin 3} {y : ℤ} (hy : y ∈ K.S Y) {z : ℤ} (hzy : z ≤ y)
    (hstep : ∀ v ∈ K.S Y, z ≤ v → v ≤ y → ∃ h ∈ K.Hw n G X, v - h ∈ K.S Y) :
    ∃ u ∈ K.S Y, z - G ≤ u ∧ u < z := by
  classical
  have hne : ((K.S Y).filter (fun v => z ≤ v ∧ v ≤ y)).Nonempty := ⟨y, mem_filter.2 ⟨hy, hzy, le_rfl⟩⟩
  set v := ((K.S Y).filter (fun v => z ≤ v ∧ v ≤ y)).min' hne
  have hvm := min'_mem _ hne
  obtain ⟨hvS, hv1, hv2⟩ := mem_filter.1 hvm
  obtain ⟨h, hh, hS⟩ := hstep v hvS hv1 hv2
  obtain ⟨h1, h2, -⟩ := Hw_mem hh
  refine ⟨v - h, hS, by linarith, ?_⟩
  by_contra hz
  push Not at hz
  have : v ≤ v - h := min'_le ((K.S Y).filter (fun v => z ≤ v ∧ v ≤ y)) (v - h)
    (mem_filter.2 ⟨hS, hz, by linarith⟩)
  linarith

/-- Groups' extent count, with the window hypothesis only at the chosen points. -/
theorem extent_card' {S T H : Finset ℤ} {G D : ℤ} (hH : ∀ u ∈ H, 1 ≤ u ∧ u ≤ G)
    (hT : (T.card : ℤ) ≤ D) (V : Finset ℤ) (hST : ∀ v ∈ V, ∀ u ∈ H, v - u ∈ S ∨ v - u ∈ T)
    (hsep : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → G < |v - v'|) :
    (V.card : ℤ) * H.card - D ≤ ((V.biUnion (fun v => H.image (fun u => v - u))).filter
      (· ∈ S)).card := by
  classical
  have hdisj : (V : Set ℤ).PairwiseDisjoint (fun v => H.image (fun u => v - u)) := by
    intro v hv v' hv' hne
    simp only [Function.onFun]
    have := hsep v hv v' hv' hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Groups.disj_windows hH (by rw [abs_of_neg (by omega)] at this; omega)
    · exact (Groups.disj_windows hH (by rw [abs_of_pos (by omega)] at this; omega)).symm
  set U := V.biUnion (fun v => H.image (fun u => v - u))
  have hU : U.card = V.card * H.card := by
    rw [card_biUnion hdisj]
    have : ∀ v ∈ V, (H.image (fun u => v - u)).card = H.card := fun v _ =>
      card_image_of_injective _ (fun a b h => by simpa using h)
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  have hnot : U.filter (· ∉ S) ⊆ T := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hxU, hxS⟩ := hx
    obtain ⟨v, hv, hx⟩ := mem_biUnion.1 hxU
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    rcases hST v hv u hu with h | h
    · exact absurd h hxS
    · exact h
  have h1 := card_le_card hnot
  have h2 := card_filter_add_card_filter_not (s := U) (fun x => x ∈ S)
  have h3 : ((U.filter (· ∈ S)).card : ℤ) + (U.filter (· ∉ S)).card = V.card * H.card := by
    exact_mod_cast (h2.trans hU)
  have h4 : ((U.filter (· ∉ S)).card : ℤ) ≤ T.card := by exact_mod_cast h1
  linarith

/-- **Lemma w8b-populated (4)**, the count: `M |H'| − d_X` points of `Y` above `p/4`. -/
theorem step4 {n G : ℤ} {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (hG : 1 ≤ G)
    {y : ℤ} (hy : y ∈ K.S Y) (hyL : y ≤ K.L Y - n - 1)
    (M : ℕ) (hstep : ∀ v ∈ K.S Y, y - (2 * G + 1) * M ≤ v → v ≤ y → ∃ h ∈ K.Hw n G X, v - h ∈ K.S Y)
    (hlow : n + 1 - K.m Y ≤ y - (2 * G + 1) * M - 2 * G)
    (hp4 : (p : ℤ) < 4 * (y - (2 * G + 1) * M - 2 * G)) :
    (M : ℤ) * (K.Hw n G X).card - K.d n X ≤ ((K.S Y \ Icc 0 ((p : ℤ) / 4)).card : ℤ) := by
  classical
  have hMnn : (0 : ℤ) ≤ M := by positivity
  -- the windows `[z_i − G, z_i)`
  have hu : ∀ i : ℕ, i < M → ∃ u ∈ K.S Y, y - (2 * G + 1) * i - G ≤ u ∧ u < y - (2 * G + 1) * i := by
    intro i hi
    have hi' : (i : ℤ) + 1 ≤ M := by exact_mod_cast hi
    have hiG : (2 * G + 1) * (i : ℤ) ≤ (2 * G + 1) * M - (2 * G + 1) := by nlinarith
    exact no_gap hy (z := y - (2 * G + 1) * i)
      (by have : (0 : ℤ) ≤ (2 * G + 1) * i := by positivity
          linarith) (fun v hv h1 h2 => hstep v hv (by linarith) h2)
  choose! u hu1 hu2 hu3 using hu
  set V := (range M).image u
  have hsep : ∀ i j : ℕ, i < M → j < M → i < j → G < u i - u j := by
    intro i j hi hj hij
    have h1 := hu2 i hi; have h2 := hu3 j hj
    have : (i : ℤ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith
  have hinj : Set.InjOn u (range M : Set ℕ) := by
    intro i hi j hj e
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hsep i j hi hj h; rw [e] at this; linarith
    · have := hsep j i hj hi h; rw [e] at this; linarith
  have hVc : V.card = M := by rw [card_image_of_injOn hinj, card_range]
  set T := (K.Dset n Y Z).image (fun w => K.L Y - w)
  have hT : (T.card : ℤ) ≤ K.d n X := by
    rw [← K.card_D n hXY hYZ hXZ]; exact_mod_cast card_image_le
  have hHw : ∀ h ∈ K.Hw n G X, 1 ≤ h ∧ h ≤ G := fun h hh => ⟨(Hw_mem hh).1, (Hw_mem hh).2.1⟩
  have hlowi : ∀ i : ℕ, i < M → ∀ h ∈ K.Hw n G X, n + 1 - K.m Y ≤ u i - h ∧ p < 4 * (u i - h) := by
    intro i hi h hh
    obtain ⟨h1, h2, -⟩ := Hw_mem hh
    have hi' : (i : ℤ) + 1 ≤ M := by exact_mod_cast hi
    have hiG : (2 * G + 1) * (i : ℤ) ≤ (2 * G + 1) * M - (2 * G + 1) := by nlinarith
    have := hu2 i hi
    constructor <;> linarith
  have hST : ∀ v ∈ V, ∀ h ∈ K.Hw n G X, v - h ∈ K.S Y ∨ v - h ∈ T := by
    intro v hv h hh
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    rw [mem_range] at hi
    by_cases hS : u i - h ∈ K.S Y
    · exact Or.inl hS
    · right
      obtain ⟨h1, h2, h3⟩ := Hw_mem hh
      have hui : u i ≤ K.L Y - n - 1 := by
        have := hu3 i hi; have : (0 : ℤ) ≤ (2 * G + 1) * i := by positivity
        linarith
      exact mem_image.2 ⟨_, slack_pos hXY hYZ hXZ (hu1 i hi) hui h1 h3 (hlowi i hi h hh).1 hS,
        by ring⟩
  have hsepV : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → G < |v - v'| := by
    intro v hv v' hv' hne
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv'
    rw [mem_range] at hi hj
    have hij : i ≠ j := fun e => hne (by rw [e])
    rcases lt_or_gt_of_ne hij with h | h
    · have := hsep i j hi hj h; rw [abs_of_pos (by linarith)]; exact this
    · have := hsep j i hj hi h; rw [abs_of_neg (by linarith)]; linarith
  have hext := extent_card' hHw hT V hST hsepV
  have hsub : (V.biUnion (fun v => (K.Hw n G X).image (fun h => v - h))).filter (· ∈ K.S Y) ⊆
      K.S Y \ Icc 0 ((p : ℤ) / 4) := by
    intro x hx
    obtain ⟨hxU, hxS⟩ := mem_filter.1 hx
    obtain ⟨v, hv, hx⟩ := mem_biUnion.1 hxU
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    rw [mem_range] at hi
    have := (hlowi i hi h hh).2
    have := Int.ediv_mul_le (p : ℤ) (show (4 : ℤ) ≠ 0 by norm_num)
    refine mem_sdiff.2 ⟨hxS, fun hI => ?_⟩
    rw [mem_Icc] at hI
    linarith
  have := card_le_card hsub
  rw [hVc] at hext
  have : (((V.biUnion (fun v => (K.Hw n G X).image (fun h => v - h))).filter (· ∈ K.S Y)).card : ℤ) ≤
      ((K.S Y \ Icc 0 ((p : ℤ) / 4)).card : ℤ) := by exact_mod_cast this
  linarith

end BridgePlan.HalfB.Config
