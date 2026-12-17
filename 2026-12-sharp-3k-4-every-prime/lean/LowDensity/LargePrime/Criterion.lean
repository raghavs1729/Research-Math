/-
Theorem 4.3 (finite criterion) of `largeprime/T63-sizes.md`, with Lemmas 4.1 and 4.2.
Inputs: minimality of `r` (`Extremal.least`), Proposition 2.11 (`Prop211`, a theorem at every
prime), the integer 3k-4 theorem with the long progression (`intThreeKFour`), `exists_pull`.
-/
import LowDensity.VosperNeg
import LowDensity.Int.Main

open Finset
open scoped Pointwise

namespace LowDensity

/-! ### Lemma 4.1 (integers; difference one is forced) -/

/-- A set `Y ⊆ [0, nY)` with `2|Y| > nY + 1` lying in a progression with difference `g > 0`
forces `g = 1`. -/
theorem crit43_g_eq_one {Y : Finset ℤ} {nY : ℕ} (hYr : ∀ i ∈ Y, 0 ≤ i ∧ i < (nY : ℤ))
    (hb : nY + 1 < 2 * Y.card) {g a₀ : ℤ} {n : ℕ} (hg : 0 < g)
    (hcov : Y ⊆ (Finset.range n).image (fun i : ℕ => a₀ + (i : ℤ) * g)) : g = 1 := by
  classical
  set I := (Finset.range n).filter (fun i : ℕ => a₀ + (i : ℤ) * g ∈ Y)
  have hsub : Y ⊆ I.image (fun i : ℕ => a₀ + (i : ℤ) * g) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hcov hy)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hy⟩, rfl⟩
  have hcard : Y.card ≤ I.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hIne : I.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hIcc : I ⊆ Finset.Icc (I.min' hIne) (I.max' hIne) := fun i hi =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le I i hi, Finset.le_max' I i hi⟩
  have hc2 : I.card ≤ I.max' hIne + 1 - I.min' hIne := by
    have := Finset.card_le_card hIcc
    rwa [Nat.card_Icc] at this
  have h1 : a₀ + ((I.min' hIne : ℕ) : ℤ) * g ∈ Y :=
    (Finset.mem_filter.mp (Finset.min'_mem I hIne)).2
  have h2 : a₀ + ((I.max' hIne : ℕ) : ℤ) * g ∈ Y :=
    (Finset.mem_filter.mp (Finset.max'_mem I hIne)).2
  have e1 := (hYr _ h1).1
  have e2 := (hYr _ h2).2
  have hle : I.min' hIne ≤ I.max' hIne := Finset.min'_le I _ (Finset.max'_mem I hIne)
  by_contra hne
  have hg2 : 2 ≤ g := by omega
  have hk : (Y.card : ℤ) - 1 ≤ ((I.max' hIne : ℕ) : ℤ) - ((I.min' hIne : ℕ) : ℤ) := by omega
  have hb' : (nY : ℤ) + 1 < 2 * (Y.card : ℤ) := by exact_mod_cast hb
  nlinarith [mul_le_mul_of_nonneg_left hg2
    (show (0 : ℤ) ≤ ((I.max' hIne : ℕ) : ℤ) - ((I.min' hIne : ℕ) : ℤ) by omega)]

/-- Lemma 4.1, in the form used: `Y ⊆ [0, nY)` with `nY - 1 < 2(|Y| - 1)`, `|Y|, |Z| ≥ 2` and
`|Y + Z| - |Y| - |Z| ≤ min(|Y|, |Z|) - 4`; then `Y + Z` contains `|Y| + |Z| - 1` consecutive
integers. -/
theorem crit43_int_long (H : IntThreeKFour) {Y Z : Finset ℤ} {nY : ℕ}
    (hYr : ∀ i ∈ Y, 0 ≤ i ∧ i < (nY : ℤ))
    (hb : nY + 1 < 2 * Y.card) (hY2 : 2 ≤ Y.card) (hZ2 : 2 ≤ Z.card)
    (ha1 : (Y + Z).card + 4 ≤ 2 * Y.card + Z.card)
    (ha2 : (Y + Z).card + 4 ≤ Y.card + 2 * Z.card) :
    ∃ c₀ : ℤ, ∀ i : ℕ, i + 1 < Y.card + Z.card → c₀ + (i : ℤ) ∈ Y + Z := by
  classical
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hle : Z.card ≤ Y.card
  · obtain ⟨g, a₀, b₀, c₀, nA, nB, nC, hg, -, -, hnC, hYg, -, hPg⟩ :=
      H Y Z hYne hZne hle (((Y + Z).card : ℤ) - Y.card - Z.card) (by ring)
        (by split_ifs <;> omega)
    have hg1 : g = 1 := crit43_g_eq_one hYr hb hg hYg
    subst hg1
    refine ⟨c₀, fun i hi => hPg
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by ring⟩)⟩
  · obtain ⟨g, a₀, b₀, c₀, nA, nB, nC, hg, -, -, hnC, -, hYg, hPg⟩ :=
      H Z Y hZne hYne (by omega) (((Z + Y).card : ℤ) - Z.card - Y.card) (by ring)
        (by rw [add_comm Z Y]; split_ifs <;> omega)
    have hg1 : g = 1 := crit43_g_eq_one hYr hb hg hYg
    subst hg1
    refine ⟨c₀, fun i hi => ?_⟩
    rw [add_comm Y Z]
    exact hPg (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by ring⟩)

variable {p : ℕ} [Fact p.Prime]

/-! ### Lemma 4.2 (the same in `ZMod p`, and the cover of the third set) -/

/-- Lemma 4.2: if `Y₀, Z₀` lie in progressions with difference `d ≠ 0` of `nY, nZ` terms,
`nY + nZ ≤ p + 1`, with the small-doubling condition (a) and the density condition (b), then every
nonempty `X` with `0 ∉ X + Y₀ + Z₀` lies in a progression with difference `d` and
`p + 1 - |Y₀| - |Z₀|` terms. -/
theorem crit43_zmod_cover (H : IntThreeKFour) {X Y₀ Z₀ : Finset (ZMod p)} {d aY aZ : ZMod p}
    (hd : d ≠ 0) {nY nZ : ℕ}
    (hY : Y₀ ⊆ apSet aY d nY) (hZ : Z₀ ⊆ apSet aZ d nZ) (hnn : nY + nZ ≤ p + 1)
    (hY2 : 2 ≤ Y₀.card) (hZ2 : 2 ≤ Z₀.card)
    (ha1 : (Y₀ + Z₀).card + 4 ≤ 2 * Y₀.card + Z₀.card)
    (ha2 : (Y₀ + Z₀).card + 4 ≤ Y₀.card + 2 * Z₀.card)
    (hb : nY + 1 < 2 * Y₀.card)
    (hX : X.Nonempty) (hav : ∀ x ∈ X, ∀ y ∈ Y₀, ∀ z ∈ Z₀, x + y + z ≠ 0) :
    ∃ (e : ZMod p) (N : ℕ), N + Y₀.card + Z₀.card = p + 1 ∧ X ⊆ apSet e d N := by
  classical
  have hn1 : 1 ≤ nY := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Y₀.card)
    obtain ⟨i, hi, -⟩ := mem_apSet.mp (hY hx)
    omega
  have hm1 : 1 ≤ nZ := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < Z₀.card)
    obtain ⟨i, hi, -⟩ := mem_apSet.mp (hZ hx)
    omega
  obtain ⟨Y', hYmem, hYi, hYc⟩ := exists_pull hd (by omega : nY ≤ p) hY
  obtain ⟨Z', hZmem, hZi, hZc⟩ := exists_pull hd (by omega : nZ ≤ p) hZ
  have hrange : ∀ k ∈ Y' + Z', 0 ≤ k ∧ k < (p : ℤ) := by
    intro k hk
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp hk
    have := hYmem i hi; have := hZmem j hj
    omega
  have hsum : (Y' + Z').image (fun k : ℤ => (aY + aZ) + (k : ZMod p) * d) = Y₀ + Z₀ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨k, ⟨i, hi, j, hj, rfl⟩, rfl⟩
      exact ⟨_, hYi.le (Finset.mem_image_of_mem _ hi), _,
        hZi.le (Finset.mem_image_of_mem _ hj), by push_cast; ring⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hYi.ge hy)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hZi.ge hz)
      exact ⟨i + j, ⟨i, hi, j, hj, rfl⟩, by push_cast; ring⟩
  have hsc : (Y' + Z').card = (Y₀ + Z₀).card := by
    rw [← hsum, Finset.card_image_of_injOn]
    intro k hk l hl hkl
    have h1 := hrange k (Finset.mem_coe.mp hk)
    have h2 := hrange l (Finset.mem_coe.mp hl)
    exact intCast_inj_of_abs_lt (p := p) (by rw [abs_lt]; constructor <;> omega)
      (mul_right_cancel₀ hd (add_left_cancel hkl))
  obtain ⟨c₀, hc₀⟩ := crit43_int_long H (Y := Y') (Z := Z') (nY := nY) hYmem
    (by rw [hYc]; exact hb) (by rw [hYc]; exact hY2) (by rw [hZc]; exact hZ2)
    (by rw [hsc, hYc, hZc]; exact ha1) (by rw [hsc, hYc, hZc]; exact ha2)
  have hP : apSet (aY + aZ + (c₀ : ZMod p) * d) d (Y₀.card + Z₀.card - 1) ⊆ Y₀ + Z₀ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_apSet.mp hx
    rw [← hsum]
    refine Finset.mem_image.mpr ⟨c₀ + i, hc₀ i (by rw [hYc, hZc]; omega), ?_⟩
    push_cast; ring
  obtain ⟨x₀, hx₀⟩ := hX
  have hnp : Y₀.card + Z₀.card - 1 < p := by
    by_contra hc
    obtain ⟨j, hj, hje⟩ := exists_ap_index (aY + aZ + (c₀ : ZMod p) * d) hd (-x₀)
    have : -x₀ ∈ apSet (aY + aZ + (c₀ : ZMod p) * d) d (Y₀.card + Z₀.card - 1) :=
      mem_apSet.mpr ⟨j, by omega, hje⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.mem_add.mp (hP this)
    exact hav x₀ hx₀ y hy z hz (by linear_combination hyz)
  refine ⟨-((aY + aZ + (c₀ : ZMod p) * d) + ((Y₀.card + Z₀.card - 1 : ℕ) : ZMod p) * d) -
    ((p - (Y₀.card + Z₀.card - 1) - 1 : ℕ) : ZMod p) * d, p - (Y₀.card + Z₀.card - 1),
    by omega, ?_⟩
  intro x hx
  have hmem : -x ∈ (apSet (aY + aZ + (c₀ : ZMod p) * d) d (Y₀.card + Z₀.card - 1))ᶜ := by
    rw [Finset.mem_compl]
    intro hc
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.mem_add.mp (hP hc)
    exact hav x hx y hy z hz (by linear_combination hyz)
  rw [apSet_compl hd hnp.le] at hmem
  have hx' : x ∈ -(apSet ((aY + aZ + (c₀ : ZMod p) * d) +
      ((Y₀.card + Z₀.card - 1 : ℕ) : ZMod p) * d) d (p - (Y₀.card + Z₀.card - 1))) :=
    Finset.mem_neg.mpr ⟨-x, hmem, neg_neg x⟩
  rw [neg_apSet _ _ (by omega)] at hx'
  exact hx'

/-! ### Theorem 4.3 -/

/-- Steps 3 and 4 of Theorem 4.3 for one ordering `(X, Y, Z)`: the original side `X` lies in a
progression with the common difference `d` of the starred covers and
`p + 1 - |Y ∩ Y'| - |Z ∩ Z'|` terms. -/
theorem crit43_step4 (H : IntThreeKFour) {X Y Z X' Y' Z' : Finset (ZMod p)} {d aY aZ : ZMod p}
    (hd : d ≠ 0) {nY nZ : ℕ} (hY' : Y' ⊆ apSet aY d nY) (hZ' : Z' ⊆ apSet aZ d nZ)
    (hX : X.Nonempty) (hav : Avoids X Y Z) (hav' : Avoids X' Y' Z')
    (h : ℕ) (r rs : ℤ)
    (hr : r = (p : ℤ) - X.card - Y.card - Z.card)
    (hrs : rs = (p : ℤ) - X'.card - Y'.card - Z'.card) (hrs1 : -1 ≤ rs)
    (hX3 : r + 3 ≤ X.card) (hY3 : r + 3 ≤ Y.card) (hZ3 : r + 3 ≤ Z.card)
    (lY : (Y \ Y').card ≤ h) (lZ : (Z \ Z').card ≤ h)
    (gX : X.card + 3 * h + 1 ≤ X'.card) (gY : Y.card + 3 * h + 1 ≤ Y'.card)
    (gZ : Z.card + 3 * h + 1 ≤ Z'.card)
    (hnY : (nY : ℤ) ≤ Y'.card + rs + 1) (hnZ : (nZ : ℤ) ≤ Z'.card + rs + 1) :
    ∃ (e : ZMod p) (N : ℕ), (N : ℤ) + Y.card + Z.card = p + 1 + (Y \ Y').card + (Z \ Z').card ∧
      X ⊆ apSet e d N := by
  classical
  have cY := Finset.card_sdiff_add_card_inter Y Y'
  have cZ := Finset.card_sdiff_add_card_inter Z Z'
  have hsumc : ((Y ∩ Y') + (Z ∩ Z')).card + X'.card ≤ p := by
    have hdisj : Disjoint ((Y ∩ Y') + (Z ∩ Z')) (X'.image (fun x => -x)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hx'
      exact hav' w hw y (Finset.mem_inter.mp hy).2 z (Finset.mem_inter.mp hz).2
        (by linear_combination -hwe)
    have h1 := Finset.card_union_of_disjoint hdisj
    have h2 := Finset.card_le_univ (((Y ∩ Y') + (Z ∩ Z')) ∪ X'.image (fun x => -x))
    rw [ZMod.card, h1, Finset.card_image_of_injective _ neg_injective] at h2
    exact h2
  obtain ⟨e, N, hN, hXN⟩ := crit43_zmod_cover H (X := X) (Y₀ := Y ∩ Y') (Z₀ := Z ∩ Z') hd
    (Finset.inter_subset_right.trans hY') (Finset.inter_subset_right.trans hZ')
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hX
    (fun x hx y hy z hz => hav x hx y (Finset.mem_inter.mp hy).1 z (Finset.mem_inter.mp hz).1)
  exact ⟨e, N, by omega, hXN⟩

/-- Step 5 of Theorem 4.3: two members of a failure have no pair cover (Proposition 2.11). -/
theorem crit43_pair {X Y Z : Finset (ZMod p)} (hB : Bad X Y Z) (P : Prop211 p) {d a b : ZMod p}
    (hd : d ≠ 0) {n m : ℕ} (hY : Y ⊆ apSet a d n) (hZ : Z ⊆ apSet b d m) : p + 2 ≤ n + m := by
  by_contra hc
  exact hB.2 (P X Y Z hB.1 ⟨d, hd, a, b, n, m, by omega, hY, hZ⟩)

/-- Theorem 4.3, refined form: under the hypotheses of `Extremal.finite_criterion`, with
`l_X = |X \ X'|`, `|X| ≤ r + 2 l_X + l_Y + l_Z` for every ordering `(X, Y, Z)`. -/
theorem Extremal.crit43_refined {A B C A' B' C' : Finset (ZMod p)} (hE : Extremal A B C)
    (h : ℕ) (hav : Avoids A' B' C')
    (lA : (A \ A').card ≤ h) (lB : (B \ B').card ≤ h) (lC : (C \ C').card ≤ h)
    (gA : A.card + 3 * h + 1 ≤ A'.card) (gB : B.card + 3 * h + 1 ≤ B'.card)
    (gC : C.card + 3 * h + 1 ≤ C'.card) :
    (A.card : ℤ) ≤ trioR A B C + 2 * (A \ A').card + (B \ B').card + (C \ C').card ∧
      (B.card : ℤ) ≤ trioR A B C + (A \ A').card + 2 * (B \ B').card + (C \ C').card ∧
      (C.card : ℤ) ≤ trioR A B C + (A \ A').card + (B \ B').card + 2 * (C \ C').card := by
  classical
  have H : IntThreeKFour := intThreeKFour
  have P : Prop211 p := prop211_of_published' (prop211Published_of_int intThreeKFour)
  have hbad := hE.bad
  obtain ⟨hA, hB, hC, havABC, cA, cB, cC⟩ := hbad.1
  have dA := delta_nonneg (trioR A B C) A B C
  have dB := delta_nonneg (trioR A B C) B A C
  have dC := delta_nonneg (trioR A B C) C A B
  have hr : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  -- Step 1: the starred trio is admissible with smaller excess, hence solved.
  have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
  have hB'ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  have hC'ne : C'.Nonempty := Finset.card_pos.mp (by omega)
  have hrs1 := trioR_ge_neg_one hA'ne hB'ne hC'ne hav
  have hrs : trioR A' B' C' = (p : ℤ) - A'.card - B'.card - C'.card := rfl
  have hlt : trioR A' B' C' < trioR A B C := by omega
  have hadm' : Admissible A' B' C' := by
    refine ⟨hA'ne, hB'ne, hC'ne, hav, ?_, ?_, ?_⟩
    · have := delta_le_one (trioR A' B' C') A' B' C'; omega
    · have := delta_le_one (trioR A' B' C') B' A' C'; omega
    · have := delta_le_one (trioR A' B' C') C' A' B'; omega
  have hsol : Solved (trioR A' B' C') A' B' C' := by
    by_contra hns
    have := hE.least A' B' C' ⟨hadm', hns⟩
    omega
  obtain ⟨d, hd, ⟨aA, nA, hnA, hA'c⟩, ⟨aB, nB, hnB, hB'c⟩, ⟨aC, nC, hnC, hC'c⟩⟩ := hsol
  -- Steps 3 and 4 for the three orderings.
  have havBAC : Avoids B A C := fun b hb a ha c hc h0 =>
    havABC a ha b hb c hc (by linear_combination h0)
  have havCAB : Avoids C A B := fun c hc a ha b hb h0 =>
    havABC a ha b hb c hc (by linear_combination h0)
  have hav2 : Avoids B' A' C' := fun b hb a ha c hc h0 =>
    hav a ha b hb c hc (by linear_combination h0)
  have hav3 : Avoids C' A' B' := fun c hc a ha b hb h0 =>
    hav a ha b hb c hc (by linear_combination h0)
  obtain ⟨eA, NA, hNA, hAN⟩ := crit43_step4 H hd hB'c hC'c hA havABC hav h (trioR A B C)
    (trioR A' B' C') hr hrs hrs1 (by omega) (by omega) (by omega) lB lC gA gB gC hnB hnC
  obtain ⟨eB, NB, hNB, hBN⟩ := crit43_step4 H hd hA'c hC'c hB havBAC hav2 h (trioR A B C)
    (trioR A' B' C') (by omega) (by omega) hrs1 (by omega) (by omega) (by omega) lA lC gB gA gC
    hnA hnC
  obtain ⟨eC, NC, hNC, hCN⟩ := crit43_step4 H hd hA'c hB'c hC havCAB hav3 h (trioR A B C)
    (trioR A' B' C') (by omega) (by omega) hrs1 (by omega) (by omega) (by omega) lA lB gC gA gB
    hnA hnB
  -- Step 5: no two sides have a pair cover.
  have pBC := crit43_pair hbad P hd hBN hCN
  have pAC := crit43_pair hbad.swap P hd hAN hCN
  have pAB := crit43_pair hbad.rotate.rotate P hd hAN hBN
  refine ⟨by omega, by omega, by omega⟩

/-- Theorem 4.3: if `A', B', C'` avoid zero, each misses at most `h` points of the corresponding
side of an extremal failure and gains at least `3h + 1` points over it, then each side has size at
most `r + 4h`. -/
theorem Extremal.finite_criterion {A B C A' B' C' : Finset (ZMod p)} (hE : Extremal A B C)
    (h : ℕ) (hav : Avoids A' B' C')
    (lA : (A \ A').card ≤ h) (lB : (B \ B').card ≤ h) (lC : (C \ C').card ≤ h)
    (gA : A.card + 3 * h + 1 ≤ A'.card) (gB : B.card + 3 * h + 1 ≤ B'.card)
    (gC : C.card + 3 * h + 1 ≤ C'.card) :
    (A.card : ℤ) ≤ trioR A B C + 4 * h ∧ (B.card : ℤ) ≤ trioR A B C + 4 * h ∧
      (C.card : ℤ) ≤ trioR A B C + 4 * h := by
  obtain ⟨h1, h2, h3⟩ := hE.crit43_refined h hav lA lB lC gA gB gC
  refine ⟨by omega, by omega, by omega⟩

end LowDensity

#print axioms LowDensity.Extremal.finite_criterion
#print axioms LowDensity.Extremal.crit43_refined
