import P.Bridge.Windows.ArcArith
import P.Bridge.Windows.Chart

/-!
# One full band: the circle part (4.3, w5 Step C4 "One full band")

Abstract setting on `𝕋 = ℝ/ℤ` (unit `1` = four quarter units of w5, `ℓ = 1/4`): the full band is
`X = arc c ℓ`; `Y, Z` are regular closed of mass `ℓ`; `K_X, K_Y, K_Z` are the traces; the identities are
those of `chart_traceEq` (with `q = 0`):

  `K_Y + X = (−int Z)ᶜ`, `K_Z + X = (−int Y)ᶜ`, `K_X + Y = (−int Z)ᶜ`, `K_X + Z = (−int Y)ᶜ`,
  `K_Y + Z = (−int X)ᶜ`.

`band_cases`: either the three traces lie in arcs of length `1/2` ("all single arcs"), or one of the two
pairs `(K_X, K_Y)`, `(K_X, K_Z)` lies in `arc c ℓ ∪ {c + ξ}`, `arc c' ℓ ∪ {c' + ξ}` with `1/2 < ξ < 3/4`
("exactly one splits", handled on the grids in `FullBandGrid.lean`); "both split" is contradictory
(`tt_matched`, `tt_same`: w5's gap `1 − max(|a − b|, |c − d|) > 0`, here the gap point `g`).
-/

open Set MeasureTheory Topology
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

/-! ### Negation preserves Lebesgue measure on `𝕋` -/

theorem map_neg_volume : (volume : Measure 𝕋).map Neg.neg = volume := by
  set ν := (volume : Measure 𝕋).map Neg.neg with hν
  have hm : Measurable (Neg.neg : 𝕋 → 𝕋) := measurable_neg
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have : ν.IsAddLeftInvariant := by
    constructor
    intro t
    rw [hν, Measure.map_map (measurable_const_add _) hm]
    have : ((fun x => t + x) ∘ Neg.neg) = Neg.neg ∘ fun x : 𝕋 => x + -t := by
      funext x; simp
    rw [this, ← Measure.map_map hm (measurable_add_const _), map_add_right_eq_self volume (-t)]
  have h := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure 𝕋)
  have huniv : ν univ = 1 := by
    rw [hν, Measure.map_apply hm MeasurableSet.univ, preimage_univ]; simp [AddCircle.measure_univ]
  rw [h] at huniv ⊢
  rw [Measure.smul_apply, AddCircle.measure_univ, ENNReal.ofReal_one, ENNReal.smul_def, smul_eq_mul,
    mul_one] at huniv
  have hc : ν.addHaarScalarFactor volume = 1 := by exact_mod_cast huniv
  rw [hc, one_smul]

theorem volume_neg {A : Set 𝕋} (hA : MeasurableSet A) : volume (-A) = volume A := by
  show volume (Neg.neg ⁻¹' A) = _
  rw [← Measure.map_apply measurable_neg hA, map_neg_volume]

lemma volume_compl_neg_interior {Q : Set 𝕋} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : volume (interior Q) = ENNReal.ofReal ℓ) :
    volume (-interior Q)ᶜ = ENNReal.ofReal (1 - ℓ) := by
  have hm : MeasurableSet (-interior Q) := isOpen_interior.neg.measurableSet
  rw [measure_compl hm (measure_ne_top _ _), volume_neg isOpen_interior.measurableSet, h,
    AddCircle.measure_univ, ENNReal.ofReal_sub _ hℓ]

/-! ### Small helpers -/

lemma arc_eq_arc {b b' L L' : ℝ} (h0 : 0 ≤ L) (hb : (b : 𝕋) = b') (hL : L = L') :
    arc b L = arc b' L' := by
  subst hL; exact arc_congr h0 hb

lemma coe_eq_of_fract_eq_zero {e w : ℝ} (h : Int.fract (e - w) = 0) : (e : 𝕋) = w := by
  rw [coe_eq_coe_iff]
  refine ⟨⌊e - w⌋, ?_⟩
  have := Int.floor_add_fract (e - w)
  rw [h] at this; linarith

lemma coe_eq_of_mem_arc_zero {t b : ℝ} (h : (t : 𝕋) ∈ arc b 0) : (t : 𝕋) = b :=
  coe_eq_of_fract_eq_zero (le_antisymm ((mem_arc_iff le_rfl).1 h) (Int.fract_nonneg _))

lemma singleton_add_subset {A B : Set 𝕋} {x : 𝕋} (hx : x ∈ A) : {x} + B ⊆ A + B :=
  Set.add_subset_add_right (Set.singleton_subset_iff.2 hx)

/-- A point `y` whose translate of `arc c ℓ` lies in two separated arcs lies in one of the two
shortened arcs. -/
lemma mem_of_add_subset_two {t c ℓ b₁ M₁ b₂ M₂ : ℝ} (hℓ : 0 ≤ ℓ) (h₁ : ℓ ≤ M₁) (h₂ : ℓ ≤ M₂)
    (h₁' : M₁ < 1) (h₂' : M₂ < 1) (o1 : b₁ + M₁ < b₂) (o2 : b₂ + M₂ < b₁ + 1)
    (h : {(t : 𝕋)} + arc c ℓ ⊆ arc b₁ M₁ ∪ arc b₂ M₂) :
    (t : 𝕋) ∈ arc (b₁ - c) (M₁ - ℓ) ∨ (t : 𝕋) ∈ arc (b₂ - c) (M₂ - ℓ) := by
  rcases subset_or_of_closed (isPreconnected_arc (t + c) ℓ) (isClosed_arc _ _) (isClosed_arc _ _)
    (disjoint_arcs (by linarith) (by linarith) o1 o2) (by rwa [← coe_add_arc]) with h' | h'
  · left; exact mem_arc_of_add_subset hℓ h₁' h₁ (by rwa [coe_add_arc])
  · right; exact mem_arc_of_add_subset hℓ h₂' h₂ (by rwa [coe_add_arc])

/-! ### From the complement back to the core -/

theorem eq_arc_of_single {Q : Set 𝕋} (hreg : closure (interior Q) = Q) {v ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓ1 : ℓ < 1) (hS : arc v (1 - ℓ) = (-interior Q)ᶜ) : Q = arc (-v) ℓ := by
  rw [eq_neg_closure_compl hreg hS, closure_compl_one (by linarith) (by linarith), neg_arc]
  exact arc_eq_arc (by linarith) ((coe_eq_coe_iff _ _).2 ⟨-1, by push_cast; ring⟩) (by ring)

theorem eq_arcs_of_double {Q : Set 𝕋} (hreg : closure (interior Q) = Q) {b₁ M₁ b₂ M₂ : ℝ}
    (h₁ : 0 ≤ M₁) (h₂ : 0 ≤ M₂) (o1 : b₁ + M₁ < b₂) (o2 : b₂ + M₂ < b₁ + 1)
    (hS : arc b₁ M₁ ∪ arc b₂ M₂ = (-interior Q)ᶜ) :
    Q = arc (-b₂) (b₂ - b₁ - M₁) ∪ arc (-b₁) (b₁ + 1 - b₂ - M₂) := by
  rw [eq_neg_closure_compl hreg hS, closure_compl_two h₁ h₂ o1 o2, Set.union_neg, neg_arc,
    neg_arc]
  congr 1
  · exact arc_eq_arc (by linarith) (by congr 1; ring) rfl
  · exact arc_eq_arc (by linarith) ((coe_eq_coe_iff _ _).2 ⟨-1, by push_cast; ring⟩) rfl

/-! ### Case "all single arcs" -/

theorem ss_windows {X Y Z KX KY KZ : Set 𝕋} {c w v ℓ : ℝ} (hℓ : ℓ = 1 / 4) (hX : X = arc c ℓ)
    (regY : closure (interior Y) = Y)
    (t1 : KY + X = (-interior Z)ᶜ) (t2 : KZ + X = (-interior Y)ᶜ) (t3 : KX + Y = (-interior Z)ᶜ)
    (hW : (-interior Z)ᶜ = arc w (1 - ℓ)) (hV : (-interior Y)ᶜ = arc v (1 - ℓ)) :
    KX ⊆ arc (w + v) (1 / 2) ∧ KY ⊆ arc (w - c) (1 / 2) ∧ KZ ⊆ arc (v - c) (1 / 2) := by
  have hY : Y = arc (-v) ℓ := eq_arc_of_single regY (by linarith) (by linarith) hV.symm
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h : {((t : ℝ) : 𝕋)} + arc (-v) ℓ ⊆ arc w (1 - ℓ) := by
      rw [← hW, ← t3, ← hY]; exact singleton_add_subset hx
    have := mem_arc_of_add_subset (by linarith) (by linarith) (by linarith) h
    rwa [show w - -v = w + v by ring, show 1 - ℓ - ℓ = 1 / 2 by rw [hℓ]; norm_num] at this
  · intro y hy
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h : {((t : ℝ) : 𝕋)} + arc c ℓ ⊆ arc w (1 - ℓ) := by
      rw [← hW, ← t1, ← hX]; exact singleton_add_subset hy
    have := mem_arc_of_add_subset (by linarith) (by linarith) (by linarith) h
    rwa [show 1 - ℓ - ℓ = 1 / 2 by rw [hℓ]; norm_num] at this
  · intro z hz
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    have h : {((t : ℝ) : 𝕋)} + arc c ℓ ⊆ arc v (1 - ℓ) := by
      rw [← hV, ← t2, ← hX]; exact singleton_add_subset hz
    have := mem_arc_of_add_subset (by linarith) (by linarith) (by linarith) h
    rwa [show 1 - ℓ - ℓ = 1 / 2 by rw [hℓ]; norm_num] at this

/-! ### Case "exactly one splits" (circle part) -/

theorem one_split_aux {X Q KX KQ S : Set 𝕋} {c q₀ ℓ b₁ M₁ b₂ M₂ : ℝ} (hℓ : ℓ = 1 / 4)
    (hX : X = arc c ℓ) (hQ : Q = arc q₀ ℓ) (h1 : KQ + X = S) (h2 : KX + Q = S)
    (hM1 : ℓ ≤ M₁) (hM2 : ℓ ≤ M₂) (hsum : M₁ + M₂ = 3 * ℓ) (o1 : b₁ + M₁ < b₂)
    (o2 : b₂ + M₂ < b₁ + 1) (hS : S = arc b₁ M₁ ∪ arc b₂ M₂)
    (hE : arc (q₀ + c) (2 * ℓ) ⊆ arc b₁ M₁) :
    ∃ c' ξ : ℝ, 2 * ℓ < ξ ∧ ξ < 3 * ℓ ∧ KX ⊆ arc c ℓ ∪ {((c + ξ : ℝ) : 𝕋)} ∧
      KQ ⊆ arc c' ℓ ∪ {((c' + ξ : ℝ) : 𝕋)} := by
  have f := fract_add_le_of_arc_subset (by linarith) (by linarith) (by linarith) hE
  have hf0 := Int.fract_nonneg (q₀ + c - b₁)
  have eM1 : M₁ = 2 * ℓ := by linarith
  have eM2 : M₂ = ℓ := by linarith
  have hq : ((q₀ + c : ℝ) : 𝕋) = b₁ := coe_eq_of_fract_eq_zero (le_antisymm (by linarith) hf0)
  obtain ⟨n, hn⟩ := (coe_eq_coe_iff _ _).1 hq
  refine ⟨b₁ - c, b₂ - b₁, by linarith, by linarith, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h : {((t : ℝ) : 𝕋)} + arc q₀ ℓ ⊆ arc b₁ M₁ ∪ arc b₂ M₂ := by
      rw [← hS, ← h2, ← hQ]; exact singleton_add_subset hx
    rcases mem_of_add_subset_two (by linarith) hM1 hM2 (by linarith) (by linarith) o1 o2 h with
      h' | h'
    · left
      rwa [arc_eq_arc (b' := c) (by linarith) ((coe_eq_coe_iff _ _).2 ⟨-n, by push_cast; linarith⟩)
        (show M₁ - ℓ = ℓ by linarith)] at h'
    · right
      rw [show M₂ - ℓ = 0 by linarith] at h'
      rw [mem_singleton_iff, coe_eq_of_mem_arc_zero h', coe_eq_coe_iff]
      exact ⟨-n, by push_cast; linarith⟩
  · intro y hy
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h : {((t : ℝ) : 𝕋)} + arc c ℓ ⊆ arc b₁ M₁ ∪ arc b₂ M₂ := by
      rw [← hS, ← h1, ← hX]; exact singleton_add_subset hy
    rcases mem_of_add_subset_two (by linarith) hM1 hM2 (by linarith) (by linarith) o1 o2 h with
      h' | h'
    · left
      rwa [show M₁ - ℓ = ℓ by linarith] at h'
    · right
      rw [show M₂ - ℓ = 0 by linarith] at h'
      rw [mem_singleton_iff, coe_eq_of_mem_arc_zero h']
      congr 1; ring

theorem one_split {X Q KX KQ S : Set 𝕋} {c q₀ ℓ b₁ M₁ b₂ M₂ : ℝ} (hℓ : ℓ = 1 / 4)
    (hX : X = arc c ℓ) (hQ : Q = arc q₀ ℓ) (hQK : Q ⊆ KQ) (h1 : KQ + X = S) (h2 : KX + Q = S)
    (hM1 : ℓ ≤ M₁) (hM2 : ℓ ≤ M₂) (hsum : M₁ + M₂ = 3 * ℓ) (o1 : b₁ + M₁ < b₂)
    (o2 : b₂ + M₂ < b₁ + 1) (hS : S = arc b₁ M₁ ∪ arc b₂ M₂) :
    ∃ c' ξ : ℝ, 2 * ℓ < ξ ∧ ξ < 3 * ℓ ∧ KX ⊆ arc c ℓ ∪ {((c + ξ : ℝ) : 𝕋)} ∧
      KQ ⊆ arc c' ℓ ∪ {((c' + ξ : ℝ) : 𝕋)} := by
  have hE : arc (q₀ + c) (2 * ℓ) ⊆ arc b₁ M₁ ∪ arc b₂ M₂ := by
    rw [← hS, ← h1, show 2 * ℓ = ℓ + ℓ by ring, ← arc_add_arc _ _ _ _ (by linarith) (by linarith),
      ← hQ, ← hX]
    exact Set.add_subset_add_right hQK
  rcases subset_or_of_closed (isPreconnected_arc _ _) (isClosed_arc _ _) (isClosed_arc _ _)
    (disjoint_arcs (by linarith) (by linarith) o1 o2) hE with h | h
  · exact one_split_aux hℓ hX hQ h1 h2 hM1 hM2 hsum o1 o2 hS h
  · refine one_split_aux (b₁ := b₂) (M₁ := M₂) (b₂ := b₁ + 1) (M₂ := M₁) hℓ hX hQ h1 h2 hM2 hM1
      (by linarith) (by linarith) (by linarith) ?_ h
    rw [hS, arc_add_one (by linarith), union_comm]

/-! ### Case "both split": contradiction -/

/-- Two separated arcs `E₁, E₂` (from the two arcs of `Y`) cannot lie in one arc of length `≤ 2ℓ`. -/
theorem tt_same {y₁ y₂ a b c ℓ w N : ℝ} (hℓ : ℓ = 1 / 4) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = ℓ) (o1 : y₁ + a < y₂) (o2 : y₂ + b < y₁ + 1) (hN0 : 0 ≤ N) (hN : N ≤ 2 * ℓ)
    (hE1 : arc (y₁ + c) (a + ℓ) ⊆ arc w N) (hE2 : arc (y₂ + c) (b + ℓ) ⊆ arc w N) : False := by
  have f1 := fract_add_le_of_arc_subset (by linarith) hN0 (by linarith) hE1
  have f2 := fract_add_le_of_arc_subset (by linarith) hN0 (by linarith) hE2
  have g1 := Int.floor_add_fract (y₁ + c - w)
  have g2 := Int.floor_add_fract (y₂ + c - w)
  have n1 := Int.fract_nonneg (y₁ + c - w)
  have n2 := Int.fract_nonneg (y₂ + c - w)
  set k : ℤ := ⌊y₂ + c - w⌋ - ⌊y₁ + c - w⌋
  have hk1 : (0 : ℝ) < k := by simp only [k]; push_cast; linarith
  have hk2 : (k : ℝ) < 1 := by simp only [k]; push_cast; linarith
  have : (0 : ℤ) < k := by exact_mod_cast hk1
  have : k < 1 := by exact_mod_cast hk2
  omega

theorem tt_matched {X Z KY SW : Set 𝕋} {a b c ℓ w₁ N₁ w₂ N₂ y₁ y₂ : ℝ} (hℓ : ℓ = 1 / 4)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = ℓ) (hX : X = arc c ℓ)
    (hN1 : ℓ ≤ N₁) (hN2 : ℓ ≤ N₂) (hN : N₁ + N₂ = 3 * ℓ) (o1 : w₁ + N₁ < w₂)
    (o2 : w₂ + N₂ < w₁ + 1) (hSW : SW = arc w₁ N₁ ∪ arc w₂ N₂) (t1 : KY + X = SW)
    (hZ : Z = arc (-w₂) (w₂ - w₁ - N₁) ∪ arc (-w₁) (w₁ + 1 - w₂ - N₂))
    (t5 : KY + Z = (-interior X)ᶜ)
    (hE1 : arc (y₁ + c) (a + ℓ) ⊆ arc w₁ N₁) (hE2 : arc (y₂ + c) (b + ℓ) ⊆ arc w₂ N₂) : False := by
  have f1 := fract_add_le_of_arc_subset (by linarith) (by linarith) (by linarith) hE1
  have f2 := fract_add_le_of_arc_subset (by linarith) (by linarith) (by linarith) hE2
  have n1 := Int.fract_nonneg (y₁ + c - w₁)
  have n2 := Int.fract_nonneg (y₂ + c - w₂)
  have e1 : N₁ = a + ℓ := by linarith
  have e2 : N₂ = b + ℓ := by linarith
  -- the trace `K_Y` is inside the two arcs of `Y`
  have hKY : KY ⊆ arc (w₁ - c) a ∪ arc (w₂ - c) b := by
    intro y hy
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h : {((t : ℝ) : 𝕋)} + arc c ℓ ⊆ arc w₁ N₁ ∪ arc w₂ N₂ := by
      rw [← hSW, ← t1, ← hX]; exact singleton_add_subset hy
    rcases mem_of_add_subset_two (by linarith) hN1 hN2 (by linarith) (by linarith) o1 o2 h with
      h' | h'
    · left; rwa [show N₁ - ℓ = a by linarith] at h'
    · right; rwa [show N₂ - ℓ = b by linarith] at h'
  -- the gap point
  set t := w₂ - w₁ with ht
  set g₁ := w₂ - w₁ - N₁ with hg₁
  set g₂ := w₁ + 1 - w₂ - N₂ with hg₂
  set mx := max (a + g₂) (b + g₁) with hmx
  set mn := min t (1 - t) with hmn
  have hmx1 : mx < mn := by
    rw [hmx, hmn, max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hmx0 : 0 ≤ mx := le_trans (by linarith) (le_max_left _ _)
  have hmn1 : mn ≤ 1 - t := min_le_right _ _
  have hmn2 : mn ≤ t := min_le_left _ _
  have hmxa : a + g₂ ≤ mx := le_max_left _ _
  have hmxb : b + g₁ ≤ mx := le_max_right _ _
  set m := (mx + mn) / 2 with hm
  have hm1 : mx < m := by rw [hm]; linarith
  have hm2 : m < mn := by rw [hm]; linarith
  have hgX : ((-c + m : ℝ) : 𝕋) ∈ (-interior X)ᶜ := by
    intro h
    have h' : ((-c + m : ℝ) : 𝕋) ∈ -X := Set.neg_subset_neg.2 interior_subset h
    rw [hX, neg_arc, mem_arc_iff (by linarith),
      fract_eq_of 0 (y := m + ℓ) (by push_cast; ring) (by linarith) (by linarith)] at h'
    linarith
  rw [← t5] at hgX
  have hsub : KY + Z ⊆ (arc (w₁ - c) a ∪ arc (w₂ - c) b) + Z := Set.add_subset_add_right hKY
  have hg := hsub hgX
  rw [hZ, Set.union_add, Set.add_union, Set.add_union, arc_add_arc _ _ _ _ ha.le (by linarith),
    arc_add_arc _ _ _ _ ha.le (by linarith), arc_add_arc _ _ _ _ hb.le (by linarith),
    arc_add_arc _ _ _ _ hb.le (by linarith)] at hg
  rcases hg with (hg | hg) | (hg | hg)
  · rw [mem_arc_iff (by linarith), fract_eq_of 0 (y := m + t) (by push_cast; ring) (by linarith)
      (by linarith)] at hg
    linarith
  · rw [mem_arc_iff (by linarith), fract_eq_of 0 (y := m) (by push_cast; ring) (by linarith)
      (by linarith)] at hg
    linarith
  · rw [mem_arc_iff (by linarith), fract_eq_of 0 (y := m) (by push_cast; ring) (by linarith)
      (by linarith)] at hg
    linarith
  · rw [mem_arc_iff (by linarith), fract_eq_of (-1) (y := m - t + 1) (by push_cast; ring)
      (by linarith) (by linarith)] at hg
    linarith

/-! ### The three cases together -/

lemma interior_nonempty_of_volume {Y : Set 𝕋} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : volume (interior Y) = ENNReal.ofReal ℓ) : (interior Y).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  rw [hne, measure_empty] at h
  exact absurd h.symm (ENNReal.ofReal_pos.2 hℓ).ne'

/-- The structure of `(−int Q)ᶜ = K + X` for `Q` regular closed of mass `ℓ` and `K ⊇ P` with
`P` of mass `ℓ`. -/
lemma structure_of {Q P K X : Set 𝕋} {c ℓ : ℝ} (hℓ : ℓ = 1 / 4) (hX : X = arc c ℓ)
    (volQ : volume (interior Q) = ENNReal.ofReal ℓ) (volP : volume (interior P) = ENNReal.ofReal ℓ)
    (hPK : P ⊆ K) (t : K + X = (-interior Q)ᶜ) :
    (∃ b, (-interior Q)ᶜ = arc b (3 * ℓ)) ∨ ∃ b₁ M₁ b₂ M₂ : ℝ, ℓ ≤ M₁ ∧ ℓ ≤ M₂ ∧
      M₁ + M₂ = 3 * ℓ ∧ b₁ + M₁ < b₂ ∧ b₂ + M₂ < b₁ + 1 ∧
      (-interior Q)ᶜ = arc b₁ M₁ ∪ arc b₂ M₂ := by
  have hKint : (interior K).Nonempty :=
    (interior_nonempty_of_volume (by rw [hℓ]; norm_num) volP).mono (interior_mono hPK)
  obtain ⟨x₀, hx₀, hbig⟩ := big_component hKint c ℓ (by rw [hℓ]; norm_num) (by rw [hℓ]; norm_num)
  rw [← hX, t] at hx₀ hbig
  refine arc_structure isOpen_interior.neg.isClosed_compl (by rw [hℓ]; norm_num)
    (by rw [hℓ]; norm_num) (by rw [← hX, t]) ?_ hx₀ hbig
  rw [volume_compl_neg_interior (by rw [hℓ]; norm_num) volQ]
  congr 1; rw [hℓ]; norm_num

/-- **One full band, circle part** (w5 "One full band"): "all single arcs" gives three windows of
length `1/2`; "exactly one splits" gives the shape handled on the grids; "both split" is impossible. -/
theorem band_cases {X Y Z KX KY KZ : Set 𝕋} {c ℓ : ℝ} (hℓ : ℓ = 1 / 4) (hX : X = arc c ℓ)
    (regY : closure (interior Y) = Y) (regZ : closure (interior Z) = Z)
    (volY : volume (interior Y) = ENNReal.ofReal ℓ) (volZ : volume (interior Z) = ENNReal.ofReal ℓ)
    (subY : Y ⊆ KY) (subZ : Z ⊆ KZ)
    (t1 : KY + X = (-interior Z)ᶜ) (t2 : KZ + X = (-interior Y)ᶜ) (t3 : KX + Y = (-interior Z)ᶜ)
    (t4 : KX + Z = (-interior Y)ᶜ) (t5 : KY + Z = (-interior X)ᶜ) :
    (InWindow KX (1 / 2) ∧ InWindow KY (1 / 2) ∧ InWindow KZ (1 / 2)) ∨
    (∃ c' ξ : ℝ, 2 * ℓ < ξ ∧ ξ < 3 * ℓ ∧ KX ⊆ arc c ℓ ∪ {((c + ξ : ℝ) : 𝕋)} ∧
      KY ⊆ arc c' ℓ ∪ {((c' + ξ : ℝ) : 𝕋)}) ∨
    (∃ c' ξ : ℝ, 2 * ℓ < ξ ∧ ξ < 3 * ℓ ∧ KX ⊆ arc c ℓ ∪ {((c + ξ : ℝ) : 𝕋)} ∧
      KZ ⊆ arc c' ℓ ∪ {((c' + ξ : ℝ) : 𝕋)}) := by
  have h3 : 3 * ℓ = 1 - ℓ := by rw [hℓ]; norm_num
  rcases structure_of hℓ hX volZ volY subY t1 with ⟨w, hw⟩ | ⟨w₁, N₁, w₂, N₂, hN1, hN2, hNs, ow1, ow2, hw⟩
  <;> rcases structure_of hℓ hX volY volZ subZ t2 with ⟨v, hv⟩ | ⟨v₁, M₁, v₂, M₂, hM1, hM2, hMs, ov1, ov2, hv⟩
  · -- all single arcs
    left
    rw [h3] at hw hv
    obtain ⟨h1, h2, h3⟩ := ss_windows hℓ hX regY t1 t2 t3 hw hv
    exact ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩
  · -- `W` single, `Y` splits
    right; right
    rw [h3] at hw
    have hZ : Z = arc (-w) ℓ := eq_arc_of_single regZ (by rw [hℓ]; norm_num) (by rw [hℓ]; norm_num)
      hw.symm
    exact one_split hℓ hX hZ subZ t2 t4 hM1 hM2 hMs ov1 ov2 hv
  · -- `Y` single, `W` splits
    right; left
    rw [h3] at hv
    have hY : Y = arc (-v) ℓ := eq_arc_of_single regY (by rw [hℓ]; norm_num) (by rw [hℓ]; norm_num)
      hv.symm
    exact one_split hℓ hX hY subY t1 t3 hN1 hN2 hNs ow1 ow2 hw
  · -- both split: impossible
    exfalso
    have hYe := eq_arcs_of_double regY (by linarith) (by linarith) ov1 ov2 hv.symm
    have hZe := eq_arcs_of_double regZ (by linarith) (by linarith) ow1 ow2 hw.symm
    set a := v₂ - v₁ - M₁ with ha
    set b := v₁ + 1 - v₂ - M₂ with hb
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hab : a + b = ℓ := by linarith
    have hE : ∀ y L, arc y L ⊆ Y → 0 ≤ L →
        arc (y + c) (L + ℓ) ⊆ arc w₁ N₁ ∪ arc w₂ N₂ := by
      intro y L hy hL
      rw [← hw, ← t1, ← arc_add_arc _ _ _ _ hL (by linarith), ← hX]
      exact Set.add_subset_add_right (hy.trans subY)
    have hE1 := hE (-v₂) a (by rw [hYe]; exact subset_union_left) ha0.le
    have hE2 := hE (-v₁) b (by rw [hYe]; exact subset_union_right) hb0.le
    have hd := disjoint_arcs (by linarith) (by linarith) ow1 ow2
    rcases subset_or_of_closed (isPreconnected_arc _ _) (isClosed_arc _ _) (isClosed_arc _ _) hd
      hE1 with h1 | h1 <;>
    rcases subset_or_of_closed (isPreconnected_arc _ _) (isClosed_arc _ _) (isClosed_arc _ _) hd
      hE2 with h2 | h2
    · exact tt_same hℓ ha0 hb0 hab (by linarith) (by linarith) (by linarith) (by linarith) h1 h2
    · exact tt_matched hℓ ha0 hb0 hab hX hN1 hN2 hNs ow1 ow2 hw t1 hZe t5 h1 h2
    · refine tt_matched (w₁ := w₂) (N₁ := N₂) (w₂ := w₁ + 1) (N₂ := N₁) hℓ ha0 hb0 hab hX hN2 hN1
        (by linarith) (by linarith) (by linarith) ?_ t1 ?_ t5 h1 (by rwa [arc_add_one (by linarith)])
      · rw [hw, arc_add_one (by linarith), union_comm]
      · rw [hZe, union_comm]
        congr 1
        · exact arc_eq_arc (by linarith) ((coe_eq_coe_iff _ _).2 ⟨1, by push_cast; ring⟩) (by ring)
        · exact arc_eq_arc (by linarith) rfl (by ring)
    · exact tt_same hℓ ha0 hb0 hab (by linarith) (by linarith) (by linarith) (by linarith) h1 h2

end BridgePlan.Windows
