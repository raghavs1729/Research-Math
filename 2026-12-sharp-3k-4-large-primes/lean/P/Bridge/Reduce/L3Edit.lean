import P.Bridge.Reduce.L2Arcs

/-!
# Block `Reduce`, layer `L3Edit`

The parts `FA.RunComp`, `FA.Sides`, `FA.Combined`, `FA.Counts`, `FA.TrioStep`, `FA.StepB`, `FA.FiniteArcs`, one `section` each.
Each section treats one step of the reduction.
-/

/-! ## Part `FA.RunComp` -/

section

/-!
# Block `Reduce`, 5.10: runs and components; the long gaps of the edited gap side

* `run_image_mem_comps`, `volume_run_image`: the image of a lifted run is a component, of measure
  equal to the length of the run.
* `rep_shift`: the chosen representative of a component differs from any lifted run with the same
  image by an integer.
* `gapCut_long_gap`: a lifted gap of `gapCut B t` of length `≥ h ≥ t` ends at the right end of a
  gap of `B` of measure `≥ h` (up to an integer): the hypothesis `hgj` of `transfer_avoid'`.
-/

open Set MeasureTheory Topology
open scoped ENNReal

namespace BridgePlan.FA

variable {O : Set UnitAddCircle} (hO : IsOpen O) {c : UnitAddCircle} (hc : c ∉ O)
include hO hc

lemma run_image_mem_comps {a b : ℝ} (hr : IsRun (π ⁻¹' O) a b) : π '' Ioo a b ∈ comps O := by
  have hx : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hr.1], by linarith [hr.1]⟩
  refine ⟨π ((a + b) / 2), hr.2.1 hx, ?_⟩
  obtain ⟨a', b', hr', he⟩ := component_eq_arc hO hc (hr.2.1 hx)
  rw [he]
  obtain ⟨y, hy, hyx⟩ := (he ▸ mem_connectedComponentIn (hr.2.1 hx) :
    π ((a + b) / 2) ∈ π '' Ioo a' b')
  obtain ⟨n, hn⟩ := exists_int_of_π_eq hyx
  have hr'' := hr'.add_int (per_preimage O) (-n)
  push_cast at hr''
  have hmem : (a + b) / 2 ∈ Ioo (a' + -n) (b' + -n) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨h1, h2⟩ := run_eq_of_mem hr hr'' hx hmem
  rw [h1, h2]
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q - n, ⟨by linarith [hq.1], by linarith [hq.2]⟩, by
      rw [← π_add_int (q - n) n, sub_add_cancel]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q + n, ⟨by linarith [hq.1], by linarith [hq.2]⟩, by
      rw [π_add_int]⟩

omit hO in
lemma volume_run_image {a b : ℝ} (hr : IsRun (π ⁻¹' O) a b) :
    volume (π '' Ioo a b) = ENNReal.ofReal (b - a) := by
  obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective c
  have hlen := hr.length_le_one (per_preimage O) (show c' ∉ π ⁻¹' O from hc)
  rw [volume_image_of_subset_Ioc (a := a) measurableSet_Ioo
    (fun x hx => ⟨hx.1, by linarith [hx.2]⟩), Real.volume_Ioo]

lemma rep_shift {a b : ℝ} (hr : IsRun (π ⁻¹' O) a b) :
    ∃ n : ℤ, (rep O (π '' Ioo a b)).1 = a + n ∧ (rep O (π '' Ioo a b)).2 = b + n := by
  obtain ⟨hr', he⟩ := rep_spec hO hc (run_image_mem_comps hO hc hr)
  set a' := (rep O (π '' Ioo a b)).1
  set b' := (rep O (π '' Ioo a b)).2
  have hx : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hr.1], by linarith [hr.1]⟩
  have : π ((a + b) / 2) ∈ π '' Ioo a' b' := he ▸ ⟨_, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := this
  obtain ⟨n, hn⟩ := exists_int_of_π_eq hyx
  -- `y = (a+b)/2 + n`
  have hr'' := hr.add_int (per_preimage O) n
  have hmem : y ∈ Ioo (a + n) (b + n) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨h1, h2⟩ := run_eq_of_mem hr' hr'' hy hmem
  exact ⟨n, h1, h2⟩

omit hO hc in
/-- **The long gaps of the edited gap side** are long gaps of the original side. -/
theorem gapCut_long_gap {B : Set UnitAddCircle} (hB : IsOpen B) {b : UnitAddCircle} (hb : b ∈ B)
    {t h : ℝ} (hth : t ≤ h) {e m : ℝ} (hrun : IsRun (π ⁻¹' (closure (gapCut B t))ᶜ) e m)
    (hlen : h ≤ m - e) :
    ∃ Γ ∈ comps (closure B)ᶜ, ENNReal.ofReal h ≤ volume Γ ∧
      ∃ n : ℤ, m = (rep (closure B)ᶜ Γ).2 + n := by
  set G := (closure B)ᶜ
  have hG : IsOpen G := isClosed_closure.isOpen_compl
  have hbG : b ∉ G := fun hh => hh (subset_closure hb)
  obtain ⟨b', rfl⟩ := QuotientAddGroup.mk_surjective b
  have hsub : (closure (gapCut B t))ᶜ ⊆ G :=
    compl_subset_compl.2 (closure_mono (subset_gapCut hB t))
  have hx : (e + m) / 2 ∈ Ioo e m := ⟨by linarith [hrun.1], by linarith [hrun.1]⟩
  have hxG : (e + m) / 2 ∈ π ⁻¹' G := hsub (hrun.2.1 hx)
  obtain ⟨e', m', hr', hx'⟩ := exists_run (isOpen_preimage hG) (per_preimage G)
    (show b' ∉ π ⁻¹' G from hbG) hxG
  set Γ := π '' Ioo e' m'
  have hΓ : Γ ∈ comps G := run_image_mem_comps hG hbG hr'
  have hvol : volume Γ = ENNReal.ofReal (m' - e') := volume_run_image hbG hr'
  -- `(e, m) ⊆ (e', m')`
  have hm'm : m ≤ m' := by
    by_contra hh; push Not at hh
    exact hr'.2.2.2 (hsub (hrun.2.1 ⟨by linarith [hx.1, hx'.2], hh⟩))
  have he'e : e' ≤ e := by
    by_contra hh; push Not at hh
    exact hr'.2.2.1 (hsub (hrun.2.1 ⟨hh, by linarith [hx'.1, hx.2]⟩))
  -- `Γ` is long
  have hlong : Γ ∈ longComps G t := by
    refine ⟨hΓ, ?_⟩
    rw [hvol]; exact ENNReal.ofReal_le_ofReal (by linarith)
  -- `(e', m')` misses the closure of `gapCut B t`
  have hΓgc : Disjoint Γ (gapCut B t) := by
    rw [Set.disjoint_left]
    intro p hp hp'
    exact hp' ⟨closure Γ, ⟨Γ, hlong, rfl⟩, subset_closure hp⟩
  have hΓcl : Γ ⊆ (closure (gapCut B t))ᶜ := by
    intro p hp hpc
    have hΓo : IsOpen Γ := isOpenMap_π _ isOpen_Ioo
    obtain ⟨q, hq, hqΓ⟩ := mem_closure_iff.1 hpc Γ hΓo hp
    exact Set.disjoint_left.1 hΓgc hq hqΓ
  have hmm' : m' ≤ m := by
    by_contra hh; push Not at hh
    exact hrun.2.2.2 (hΓcl ⟨m, ⟨by linarith [hrun.1], hh⟩, rfl⟩)
  have hme : m = m' := le_antisymm hm'm hmm'
  refine ⟨Γ, hΓ, ?_, ?_⟩
  · rw [hvol]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · obtain ⟨n, -, hn⟩ := rep_shift hG hbG hr'
    exact ⟨-n, by rw [hn, hme]; push_cast; ring⟩

end BridgePlan.FA

end

/-! ## Part `FA.Sides` -/

section

/-!
# Block `Reduce`, 5.10: measure accounting of the two kinds of edited sides

* `gap_side_edit`: the edited gap side `gapCut B t` minus (measurable hulls of) finitely many
  deletions `delSet` of budget `s` each: measurable, gains `≥ V(t) − s·#`, moves `≤ V(t) + s·#`.
* `run_side_edit`: the edited run side `runCut A t` plus finitely many disjoint extension pieces with
  new measure `b_r` each: measurable, gains exactly `Σ b_r − U(t)`, moves `≤ U(t) + Σ b_r`.
-/

open Set MeasureTheory Topology
open scoped ENNReal

namespace BridgePlan.FA

/-- Components of measure `≥ h`. -/
def bigC (O : Set UnitAddCircle) (h : ℝ) : Set (Set UnitAddCircle) :=
  {C ∈ comps O | h ≤ (volume C).toReal}

lemma bigC_finite {O : Set UnitAddCircle} (hO : IsOpen O) {c : UnitAddCircle} (hc : c ∉ O) {h : ℝ}
    (hh : 0 < h) : (bigC O h).Finite :=
  (comps_finite_le hO hc (ENNReal.ofReal_pos.2 hh)).subset fun _ ⟨hC, hle⟩ =>
    ⟨hC, (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hle⟩

lemma bigC_anti {O : Set UnitAddCircle} {h h' : ℝ} (hh : h ≤ h') : bigC O h' ⊆ bigC O h :=
  fun _ ⟨hC, hle⟩ => ⟨hC, hh.trans hle⟩

lemma toReal_le_diff_add (s t : Set UnitAddCircle) :
    (volume s).toReal ≤ (volume (s \ t)).toReal + (volume t).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    ((measure_mono (by intro x hx; by_cases h : x ∈ t <;> simp [hx, h])).trans (measure_union_le _ _))

/-- Measure of a symmetric difference, bounded by the two one-sided parts. -/
lemma toReal_symmDiff_le {E O X Y : Set UnitAddCircle} (h1 : E \ O ⊆ X) (h2 : O \ E ⊆ Y) :
    (volume (symmDiff E O)).toReal ≤ (volume X).toReal + (volume Y).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    ((measure_mono (union_subset_union h1 h2)).trans (measure_union_le _ _))

/-! ### The gap side -/

theorem gap_side_edit {B : Set UnitAddCircle} (hB : IsOpen B) (hfr : volume (frontier B) = 0)
    {b : UnitAddCircle} (hb : b ∈ B) {t : ℝ} (ht : 0 < t) {ι : Type*} [Fintype ι] (c : ι → ℝ)
    {δ s : ℝ} (hδ : δ < 1 / 2) (hs : 0 ≤ s) :
    let E := gapCut B t \ ⋃ g, toMeasurable volume (delSet (gapCut B t) (c g) δ s)
    MeasurableSet E ∧ E ⊆ gapCut B t \ ⋃ g, delSet (gapCut B t) (c g) δ s ∧
    (volume B).toReal + (volume (shortPart (closure B)ᶜ t)).toReal - s * Fintype.card ι ≤
      (volume E).toReal ∧
    (volume (symmDiff E B)).toReal ≤ (volume (shortPart (closure B)ᶜ t)).toReal + s * Fintype.card ι := by
  intro E
  have hgc := volume_gapCut hB hfr hb ht
  set G := (closure B)ᶜ
  have hbG : b ∉ G := fun hh => hh (subset_closure hb)
  have hgo : IsOpen (gapCut B t) := by
    unfold gapCut
    apply isOpen_compl_iff.2
    apply Set.Finite.isClosed_sUnion
      ((comps_finite_le isClosed_closure.isOpen_compl hbG (ENNReal.ofReal_pos.2 ht)).image _)
    rintro _ ⟨Γ, -, rfl⟩; exact isClosed_closure
  set D := ⋃ g, toMeasurable volume (delSet (gapCut B t) (c g) δ s)
  have hD : MeasurableSet D := MeasurableSet.iUnion fun g => measurableSet_toMeasurable _ _
  have hDle : (volume D).toReal ≤ s * Fintype.card ι := by
    have h1 : volume D ≤ ∑ g, volume (toMeasurable volume (delSet (gapCut B t) (c g) δ s)) :=
      measure_iUnion_fintype_le _ _
    have h2 : ∑ g, volume (toMeasurable volume (delSet (gapCut B t) (c g) δ s)) ≤
        ∑ _g : ι, ENNReal.ofReal s := Finset.sum_le_sum fun g _ => by
      rw [measure_toMeasurable]; exact volume_delSet_le _ hgo _ hδ hs
    have h3 := h1.trans h2
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hs] at this
    linarith
  have hBsub : B ⊆ gapCut B t := subset_gapCut hB t
  refine ⟨hgo.measurableSet.diff hD, sdiff_subset_sdiff_right (iUnion_mono fun g => subset_toMeasurable _ _),
    ?_, ?_⟩
  · have h := toReal_le_diff_add (gapCut B t) D
    rw [hgc, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
    linarith
  · have hdiff : (volume (gapCut B t \ B)).toReal = (volume (shortPart G t)).toReal := by
      rw [measure_sdiff hBsub hB.measurableSet.nullMeasurableSet (measure_ne_top _ _), hgc,
        ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
    have h := toReal_symmDiff_le (E := E) (O := B) (X := gapCut B t \ B) (Y := D)
      (sdiff_subset_sdiff_left sdiff_subset)
      (fun x ⟨hxB, hxE⟩ => by
        by_contra hxD; exact hxE ⟨hBsub hxB, hxD⟩)
    linarith

/-! ### The run side -/

lemma volume_Icc_diff_ne_top (a u : ℝ) (S : Set ℝ) : volume (Icc (a - u) a \ S) ≠ ⊤ :=
  ((measure_mono sdiff_subset).trans_lt measure_Icc_lt_top).ne

theorem run_side_edit {A : Set UnitAddCircle} (hA : IsOpen A) {a₀ : UnitAddCircle} (ha₀ : a₀ ∉ A)
    (t : ℝ) {ι : Type*} [Fintype ι] (a b u bud : ι → ℝ) {δ : ℝ} (hδ1 : δ < 1)
    (hrun : ∀ r, IsRun (π ⁻¹' A) (a r) (b r)) (hu : ∀ r, 0 ≤ u r ∧ u r ≤ δ)
    (hδ : ∀ r, δ < b r - a r) (hne : ∀ r r', r ≠ r' → ∀ n : ℤ, a r' ≠ a r + n)
    (hbud : ∀ r, 0 ≤ bud r) (hmiss : ∀ r, 0 < bud r → missing (runCut A t) (a r) (u r) = bud r) :
    let E := runCut A t ∪ ⋃ r, if 0 < bud r then π '' Icc (a r - u r) (a r) else ∅
    MeasurableSet E ∧
    (volume E).toReal = (volume A).toReal - (volume (shortPart A t)).toReal + ∑ r, bud r ∧
    (volume (symmDiff E A)).toReal ≤ (volume (shortPart A t)).toReal + ∑ r, bud r := by
  intro E
  set R := runCut A t
  have hRo : IsOpen R := isOpen_sUnion fun C hC => comps_isOpen hA ha₀ hC.1
  set P : ι → Set UnitAddCircle := fun r => if 0 < bud r then π '' Icc (a r - u r) (a r) else ∅
  set Q : ι → Set UnitAddCircle := fun r => P r \ R
  have hPm : ∀ r, MeasurableSet (P r) := fun r => by
    simp only [P]; split_ifs
    · exact (isCompact_Icc.image (by fun_prop : Continuous π)).isClosed.measurableSet
    · exact MeasurableSet.empty
  have hQm : ∀ r, MeasurableSet (Q r) := fun r => (hPm r).diff hRo.measurableSet
  have hQvol : ∀ r, volume (Q r) = ENNReal.ofReal (bud r) := by
    intro r
    simp only [Q, P]; split_ifs with h
    · rw [volume_piece_diff hRo (a r) (by linarith [(hu r).2]), ← hmiss r h, missing,
        ENNReal.ofReal_toReal (volume_Icc_diff_ne_top _ _ _)]
    · rw [empty_sdiff, measure_empty, show bud r = 0 by linarith [hbud r, not_lt.1 h],
        ENNReal.ofReal_zero]
  have hQdisj : Pairwise (Function.onFun Disjoint Q) := by
    intro r r' hrr
    apply Disjoint.mono (sdiff_subset) (sdiff_subset)
    simp only [P]; split_ifs
    · exact pieces_disjoint (hrun r) (hrun r') (hu r) (hu r') (hδ r) (hδ r') (hne r r' hrr)
    all_goals simp
  have hEeq : E = R ∪ ⋃ r, Q r := by
    ext x; simp only [E, Q, mem_union, mem_iUnion, mem_sdiff]
    constructor
    · rintro (h | ⟨r, hr⟩)
      · exact Or.inl h
      · by_cases hx : x ∈ R
        · exact Or.inl hx
        · exact Or.inr ⟨r, hr, hx⟩
    · rintro (h | ⟨r, hr, -⟩)
      · exact Or.inl h
      · exact Or.inr ⟨r, hr⟩
  have hdisjRQ : Disjoint R (⋃ r, Q r) := by
    rw [disjoint_iUnion_right]; intro r; exact disjoint_sdiff_right
  have hUQ : volume (⋃ r, Q r) = ENNReal.ofReal (∑ r, bud r) := by
    rw [measure_iUnion hQdisj hQm, tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun r _ => hbud r)]
    exact Finset.sum_congr rfl fun r _ => hQvol r
  have hsum0 : 0 ≤ ∑ r, bud r := Finset.sum_nonneg fun r _ => hbud r
  have hUQr : (volume (⋃ r, Q r)).toReal = ∑ r, bud r := by rw [hUQ, ENNReal.toReal_ofReal hsum0]
  have hRS := volume_runCut_add hA ha₀ t
  have hRSr : (volume R).toReal + (volume (shortPart A t)).toReal = (volume A).toReal := by
    rw [← hRS, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hEeq]; exact hRo.measurableSet.union (MeasurableSet.iUnion hQm)
  · rw [hEeq, measure_union hdisjRQ (MeasurableSet.iUnion hQm),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hUQr]
    linarith
  · have hRA : R ⊆ A := runCut_subset A t
    have h := toReal_symmDiff_le (E := E) (O := A) (X := ⋃ r, Q r) (Y := shortPart A t)
      (by
        rintro x ⟨hxE, hxA⟩
        rw [hEeq] at hxE
        rcases hxE with h | h
        · exact absurd (hRA h) hxA
        · exact h)
      (by
        rintro x ⟨hxA, hxE⟩
        rw [← runCut_union_shortPart (A := A) t] at hxA
        rcases hxA with h | h
        · exact absurd (Or.inl h) (by rw [hEeq] at hxE; exact hxE)
        · exact h)
    linarith

end BridgePlan.FA

end

/-! ## Part `FA.Combined` -/

section

/-!
# Block `Reduce`, 5.10: the combined edit for a circle trio (plan Step A)

`combined_edit`: for a trio `A, Bj, Bk` avoiding zero (`A` regular open, `Bj, Bk` open with null
frontier) and thresholds `hj, hk > 0`, there is a budget bound `β₀ > 0` such that for every scale
`0 < t ≤ min hj hk` and budgets `sj, sk ≥ 0` with `sj + sk ≤ β₀` there are measurable sets avoiding
zero with
* `|E₁| = |A| − U(t) + sj·n_A(hj) + sk·n_A(hk)`, `|E₁ Δ A| ≤ U(t) + sj·n_A(hj) + sk·n_A(hk)`,
* `|E_q| ≥ |B_q| + V_q(t) − s_q·m_q(h_q)`, `|E_q Δ B_q| ≤ V_q(t) + s_q·m_q(h_q)`,

where `U(t)` (`V_q(t)`) is the total measure of the components of `A` (gaps of `B_q`) shorter
than `t`, and `n_A(h)` (`m_q(h)`) is the number of components of `A` (gaps of `B_q`) of measure
`≥ h`. Paper: proof of Prop. `prop:finitearcs`, edited trio plus measure-based transfer.
-/

open Set MeasureTheory Topology
open scoped ENNReal

namespace BridgePlan.FA

lemma isOpen_gapCut (B : Set UnitAddCircle) {b : UnitAddCircle} (hb : b ∈ B) {t : ℝ} (ht : 0 < t) :
    IsOpen (gapCut B t) := by
  unfold gapCut
  apply isOpen_compl_iff.2
  apply Set.Finite.isClosed_sUnion
    ((comps_finite_le isClosed_closure.isOpen_compl (fun hh => hh (subset_closure hb))
      (ENNReal.ofReal_pos.2 ht)).image _)
  rintro _ ⟨Γ, -, rfl⟩; exact isClosed_closure

lemma missing_anti {A A' : Set UnitAddCircle} (h : A' ⊆ A) (a u : ℝ) :
    missing A a u ≤ missing A' a u :=
  ENNReal.toReal_mono (volume_Icc_diff_ne_top _ _ _)
    (measure_mono (sdiff_subset_sdiff_right (preimage_mono h)))

lemma image_Ioo_add_int (a b : ℝ) (n : ℤ) : π '' Ioo (a + n) (b + n) = π '' Ioo a b := by
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q - n, ⟨by linarith [hq.1], by linarith [hq.2]⟩, by
      rw [← π_add_int (q - n) n, sub_add_cancel]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q + n, ⟨by linarith [hq.1], by linarith [hq.2]⟩, π_add_int q n⟩

lemma rep_inj {O : Set UnitAddCircle} (hO : IsOpen O) {c : UnitAddCircle} (hc : c ∉ O)
    {C C' : Set UnitAddCircle} (hC : C ∈ comps O) (hC' : C' ∈ comps O) (n : ℤ)
    (h : (rep O C').1 = (rep O C).1 + n) : C' = C := by
  obtain ⟨hr, he⟩ := rep_spec hO hc hC
  obtain ⟨hr', he'⟩ := rep_spec hO hc hC'
  have hrn := hr.add_int (per_preimage O) n
  set a := (rep O C).1; set b := (rep O C).2
  set a' := (rep O C').1; set b' := (rep O C').2
  have h1 := hr.1; have h2 := hr'.1
  set x := a' + min (b' - a') (b - a) / 2
  have hm1 : 0 < min (b' - a') (b - a) := lt_min (by linarith) (by linarith)
  have hm2 := min_le_left (b' - a') (b - a)
  have hm3 := min_le_right (b' - a') (b - a)
  have hx' : x ∈ Ioo a' b' := ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
  have hx : x ∈ Ioo (a + n) (b + n) := ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
  obtain ⟨-, hbb⟩ := run_eq_of_mem hr' hrn hx' hx
  rw [he', he, ← image_Ioo_add_int a b n, ← h, ← hbb]

lemma card_filter_bigC {O : Set UnitAddCircle} {h₀ h : ℝ} (hS0 : (bigC O h₀).Finite) (hh : h₀ ≤ h)
    (hS : (bigC O h).Finite) :
    (hS0.toFinset.filter (fun C => h ≤ (volume C).toReal)).card = (bigC O h).ncard := by
  rw [Set.ncard_eq_toFinset_card _ hS]
  congr 1
  ext C
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, bigC, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hC, -⟩, hle⟩; exact ⟨hC, hle⟩
  · rintro ⟨hC, hle⟩; exact ⟨⟨hC, hh.trans hle⟩, hle⟩

lemma sum_budget {L : Finset (Set UnitAddCircle)} {h₀ hj hk sj sk : ℝ} {O : Set UnitAddCircle}
    (hL : (bigC O h₀).Finite) (hLe : L = hL.toFinset) (hj0 : h₀ ≤ hj) (hk0 : h₀ ≤ hk)
    (hSj : (bigC O hj).Finite) (hSk : (bigC O hk).Finite) :
    ∑ r : L, budget hj hk sj sk (volume (r : Set UnitAddCircle)).toReal =
      sj * (bigC O hj).ncard + sk * (bigC O hk).ncard := by
  rw [Finset.sum_coe_sort L (fun C => budget hj hk sj sk (volume C).toReal)]
  simp only [budget]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, hLe, card_filter_bigC hL hj0 hSj, card_filter_bigC hL hk0 hSk, nsmul_eq_mul,
    nsmul_eq_mul]
  ring

/-- **The combined edit** (plan Step A). -/
theorem combined_edit {A Bj Bk : Set UnitAddCircle} (hA : IsOpen A)
    (hAreg : interior (closure A) = A) {a₀ : UnitAddCircle} (ha₀ : a₀ ∉ A)
    (hBj : IsOpen Bj) (hBjfr : volume (frontier Bj) = 0) {bj : UnitAddCircle} (hbj : bj ∈ Bj)
    (hBk : IsOpen Bk) (hBkfr : volume (frontier Bk) = 0) {bk : UnitAddCircle} (hbk : bk ∈ Bk)
    (hav : Avoid3 A Bj Bk) {hj hk : ℝ} (hhj : 0 < hj) (hhk : 0 < hk) :
    ∃ β₀ > 0, ∀ t, 0 < t → t ≤ min hj hk → ∀ sj sk : ℝ, 0 ≤ sj → 0 ≤ sk → sj + sk ≤ β₀ →
    ∃ E₁ E₂ E₃ : Set UnitAddCircle, MeasurableSet E₁ ∧ MeasurableSet E₂ ∧ MeasurableSet E₃ ∧
      Avoid3 E₁ E₂ E₃ ∧
      (volume E₁).toReal = (volume A).toReal - (volume (shortPart A t)).toReal
          + (sj * (bigC A hj).ncard + sk * (bigC A hk).ncard) ∧
      (volume (symmDiff E₁ A)).toReal ≤ (volume (shortPart A t)).toReal
          + (sj * (bigC A hj).ncard + sk * (bigC A hk).ncard) ∧
      (volume Bj).toReal + (volume (shortPart (closure Bj)ᶜ t)).toReal
          - sj * (bigC (closure Bj)ᶜ hj).ncard ≤ (volume E₂).toReal ∧
      (volume (symmDiff E₂ Bj)).toReal ≤ (volume (shortPart (closure Bj)ᶜ t)).toReal
          + sj * (bigC (closure Bj)ᶜ hj).ncard ∧
      (volume Bk).toReal + (volume (shortPart (closure Bk)ᶜ t)).toReal
          - sk * (bigC (closure Bk)ᶜ hk).ncard ≤ (volume E₃).toReal ∧
      (volume (symmDiff E₃ Bk)).toReal ≤ (volume (shortPart (closure Bk)ᶜ t)).toReal
          + sk * (bigC (closure Bk)ᶜ hk).ncard := by
  set h₀ := min hj hk
  have hh₀ : 0 < h₀ := lt_min hhj hhk
  set δ := min (h₀ / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδh : δ ≤ h₀ / 4 := min_le_left _ _
  have hδq : δ ≤ 1 / 4 := min_le_right _ _
  have hL0 := bigC_finite hA ha₀ hh₀
  set L₀ := hL0.toFinset with hL₀def
  have hmemL : ∀ C ∈ L₀, C ∈ comps A ∧ h₀ ≤ (volume C).toReal := fun C hC =>
    (Set.Finite.mem_toFinset hL0).1 hC
  -- representatives
  have hrep : ∀ C ∈ L₀, IsRun (π ⁻¹' A) (rep A C).1 (rep A C).2 ∧ C = π '' Ioo (rep A C).1 (rep A C).2 :=
    fun C hC => rep_spec hA ha₀ (hmemL C hC).1
  have hlen : ∀ C ∈ L₀, (rep A C).2 = (rep A C).1 + (volume C).toReal := by
    intro C hC
    obtain ⟨hr, he⟩ := hrep C hC
    have hv := volume_run_image ha₀ hr
    rw [← he] at hv
    rw [hv, ENNReal.toReal_ofReal (by linarith [hr.1])]; ring
  -- the budget bound
  obtain ⟨β₀, hβ₀, hβ⟩ := exists_pos_forall_finset L₀ (fun C β => β ≤ missing A (rep A C).1 δ)
    (fun r ε ε' _ hle h => hle.trans h)
    (fun C hC => ⟨_, missing_pos hAreg (hrep C hC).1 hδ0, le_rfl⟩)
  refine ⟨β₀, hβ₀, fun t ht htle sj sk hsj hsk hsβ => ?_⟩
  have hth₀ : t ≤ h₀ := htle
  -- the edited trio
  have hav' := edited_avoid hA ha₀ hav t
  set A' := runCut A t
  set Bj' := gapCut Bj t
  set Bk' := gapCut Bk t
  have hBj'o : IsOpen Bj' := isOpen_gapCut Bj hbj ht
  have hBk'o : IsOpen Bk' := isOpen_gapCut Bk hbk ht
  -- run data
  set ℓ : L₀ → ℝ := fun r => (volume (r : Set UnitAddCircle)).toReal
  set ar : L₀ → ℝ := fun r => (rep A r).1
  set bud : L₀ → ℝ := fun r => budget hj hk sj sk (ℓ r)
  have hbud0 : ∀ r, 0 ≤ bud r := fun r => by
    simp only [bud, budget]; split_ifs <;> linarith
  have hbudle : ∀ r, bud r ≤ sj + sk := fun r => by
    simp only [bud, budget]; split_ifs <;> linarith
  have hext : ∀ r : L₀, ∃ u ∈ Icc 0 δ, missing A' (ar r) u = bud r := fun r =>
    exists_extension A' (ar r) hδ0.le (hbud0 r)
      (((hbudle r).trans hsβ).trans ((hβ r r.2).trans (missing_anti (runCut_subset A t) _ _)))
  choose ur hur hurm using hext
  have hℓ : ∀ r : L₀, h₀ ≤ ℓ r := fun r => (hmemL r r.2).2
  -- gap data
  set Gj := (closure Bj)ᶜ
  set Gk := (closure Bk)ᶜ
  have hbjG : bj ∉ Gj := fun hh => hh (subset_closure hbj)
  have hbkG : bk ∉ Gk := fun hh => hh (subset_closure hbk)
  have hGjo : IsOpen Gj := isClosed_closure.isOpen_compl
  have hGko : IsOpen Gk := isClosed_closure.isOpen_compl
  have hLj := bigC_finite hGjo hbjG hhj
  have hLk := bigC_finite hGko hbkG hhk
  set Lj := hLj.toFinset
  set Lk := hLk.toFinset
  set cj : Lj → ℝ := fun g => (rep Gj g).2
  set ck : Lk → ℝ := fun g => (rep Gk g).2
  -- the sides
  obtain ⟨hE₂m, hE₂sub, hE₂g, hE₂d⟩ := gap_side_edit hBj hBjfr hbj ht cj
    (show δ < 1 / 2 by linarith) hsj
  obtain ⟨hE₃m, hE₃sub, hE₃g, hE₃d⟩ := gap_side_edit hBk hBkfr hbk ht ck
    (show δ < 1 / 2 by linarith) hsk
  obtain ⟨hE₁m, hE₁v, hE₁d⟩ := run_side_edit hA ha₀ t ar (fun r => ar r + ℓ r) ur bud
    (show δ < 1 by linarith)
    (fun r => by have := (hrep r r.2).1; rwa [hlen r r.2] at this)
    (fun r => ⟨(hur r).1, (hur r).2⟩)
    (fun r => by show δ < ar r + ℓ r - ar r; linarith [hℓ r])
    (fun r r' hne n he => hne (Subtype.ext (rep_inj hA ha₀ (C := (r : Set UnitAddCircle))
      (C' := (r' : Set UnitAddCircle)) (hmemL r r.2).1 (hmemL r' r'.2).1 n he).symm))
    hbud0 (fun r _ => hurm r)
  have hsumA := sum_budget (sj := sj) (sk := sk) hL0 rfl (min_le_left hj hk) (min_le_right hj hk)
    (bigC_finite hA ha₀ hhj) (bigC_finite hA ha₀ hhk)
  have hcardj : (Fintype.card Lj : ℝ) = (bigC Gj hj).ncard := by
    rw [Fintype.card_coe, Set.ncard_eq_toFinset_card _ hLj]
  have hcardk : (Fintype.card Lk : ℝ) = (bigC Gk hk).ncard := by
    rw [Fintype.card_coe, Set.ncard_eq_toFinset_card _ hLk]
  refine ⟨_, _, _, hE₁m, hE₂m, hE₃m, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- avoidance: the measure-based transfer on the edited trio
    have hT := transfer_avoid' hBj'o hBk'o hav' ar ℓ ur cj ck (δ := δ) (hj := hj) (hk := hk)
      hsj hsk
      (fun r w hw => by
        obtain ⟨hr, he⟩ := hrep r r.2
        refine ⟨r, ⟨(hmemL r r.2).1, ?_⟩, ?_⟩
        · rw [← ENNReal.ofReal_toReal (measure_ne_top volume (r : Set UnitAddCircle))]
          exact ENNReal.ofReal_le_ofReal (hth₀.trans (hℓ r))
        · rw [he]; exact ⟨w, ⟨hw.1, by rw [hlen r r.2]; exact hw.2⟩, rfl⟩)
      (fun r => ⟨(hur r).1, (hur r).2⟩)
      (fun r => by linarith [hℓ r])
      (fun r => by
        show _ ≤ ENNReal.ofReal (bud r)
        rw [← hurm r, missing, ENNReal.ofReal_toReal (volume_Icc_diff_ne_top _ _ _)])
      (fun e m hr hle => by
        obtain ⟨Γ, hΓ, hΓv, n, hn⟩ := gapCut_long_gap hBj hbj (htle.trans (min_le_left _ _)) hr hle
        refine ⟨⟨Γ, (Set.Finite.mem_toFinset hLj).2 ⟨hΓ, ?_⟩⟩, n, hn⟩
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hΓv)
      (fun e m hr hle => by
        obtain ⟨Γ, hΓ, hΓv, n, hn⟩ := gapCut_long_gap hBk hbk (htle.trans (min_le_right _ _)) hr hle
        refine ⟨⟨Γ, (Set.Finite.mem_toFinset hLk).2 ⟨hΓ, ?_⟩⟩, n, hn⟩
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hΓv)
    exact hT.mono subset_rfl hE₂sub hE₃sub
  · rw [hE₁v, hsumA]
  · rw [← hsumA]; exact hE₁d
  · rw [← hcardj]; exact hE₂g
  · rw [← hcardj]; exact hE₂d
  · rw [← hcardk]; exact hE₃g
  · rw [← hcardk]; exact hE₃d

end BridgePlan.FA

end

/-! ## Part `FA.Counts` -/

section

/-!
# Block `Reduce`, 5.10: counts and short parts in the language of `FA.cnt_bounded`

* `cnt_comps`: `cnt` of the component measures is the number of components of measure `≥ h`.
* `Us_comps`: `Us` of the component measures is the measure of the short part.
* `tsum_comps_ne_top`: the component measures have finite sum.
* `shortPart_small`: the short part has small measure at small scales.
-/

open Set MeasureTheory Topology Filter
open scoped ENNReal

namespace BridgePlan.FA

variable {O : Set UnitAddCircle} (hO : IsOpen O) {c : UnitAddCircle} (hc : c ∉ O)
include hO hc

/-- The measures of the components. -/
noncomputable def cl (O : Set UnitAddCircle) : comps O → ℝ :=
  fun C => (volume (C : Set UnitAddCircle)).toReal

omit hO hc in
lemma cl_ofReal (C : comps O) : ENNReal.ofReal (cl O C) = volume (C : Set UnitAddCircle) :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

lemma cnt_comps {h : ℝ} (hh : 0 < h) : cnt (cl O) h = ((bigC O h).ncard : ℝ≥0∞) := by
  have hfin := bigC_finite hO hc hh
  unfold cnt
  have e : ∀ C : comps O, (if h ≤ cl O C then (1 : ℝ≥0∞) else 0) =
      (bigC O h).indicator (fun _ => 1) (C : Set UnitAddCircle) := by
    intro C
    by_cases hC : h ≤ cl O C
    · rw [ite_cond_eq_true _ _ (eq_true hC), indicator_of_mem (s := bigC O h) (show _ ∈ bigC O h from ⟨C.2, hC⟩)]
    · rw [ite_cond_eq_false _ _ (eq_false hC), indicator_of_notMem (s := bigC O h) (fun (hm : _ ∈ bigC O h) => hC hm.2)]
  simp_rw [e]
  rw [tsum_subtype (comps O) ((bigC O h).indicator fun _ => (1 : ℝ≥0∞))]
  have e2 : (comps O).indicator ((bigC O h).indicator fun _ => (1 : ℝ≥0∞)) =
      (bigC O h).indicator fun _ => 1 := by
    funext X
    by_cases hX : X ∈ comps O
    · rw [indicator_of_mem hX]
    · rw [indicator_of_notMem hX, indicator_of_notMem (s := bigC O h) (fun (hm : _ ∈ bigC O h) => hX hm.1)]
  rw [e2, ← tsum_subtype, ENNReal.tsum_set_one, ← hfin.cast_ncard_eq]
  simp

lemma Us_comps {t : ℝ} (ht : 0 < t) : Us (cl O) t = volume (shortPart O t) := by
  rw [volume_shortPart hO hc]
  unfold Us
  congr 1; funext C
  simp only [← cl_ofReal C, ENNReal.ofReal_lt_ofReal_iff ht]

lemma tsum_comps_ne_top : ∑' C : comps O, ENNReal.ofReal (cl O C) ≠ ∞ := by
  have : Countable (comps O) := (comps_countable hO hc).to_subtype
  simp_rw [cl_ofReal]
  rw [← measure_iUnion (pairwise_disjoint_comps_fam (A := O) (fun C => C) (fun C => subset_rfl))
    (fun C => comps_measurableSet hO hc C.2)]
  exact measure_ne_top _ _

lemma cl_pos (C : comps O) : 0 < cl O C := comps_vol_pos hO hc C.2

omit hO hc in
lemma shortPart_eq_diff (t : ℝ) : shortPart O t = O \ runCut O t := by
  ext x; constructor
  · intro hx
    refine ⟨?_, fun h => Set.disjoint_left.1 (disjoint_runCut_shortPart (A := O) t) h hx⟩
    rw [← runCut_union_shortPart (A := O) t]; exact Or.inr hx
  · rintro ⟨hxO, hxR⟩
    rw [← runCut_union_shortPart (A := O) t] at hxO
    rcases hxO with h | h
    · exact absurd h hxR
    · exact h

lemma shortPart_small {ε : ℝ} (hε : 0 < ε) :
    ∃ t₁ > 0, ∀ t ≤ t₁, (volume (shortPart O t)).toReal < ε := by
  set s : ℕ → Set UnitAddCircle := fun n => shortPart O (1 / (n + 1))
  have hmono : ∀ {t t' : ℝ}, t ≤ t' → shortPart O t ⊆ shortPart O t' := by
    intro t t' htt' x hx
    rw [shortPart_eq_diff] at hx ⊢
    refine ⟨hx.1, fun hx' => hx.2 ?_⟩
    obtain ⟨C, ⟨hC, hCt⟩, hxC⟩ := hx'
    exact ⟨C, ⟨hC, (ENNReal.ofReal_le_ofReal htt').trans hCt⟩, hxC⟩
  have hanti : Antitone s := by
    intro n m hnm
    apply hmono
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  have hmeas : ∀ n, NullMeasurableSet (s n) volume := fun n => by
    simp only [s]; rw [shortPart_eq_diff]
    exact (hO.measurableSet.diff (measurableSet_runCut hO hc _)).nullMeasurableSet
  have hempty : (⋂ n, s n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    rw [mem_iInter] at hx
    have hx0 := hx 0
    simp only [s] at hx0; rw [shortPart_eq_diff] at hx0
    set C := connectedComponentIn O x
    have hC : C ∈ comps O := mem_comps_of_mem hx0.1
    have hpos : 0 < (volume C).toReal := comps_vol_pos hO hc hC
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hxn := hx n
    simp only [s] at hxn; rw [shortPart_eq_diff] at hxn
    apply hxn.2
    refine ⟨C, ⟨hC, ?_⟩, mem_connectedComponentIn hx0.1⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top volume C)]
    exact ENNReal.ofReal_le_ofReal hn.le
  have hT := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at hT
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨1 / (n + 1), by positivity, fun t ht => ?_⟩
  have h1 : volume (shortPart O t) < ENNReal.ofReal ε :=
    (measure_mono (hmono ht)).trans_lt hn
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h1 |>.trans_le
    (ENNReal.toReal_ofReal hε.le).le

end BridgePlan.FA

end

/-! ## Part `FA.TrioStep` -/

section

/-!
# Block `Reduce`, 5.10: local optimality applied to the combined edit

`trio_step`: for a circle trio, with the radius `η` of local optimality, for distinct sides
`(i, j, k)` and thresholds `hj, hk > 0` there is `β₀ > 0` such that, at every scale
`0 < t ≤ min hj hk` and for budgets `sj + sk ≤ β₀`, if the distance bounds of `combined_edit` are
`< η` then the lower bounds of the gains,
`g_i = −U + sj·n(hj) + sk·n(hk)`, `g_j = V_j − sj·m_j(hj)`, `g_k = V_k − sk·m_k(hk)`,
are not `Bad` (`Bad` = the conclusion forbidden by local optimality: `S > 0` and `S + g_l > 0`).
-/

open Set MeasureTheory Topology
open scoped ENNReal Pointwise

namespace BridgePlan.FA

/-- The gain pattern excluded by local optimality. -/
def Bad (gi gj gk : ℝ) : Prop :=
  0 < gi + gj + gk ∧ 0 < gi + gj + gk + gi ∧ 0 < gi + gj + gk + gj ∧ 0 < gi + gj + gk + gk

lemma Bad.mono {a b c a' b' c' : ℝ} (h : Bad a b c) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    Bad a' b' c' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma avoid3_iff (S : Fin 3 → Set UnitAddCircle) :
    (0 : UnitAddCircle) ∉ S 0 + S 1 + S 2 ↔ Avoid3 (S 0) (S 1) (S 2) := by
  constructor
  · intro h x hx y hy z hz hs
    exact h ⟨x + y, ⟨x, hx, y, hy, rfl⟩, z, hz, hs⟩
  · rintro h ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, hs⟩
    exact h x hx y hy z hz hs

lemma avoid3_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (S : Fin 3 → Set UnitAddCircle) :
    Avoid3 (S i) (S j) (S k) ↔ Avoid3 (S 0) (S 1) (S 2) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
    constructor <;> intro h <;>
    first | exact h.perm12 | exact h.perm23 | exact h.perm12.perm23 | exact h.perm23.perm12 | exact h.perm12.perm23.perm12

lemma sum3_perm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (g : Fin 3 → ℝ) :
    g 0 + g 1 + g 2 = g i + g j + g k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;> ring

lemma fin3_eq {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp at hij hik hjk ⊢

lemma _root_.BridgePlan.CircleTrio.exists_not_mem (T : CircleTrio) (i : Fin 3) : ∃ a, a ∉ T.O i := by
  by_contra h
  push Not at h
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i
    exacts [⟨1, 2, by decide, by decide, by decide⟩, ⟨0, 2, by decide, by decide, by decide⟩,
      ⟨0, 1, by decide, by decide, by decide⟩]
  obtain ⟨y, hy⟩ := T.nonempty j
  obtain ⟨z, hz⟩ := T.nonempty k
  have hav := (avoid3_perm hij hik hjk T.O).2 ((avoid3_iff T.O).1 T.avoid)
  exact hav (-y - z) (h _) y hy z hz (by abel)

lemma _root_.BridgePlan.CircleTrio.avoid3 (T : CircleTrio) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Avoid3 (T.O i) (T.O j) (T.O k) :=
  (avoid3_perm hij hik hjk T.O).2 ((avoid3_iff T.O).1 T.avoid)

/-- **Local optimality applied to the combined edit.** -/
theorem trio_step (T : CircleTrio) : ∃ η > 0, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ hj hk : ℝ, 0 < hj → 0 < hk → ∃ β₀ > 0, ∀ t, 0 < t → t ≤ min hj hk →
    ∀ sj sk : ℝ, 0 ≤ sj → 0 ≤ sk → sj + sk ≤ β₀ →
    (volume (shortPart (T.O i) t)).toReal
        + (sj * (bigC (T.O i) hj).ncard + sk * (bigC (T.O i) hk).ncard) < η →
    (volume (shortPart (closure (T.O j))ᶜ t)).toReal + sj * (bigC (closure (T.O j))ᶜ hj).ncard < η →
    (volume (shortPart (closure (T.O k))ᶜ t)).toReal + sk * (bigC (closure (T.O k))ᶜ hk).ncard < η →
    ¬ Bad (-(volume (shortPart (T.O i) t)).toReal
          + (sj * (bigC (T.O i) hj).ncard + sk * (bigC (T.O i) hk).ncard))
        ((volume (shortPart (closure (T.O j))ᶜ t)).toReal - sj * (bigC (closure (T.O j))ᶜ hj).ncard)
        ((volume (shortPart (closure (T.O k))ᶜ t)).toReal - sk * (bigC (closure (T.O k))ᶜ hk).ncard) := by
  obtain ⟨η, hη, hLO⟩ := T.locOpt
  refine ⟨η, hη, fun i j k hij hik hjk hj hk hhj hhk => ?_⟩
  obtain ⟨a₀, ha₀⟩ := T.exists_not_mem i
  obtain ⟨bj, hbj⟩ := T.nonempty j
  obtain ⟨bk, hbk⟩ := T.nonempty k
  obtain ⟨β₀, hβ₀, hE⟩ := combined_edit (T.isOpen i) (T.regular i) ha₀ (T.isOpen j)
    (T.nullFrontier j) hbj (T.isOpen k) (T.nullFrontier k) hbk (T.avoid3 hij hik hjk) hhj hhk
  refine ⟨β₀, hβ₀, fun t ht htle sj sk hsj hsk hsβ hdi hdj hdk hbad => ?_⟩
  obtain ⟨E₁, E₂, E₃, hm₁, hm₂, hm₃, hav, hv₁, hd₁, hv₂, hd₂, hv₃, hd₃⟩ :=
    hE t ht htle sj sk hsj hsk hsβ
  classical
  set E : Fin 3 → Set UnitAddCircle := fun l => if l = i then E₁ else if l = j then E₂ else E₃
  have hEi : E i = E₁ := by simp [E]
  have hEj : E j = E₂ := by simp [E, Ne.symm hij]
  have hEk : E k = E₃ := by simp [E, Ne.symm hik, Ne.symm hjk]
  have hcases := fin3_eq hij hik hjk
  apply hLO E
  · intro l
    rcases hcases l with rfl | rfl | rfl
    · rw [hEi]; exact hm₁
    · rw [hEj]; exact hm₂
    · rw [hEk]; exact hm₃
  · rw [avoid3_iff, ← avoid3_perm hij hik hjk, hEi, hEj, hEk]; exact hav
  · intro l
    rcases hcases l with rfl | rfl | rfl
    · rw [hEi]; exact hd₁.trans_lt hdi
    · rw [hEj]; exact hd₂.trans_lt hdj
    · rw [hEk]; exact hd₃.trans_lt hdk
  · set g : Fin 3 → ℝ := fun l => (volume (E l)).toReal - (volume (T.O l)).toReal with hgdef
    show 0 < g 0 + g 1 + g 2 ∧ ∀ l, 0 < g 0 + g 1 + g 2 + g l
    have hg := hbad.mono (a' := g i) (b' := g j) (c' := g k)
      (by simp only [g, hEi]; linarith) (by simp only [g, hEj]; linarith)
      (by simp only [g, hEk]; linarith)
    obtain ⟨h1, h2, h3, h4⟩ := hg
    rw [sum3_perm hij hik hjk g]
    refine ⟨h1, fun l => ?_⟩
    rcases hcases l with rfl | rfl | rfl
    exacts [h2, h3, h4]

end BridgePlan.FA

end

/-! ## Part `FA.StepB` -/

section

/-!
# Block `Reduce`, 5.10: local optimality gives `n ≤ 2m` and the inequality (UV) (plan Step B)

For a circle trio and distinct sides `(i, j, k)`, write `n(h)` for the number of components of
`O_i` of measure `≥ h`, `m_q(h)` for the number of gaps of `O_q` of measure `≥ h`, `U(t)`, `V_q(t)`
for the total measure of the components of `O_i` (gaps of `O_q`) shorter than `t`.

* `count_le_two`: `n(h) ≤ 2 m_j(h)` for all `h > 0`.
* `uv_ineq`: with `R_q = sup_h n(h)/m_q(h) ∈ [0, 2]`, `n(h) ≤ R_q m_q(h)` and
  `U(t) ≥ ¾ (R_j V_j(t) + R_k V_k(t))` for all small `t`.
-/

open Set MeasureTheory Topology
open scoped ENNReal

namespace BridgePlan.FA

/-- `n(h) ≤ 2 m_j(h)`. -/
theorem count_le_two (T : CircleTrio) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {h : ℝ} (hh : 0 < h) :
    (bigC (T.O i) h).ncard ≤ 2 * (bigC (closure (T.O j))ᶜ h).ncard := by
  obtain ⟨η, hη, hstep⟩ := trio_step T
  by_contra hlt
  push Not at hlt
  set n := (bigC (T.O i) h).ncard
  set m := (bigC (closure (T.O j))ᶜ h).ncard
  have hnm : (2 * m + 1 : ℝ) ≤ n := by exact_mod_cast hlt
  obtain ⟨β₀, hβ₀, hB⟩ := hstep i j k hij hik hjk h h hh hh
  set s := min β₀ (η / (4 * (n + 1)))
  have hs0 : 0 < s := lt_min hβ₀ (by positivity)
  have hsβ : s ≤ β₀ := min_le_left _ _
  have hsn1 : s * (n + 1) ≤ η / 4 := by
    have := min_le_right β₀ (η / (4 * (n + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨a₀, ha₀⟩ := T.exists_not_mem i
  obtain ⟨bj, hbj⟩ := T.nonempty j
  obtain ⟨bk, hbk⟩ := T.nonempty k
  obtain ⟨t₁, ht₁, hU⟩ := shortPart_small (T.isOpen i) ha₀ (lt_min (half_pos hs0) (half_pos hη))
  obtain ⟨t₂, ht₂, hVj⟩ := shortPart_small isClosed_closure.isOpen_compl
    (fun hh' : bj ∈ (closure (T.O j))ᶜ => hh' (subset_closure hbj)) (half_pos hη)
  obtain ⟨t₃, ht₃, hVk⟩ := shortPart_small isClosed_closure.isOpen_compl
    (fun hh' : bk ∈ (closure (T.O k))ᶜ => hh' (subset_closure hbk)) hη
  set t := min (min t₁ t₂) (min t₃ h)
  have ht : 0 < t := lt_min (lt_min ht₁ ht₂) (lt_min ht₃ hh)
  have htle : t ≤ min h h := by rw [min_self]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hU' := hU t ((min_le_left _ _).trans (min_le_left _ _))
  have hVj' := hVj t ((min_le_left _ _).trans (min_le_right _ _))
  have hVk' := hVk t ((min_le_right _ _).trans (min_le_left _ _))
  have hU1 := hU'.trans_le (min_le_left _ _)
  have hU2 := hU'.trans_le (min_le_right _ _)
  have hU0 := ENNReal.toReal_nonneg (a := volume (shortPart (T.O i) t))
  have hVj0 := ENNReal.toReal_nonneg (a := volume (shortPart (closure (T.O j))ᶜ t))
  have hVk0 := ENNReal.toReal_nonneg (a := volume (shortPart (closure (T.O k))ᶜ t))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsn : s * n ≥ 2 * (s * m) + s := by nlinarith
  have hsm : 0 ≤ s * m := mul_nonneg hs0.le hm0
  have hsnle : s * n ≤ s * (n + 1) := by nlinarith
  apply hB t ht htle s 0 hs0.le le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The ratio bound `R = sup_h n(h)/m(h)`. -/
noncomputable def ratioSup (n m : ℝ → ℕ) : ℝ := sSup {r | ∃ h > 0, r = (n h : ℝ) / m h}

lemma ratioSup_spec (n m : ℝ → ℕ) (h2 : ∀ h > 0, n h ≤ 2 * m h) :
    0 ≤ ratioSup n m ∧ (∀ h > 0, (n h : ℝ) ≤ ratioSup n m * m h) ∧
    ∃ hq > 0, ∃ w : ℝ, 0 ≤ w ∧ w * m hq ≤ 1 ∧ 3 / 4 * ratioSup n m ≤ w * n hq := by
  set S := {r | ∃ h > 0, r = (n h : ℝ) / m h}
  have hne : S.Nonempty := ⟨_, 1, one_pos, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨2, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have := h2 h hh
    rcases Nat.eq_zero_or_pos (m h) with h0 | hpos
    · rw [h0]; simp
    · rw [div_le_iff₀ (by exact_mod_cast hpos)]; exact_mod_cast this
  have hR0 : 0 ≤ ratioSup n m :=
    le_csSup_of_le hbdd ⟨1, one_pos, rfl⟩ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine ⟨hR0, fun h hh => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (m h) with h0 | hpos
    · have := h2 h hh; rw [h0] at this ⊢; simp at this ⊢; omega
    · have := le_csSup hbdd ⟨h, hh, rfl⟩
      rwa [div_le_iff₀ (by exact_mod_cast hpos)] at this
  · rcases eq_or_lt_of_le hR0 with h0 | hpos
    · exact ⟨1, one_pos, 0, le_rfl, by simp, by rw [← h0]; simp⟩
    · obtain ⟨_, ⟨h, hh, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
        (show 3 / 4 * ratioSup n m < ratioSup n m by linarith)
      have hm : (m h : ℝ) ≠ 0 := by
        intro h0; rw [h0, div_zero] at hlt; linarith
      refine ⟨h, hh, 1 / m h, by positivity, by rw [one_div_mul_cancel hm], ?_⟩
      rw [one_div_mul_eq_div]; exact hlt.le

/-- **The inequality (UV).** -/
theorem uv_ineq (T : CircleTrio) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ Rj Rk : ℝ, 0 ≤ Rj ∧ 0 ≤ Rk ∧
      (∀ h > 0, ((bigC (T.O i) h).ncard : ℝ) ≤ Rj * (bigC (closure (T.O j))ᶜ h).ncard) ∧
      (∀ h > 0, ((bigC (T.O i) h).ncard : ℝ) ≤ Rk * (bigC (closure (T.O k))ᶜ h).ncard) ∧
      ∃ t₀ > 0, ∀ t, 0 < t → t < t₀ →
        3 / 4 * (Rj * (volume (shortPart (closure (T.O j))ᶜ t)).toReal
          + Rk * (volume (shortPart (closure (T.O k))ᶜ t)).toReal) ≤
        (volume (shortPart (T.O i) t)).toReal := by
  set n : ℝ → ℕ := fun h => (bigC (T.O i) h).ncard
  set mj : ℝ → ℕ := fun h => (bigC (closure (T.O j))ᶜ h).ncard
  set mk : ℝ → ℕ := fun h => (bigC (closure (T.O k))ᶜ h).ncard
  obtain ⟨hRj0, hRj, hj, hhj, wj, hwj0, hwjm, hwjn⟩ :=
    ratioSup_spec n mj (fun h hh => count_le_two T hij hik hjk hh)
  obtain ⟨hRk0, hRk, hk, hhk, wk, hwk0, hwkm, hwkn⟩ :=
    ratioSup_spec n mk (fun h hh => count_le_two T hik hij hjk.symm hh)
  set Rj := ratioSup n mj
  set Rk := ratioSup n mk
  refine ⟨Rj, Rk, hRj0, hRk0, hRj, hRk, ?_⟩
  obtain ⟨η, hη, hstep⟩ := trio_step T
  obtain ⟨β₀, hβ₀, hB⟩ := hstep i j k hij hik hjk hj hk hhj hhk
  set Nj : ℝ := (n hj : ℝ)
  set Nk : ℝ := (n hk : ℝ)
  have hNj : 0 ≤ Nj := Nat.cast_nonneg _
  have hNk : 0 ≤ Nk := Nat.cast_nonneg _
  set K : ℝ := 1 + wj + wk + wj * Nj + wk * Nk
  have hK : 1 ≤ K := by have := mul_nonneg hwj0 hNj; have := mul_nonneg hwk0 hNk; linarith
  set ε := min (η / 2) β₀ / K
  have hε : 0 < ε := div_pos (lt_min (half_pos hη) hβ₀) (by linarith)
  have hKε : K * ε = min (η / 2) β₀ := by
    simp only [ε]; field_simp
  obtain ⟨a₀, ha₀⟩ := T.exists_not_mem i
  obtain ⟨bj, hbj⟩ := T.nonempty j
  obtain ⟨bk, hbk⟩ := T.nonempty k
  obtain ⟨t₁, ht₁, hU⟩ := shortPart_small (T.isOpen i) ha₀ (half_pos hη)
  obtain ⟨t₂, ht₂, hVj⟩ := shortPart_small isClosed_closure.isOpen_compl
    (fun hh' : bj ∈ (closure (T.O j))ᶜ => hh' (subset_closure hbj)) hε
  obtain ⟨t₃, ht₃, hVk⟩ := shortPart_small isClosed_closure.isOpen_compl
    (fun hh' : bk ∈ (closure (T.O k))ᶜ => hh' (subset_closure hbk)) hε
  refine ⟨min (min t₁ t₂) (min t₃ (min hj hk)), lt_min (lt_min ht₁ ht₂) (lt_min ht₃ (lt_min hhj hhk)),
    fun t ht htt₀ => ?_⟩
  have hU' := hU t (htt₀.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hVj' := hVj t (htt₀.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hVk' := hVk t (htt₀.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htle : t ≤ min hj hk := htt₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  set U := (volume (shortPart (T.O i) t)).toReal
  set Vj := (volume (shortPart (closure (T.O j))ᶜ t)).toReal
  set Vk := (volume (shortPart (closure (T.O k))ᶜ t)).toReal
  have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
  have hVj0 : 0 ≤ Vj := ENNReal.toReal_nonneg
  have hVk0 : 0 ≤ Vk := ENNReal.toReal_nonneg
  have hmin1 := min_le_left (η / 2) β₀
  have hmin2 := min_le_right (η / 2) β₀
  -- the budgets
  have hsj0 : 0 ≤ wj * Vj := mul_nonneg hwj0 hVj0
  have hsk0 : 0 ≤ wk * Vk := mul_nonneg hwk0 hVk0
  set Mj : ℝ := ((bigC (closure (T.O j))ᶜ hj).ncard : ℝ)
  set Mk : ℝ := ((bigC (closure (T.O k))ᶜ hk).ncard : ℝ)
  have hwjm' : wj * Mj ≤ 1 := hwjm
  have hwkm' : wk * Mk ≤ 1 := hwkm
  have hwjn' : 3 / 4 * Rj ≤ wj * Nj := hwjn
  have hwkn' : 3 / 4 * Rk ≤ wk * Nk := hwkn
  -- smallness: every product is at most its coefficient times `ε`
  have e1 : wj * Vj ≤ wj * ε := mul_le_mul_of_nonneg_left hVj'.le hwj0
  have e2 : wk * Vk ≤ wk * ε := mul_le_mul_of_nonneg_left hVk'.le hwk0
  have e3 : wj * Vj * Nj ≤ wj * Nj * ε := by
    rw [show wj * Vj * Nj = (wj * Nj) * Vj by ring]
    exact mul_le_mul_of_nonneg_left hVj'.le (mul_nonneg hwj0 hNj)
  have e4 : wk * Vk * Nk ≤ wk * Nk * ε := by
    rw [show wk * Vk * Nk = (wk * Nk) * Vk by ring]
    exact mul_le_mul_of_nonneg_left hVk'.le (mul_nonneg hwk0 hNk)
  have hKexp : K * ε = ε + wj * ε + wk * ε + wj * Nj * ε + wk * Nk * ε := by simp only [K]; ring
  have p1 : 0 ≤ wj * ε := mul_nonneg hwj0 hε.le
  have p2 : 0 ≤ wk * ε := mul_nonneg hwk0 hε.le
  have p3 : 0 ≤ wj * Nj * ε := mul_nonneg (mul_nonneg hwj0 hNj) hε.le
  have p4 : 0 ≤ wk * Nk * ε := mul_nonneg (mul_nonneg hwk0 hNk) hε.le
  have hsβ : wj * Vj + wk * Vk ≤ β₀ := by linarith
  have hdi : U + (wj * Vj * Nj + wk * Vk * Nk) < η := by linarith
  have hmj : wj * Vj * Mj ≤ Vj := by
    rw [show wj * Vj * Mj = Vj * (wj * Mj) by ring]
    exact mul_le_of_le_one_right hVj0 hwjm'
  have hmk : wk * Vk * Mk ≤ Vk := by
    rw [show wk * Vk * Mk = Vk * (wk * Mk) by ring]
    exact mul_le_of_le_one_right hVk0 hwkm'
  have hdj : Vj + wj * Vj * Mj < η := by linarith
  have hdk : Vk + wk * Vk * Mk < η := by linarith
  have hnot := hB t ht htle (wj * Vj) (wk * Vk) hsj0 hsk0 hsβ hdi hdj hdk
  by_contra hlt
  push Not at hlt
  apply hnot
  have g1 : wj * Vj * Nj ≥ 3 / 4 * Rj * Vj := by
    rw [show wj * Vj * Nj = Vj * (wj * Nj) by ring, show 3 / 4 * Rj * Vj = Vj * (3 / 4 * Rj) by ring]
    exact mul_le_mul_of_nonneg_left hwjn' hVj0
  have g2 : wk * Vk * Nk ≥ 3 / 4 * Rk * Vk := by
    rw [show wk * Vk * Nk = Vk * (wk * Nk) by ring, show 3 / 4 * Rk * Vk = Vk * (3 / 4 * Rk) by ring]
    exact mul_le_mul_of_nonneg_left hwkn' hVk0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end BridgePlan.FA

end

/-! ## Part `FA.FiniteArcs` -/

section

/-!
# Block `Reduce`, item 5.10 on the circle: **FINITEARCS**

`finiteArcsThm : FiniteArcsThm`: the closure of each set of a circle trio is a finite union of
pairwise disjoint nondegenerate closed arcs (paper w5-circle.tex, Prop. `prop:finitearcs`).

Proof: the inequality (UV) (`uv_ineq`) and `n ≤ R m` feed the integration step `cnt_bounded`,
which bounds the numbers of components of measure `≥ h` independently of `h`; hence finitely many
components (`comps_finite_of_cnt_bounded`) and finitely many arcs (`isArcUnion_of_finite`).
-/

open Set MeasureTheory Topology
open scoped ENNReal

namespace BridgePlan.FA

lemma ennreal_uv {a b c d u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : 3 / 4 * (a * b + c * d) ≤ u) :
    (3 / 4 : ℝ≥0∞) * (ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal c * ENNReal.ofReal d) ≤
      ENNReal.ofReal u := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add (mul_nonneg ha hb) (mul_nonneg hc hd),
    show (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h

lemma ennreal_cnt {n m : ℕ} {R : ℝ} (h : (n : ℝ) ≤ R * m) :
    (n : ℝ≥0∞) ≤ ENNReal.ofReal R * (m : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast m]
  rcases le_or_gt 0 R with hR | hR
  · rw [← ENNReal.ofReal_mul hR]; exact ENNReal.ofReal_le_ofReal h
  · have : (n : ℝ) ≤ 0 := h.trans (mul_nonpos_of_nonpos_of_nonneg hR.le (Nat.cast_nonneg m))
    rw [ENNReal.ofReal_of_nonpos this]; exact zero_le

/-- **FINITEARCS** (5.10 on the circle). -/
theorem finiteArcsThm : FiniteArcsThm := by
  intro T i
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i
    exacts [⟨1, 2, by decide, by decide, by decide⟩, ⟨0, 2, by decide, by decide, by decide⟩,
      ⟨0, 1, by decide, by decide, by decide⟩]
  obtain ⟨a₀, ha₀⟩ := T.exists_not_mem i
  obtain ⟨bj, hbj⟩ := T.nonempty j
  obtain ⟨bk, hbk⟩ := T.nonempty k
  have hO := T.isOpen i
  have hGj : IsOpen (closure (T.O j))ᶜ := isClosed_closure.isOpen_compl
  have hGk : IsOpen (closure (T.O k))ᶜ := isClosed_closure.isOpen_compl
  have hbjG : bj ∉ (closure (T.O j))ᶜ := fun hh => hh (subset_closure hbj)
  have hbkG : bk ∉ (closure (T.O k))ᶜ := fun hh => hh (subset_closure hbk)
  have := (comps_countable hO ha₀).to_subtype
  have := (comps_countable hGj hbjG).to_subtype
  have := (comps_countable hGk hbkG).to_subtype
  obtain ⟨Rj, Rk, hRj0, hRk0, hcj, hck, t₀, ht₀, hUV⟩ := uv_ineq T hij hik hjk
  obtain ⟨M, hM, hb⟩ := cnt_bounded (cl (T.O i)) (cl (closure (T.O j))ᶜ) (cl (closure (T.O k))ᶜ)
    (cl_pos hO ha₀) (cl_pos hGj hbjG) (cl_pos hGk hbkG)
    (tsum_comps_ne_top hO ha₀) (tsum_comps_ne_top hGj hbjG) (tsum_comps_ne_top hGk hbkG)
    (ENNReal.ofReal Rj) (ENNReal.ofReal Rk) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (fun h hh => by
      rw [cnt_comps hO ha₀ hh, cnt_comps hGj hbjG hh]; exact ennreal_cnt (hcj h hh))
    (fun h hh => by
      rw [cnt_comps hO ha₀ hh, cnt_comps hGk hbkG hh]; exact ennreal_cnt (hck h hh))
    ht₀
    (fun t ht => by
      rw [Us_comps hO ha₀ ht.1, Us_comps hGj hbjG ht.1, Us_comps hGk hbkG ht.1,
        ← ENNReal.ofReal_toReal (measure_ne_top volume (shortPart (T.O i) t)),
        ← ENNReal.ofReal_toReal (measure_ne_top volume (shortPart (closure (T.O j))ᶜ t)),
        ← ENNReal.ofReal_toReal (measure_ne_top volume (shortPart (closure (T.O k))ᶜ t))]
      exact ennreal_uv hRj0 ENNReal.toReal_nonneg hRk0 ENNReal.toReal_nonneg (hUV t ht.1 ht.2))
  exact isArcUnion_of_finite hO ha₀ (T.regular i) (comps_finite_of_cnt_bounded hO ha₀ hM hb)

end BridgePlan.FA

namespace BridgePlan

/-- **The §5 output from two named inputs**: 5.1 (`no_grid_windows`) and the conclusion of
5.7–5.8 (`limit_is_circle`). 5.10 is proved (`FA.finiteArcsThm`). -/
theorem circleModel_exists_of₂ {F : FailSeq} (hG : GoodLimit F) (hW : NoCoreWindows hG)
    (h51 : NoCoreWindows hG → NoGridWindows hG)
    (hcirc : ∃ χ : ContinuousAddMonoidHom Amb UnitAddCircle, BijOn χ hG.L.G univ) :
    ∃ M : CircleModel F, M.toGoodLimit = hG :=
  circleModel_exists_of'' hG hW h51 hcirc FA.finiteArcsThm

end BridgePlan

end
