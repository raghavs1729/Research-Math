import P.Bridge.Contact.Weights2
import P.Bridge.Contact.RatMap
import Mathlib.Topology.Maps.Proper.Basic

-- ===== formerly `Contact/StrictSetup.lean` =====
/-!
# 6.4, setup: colors, cells and the cell weighting (paper w5-contact.tex, Prop. strict)

Above four, from the contact measure of 6.3: the colors (components of `A₀ + A₁`) are the negated
closed gaps of `A₂`; each cell `I + J` (a row of `A₀` plus a column of `A₁`) lies in one color; a
contact is determined by its row and column; the cell weights have row sums `w₀`, column sums `w₁`
and color sums `1`. In the equality case `w₀ + w₁ = 3` every cell of positive weight fills its
color (Step 1 of Lemma classify). Everything is collected in the structure `Cells`, the input of
the classification.
-/

open Set MeasureTheory Filter Topology Finset
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

/-- the combinatorial data of the equality case: rows, columns, colors and cell weights -/
structure Cells (N : ℝ) where
  m : ℕ
  n : ℕ
  l : ℕ
  sr : ℕ → ℝ
  er : ℕ → ℝ
  hr : Sorted N m sr er
  sc : ℕ → ℝ
  ec : ℕ → ℝ
  hc : Sorted N n sc ec
  z : Fin l → ℝ
  g : Fin l → ℝ
  gpos : ∀ q, 0 < g q
  glt : ∀ q, g q < N
  gdis : Pairwise fun q q' => Disjoint (arc N (z q) (g q)) (arc N (z q') (g q'))
  sumEq : sunion N m sr er + sunion N n sc ec = ⋃ q, arc N (z q) (g q)
  col : Fin m → Fin n → Fin l
  cellSub : ∀ (r : Fin m) (c : Fin n), arc N (sr r + sc c) ((er r - sr r) + (ec c - sc c)) ⊆ arc N (z (col r c)) (g (col r c))
  W : Fin m → Fin n → ℝ
  W_nonneg : ∀ r c, 0 ≤ W r c
  P : ℝ
  Q : ℝ
  rowSum : ∀ r, ∑ c, W r c = P
  colSum : ∀ c, ∑ r, W r c = Q
  colorSum : ∀ q, ∑ r, ∑ c, (if col r c = q then W r c else 0) = 1
  PQ : P + Q = 3
  oneQ : 1 ≤ Q
  oneP : 1 ≤ P
  fill : ∀ (r : Fin m) (c : Fin n), 0 < W r c → g (col r c) = (er r - sr r) + (ec c - sc c)
  lenr : ∑ r : Fin m, (er r - sr r) = 1
  lenc : ∑ c : Fin n, (ec c - sc c) = 1

variable {F : FailSeq}

/-- an arc inside an arc of the same length (less than `N`) is that arc -/
lemma arc_eq_of_subset {N : ℝ} [Fact (0 < N)] {a b ℓ : ℝ} (h0 : 0 ≤ ℓ) (hN : ℓ < N)
    (h : arc N a ℓ ⊆ arc N b ℓ) : arc N a ℓ = arc N b ℓ := by
  obtain ⟨y, hy, hya⟩ := h (mem_arc_self a ℓ h0)
  have hNpos : (0 : ℝ) < N := Fact.out
  suffices hyb : y = b by rw [arc_eq_of_coe_eq (show ((a : ℝ) : AddCircle N) = b by rw [← hya, hyb])]
  by_contra hne
  have hyb : b < y := lt_of_le_of_ne hy.1 (Ne.symm hne)
  set ε := min (y - b) ((N - ℓ) / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ y - b := min_le_left _ _
  have hε2 : ε ≤ (N - ℓ) / 2 := min_le_right _ _
  set t := b + ℓ + ε - y
  have hw : ((b + ℓ + ε : ℝ) : AddCircle N) ∈ arc N a ℓ := by
    refine ⟨a + t, ⟨by simp only [t]; linarith [hy.2], by simp only [t]; linarith⟩, ?_⟩
    rw [AddCircle.coe_add, ← hya, ← AddCircle.coe_add]
    congr 1; simp only [t]; ring
  obtain ⟨z, hz, hzw⟩ := h hw
  have := eq_of_coe_eq hNpos hzw (by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2])
  linarith [hz.2]

lemma sum_ite_fiber {T : Type*} [Fintype T] {m n : ℕ} (f : T → ℝ) (p0 : T → Fin m) (p1 : T → Fin n)
    (r : Fin m) : ∑ c, ∑ t ∈ univ.filter (fun t => p0 t = r ∧ p1 t = c), f t =
      ∑ t ∈ univ.filter (fun t => p0 t = r), f t := by
  rw [← Finset.sum_fiberwise (univ.filter (fun t => p0 t = r)) p1 f]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]

lemma sum_ite_fiber' {T : Type*} [Fintype T] {m n : ℕ} (f : T → ℝ) (p0 : T → Fin m) (p1 : T → Fin n)
    (c : Fin n) : ∑ r, ∑ t ∈ univ.filter (fun t => p0 t = r ∧ p1 t = c), f t =
      ∑ t ∈ univ.filter (fun t => p1 t = c), f t := by
  rw [← Finset.sum_fiberwise (univ.filter (fun t => p1 t = c)) p0 f]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.filter_filter]
  congr 1; ext t; simp [and_comm]

lemma sum_ite_all {T : Type*} [Fintype T] {m n : ℕ} (f : T → ℝ) (p0 : T → Fin m) (p1 : T → Fin n)
    (G : Fin m → Fin n → ℝ) :
    ∑ r, ∑ c, G r c * ∑ t ∈ univ.filter (fun t => p0 t = r ∧ p1 t = c), f t =
      ∑ t, G (p0 t) (p1 t) * f t := by
  calc ∑ r, ∑ c, G r c * ∑ t ∈ univ.filter (fun t => p0 t = r ∧ p1 t = c), f t
      = ∑ r, ∑ c, ∑ t ∈ univ.filter (fun t => p0 t = r ∧ p1 t = c), G (p0 t) (p1 t) * f t := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ht).2
        rw [h1, h2]
    _ = ∑ r, ∑ t ∈ univ.filter (fun t => p0 t = r), G (p0 t) (p1 t) * f t :=
        Finset.sum_congr rfl fun r _ => sum_ite_fiber _ p0 p1 r
    _ = ∑ t, G (p0 t) (p1 t) * f t := Finset.sum_fiberwise univ p0 _

/-- **The equality case gives `Cells`.** If the ratio is not strict above four, the rows (arcs of
`A₀`), columns (arcs of `A₁`), colors (components of `A₀ + A₁`) and contact weights form `Cells`. -/
theorem exists_cells (M : CircleModel F) (hα : M.α < 1 / 4)
    (heq : ¬ ((sumCount M : ℝ) / M.cnt 0 + (sumCount M : ℝ) / M.cnt 1 < 3)) :
    ∃ Cs : Cells M.N, Cs.m = M.cnt 0 ∧ Cs.n = M.cnt 1 ∧
      sunion M.N Cs.m Cs.sr Cs.er = M.A 0 ∧ sunion M.N Cs.n Cs.sc Cs.ec = M.A 1 ∧
      Cs.P = (sumCount M : ℝ) / M.cnt 0 ∧ Cs.Q = (sumCount M : ℝ) / M.cnt 1 := by
  have : Fact (0 < M.N) := ⟨M.Npos⟩
  have hN4 := N_gt_four M hα
  obtain ⟨s, e, hs, hA, lam, θ, hlam, hθ, hsum, hC, hmarg⟩ := exists_contact_weights M
  have hθ2 : θ 2 = 0 := hC 2 (by
    rintro (h | h)
    · exact h rfl
    · rw [h] at hα; norm_num at hα)
  have hm := total_mass _ lam θ hmarg
  have hc0 : (0 : ℝ) < M.cnt 0 := by exact_mod_cast cnt_pos M 0
  have hc1 : (0 : ℝ) < M.cnt 1 := by exact_mod_cast cnt_pos M 1
  have hr0 : (sumCount M : ℝ) / M.cnt 0 = 1 + θ 0 := by
    rw [sumCount_eq, div_eq_iff hc0.ne']
    have h1 := hm 0; have h2 := hm 2; rw [hθ2] at h2; linarith
  have hr1 : (sumCount M : ℝ) / M.cnt 1 = 1 + θ 1 := by
    rw [sumCount_eq, div_eq_iff hc1.ne']
    have h1 := hm 1; have h2 := hm 2; rw [hθ2] at h2; linarith
  have hθ01 : θ 0 + θ 1 = 1 := by
    rw [hr0, hr1, not_lt] at heq; linarith
  -- colors
  set l := M.cnt 2
  let z : Fin l → ℝ := fun q => -(snext M.N l (s 2) q)
  let g : Fin l → ℝ := fun q => snext M.N l (s 2) q - e 2 q
  have hcolor : M.A 0 + M.A 1 = ⋃ q, arc M.N (z q) (g q) := by
    rw [M.sumEq 0 1 2 (by decide) (by decide) (by decide), hA 2, (hs 2).interior_sunion,
      ← Set.compl_neg, (hs 2).compl_sounion, Set.iUnion_neg]
    refine iUnion_congr fun q => ?_
    rw [neg_arc]; congr 1; simp only [z]; ring
  have hgpos : ∀ q, 0 < g q := fun q => by simp only [g]; linarith [(hs 2).e_lt_snext q.2]
  have hglt : ∀ q, g q < M.N := fun q => by
    simp only [g]; linarith [(hs 2).snext_le q.2, (hs 2).lt_se q q.2, (hs 2).s0_le q.2]
  have hgdis : Pairwise fun q q' : Fin l => Disjoint (arc M.N (z q) (g q)) (arc M.N (z q') (g q')) := by
    intro q q' hqq
    have h1 := (hs 2).gaps_sorted.disjoint_arcs hqq
    have e1 : ∀ q : Fin l, arc M.N (z q) (g q) = -(arc M.N (e 2 q) (snext M.N l (s 2) q - e 2 q)) :=
      fun q => by rw [neg_arc]; congr 1; simp only [z]; ring
    rw [e1, e1, ← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
    exact (Set.disjoint_image_iff neg_injective).2 h1
  -- cells
  have hcell : ∀ (r : Fin (M.cnt 0)) (c : Fin (M.cnt 1)),
      arc M.N (s 0 r + s 1 c) ((e 0 r - s 0 r) + (e 1 c - s 1 c)) ⊆ ⋃ q, arc M.N (z q) (g q) := by
    intro r c
    rw [← hcolor, ← arc_add_arc (by linarith [(hs 0).lt_se r r.2]) (by linarith [(hs 1).lt_se c c.2])]
    apply Set.add_subset_add
    · rw [hA 0]; exact subset_iUnion (fun k : Fin (M.cnt 0) => arc M.N (s 0 k) (e 0 k - s 0 k)) r
    · rw [hA 1]; exact subset_iUnion (fun k : Fin (M.cnt 1) => arc M.N (s 1 k) (e 1 k - s 1 k)) c
  have hcol : ∀ (r : Fin (M.cnt 0)) (c : Fin (M.cnt 1)), ∃ q,
      arc M.N (s 0 r + s 1 c) ((e 0 r - s 0 r) + (e 1 c - s 1 c)) ⊆ arc M.N (z q) (g q) :=
    fun r c => subset_one_of_preconnected (isPreconnected_arc _ _)
      ⟨_, mem_arc_self _ _ (by linarith [(hs 0).lt_se r r.2, (hs 1).lt_se c c.2])⟩
      _ (fun q => isClosed_arc _ _) hgdis (hcell r c)
  choose col hcolsub using hcol
  -- contacts are determined by their row and column
  have hcontact : ∀ t : RContact (N := M.N) M.cnt e, col (t.1 0) (t.1 1) = t.1 2 := by
    intro t
    by_contra hne
    have ht : ((e 0 (t.1 0) + e 1 (t.1 1) + e 2 (t.1 2) : ℝ) : AddCircle M.N) = 0 := by
      have := t.2; simpa only [Fin.sum_univ_three] using this
    have h3 : ((e 0 (t.1 0) + e 1 (t.1 1) : ℝ) : AddCircle M.N) =
        ((-(e 2 (t.1 2)) : ℝ) : AddCircle M.N) := by
      rw [AddCircle.coe_neg, eq_neg_iff_add_eq_zero, ← AddCircle.coe_add]; exact ht
    have hin1 : ((e 0 (t.1 0) + e 1 (t.1 1) : ℝ) : AddCircle M.N) ∈
        arc M.N (z (col (t.1 0) (t.1 1))) (g (col (t.1 0) (t.1 1))) :=
      hcolsub (t.1 0) (t.1 1) ⟨e 0 (t.1 0) + e 1 (t.1 1),
        ⟨by linarith [(hs 0).lt_se _ (t.1 0).2, (hs 1).lt_se _ (t.1 1).2], by linarith⟩, rfl⟩
    have hin2 : ((e 0 (t.1 0) + e 1 (t.1 1) : ℝ) : AddCircle M.N) ∈
        arc M.N (z (t.1 2)) (g (t.1 2)) := by
      refine ⟨z (t.1 2) + g (t.1 2), ⟨by linarith [hgpos (t.1 2)], le_rfl⟩, ?_⟩
      rw [h3]; congr 1; simp only [z, g]; ring
    exact Set.disjoint_left.1 (hgdis hne) hin1 hin2
  -- the cell weights
  let W : Fin (M.cnt 0) → Fin (M.cnt 1) → ℝ := fun r c =>
    ∑ t ∈ univ.filter (fun t : RContact (N := M.N) M.cnt e => t.1 0 = r ∧ t.1 1 = c), lam t
  have hW0 : ∀ (r : Fin (M.cnt 0)) (c : Fin (M.cnt 1)), 0 ≤ W r c := fun r c => Finset.sum_nonneg fun t _ => hlam t
  have hrow : ∀ r : Fin (M.cnt 0), ∑ c : Fin (M.cnt 1), W r c = 1 + θ 0 := fun r => by
    simp only [W]; rw [sum_ite_fiber lam (fun t => t.1 0) (fun t => t.1 1) r]; exact hmarg 0 r
  have hcolm : ∀ c : Fin (M.cnt 1), ∑ r : Fin (M.cnt 0), W r c = 1 + θ 1 := fun c => by
    simp only [W]; rw [sum_ite_fiber' lam (fun t => t.1 0) (fun t => t.1 1) c]; exact hmarg 1 c
  have hall : ∀ G : Fin (M.cnt 0) → Fin (M.cnt 1) → ℝ,
      ∑ r, ∑ c, G r c * W r c = ∑ t, G (t.1 0) (t.1 1) * lam t :=
    fun G => sum_ite_all lam (fun t => t.1 0) (fun t => t.1 1) G
  have hcolorSum : ∀ q : Fin l, ∑ r : Fin (M.cnt 0), ∑ c : Fin (M.cnt 1), (if col r c = q then W r c else 0) = 1 := by
    intro q
    have h := hall (fun r c => if col r c = q then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h]
    simp_rw [hcontact]
    rw [← Finset.sum_filter, hmarg 2 q, hθ2, add_zero]
  -- lengths
  have hl0 : ∑ k : Fin (M.cnt 0), (e 0 k - s 0 k) = 1 := by
    have hv := M.vol.1
    rw [hA 0, (hs 0).volume_sunion, ENNReal.ofReal_eq_one] at hv; exact hv
  have hl1 : ∑ k : Fin (M.cnt 1), (e 1 k - s 1 k) = 1 := by
    have hv := M.vol.2.1
    rw [hA 1, (hs 1).volume_sunion, ENNReal.ofReal_eq_one] at hv; exact hv
  have hl2 : ∑ k : Fin (M.cnt 2), (e 2 k - s 2 k) = M.N - 3 := by
    have hv := M.vol.2.2
    rw [hA 2, (hs 2).volume_sunion] at hv
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun k _ => by
      linarith [(hs 2).lt_se k k.2]) (by linarith)).1 hv
  have hg3 : ∑ q, g q = 3 := by
    show ∑ q : Fin l, (snext M.N l (s 2) q - e 2 q) = 3
    rw [(hs 2).sum_gaps, hl2]; ring
  have hrle : ∀ r : Fin (M.cnt 0), e 0 r - s 0 r ≤ 1 := fun r => by
    have := Finset.single_le_sum (f := fun k : Fin (M.cnt 0) => e 0 k - s 0 k)
      (fun k _ => by linarith [(hs 0).lt_se k k.2]) (Finset.mem_univ r)
    linarith
  have hcle : ∀ c : Fin (M.cnt 1), e 1 c - s 1 c ≤ 1 := fun c => by
    have := Finset.single_le_sum (f := fun k : Fin (M.cnt 1) => e 1 k - s 1 k)
      (fun k _ => by linarith [(hs 1).lt_se k k.2]) (Finset.mem_univ c)
    linarith
  have hslack : ∀ (r : Fin (M.cnt 0)) (c : Fin (M.cnt 1)), (e 0 r - s 0 r) + (e 1 c - s 1 c) ≤ g (col r c) := by
    intro r c
    have hv := measure_mono (μ := (volume : Measure (AddCircle M.N))) (hcolsub r c)
    rw [CirclePlan.volume_arc _ _ (by linarith [(hs 0).lt_se r r.2, (hs 1).lt_se c c.2])
      (by linarith [hrle r, hcle c]), CirclePlan.volume_arc _ _ (hgpos _).le (hglt _),
      ENNReal.ofReal_le_ofReal_iff (hgpos _).le] at hv
    exact hv
  -- Step 1
  have hS : ∑ r : Fin (M.cnt 0), ∑ c : Fin (M.cnt 1), W r c * (g (col r c) - (e 0 r - s 0 r) - (e 1 c - s 1 c)) = 0 := by
    have e1 : ∑ r : Fin (M.cnt 0), ∑ c : Fin (M.cnt 1), W r c * (g (col r c) - (e 0 r - s 0 r) - (e 1 c - s 1 c)) =
        ∑ r : Fin (M.cnt 0), ∑ c : Fin (M.cnt 1), g (col r c) * W r c -
          ∑ r : Fin (M.cnt 0), (e 0 r - s 0 r) * ∑ c : Fin (M.cnt 1), W r c -
          ∑ c : Fin (M.cnt 1), (e 1 c - s 1 c) * ∑ r : Fin (M.cnt 0), W r c := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [show (∑ c : Fin (M.cnt 1), ∑ r : Fin (M.cnt 0), (e 1 c - s 1 c) * W r c) =
          ∑ r : Fin (M.cnt 0), ∑ c : Fin (M.cnt 1), (e 1 c - s 1 c) * W r c from
        Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    have e2 : ∑ r : Fin (M.cnt 0), ∑ c : Fin (M.cnt 1), g (col r c) * W r c = 3 := by
      rw [hall (fun r c => g (col r c))]
      simp_rw [hcontact]
      rw [← Finset.sum_fiberwise univ (fun t : RContact (N := M.N) M.cnt e => t.1 2)]
      rw [← hg3]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.1 ht).2]),
        ← Finset.mul_sum, hmarg 2 q, hθ2, add_zero, mul_one]
    rw [e1, e2]
    simp only [hrow, hcolm, ← Finset.sum_mul, hl0, hl1]
    linarith
  have hfill : ∀ (r : Fin (M.cnt 0)) (c : Fin (M.cnt 1)), 0 < W r c → g (col r c) = (e 0 r - s 0 r) + (e 1 c - s 1 c) := by
    intro r c hpos
    have hnn : ∀ (r : Fin (M.cnt 0)) (c : Fin (M.cnt 1)), 0 ≤ W r c * (g (col r c) - (e 0 r - s 0 r) - (e 1 c - s 1 c)) :=
      fun r c => mul_nonneg (hW0 r c) (by linarith [hslack r c])
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Finset.sum_nonneg fun c _ => hnn r c).1 hS r (Finset.mem_univ r)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hnn r c).1 h1 c (Finset.mem_univ c)
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  let Cs : Cells M.N :=
    { m := M.cnt 0
      n := M.cnt 1
      l := l
      sr := s 0
      er := e 0
      hr := hs 0
      sc := s 1
      ec := e 1
      hc := hs 1
      z := z
      g := g
      gpos := hgpos
      glt := hglt
      gdis := hgdis
      sumEq := by rw [← hA 0, ← hA 1]; exact hcolor
      col := col
      cellSub := hcolsub
      W := W
      W_nonneg := hW0
      P := 1 + θ 0
      Q := 1 + θ 1
      rowSum := hrow
      colSum := hcolm
      colorSum := hcolorSum
      PQ := by linarith
      oneQ := by linarith [hθ 1]
      oneP := by linarith [hθ 0]
      fill := hfill
      lenr := hl0
      lenc := hl1 }
  exact ⟨Cs, rfl, rfl, (hA 0).symm, (hA 1).symm, hr0.symm, hr1.symm⟩

end BridgePlan.Contact

-- ===== formerly `Contact/RatTop.lean` =====
/-!
# Closed sets defined by moving arcs

Tools for the openness arguments of 9.1. An arc of length `ℓ ≥ 0` is the image of `[0, 1]` under
`u ↦ c + u ℓ`. If the parameters move continuously, membership in a finite union of such arcs is a
closed condition (projection along the compact factor `[0, 1]`), and so are containment of one
moving union in another, existence of a translate, and containment in an arc of length two.
-/

open Set Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-- the unit interval as a compact space -/
abbrev UI := Icc (0 : ℝ) 1

lemma mem_arc_iff_unit {c ℓ : ℝ} (hℓ : 0 ≤ ℓ) (x : AddCircle N) :
    x ∈ arc N c ℓ ↔ ∃ u : UI, x = ((c + (u : ℝ) * ℓ : ℝ) : AddCircle N) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hℓ.lt_or_eq with hpos | h0
    · refine ⟨⟨(y - c) / ℓ, div_nonneg (by linarith [hy.1]) hpos.le,
        (div_le_one hpos).2 (by linarith [hy.2])⟩, ?_⟩
      congr 1; field_simp; ring
    · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      congr 1; simp only [← h0, add_zero] at hy ⊢; linarith [hy.1, hy.2]
  · rintro ⟨u, rfl⟩
    exact ⟨c + u * ℓ, ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩, rfl⟩

/-- projection along a compact factor of a closed set is closed -/
lemma isClosed_exists_of_compact {P K : Type*} [TopologicalSpace P] [TopologicalSpace K]
    [CompactSpace K] {S : Set (P × K)} (hS : IsClosed S) : IsClosed {p : P | ∃ k, (p, k) ∈ S} := by
  have := isClosedMap_fst_of_compactSpace (X := P) (Y := K) S hS
  convert this using 1
  ext p; simp

variable {P : Type*} [TopologicalSpace P]

/-- membership in a moving arc is closed -/
lemma isClosed_mem_arc (c ℓ : P → ℝ) (hc : Continuous c) (hℓ : Continuous ℓ) (hℓ0 : ∀ p, 0 ≤ ℓ p) :
    IsClosed {q : P × AddCircle N | q.2 ∈ arc N (c q.1) (ℓ q.1)} := by
  have hset : {q : P × AddCircle N | q.2 ∈ arc N (c q.1) (ℓ q.1)} =
      {q | ∃ u : UI, (q, u) ∈ {z : (P × AddCircle N) × UI |
        z.1.2 = ((c z.1.1 + (z.2 : ℝ) * ℓ z.1.1 : ℝ) : AddCircle N)}} := by
    ext q
    exact mem_arc_iff_unit (hℓ0 q.1) q.2
  rw [hset]
  apply isClosed_exists_of_compact
  apply isClosed_eq continuous_fst.snd
  apply (AddCircle.continuous_mk' N).comp
  exact (hc.comp continuous_fst.fst).add
    ((continuous_subtype_val.comp continuous_snd).mul (hℓ.comp continuous_fst.fst))

/-- membership in a moving finite union of arcs is closed -/
lemma isClosed_mem_arcs {m : ℕ} (c ℓ : P → Fin m → ℝ) (hc : Continuous c) (hℓ : Continuous ℓ)
    (hℓ0 : ∀ p i, 0 ≤ ℓ p i) :
    IsClosed {q : P × AddCircle N | q.2 ∈ ⋃ i, arc N (c q.1 i) (ℓ q.1 i)} := by
  have : {q : P × AddCircle N | q.2 ∈ ⋃ i, arc N (c q.1 i) (ℓ q.1 i)} =
      ⋃ i, {q : P × AddCircle N | q.2 ∈ arc N (c q.1 i) (ℓ q.1 i)} := by
    ext q; simp
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_mem_arc _ _ ((continuous_apply i).comp hc)
    ((continuous_apply i).comp hℓ) (fun p => hℓ0 p i)

/-- `g(p) +ᵥ` (a moving union) inside another moving union is closed in `p` -/
lemma isClosed_vadd_subset {m n : ℕ} (c ℓ : P → Fin m → ℝ) (c' ℓ' : P → Fin n → ℝ) (t : P → AddCircle N)
    (hc : Continuous c) (hℓ : Continuous ℓ) (hc' : Continuous c') (hℓ' : Continuous ℓ')
    (ht : Continuous t) (hℓ0 : ∀ p i, 0 ≤ ℓ p i) (hℓ0' : ∀ p i, 0 ≤ ℓ' p i) :
    IsClosed {p : P | t p +ᵥ (⋃ i, arc N (c p i) (ℓ p i)) ⊆ ⋃ i, arc N (c' p i) (ℓ' p i)} := by
  have hset : {p : P | t p +ᵥ (⋃ i, arc N (c p i) (ℓ p i)) ⊆ ⋃ i, arc N (c' p i) (ℓ' p i)} =
      ⋂ (i : Fin m) (u : UI), (fun p => (p, t p + ((c p i + (u : ℝ) * ℓ p i : ℝ) : AddCircle N))) ⁻¹'
        {q : P × AddCircle N | q.2 ∈ ⋃ i, arc N (c' q.1 i) (ℓ' q.1 i)} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro h i u
      apply h
      refine ⟨_, mem_iUnion.2 ⟨i, (mem_arc_iff_unit (hℓ0 p i) _).2 ⟨u, rfl⟩⟩, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨u, rfl⟩ := (mem_arc_iff_unit (hℓ0 p i) x).1 hi
      exact h i u
  rw [hset]
  refine isClosed_iInter fun i => isClosed_iInter fun u => ?_
  apply (isClosed_mem_arcs c' ℓ' hc' hℓ' hℓ0').preimage
  refine continuous_id.prodMk (ht.add ((AddCircle.continuous_mk' N).comp ?_))
  exact ((continuous_apply i).comp hc).add (continuous_const.mul ((continuous_apply i).comp hℓ))

/-- two moving arcs meet: a closed condition -/
lemma isClosed_meet [Fact (0 < N)] (c ℓ c' ℓ' : P → ℝ) (hc : Continuous c) (hℓ : Continuous ℓ)
    (hc' : Continuous c') (hℓ' : Continuous ℓ') (h0 : ∀ p, 0 ≤ ℓ p) (h0' : ∀ p, 0 ≤ ℓ' p) :
    IsClosed {p : P | (arc N (c p) (ℓ p) ∩ arc N (c' p) (ℓ' p)).Nonempty} := by
  have : {p : P | (arc N (c p) (ℓ p) ∩ arc N (c' p) (ℓ' p)).Nonempty} =
      {p | ∃ x : AddCircle N, (p, x) ∈ {q : P × AddCircle N | q.2 ∈ arc N (c q.1) (ℓ q.1)} ∩
        {q : P × AddCircle N | q.2 ∈ arc N (c' q.1) (ℓ' q.1)}} := by
    ext p; simp [Set.Nonempty]
  rw [this]
  exact isClosed_exists_of_compact ((isClosed_mem_arc c ℓ hc hℓ h0).inter
    (isClosed_mem_arc c' ℓ' hc' hℓ' h0'))

/-- a moving union equals a translate of another (translation free): closed -/
lemma isClosed_eq_vadd {m n : ℕ} (c ℓ : P → Fin m → ℝ) (c' ℓ' : P → Fin n → ℝ)
    (t : P → AddCircle N) (hc : Continuous c) (hℓ : Continuous ℓ) (hc' : Continuous c')
    (hℓ' : Continuous ℓ') (ht : Continuous t) (hℓ0 : ∀ p i, 0 ≤ ℓ p i)
    (hℓ0' : ∀ p i, 0 ≤ ℓ' p i) :
    IsClosed {p : P | (⋃ i, arc N (c' p i) (ℓ' p i)) = t p +ᵥ (⋃ i, arc N (c p i) (ℓ p i))} := by
  have : {p : P | (⋃ i, arc N (c' p i) (ℓ' p i)) = t p +ᵥ (⋃ i, arc N (c p i) (ℓ p i))} =
      {p | t p +ᵥ (⋃ i, arc N (c p i) (ℓ p i)) ⊆ ⋃ i, arc N (c' p i) (ℓ' p i)} ∩
      {p | (-t p) +ᵥ (⋃ i, arc N (c' p i) (ℓ' p i)) ⊆ ⋃ i, arc N (c p i) (ℓ p i)} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨h.symm.subset, ?_⟩
      rw [h, vadd_vadd, neg_add_cancel, zero_vadd]
    · rintro ⟨h1, h2⟩
      apply le_antisymm _ h1
      intro x hx
      refine ⟨-t p + x, h2 ⟨x, hx, rfl⟩, ?_⟩
      simp
  rw [this]
  exact (isClosed_vadd_subset c ℓ c' ℓ' t hc hℓ hc' hℓ' ht hℓ0 hℓ0').inter
    (isClosed_vadd_subset c' ℓ' c ℓ (fun p => -t p) hc' hℓ' hc hℓ ht.neg hℓ0' hℓ0)

/-- `InArc` with the start as a point of the circle -/
lemma inArc_iff {X : Set (AddCircle N)} {ℓ : ℝ} :
    InArc N X ℓ ↔ ∃ z : AddCircle N, (-z) +ᵥ X ⊆ arc N 0 ℓ := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(c : AddCircle N), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hc hx
    refine ⟨y - c, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    simp [sub_eq_neg_add]
  · rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨c, fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hz ⟨x, hx, rfl⟩
    refine ⟨c + y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [AddCircle.coe_add, hyx]
    simp

/-- dilation of a union of arcs -/
lemma dil_iUnion_arc {m : ℕ} (d : ℕ) (c ℓ : Fin m → ℝ) (h0 : ∀ i, 0 ≤ ℓ i) :
    dil d (⋃ i, arc N (c i) (ℓ i)) = ⋃ i, arc N (d * c i) (d * ℓ i) := by
  simp only [dil, Set.image_iUnion]
  refine iUnion_congr fun i => ?_
  ext x
  simp only [arc, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨d * y, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩, ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  · rintro ⟨y, hy, rfl⟩
    rcases (Nat.cast_nonneg d : (0:ℝ) ≤ d).lt_or_eq with hd | hd
    · refine ⟨_, ⟨y / d, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [le_div_iff₀ hd]; linarith [hy.1]
      · rw [div_le_iff₀ hd]; linarith [hy.2]
      · rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; congr 1; field_simp
    · refine ⟨_, ⟨c i, ⟨le_rfl, by linarith [h0 i]⟩, rfl⟩, ?_⟩
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← hd]
      have : y = 0 := by rw [← hd] at hy; simp at hy; linarith [hy.1, hy.2]
      simp [this]

/-- containment of a moving dilated union in an arc of length `ℓ`: closed -/
lemma isClosed_inArc_dil [Fact (0 < N)] {m : ℕ} (d : ℕ) (c ℓ : P → Fin m → ℝ) (hc : Continuous c)
    (hℓ : Continuous ℓ) (hℓ0 : ∀ p i, 0 ≤ ℓ p i) {L : ℝ} (hL : 0 ≤ L) :
    IsClosed {p : P | InArc N (dil d (⋃ i, arc N (c p i) (ℓ p i))) L} := by
  have : {p : P | InArc N (dil d (⋃ i, arc N (c p i) (ℓ p i))) L} =
      {p | ∃ z : AddCircle N, (p, z) ∈ {q : P × AddCircle N | (-q.2) +ᵥ
        (⋃ i, arc N (d * c q.1 i) (d * ℓ q.1 i)) ⊆ ⋃ _i : Fin 1, arc N 0 L}} := by
    ext p
    simp only [Set.mem_setOf_eq, inArc_iff, dil_iUnion_arc d _ _ (hℓ0 p), iUnion_const]
  rw [this]
  apply isClosed_exists_of_compact
  have h1 : Continuous fun q : P × AddCircle N => fun i => (d : ℝ) * c q.1 i :=
    continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp (hc.comp continuous_fst))
  have h2 : Continuous fun q : P × AddCircle N => fun i => (d : ℝ) * ℓ q.1 i :=
    continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp (hℓ.comp continuous_fst))
  exact isClosed_vadd_subset (fun q i => d * c q.1 i) (fun q i => d * ℓ q.1 i)
    (fun (_ : P × AddCircle N) (_ : Fin 1) => (0 : ℝ)) (fun _ _ => L) (fun q => -q.2) h1 h2
    continuous_const continuous_const continuous_snd.neg
    (fun q i => mul_nonneg (Nat.cast_nonneg d) (hℓ0 q.1 i)) (fun _ _ => hL)

end BridgePlan.Contact

-- ===== formerly `Contact/Periods.lean` =====
/-!
# Periods of a sorted union of arcs

A translation `t` with `t +ᵥ A = A`, for `A` a sorted union of `m` arcs, permutes the left endpoints,
so `m • t = 0`; the possible periods form a finite set.
-/

open Set Finset Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-- left endpoints of a set of the circle -/
def lefts (S : Set (AddCircle N)) : Set (AddCircle N) :=
  {x | x ∈ S ∧ ∃ ε > 0, ∀ δ : ℝ, 0 < δ → δ < ε → x - ((δ : ℝ) : AddCircle N) ∉ S}

lemma lefts_vadd (t : AddCircle N) (S : Set (AddCircle N)) : lefts (t +ᵥ S) = t +ᵥ lefts S := by
  ext x
  simp only [lefts, Set.mem_vadd_set, Set.mem_setOf_eq, vadd_eq_add]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ε, hε, h⟩
    refine ⟨y, ⟨hy, ε, hε, fun δ h1 h2 hS => h δ h1 h2 ⟨y - ((δ : ℝ) : AddCircle N), hS, ?_⟩⟩, rfl⟩
    abel
  · rintro ⟨y, ⟨hy, ε, hε, h⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ε, hε, fun δ h1 h2 ⟨z, hz, hzeq⟩ => h δ h1 h2 ?_⟩
    have : z = y - ((δ : ℝ) : AddCircle N) := by
      have := congrArg (fun w => -t + w) hzeq
      simp only [neg_add_cancel_left] at this
      rw [this]; abel
    rw [← this]; exact hz

lemma Sorted.lefts_sunion {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) :
    lefts (sunion N m s e) = range (fun k : Fin m => ((s k : ℝ) : AddCircle N)) := by
  have hN := h.hN
  ext x
  constructor
  · rintro ⟨hx, ε, hε, hno⟩
    simp only [sunion, Set.mem_iUnion, arc_sub] at hx
    obtain ⟨k, y, hy, rfl⟩ := hx
    by_cases hys : y = s k
    · exact ⟨k, by simp only [hys]⟩
    exfalso
    have hlt : s k < y := lt_of_le_of_ne hy.1 (Ne.symm hys)
    set δ := min (ε / 2) (y - s k)
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    apply hno δ hδ0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [arc_sub, ← AddCircle.coe_sub]
    exact ⟨y - δ, ⟨by linarith [min_le_right (ε / 2) (y - s k)], by linarith [hy.2]⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨mem_iUnion.2 ⟨k, by rw [arc_sub]; exact ⟨s k, ⟨le_rfl, (h.lt_se k k.2).le⟩, rfl⟩⟩, ?_⟩
    -- the previous gap
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · -- the gap before `s 0` is `(e (m-1), s 0 + N)`
      refine ⟨s 0 + N - e (m - 1), by linarith [h.wrap], fun δ h1 h2 hS => ?_⟩
      have hm1 : m - 1 < m := by have := h.pos; omega
      apply Set.disjoint_left.1 (h.ogap_disjoint hm1) _ hS
      refine ⟨s 0 + N - δ, ⟨by linarith, ?_⟩, ?_⟩
      · simp only [snext, show ¬ (m - 1 + 1 < m) by omega, if_false]; linarith
      · show _ = ((s k : ℝ) : AddCircle N) - _
        rw [hk0, AddCircle.coe_sub, AddCircle.coe_add_period]
    · have hsk : s (k - 1 + 1) = s k := by rw [Nat.sub_add_cancel hk0]
      have hlt := h.lt_es (k - 1) (by omega)
      rw [hsk] at hlt
      refine ⟨s k - e (k - 1), by linarith, fun δ h1 h2 hS => ?_⟩
      apply Set.disjoint_left.1 (h.ogap_disjoint (k := k - 1) (by omega)) _ hS
      refine ⟨s k - δ, ⟨by linarith, ?_⟩, by rw [AddCircle.coe_sub]⟩
      simp only [snext, Nat.sub_add_cancel hk0, if_pos k.2]; linarith

/-- the left endpoints of a sorted union are pairwise distinct -/
lemma Sorted.inj_lefts {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) :
    Function.Injective (fun k : Fin m => ((s k : ℝ) : AddCircle N)) := by
  intro j k hjk
  have := eq_of_coe_eq h.hN hjk (by
    rw [abs_lt]; constructor <;> linarith [h.s0_le j.2, h.s0_le k.2, h.e_lt_wrap j.2,
      h.e_lt_wrap k.2, h.lt_se j j.2, h.lt_se k k.2])
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
  · linarith [h.s_lt_s h1 k.2]
  · linarith [h.s_lt_s h1 j.2]

/-- **periods are torsion** -/
theorem Sorted.nsmul_period {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) {t : AddCircle N}
    (ht : t +ᵥ sunion N m s e = sunion N m s e) : m • t = 0 := by
  classical
  set E : Finset (AddCircle N) := univ.image (fun k : Fin m => ((s k : ℝ) : AddCircle N))
  have hE : (E : Set (AddCircle N)) = lefts (sunion N m s e) := by
    rw [h.lefts_sunion]; simp [E]
  have hcard : E.card = m := by
    rw [Finset.card_image_of_injective _ h.inj_lefts, Finset.card_univ, Fintype.card_fin]
  have himg : E.image (fun x => t + x) = E := by
    apply Finset.coe_injective
    rw [Finset.coe_image, hE]
    show (fun x => t +ᵥ x) '' _ = _
    rw [Set.image_vadd, ← lefts_vadd, ht]
  have hsum : ∑ x ∈ E, x = ∑ x ∈ E, (t + x) := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun x _ y _ hxy => add_left_cancel hxy)]
  rw [Finset.sum_add_distrib, Finset.sum_const, hcard] at hsum
  have := congrArg (fun w => w - ∑ x ∈ E, x) hsum
  simpa using this.symm

/-- the `m`-torsion of the circle is finite -/
lemma finite_torsion (hN : 0 < N) {m : ℕ} (hm : 0 < m) :
    {t : AddCircle N | m • t = 0}.Finite := by
  apply (Set.finite_range (fun j : Fin m => (((j : ℝ) * N / m : ℝ) : AddCircle N))).subset
  intro t ht
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
  set y' := toIcoMod hN 0 y
  have hy' : ((y' : ℝ) : AddCircle N) = (y : AddCircle N) := by
    refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2
      ⟨-toIcoDiv hN 0 y, ?_⟩)
    rw [toIcoMod_sub_self, neg_zsmul]
  have hmem := toIcoMod_mem_Ico hN 0 y
  simp only [zero_add] at hmem
  have ht' : (m : ℕ) • ((y' : ℝ) : AddCircle N) = 0 := by rw [hy']; exact ht
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at ht'
  obtain ⟨k, hk⟩ := ht'
  rw [zsmul_eq_mul, nsmul_eq_mul] at hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : 0 ≤ k := by
    have : (0 : ℝ) ≤ k * N := by rw [hk]; exact mul_nonneg hm'.le hmem.1
    have : (0 : ℝ) ≤ k := nonneg_of_mul_nonneg_left this hN
    exact_mod_cast this
  have hkm : k < m := by
    have : (k : ℝ) * N < m * N := by rw [hk]; exact mul_lt_mul_of_pos_left hmem.2 hm'
    have : (k : ℝ) < m := lt_of_mul_lt_mul_right this hN.le
    exact_mod_cast this
  refine ⟨⟨k.toNat, by omega⟩, ?_⟩
  simp only
  rw [← hy']
  congr 1
  have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
  rw [this, hk]
  field_simp

end BridgePlan.Contact

-- ===== formerly `Contact/RatAvoid.lean` =====
/-!
# 9.1: avoidance of zero by three lists of open arcs, triple by triple
-/

open Set Filter Topology
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-- if every triple of arcs has its open sum between two consecutive multiples of `N`, the open
arcs avoid zero -/
lemma openArcs_avoid_of (hN : 0 < N) {m n l : ℕ} (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ) (cC ℓC : Fin l → ℝ)
    (h : ∀ i j k, ∃ z : ℤ, z * N ≤ cA i + cB j + cC k ∧
      cA i + ℓA i + (cB j + ℓB j) + (cC k + ℓC k) ≤ (z + 1) * N) :
    (0 : AddCircle N) ∉ openArcs N cA ℓA + openArcs N cB ℓB + openArcs N cC ℓC := by
  rintro ⟨_, ⟨x0, hx0, x1, hx1, rfl⟩, x2, hx2, hsum⟩
  simp only [openArcs, Set.mem_iUnion] at hx0 hx1 hx2
  obtain ⟨i, y0, hy0, rfl⟩ := hx0
  obtain ⟨j, y1, hy1, rfl⟩ := hx1
  obtain ⟨k, y2, hy2, rfl⟩ := hx2
  change ((y0 : AddCircle N) + y1 + y2) = 0 at hsum
  rw [← AddCircle.coe_add, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at hsum
  obtain ⟨w, hw⟩ := hsum
  rw [zsmul_eq_mul] at hw
  obtain ⟨z, hz1, hz2⟩ := h i j k
  have h1 : (z : ℝ) < w := by
    have : (z : ℝ) * N < w * N := by linarith [hy0.1, hy1.1, hy2.1]
    exact lt_of_mul_lt_mul_right this hN.le
  have h2 : (w : ℝ) < z + 1 := by
    have : (w : ℝ) * N < (z + 1) * N := by linarith [hy0.2, hy1.2, hy2.2]
    exact lt_of_mul_lt_mul_right this hN.le
  have h1' : z < w := by exact_mod_cast h1
  have h2' : w < z + 1 := by exact_mod_cast h2
  omega

/-- conversely, avoidance gives for every triple a multiple of `N` below the starts with the next one
above the ends -/
lemma exists_window_of_avoid (hN : 0 < N) {m n l : ℕ} (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ)
    (cC ℓC : Fin l → ℝ) (hA : ∀ i, 0 < ℓA i) (hB : ∀ i, 0 < ℓB i) (hC : ∀ i, 0 < ℓC i)
    (h : (0 : AddCircle N) ∉ openArcs N cA ℓA + openArcs N cB ℓB + openArcs N cC ℓC) (i j k) :
    ∃ z : ℤ, z * N ≤ cA i + cB j + cC k ∧
      cA i + ℓA i + (cB j + ℓB j) + (cC k + ℓC k) ≤ (z + 1) * N := by
  set S := cA i + cB j + cC k
  set E := cA i + ℓA i + (cB j + ℓB j) + (cC k + ℓC k)
  have hSE : S < E := by simp only [S, E]; linarith [hA i, hB j, hC k]
  set n0 : ℤ := ⌈E / N⌉
  have h1 : E ≤ n0 * N := by
    have := Int.le_ceil (E / N); rwa [div_le_iff₀ hN] at this
  have h2 : ((n0 : ℝ) - 1) * N < E := by
    have := Int.ceil_lt_add_one (E / N)
    have : (n0 : ℝ) - 1 < E / N := by linarith
    rwa [lt_div_iff₀ hN] at this
  refine ⟨n0 - 1, ?_, by push_cast; linarith⟩
  by_contra hlt
  push_neg at hlt
  push_cast at hlt
  apply h
  -- a point of the three open arcs summing to `(n0 - 1) N`
  set q := (((n0 : ℝ) - 1) * N - S) / (E - S)
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have mA : ((cA i + q * ℓA i : ℝ) : AddCircle N) ∈ openArcs N cA ℓA :=
    mem_iUnion.2 ⟨i, cA i + q * ℓA i, ⟨by nlinarith [hA i], by nlinarith [hA i]⟩, rfl⟩
  have mB : ((cB j + q * ℓB j : ℝ) : AddCircle N) ∈ openArcs N cB ℓB :=
    mem_iUnion.2 ⟨j, cB j + q * ℓB j, ⟨by nlinarith [hB j], by nlinarith [hB j]⟩, rfl⟩
  have mC : ((cC k + q * ℓC k : ℝ) : AddCircle N) ∈ openArcs N cC ℓC :=
    mem_iUnion.2 ⟨k, cC k + q * ℓC k, ⟨by nlinarith [hC k], by nlinarith [hC k]⟩, rfl⟩
  have hmem := Set.add_mem_add (Set.add_mem_add mA mB) mC
  convert hmem using 1
  rw [← AddCircle.coe_add, ← AddCircle.coe_add, eq_comm, AddCircle.coe_eq_zero_iff]
  refine ⟨n0 - 1, ?_⟩
  rw [zsmul_eq_mul]
  have hES : E - S = ℓA i + ℓB j + ℓC k := by simp only [E, S]; ring
  have : q * (ℓA i + ℓB j + ℓC k) = ((n0 : ℝ) - 1) * N - S := by
    rw [← hES]; simp only [q]; field_simp
  push_cast
  simp only [S] at this
  linarith

end BridgePlan.Contact

-- ===== formerly `Contact/RatApprox.lean` =====
/-!
# 9.1: the rational approximation (paper w6, §C9; LARGEPRIMES l.1516–1543)

All real parameters of the three lists are replaced by their images under a `ℚ`-linear map
`φ : ℝ → ℚ` fixing `ℚ` and moving each parameter by less than `δ` (`exists_rat_map`). Rational
linear relations (total length one, tight avoidance triples) are kept exactly; the open conditions
(positivity, disjointness, strict avoidance triples, aperiodicity, not three translates, no
semicircle multiplier) hold on a neighbourhood of the original parameters. `rational_approx'` proves
`rational_approx` verbatim.
-/

open Set Filter Topology Finset
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

/-- the parameter space of three lists -/
abbrev Ix (m n l : ℕ) := Fin m ⊕ Fin m ⊕ Fin n ⊕ Fin n ⊕ Fin l ⊕ Fin l

variable {m n l : ℕ}

def pcA (p : Ix m n l → ℝ) : Fin m → ℝ := fun i => p (Sum.inl i)
def pℓA (p : Ix m n l → ℝ) : Fin m → ℝ := fun i => p (Sum.inr (Sum.inl i))
def pcB (p : Ix m n l → ℝ) : Fin n → ℝ := fun i => p (Sum.inr (Sum.inr (Sum.inl i)))
def pℓB (p : Ix m n l → ℝ) : Fin n → ℝ := fun i => p (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
def pcC (p : Ix m n l → ℝ) : Fin l → ℝ :=
  fun i => p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
def pℓC (p : Ix m n l → ℝ) : Fin l → ℝ :=
  fun i => p (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))

/-- pack six lists into one parameter -/
def pack (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ) (cC ℓC : Fin l → ℝ) : Ix m n l → ℝ :=
  Sum.elim cA (Sum.elim ℓA (Sum.elim cB (Sum.elim ℓB (Sum.elim cC ℓC))))

lemma cont_pcA : Continuous (pcA (m := m) (n := n) (l := l)) :=
  continuous_pi fun _ => continuous_apply _
lemma cont_pℓA : Continuous (pℓA (m := m) (n := n) (l := l)) :=
  continuous_pi fun _ => continuous_apply _
lemma cont_pcB : Continuous (pcB (m := m) (n := n) (l := l)) :=
  continuous_pi fun _ => continuous_apply _
lemma cont_pℓB : Continuous (pℓB (m := m) (n := n) (l := l)) :=
  continuous_pi fun _ => continuous_apply _
lemma cont_pcC : Continuous (pcC (m := m) (n := n) (l := l)) :=
  continuous_pi fun _ => continuous_apply _
lemma cont_pℓC : Continuous (pℓC (m := m) (n := n) (l := l)) :=
  continuous_pi fun _ => continuous_apply _

/-- the union of a list of arcs on `ℝ/4ℤ` -/
abbrev UA (c ℓ : Fin m → ℝ) : Set (AddCircle (4:ℝ)) := ⋃ i, arc (4:ℝ) (c i) (ℓ i)

instance : Fact ((0:ℝ) < 4) := ⟨by norm_num⟩

/-- eventually, a continuous function stays above a value it exceeds -/
lemma ev_gt {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {x : X} {a : ℝ}
    (h : a < f x) : ∀ᶠ y in 𝓝 x, a < f y :=
  continuousAt_const.eventually_lt hf.continuousAt h

lemma ev_lt_of {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {x : X} {a : ℝ}
    (h : f x < a) : ∀ᶠ y in 𝓝 x, f y < a :=
  hf.continuousAt.eventually_lt continuousAt_const h

/-- eventually, a closed condition false at `x` stays false -/
lemma ev_not_of_closed {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClosed S) {x : X}
    (h : x ∉ S) : ∀ᶠ y in 𝓝 x, y ∉ S :=
  hS.isOpen_compl.mem_nhds h

/-- a dilate containing an arc longer than two is not in an arc of length two -/
lemma not_inArc_of_long {X : Set (AddCircle (4:ℝ))} {c L : ℝ} (hL : 2 < L)
    (hX : arc (4:ℝ) c L ⊆ X) : ¬ InArc (4:ℝ) X 2 := by
  rintro ⟨z, hz⟩
  have hv := MeasureTheory.measure_mono (μ := MeasureTheory.volume) (hX.trans hz)
  rw [CirclePlan.volume_arc z 2 (by norm_num) (by norm_num)] at hv
  rcases lt_or_ge L 4 with h4 | h4
  · rw [CirclePlan.volume_arc c L (by linarith) h4] at hv
    exact absurd ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hv) (by linarith)
  · rw [arc_eq_univ (by norm_num) h4, AddCircle.measure_univ] at hv
    exact absurd ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hv) (by norm_num)

/-- lengths clipped at zero (continuous, nonnegative) -/
def clip {P : Type*} {k : ℕ} (f : P → Fin k → ℝ) : P → Fin k → ℝ := fun p i => max (f p i) 0

lemma clip_nonneg {P : Type*} {k : ℕ} (f : P → Fin k → ℝ) (p : P) (i : Fin k) : 0 ≤ clip f p i :=
  le_max_right _ _

lemma cont_clip {P : Type*} [TopologicalSpace P] {k : ℕ} {f : P → Fin k → ℝ} (hf : Continuous f) :
    Continuous (clip f) :=
  continuous_pi fun i => ((continuous_apply i).comp hf).max continuous_const

lemma clip_eq {P : Type*} {k : ℕ} {f : P → Fin k → ℝ} {p : P} (h : ∀ i, 0 ≤ f p i) :
    clip f p = f p := funext fun i => max_eq_left (h i)

/-- three translates (with clipped lengths) is a closed condition on the parameters -/
lemma isClosed_tr3 : IsClosed {p : Ix m n l → ℝ |
    Tr3 (UA (pcA p) (clip pℓA p)) (UA (pcB p) (clip pℓB p)) (UA (pcC p) (clip pℓC p))} := by
  let S : Set ((Ix m n l → ℝ) × (AddCircle (4:ℝ) × AddCircle (4:ℝ))) :=
    {q | UA (pcB q.1) (clip pℓB q.1) = q.2.1 +ᵥ UA (pcA q.1) (clip pℓA q.1)} ∩
    {q | UA (pcC q.1) (clip pℓC q.1) = q.2.2 +ᵥ UA (pcA q.1) (clip pℓA q.1)}
  have hS : IsClosed S := by
    let Qt := (Ix m n l → ℝ) × (AddCircle (4:ℝ) × AddCircle (4:ℝ))
    have c1 : Continuous fun q : Qt => pcA q.1 := cont_pcA.comp continuous_fst
    have c2 : Continuous fun q : Qt => clip pℓA q.1 := (cont_clip cont_pℓA).comp continuous_fst
    have c3 : Continuous fun q : Qt => pcB q.1 := cont_pcB.comp continuous_fst
    have c4 : Continuous fun q : Qt => clip pℓB q.1 := (cont_clip cont_pℓB).comp continuous_fst
    have c5 : Continuous fun q : Qt => pcC q.1 := cont_pcC.comp continuous_fst
    have c6 : Continuous fun q : Qt => clip pℓC q.1 := (cont_clip cont_pℓC).comp continuous_fst
    have t1 : Continuous fun q : Qt => q.2.1 := continuous_snd.fst
    have t2 : Continuous fun q : Qt => q.2.2 := continuous_snd.snd
    exact (isClosed_eq_vadd _ _ _ _ _ c1 c2 c3 c4 t1 (fun q => clip_nonneg _ _ )
      (fun q => clip_nonneg _ _)).inter
      (isClosed_eq_vadd _ _ _ _ _ c1 c2 c5 c6 t2 (fun q => clip_nonneg _ _)
      (fun q => clip_nonneg _ _))
  have := isClosed_exists_of_compact hS
  convert this using 1
  ext p
  simp only [Set.mem_setOf_eq, Tr3, S, Set.mem_inter_iff, Prod.exists]
  constructor
  · rintro ⟨⟨t, ht⟩, ⟨u, hu⟩⟩; exact ⟨t, u, ht, hu⟩
  · rintro ⟨t, u, ht, hu⟩; exact ⟨⟨t, ht⟩, ⟨u, hu⟩⟩

section generic

variable {P : Type*} [TopologicalSpace P] {k : ℕ}

/-- disjointness of a moving list is an open condition -/
lemma ev_disjoint (c ℓ : P → Fin k → ℝ) (hc : Continuous c) (hℓ : Continuous ℓ) {p0 : P}
    (hpos : ∀ i, 0 < ℓ p0 i)
    (hd : Pairwise fun i j => Disjoint (arc (4:ℝ) (c p0 i) (ℓ p0 i)) (arc (4:ℝ) (c p0 j) (ℓ p0 j))) :
    ∀ᶠ p in 𝓝 p0, Pairwise fun i j =>
      Disjoint (arc (4:ℝ) (c p i) (clip ℓ p i)) (arc (4:ℝ) (c p j) (clip ℓ p j)) := by
  have : ∀ i j, ∀ᶠ p in 𝓝 p0, i ≠ j →
      Disjoint (arc (4:ℝ) (c p i) (clip ℓ p i)) (arc (4:ℝ) (c p j) (clip ℓ p j)) := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    have hcl := isClosed_meet (N := (4:ℝ)) (fun p => c p i) (fun p => clip ℓ p i) (fun p => c p j)
      (fun p => clip ℓ p j) ((continuous_apply i).comp hc) ((continuous_apply i).comp (cont_clip hℓ))
      ((continuous_apply j).comp hc) ((continuous_apply j).comp (cont_clip hℓ))
      (fun p => clip_nonneg _ _ _) (fun p => clip_nonneg _ _ _)
    have h0 : p0 ∉ {p | (arc (4:ℝ) (c p i) (clip ℓ p i) ∩ arc (4:ℝ) (c p j) (clip ℓ p j)).Nonempty} := by
      simp only [Set.mem_setOf_eq, clip, max_eq_left (hpos i).le, max_eq_left (hpos j).le]
      exact Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 (hd hij))
    filter_upwards [ev_not_of_closed hcl h0] with p hp _
    exact Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hp)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => this i j] with p hp i j hij
  exact hp i j hij

/-- aperiodicity against the finitely many torsion periods is an open condition -/
lemma ev_aper (c ℓ : P → Fin k → ℝ) (hc : Continuous c) (hℓ : Continuous ℓ) {p0 : P} (hk : 0 < k)
    (hpos : ∀ i, 0 < ℓ p0 i)
    (haper : ∀ t : AddCircle (4:ℝ), t +ᵥ UA (c p0) (ℓ p0) = UA (c p0) (ℓ p0) → t = 0) :
    ∀ᶠ p in 𝓝 p0, ∀ t ∈ {t : AddCircle (4:ℝ) | k • t = 0} \ {0},
      ¬ (UA (c p) (clip ℓ p) = t +ᵥ UA (c p) (clip ℓ p)) := by
  rw [eventually_all_finite ((finite_torsion (by norm_num) hk).diff)]
  intro t ht
  have hcl := isClosed_eq_vadd (N := (4:ℝ)) c (clip ℓ) c (clip ℓ) (fun _ => t) hc (cont_clip hℓ) hc
    (cont_clip hℓ) continuous_const (fun p i => clip_nonneg _ _ _) (fun p i => clip_nonneg _ _ _)
  refine ev_not_of_closed hcl ?_
  simp only [Set.mem_setOf_eq, clip_eq (fun i => (hpos i).le)]
  intro h
  exact ht.2 (haper t h.symm)

end generic

/-- aperiodicity from the torsion periods, for a disjoint list -/
lemma aper_of_torsion {k : ℕ} (hk : 0 < k) (c ℓ : Fin k → ℝ) (hpos : ∀ i, 0 < ℓ i)
    (hlt : ∀ i, ℓ i < 4)
    (hd : Pairwise fun i j => Disjoint (arc (4:ℝ) (c i) (ℓ i)) (arc (4:ℝ) (c j) (ℓ j)))
    (h : ∀ t ∈ {t : AddCircle (4:ℝ) | k • t = 0} \ {0}, ¬ (UA c ℓ = t +ᵥ UA c ℓ)) :
    ∀ t : AddCircle (4:ℝ), t +ᵥ UA c ℓ = UA c ℓ → t = 0 := by
  intro t ht
  by_contra hne
  obtain ⟨s, e, hs, heq, -⟩ := exists_sorted (by norm_num) hk c ℓ hpos hlt hd
  have hper : t +ᵥ sunion (4:ℝ) k s e = sunion (4:ℝ) k s e := by
    rw [← heq]; exact ht
  exact h t ⟨hs.nsmul_period hper, hne⟩ ht.symm

theorem rational_approx' (m n l : ℕ) (cA ℓA : Fin m → ℝ) (cB ℓB : Fin n → ℝ) (cC ℓC : Fin l → ℝ)
    (hyp : let A := ⋃ i, arc (4:ℝ) (cA i) (ℓA i)
           let B := ⋃ i, arc (4:ℝ) (cB i) (ℓB i)
           let C := ⋃ i, arc (4:ℝ) (cC i) (ℓC i)
           IsArcUnion (4:ℝ) A m true ∧ IsArcUnion (4:ℝ) B n true ∧ IsArcUnion (4:ℝ) C l true ∧
           (∀ i, 0 < ℓA i) ∧ (∀ i, 0 < ℓB i) ∧ (∀ i, 0 < ℓC i) ∧
           (∑ i, ℓA i = 1) ∧ (∑ i, ℓB i = 1) ∧ (∑ i, ℓC i = 1) ∧
           (0 : AddCircle (4:ℝ)) ∉ openArcs (4:ℝ) cA ℓA + openArcs (4:ℝ) cB ℓB + openArcs (4:ℝ) cC ℓC ∧
           (∀ t : AddCircle (4:ℝ), t +ᵥ A = A → t = 0) ∧ (∀ t : AddCircle (4:ℝ), t +ᵥ B = B → t = 0) ∧
           (∀ t : AddCircle (4:ℝ), t +ᵥ C = C → t = 0) ∧ 3 ≤ m ∧ 3 ≤ n ∧ 3 ≤ l ∧
           (m = 3 → n = 3 → l = 3 →
             ¬ ((∃ t : AddCircle (4:ℝ), B = t +ᵥ A) ∧ ∃ t : AddCircle (4:ℝ), C = t +ᵥ A)) ∧
           ∀ d : ℕ, 0 < d → ¬ (InArc (4:ℝ) (dil d A) 2 ∧ InArc (4:ℝ) (dil d B) 2 ∧ InArc (4:ℝ) (dil d C) 2)) :
    ∃ (cA' ℓA' : Fin m → ℚ) (cB' ℓB' : Fin n → ℚ) (cC' ℓC' : Fin l → ℚ),
      let A := ⋃ i, arc (4:ℝ) (cA' i) (ℓA' i)
      let B := ⋃ i, arc (4:ℝ) (cB' i) (ℓB' i)
      let C := ⋃ i, arc (4:ℝ) (cC' i) (ℓC' i)
      IsArcUnion (4:ℝ) A m true ∧ IsArcUnion (4:ℝ) B n true ∧ IsArcUnion (4:ℝ) C l true ∧
      (∀ i, 0 < ℓA' i) ∧ (∀ i, 0 < ℓB' i) ∧ (∀ i, 0 < ℓC' i) ∧
      (∑ i, ℓA' i = 1) ∧ (∑ i, ℓB' i = 1) ∧ (∑ i, ℓC' i = 1) ∧
      (0 : AddCircle (4:ℝ)) ∉ openArcs (4:ℝ) (fun i => (cA' i : ℝ)) (fun i => (ℓA' i : ℝ)) +
        openArcs (4:ℝ) (fun i => (cB' i : ℝ)) (fun i => (ℓB' i : ℝ)) +
        openArcs (4:ℝ) (fun i => (cC' i : ℝ)) (fun i => (ℓC' i : ℝ)) ∧
      (∀ t : AddCircle (4:ℝ), t +ᵥ A = A → t = 0) ∧ (∀ t : AddCircle (4:ℝ), t +ᵥ B = B → t = 0) ∧
      (∀ t : AddCircle (4:ℝ), t +ᵥ C = C → t = 0) ∧
      (m = 3 → n = 3 → l = 3 →
        ¬ ((∃ t : AddCircle (4:ℝ), B = t +ᵥ A) ∧ ∃ t : AddCircle (4:ℝ), C = t +ᵥ A)) ∧
      ∀ d : ℕ, 0 < d → ¬ (InArc (4:ℝ) (dil d A) 2 ∧ InArc (4:ℝ) (dil d B) 2 ∧ InArc (4:ℝ) (dil d C) 2) := by
  obtain ⟨arcA, arcB, arcC, pA, pB, pC, sA, sB, sC, avoid, aperA, aperB, aperC, m3, n3, l3,
    notr, nosemi⟩ := hyp
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hl : 0 < l := by omega
  set p0 : Ix m n l → ℝ := pack cA ℓA cB ℓB cC ℓC with hp0
  have dA := disjoint_of_isArcUnion cA ℓA (fun i => (pA i).le) arcA
  have dB := disjoint_of_isArcUnion cB ℓB (fun i => (pB i).le) arcB
  have dC := disjoint_of_isArcUnion cC ℓC (fun i => (pC i).le) arcC
  choose z hz using exists_window_of_avoid (N := (4:ℝ)) (by norm_num) cA ℓA cB ℓB cC ℓC pA pB pC avoid
  set ℓmin := univ.inf' ⟨⟨0, hm⟩, mem_univ _⟩ ℓA
  have hℓmin : 0 < ℓmin := (Finset.lt_inf'_iff _).2 fun i _ => pA i
  have hℓle : ∀ i, ℓmin ≤ ℓA i := fun i => Finset.inf'_le _ (mem_univ i)
  set D0 := ⌈4 / ℓmin⌉₊
  -- the good neighbourhood
  have g1 : ∀ᶠ p in 𝓝 p0, (∀ i, 0 < pℓA p i) ∧ (∀ i, 0 < pℓB p i) ∧ (∀ i, 0 < pℓC p i) :=
    (eventually_all.2 fun i => ev_gt ((continuous_apply i).comp cont_pℓA) (pA i)).and
      ((eventually_all.2 fun i => ev_gt ((continuous_apply i).comp cont_pℓB) (pB i)).and
        (eventually_all.2 fun i => ev_gt ((continuous_apply i).comp cont_pℓC) (pC i)))
  have g2 : ∀ᶠ p in 𝓝 p0, (∀ i, pℓA p i < 4) ∧ (∀ i, pℓB p i < 4) ∧ (∀ i, pℓC p i < 4) :=
    (eventually_all.2 fun i => ev_lt_of ((continuous_apply i).comp cont_pℓA)
        (lt_four_of_sum pA sA i)).and
      ((eventually_all.2 fun i => ev_lt_of ((continuous_apply i).comp cont_pℓB)
        (lt_four_of_sum pB sB i)).and
        (eventually_all.2 fun i => ev_lt_of ((continuous_apply i).comp cont_pℓC)
          (lt_four_of_sum pC sC i)))
  have g9 : ∀ᶠ p in 𝓝 p0, ∀ i, ℓA i / 2 < pℓA p i :=
    eventually_all.2 fun i => ev_gt ((continuous_apply i).comp cont_pℓA)
      (show ℓA i / 2 < ℓA i by linarith [pA i])
  have g3 := (ev_disjoint pcA pℓA cont_pcA cont_pℓA (p0 := p0) pA dA).and
    ((ev_disjoint pcB pℓB cont_pcB cont_pℓB (p0 := p0) pB dB).and
      (ev_disjoint pcC pℓC cont_pcC cont_pℓC (p0 := p0) pC dC))
  have g4 : ∀ᶠ p in 𝓝 p0, ∀ i j k, ((z i j k : ℝ) * 4 < cA i + cB j + cC k →
      (z i j k : ℝ) * 4 < pcA p i + pcB p j + pcC p k) ∧
      (cA i + ℓA i + (cB j + ℓB j) + (cC k + ℓC k) < ((z i j k : ℝ) + 1) * 4 →
      pcA p i + pℓA p i + (pcB p j + pℓB p j) + (pcC p k + pℓC p k) < ((z i j k : ℝ) + 1) * 4) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => ?_
    refine Eventually.and ?_ ?_
    · by_cases h : (z i j k : ℝ) * 4 < cA i + cB j + cC k
      · have hc : Continuous fun p : Ix m n l → ℝ => pcA p i + pcB p j + pcC p k :=
          (((continuous_apply i).comp cont_pcA).add ((continuous_apply j).comp cont_pcB)).add
            ((continuous_apply k).comp cont_pcC)
        filter_upwards [ev_gt hc h] with p hp _ using hp
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : cA i + ℓA i + (cB j + ℓB j) + (cC k + ℓC k) < ((z i j k : ℝ) + 1) * 4
      · have hc : Continuous fun p : Ix m n l → ℝ =>
            pcA p i + pℓA p i + (pcB p j + pℓB p j) + (pcC p k + pℓC p k) :=
          ((((continuous_apply i).comp cont_pcA).add ((continuous_apply i).comp cont_pℓA)).add
            (((continuous_apply j).comp cont_pcB).add ((continuous_apply j).comp cont_pℓB))).add
            (((continuous_apply k).comp cont_pcC).add ((continuous_apply k).comp cont_pℓC))
        filter_upwards [ev_lt_of hc h] with p hp _ using hp
      · exact Eventually.of_forall fun _ h' => absurd h' h
  have g6 := (ev_aper pcA pℓA cont_pcA cont_pℓA (p0 := p0) hm pA aperA).and
    ((ev_aper pcB pℓB cont_pcB cont_pℓB (p0 := p0) hn pB aperB).and
      (ev_aper pcC pℓC cont_pcC cont_pℓC (p0 := p0) hl pC aperC))
  have g7 : ∀ᶠ p in 𝓝 p0, m = 3 → n = 3 → l = 3 →
      ¬ Tr3 (UA (pcA p) (clip pℓA p)) (UA (pcB p) (clip pℓB p)) (UA (pcC p) (clip pℓC p)) := by
    by_cases h3 : m = 3 ∧ n = 3 ∧ l = 3
    · have h0 : p0 ∉ {p : Ix m n l → ℝ |
          Tr3 (UA (pcA p) (clip pℓA p)) (UA (pcB p) (clip pℓB p)) (UA (pcC p) (clip pℓC p))} := by
        simp only [Set.mem_setOf_eq]
        rw [clip_eq (f := pℓA) (p := p0) (fun i => (pA i).le), clip_eq (f := pℓB) (p := p0) (fun i => (pB i).le),
          clip_eq (f := pℓC) (p := p0) (fun i => (pC i).le)]
        exact notr h3.1 h3.2.1 h3.2.2
      filter_upwards [ev_not_of_closed isClosed_tr3 h0] with p hp _ _ _ using hp
    · exact Eventually.of_forall fun _ a b c => absurd ⟨a, b, c⟩ h3
  have g8 : ∀ᶠ p in 𝓝 p0, ∀ d ∈ Finset.range (D0 + 1), 0 < d →
      ¬ (InArc (4:ℝ) (dil d (UA (pcA p) (clip pℓA p))) 2 ∧
        InArc (4:ℝ) (dil d (UA (pcB p) (clip pℓB p))) 2 ∧
        InArc (4:ℝ) (dil d (UA (pcC p) (clip pℓC p))) 2) := by
    refine (eventually_all_finset _).2 fun d _ => ?_
    by_cases hd : 0 < d
    · have hcl := ((isClosed_inArc_dil (N := (4:ℝ)) (P := Ix m n l → ℝ) d pcA (clip pℓA) cont_pcA (cont_clip cont_pℓA)
        (fun p i => clip_nonneg _ _ _) (by norm_num : (0:ℝ) ≤ 2)).inter
        ((isClosed_inArc_dil (N := (4:ℝ)) (P := Ix m n l → ℝ) d pcB (clip pℓB) cont_pcB (cont_clip cont_pℓB)
        (fun p i => clip_nonneg _ _ _) (by norm_num : (0:ℝ) ≤ 2)).inter
        (isClosed_inArc_dil (N := (4:ℝ)) (P := Ix m n l → ℝ) d pcC (clip pℓC) cont_pcC (cont_clip cont_pℓC)
        (fun p i => clip_nonneg _ _ _) (by norm_num : (0:ℝ) ≤ 2))))
      have h0 : p0 ∉ {p : Ix m n l → ℝ | InArc (4:ℝ) (dil d (UA (pcA p) (clip pℓA p))) 2} ∩
          ({p | InArc (4:ℝ) (dil d (UA (pcB p) (clip pℓB p))) 2} ∩
          {p | InArc (4:ℝ) (dil d (UA (pcC p) (clip pℓC p))) 2}) := by
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        rw [clip_eq (f := pℓA) (p := p0) (fun i => (pA i).le), clip_eq (f := pℓB) (p := p0) (fun i => (pB i).le),
          clip_eq (f := pℓC) (p := p0) (fun i => (pC i).le)]
        exact nosemi d hd
      filter_upwards [ev_not_of_closed hcl h0] with p hp _ h
      exact hp h
    · exact Eventually.of_forall fun _ h => absurd h hd
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (g1.and (g2.and (g9.and (g3.and
    (g4.and (g6.and (g7.and g8)))))))
  obtain ⟨φ, hφq, hφ⟩ := exists_rat_map p0 (half_pos hδ)
  set p' : Ix m n l → ℝ := fun ix => (φ (p0 ix) : ℝ) with hp'
  have hdist : dist p' p0 < δ := (dist_pi_lt_iff hδ).2 fun ix => by
    rw [Real.dist_eq]; linarith [hφ ix]
  obtain ⟨⟨q1A, q1B, q1C⟩, ⟨q2A, q2B, q2C⟩, q9, ⟨q3A, q3B, q3C⟩, q4, ⟨q6A, q6B, q6C⟩, q7, q8⟩ :=
    hball hdist
  have cA' : clip pℓA p' = pℓA p' := clip_eq fun i => (q1A i).le
  have cB' : clip pℓB p' = pℓB p' := clip_eq fun i => (q1B i).le
  have cC' : clip pℓC p' = pℓC p' := clip_eq fun i => (q1C i).le
  rw [cA'] at q3A q6A q7 q8
  rw [cB'] at q3B q6B q7 q8
  rw [cC'] at q3C q6C q7 q8
  have hφ1 : φ 1 = 1 := by have := hφq 1; simpa using this
  have hφsum : ∀ {k : ℕ} (f : Fin k → ℝ), (∑ i, f i = 1) → ∑ i, φ (f i) = 1 := by
    intro k f hf; rw [← map_sum, hf, hφ1]
  refine ⟨fun i => φ (cA i), fun i => φ (ℓA i), fun i => φ (cB i), fun i => φ (ℓB i),
    fun i => φ (cC i), fun i => φ (ℓC i), ⟨fun i => φ (cA i), fun i => φ (ℓA i),
      fun i => ⟨(q1A i).le, fun _ => q1A i⟩, q3A, rfl⟩,
    ⟨fun i => φ (cB i), fun i => φ (ℓB i), fun i => ⟨(q1B i).le, fun _ => q1B i⟩, q3B, rfl⟩,
    ⟨fun i => φ (cC i), fun i => φ (ℓC i), fun i => ⟨(q1C i).le, fun _ => q1C i⟩, q3C, rfl⟩,
    fun i => Rat.cast_pos.1 (q1A i), fun i => Rat.cast_pos.1 (q1B i),
    fun i => Rat.cast_pos.1 (q1C i), hφsum ℓA sA, hφsum ℓB sB, hφsum ℓC sC, ?_,
    aper_of_torsion hm _ _ q1A q2A q3A q6A, aper_of_torsion hn _ _ q1B q2B q3B q6B,
    aper_of_torsion hl _ _ q1C q2C q3C q6C, q7, ?_⟩
  · -- avoidance
    apply openArcs_avoid_of (by norm_num)
    intro i j k
    refine ⟨z i j k, ?_, ?_⟩
    · rcases (hz i j k).1.lt_or_eq with h | h
      · exact ((q4 i j k).1 h).le
      · have : (φ (cA i) : ℝ) + φ (cB j) + φ (cC k) = (z i j k : ℝ) * 4 := by
          have e1 : cA i + cB j + cC k = (((z i j k * 4 : ℤ) : ℚ) : ℝ) := by push_cast; linarith
          have := congrArg (fun x => (φ x : ℝ)) e1
          simp only [map_add, Rat.cast_add, hφq] at this
          rw [this]; push_cast; ring
        exact this.ge
    · rcases (hz i j k).2.lt_or_eq with h | h
      · exact ((q4 i j k).2 h).le
      · have : (φ (cA i) : ℝ) + φ (ℓA i) + ((φ (cB j) : ℝ) + φ (ℓB j)) +
            ((φ (cC k) : ℝ) + φ (ℓC k)) = ((z i j k : ℝ) + 1) * 4 := by
          have e1 : cA i + ℓA i + (cB j + ℓB j) + (cC k + ℓC k) =
              ((((z i j k + 1) * 4 : ℤ) : ℚ) : ℝ) := by push_cast; linarith
          have := congrArg (fun x => (φ x : ℝ)) e1
          simp only [map_add, Rat.cast_add, hφq] at this
          rw [this]; push_cast; ring
        exact this.le
  · -- no semicircle multiplier
    intro d hd ⟨h1, h2, h3⟩
    by_cases hdD : d ∈ Finset.range (D0 + 1)
    · exact q8 d hdD hd ⟨h1, h2, h3⟩
    · have hdD' : (D0 : ℝ) + 1 ≤ d := by
        have : D0 + 1 ≤ d := by simpa using hdD
        exact_mod_cast this
      have h4 : 4 / ℓmin ≤ D0 := Nat.le_ceil _
      have hi0 : (0 : ℕ) < m := hm
      set i0 : Fin m := ⟨0, hm⟩
      have hlong : 2 < (d : ℝ) * pℓA p' i0 := by
        have := q9 i0
        have hle := hℓle i0
        have : 4 / ℓmin < d := by linarith
        rw [div_lt_iff₀ hℓmin] at this
        nlinarith
      refine not_inArc_of_long (c := d * pcA p' i0) hlong ?_ h1
      show _ ⊆ dil d (UA (pcA p') (pℓA p'))
      rw [dil_iUnion_arc d _ _ (fun i => (q1A i).le)]
      exact subset_iUnion (fun i => arc (4:ℝ) (d * pcA p' i) (d * pℓA p' i)) i0

end BridgePlan.Contact

-- ===== formerly `Contact/Left.lean` =====
/-!
# Contact weights for any locally optimal triple; left contacts (paper (Q7))

`LocOpt` is the local optimality property of a circle model (the field `locallyOptimal`) for any
three sets. `opt_of_locOpt` repeats `opt_of_circleModel` for such sets, `locOpt_neg` shows the
property passes to the negated sets, and `exists_left_contact_weights` is the contact measure of the
negated cores: right contacts of `-A i` are the negatives of left contacts of `A i`.
-/

open Set MeasureTheory Filter Topology Finset
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ} [hN : Fact (0 < N)]

/-- local optimality of three sets (as in `CircleModel.locallyOptimal`) -/
def LocOpt (N : ℝ) [Fact (0 < N)] (α : ℝ) (A : Fin 3 → Set (AddCircle N)) : Prop :=
  ∃ ρ > 0, ∀ V : Fin 3 → Set (AddCircle N), (∀ i, IsOpen (V i)) →
    (0 : AddCircle N) ∉ V 0 + V 1 + V 2 →
    (∀ i, volume (symmDiff (V i) (A i)) < ENNReal.ofReal ρ) →
    let g : Fin 3 → ℝ := fun i => (volume (V i)).toReal - (volume (A i)).toReal
    ¬ (0 < g 0 + g 1 + g 2 ∧ ∀ i, Constrained α i → 0 < g 0 + g 1 + g 2 + g i)

theorem opt_of_locOpt (A : Fin 3 → Set (AddCircle N)) (cnt : Fin 3 → ℕ) (α : ℝ)
    (havoidA : (0 : AddCircle N) ∉ interior (A 0) + interior (A 1) + interior (A 2))
    (hopt0 : LocOpt N α A) (s e : Fin 3 → ℕ → ℝ)
    (hs : ∀ i, Sorted N (cnt i) (s i) (e i))
    (hA : ∀ i, A i = sunion N (cnt i) (s i) (e i)) :
    Opt (T := RContact (N := N) cnt e) (fun t => t.1) (Constrained α) := by
  intro x hx ⟨hpos, hcon⟩
  let v : Fin 3 → ℕ → ℝ := fun i k => if hk : k < cnt i then x ⟨i, ⟨k, hk⟩⟩ else 0
  have hvx : ∀ i (k : Fin (cnt i)), v i k = x ⟨i, k⟩ := fun i k => by simp [v, k.2]
  have havoid : (0 : AddCircle N) ∉ sounion N (cnt 0) (s 0) (e 0) +
      sounion N (cnt 1) (s 1) (e 1) + sounion N (cnt 2) (s 2) (e 2) := by
    have h := havoidA
    rwa [hA 0, hA 1, hA 2, (hs 0).interior_sunion, (hs 1).interior_sunion,
      (hs 2).interior_sunion] at h
  have hv : ∀ k : (i : Fin 3) → Fin (cnt i), ((∑ i, e i (k i) : ℝ) : AddCircle N) = 0 →
      ∑ i, v i (k i) ≤ 0 := by
    intro k hk
    have := hx ⟨k, hk⟩
    simpa only [hvx] using this
  obtain ⟨ρ, hρ, hopt⟩ := hopt0
  set B : ℝ := ∑ i : Fin 3, ∑ k : Fin (cnt i), |v i k| + 1
  have hB : 0 < B := by positivity
  obtain ⟨τ, ⟨hsort, hav'⟩, hτ, hτB⟩ :=
    ((motion hs havoid v hv).and (ev_pos.and (ev_mul_lt (B := B) hρ))).exists
  set e' : Fin 3 → ℕ → ℝ := fun i k => e i k + τ * v i k
  apply hopt (fun i => sounion N (cnt i) (s i) (e' i)) (fun i => isOpen_sounion) hav'
  · intro i
    rw [hA i]
    refine (volume_symmDiff_le _ _ _).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff hρ]
    have h1 : ∑ k : Fin (cnt i), |e' i k - e i k| = τ * ∑ k : Fin (cnt i), |v i k| := by
      simp only [e', add_sub_cancel_left, abs_mul, abs_of_pos hτ, Finset.mul_sum]
    rw [h1]
    have h2 : ∑ k : Fin (cnt i), |v i k| ≤ B := by
      have := Finset.single_le_sum (f := fun i : Fin 3 => ∑ k : Fin (cnt i), |v i k|)
        (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ i)
      simp only [B]; linarith
    nlinarith
  · -- the gains are `τ` times the sides of `x`
    have hg : ∀ i, (@volume _ (@AddCircle.measureSpace N hN)
        (sounion N (cnt i) (s i) (e' i))).toReal -
        (@volume _ (@AddCircle.measureSpace N hN) (A i)).toReal = τ * side x i := by
      intro i
      rw [(hsort i).volume_sounion, hA i, (hs i).volume_sunion,
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => by linarith [(hsort i).lt_se k k.2]),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => by linarith [(hs i).lt_se k k.2]),
        ← Finset.sum_sub_distrib]
      simp only [side, Finset.mul_sum, ← hvx]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [hg]
    refine ⟨?_, fun i hi => ?_⟩
    · have := mul_pos hτ hpos
      simpa [Fin.sum_univ_three, mul_add] using this
    · have := mul_pos hτ (hcon i hi)
      simpa [Fin.sum_univ_three, mul_add] using this

lemma neg_symmDiff' (X Y : Set (AddCircle N)) : -(symmDiff X Y) = symmDiff (-X) (-Y) := rfl

lemma interior_neg' (X : Set (AddCircle N)) : interior (-X) = -(interior X) := by
  rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
  exact ((Homeomorph.neg (AddCircle N)).image_interior X).symm

lemma zero_mem_neg_sum {X Y Z : Set (AddCircle N)} :
    (0 : AddCircle N) ∈ -X + -Y + -Z ↔ (0 : AddCircle N) ∈ X + Y + Z := by
  have h : -X + -Y + -Z = -(X + Y + Z) := by rw [neg_add_rev, neg_add_rev]; ac_rfl
  rw [h, Set.mem_neg, neg_zero]

lemma locOpt_neg {α : ℝ} {A : Fin 3 → Set (AddCircle N)} (h : LocOpt N α A) :
    LocOpt N α (fun i => -A i) := by
  obtain ⟨ρ, hρ, hopt⟩ := h
  refine ⟨ρ, hρ, fun V hV h0 hsd => ?_⟩
  have := hopt (fun i => -V i) (fun i => (hV i).neg) (by rwa [zero_mem_neg_sum])
    (fun i => by
      have := hsd i
      rwa [← volume_neg, neg_symmDiff', neg_neg] at this)
  simpa only [volume_neg] using this

variable {F : FailSeq}

/-- **Left contacts** (paper (Q7)): sorted forms of the negated cores and a nonnegative measure on
their right contacts (the negatives of the left contacts of the cores) with uniform marginals
`1 + θ i`. -/
theorem exists_left_contact_weights (M : CircleModel F) :
    ∃ (s e : Fin 3 → ℕ → ℝ), (∀ i, Sorted M.N (M.cnt i) (s i) (e i)) ∧
      (∀ i, -M.A i = sunion M.N (M.cnt i) (s i) (e i)) ∧
      ∃ (lam : RContact (N := M.N) M.cnt e → ℝ) (θ : Fin 3 → ℝ), (∀ t, 0 ≤ lam t) ∧
        (∀ i, 0 ≤ θ i) ∧ θ 0 + θ 1 + θ 2 ≤ 1 ∧ (∀ i, ¬ Constrained M.α i → θ i = 0) ∧
        ∀ i (j : Fin (M.cnt i)),
          ∑ t ∈ univ.filter (fun t : RContact (N := M.N) M.cnt e => t.1 i = j), lam t = 1 + θ i := by
  have : Fact (0 < M.N) := ⟨M.Npos⟩
  have hsorted : ∀ i, ∃ s e : ℕ → ℝ, Sorted M.N (M.cnt i) s e ∧ -M.A i = sunion M.N (M.cnt i) s e := by
    intro i
    obtain ⟨c, ℓ, hℓ, hdis, hAi⟩ := M.arcs i
    have harc : IsArcUnion M.N (-M.A i) (M.cnt i) true := by
      refine ⟨fun k => -(c k + ℓ k), ℓ, hℓ, fun j k hjk => ?_, ?_⟩
      · show Disjoint (arc M.N (-(c j + ℓ j)) (ℓ j)) (arc M.N (-(c k + ℓ k)) (ℓ k))
        rw [← neg_arc, ← neg_arc, ← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
        exact (Set.disjoint_image_iff neg_injective).2 (hdis hjk)
      · rw [hAi, Set.iUnion_neg]; exact iUnion_congr fun k => neg_arc _ _
    obtain ⟨h1, h2⟩ := core_volume_lt M i
    exact sorted_of_isArcUnion harc (by rwa [volume_neg]) (by rwa [volume_neg])
  choose s e hs hA using hsorted
  have havoid : (0 : AddCircle M.N) ∉ interior (-M.A 0) + interior (-M.A 1) + interior (-M.A 2) := by
    rw [interior_neg', interior_neg', interior_neg', zero_mem_neg_sum]; exact M.avoid
  have hlo : LocOpt M.N M.α M.A := M.locallyOptimal
  exact ⟨s, e, hs, hA, exists_weights _ _ (opt_of_locOpt (fun i => -M.A i) M.cnt M.α havoid
    (locOpt_neg hlo) s e hs hA)⟩

end BridgePlan.Contact
