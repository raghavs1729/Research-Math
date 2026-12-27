import P.Bridge.Contact.Rational
import P.Bridge.Contact.ClassArith
import P.Kneser.Kneser

-- ===== formerly `Contact/Class2.lean` =====
/-!
# 6.4, Step 2 of Lemma classify: the colors of maximal length

On `Cells` (equality case): every color has length at most `T = a + b` (`a`, `b` the largest row and
column lengths); a largest row plus a largest column fills a color of length `T` starting at the sum
of their starts; the colors of length `T` correspond to `X + Y` (`X`, `Y` the starts of the largest
rows and columns), and there are at most `P u` and at most `Q v` of them.
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ} [hN : Fact (0 < N)] (Cs : Cells N)

namespace Cells

/-- row and column lengths -/
def lr (r : Fin Cs.m) : ℝ := Cs.er r - Cs.sr r
def lc (c : Fin Cs.n) : ℝ := Cs.ec c - Cs.sc c

lemma lr_pos (r : Fin Cs.m) : 0 < Cs.lr r := by simp only [lr]; linarith [Cs.hr.lt_se r r.2]
lemma lc_pos (c : Fin Cs.n) : 0 < Cs.lc c := by simp only [lc]; linarith [Cs.hc.lt_se c c.2]
lemma lr_le (r : Fin Cs.m) : Cs.lr r ≤ 1 := by
  have := Finset.single_le_sum (f := Cs.lr) (fun r _ => (Cs.lr_pos r).le) (Finset.mem_univ r)
  have h := Cs.lenr; simp only [lr] at this h ⊢; linarith
lemma lc_le (c : Fin Cs.n) : Cs.lc c ≤ 1 := by
  have := Finset.single_le_sum (f := Cs.lc) (fun c _ => (Cs.lc_pos c).le) (Finset.mem_univ c)
  have h := Cs.lenc; simp only [lc] at this h ⊢; linarith

lemma m_pos : 0 < Cs.m := Cs.hr.pos
lemma n_pos : 0 < Cs.n := Cs.hc.pos

/-- largest row and column lengths -/
noncomputable def a : ℝ := univ.sup' ⟨⟨0, Cs.m_pos⟩, mem_univ _⟩ Cs.lr
noncomputable def b : ℝ := univ.sup' ⟨⟨0, Cs.n_pos⟩, mem_univ _⟩ Cs.lc

lemma lr_le_a (r : Fin Cs.m) : Cs.lr r ≤ Cs.a := Finset.le_sup' _ (mem_univ r)
lemma lc_le_b (c : Fin Cs.n) : Cs.lc c ≤ Cs.b := Finset.le_sup' _ (mem_univ c)
lemma exists_a : ∃ r, Cs.lr r = Cs.a := by
  obtain ⟨r, -, h⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, Cs.m_pos⟩, mem_univ _⟩ Cs.lr
  exact ⟨r, h.symm⟩
lemma exists_b : ∃ c, Cs.lc c = Cs.b := by
  obtain ⟨c, -, h⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, Cs.n_pos⟩, mem_univ _⟩ Cs.lc
  exact ⟨c, h.symm⟩

/-- every color carries a positive cell -/
lemma exists_pos_cell (q : Fin Cs.l) : ∃ r c, Cs.col r c = q ∧ 0 < Cs.W r c := by
  by_contra h
  push_neg at h
  have := Cs.colorSum q
  rw [Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => by
    split_ifs with hq
    · exact le_antisymm (h r c hq) (Cs.W_nonneg r c)
    · rfl] at this
  norm_num at this

/-- every color has length at most `T = a + b` -/
lemma g_le (q : Fin Cs.l) : Cs.g q ≤ Cs.a + Cs.b := by
  obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
  rw [Cs.fill r c hW]
  exact add_le_add (Cs.lr_le_a r) (Cs.lc_le_b c)

end Cells

/-- an arc inside an arc of at most its length (and less than `N / 2`) has the same start -/
lemma start_eq_of_subset {x z T g : ℝ} (hT : 0 ≤ T) (hTN : 2 * T < N) (hg : g ≤ T)
    (h : arc N x T ⊆ arc N z g) : ((x : ℝ) : AddCircle N) = z ∧ g = T := by
  have hNp : (0 : ℝ) < N := hN.out
  obtain ⟨y, hy, hyx⟩ := h (mem_arc_self x T hT)
  obtain ⟨y', hy', hyx'⟩ := h ⟨x + T, ⟨by linarith, le_rfl⟩, rfl⟩
  have hyy : ((y' : ℝ) : AddCircle N) = ((y + T : ℝ) : AddCircle N) := by
    rw [hyx', AddCircle.coe_add, AddCircle.coe_add, hyx]
  have := eq_of_coe_eq hNp hyy (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2])
  have hyz : y = z := by linarith [hy.1, hy.2, hy'.1, hy'.2]
  refine ⟨by rw [← hyx, hyz], ?_⟩
  linarith [hy'.2, hy.1]

namespace Cells

variable (hN4 : 4 < N)
include hN4

/-- a largest row plus a largest column fills a color of length `T`, starting at the sum of the
starts -/
lemma max_cell (r : Fin Cs.m) (c : Fin Cs.n) (hr : Cs.lr r = Cs.a) (hc : Cs.lc c = Cs.b) :
    Cs.g (Cs.col r c) = Cs.a + Cs.b ∧
      ((Cs.z (Cs.col r c) : ℝ) : AddCircle N) = ((Cs.sr r + Cs.sc c : ℝ) : AddCircle N) := by
  have h := Cs.cellSub r c
  have hT : Cs.lr r + Cs.lc c = Cs.a + Cs.b := by rw [hr, hc]
  simp only [lr, lc] at hT
  rw [hT] at h
  have p1 := Cs.lr_pos r
  have p2 := Cs.lc_pos c
  have p3 := Cs.lr_le r
  have p4 := Cs.lc_le c
  rw [hr] at p1 p3
  rw [hc] at p2 p4
  obtain ⟨h1, h2⟩ := start_eq_of_subset (by linarith) (by linarith) (Cs.g_le _) h
  exact ⟨h2, h1.symm⟩

/-- rows of maximal length, columns of maximal length -/
noncomputable def Rmax : Finset (Fin Cs.m) := univ.filter fun r => Cs.lr r = Cs.a
noncomputable def Cmax : Finset (Fin Cs.n) := univ.filter fun c => Cs.lc c = Cs.b
/-- their starts -/
noncomputable def X : Finset (AddCircle N) :=
  Cs.Rmax.image fun r : Fin Cs.m => ((Cs.sr r : ℝ) : AddCircle N)
noncomputable def Y : Finset (AddCircle N) :=
  Cs.Cmax.image fun c : Fin Cs.n => ((Cs.sc c : ℝ) : AddCircle N)
/-- colors of maximal length -/
noncomputable def CT : Finset (Fin Cs.l) := univ.filter fun q => Cs.g q = Cs.a + Cs.b

omit hN4 in
lemma card_X : Cs.X.card = Cs.Rmax.card :=
  Finset.card_image_of_injective _ Cs.hr.inj_lefts
omit hN4 in
lemma card_Y : Cs.Y.card = Cs.Cmax.card :=
  Finset.card_image_of_injective _ Cs.hc.inj_lefts

omit hN4 in
/-- a positive cell in a color of length `T` consists of a largest row and a largest column -/
lemma max_of_pos (r : Fin Cs.m) (c : Fin Cs.n) (hW : 0 < Cs.W r c)
    (hT : Cs.g (Cs.col r c) = Cs.a + Cs.b) : Cs.lr r = Cs.a ∧ Cs.lc c = Cs.b := by
  have h := Cs.fill r c hW
  rw [hT] at h
  have h1 := Cs.lr_le_a r
  have h2 := Cs.lc_le_b c
  simp only [lr, lc] at h1 h2 ⊢
  constructor <;> linarith

/-- the colors of length `T` correspond to `X + Y` -/
lemma card_CT : Cs.CT.card = (Cs.X + Cs.Y).card := by
  classical
  have hinj : Set.InjOn (fun q : Fin Cs.l => ((Cs.z q : ℝ) : AddCircle N)) Cs.CT := by
    intro q _ q' _ hqq
    by_contra hne
    have m1 : ((Cs.z q : ℝ) : AddCircle N) ∈ arc N (Cs.z q) (Cs.g q) := mem_arc_self _ _ (Cs.gpos q).le
    have m2 : ((Cs.z q : ℝ) : AddCircle N) ∈ arc N (Cs.z q') (Cs.g q') := by
      simp only at hqq; rw [hqq]; exact mem_arc_self _ _ (Cs.gpos q').le
    exact Set.disjoint_left.1 (Cs.gdis hne) m1 m2
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext x
  simp only [Finset.mem_image, CT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_add,
    X, Y, Rmax, Cmax]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
    obtain ⟨hr, hc⟩ := Cs.max_of_pos r c hW hq
    refine ⟨_, ⟨r, hr, rfl⟩, _, ⟨c, hc, rfl⟩, ?_⟩
    rw [(Cs.max_cell hN4 r c hr hc).2, AddCircle.coe_add]
  · rintro ⟨_, ⟨r, hr, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := Cs.max_cell hN4 r c hr hc
    exact ⟨Cs.col r c, h1, by rw [h2, AddCircle.coe_add]⟩

omit hN4 in
/-- there are at most `P u` colors of length `T` -/
lemma card_CT_le_P : (Cs.CT.card : ℝ) ≤ Cs.P * Cs.Rmax.card := by
  classical
  have e1 : (Cs.CT.card : ℝ) = ∑ r, ∑ c, (if Cs.col r c ∈ Cs.CT then Cs.W r c else 0) := by
    have : (Cs.CT.card : ℝ) = ∑ q ∈ Cs.CT, ∑ r, ∑ c, (if Cs.col r c = q then Cs.W r c else 0) := by
      rw [Finset.sum_congr rfl fun q _ => Cs.colorSum q]; simp
    rw [this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_eq]
  rw [e1]
  calc ∑ r, ∑ c, (if Cs.col r c ∈ Cs.CT then Cs.W r c else 0)
      ≤ ∑ r ∈ Cs.Rmax, ∑ c, Cs.W r c := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun r => Cs.lr r = Cs.a)]
        have h0 : ∑ r ∈ univ.filter (fun r => ¬ Cs.lr r = Cs.a),
            ∑ c, (if Cs.col r c ∈ Cs.CT then Cs.W r c else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun c _ => ?_
          split_ifs with hq
          · rcases (Cs.W_nonneg r c).lt_or_eq with hW | hW
            · exact absurd (Cs.max_of_pos r c hW (by simpa [CT] using hq)).1
                (Finset.mem_filter.1 hr).2
            · exact hW.symm
          · rfl
        rw [h0, add_zero]
        exact Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => by
          split_ifs
          · exact le_rfl
          · exact Cs.W_nonneg r c
    _ = Cs.P * Cs.Rmax.card := by
        rw [Finset.sum_congr rfl fun r _ => Cs.rowSum r]; simp [mul_comm]

omit hN4 in
lemma card_CT_le_Q : (Cs.CT.card : ℝ) ≤ Cs.Q * Cs.Cmax.card := by
  classical
  have e1 : (Cs.CT.card : ℝ) = ∑ c, ∑ r, (if Cs.col r c ∈ Cs.CT then Cs.W r c else 0) := by
    have : (Cs.CT.card : ℝ) = ∑ q ∈ Cs.CT, ∑ r, ∑ c, (if Cs.col r c = q then Cs.W r c else 0) := by
      rw [Finset.sum_congr rfl fun q _ => Cs.colorSum q]; simp
    rw [this, Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite_eq]
  rw [e1]
  calc ∑ c, ∑ r, (if Cs.col r c ∈ Cs.CT then Cs.W r c else 0)
      ≤ ∑ c ∈ Cs.Cmax, ∑ r, Cs.W r c := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun c => Cs.lc c = Cs.b)]
        have h0 : ∑ c ∈ univ.filter (fun c => ¬ Cs.lc c = Cs.b),
            ∑ r, (if Cs.col r c ∈ Cs.CT then Cs.W r c else 0) = 0 := by
          refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun r _ => ?_
          split_ifs with hq
          · rcases (Cs.W_nonneg r c).lt_or_eq with hW | hW
            · exact absurd (Cs.max_of_pos r c hW (by simpa [CT] using hq)).2
                (Finset.mem_filter.1 hc).2
            · exact hW.symm
          · rfl
        rw [h0, add_zero]
        exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun r _ => by
          split_ifs
          · exact le_rfl
          · exact Cs.W_nonneg r c
    _ = Cs.Q * Cs.Cmax.card := by
        rw [Finset.sum_congr rfl fun c _ => Cs.colSum c]; simp [mul_comm]

open Classical in
/-- **Steps 2–3**: Kneser for `X + Y` and the arithmetic. `H` is the stabilizer of `X + Y`; `X, Y`
meet `i, j` cosets of `H`; `(i, j) ∈ {1, 2}²`, and outside `(1, 1)` equality holds throughout. -/
theorem kneser_step (hPQ : Cs.Q ≤ Cs.P) :
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i ≤ 2 ∧ j ≤ 2 ∧
      (Cs.X + (Cs.X + Cs.Y).addStab).card = i * (Cs.X + Cs.Y).addStab.card ∧
      (Cs.Y + (Cs.X + Cs.Y).addStab).card = j * (Cs.X + Cs.Y).addStab.card ∧
      ((i, j) ≠ (1, 1) → (i, j) ≠ (2, 1) ∧
        (Cs.X.card : ℝ) = i * (Cs.X + Cs.Y).addStab.card ∧
        (Cs.Y.card : ℝ) = j * (Cs.X + Cs.Y).addStab.card ∧
        ((Cs.X + Cs.Y).card : ℝ) = Cs.P * Cs.X.card ∧
        ((Cs.X + Cs.Y).card : ℝ) = Cs.Q * Cs.Y.card) := by
  set H := (Cs.X + Cs.Y).addStab
  obtain ⟨r0, hr0⟩ := Cs.exists_a
  obtain ⟨c0, hc0⟩ := Cs.exists_b
  have hXne : Cs.X.Nonempty := ⟨_, Finset.mem_image_of_mem _ (show r0 ∈ Cs.Rmax by simp [Rmax, hr0])⟩
  have hYne : Cs.Y.Nonempty := ⟨_, Finset.mem_image_of_mem _ (show c0 ∈ Cs.Cmax by simp [Cmax, hc0])⟩
  have hXYne : (Cs.X + Cs.Y).Nonempty := hXne.add hYne
  have hHne : H.Nonempty := Finset.addStab_nonempty hXYne
  have hh : 1 ≤ H.card := Finset.card_pos.2 hHne
  obtain ⟨i, hi⟩ := Finset.card_addStab_dvd hXYne Cs.X
  obtain ⟨j, hj⟩ := Finset.card_addStab_dvd hXYne Cs.Y
  have hXH : Cs.X ⊆ Cs.X + H := Finset.subset_add_addStab hXYne
  have hYH : Cs.Y ⊆ Cs.Y + H := Finset.subset_add_addStab hXYne
  have hu1 : 1 ≤ Cs.X.card := Finset.card_pos.2 hXne
  have hv1 : 1 ≤ Cs.Y.card := Finset.card_pos.2 hYne
  have hui : Cs.X.card ≤ H.card * i := hi ▸ Finset.card_le_card hXH
  have hvj : Cs.Y.card ≤ H.card * j := hj ▸ Finset.card_le_card hYH
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0] at hui; omega
    · exact h0
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0] at hvj; omega
    · exact h0
  have hkn := Finset.add_kneser Cs.X Cs.Y
  rw [hi, hj] at hkn
  have hCT := Cs.card_CT hN4
  have hP := Cs.card_CT_le_P
  have hQ := Cs.card_CT_le_Q
  rw [hCT, ← Cs.card_X] at hP
  rw [hCT, ← Cs.card_Y] at hQ
  have hS : ((i : ℝ) + j - 1) * H.card ≤ ((Cs.X + Cs.Y).card : ℝ) := by
    have : (H.card * i + H.card * j : ℝ) ≤ (Cs.X + Cs.Y).card + H.card := by exact_mod_cast hkn
    nlinarith
  obtain ⟨⟨hi2, hj2⟩, heq⟩ := kneser_arith (u := Cs.X.card) (v := Cs.Y.card) (P := Cs.P)
    (Q := Cs.Q) hi1 hj1 hh (by exact_mod_cast hu1) (by exact_mod_cast hv1)
    (by rw [mul_comm]; exact_mod_cast hui) (by rw [mul_comm]; exact_mod_cast hvj) Cs.PQ
    (hS.trans hP) (hS.trans hQ)
  refine ⟨i, j, hi1, hj1, hi2, hj2, by rw [hi, mul_comm], by rw [hj, mul_comm], fun hne => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := heq hne
  have e5 : ((Cs.X + Cs.Y).card : ℝ) = Cs.P * Cs.X.card := le_antisymm hP (e3 ▸ hS)
  have e6 : ((Cs.X + Cs.Y).card : ℝ) = Cs.Q * Cs.Y.card := le_antisymm hQ (e4 ▸ hS)
  refine ⟨fun h21 => ?_, e1, e2, e5, e6⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h21
  -- `P · 2h = Q · h`, impossible with `Q ≤ P`, `h ≥ 1`
  have : Cs.P * (2 * H.card) = Cs.Q * (1 * H.card) := by
    have a : ((2 : ℕ) : ℝ) * H.card = 2 * H.card := by push_cast; ring
    have b : ((1 : ℕ) : ℝ) * H.card = 1 * H.card := by push_cast; ring
    rw [← a, ← b, ← e1, ← e2, ← e5, ← e6]
  have hh' : (1 : ℝ) ≤ H.card := by exact_mod_cast hh
  nlinarith [Cs.oneQ]

end Cells

end BridgePlan.Contact

-- ===== formerly `Contact/Class4.lean` =====
/-!
# 6.4, Step 4 of Lemma classify: the containment principle

Base rows `BR`, base columns `BC`, a family `Zf` of colors with union `Z`. If (a) every positive cell
with a base row or a base column has its color in `Zf`, (b) non-base rows (columns) are strictly
shorter than every base row (column), and (c) base rows lie in `DA = {x | x + J ⊆ Z for every base
column J}`, base columns in `DB`, and `DA + DB ⊆ Z`, then every row lies in `DA`, every column in
`DB`, and every color is in `Zf`.
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ} [hN : Fact (0 < N)] (Cs : Cells N)

namespace Cells

/-- the row and column arcs, the colors -/
def Ir (r : Fin Cs.m) : Set (AddCircle N) := arc N (Cs.sr r) (Cs.lr r)
def Jc (c : Fin Cs.n) : Set (AddCircle N) := arc N (Cs.sc c) (Cs.lc c)
def Kq (q : Fin Cs.l) : Set (AddCircle N) := arc N (Cs.z q) (Cs.g q)

variable (hN4 : 4 < N)
include hN4

lemma cell_sub (r : Fin Cs.m) (c : Fin Cs.n) : Cs.Ir r + Cs.Jc c ⊆ Cs.Kq (Cs.col r c) := by
  rw [Ir, Jc, arc_add_arc (Cs.lr_pos r).le (Cs.lc_pos c).le]
  exact Cs.cellSub r c

/-- a positive cell is its color -/
lemma cell_eq (r : Fin Cs.m) (c : Fin Cs.n) (hW : 0 < Cs.W r c) :
    Cs.Ir r + Cs.Jc c = Cs.Kq (Cs.col r c) := by
  have h := Cs.cell_sub hN4 r c
  rw [Ir, Jc, arc_add_arc (Cs.lr_pos r).le (Cs.lc_pos c).le, Kq, Cs.fill r c hW] at h ⊢
  exact arc_eq_of_subset (by linarith [Cs.lr_pos r, Cs.lc_pos c])
    (by linarith [Cs.lr_le r, Cs.lc_le c]) h

/-- the length of a color bounds the cells in it -/
lemma len_le (r : Fin Cs.m) (c : Fin Cs.n) : Cs.lr r + Cs.lc c ≤ Cs.g (Cs.col r c) := by
  have hv := measure_mono (μ := (volume : Measure (AddCircle N))) (Cs.cell_sub hN4 r c)
  rw [Ir, Jc, arc_add_arc (Cs.lr_pos r).le (Cs.lc_pos c).le, Kq,
    CirclePlan.volume_arc _ _ (by linarith [Cs.lr_pos r, Cs.lc_pos c])
      (by linarith [Cs.lr_le r, Cs.lc_le c]),
    CirclePlan.volume_arc _ _ (Cs.gpos _).le (Cs.glt _),
    ENNReal.ofReal_le_ofReal_iff (Cs.gpos _).le] at hv
  exact hv

omit hN4 in
/-- a color inside the union of a family of colors belongs to it -/
lemma mem_of_sub (Zf : Finset (Fin Cs.l)) (q : Fin Cs.l)
    (h : Cs.Kq q ⊆ ⋃ q' ∈ Zf, Cs.Kq q') : q ∈ Zf := by
  obtain ⟨q', hq', hx⟩ := mem_iUnion₂.1 (h (mem_arc_self _ _ (Cs.gpos q).le))
  by_contra hne
  have : q ≠ q' := fun e => hne (e ▸ hq')
  exact Set.disjoint_left.1 (Cs.gdis this) (mem_arc_self _ _ (Cs.gpos q).le) hx

/-- **the containment principle** -/
theorem containment (BR : Finset (Fin Cs.m)) (BC : Finset (Fin Cs.n)) (Zf : Finset (Fin Cs.l))
    (hBR : BR.Nonempty) (hBC : BC.Nonempty)
    (ha : ∀ r c, 0 < Cs.W r c → (r ∈ BR ∨ c ∈ BC) → Cs.col r c ∈ Zf)
    (hbR : ∀ r r', r ∉ BR → r' ∈ BR → Cs.lr r < Cs.lr r')
    (hbC : ∀ c c', c ∉ BC → c' ∈ BC → Cs.lc c < Cs.lc c')
    (hc1 : ∀ r ∈ BR, ∀ x ∈ Cs.Ir r, ∀ c ∈ BC, x +ᵥ Cs.Jc c ⊆ ⋃ q ∈ Zf, Cs.Kq q)
    (hc2 : ∀ c ∈ BC, ∀ y ∈ Cs.Jc c, ∀ r ∈ BR, y +ᵥ Cs.Ir r ⊆ ⋃ q ∈ Zf, Cs.Kq q)
    (hc3 : ∀ x y, (∀ c ∈ BC, x +ᵥ Cs.Jc c ⊆ ⋃ q ∈ Zf, Cs.Kq q) →
      (∀ r ∈ BR, y +ᵥ Cs.Ir r ⊆ ⋃ q ∈ Zf, Cs.Kq q) → x + y ∈ ⋃ q ∈ Zf, Cs.Kq q) :
    (∀ r, ∀ x ∈ Cs.Ir r, ∀ c ∈ BC, x +ᵥ Cs.Jc c ⊆ ⋃ q ∈ Zf, Cs.Kq q) ∧
    (∀ c, ∀ y ∈ Cs.Jc c, ∀ r ∈ BR, y +ᵥ Cs.Ir r ⊆ ⋃ q ∈ Zf, Cs.Kq q) ∧ ∀ q, q ∈ Zf := by
  classical
  set Z := ⋃ q ∈ Zf, Cs.Kq q
  set DA : Set (AddCircle N) := {x | ∀ c ∈ BC, x +ᵥ Cs.Jc c ⊆ Z}
  set DB : Set (AddCircle N) := {y | ∀ r ∈ BR, y +ᵥ Cs.Ir r ⊆ Z}
  -- a positive cell made of a row in `DA` and a column in `DB` has its color in `Zf`
  have key : ∀ r c, 0 < Cs.W r c → Cs.Ir r ⊆ DA → Cs.Jc c ⊆ DB → Cs.col r c ∈ Zf := by
    intro r c hW hr hc
    apply Cs.mem_of_sub Zf
    rw [← Cs.cell_eq hN4 r c hW]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hc3 x y (hr hx) (hc hy)
  -- a row not in `DA` meets a base column outside `Z`
  have hrow : ∀ r, ¬ Cs.Ir r ⊆ DA → ∃ c ∈ BC, Cs.col r c ∉ Zf := by
    intro r hr
    obtain ⟨x, hx, hxA⟩ := Set.not_subset.1 hr
    simp only [DA, Set.mem_setOf_eq, not_forall] at hxA
    obtain ⟨c, hc, hsub⟩ := hxA
    refine ⟨c, hc, fun hq => hsub ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mem_iUnion₂.2 ⟨_, hq, Cs.cell_sub hN4 r c ⟨x, hx, y, hy, rfl⟩⟩
  have hcol : ∀ c, ¬ Cs.Jc c ⊆ DB → ∃ r ∈ BR, Cs.col r c ∉ Zf := by
    intro c hc
    obtain ⟨y, hy, hyB⟩ := Set.not_subset.1 hc
    simp only [DB, Set.mem_setOf_eq, not_forall] at hyB
    obtain ⟨r, hr, hsub⟩ := hyB
    refine ⟨r, hr, fun hq => hsub ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion₂.2 ⟨_, hq, Cs.cell_sub hN4 r c ⟨x, hx, y, hy, add_comm _ _⟩⟩
  -- minimal base lengths
  obtain ⟨rs, hrs, hrsmin⟩ := BR.exists_min_image Cs.lr hBR
  obtain ⟨cs, hcs, hcsmin⟩ := BC.exists_min_image Cs.lc hBC
  -- the extremal argument
  have hall : (∀ r, Cs.Ir r ⊆ DA) ∧ ∀ c, Cs.Jc c ⊆ DB := by
    by_contra hneg
    set S : Finset (Fin Cs.m ⊕ Fin Cs.n) :=
      (univ.filter fun r => ¬ Cs.Ir r ⊆ DA).map Function.Embedding.inl ∪
        (univ.filter fun c => ¬ Cs.Jc c ⊆ DB).map Function.Embedding.inr
    have hS : S.Nonempty := by
      simp only [not_and_or, not_forall] at hneg
      rcases hneg with ⟨r, hr⟩ | ⟨c, hc⟩
      · exact ⟨Sum.inl r, Finset.mem_union_left _ (by simp [hr])⟩
      · exact ⟨Sum.inr c, Finset.mem_union_right _ (by simp [hc])⟩
    let val : Fin Cs.m ⊕ Fin Cs.n → ℝ := Sum.elim (fun r => Cs.lr r + Cs.lc cs)
      (fun c => Cs.lr rs + Cs.lc c)
    obtain ⟨w, hw, hwmax⟩ := S.exists_max_image val hS
    have hmemR : ∀ r, ¬ Cs.Ir r ⊆ DA → val (Sum.inl r) ≤ val w := fun r hr =>
      hwmax _ (Finset.mem_union_left _ (by simp [hr]))
    have hmemC : ∀ c, ¬ Cs.Jc c ⊆ DB → val (Sum.inr c) ≤ val w := fun c hc =>
      hwmax _ (Finset.mem_union_right _ (by simp [hc]))
    -- from a bad color of length at least `val w`, a contradiction
    have finish : ∀ q, q ∉ Zf → val w ≤ Cs.g q → False := by
      intro q hq hlen
      obtain ⟨r', c', rfl, hW⟩ := Cs.exists_pos_cell q
      have hr' : r' ∉ BR := fun h => hq (ha r' c' hW (Or.inl h))
      have hc' : c' ∉ BC := fun h => hq (ha r' c' hW (Or.inr h))
      have hg := Cs.fill r' c' hW
      by_cases hA : Cs.Ir r' ⊆ DA
      · by_cases hB : Cs.Jc c' ⊆ DB
        · exact hq (key r' c' hW hA hB)
        · have h1 := hmemC c' hB
          have h2 := hbR r' rs hr' hrs
          simp only [val, Sum.elim_inr, lr, lc] at h1 h2 hlen
          linarith
      · have h1 := hmemR r' hA
        have h2 := hbC c' cs hc' hcs
        simp only [val, Sum.elim_inl, lr, lc] at h1 h2 hlen
        linarith
    rcases w with r | c
    · have hr : ¬ Cs.Ir r ⊆ DA := by simpa [S] using hw
      obtain ⟨c, hc, hq⟩ := hrow r hr
      refine finish _ hq ?_
      have := Cs.len_le hN4 r c
      have := hcsmin c hc
      simp only [val, Sum.elim_inl]; linarith
    · have hc : ¬ Cs.Jc c ⊆ DB := by simpa [S] using hw
      obtain ⟨r, hr, hq⟩ := hcol c hc
      refine finish _ hq ?_
      have := Cs.len_le hN4 r c
      have := hrsmin r hr
      simp only [val, Sum.elim_inr]; linarith
  refine ⟨fun r x hx => hall.1 r hx, fun c y hy => hall.2 c hy, fun q => ?_⟩
  by_contra hq
  obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
  exact hq (key r c hW (hall.1 r) (hall.2 c))

end Cells

end BridgePlan.Contact

-- ===== formerly `Contact/ClassH.lean` =====
/-!
# Unions of translates of an arc by a finite subgroup (the `[s; c]` of Lemma classify)

`hset H σ c = ⋃ η ∈ H, η +ᵥ arc N σ c`. Sums: `hset H σ c + hset H σ' c' = hset H (σ + σ') (c + c')`
for a subgroup `H`. An arc inside an arc starts within the allowed range (paper (Arc1)).
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ}

/-- `[σ; c]`: the translates of the arc `σ + [0, c]` by `H` -/
def hset (H : Finset (AddCircle N)) (σ c : ℝ) : Set (AddCircle N) := ⋃ η ∈ H, η +ᵥ arc N σ c

lemma vadd_arc (η : AddCircle N) (σ c : ℝ) : ∃ σ' : ℝ, η +ᵥ arc N σ c = arc N σ' c := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective η
  refine ⟨e + σ, ?_⟩
  ext x
  simp only [Set.mem_vadd_set, arc, Set.mem_image, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨e + y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [AddCircle.coe_add]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y - e, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩, by
      rw [← AddCircle.coe_add]; congr 1; ring⟩

/-- a finite subgroup given as a finset -/
structure IsFinSub (H : Finset (AddCircle N)) : Prop where
  zero_mem : (0 : AddCircle N) ∈ H
  add_mem : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H
  neg_mem : ∀ x ∈ H, -x ∈ H

lemma hset_add {H : Finset (AddCircle N)} (hH : IsFinSub H) (σ σ' c c' : ℝ) (hc : 0 ≤ c)
    (hc' : 0 ≤ c') : hset H σ c + hset H σ' c' = hset H (σ + σ') (c + c') := by
  ext x
  simp only [hset, Set.mem_add, mem_iUnion₂, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨η, hη, u, hu, rfl⟩, _, ⟨η', hη', u', hu', rfl⟩, rfl⟩
    refine ⟨η + η', hH.add_mem _ hη _ hη', u + u', ?_, by abel⟩
    rw [← arc_add_arc hc hc']; exact Set.add_mem_add hu hu'
  · rintro ⟨η, hη, w, hw, rfl⟩
    rw [← arc_add_arc hc hc'] at hw
    obtain ⟨u, hu, u', hu', rfl⟩ := hw
    exact ⟨η + u, ⟨η, hη, u, hu, rfl⟩, u', ⟨0, hH.zero_mem, u', hu', zero_add _⟩, by abel⟩

/-- **(Arc1)**: an arc of length `ℓ` inside an arc of length `g < N` starts in the first `g − ℓ` -/
lemma start_mem_of_subset (hNp : 0 < N) {x z ℓ g : ℝ} (hℓ : 0 ≤ ℓ) (hg : g < N)
    (h : arc N x ℓ ⊆ arc N z g) : ((x : ℝ) : AddCircle N) ∈ arc N z (g - ℓ) := by
  obtain ⟨y, hy, hyx⟩ := h (mem_arc_self x ℓ hℓ)
  refine ⟨y, ⟨hy.1, ?_⟩, hyx⟩
  by_contra hlt
  push_neg at hlt
  -- a point of `x + [0, ℓ]` lands in the gap `(z + g, z + N)`
  set ε := min (y + ℓ - (z + g)) ((N - g) / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  set u := z + g + ε - y
  have hu0 : 0 ≤ u := by simp only [u]; linarith [hy.2]
  have huℓ : u ≤ ℓ := by simp only [u]; linarith [min_le_left (y + ℓ - (z + g)) ((N - g) / 2)]
  have hmem : ((x + u : ℝ) : AddCircle N) ∈ arc N z g := h ⟨x + u, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨w, hw, hwx⟩ := hmem
  have h2 : ((w : ℝ) : AddCircle N) = ((z + g + ε : ℝ) : AddCircle N) := by
    rw [hwx, AddCircle.coe_add, ← hyx, ← AddCircle.coe_add]; congr 1; simp only [u]; ring
  have := eq_of_coe_eq hNp h2 (by
    rw [abs_lt]; constructor <;> linarith [hw.1, hw.2, min_le_right (y + ℓ - (z + g)) ((N - g) / 2)])
  linarith [hw.2]

lemma arc_neg_len {σ c : ℝ} (hc : c < 0) : arc N σ c = ∅ := by
  ext x
  simp only [arc, Set.mem_image, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro y h1 h2; linarith

lemma hset_add_subset {H : Finset (AddCircle N)} (hH : IsFinSub H) (σ σ' c c' : ℝ) :
    hset H σ c + hset H σ' c' ⊆ hset H (σ + σ') (c + c') := by
  rcases lt_or_ge c 0 with hc | hc
  · simp [hset, arc_neg_len hc]
  rcases lt_or_ge c' 0 with hc' | hc'
  · simp [hset, arc_neg_len hc']
  exact (hset_add hH σ σ' c c' hc hc').le

lemma add_mem_hset {H : Finset (AddCircle N)} (hH : IsFinSub H) {σ σ' c c' : ℝ} {x y : AddCircle N}
    (hx : x ∈ hset H σ c) (hy : y ∈ hset H σ' c') : x + y ∈ hset H (σ + σ') (c + c') :=
  hset_add_subset hH σ σ' c c' (Set.add_mem_add hx hy)

lemma vadd_arc_sub_hset {H : Finset (AddCircle N)} {η : AddCircle N} (hη : η ∈ H) (σ c : ℝ) :
    η +ᵥ arc N σ c ⊆ hset H σ c :=
  subset_biUnion_of_mem (u := fun η => η +ᵥ arc N σ c) hη

/-- a point plus a moved arc inside a translate of an arc: (Arc1) in the `hset` form -/
lemma mem_hset_of_vadd_subset (hNp : 0 < N) {H : Finset (AddCircle N)} (hH : IsFinSub H)
    {x : AddCircle N} {σ ℓ τ g : ℝ} {η : AddCircle N} (hη : η ∈ H) (hℓ : 0 ≤ ℓ) (hg : g < N)
    (h : x +ᵥ arc N σ ℓ ⊆ η +ᵥ arc N τ g) : x ∈ hset H (τ - σ) (g - ℓ) := by
  obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective η
  have h1 : ((ξ : ℝ) : AddCircle N) +ᵥ arc N σ ℓ = arc N (ξ + σ) ℓ := by
    ext w; simp only [Set.mem_vadd_set, arc, Set.mem_image, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨ξ + y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [AddCircle.coe_add]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y - ξ, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩, by
        rw [← AddCircle.coe_add]; congr 1; ring⟩
  have h2 : ((e : ℝ) : AddCircle N) +ᵥ arc N τ g = arc N (e + τ) g := by
    ext w; simp only [Set.mem_vadd_set, arc, Set.mem_image, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨e + y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [AddCircle.coe_add]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨y - e, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩, by
        rw [← AddCircle.coe_add]; congr 1; ring⟩
  rw [h1, h2] at h
  obtain ⟨y, hy, hyx⟩ := start_mem_of_subset hNp hℓ hg h
  refine mem_iUnion₂.2 ⟨_, hη, ?_⟩
  refine ⟨((y - e - σ : ℝ) : AddCircle N), ⟨y - e - σ, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩, ?_⟩
  show ((e : ℝ) : AddCircle N) + ((y - e - σ : ℝ) : AddCircle N) = _
  rw [← AddCircle.coe_add]
  have : e + (y - e - σ) = y - σ := by ring
  rw [this, AddCircle.coe_sub, hyx, AddCircle.coe_add]; abel

end BridgePlan.Contact

-- ===== formerly `Contact/Class5.lean` =====
/-!
# 6.4, Step 5 of Lemma classify: two families of base rows against two

Base rows the translates by `H` of `x₀ + [0, a]` and `x₀ + t + [0, a − d]`, base columns those of
`y₀ + [0, b]` and `y₀ + t + [0, b − d]`, `Zf` the colors which are translates of
`x₀ + y₀ + k t + [0, T − k d]` (`k ≤ 2`). If (a), (b) of the containment principle hold, every color
is in `Zf`. (The domain `D_A` lies in `[x₀; a] ∪ [x₀+t; a−d] ∪ ([x₀+2t; a−2d] ∩ [x₀−t; a+d])`.)
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ} [hN : Fact (0 < N)] (Cs : Cells N)

namespace Cells

variable (hN4 : 4 < N)
include hN4

/-- an arc moved into the union of a family of colors lies in one of them -/
lemma in_one (Zf : Finset (Fin Cs.l)) (x : AddCircle N) (σ ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (h : x +ᵥ arc N σ ℓ ⊆ ⋃ q ∈ Zf, Cs.Kq q) : ∃ q ∈ Zf, x +ᵥ arc N σ ℓ ⊆ Cs.Kq q := by
  classical
  obtain ⟨σ', hσ'⟩ := vadd_arc x σ ℓ
  rw [hσ'] at h ⊢
  have hsub : arc N σ' ℓ ⊆ ⋃ q, (if q ∈ Zf then Cs.Kq q else ∅) := by
    intro w hw
    obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.1 (h hw)
    exact mem_iUnion.2 ⟨q, by simp [hq, hwq]⟩
  obtain ⟨q, hq⟩ := subset_one_of_preconnected (isPreconnected_arc _ _)
    ⟨_, mem_arc_self σ' ℓ hℓ⟩ (fun q => if q ∈ Zf then Cs.Kq q else ∅)
    (fun q => by split_ifs; exact isClosed_arc _ _; exact isClosed_empty)
    (fun q q' hqq => by
      show Disjoint (if q ∈ Zf then Cs.Kq q else ∅) (if q' ∈ Zf then Cs.Kq q' else ∅)
      split_ifs
      · exact Cs.gdis hqq
      all_goals simp) hsub
  by_cases hqZ : q ∈ Zf
  · exact ⟨q, hqZ, by simpa [hqZ] using hq⟩
  · simp only [hqZ, if_false] at hq
    exact absurd (hq (mem_arc_self σ' ℓ hℓ)) (by simp)

/-- **Step 5.** -/
theorem step5 {H : Finset (AddCircle N)} (hH : IsFinSub H) (x0 y0 t d : ℝ) (hd0 : 0 ≤ d)
    (hda : d ≤ Cs.a) (hdb : d ≤ Cs.b)
    (BR : Finset (Fin Cs.m)) (BC : Finset (Fin Cs.n))
    (hrows : ∀ r ∈ BR, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N x0 Cs.a ∨
      Cs.Ir r = η +ᵥ arc N (x0 + t) (Cs.a - d))
    (hcols : ∀ c ∈ BC, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N y0 Cs.b ∨
      Cs.Jc c = η +ᵥ arc N (y0 + t) (Cs.b - d))
    (hr0 : ∃ r ∈ BR, Cs.Ir r = arc N x0 Cs.a) (hr1 : ∃ r ∈ BR, Cs.Ir r = arc N (x0 + t) (Cs.a - d))
    (hc0 : ∃ c ∈ BC, Cs.Jc c = arc N y0 Cs.b) (hc1 : ∃ c ∈ BC, Cs.Jc c = arc N (y0 + t) (Cs.b - d))
    (Zf : Finset (Fin Cs.l))
    (hZ0 : hset H (x0 + y0) (Cs.a + Cs.b) ⊆ ⋃ q ∈ Zf, Cs.Kq q)
    (hZ1 : hset H (x0 + y0 + t) (Cs.a + Cs.b - d) ⊆ ⋃ q ∈ Zf, Cs.Kq q)
    (hZ2 : hset H (x0 + y0 + 2 * t) (Cs.a + Cs.b - 2 * d) ⊆ ⋃ q ∈ Zf, Cs.Kq q)
    (hshape : ∀ q ∈ Zf, ∃ η ∈ H, ∃ k : ℕ, k ≤ 2 ∧
      Cs.Kq q = η +ᵥ arc N (x0 + y0 + k * t) (Cs.a + Cs.b - k * d))
    (ha : ∀ r c, 0 < Cs.W r c → (r ∈ BR ∨ c ∈ BC) → Cs.col r c ∈ Zf)
    (hbR : ∀ r r', r ∉ BR → r' ∈ BR → Cs.lr r < Cs.lr r')
    (hbC : ∀ c c', c ∉ BC → c' ∈ BC → Cs.lc c < Cs.lc c') :
    ∀ q, q ∈ Zf := by
  have hNp : (0 : ℝ) < N := hN.out
  have hgN : ∀ k : ℕ, k ≤ 2 → Cs.a + Cs.b - k * d < N := by
    intro k _
    obtain ⟨r, hr⟩ := Cs.exists_a
    obtain ⟨c, hc⟩ := Cs.exists_b
    have := Cs.lr_le r; have := Cs.lc_le c
    have : (0 : ℝ) ≤ k * d := by positivity
    linarith
  set Z := ⋃ q ∈ Zf, Cs.Kq q
  have ha0 : 0 ≤ Cs.a := by obtain ⟨r, hr⟩ := Cs.exists_a; rw [← hr]; exact (Cs.lr_pos r).le
  have hb0 : 0 ≤ Cs.b := by obtain ⟨c, hc⟩ := Cs.exists_b; rw [← hc]; exact (Cs.lc_pos c).le
  -- an arc moved into `Z` gives a membership in an `hset`
  have locate : ∀ (x : AddCircle N) (σ ℓ : ℝ), 0 ≤ ℓ → x +ᵥ arc N σ ℓ ⊆ Z →
      ∃ k : ℕ, k ≤ 2 ∧ x ∈ hset H (x0 + y0 + k * t - σ) (Cs.a + Cs.b - k * d - ℓ) := by
    intro x σ ℓ hℓ hsub
    obtain ⟨q, hq, hsq⟩ := Cs.in_one hN4 Zf x σ ℓ hℓ hsub
    obtain ⟨η, hη, k, hk, hKq⟩ := hshape q hq
    rw [hKq] at hsq
    exact ⟨k, hk, mem_hset_of_vadd_subset hNp hH hη hℓ (hgN k hk) hsq⟩
  -- the domains
  have hDA : ∀ x, (∀ c ∈ BC, x +ᵥ Cs.Jc c ⊆ Z) →
      x ∈ hset H x0 Cs.a ∨ x ∈ hset H (x0 + t) (Cs.a - d) ∨
        (x ∈ hset H (x0 + 2 * t) (Cs.a - 2 * d) ∧ x ∈ hset H (x0 - t) (Cs.a + d)) := by
    intro x hx
    obtain ⟨c0, hc0B, hc0J⟩ := hc0
    obtain ⟨k, hk, hmem⟩ := locate x y0 Cs.b hb0 (hc0J ▸ hx c0 hc0B)
    interval_cases k
    · left; convert hmem using 2 <;> push_cast <;> ring
    · right; left; convert hmem using 2 <;> push_cast <;> ring
    · obtain ⟨c1, hc1B, hc1J⟩ := hc1
      obtain ⟨k', hk', hmem'⟩ := locate x (y0 + t) (Cs.b - d) (by linarith) (hc1J ▸ hx c1 hc1B)
      interval_cases k'
      · right; right
        exact ⟨by convert hmem using 2 <;> push_cast <;> ring,
          by convert hmem' using 2 <;> push_cast <;> ring⟩
      · left; convert hmem' using 2 <;> push_cast <;> ring
      · right; left; convert hmem' using 2 <;> push_cast <;> ring
  have hDB : ∀ y, (∀ r ∈ BR, y +ᵥ Cs.Ir r ⊆ Z) →
      y ∈ hset H y0 Cs.b ∨ y ∈ hset H (y0 + t) (Cs.b - d) ∨
        (y ∈ hset H (y0 + 2 * t) (Cs.b - 2 * d) ∧ y ∈ hset H (y0 - t) (Cs.b + d)) := by
    intro y hy
    obtain ⟨r0, hr0B, hr0I⟩ := hr0
    obtain ⟨k, hk, hmem⟩ := locate y x0 Cs.a ha0 (hr0I ▸ hy r0 hr0B)
    interval_cases k
    · left; convert hmem using 2 <;> push_cast <;> ring
    · right; left; convert hmem using 2 <;> push_cast <;> ring
    · obtain ⟨r1, hr1B, hr1I⟩ := hr1
      obtain ⟨k', hk', hmem'⟩ := locate y (x0 + t) (Cs.a - d) (by linarith) (hr1I ▸ hy r1 hr1B)
      interval_cases k'
      · right; right
        exact ⟨by convert hmem using 2 <;> push_cast <;> ring,
          by convert hmem' using 2 <;> push_cast <;> ring⟩
      · left; convert hmem' using 2 <;> push_cast <;> ring
      · right; left; convert hmem' using 2 <;> push_cast <;> ring
  -- sums landing in `Z`
  have toZ : ∀ {w : AddCircle N} {σ c : ℝ}, w ∈ hset H σ c →
      (σ = x0 + y0 ∧ c = Cs.a + Cs.b) ∨ (σ = x0 + y0 + t ∧ c = Cs.a + Cs.b - d) ∨
        (σ = x0 + y0 + 2 * t ∧ c = Cs.a + Cs.b - 2 * d) → w ∈ Z := by
    rintro w σ c hw (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hZ0 hw
    · exact hZ1 hw
    · exact hZ2 hw
  have rowmem : ∀ r ∈ BR, ∀ x ∈ Cs.Ir r, x ∈ hset H x0 Cs.a ∨ x ∈ hset H (x0 + t) (Cs.a - d) := by
    intro r hr x hx
    obtain ⟨η, hη, h | h⟩ := hrows r hr <;> rw [h] at hx
    · exact Or.inl (vadd_arc_sub_hset hη _ _ hx)
    · exact Or.inr (vadd_arc_sub_hset hη _ _ hx)
  have colmem : ∀ c ∈ BC, ∀ y ∈ Cs.Jc c, y ∈ hset H y0 Cs.b ∨ y ∈ hset H (y0 + t) (Cs.b - d) := by
    intro c hc y hy
    obtain ⟨η, hη, h | h⟩ := hcols c hc <;> rw [h] at hy
    · exact Or.inl (vadd_arc_sub_hset hη _ _ hy)
    · exact Or.inr (vadd_arc_sub_hset hη _ _ hy)
  have base_sum : ∀ x y, (x ∈ hset H x0 Cs.a ∨ x ∈ hset H (x0 + t) (Cs.a - d)) →
      (y ∈ hset H y0 Cs.b ∨ y ∈ hset H (y0 + t) (Cs.b - d)) → x + y ∈ Z := by
    rintro x y (hx | hx) (hy | hy)
    · exact toZ (add_mem_hset hH hx hy) (Or.inl ⟨rfl, rfl⟩)
    · exact toZ (add_mem_hset hH hx hy) (Or.inr (Or.inl ⟨by ring, by ring⟩))
    · exact toZ (add_mem_hset hH hx hy) (Or.inr (Or.inl ⟨by ring, by ring⟩))
    · exact toZ (add_mem_hset hH hx hy) (Or.inr (Or.inr ⟨by ring, by ring⟩))
  have hcont := Cs.containment hN4 BR BC Zf
    (by obtain ⟨r, hr, -⟩ := hr0; exact ⟨r, hr⟩) (by obtain ⟨c, hc, -⟩ := hc0; exact ⟨c, hc⟩)
    ha hbR hbC
    (fun r hr x hx c hc => by
      rintro _ ⟨y, hy, rfl⟩
      exact base_sum x y (rowmem r hr x hx) (colmem c hc y hy))
    (fun c hc y hy r hr => by
      rintro _ ⟨x, hx, rfl⟩
      show y + x ∈ Z
      rw [add_comm]
      exact base_sum x y (rowmem r hr x hx) (colmem c hc y hy))
    (fun x y hx hy => by
      rcases hDA x hx with hx | hx | ⟨hx3, hx4⟩ <;> rcases hDB y hy with hy | hy | ⟨hy3, hy4⟩
      · exact toZ (add_mem_hset hH hx hy) (Or.inl ⟨rfl, rfl⟩)
      · exact toZ (add_mem_hset hH hx hy) (Or.inr (Or.inl ⟨by ring, by ring⟩))
      · exact toZ (add_mem_hset hH hx hy3) (Or.inr (Or.inr ⟨by ring, by ring⟩))
      · exact toZ (add_mem_hset hH hx hy) (Or.inr (Or.inl ⟨by ring, by ring⟩))
      · exact toZ (add_mem_hset hH hx hy) (Or.inr (Or.inr ⟨by ring, by ring⟩))
      · exact toZ (add_mem_hset hH hx hy4) (Or.inl ⟨by ring, by ring⟩)
      · exact toZ (add_mem_hset hH hx3 hy) (Or.inr (Or.inr ⟨by ring, by ring⟩))
      · exact toZ (add_mem_hset hH hx4 hy) (Or.inl ⟨by ring, by ring⟩)
      · exact toZ (add_mem_hset hH hx3 hy4) (Or.inr (Or.inl ⟨by ring, by ring⟩)))
  exact hcont.2.2

end Cells

end BridgePlan.Contact

-- ===== formerly `Contact/Class6.lean` =====
/-!
# 6.4, Step 6 of Lemma classify: one family of base rows against two

Base rows the translates by `H` of `x₀ + [0, a]`, base columns all translates of `y₀ + [0, b]` and
`y₀ + t + [0, b − d]`, `Zf` the colors which are translates of `x₀ + y₀ + k t + [0, T − k d]`
(`k ≤ 1`). If (a), (b) of the containment principle hold, every color is in `Zf`.
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ} [hN : Fact (0 < N)] (Cs : Cells N)

namespace Cells

variable (hN4 : 4 < N)
include hN4

/-- **Step 6.** -/
theorem step6 {H : Finset (AddCircle N)} (hH : IsFinSub H) (x0 y0 t d : ℝ) (hd0 : 0 ≤ d)
    (hdb : d ≤ Cs.b)
    (BR : Finset (Fin Cs.m)) (BC : Finset (Fin Cs.n))
    (hrows : ∀ r ∈ BR, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N x0 Cs.a)
    (hcols : ∀ c ∈ BC, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N y0 Cs.b ∨
      Cs.Jc c = η +ᵥ arc N (y0 + t) (Cs.b - d))
    (hr0 : ∃ r ∈ BR, Cs.Ir r = arc N x0 Cs.a)
    (hcall0 : ∀ η ∈ H, ∃ c ∈ BC, Cs.Jc c = η +ᵥ arc N y0 Cs.b)
    (hcall1 : ∀ η ∈ H, ∃ c ∈ BC, Cs.Jc c = η +ᵥ arc N (y0 + t) (Cs.b - d))
    (Zf : Finset (Fin Cs.l))
    (hZ0 : hset H (x0 + y0) (Cs.a + Cs.b) ⊆ ⋃ q ∈ Zf, Cs.Kq q)
    (hZ1 : hset H (x0 + y0 + t) (Cs.a + Cs.b - d) ⊆ ⋃ q ∈ Zf, Cs.Kq q)
    (hshape : ∀ q ∈ Zf, ∃ η ∈ H, ∃ k : ℕ, k ≤ 1 ∧
      Cs.Kq q = η +ᵥ arc N (x0 + y0 + k * t) (Cs.a + Cs.b - k * d))
    (ha : ∀ r c, 0 < Cs.W r c → (r ∈ BR ∨ c ∈ BC) → Cs.col r c ∈ Zf)
    (hbR : ∀ r r', r ∉ BR → r' ∈ BR → Cs.lr r < Cs.lr r')
    (hbC : ∀ c c', c ∉ BC → c' ∈ BC → Cs.lc c < Cs.lc c') :
    ∀ q, q ∈ Zf := by
  have hNp : (0 : ℝ) < N := hN.out
  have hgN : ∀ k : ℕ, k ≤ 1 → Cs.a + Cs.b - k * d < N := by
    intro k _
    obtain ⟨r, hr⟩ := Cs.exists_a
    obtain ⟨c, hc⟩ := Cs.exists_b
    have := Cs.lr_le r; have := Cs.lc_le c
    have : (0 : ℝ) ≤ k * d := by positivity
    linarith
  set Z := ⋃ q ∈ Zf, Cs.Kq q
  have ha0 : 0 ≤ Cs.a := by obtain ⟨r, hr⟩ := Cs.exists_a; rw [← hr]; exact (Cs.lr_pos r).le
  have toZ : ∀ {w : AddCircle N} {σ c : ℝ}, w ∈ hset H σ c →
      (σ = x0 + y0 ∧ c = Cs.a + Cs.b) ∨ (σ = x0 + y0 + t ∧ c = Cs.a + Cs.b - d) → w ∈ Z := by
    rintro w σ c hw (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hZ0 hw
    · exact hZ1 hw
  have rowmem : ∀ r ∈ BR, ∀ x ∈ Cs.Ir r, x ∈ hset H x0 Cs.a := by
    intro r hr x hx
    obtain ⟨η, hη, h⟩ := hrows r hr
    rw [h] at hx; exact vadd_arc_sub_hset hη _ _ hx
  have colmem : ∀ c ∈ BC, ∀ y ∈ Cs.Jc c, y ∈ hset H y0 Cs.b ∨ y ∈ hset H (y0 + t) (Cs.b - d) := by
    intro c hc y hy
    obtain ⟨η, hη, h | h⟩ := hcols c hc <;> rw [h] at hy
    · exact Or.inl (vadd_arc_sub_hset hη _ _ hy)
    · exact Or.inr (vadd_arc_sub_hset hη _ _ hy)
  have base_sum : ∀ x y, x ∈ hset H x0 Cs.a →
      (y ∈ hset H y0 Cs.b ∨ y ∈ hset H (y0 + t) (Cs.b - d)) → x + y ∈ Z := by
    rintro x y hx (hy | hy)
    · exact toZ (add_mem_hset hH hx hy) (Or.inl ⟨rfl, rfl⟩)
    · exact toZ (add_mem_hset hH hx hy) (Or.inr ⟨by ring, by ring⟩)
  -- `D_B` is the union of the base columns
  have hDB : ∀ y, (∀ r ∈ BR, y +ᵥ Cs.Ir r ⊆ Z) → ∃ c ∈ BC, y ∈ Cs.Jc c := by
    intro y hy
    obtain ⟨r0, hr0B, hr0I⟩ := hr0
    have hsub := hr0I ▸ hy r0 hr0B
    obtain ⟨q, hq, hsq⟩ := Cs.in_one hN4 Zf y x0 Cs.a ha0 hsub
    obtain ⟨η, hη, k, hk, hKq⟩ := hshape q hq
    rw [hKq] at hsq
    have hm := mem_hset_of_vadd_subset hNp hH hη ha0 (hgN k hk) hsq
    interval_cases k
    · have hm' : y ∈ hset H y0 Cs.b := by convert hm using 2 <;> push_cast <;> ring
      obtain ⟨η', hη', hy'⟩ := mem_iUnion₂.1 hm'
      obtain ⟨c, hc, hcJ⟩ := hcall0 η' hη'
      exact ⟨c, hc, hcJ ▸ hy'⟩
    · have hm' : y ∈ hset H (y0 + t) (Cs.b - d) := by convert hm using 2 <;> push_cast <;> ring
      obtain ⟨η', hη', hy'⟩ := mem_iUnion₂.1 hm'
      obtain ⟨c, hc, hcJ⟩ := hcall1 η' hη'
      exact ⟨c, hc, hcJ ▸ hy'⟩
  have hcont := Cs.containment hN4 BR BC Zf
    (by obtain ⟨r, hr, -⟩ := hr0; exact ⟨r, hr⟩)
    (by obtain ⟨c, hc, -⟩ := hcall0 0 hH.zero_mem; exact ⟨c, hc⟩)
    ha hbR hbC
    (fun r hr x hx c hc => by
      rintro _ ⟨y, hy, rfl⟩
      exact base_sum x y (rowmem r hr x hx) (colmem c hc y hy))
    (fun c hc y hy r hr => by
      rintro _ ⟨x, hx, rfl⟩
      show y + x ∈ Z
      rw [add_comm]
      exact base_sum x y (rowmem r hr x hx) (colmem c hc y hy))
    (fun x y hx hy => by
      obtain ⟨c, hc, hyc⟩ := hDB y hy
      exact hx c hc ⟨y, hyc, rfl⟩)
  exact hcont.2.2

end Cells

end BridgePlan.Contact

-- ===== formerly `Contact/Class7a.lean` =====
/-!
# 6.4, helpers for Steps 7–8: total weights and saturated families

`m P = l`, `n Q = l`. If the rows of a set `R` carry total weight at most the number of colors of a
family `Zf`, and every positive cell in a color of `Zf` has its row in `R`, then every positive cell
with row in `R` has its color in `Zf` (and the same for columns).
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ} [hN : Fact (0 < N)] (Cs : Cells N)

namespace Cells

/-- weight carried by the colors of a family -/
lemma weight_family (Zf : Finset (Fin Cs.l)) :
    ∑ r : Fin Cs.m, ∑ c : Fin Cs.n, (if Cs.col r c ∈ Zf then Cs.W r c else 0) = Zf.card := by
  classical
  calc ∑ r : Fin Cs.m, ∑ c : Fin Cs.n, (if Cs.col r c ∈ Zf then Cs.W r c else 0)
      = ∑ r : Fin Cs.m, ∑ c : Fin Cs.n, ∑ q ∈ Zf, (if Cs.col r c = q then Cs.W r c else 0) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_ite_eq]
    _ = ∑ r : Fin Cs.m, ∑ q ∈ Zf, ∑ c : Fin Cs.n, (if Cs.col r c = q then Cs.W r c else 0) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ q ∈ Zf, ∑ r : Fin Cs.m, ∑ c : Fin Cs.n, (if Cs.col r c = q then Cs.W r c else 0) :=
        Finset.sum_comm
    _ = Zf.card := by rw [Finset.sum_congr rfl fun q _ => Cs.colorSum q]; simp

lemma total_eq_l : ∑ r : Fin Cs.m, ∑ c : Fin Cs.n, Cs.W r c = Cs.l := by
  have := Cs.weight_family univ
  simp only [Finset.mem_univ, if_true, card_univ, Fintype.card_fin] at this
  exact this

lemma mP : (Cs.m : ℝ) * Cs.P = Cs.l := by
  rw [← Cs.total_eq_l, Finset.sum_congr rfl fun r _ => Cs.rowSum r]; simp

lemma nQ : (Cs.n : ℝ) * Cs.Q = Cs.l := by
  rw [← Cs.total_eq_l, Finset.sum_comm, Finset.sum_congr rfl fun c _ => Cs.colSum c]; simp

/-- saturated rows -/
lemma sat_rows (R : Finset (Fin Cs.m)) (Zf : Finset (Fin Cs.l))
    (hwt : ∑ r ∈ R, ∑ c, Cs.W r c ≤ Zf.card)
    (hin : ∀ r c, 0 < Cs.W r c → Cs.col r c ∈ Zf → r ∈ R) :
    ∀ r ∈ R, ∀ c, 0 < Cs.W r c → Cs.col r c ∈ Zf := by
  classical
  intro r0 hr0 c0 hW0
  by_contra hq0
  have hfam := Cs.weight_family Zf
  -- the family weight comes from rows of `R` only
  have e1 : ∑ r, ∑ c, (if Cs.col r c ∈ Zf then Cs.W r c else 0) =
      ∑ r ∈ R, ∑ c, (if Cs.col r c ∈ Zf then Cs.W r c else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ R)]
    have : ∑ r ∈ univ.filter (· ∉ R), ∑ c, (if Cs.col r c ∈ Zf then Cs.W r c else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun c _ => by
        split_ifs with hq
        · rcases (Cs.W_nonneg r c).lt_or_eq with hW | hW
          · exact absurd (hin r c hW hq) (Finset.mem_filter.1 hr).2
          · exact hW.symm
        · rfl
    rw [this, add_zero]; simp [Finset.filter_mem_eq_inter]
  -- strictly less weight to the family than the rows of `R` carry
  have hlt : ∑ r ∈ R, ∑ c, (if Cs.col r c ∈ Zf then Cs.W r c else 0) < ∑ r ∈ R, ∑ c, Cs.W r c := by
    apply Finset.sum_lt_sum
    · exact fun r _ => Finset.sum_le_sum fun c _ => by split_ifs; exact le_rfl; exact Cs.W_nonneg r c
    · refine ⟨r0, hr0, Finset.sum_lt_sum (fun c _ => by
        split_ifs; exact le_rfl; exact Cs.W_nonneg r0 c) ⟨c0, mem_univ _, by simp [hq0, hW0]⟩⟩
  linarith

/-- saturated columns -/
lemma sat_cols (C : Finset (Fin Cs.n)) (Zf : Finset (Fin Cs.l))
    (hwt : ∑ c ∈ C, ∑ r, Cs.W r c ≤ Zf.card)
    (hin : ∀ r c, 0 < Cs.W r c → Cs.col r c ∈ Zf → c ∈ C) :
    ∀ c ∈ C, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Zf := by
  classical
  intro c0 hc0 r0 hW0
  by_contra hq0
  have hfam := Cs.weight_family Zf
  rw [Finset.sum_comm] at hfam
  have e1 : ∑ c, ∑ r, (if Cs.col r c ∈ Zf then Cs.W r c else 0) =
      ∑ c ∈ C, ∑ r, (if Cs.col r c ∈ Zf then Cs.W r c else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ C)]
    have : ∑ c ∈ univ.filter (· ∉ C), ∑ r, (if Cs.col r c ∈ Zf then Cs.W r c else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun r _ => by
        split_ifs with hq
        · rcases (Cs.W_nonneg r c).lt_or_eq with hW | hW
          · exact absurd (hin r c hW hq) (Finset.mem_filter.1 hc).2
          · exact hW.symm
        · rfl
    rw [this, add_zero]; simp [Finset.filter_mem_eq_inter]
  have hlt : ∑ c ∈ C, ∑ r, (if Cs.col r c ∈ Zf then Cs.W r c else 0) < ∑ c ∈ C, ∑ r, Cs.W r c := by
    apply Finset.sum_lt_sum
    · exact fun c _ => Finset.sum_le_sum fun r _ => by split_ifs; exact le_rfl; exact Cs.W_nonneg r c
    · refine ⟨c0, hc0, Finset.sum_lt_sum (fun r _ => by
        split_ifs; exact le_rfl; exact Cs.W_nonneg r c0) ⟨r0, mem_univ _, by simp [hq0, hW0]⟩⟩
  linarith

end Cells

end BridgePlan.Contact

-- ===== formerly `Contact/Class7b.lean` =====
/-!
# 6.4, Step 7 preparations: cosets of the stabilizer
-/

open Set Finset
open scoped Pointwise

namespace BridgePlan.Contact

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma isFinSub_addStab' {N : ℝ} [DecidableEq (AddCircle N)] {s : Finset (AddCircle N)}
    (hs : s.Nonempty) : IsFinSub s.addStab :=
  ⟨Finset.zero_mem_addStab hs, fun _ hx _ hy => Finset.add_mem_addStab hs hx hy,
    fun _ hx => Finset.neg_mem_addStab hs hx⟩

/-- a set which is `H`-stable with `|H|` elements is one coset -/
lemma one_coset {H X : Finset G} (h0 : (0 : G) ∈ H) (hX : X + H = X) (hcard : X.card = H.card) :
    ∃ x₁ ∈ X, ∀ x ∈ X, x - x₁ ∈ H := by
  have hne : X.Nonempty := Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 ⟨0, h0⟩)
  obtain ⟨x₁, hx₁⟩ := hne
  have hsub : x₁ +ᵥ H ⊆ X := by
    intro y hy
    obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 hy
    rw [← hX]; exact Finset.add_mem_add hx₁ hη
  have heq : x₁ +ᵥ H = X := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_vadd_finset, hcard])
  refine ⟨x₁, hx₁, fun x hx => ?_⟩
  rw [← heq] at hx
  obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 hx
  simpa [vadd_eq_add] using hη

/-- a set which is `H`-stable with `2 |H|` elements is two cosets -/
lemma two_cosets {H X : Finset G} (h0 : (0 : G) ∈ H) (hadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (hneg : ∀ x ∈ H, -x ∈ H) (hX : X + H = X) (hcard : X.card = 2 * H.card) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₂ - x₁ ∉ H ∧ ∀ x ∈ X, x - x₁ ∈ H ∨ x - x₂ ∈ H := by
  have hh : 0 < H.card := Finset.card_pos.2 ⟨0, h0⟩
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x₁, hx₁⟩ := hne
  have hsub : ∀ x ∈ X, x +ᵥ H ⊆ X := by
    intro x hx y hy
    obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 hy
    rw [← hX]; exact Finset.add_mem_add hx hη
  have hlt : (x₁ +ᵥ H).card < X.card := by rw [Finset.card_vadd_finset]; omega
  obtain ⟨x₂, hx₂, hx₂n⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.2 ⟨hsub x₁ hx₁, fun e => by rw [e] at hlt; exact lt_irrefl _ hlt⟩)
  have hd : x₂ - x₁ ∉ H := by
    intro h
    apply hx₂n
    exact Finset.mem_vadd_finset.2 ⟨x₂ - x₁, h, by simp [vadd_eq_add]⟩
  have hdis : Disjoint (x₁ +ᵥ H) (x₂ +ᵥ H) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 hy1
    obtain ⟨η', hη', he⟩ := Finset.mem_vadd_finset.1 hy2
    apply hd
    have he' : x₂ + η' = x₁ + η := by simpa [vadd_eq_add] using he
    have : x₂ - x₁ = η + -η' := by
      calc x₂ - x₁ = (x₂ + η') - x₁ - η' := by abel
        _ = (x₁ + η) - x₁ - η' := by rw [he']
        _ = η + -η' := by abel
    rw [this]; exact hadd _ hη _ (hneg _ hη')
  have hunion : (x₁ +ᵥ H) ∪ (x₂ +ᵥ H) = X := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (hsub x₁ hx₁) (hsub x₂ hx₂))
    rw [Finset.card_union_of_disjoint hdis, Finset.card_vadd_finset, Finset.card_vadd_finset]
    omega
  refine ⟨x₁, hx₁, x₂, hx₂, hd, fun x hx => ?_⟩
  rw [← hunion] at hx
  rcases Finset.mem_union.1 hx with h | h
  · obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 h
    left; simpa [vadd_eq_add] using hη
  · obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 h
    right; simpa [vadd_eq_add] using hη

end BridgePlan.Contact

-- ===== formerly `Contact/Class7c.lean` =====
/-!
# 6.4, Step 7, case (1,2): one family of largest rows against two of largest columns
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ} [hN : Fact (0 < N)] (Cs : Cells N)

lemma arc_eq_vadd {σ σ₀ c : ℝ} {η : AddCircle N} (h : ((σ : ℝ) : AddCircle N) = η + σ₀) :
    arc N σ c = η +ᵥ arc N σ₀ c := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective η
  have h1 : arc N σ c = arc N (e + σ₀) c := arc_eq_of_coe_eq (by rw [h, AddCircle.coe_add])
  rw [h1]
  ext x
  simp only [Set.mem_vadd_set, arc, Set.mem_image, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y - e, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩, by
      rw [← AddCircle.coe_add]; congr 1; ring⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨e + y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by rw [AddCircle.coe_add]⟩

namespace Cells

lemma mem_X_iff (x : AddCircle N) : x ∈ Cs.X ↔ ∃ r ∈ Cs.Rmax, ((Cs.sr r : ℝ) : AddCircle N) = x := by
  simp [X]

lemma mem_Y_iff (y : AddCircle N) : y ∈ Cs.Y ↔ ∃ c ∈ Cs.Cmax, ((Cs.sc c : ℝ) : AddCircle N) = y := by
  simp [Y]

lemma mem_Rmax (r : Fin Cs.m) : r ∈ Cs.Rmax ↔ Cs.lr r = Cs.a := by simp [Rmax]
lemma mem_Cmax (c : Fin Cs.n) : c ∈ Cs.Cmax ↔ Cs.lc c = Cs.b := by simp [Cmax]

lemma Ir_eq (r : Fin Cs.m) (hr : r ∈ Cs.Rmax) : Cs.Ir r = arc N (Cs.sr r) Cs.a := by
  rw [Ir, (Cs.mem_Rmax r).1 hr]
lemma Jc_eq (c : Fin Cs.n) (hc : c ∈ Cs.Cmax) : Cs.Jc c = arc N (Cs.sc c) Cs.b := by
  rw [Jc, (Cs.mem_Cmax c).1 hc]

/-- the rows are the base rows if there are as many base rows as rows -/
lemma Rmax_eq_univ_of_card (h : (Cs.m : ℝ) ≤ Cs.Rmax.card) : Cs.Rmax = Finset.univ := by
  apply Finset.eq_univ_of_card
  have : Cs.Rmax.card ≤ Cs.m := by have := Finset.card_le_univ Cs.Rmax; simpa using this
  have h' : Cs.m ≤ Cs.Rmax.card := by exact_mod_cast h
  simp; omega

lemma Cmax_eq_univ_of_card (h : (Cs.n : ℝ) ≤ Cs.Cmax.card) : Cs.Cmax = Finset.univ := by
  apply Finset.eq_univ_of_card
  have : Cs.Cmax.card ≤ Cs.n := by have := Finset.card_le_univ Cs.Cmax; simpa using this
  have h' : Cs.n ≤ Cs.Cmax.card := by exact_mod_cast h
  simp; omega

variable (hN4 : 4 < N)
include hN4

open Classical in
/-- **Step 7, case (1,2)**: all rows are largest, one `H`-coset of starts; all columns are largest,
two cosets; every color has length `T`. -/
theorem step7_12
    (hXH : (Cs.X + (Cs.X + Cs.Y).addStab).card = 1 * (Cs.X + Cs.Y).addStab.card)
    (hXc : (Cs.X.card : ℝ) = 1 * (Cs.X + Cs.Y).addStab.card)
    (hYc : (Cs.Y.card : ℝ) = 2 * (Cs.X + Cs.Y).addStab.card)
    (hYH : (Cs.Y + (Cs.X + Cs.Y).addStab).card = 2 * (Cs.X + Cs.Y).addStab.card)
    (hP : ((Cs.X + Cs.Y).card : ℝ) = Cs.P * Cs.X.card)
    (hQ : ((Cs.X + Cs.Y).card : ℝ) = Cs.Q * Cs.Y.card) :
    Cs.Rmax = Finset.univ ∧ Cs.Cmax = Finset.univ ∧ ∃ x₀ y₀ t : ℝ,
      (∀ r, ∃ η ∈ (Cs.X + Cs.Y).addStab, Cs.Ir r = η +ᵥ arc N x₀ Cs.a) ∧
      (∀ c, ∃ η ∈ (Cs.X + Cs.Y).addStab, Cs.Jc c = η +ᵥ arc N y₀ Cs.b ∨
        Cs.Jc c = η +ᵥ arc N (y₀ + t) Cs.b) ∧
      ((t : ℝ) : AddCircle N) ∉ (Cs.X + Cs.Y).addStab ∧
      (∃ r, Cs.Ir r = arc N x₀ Cs.a) ∧ (∃ c, Cs.Jc c = arc N y₀ Cs.b) ∧
      (∃ c, Cs.Jc c = arc N (y₀ + t) Cs.b) := by
  set H := (Cs.X + Cs.Y).addStab with hHdef
  obtain ⟨r0, hr0⟩ := Cs.exists_a
  obtain ⟨c0, hc0⟩ := Cs.exists_b
  have hXne : Cs.X.Nonempty := ⟨_, (Cs.mem_X_iff _).2 ⟨r0, (Cs.mem_Rmax r0).2 hr0, rfl⟩⟩
  have hYne : Cs.Y.Nonempty := ⟨_, (Cs.mem_Y_iff _).2 ⟨c0, (Cs.mem_Cmax c0).2 hc0, rfl⟩⟩
  have hXYne : (Cs.X + Cs.Y).Nonempty := hXne.add hYne
  have hHsub : IsFinSub H := isFinSub_addStab' hXYne
  have hXcard : Cs.X.card = H.card := by
    have : (Cs.X.card : ℝ) = H.card := by rw [hXc]; ring
    exact_mod_cast this
  have hYcard : Cs.Y.card = 2 * H.card := by
    have : (Cs.Y.card : ℝ) = 2 * H.card := hYc
    exact_mod_cast this
  have hXeq : Cs.X + H = Cs.X := (Finset.eq_of_subset_of_card_le
    (Finset.subset_add_addStab hXYne) (by rw [hXH, hXcard]; omega)).symm
  have hYeq : Cs.Y + H = Cs.Y := (Finset.eq_of_subset_of_card_le
    (Finset.subset_add_addStab hXYne) (by rw [hYH, hYcard])).symm
  obtain ⟨x₁, hx₁, hxX⟩ := one_coset hHsub.zero_mem hXeq hXcard
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12, hyY⟩ := two_cosets hHsub.zero_mem hHsub.add_mem hHsub.neg_mem
    hYeq hYcard
  obtain ⟨r1, hr1, rfl⟩ := (Cs.mem_X_iff _).1 hx₁
  obtain ⟨c1, hc1, rfl⟩ := (Cs.mem_Y_iff _).1 hy₁
  obtain ⟨c2, hc2, rfl⟩ := (Cs.mem_Y_iff _).1 hy₂
  set x₀ := Cs.sr r1
  set y₀ := Cs.sc c1
  set t := Cs.sc c2 - Cs.sc c1
  have hy2t : ((Cs.sc c2 : ℝ) : AddCircle N) = ((y₀ + t : ℝ) : AddCircle N) := by
    simp only [y₀, t]; congr 1; ring
  -- the shapes of the largest rows and columns
  have rowform : ∀ r ∈ Cs.Rmax, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N x₀ Cs.a := by
    intro r hr
    have hm := hxX _ ((Cs.mem_X_iff _).2 ⟨r, hr, rfl⟩)
    exact ⟨_, hm, by rw [Cs.Ir_eq r hr]; exact arc_eq_vadd (by abel)⟩
  have colform : ∀ c ∈ Cs.Cmax, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N y₀ Cs.b ∨
      Cs.Jc c = η +ᵥ arc N (y₀ + t) Cs.b := by
    intro c hc
    rcases hyY _ ((Cs.mem_Y_iff _).2 ⟨c, hc, rfl⟩) with hm | hm
    · exact ⟨_, hm, Or.inl (by rw [Cs.Jc_eq c hc]; exact arc_eq_vadd (by abel))⟩
    · exact ⟨_, hm, Or.inr (by rw [Cs.Jc_eq c hc]; exact arc_eq_vadd (by rw [← hy2t]; abel))⟩
  have colall : ∀ (y : ℝ), ((y : ℝ) : AddCircle N) ∈ Cs.Y → ∀ η ∈ H,
      ∃ c ∈ Cs.Cmax, Cs.Jc c = η +ᵥ arc N y Cs.b := by
    intro y hy η hη
    have : ((y : ℝ) : AddCircle N) + η ∈ Cs.Y := by rw [← hYeq]; exact Finset.add_mem_add hy hη
    obtain ⟨c, hc, hce⟩ := (Cs.mem_Y_iff _).1 this
    exact ⟨c, hc, by rw [Cs.Jc_eq c hc]; exact arc_eq_vadd (by rw [hce]; abel)⟩
  have rowall : ∀ η ∈ H, ∃ r ∈ Cs.Rmax, ((Cs.sr r : ℝ) : AddCircle N) = η + x₀ := by
    intro η hη
    have : ((x₀ : ℝ) : AddCircle N) + η ∈ Cs.X := by rw [← hXeq]; exact Finset.add_mem_add hx₁ hη
    obtain ⟨r, hr, hre⟩ := (Cs.mem_X_iff _).1 this
    exact ⟨r, hr, by rw [hre]; abel⟩
  -- the colors of length `T`
  have colorCT : ∀ r ∈ Cs.Rmax, ∀ c ∈ Cs.Cmax, Cs.col r c ∈ Cs.CT := fun r hr c hc => by
    simp only [CT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Cs.max_cell hN4 r c ((Cs.mem_Rmax r).1 hr) ((Cs.mem_Cmax c).1 hc)).1
  have Kq_max : ∀ r ∈ Cs.Rmax, ∀ c ∈ Cs.Cmax,
      Cs.Kq (Cs.col r c) = arc N (Cs.sr r + Cs.sc c) (Cs.a + Cs.b) := fun r hr c hc => by
    obtain ⟨h1, h2⟩ := Cs.max_cell hN4 r c ((Cs.mem_Rmax r).1 hr) ((Cs.mem_Cmax c).1 hc)
    rw [Kq, h1]; exact arc_eq_of_coe_eq h2
  have hZ : ∀ (σ : ℝ) (c : Fin Cs.n), c ∈ Cs.Cmax → ((Cs.sc c : ℝ) : AddCircle N) = σ →
      hset H (x₀ + σ) (Cs.a + Cs.b) ⊆ ⋃ q ∈ Cs.CT, Cs.Kq q := by
    intro σ c hc hcσ w hw
    obtain ⟨η, hη, hw⟩ := mem_iUnion₂.1 hw
    obtain ⟨r, hr, hre⟩ := rowall η hη
    refine mem_iUnion₂.2 ⟨_, colorCT r hr c hc, ?_⟩
    rw [Kq_max r hr c hc, arc_eq_vadd (η := η) (σ₀ := x₀ + σ)
      (by rw [AddCircle.coe_add, hre, hcσ, AddCircle.coe_add]; abel)]
    exact hw
  have hshape : ∀ q ∈ Cs.CT, ∃ η ∈ H, ∃ k : ℕ, k ≤ 1 ∧
      Cs.Kq q = η +ᵥ arc N (x₀ + y₀ + k * t) (Cs.a + Cs.b - k * 0) := by
    intro q hq
    obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
    have hgq : Cs.g (Cs.col r c) = Cs.a + Cs.b := by simpa [CT] using hq
    obtain ⟨hra, hcb⟩ := Cs.max_of_pos r c hW hgq
    have hr : r ∈ Cs.Rmax := (Cs.mem_Rmax r).2 hra
    have hc : c ∈ Cs.Cmax := (Cs.mem_Cmax c).2 hcb
    have hη1 := hxX _ ((Cs.mem_X_iff _).2 ⟨r, hr, rfl⟩)
    rw [Kq_max r hr c hc]
    rcases hyY _ ((Cs.mem_Y_iff _).2 ⟨c, hc, rfl⟩) with hη2 | hη2
    · refine ⟨_, hHsub.add_mem _ hη1 _ hη2, 0, by norm_num, ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero]
      exact arc_eq_vadd (by rw [AddCircle.coe_add, AddCircle.coe_add]; abel)
    · refine ⟨_, hHsub.add_mem _ hη1 _ hη2, 1, le_rfl, ?_⟩
      simp only [Nat.cast_one, one_mul, mul_zero, sub_zero]
      have e : ((x₀ + y₀ + t : ℝ) : AddCircle N) = (x₀ : AddCircle N) + (Cs.sc c2 : AddCircle N) := by
        rw [add_assoc, AddCircle.coe_add, hy2t]
      exact arc_eq_vadd (by rw [e, AddCircle.coe_add]; abel)
  -- condition (a) by saturation
  have hCT : (Cs.CT.card : ℝ) = Cs.P * Cs.Rmax.card := by
    rw [Cs.card_CT hN4, hP, Cs.card_X]
  have hCT' : (Cs.CT.card : ℝ) = Cs.Q * Cs.Cmax.card := by
    rw [Cs.card_CT hN4, hQ, Cs.card_Y]
  have satR := Cs.sat_rows Cs.Rmax Cs.CT
    (by rw [Finset.sum_congr rfl fun r _ => Cs.rowSum r, hCT]; simp [mul_comm])
    (fun r c hW hq => (Cs.mem_Rmax r).2 (Cs.max_of_pos r c hW (by simpa [CT] using hq)).1)
  have satC := Cs.sat_cols Cs.Cmax Cs.CT
    (by rw [Finset.sum_congr rfl fun c _ => Cs.colSum c, hCT']; simp [mul_comm])
    (fun r c hW hq => (Cs.mem_Cmax c).2 (Cs.max_of_pos r c hW (by simpa [CT] using hq)).2)
  have hall := Cs.step6 hN4 hHsub x₀ y₀ t 0 le_rfl
    (by obtain ⟨c, hc⟩ := Cs.exists_b; rw [← hc]; exact (Cs.lc_pos c).le)
    Cs.Rmax Cs.Cmax rowform
    (fun c hc => by simpa only [sub_zero] using colform c hc)
    ⟨r1, hr1, Cs.Ir_eq r1 hr1⟩ (colall y₀ hy₁)
    (fun η hη => by simpa only [sub_zero] using colall (y₀ + t) (hy2t ▸ hy₂) η hη)
    Cs.CT (hZ y₀ c1 hc1 rfl)
    (by have := hZ (y₀ + t) c2 hc2 hy2t; simpa only [sub_zero, add_assoc] using this)
    hshape
    (fun r c hW hrc => hrc.elim (fun hr => satR r hr c hW) (fun hc => satC c hc r hW))
    (fun r r' hr hr' => by
      rw [(Cs.mem_Rmax r').1 hr']
      exact lt_of_le_of_ne (Cs.lr_le_a r) (fun e => hr ((Cs.mem_Rmax r).2 e)))
    (fun c c' hc hc' => by
      rw [(Cs.mem_Cmax c').1 hc']
      exact lt_of_le_of_ne (Cs.lc_le_b c) (fun e => hc ((Cs.mem_Cmax c).2 e)))
  have hCTuniv : Cs.CT = Finset.univ := Finset.eq_univ_of_forall hall
  have hl : (Cs.l : ℝ) = Cs.CT.card := by rw [hCTuniv]; simp
  have hPpos : 0 < Cs.P := by linarith [Cs.oneP]
  have hQpos : 0 < Cs.Q := by linarith [Cs.oneQ]
  have hRm : Cs.Rmax = Finset.univ := Cs.Rmax_eq_univ_of_card (by
    have := Cs.mP; rw [hl, hCT] at this
    exact le_of_eq (mul_right_cancel₀ hPpos.ne' (by linarith)))
  have hCn : Cs.Cmax = Finset.univ := Cs.Cmax_eq_univ_of_card (by
    have := Cs.nQ; rw [hl, hCT'] at this
    exact le_of_eq (mul_right_cancel₀ hQpos.ne' (by linarith)))
  refine ⟨hRm, hCn, x₀, y₀, t, fun r => rowform r (hRm ▸ Finset.mem_univ r),
    fun c => colform c (hCn ▸ Finset.mem_univ c), ?_, ⟨r1, Cs.Ir_eq r1 hr1⟩, ⟨c1, Cs.Jc_eq c1 hc1⟩,
    ⟨c2, by rw [Cs.Jc_eq c2 hc2]; exact arc_eq_of_coe_eq hy2t⟩⟩
  intro ht
  apply hy12
  have : ((Cs.sc c2 : ℝ) : AddCircle N) - ((Cs.sc c1 : ℝ) : AddCircle N) = ((t : ℝ) : AddCircle N) := by
    rw [← AddCircle.coe_sub]
  rw [this]; exact ht

end Cells

end BridgePlan.Contact

-- ===== formerly `Contact/Class7d.lean` =====
/-!
# 6.4, Step 7, case (2,2): two families of largest rows against two of largest columns
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- four cosets `xᵢ + yⱼ + H` with at most `3 |H|` points in their union: a coincidence -/
lemma three_sums {H X Y : Finset G} (hH : (0 : G) ∈ H) (hadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (hneg : ∀ x ∈ H, -x ∈ H) {x₁ x₂ y₁ y₂ : G} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y)
    (hy₂ : y₂ ∈ Y) (hX : X + H = X) (hY : Y + H = Y) (hx : x₂ - x₁ ∉ H) (hy : y₂ - y₁ ∉ H)
    (hcard : (X + Y).card ≤ 3 * H.card) :
    x₁ + y₂ - (x₂ + y₁) ∈ H ∨ x₁ + y₁ - (x₂ + y₂) ∈ H := by
  by_contra hno
  push_neg at hno
  obtain ⟨h1, h2⟩ := hno
  -- the four cosets lie in `X + Y` and are pairwise disjoint
  have hsub : ∀ x ∈ X, ∀ y ∈ Y, (x + y) +ᵥ H ⊆ X + Y := by
    intro x hx y hy w hw
    obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 hw
    have : y + η ∈ Y := by rw [← hY]; exact Finset.add_mem_add hy hη
    have e : (x + y) +ᵥ η = x + (y + η) := by rw [vadd_eq_add]; abel
    rw [e]
    exact Finset.add_mem_add hx this
  have hdisj : ∀ u v : G, u - v ∉ H → Disjoint (u +ᵥ H) (v +ᵥ H) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 hw1
    obtain ⟨η', hη', he⟩ := Finset.mem_vadd_finset.1 hw2
    apply huv
    have he' : v + η' = u + η := by simpa [vadd_eq_add] using he
    have : u - v = η' + -η := by
      calc u - v = (u + η) - v - η := by abel
        _ = (v + η') - v - η := by rw [he']
        _ = η' + -η := by abel
    rw [this]; exact hadd _ hη' _ (hneg _ hη)
  have hne : ∀ g : G, g ∉ H → -g ∉ H := fun g hg h => hg (by simpa using hneg _ h)
  have d1 : Disjoint ((x₁ + y₁) +ᵥ H) ((x₁ + y₂) +ᵥ H) := hdisj _ _ (by
    have := hne _ hy; convert this using 1; abel)
  have d2 : Disjoint ((x₁ + y₁) +ᵥ H) ((x₂ + y₁) +ᵥ H) := hdisj _ _ (by
    have := hne _ hx; convert this using 1; abel)
  have d3 : Disjoint ((x₁ + y₁) +ᵥ H) ((x₂ + y₂) +ᵥ H) := hdisj _ _ h2
  have d4 : Disjoint ((x₁ + y₂) +ᵥ H) ((x₂ + y₁) +ᵥ H) := hdisj _ _ h1
  have d5 : Disjoint ((x₁ + y₂) +ᵥ H) ((x₂ + y₂) +ᵥ H) := hdisj _ _ (by
    have := hne _ hx; convert this using 1; abel)
  have d6 : Disjoint ((x₂ + y₁) +ᵥ H) ((x₂ + y₂) +ᵥ H) := hdisj _ _ (by
    have := hne _ hy; convert this using 1; abel)
  have hU : ((x₁ + y₁) +ᵥ H) ∪ ((x₁ + y₂) +ᵥ H) ∪ ((x₂ + y₁) +ᵥ H) ∪ ((x₂ + y₂) +ᵥ H) ⊆ X + Y :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset (hsub _ hx₁ _ hy₁)
      (hsub _ hx₁ _ hy₂)) (hsub _ hx₂ _ hy₁)) (hsub _ hx₂ _ hy₂)
  have hc := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨d3, d5⟩, d6⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d2, d4⟩),
    Finset.card_union_of_disjoint d1] at hc
  simp only [Finset.card_vadd_finset] at hc
  have : 0 < H.card := Finset.card_pos.2 ⟨0, hH⟩
  omega

end BridgePlan.Contact

-- ===== Step 7, case (2,2) =====

namespace BridgePlan.Contact

open CirclePlan

variable {N : ℝ} [hN : Fact (0 < N)] (Cs : Cells N)

namespace Cells

variable (hN4 : 4 < N)
include hN4

open Classical in
/-- **Step 7, case (2,2)**: all rows and columns are largest, the starts of each form two
`H`-cosets `x₀ + {0, t} + H` and `y₀ + {0, t} + H`, every color has length `T`, and `P = Q`. -/
theorem step7_22
    (hXH : (Cs.X + (Cs.X + Cs.Y).addStab).card = 2 * (Cs.X + Cs.Y).addStab.card)
    (hYH : (Cs.Y + (Cs.X + Cs.Y).addStab).card = 2 * (Cs.X + Cs.Y).addStab.card)
    (hXc : (Cs.X.card : ℝ) = 2 * (Cs.X + Cs.Y).addStab.card)
    (hYc : (Cs.Y.card : ℝ) = 2 * (Cs.X + Cs.Y).addStab.card)
    (hP : ((Cs.X + Cs.Y).card : ℝ) = Cs.P * Cs.X.card)
    (hQ : ((Cs.X + Cs.Y).card : ℝ) = Cs.Q * Cs.Y.card) :
    Cs.Rmax = Finset.univ ∧ Cs.Cmax = Finset.univ ∧ Cs.P = Cs.Q ∧ ∃ x₀ y₀ t : ℝ,
      (∀ r, ∃ η ∈ (Cs.X + Cs.Y).addStab, Cs.Ir r = η +ᵥ arc N x₀ Cs.a ∨
        Cs.Ir r = η +ᵥ arc N (x₀ + t) Cs.a) ∧
      (∀ c, ∃ η ∈ (Cs.X + Cs.Y).addStab, Cs.Jc c = η +ᵥ arc N y₀ Cs.b ∨
        Cs.Jc c = η +ᵥ arc N (y₀ + t) Cs.b) ∧
      ((t : ℝ) : AddCircle N) ∉ (Cs.X + Cs.Y).addStab ∧
      (∃ r, Cs.Ir r = arc N x₀ Cs.a) ∧ (∃ r, Cs.Ir r = arc N (x₀ + t) Cs.a) ∧
      (∃ c, Cs.Jc c = arc N y₀ Cs.b) ∧ (∃ c, Cs.Jc c = arc N (y₀ + t) Cs.b) := by
  set H := (Cs.X + Cs.Y).addStab with hHdef
  obtain ⟨r0, hr0⟩ := Cs.exists_a
  obtain ⟨c0, hc0⟩ := Cs.exists_b
  have hXne : Cs.X.Nonempty := ⟨_, (Cs.mem_X_iff _).2 ⟨r0, (Cs.mem_Rmax r0).2 hr0, rfl⟩⟩
  have hYne : Cs.Y.Nonempty := ⟨_, (Cs.mem_Y_iff _).2 ⟨c0, (Cs.mem_Cmax c0).2 hc0, rfl⟩⟩
  have hXYne : (Cs.X + Cs.Y).Nonempty := hXne.add hYne
  have hHsub : IsFinSub H := isFinSub_addStab' hXYne
  have hh : 0 < H.card := Finset.card_pos.2 ⟨0, hHsub.zero_mem⟩
  have hXcard : Cs.X.card = 2 * H.card := by exact_mod_cast hXc
  have hYcard : Cs.Y.card = 2 * H.card := by exact_mod_cast hYc
  have hPQ : Cs.P = Cs.Q := by
    have hpos : (0 : ℝ) < 2 * H.card := by positivity
    rw [hXc] at hP; rw [hYc] at hQ
    exact mul_right_cancel₀ hpos.ne' (by rw [← hP, hQ])
  have hP32 : Cs.P = 3 / 2 := by linarith [Cs.PQ]
  have hXY3 : (Cs.X + Cs.Y).card ≤ 3 * H.card := by
    have : ((Cs.X + Cs.Y).card : ℝ) = 3 * H.card := by rw [hP, hXc, hP32]; ring
    exact le_of_eq (by exact_mod_cast this)
  have hXeq : Cs.X + H = Cs.X := (Finset.eq_of_subset_of_card_le
    (Finset.subset_add_addStab hXYne) (by rw [hXH, hXcard])).symm
  have hYeq : Cs.Y + H = Cs.Y := (Finset.eq_of_subset_of_card_le
    (Finset.subset_add_addStab hXYne) (by rw [hYH, hYcard])).symm
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hxX⟩ := two_cosets hHsub.zero_mem hHsub.add_mem hHsub.neg_mem
    hXeq hXcard
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12, hyY⟩ := two_cosets hHsub.zero_mem hHsub.add_mem hHsub.neg_mem
    hYeq hYcard
  -- normalize the coincidence to `x₁ + y_B ≡ x₂ + y_A`
  obtain ⟨yA, hyA, yB, hyB, hyAB, hyYAB, hcoin⟩ : ∃ yA ∈ Cs.Y, ∃ yB ∈ Cs.Y, yB - yA ∉ H ∧
      (∀ y ∈ Cs.Y, y - yA ∈ H ∨ y - yB ∈ H) ∧ x₁ + yB - (x₂ + yA) ∈ H := by
    rcases three_sums hHsub.zero_mem hHsub.add_mem hHsub.neg_mem hx₁ hx₂ hy₁ hy₂ hXeq hYeq hx12
      hy12 hXY3 with h | h
    · exact ⟨y₁, hy₁, y₂, hy₂, hy12, hyY, h⟩
    · refine ⟨y₂, hy₂, y₁, hy₁, fun h' => hy12 (by simpa using hHsub.neg_mem _ h'),
        fun y hy => (hyY y hy).symm, h⟩
  obtain ⟨r1, hr1, rfl⟩ := (Cs.mem_X_iff _).1 hx₁
  obtain ⟨r2, hr2, rfl⟩ := (Cs.mem_X_iff _).1 hx₂
  obtain ⟨cA, hcA, rfl⟩ := (Cs.mem_Y_iff _).1 hyA
  set x₀ := Cs.sr r1
  set y₀ := Cs.sc cA
  set t := Cs.sr r2 - Cs.sr r1
  have hx2t : ((Cs.sr r2 : ℝ) : AddCircle N) = ((x₀ + t : ℝ) : AddCircle N) := by
    simp only [x₀, t]; congr 1; ring
  have hyBt : yB - ((y₀ + t : ℝ) : AddCircle N) ∈ H := by
    have : yB - ((y₀ + t : ℝ) : AddCircle N) = (x₀ : AddCircle N) + yB - ((Cs.sr r2 : AddCircle N) +
        (y₀ : AddCircle N)) := by
      rw [hx2t, AddCircle.coe_add, AddCircle.coe_add]; abel
    rw [this]; exact hcoin
  -- the column exactly at `y₀ + t`
  have hyt : ((y₀ + t : ℝ) : AddCircle N) ∈ Cs.Y := by
    have : ((y₀ + t : ℝ) : AddCircle N) = yB + (-(yB - ((y₀ + t : ℝ) : AddCircle N))) := by abel
    rw [this, ← hYeq]; exact Finset.add_mem_add hyB (hHsub.neg_mem _ hyBt)
  obtain ⟨cT, hcT, hcTe⟩ := (Cs.mem_Y_iff _).1 hyt
  -- shapes
  have rowform : ∀ r ∈ Cs.Rmax, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N x₀ Cs.a ∨
      Cs.Ir r = η +ᵥ arc N (x₀ + t) Cs.a := by
    intro r hr
    rcases hxX _ ((Cs.mem_X_iff _).2 ⟨r, hr, rfl⟩) with hm | hm
    · exact ⟨_, hm, Or.inl (by rw [Cs.Ir_eq r hr]; exact arc_eq_vadd (by abel))⟩
    · exact ⟨_, hm, Or.inr (by rw [Cs.Ir_eq r hr]; exact arc_eq_vadd (by rw [← hx2t]; abel))⟩
  have colform : ∀ c ∈ Cs.Cmax, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N y₀ Cs.b ∨
      Cs.Jc c = η +ᵥ arc N (y₀ + t) Cs.b := by
    intro c hc
    rcases hyYAB _ ((Cs.mem_Y_iff _).2 ⟨c, hc, rfl⟩) with hm | hm
    · exact ⟨_, hm, Or.inl (by rw [Cs.Jc_eq c hc]; exact arc_eq_vadd (by abel))⟩
    · refine ⟨_, hHsub.add_mem _ hm _ hyBt, Or.inr (by rw [Cs.Jc_eq c hc]; exact arc_eq_vadd (by abel))⟩
  have rowall : ∀ (ρ : ℝ), ((ρ : ℝ) : AddCircle N) ∈ Cs.X → ∀ η ∈ H,
      ∃ r ∈ Cs.Rmax, ((Cs.sr r : ℝ) : AddCircle N) = η + ρ := by
    intro ρ hρ η hη
    have : ((ρ : ℝ) : AddCircle N) + η ∈ Cs.X := by rw [← hXeq]; exact Finset.add_mem_add hρ hη
    obtain ⟨r, hr, hre⟩ := (Cs.mem_X_iff _).1 this
    exact ⟨r, hr, by rw [hre]; abel⟩
  have hx0X : ((x₀ : ℝ) : AddCircle N) ∈ Cs.X := hx₁
  have hx0tX : ((x₀ + t : ℝ) : AddCircle N) ∈ Cs.X := hx2t ▸ hx₂
  have colorCT : ∀ r ∈ Cs.Rmax, ∀ c ∈ Cs.Cmax, Cs.col r c ∈ Cs.CT := fun r hr c hc => by
    simp only [CT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Cs.max_cell hN4 r c ((Cs.mem_Rmax r).1 hr) ((Cs.mem_Cmax c).1 hc)).1
  have Kq_max : ∀ r ∈ Cs.Rmax, ∀ c ∈ Cs.Cmax,
      Cs.Kq (Cs.col r c) = arc N (Cs.sr r + Cs.sc c) (Cs.a + Cs.b) := fun r hr c hc => by
    obtain ⟨h1, h2⟩ := Cs.max_cell hN4 r c ((Cs.mem_Rmax r).1 hr) ((Cs.mem_Cmax c).1 hc)
    rw [Kq, h1]; exact arc_eq_of_coe_eq h2
  have hZ : ∀ (ρ σ : ℝ) (c : Fin Cs.n), ((ρ : ℝ) : AddCircle N) ∈ Cs.X → c ∈ Cs.Cmax →
      ((Cs.sc c : ℝ) : AddCircle N) = σ → hset H (ρ + σ) (Cs.a + Cs.b) ⊆ ⋃ q ∈ Cs.CT, Cs.Kq q := by
    intro ρ σ c hρ hc hcσ w hw
    obtain ⟨η, hη, hw⟩ := mem_iUnion₂.1 hw
    obtain ⟨r, hr, hre⟩ := rowall ρ hρ η hη
    refine mem_iUnion₂.2 ⟨_, colorCT r hr c hc, ?_⟩
    rw [Kq_max r hr c hc, arc_eq_vadd (η := η) (σ₀ := ρ + σ)
      (by rw [AddCircle.coe_add, hre, hcσ, AddCircle.coe_add]; abel)]
    exact hw
  have hshape : ∀ q ∈ Cs.CT, ∃ η ∈ H, ∃ k : ℕ, k ≤ 2 ∧
      Cs.Kq q = η +ᵥ arc N (x₀ + y₀ + k * t) (Cs.a + Cs.b - k * 0) := by
    intro q hq
    obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
    have hgq : Cs.g (Cs.col r c) = Cs.a + Cs.b := by simpa [CT] using hq
    obtain ⟨hra, hcb⟩ := Cs.max_of_pos r c hW hgq
    have hr : r ∈ Cs.Rmax := (Cs.mem_Rmax r).2 hra
    have hc : c ∈ Cs.Cmax := (Cs.mem_Cmax c).2 hcb
    rw [Kq_max r hr c hc]
    simp only [mul_zero, sub_zero]
    have hyB' : ∀ y ∈ Cs.Y, y - yB ∈ H → y - ((y₀ + t : ℝ) : AddCircle N) ∈ H := fun y _ hm => by
      have := hHsub.add_mem _ hm _ hyBt; convert this using 1; abel
    rcases hxX _ ((Cs.mem_X_iff _).2 ⟨r, hr, rfl⟩) with h1 | h1 <;>
      rcases hyYAB _ ((Cs.mem_Y_iff _).2 ⟨c, hc, rfl⟩) with h2 | h2
    · refine ⟨_, hHsub.add_mem _ h1 _ h2, 0, by norm_num, arc_eq_vadd ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero, AddCircle.coe_add]; abel
    · refine ⟨_, hHsub.add_mem _ h1 _ (hyB' _ ((Cs.mem_Y_iff _).2 ⟨c, hc, rfl⟩) h2), 1, by norm_num,
        arc_eq_vadd ?_⟩
      simp only [Nat.cast_one, one_mul, AddCircle.coe_add]; abel
    · rw [hx2t] at h1
      refine ⟨_, hHsub.add_mem _ h1 _ h2, 1, by norm_num, arc_eq_vadd ?_⟩
      rw [show x₀ + y₀ + ((1 : ℕ) : ℝ) * t = (x₀ + t) + y₀ by push_cast; ring]
      simp only [AddCircle.coe_add]; abel
    · refine ⟨_, hHsub.add_mem _ h1 _ (hyB' _ ((Cs.mem_Y_iff _).2 ⟨c, hc, rfl⟩) h2), 2, le_rfl,
        arc_eq_vadd ?_⟩
      have e : ((x₀ + y₀ + ((2 : ℕ) : ℝ) * t : ℝ) : AddCircle N) =
          ((x₀ + t : ℝ) : AddCircle N) + ((y₀ + t : ℝ) : AddCircle N) := by
        rw [← AddCircle.coe_add]; congr 1; push_cast; ring
      rw [e, hx2t]; simp only [AddCircle.coe_add]; abel
  -- condition (a) by saturation, (b), and Step 5
  have hCT : (Cs.CT.card : ℝ) = Cs.P * Cs.Rmax.card := by rw [Cs.card_CT hN4, hP, Cs.card_X]
  have hCT' : (Cs.CT.card : ℝ) = Cs.Q * Cs.Cmax.card := by rw [Cs.card_CT hN4, hQ, Cs.card_Y]
  have satR := Cs.sat_rows Cs.Rmax Cs.CT
    (by rw [Finset.sum_congr rfl fun r _ => Cs.rowSum r, hCT]; simp [mul_comm])
    (fun r c hW hq => (Cs.mem_Rmax r).2 (Cs.max_of_pos r c hW (by simpa [CT] using hq)).1)
  have satC := Cs.sat_cols Cs.Cmax Cs.CT
    (by rw [Finset.sum_congr rfl fun c _ => Cs.colSum c, hCT']; simp [mul_comm])
    (fun r c hW hq => (Cs.mem_Cmax c).2 (Cs.max_of_pos r c hW (by simpa [CT] using hq)).2)
  have ha0 : 0 ≤ Cs.a := by obtain ⟨r, hr⟩ := Cs.exists_a; rw [← hr]; exact (Cs.lr_pos r).le
  have hb0 : 0 ≤ Cs.b := by obtain ⟨c, hc⟩ := Cs.exists_b; rw [← hc]; exact (Cs.lc_pos c).le
  have hall := Cs.step5 hN4 hHsub x₀ y₀ t 0 le_rfl ha0 hb0 Cs.Rmax Cs.Cmax
    (fun r hr => by simpa only [sub_zero] using rowform r hr)
    (fun c hc => by simpa only [sub_zero] using colform c hc)
    ⟨r1, hr1, Cs.Ir_eq r1 hr1⟩
    ⟨r2, hr2, by rw [Cs.Ir_eq r2 hr2, sub_zero]; congr 1; simp only [x₀, t]; ring⟩
    ⟨cA, hcA, Cs.Jc_eq cA hcA⟩
    ⟨cT, hcT, by rw [Cs.Jc_eq cT hcT, sub_zero]; exact arc_eq_of_coe_eq hcTe⟩
    Cs.CT (hZ x₀ y₀ cA hx0X hcA rfl)
    (by have := hZ (x₀ + t) y₀ cA hx0tX hcA rfl
        intro w hw; apply this; convert hw using 2 <;> ring)
    (by have := hZ (x₀ + t) (y₀ + t) cT hx0tX hcT hcTe
        intro w hw; apply this; convert hw using 2 <;> ring)
    hshape
    (fun r c hW hrc => hrc.elim (fun hr => satR r hr c hW) (fun hc => satC c hc r hW))
    (fun r r' hr hr' => by
      rw [(Cs.mem_Rmax r').1 hr']
      exact lt_of_le_of_ne (Cs.lr_le_a r) (fun e => hr ((Cs.mem_Rmax r).2 e)))
    (fun c c' hc hc' => by
      rw [(Cs.mem_Cmax c').1 hc']
      exact lt_of_le_of_ne (Cs.lc_le_b c) (fun e => hc ((Cs.mem_Cmax c).2 e)))
  have hCTuniv : Cs.CT = Finset.univ := Finset.eq_univ_of_forall hall
  have hl : (Cs.l : ℝ) = Cs.CT.card := by rw [hCTuniv]; simp
  have hPpos : 0 < Cs.P := by linarith [Cs.oneP]
  have hQpos : 0 < Cs.Q := by linarith [Cs.oneQ]
  have hRm : Cs.Rmax = Finset.univ := Cs.Rmax_eq_univ_of_card (by
    have := Cs.mP; rw [hl, hCT] at this
    exact le_of_eq (mul_right_cancel₀ hPpos.ne' (by linarith)))
  have hCn : Cs.Cmax = Finset.univ := Cs.Cmax_eq_univ_of_card (by
    have := Cs.nQ; rw [hl, hCT'] at this
    exact le_of_eq (mul_right_cancel₀ hQpos.ne' (by linarith)))
  refine ⟨hRm, hCn, hPQ, x₀, y₀, t, fun r => rowform r (hRm ▸ Finset.mem_univ r),
    fun c => colform c (hCn ▸ Finset.mem_univ c), ?_, ⟨r1, Cs.Ir_eq r1 hr1⟩,
    ⟨r2, by rw [Cs.Ir_eq r2 hr2]; exact arc_eq_of_coe_eq hx2t⟩, ⟨cA, Cs.Jc_eq cA hcA⟩,
    ⟨cT, by rw [Cs.Jc_eq cT hcT]; exact arc_eq_of_coe_eq hcTe⟩⟩
  intro ht
  apply hx12
  have : ((Cs.sr r2 : ℝ) : AddCircle N) - ((Cs.sr r1 : ℝ) : AddCircle N) = ((t : ℝ) : AddCircle N) := by
    rw [← AddCircle.coe_sub]
  rw [this]; exact ht

end Cells

end BridgePlan.Contact
