import P.Bridge.Contact.Classify

/-!
# 6.4, Step 8 of Lemma classify (the case `(1,1)`), and the output forms

Helpers: disjointness of rows, columns and colors; weight sums over sub-rectangles (`wsum`) with
their saturation lemmas. Then the output forms of the classification (`Alt1`, `Form1`, `Form2`) and
Step 8 (paper w5-contact.tex, Lemma classify, Step 8).
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

set_option linter.unusedSectionVars false

variable {N : ℝ} [hN : Fact (0 < N)] (Cs : Cells N)

namespace Cells

lemma Ir_disj {r r' : Fin Cs.m} (h : r ≠ r') : Disjoint (Cs.Ir r) (Cs.Ir r') :=
  Cs.hr.disjoint_arcs h

lemma Jc_disj {c c' : Fin Cs.n} (h : c ≠ c') : Disjoint (Cs.Jc c) (Cs.Jc c') :=
  Cs.hc.disjoint_arcs h

lemma row_eq_of_mem {r r' : Fin Cs.m} {x : AddCircle N} (h : x ∈ Cs.Ir r) (h' : x ∈ Cs.Ir r') :
    r = r' := by
  by_contra hne; exact Set.disjoint_left.1 (Cs.Ir_disj hne) h h'

lemma col_eq_of_mem {c c' : Fin Cs.n} {x : AddCircle N} (h : x ∈ Cs.Jc c) (h' : x ∈ Cs.Jc c') :
    c = c' := by
  by_contra hne; exact Set.disjoint_left.1 (Cs.Jc_disj hne) h h'

lemma color_eq_of_mem {q q' : Fin Cs.l} {x : AddCircle N} (h : x ∈ Cs.Kq q) (h' : x ∈ Cs.Kq q') :
    q = q' := by
  by_contra hne; exact Set.disjoint_left.1 (Cs.gdis hne) h h'

lemma start_mem_Ir (r : Fin Cs.m) : ((Cs.sr r : ℝ) : AddCircle N) ∈ Cs.Ir r :=
  mem_arc_self _ _ (Cs.lr_pos r).le

lemma start_mem_Jc (c : Fin Cs.n) : ((Cs.sc c : ℝ) : AddCircle N) ∈ Cs.Jc c :=
  mem_arc_self _ _ (Cs.lc_pos c).le

/-! ### weight sums over sub-rectangles -/

/-- the weight that the cells of `R × C` give to the colors of `Zf` -/
noncomputable def wsum (R : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n)) (Zf : Finset (Fin Cs.l)) :
    ℝ := ∑ r ∈ R, ∑ c ∈ C, (if Cs.col r c ∈ Zf then Cs.W r c else 0)

lemma wsum_nonneg (R : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n)) (Zf : Finset (Fin Cs.l)) :
    0 ≤ Cs.wsum R C Zf :=
  Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact Cs.W_nonneg r c
    · exact le_rfl

lemma wsum_empty_left (C : Finset (Fin Cs.n)) (Zf : Finset (Fin Cs.l)) : Cs.wsum ∅ C Zf = 0 := by
  simp [wsum]

lemma wsum_empty_mid (R : Finset (Fin Cs.m)) (Zf : Finset (Fin Cs.l)) : Cs.wsum R ∅ Zf = 0 := by
  simp [wsum]

/-- the weight of a family comes from two disjoint row sets -/
lemma card_eq_wsum_two (Zf : Finset (Fin Cs.l)) (R1 R2 : Finset (Fin Cs.m))
    (C1 C2 : Finset (Fin Cs.n)) (hR : Disjoint R1 R2)
    (h : ∀ r c, 0 < Cs.W r c → Cs.col r c ∈ Zf → (r ∈ R1 ∧ c ∈ C1) ∨ (r ∈ R2 ∧ c ∈ C2)) :
    (Zf.card : ℝ) = Cs.wsum R1 C1 Zf + Cs.wsum R2 C2 Zf := by
  classical
  rw [← Cs.weight_family Zf, wsum, wsum]
  set f : Fin Cs.m → Fin Cs.n → ℝ := fun r c => if Cs.col r c ∈ Zf then Cs.W r c else 0
  have hf : ∀ r c, f r c ≠ 0 → (r ∈ R1 ∧ c ∈ C1) ∨ (r ∈ R2 ∧ c ∈ C2) := by
    intro r c hne
    simp only [f] at hne
    split_ifs at hne with hq
    · exact h r c (lt_of_le_of_ne (Cs.W_nonneg r c) (Ne.symm hne)) hq
    · exact absurd rfl hne
  have row : ∀ r, ∑ c, f r c = (if r ∈ R1 then ∑ c ∈ C1, f r c else 0) +
      (if r ∈ R2 then ∑ c ∈ C2, f r c else 0) := by
    intro r
    by_cases h1 : r ∈ R1
    · have h2 : r ∉ R2 := Finset.disjoint_left.1 hR h1
      simp only [h1, h2, if_true, if_false, add_zero]
      rw [← Finset.sum_subset (Finset.subset_univ C1)]
      intro c _ hc
      by_contra hne
      rcases hf r c hne with ⟨_, h⟩ | ⟨h, _⟩
      · exact hc h
      · exact h2 h
    · simp only [h1, if_false, zero_add]
      by_cases h2 : r ∈ R2
      · simp only [h2, if_true]
        rw [← Finset.sum_subset (Finset.subset_univ C2)]
        intro c _ hc
        by_contra hne
        rcases hf r c hne with ⟨h, _⟩ | ⟨_, h⟩
        · exact h1 h
        · exact hc h
      · simp only [h2, if_false]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_contra hne
        rcases hf r c hne with ⟨h, _⟩ | ⟨h, _⟩
        · exact h1 h
        · exact h2 h
  rw [Finset.sum_congr rfl fun r _ => row r, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter]

/-- the weight of a family supported in one rectangle -/
lemma card_eq_wsum (Zf : Finset (Fin Cs.l)) (R : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n))
    (h : ∀ r c, 0 < Cs.W r c → Cs.col r c ∈ Zf → r ∈ R ∧ c ∈ C) :
    (Zf.card : ℝ) = Cs.wsum R C Zf := by
  have := Cs.card_eq_wsum_two Zf R ∅ C ∅ (Finset.disjoint_empty_right R)
    (fun r c hW hq => Or.inl (h r c hW hq))
  rw [this, wsum_empty_left, add_zero]

/-- two disjoint families against the same rows -/
lemma wsum_rows_le (R : Finset (Fin Cs.m)) (C1 C2 : Finset (Fin Cs.n)) (Z1 Z2 : Finset (Fin Cs.l))
    (hZ : Disjoint Z1 Z2) : Cs.wsum R C1 Z1 + Cs.wsum R C2 Z2 ≤ Cs.P * R.card := by
  classical
  rw [wsum, wsum, ← Finset.sum_add_distrib]
  have : ∀ r ∈ R, (∑ c ∈ C1, if Cs.col r c ∈ Z1 then Cs.W r c else 0) +
      (∑ c ∈ C2, if Cs.col r c ∈ Z2 then Cs.W r c else 0) ≤ Cs.P := by
    intro r _
    rw [← Cs.rowSum r]
    have e1 : (∑ c ∈ C1, if Cs.col r c ∈ Z1 then Cs.W r c else 0) ≤
        ∑ c, if Cs.col r c ∈ Z1 then Cs.W r c else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => by
        split_ifs; exacts [Cs.W_nonneg r c, le_rfl]
    have e2 : (∑ c ∈ C2, if Cs.col r c ∈ Z2 then Cs.W r c else 0) ≤
        ∑ c, if Cs.col r c ∈ Z2 then Cs.W r c else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => by
        split_ifs; exacts [Cs.W_nonneg r c, le_rfl]
    have e3 : (∑ c, if Cs.col r c ∈ Z1 then Cs.W r c else 0) +
        (∑ c, if Cs.col r c ∈ Z2 then Cs.W r c else 0) ≤ ∑ c, Cs.W r c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases h1 : Cs.col r c ∈ Z1
      · have h2 : Cs.col r c ∉ Z2 := Finset.disjoint_left.1 hZ h1
        simp [h1, h2]
      · split_ifs <;> linarith [Cs.W_nonneg r c]
    linarith
  calc _ ≤ ∑ r ∈ R, Cs.P := Finset.sum_le_sum this
    _ = Cs.P * R.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- two disjoint families against the same columns -/
lemma wsum_cols_le (R1 R2 : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n)) (Z1 Z2 : Finset (Fin Cs.l))
    (hZ : Disjoint Z1 Z2) : Cs.wsum R1 C Z1 + Cs.wsum R2 C Z2 ≤ Cs.Q * C.card := by
  classical
  have sw : ∀ R Z, Cs.wsum R C Z = ∑ c ∈ C, ∑ r ∈ R, (if Cs.col r c ∈ Z then Cs.W r c else 0) :=
    fun R Z => Finset.sum_comm
  rw [sw, sw, ← Finset.sum_add_distrib]
  have : ∀ c ∈ C, (∑ r ∈ R1, if Cs.col r c ∈ Z1 then Cs.W r c else 0) +
      (∑ r ∈ R2, if Cs.col r c ∈ Z2 then Cs.W r c else 0) ≤ Cs.Q := by
    intro c _
    rw [← Cs.colSum c]
    have e1 : (∑ r ∈ R1, if Cs.col r c ∈ Z1 then Cs.W r c else 0) ≤
        ∑ r, if Cs.col r c ∈ Z1 then Cs.W r c else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => by
        split_ifs; exacts [Cs.W_nonneg r c, le_rfl]
    have e2 : (∑ r ∈ R2, if Cs.col r c ∈ Z2 then Cs.W r c else 0) ≤
        ∑ r, if Cs.col r c ∈ Z2 then Cs.W r c else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => by
        split_ifs; exacts [Cs.W_nonneg r c, le_rfl]
    have e3 : (∑ r, if Cs.col r c ∈ Z1 then Cs.W r c else 0) +
        (∑ r, if Cs.col r c ∈ Z2 then Cs.W r c else 0) ≤ ∑ r, Cs.W r c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases h1 : Cs.col r c ∈ Z1
      · have h2 : Cs.col r c ∉ Z2 := Finset.disjoint_left.1 hZ h1
        simp [h1, h2]
      · split_ifs <;> linarith [Cs.W_nonneg r c]
    linarith
  calc _ ≤ ∑ c ∈ C, Cs.Q := Finset.sum_le_sum this
    _ = Cs.Q * C.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- saturated rows: if rows of `R` give all their weight `P |R|` to `Zf`, every positive cell of
such a row has its color in `Zf` -/
lemma sat_rows' (R : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n)) (Zf : Finset (Fin Cs.l))
    (h : Cs.P * R.card ≤ Cs.wsum R C Zf) :
    ∀ r ∈ R, ∀ c, 0 < Cs.W r c → Cs.col r c ∈ Zf := by
  classical
  intro r0 hr0 c0 hW0
  by_contra hq0
  have hlt : ∀ r ∈ R, (∑ c ∈ C, if Cs.col r c ∈ Zf then Cs.W r c else 0) ≤ Cs.P := by
    intro r _
    rw [← Cs.rowSum r]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun c _ _ => ?_).trans
      (Finset.sum_le_sum fun c _ => ?_)
    · split_ifs; exacts [Cs.W_nonneg r c, le_rfl]
    · split_ifs; exacts [le_rfl, Cs.W_nonneg r c]
  have hlt0 : (∑ c ∈ C, if Cs.col r0 c ∈ Zf then Cs.W r0 c else 0) < Cs.P := by
    rw [← Cs.rowSum r0]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) fun c _ _ => ?_).trans_lt
      (Finset.sum_lt_sum (fun c _ => ?_) ⟨c0, Finset.mem_univ _, ?_⟩)
    · split_ifs; exacts [Cs.W_nonneg r0 c, le_rfl]
    · split_ifs; exacts [le_rfl, Cs.W_nonneg r0 c]
    · simp only [hq0, if_false]; exact hW0
  have : Cs.wsum R C Zf < Cs.P * R.card := by
    rw [wsum]
    calc _ < ∑ r ∈ R, Cs.P := Finset.sum_lt_sum hlt ⟨r0, hr0, hlt0⟩
      _ = Cs.P * R.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- saturated columns -/
lemma sat_cols' (R : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n)) (Zf : Finset (Fin Cs.l))
    (h : Cs.Q * C.card ≤ Cs.wsum R C Zf) :
    ∀ c ∈ C, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Zf := by
  classical
  intro c0 hc0 r0 hW0
  by_contra hq0
  have hlt : ∀ c ∈ C, (∑ r ∈ R, if Cs.col r c ∈ Zf then Cs.W r c else 0) ≤ Cs.Q := by
    intro c _
    rw [← Cs.colSum c]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun r _ _ => ?_).trans
      (Finset.sum_le_sum fun r _ => ?_)
    · split_ifs; exacts [Cs.W_nonneg r c, le_rfl]
    · split_ifs; exacts [le_rfl, Cs.W_nonneg r c]
  have hlt0 : (∑ r ∈ R, if Cs.col r c0 ∈ Zf then Cs.W r c0 else 0) < Cs.Q := by
    rw [← Cs.colSum c0]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun r _ _ => ?_).trans_lt
      (Finset.sum_lt_sum (fun r _ => ?_) ⟨r0, Finset.mem_univ _, ?_⟩)
    · split_ifs; exacts [Cs.W_nonneg r c0, le_rfl]
    · split_ifs; exacts [le_rfl, Cs.W_nonneg r c0]
    · simp only [hq0, if_false]; exact hW0
  have : Cs.wsum R C Zf < Cs.Q * C.card := by
    rw [wsum, Finset.sum_comm]
    calc _ < ∑ c ∈ C, Cs.Q := Finset.sum_lt_sum hlt ⟨c0, hc0, hlt0⟩
      _ = Cs.Q * C.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- weight sums are monotone in the families -/
lemma wsum_mono (R : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n)) {Z Z' : Finset (Fin Cs.l)}
    (h : Z ⊆ Z') : Cs.wsum R C Z ≤ Cs.wsum R C Z' :=
  Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => by
    by_cases hq : Cs.col r c ∈ Z
    · simp [hq, h hq]
    · simp only [hq, if_false]; split_ifs; exacts [Cs.W_nonneg r c, le_rfl]

/-- weight sums add over disjoint families -/
lemma wsum_union (R : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n)) {Z Z' : Finset (Fin Cs.l)}
    (h : Disjoint Z Z') : Cs.wsum R C (Z ∪ Z') = Cs.wsum R C Z + Cs.wsum R C Z' := by
  classical
  rw [wsum, wsum, wsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h1 : Cs.col r c ∈ Z
  · have h2 : Cs.col r c ∉ Z' := Finset.disjoint_left.1 h h1
    simp [h1, h2]
  · simp [h1]

/-- weight sums are monotone in the rectangle -/
lemma wsum_mono_rect {R R' : Finset (Fin Cs.m)} {C C' : Finset (Fin Cs.n)} (Z : Finset (Fin Cs.l))
    (hR : R ⊆ R') (hC : C ⊆ C') : Cs.wsum R C Z ≤ Cs.wsum R' C' Z := by
  have nn : ∀ r c, 0 ≤ (if Cs.col r c ∈ Z then Cs.W r c else 0) := fun r c => by
    split_ifs; exacts [Cs.W_nonneg r c, le_rfl]
  calc Cs.wsum R C Z ≤ ∑ r ∈ R, ∑ c ∈ C', (if Cs.col r c ∈ Z then Cs.W r c else 0) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg hC fun c _ _ => nn r c
    _ ≤ Cs.wsum R' C' Z := Finset.sum_le_sum_of_subset_of_nonneg hR fun r _ _ =>
        Finset.sum_nonneg fun c _ => nn r c

end Cells

/-! ### the output forms of the classification -/

namespace Cells

/-- alternative (i): a multiplier puts all rows and all columns in arcs of length two -/
def Alt1 : Prop := ∃ k : ℕ, 0 < k ∧ ∃ σ τ : ℝ,
  (∀ r, ∀ x ∈ Cs.Ir r, k • x ∈ arc N σ 2) ∧ (∀ c, ∀ y ∈ Cs.Jc c, k • y ∈ arc N τ 2)

/-- alternative (ii), first form: rows `[x₀; a]`, columns `[y₀; b] ∪ [y₀ + t; b − d]` -/
structure Form1 (H : Finset (AddCircle N)) (x0 y0 t d : ℝ) : Prop where
  hH : IsFinSub H
  d0 : 0 ≤ d
  db : d < Cs.b
  rows : ∀ r, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N x0 Cs.a
  cols : ∀ c, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N y0 Cs.b ∨ Cs.Jc c = η +ᵥ arc N (y0 + t) (Cs.b - d)
  row0 : ∃ r, Cs.Ir r = arc N x0 Cs.a
  col0 : ∃ c, Cs.Jc c = arc N y0 Cs.b
  col1 : ∃ c, Cs.Jc c = arc N (y0 + t) (Cs.b - d)
  meas_a : (H.card : ℝ) * Cs.a = 1
  meas_b : (H.card : ℝ) * Cs.b + H.card * (Cs.b - d) = 1
  disj : ∀ η ∈ H, Disjoint (arc N (x0 + y0) (Cs.a + Cs.b))
    (η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d))

/-- alternative (ii), second form: rows `[x₀; a] ∪ [x₀ + t; a − d]`, columns
`[y₀; b] ∪ [y₀ + t; b − d]` -/
structure Form2 (H : Finset (AddCircle N)) (x0 y0 t d : ℝ) : Prop where
  hH : IsFinSub H
  d0 : 0 ≤ d
  da : d < Cs.a
  db : d < Cs.b
  rows : ∀ r, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N x0 Cs.a ∨ Cs.Ir r = η +ᵥ arc N (x0 + t) (Cs.a - d)
  cols : ∀ c, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N y0 Cs.b ∨ Cs.Jc c = η +ᵥ arc N (y0 + t) (Cs.b - d)
  row0 : ∃ r, Cs.Ir r = arc N x0 Cs.a
  row1 : ∃ r, Cs.Ir r = arc N (x0 + t) (Cs.a - d)
  col0 : ∃ c, Cs.Jc c = arc N y0 Cs.b
  col1 : ∃ c, Cs.Jc c = arc N (y0 + t) (Cs.b - d)
  meas_a : (H.card : ℝ) * Cs.a + H.card * (Cs.a - d) = 1
  meas_b : (H.card : ℝ) * Cs.b + H.card * (Cs.b - d) = 1
  disj01 : ∀ η ∈ H, Disjoint (arc N (x0 + y0) (Cs.a + Cs.b))
    (η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d))
  disj02 : ∀ η ∈ H, Disjoint (arc N (x0 + y0) (Cs.a + Cs.b))
    (η +ᵥ arc N (x0 + y0 + 2 * t) (Cs.a + Cs.b - 2 * d))
  disj12 : ∀ η ∈ H, Disjoint (arc N (x0 + y0 + t) (Cs.a + Cs.b - d))
    (η +ᵥ arc N (x0 + y0 + 2 * t) (Cs.a + Cs.b - 2 * d))

/-- the setting of Step 8 (case `(1,1)`): the largest rows start in `x₀ + H`, the largest columns
in `y₀ + H`, and the colors of length `T` are the `h` arcs of `[x₀ + y₀; T]` -/
structure S8 (H : Finset (AddCircle N)) (x0 y0 : ℝ) : Prop where
  hH : IsFinSub H
  rowsM : ∀ r ∈ Cs.Rmax, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N x0 Cs.a
  colsM : ∀ c ∈ Cs.Cmax, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N y0 Cs.b
  ctF : ∀ q ∈ Cs.CT, ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0) (Cs.a + Cs.b)
  ctAll : ∀ η ∈ H, ∃ q ∈ Cs.CT, Cs.Kq q = η +ᵥ arc N (x0 + y0) (Cs.a + Cs.b)
  cardCT : Cs.CT.card = H.card
  row0 : ∃ r ∈ Cs.Rmax, Cs.Ir r = arc N x0 Cs.a
  col0 : ∃ c ∈ Cs.Cmax, Cs.Jc c = arc N y0 Cs.b
  u_le : Cs.Rmax.card ≤ H.card
  v_le : Cs.Cmax.card ≤ H.card

variable (hN4 : 4 < N)
include hN4

open Classical in
/-- Step 8, setting: from the case `(1,1)` of Kneser's step -/
theorem s8_of_kneser
    (hXH : (Cs.X + (Cs.X + Cs.Y).addStab).card = 1 * (Cs.X + Cs.Y).addStab.card)
    (hYH : (Cs.Y + (Cs.X + Cs.Y).addStab).card = 1 * (Cs.X + Cs.Y).addStab.card) :
    ∃ x0 y0 : ℝ, Cs.S8 (Cs.X + Cs.Y).addStab x0 y0 := by
  set H := (Cs.X + Cs.Y).addStab with hHdef
  obtain ⟨r0, hr0⟩ := Cs.exists_a
  obtain ⟨c0, hc0⟩ := Cs.exists_b
  have hr0m : r0 ∈ Cs.Rmax := (Cs.mem_Rmax r0).2 hr0
  have hc0m : c0 ∈ Cs.Cmax := (Cs.mem_Cmax c0).2 hc0
  have hXne : Cs.X.Nonempty := ⟨_, (Cs.mem_X_iff _).2 ⟨r0, hr0m, rfl⟩⟩
  have hYne : Cs.Y.Nonempty := ⟨_, (Cs.mem_Y_iff _).2 ⟨c0, hc0m, rfl⟩⟩
  have hXYne : (Cs.X + Cs.Y).Nonempty := hXne.add hYne
  have hHsub : IsFinSub H := isFinSub_addStab' hXYne
  set x0 : ℝ := Cs.sr r0
  set y0 : ℝ := Cs.sc c0
  have hx0 : ((x0 : ℝ) : AddCircle N) ∈ Cs.X := (Cs.mem_X_iff _).2 ⟨r0, hr0m, rfl⟩
  have hy0 : ((y0 : ℝ) : AddCircle N) ∈ Cs.Y := (Cs.mem_Y_iff _).2 ⟨c0, hc0m, rfl⟩
  -- one coset each
  have coset : ∀ (S : Finset (AddCircle N)) (s : AddCircle N), s ∈ S →
      (S + H).card = 1 * H.card → ∀ x ∈ S, x - s ∈ H := by
    intro S s hs hSH x hx
    have hsub : s +ᵥ H ⊆ S + H := by
      intro w hw
      obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 hw
      exact Finset.add_mem_add hs hη
    have heq : s +ᵥ H = S + H :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hSH, Finset.card_vadd_finset, one_mul])
    have : x ∈ s +ᵥ H := by rw [heq]; simpa using Finset.add_mem_add hx (hHsub.zero_mem)
    obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 this
    simpa [vadd_eq_add] using hη
  have hXc := coset Cs.X _ hx0 hXH
  have hYc := coset Cs.Y _ hy0 hYH
  -- `X + Y` is the coset `x₀ + y₀ + H`
  have hXYsub : Cs.X + Cs.Y ⊆ ((x0 + y0 : ℝ) : AddCircle N) +ᵥ H := by
    intro w hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hw
    refine Finset.mem_vadd_finset.2 ⟨(x - x0) + (y - y0), hHsub.add_mem _ (hXc x hx) _ (hYc y hy), ?_⟩
    rw [vadd_eq_add, AddCircle.coe_add]; abel
  have hXYsup : ((x0 + y0 : ℝ) : AddCircle N) +ᵥ H ⊆ Cs.X + Cs.Y := by
    intro w hw
    obtain ⟨η, hη, rfl⟩ := Finset.mem_vadd_finset.1 hw
    have h1 : ((x0 + y0 : ℝ) : AddCircle N) ∈ Cs.X + Cs.Y := by
      rw [AddCircle.coe_add]; exact Finset.add_mem_add hx0 hy0
    have := (Finset.mem_addStab' hXYne).1 hη _ h1
    rw [vadd_eq_add]; convert this using 1; abel
  have hXYeq : Cs.X + Cs.Y = ((x0 + y0 : ℝ) : AddCircle N) +ᵥ H :=
    Finset.Subset.antisymm hXYsub hXYsup
  have hcardXY : (Cs.X + Cs.Y).card = H.card := by rw [hXYeq, Finset.card_vadd_finset]
  refine ⟨x0, y0, ⟨hHsub, ?_, ?_, ?_, ?_, ?_, ⟨r0, hr0m, ?_⟩, ⟨c0, hc0m, ?_⟩, ?_, ?_⟩⟩
  · intro r hr
    refine ⟨_, hXc _ ((Cs.mem_X_iff _).2 ⟨r, hr, rfl⟩), ?_⟩
    rw [Cs.Ir_eq r hr]; exact arc_eq_vadd (by abel)
  · intro c hc
    refine ⟨_, hYc _ ((Cs.mem_Y_iff _).2 ⟨c, hc, rfl⟩), ?_⟩
    rw [Cs.Jc_eq c hc]; exact arc_eq_vadd (by abel)
  · intro q hq
    have hgq : Cs.g q = Cs.a + Cs.b := by simpa [CT] using hq
    obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
    obtain ⟨hr, hc⟩ := Cs.max_of_pos r c hW hgq
    obtain ⟨h1, h2⟩ := Cs.max_cell hN4 r c hr hc
    refine ⟨_, hHsub.add_mem _ (hXc _ ((Cs.mem_X_iff _).2 ⟨r, (Cs.mem_Rmax r).2 hr, rfl⟩)) _
      (hYc _ ((Cs.mem_Y_iff _).2 ⟨c, (Cs.mem_Cmax c).2 hc, rfl⟩)), ?_⟩
    rw [Kq, h1]
    exact arc_eq_vadd (by rw [h2, AddCircle.coe_add, AddCircle.coe_add]; abel)
  · intro η hη
    have hw : η + ((x0 + y0 : ℝ) : AddCircle N) ∈ Cs.X + Cs.Y := by
      rw [hXYeq]; exact Finset.mem_vadd_finset.2 ⟨η, hη, by rw [vadd_eq_add, add_comm]⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.1 hw
    obtain ⟨r, hr, rfl⟩ := (Cs.mem_X_iff _).1 hx
    obtain ⟨c, hc, rfl⟩ := (Cs.mem_Y_iff _).1 hy
    obtain ⟨h1, h2⟩ := Cs.max_cell hN4 r c ((Cs.mem_Rmax r).1 hr) ((Cs.mem_Cmax c).1 hc)
    refine ⟨Cs.col r c, by simpa [CT] using h1, ?_⟩
    rw [Kq, h1]
    exact arc_eq_vadd (by rw [h2, AddCircle.coe_add, hxy])
  · rw [Cs.card_CT hN4, hcardXY]
  · exact Cs.Ir_eq r0 hr0m
  · exact Cs.Jc_eq c0 hc0m
  · rw [← Cs.card_X]
    exact (Finset.card_le_card (Finset.subset_add_addStab hXYne)).trans (by rw [hXH, one_mul])
  · rw [← Cs.card_Y]
    exact (Finset.card_le_card (Finset.subset_add_addStab hXYne)).trans (by rw [hYH, one_mul])

end Cells

/-! ### Step 8: helpers on `hset` and arcs -/

/-- the subgroup given by an `IsFinSub` -/
def IsFinSub.toAddSubgroup {H : Finset (AddCircle N)} (hH : IsFinSub H) :
    AddSubgroup (AddCircle N) where
  carrier := ↑H
  add_mem' := fun ha hb => hH.add_mem _ ha _ hb
  zero_mem' := hH.zero_mem
  neg_mem' := fun ha => hH.neg_mem _ ha

lemma IsFinSub.card_nsmul {H : Finset (AddCircle N)} (hH : IsFinSub H) {η : AddCircle N}
    (hη : η ∈ H) : H.card • η = 0 := by
  have hc : Nat.card hH.toAddSubgroup = H.card := by
    change Nat.card (↑H : Set (AddCircle N)) = H.card
    exact Nat.card_eq_finsetCard H
  have := card_nsmul_eq_zero' (x := (⟨η, hη⟩ : hH.toAddSubgroup))
  rw [hc] at this
  exact congrArg Subtype.val this

lemma hset_add_mem {H : Finset (AddCircle N)} (hH : IsFinSub H) {η x : AddCircle N} {σ c : ℝ}
    (hη : η ∈ H) (hx : x ∈ hset H σ c) : η + x ∈ hset H σ c := by
  obtain ⟨η', hη', hx⟩ := mem_iUnion₂.1 hx
  obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.1 hx
  exact mem_iUnion₂.2 ⟨η + η', hH.add_mem _ hη _ hη',
    Set.mem_vadd_set.2 ⟨y, hy, by simp only [vadd_eq_add, add_assoc]⟩⟩

/-- multiplication by `|H|` sends `[σ; c]` into one arc -/
lemma hset_nsmul {H : Finset (AddCircle N)} (hH : IsFinSub H) {x : AddCircle N} {σ c : ℝ}
    (hx : x ∈ hset H σ c) : H.card • x ∈ arc N (H.card * σ) (H.card * c) := by
  obtain ⟨η, hη, hx⟩ := mem_iUnion₂.1 hx
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := Set.mem_vadd_set.1 hx
  refine ⟨H.card * y, ⟨?_, ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg _)
  · have := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg (α := ℝ) H.card); linarith
  · rw [vadd_eq_add, smul_add, hH.card_nsmul hη, zero_add, ← AddCircle.coe_nsmul, nsmul_eq_mul]

lemma arc_start_eq {σ σ' ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓN : 2 * ℓ < N) (h : arc N σ ℓ = arc N σ' ℓ) :
    ((σ : ℝ) : AddCircle N) = σ' :=
  (start_eq_of_subset hℓ hℓN le_rfl h.le).1

lemma arc_add_vadd {σ τ ℓ ℓ' : ℝ} (η : AddCircle N) (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    arc N σ ℓ + (η +ᵥ arc N τ ℓ') = η +ᵥ arc N (σ + τ) (ℓ + ℓ') := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective η
  rw [← arc_eq_vadd (σ := e + τ) (by rw [AddCircle.coe_add]), arc_add_arc hℓ hℓ']
  exact arc_eq_vadd (by rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_add]; abel)

lemma vadd_add_arc {σ τ ℓ ℓ' : ℝ} (η : AddCircle N) (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    (η +ᵥ arc N σ ℓ) + arc N τ ℓ' = η +ᵥ arc N (σ + τ) (ℓ + ℓ') := by
  rw [add_comm, arc_add_vadd η hℓ' hℓ, add_comm τ, add_comm ℓ']

lemma vadd_subset_hset {H : Finset (AddCircle N)} (hH : IsFinSub H) {x η : AddCircle N}
    {σ τ c c' : ℝ} (hx : x ∈ hset H σ c) (hη : η ∈ H) :
    x +ᵥ (η +ᵥ arc N τ c') ⊆ hset H (σ + τ) (c + c') := by
  rintro _ ⟨w, hw, rfl⟩
  exact add_mem_hset hH hx (vadd_arc_sub_hset hη τ c' hw)

namespace Cells

/-- an offending row: not inside `[x₀; a]` -/
def offR (H : Finset (AddCircle N)) (x0 : ℝ) (r : Fin Cs.m) : Prop := ¬ Cs.Ir r ⊆ hset H x0 Cs.a
/-- an offending column: not inside `[y₀; b]` -/
def offC (H : Finset (AddCircle N)) (y0 : ℝ) (c : Fin Cs.n) : Prop := ¬ Cs.Jc c ⊆ hset H y0 Cs.b

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 : ℝ}

lemma a_pos : 0 < Cs.a := by obtain ⟨r, hr⟩ := Cs.exists_a; rw [← hr]; exact Cs.lr_pos r
lemma b_pos : 0 < Cs.b := by obtain ⟨c, hc⟩ := Cs.exists_b; rw [← hc]; exact Cs.lc_pos c
lemma a_le : Cs.a ≤ 1 := by obtain ⟨r, hr⟩ := Cs.exists_a; rw [← hr]; exact Cs.lr_le r
lemma b_le : Cs.b ≤ 1 := by obtain ⟨c, hc⟩ := Cs.exists_b; rw [← hc]; exact Cs.lc_le c

/-- the colors of length `T` cover `[x₀ + y₀; T]` -/
lemma S8.hset_sub (S : Cs.S8 H x0 y0) :
    hset H (x0 + y0) (Cs.a + Cs.b) ⊆ ⋃ q ∈ Cs.CT, Cs.Kq q := by
  intro w hw
  obtain ⟨η, hη, hw⟩ := mem_iUnion₂.1 hw
  obtain ⟨q, hq, hqe⟩ := S.ctAll η hη
  exact mem_iUnion₂.2 ⟨q, hq, hqe ▸ hw⟩

/-- Claim 1: a positive cell of two non-offending intervals has length `T` -/
lemma S8.noff_ct (S : Cs.S8 H x0 y0) {r : Fin Cs.m} {c : Fin Cs.n} (hW : 0 < Cs.W r c)
    (hr : ¬ Cs.offR H x0 r) (hc : ¬ Cs.offC H y0 c) : Cs.col r c ∈ Cs.CT := by
  simp only [offR, offC, not_not] at hr hc
  have hsub : Cs.Ir r + Cs.Jc c ⊆ hset H (x0 + y0) (Cs.a + Cs.b) :=
    (Set.add_subset_add hr hc).trans (hset_add_subset S.hH _ _ _ _)
  have hp : ((Cs.sr r : ℝ) : AddCircle N) + Cs.sc c ∈ Cs.Ir r + Cs.Jc c :=
    Set.add_mem_add (Cs.start_mem_Ir r) (Cs.start_mem_Jc c)
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (S.hset_sub hN4 (hsub hp))
  rw [Cs.cell_eq hN4 r c hW] at hp
  rw [Cs.color_eq_of_mem hp hpq]; exact hq

lemma S8.max_noffR (S : Cs.S8 H x0 y0) {r : Fin Cs.m} (hr : r ∈ Cs.Rmax) : ¬ Cs.offR H x0 r := by
  obtain ⟨η, hη, he⟩ := S.rowsM r hr
  simp only [offR, not_not, he]; exact vadd_arc_sub_hset hη _ _

lemma S8.max_noffC (S : Cs.S8 H x0 y0) {c : Fin Cs.n} (hc : c ∈ Cs.Cmax) : ¬ Cs.offC H y0 c := by
  obtain ⟨η, hη, he⟩ := S.colsM c hc
  simp only [offC, not_not, he]; exact vadd_arc_sub_hset hη _ _

lemma S8.offR_lt (S : Cs.S8 H x0 y0) {r : Fin Cs.m} (h : Cs.offR H x0 r) : Cs.lr r < Cs.a :=
  lt_of_le_of_ne (Cs.lr_le_a r) fun e => S.max_noffR hN4 ((Cs.mem_Rmax r).2 e) h

lemma S8.offC_lt (S : Cs.S8 H x0 y0) {c : Fin Cs.n} (h : Cs.offC H y0 c) : Cs.lc c < Cs.b :=
  lt_of_le_of_ne (Cs.lc_le_b c) fun e => S.max_noffC hN4 ((Cs.mem_Cmax c).2 e) h

/-- Claim 2: an offending row with a largest column is not in a color of length `T` -/
lemma S8.offR_ct (S : Cs.S8 H x0 y0) {r : Fin Cs.m} {c : Fin Cs.n} (h : Cs.offR H x0 r)
    (hc : c ∈ Cs.Cmax) : Cs.col r c ∉ Cs.CT := by
  intro hq
  apply h
  obtain ⟨η, hη, hK⟩ := S.ctF _ hq
  obtain ⟨η', hη', hJ⟩ := S.colsM c hc
  intro x hx
  have hsub : (x + η') +ᵥ arc N y0 Cs.b ⊆ η +ᵥ arc N (x0 + y0) (Cs.a + Cs.b) := by
    rw [← hK]
    rintro _ ⟨w, hw, rfl⟩
    apply Cs.cell_sub hN4 r c
    refine ⟨x, hx, η' + w, ?_, ?_⟩
    · rw [hJ]; exact ⟨w, hw, rfl⟩
    · simp only [vadd_eq_add]; abel
  have := mem_hset_of_vadd_subset hN.out S.hH hη (b_pos hN4).le
    (by linarith [a_le hN4 (Cs := Cs), b_le hN4 (Cs := Cs)]) hsub
  rw [show x0 + y0 - y0 = x0 by ring, show Cs.a + Cs.b - Cs.b = Cs.a by ring] at this
  have := hset_add_mem S.hH (S.hH.neg_mem _ hη') this
  simpa using this

lemma S8.offC_ct (S : Cs.S8 H x0 y0) {r : Fin Cs.m} {c : Fin Cs.n} (h : Cs.offC H y0 c)
    (hr : r ∈ Cs.Rmax) : Cs.col r c ∉ Cs.CT := by
  intro hq
  apply h
  obtain ⟨η, hη, hK⟩ := S.ctF _ hq
  obtain ⟨η', hη', hI⟩ := S.rowsM r hr
  intro y hy
  have hsub : (y + η') +ᵥ arc N x0 Cs.a ⊆ η +ᵥ arc N (x0 + y0) (Cs.a + Cs.b) := by
    rw [← hK]
    rintro _ ⟨w, hw, rfl⟩
    apply Cs.cell_sub hN4 r c
    refine ⟨η' + w, ?_, y, hy, ?_⟩
    · rw [hI]; exact ⟨w, hw, rfl⟩
    · simp only [vadd_eq_add]; abel
  have := mem_hset_of_vadd_subset hN.out S.hH hη (a_pos hN4).le
    (by linarith [a_le hN4 (Cs := Cs), b_le hN4 (Cs := Cs)]) hsub
  rw [show x0 + y0 - x0 = y0 by ring, show Cs.a + Cs.b - Cs.a = Cs.b by ring] at this
  have := hset_add_mem S.hH (S.hH.neg_mem _ hη') this
  simpa using this

/-- every color outside `[x₀ + y₀; T]` has length at most `T − d` -/
lemma S8.g_le_d (S : Cs.S8 H x0 y0) {d : ℝ}
    (hdR : ∀ r, Cs.offR H x0 r → d ≤ Cs.a - Cs.lr r)
    (hdC : ∀ c, Cs.offC H y0 c → d ≤ Cs.b - Cs.lc c) {q : Fin Cs.l} (hq : q ∉ Cs.CT) :
    Cs.g q ≤ Cs.a + Cs.b - d := by
  obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
  have hf := Cs.fill r c hW
  have e : Cs.g (Cs.col r c) = Cs.lr r + Cs.lc c := hf
  by_cases hr : Cs.offR H x0 r
  · linarith [hdR r hr, Cs.lc_le_b c]
  by_cases hc : Cs.offC H y0 c
  · linarith [hdC c hc, Cs.lr_le_a r]
  exact absurd (S.noff_ct hN4 hW hr hc) hq

/-- Claim 2': a row of drop `d` with a largest column fills a color of length `T − d` -/
lemma S8.dropR_color (S : Cs.S8 H x0 y0) {d : ℝ}
    (hdR : ∀ r, Cs.offR H x0 r → d ≤ Cs.a - Cs.lr r)
    (hdC : ∀ c, Cs.offC H y0 c → d ≤ Cs.b - Cs.lc c) {r : Fin Cs.m} {c : Fin Cs.n}
    (h : Cs.offR H x0 r) (hl : Cs.lr r = Cs.a - d) (hc : c ∈ Cs.Cmax) :
    Cs.col r c ∉ Cs.CT ∧ Cs.g (Cs.col r c) = Cs.a + Cs.b - d ∧
      Cs.Kq (Cs.col r c) = Cs.Ir r + Cs.Jc c := by
  have hq := S.offR_ct hN4 h hc
  have hlc : Cs.lc c = Cs.b := (Cs.mem_Cmax c).1 hc
  have h1 := S.g_le_d hN4 hdR hdC hq
  have h2 := Cs.len_le hN4 r c
  have hg : Cs.g (Cs.col r c) = Cs.a + Cs.b - d := by linarith
  refine ⟨hq, hg, ?_⟩
  have hsub := Cs.cell_sub hN4 r c
  rw [Ir, Jc, arc_add_arc (Cs.lr_pos r).le (Cs.lc_pos c).le, Kq] at hsub ⊢
  rw [hg] at hsub ⊢
  rw [show Cs.lr r + Cs.lc c = Cs.a + Cs.b - d by linarith] at hsub ⊢
  exact (arc_eq_of_subset (by linarith [Cs.lr_pos r, Cs.lc_pos c]) (by
    rw [← hg]; exact Cs.glt _) hsub).symm

lemma S8.dropC_color (S : Cs.S8 H x0 y0) {d : ℝ}
    (hdR : ∀ r, Cs.offR H x0 r → d ≤ Cs.a - Cs.lr r)
    (hdC : ∀ c, Cs.offC H y0 c → d ≤ Cs.b - Cs.lc c) {r : Fin Cs.m} {c : Fin Cs.n}
    (h : Cs.offC H y0 c) (hl : Cs.lc c = Cs.b - d) (hr : r ∈ Cs.Rmax) :
    Cs.col r c ∉ Cs.CT ∧ Cs.g (Cs.col r c) = Cs.a + Cs.b - d ∧
      Cs.Kq (Cs.col r c) = Cs.Ir r + Cs.Jc c := by
  have hq := S.offC_ct hN4 h hr
  have hlr : Cs.lr r = Cs.a := (Cs.mem_Rmax r).1 hr
  have h1 := S.g_le_d hN4 hdR hdC hq
  have h2 := Cs.len_le hN4 r c
  have hg : Cs.g (Cs.col r c) = Cs.a + Cs.b - d := by linarith
  refine ⟨hq, hg, ?_⟩
  have hsub := Cs.cell_sub hN4 r c
  rw [Ir, Jc, arc_add_arc (Cs.lr_pos r).le (Cs.lc_pos c).le, Kq] at hsub ⊢
  rw [hg] at hsub ⊢
  rw [show Cs.lr r + Cs.lc c = Cs.a + Cs.b - d by linarith] at hsub ⊢
  exact (arc_eq_of_subset (by linarith [Cs.lr_pos r, Cs.lc_pos c]) (by
    rw [← hg]; exact Cs.glt _) hsub).symm

/-- Claim 3: a positive cell filling a color of length `T − d` outside `[x₀ + y₀; T]` is an
interval of drop `d` with a largest interval of the other side -/
lemma S8.pos_drop (S : Cs.S8 H x0 y0) {d : ℝ}
    (hdR : ∀ r, Cs.offR H x0 r → d ≤ Cs.a - Cs.lr r)
    (hdC : ∀ c, Cs.offC H y0 c → d ≤ Cs.b - Cs.lc c) {r : Fin Cs.m} {c : Fin Cs.n}
    (hW : 0 < Cs.W r c) (hq : Cs.col r c ∉ Cs.CT) (hg : Cs.g (Cs.col r c) = Cs.a + Cs.b - d) :
    (Cs.offR H x0 r ∧ Cs.lr r = Cs.a - d ∧ c ∈ Cs.Cmax) ∨
      (r ∈ Cs.Rmax ∧ Cs.offC H y0 c ∧ Cs.lc c = Cs.b - d) := by
  have e : Cs.lr r + Cs.lc c = Cs.a + Cs.b - d := by rw [← hg]; exact (Cs.fill r c hW).symm
  by_cases hr : Cs.offR H x0 r
  · have := hdR r hr
    have := Cs.lc_le_b c
    exact Or.inl ⟨hr, by linarith, (Cs.mem_Cmax c).2 (by linarith)⟩
  by_cases hc : Cs.offC H y0 c
  · have := hdC c hc
    have := Cs.lr_le_a r
    exact Or.inr ⟨(Cs.mem_Rmax r).2 (by linarith), hc, by linarith⟩
  exact absurd (S.noff_ct hN4 hW hr hc) hq

end Cells

lemma arc_mono_len {σ ℓ ℓ' : ℝ} (h : ℓ ≤ ℓ') : arc N σ ℓ ⊆ arc N σ ℓ' := by
  rintro _ ⟨y, hy, rfl⟩; exact ⟨y, ⟨hy.1, by linarith [hy.2]⟩, rfl⟩

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 : ℝ}

/-- a row equal to a moved arc of its own length starts at the moved start -/
lemma start_of_Ir_eq {r : Fin Cs.m} {η : AddCircle N} {ρ ℓ : ℝ} (hl : Cs.lr r = ℓ)
    (h : Cs.Ir r = η +ᵥ arc N ρ ℓ) : ((Cs.sr r : ℝ) : AddCircle N) = η + ρ := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective η
  rw [← arc_eq_vadd (σ := e + ρ) (by rw [AddCircle.coe_add]), Ir, hl] at h
  rw [arc_start_eq (by rw [← hl]; exact (Cs.lr_pos r).le)
    (by rw [← hl]; linarith [Cs.lr_le r]) h, AddCircle.coe_add]

lemma start_of_Jc_eq {c : Fin Cs.n} {η : AddCircle N} {ρ ℓ : ℝ} (hl : Cs.lc c = ℓ)
    (h : Cs.Jc c = η +ᵥ arc N ρ ℓ) : ((Cs.sc c : ℝ) : AddCircle N) = η + ρ := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective η
  rw [← arc_eq_vadd (σ := e + ρ) (by rw [AddCircle.coe_add]), Jc, hl] at h
  rw [arc_start_eq (by rw [← hl]; exact (Cs.lc_pos c).le)
    (by rw [← hl]; linarith [Cs.lc_le c]) h, AddCircle.coe_add]

open Classical in
/-- rows forming moved copies of one arc: at most `|H|` of them, and all copies once there are
`|H|` -/
lemma rows_coset (hH : IsFinSub H) (R : Finset (Fin Cs.m)) (ρ ℓ : ℝ)
    (hl : ∀ r ∈ R, Cs.lr r = ℓ) (hR : ∀ r ∈ R, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N ρ ℓ) :
    R.card ≤ H.card ∧ (R.card = H.card → ∀ η ∈ H, ∃ r ∈ R, Cs.Ir r = η +ᵥ arc N ρ ℓ) := by
  set S := R.image fun r : Fin Cs.m => ((Cs.sr r : ℝ) : AddCircle N)
  have hS : S.card = R.card := Finset.card_image_of_injective _ Cs.hr.inj_lefts
  have hsub : S ⊆ ((ρ : ℝ) : AddCircle N) +ᵥ H := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨η, hη, he⟩ := hR r hr
    exact Finset.mem_vadd_finset.2 ⟨η, hη, by rw [start_of_Ir_eq hN4 (hl r hr) he, vadd_eq_add,
      add_comm]⟩
  have hle : R.card ≤ H.card := by
    rw [← hS, ← Finset.card_vadd_finset ((ρ : ℝ) : AddCircle N) H]; exact Finset.card_le_card hsub
  refine ⟨hle, fun hc η hη => ?_⟩
  have heq : S = ((ρ : ℝ) : AddCircle N) +ᵥ H :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_vadd_finset, hS, hc])
  have hm : ((ρ : ℝ) : AddCircle N) + η ∈ S := by
    rw [heq]; exact Finset.mem_vadd_finset.2 ⟨η, hη, rfl⟩
  obtain ⟨r, hr, hre⟩ := Finset.mem_image.1 hm
  refine ⟨r, hr, ?_⟩
  rw [Ir, hl r hr]; exact arc_eq_vadd (by rw [hre]; abel)

open Classical in
lemma cols_coset (hH : IsFinSub H) (C : Finset (Fin Cs.n)) (ρ ℓ : ℝ)
    (hl : ∀ c ∈ C, Cs.lc c = ℓ) (hC : ∀ c ∈ C, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N ρ ℓ) :
    C.card ≤ H.card ∧ (C.card = H.card → ∀ η ∈ H, ∃ c ∈ C, Cs.Jc c = η +ᵥ arc N ρ ℓ) := by
  set S := C.image fun c : Fin Cs.n => ((Cs.sc c : ℝ) : AddCircle N)
  have hS : S.card = C.card := Finset.card_image_of_injective _ Cs.hc.inj_lefts
  have hsub : S ⊆ ((ρ : ℝ) : AddCircle N) +ᵥ H := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨η, hη, he⟩ := hC c hc
    exact Finset.mem_vadd_finset.2 ⟨η, hη, by rw [start_of_Jc_eq hN4 (hl c hc) he, vadd_eq_add,
      add_comm]⟩
  have hle : C.card ≤ H.card := by
    rw [← hS, ← Finset.card_vadd_finset ((ρ : ℝ) : AddCircle N) H]; exact Finset.card_le_card hsub
  refine ⟨hle, fun hc η hη => ?_⟩
  have heq : S = ((ρ : ℝ) : AddCircle N) +ᵥ H :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_vadd_finset, hS, hc])
  have hm : ((ρ : ℝ) : AddCircle N) + η ∈ S := by
    rw [heq]; exact Finset.mem_vadd_finset.2 ⟨η, hη, rfl⟩
  obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 hm
  refine ⟨c, hc, ?_⟩
  rw [Jc, hl c hc]; exact arc_eq_vadd (by rw [hce]; abel)

/-- cells of one row with columns of equal length: distinct colors -/
lemma col_inj_row {r : Fin Cs.m} {c c' : Fin Cs.n} (hl : Cs.lc c = Cs.lc c')
    (h : Cs.Ir r + Cs.Jc c = Cs.Ir r + Cs.Jc c') : c = c' := by
  rw [Ir, Jc, Jc, arc_add_arc (Cs.lr_pos r).le (Cs.lc_pos c).le,
    arc_add_arc (Cs.lr_pos r).le (Cs.lc_pos c').le, hl] at h
  have := arc_start_eq (by linarith [Cs.lr_pos r, Cs.lc_pos c'])
    (by linarith [Cs.lr_le r, Cs.lc_le c']) h
  rw [AddCircle.coe_add, AddCircle.coe_add, add_right_inj] at this
  exact Cs.col_eq_of_mem (Cs.start_mem_Jc c) (this ▸ Cs.start_mem_Jc c')

lemma row_inj_col {c : Fin Cs.n} {r r' : Fin Cs.m} (hl : Cs.lr r = Cs.lr r')
    (h : Cs.Ir r + Cs.Jc c = Cs.Ir r' + Cs.Jc c) : r = r' := by
  rw [Ir, Ir, Jc, arc_add_arc (Cs.lr_pos r).le (Cs.lc_pos c).le,
    arc_add_arc (Cs.lr_pos r').le (Cs.lc_pos c).le, hl] at h
  have := arc_start_eq (by linarith [Cs.lr_pos r', Cs.lc_pos c])
    (by linarith [Cs.lr_le r', Cs.lc_le c]) h
  rw [AddCircle.coe_add, AddCircle.coe_add, add_left_inj] at this
  exact Cs.row_eq_of_mem (Cs.start_mem_Ir r) (this ▸ Cs.start_mem_Ir r')

/-- `u a ≤ 1`, `v b ≤ 1` -/
lemma ua_le : (Cs.Rmax.card : ℝ) * Cs.a ≤ 1 := by
  rw [← Cs.lenr]
  calc (Cs.Rmax.card : ℝ) * Cs.a = ∑ r ∈ Cs.Rmax, Cs.lr r := by
        rw [Finset.sum_congr rfl fun r hr => (Cs.mem_Rmax r).1 hr, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r, Cs.lr r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun r _ _ => (Cs.lr_pos r).le
    _ = _ := rfl

lemma vb_le : (Cs.Cmax.card : ℝ) * Cs.b ≤ 1 := by
  rw [← Cs.lenc]
  calc (Cs.Cmax.card : ℝ) * Cs.b = ∑ c ∈ Cs.Cmax, Cs.lc c := by
        rw [Finset.sum_congr rfl fun c hc => (Cs.mem_Cmax c).1 hc, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c, Cs.lc c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun c _ _ => (Cs.lc_pos c).le
    _ = _ := rfl

/-- with `u = h`, the largest rows are all the arcs of `[x₀; a]`, and every other row offends -/
lemma S8.allR (S : Cs.S8 H x0 y0) (hu : Cs.Rmax.card = H.card) :
    ∀ η ∈ H, ∃ r ∈ Cs.Rmax, Cs.Ir r = η +ᵥ arc N x0 Cs.a :=
  (rows_coset hN4 S.hH Cs.Rmax x0 Cs.a (fun r hr => (Cs.mem_Rmax r).1 hr) S.rowsM).2 hu

lemma S8.allC (S : Cs.S8 H x0 y0) (hv : Cs.Cmax.card = H.card) :
    ∀ η ∈ H, ∃ c ∈ Cs.Cmax, Cs.Jc c = η +ᵥ arc N y0 Cs.b :=
  (cols_coset hN4 S.hH Cs.Cmax y0 Cs.b (fun c hc => (Cs.mem_Cmax c).1 hc) S.colsM).2 hv

lemma S8.offR_of_not_max (S : Cs.S8 H x0 y0) (hu : Cs.Rmax.card = H.card) {r : Fin Cs.m}
    (hr : r ∉ Cs.Rmax) : Cs.offR H x0 r := by
  intro hsub
  obtain ⟨η, hη, hm⟩ := mem_iUnion₂.1 (hsub (Cs.start_mem_Ir r))
  obtain ⟨r', hr', he⟩ := S.allR hN4 hu η hη
  rw [← he] at hm
  exact hr (Cs.row_eq_of_mem (Cs.start_mem_Ir r) hm ▸ hr')

lemma S8.offC_of_not_max (S : Cs.S8 H x0 y0) (hv : Cs.Cmax.card = H.card) {c : Fin Cs.n}
    (hc : c ∉ Cs.Cmax) : Cs.offC H y0 c := by
  intro hsub
  obtain ⟨η, hη, hm⟩ := mem_iUnion₂.1 (hsub (Cs.start_mem_Jc c))
  obtain ⟨c', hc', he⟩ := S.allC hN4 hv η hη
  rw [← he] at hm
  exact hc (Cs.col_eq_of_mem (Cs.start_mem_Jc c) hm ▸ hc')

/-- the weight of the colors of length `T`: `h`, all from largest rows and columns -/
lemma S8.wsum_CT (S : Cs.S8 H x0 y0) : Cs.wsum Cs.Rmax Cs.Cmax Cs.CT = H.card := by
  rw [← S.cardCT]
  refine (Cs.card_eq_wsum _ _ _ fun r c hW hq => ?_).symm
  obtain ⟨h1, h2⟩ := Cs.max_of_pos r c hW (by simpa [CT] using hq)
  exact ⟨(Cs.mem_Rmax r).2 h1, (Cs.mem_Cmax c).2 h2⟩

lemma S8.h_le_Pu (S : Cs.S8 H x0 y0) : (H.card : ℝ) ≤ Cs.P * Cs.Rmax.card := by
  rw [← S.cardCT]; exact Cs.card_CT_le_P

lemma S8.h_le_Qv (S : Cs.S8 H x0 y0) : (H.card : ℝ) ≤ Cs.Q * Cs.Cmax.card := by
  rw [← S.cardCT]; exact Cs.card_CT_le_Q

/-- Step 8 without offending intervals: alternative (i) -/
lemma S8.alt1_of_noff (S : Cs.S8 H x0 y0) (hR : ∀ r, ¬ Cs.offR H x0 r)
    (hC : ∀ c, ¬ Cs.offC H y0 c) : Cs.Alt1 := by
  have hhpos : 0 < H.card := Finset.card_pos.2 ⟨0, S.hH.zero_mem⟩
  have hP2 : Cs.P ≤ 2 := by linarith [Cs.PQ, Cs.oneQ]
  have hQ2 : Cs.Q ≤ 2 := by linarith [Cs.PQ, Cs.oneP]
  have ha : (H.card : ℝ) * Cs.a ≤ 2 := by
    have h1 := S.h_le_Pu hN4
    have h2 := ua_le hN4 (Cs := Cs)
    have ha0 := (a_pos hN4 (Cs := Cs)).le
    nlinarith [mul_le_mul_of_nonneg_right h1 ha0, Cs.oneP]
  have hb : (H.card : ℝ) * Cs.b ≤ 2 := by
    have h1 := S.h_le_Qv hN4
    have h2 := vb_le hN4 (Cs := Cs)
    have hb0 := (b_pos hN4 (Cs := Cs)).le
    nlinarith [mul_le_mul_of_nonneg_right h1 hb0, Cs.oneQ]
  refine ⟨H.card, hhpos, H.card * x0, H.card * y0, fun r x hx => ?_, fun c y hy => ?_⟩
  · have := hR r; simp only [offR, not_not] at this
    exact arc_mono_len ha (hset_nsmul S.hH (this hx))
  · have := hC c; simp only [offC, not_not] at this
    exact arc_mono_len hb (hset_nsmul S.hH (this hy))

end Cells

/-! ### Step 8: the least drop -/

lemma arc_eq_vadd_start {σ ρ ℓ : ℝ} {η : AddCircle N} (hℓ : 0 ≤ ℓ) (hℓN : 2 * ℓ < N)
    (h : arc N σ ℓ = η +ᵥ arc N ρ ℓ) : ((σ : ℝ) : AddCircle N) = η + ρ := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective η
  rw [← arc_eq_vadd (σ := e + ρ) (by rw [AddCircle.coe_add])] at h
  rw [arc_start_eq hℓ hℓN h, AddCircle.coe_add]

namespace Cells

/-- the data of Step 8 once a least drop `d` is fixed -/
structure S8d (H : Finset (AddCircle N)) (x0 y0 d : ℝ) : Prop where
  S : Cs.S8 H x0 y0
  d0 : 0 < d
  hdR : ∀ r, Cs.offR H x0 r → d ≤ Cs.a - Cs.lr r
  hdC : ∀ c, Cs.offC H y0 c → d ≤ Cs.b - Cs.lc c

open Classical in
/-- rows of drop `d` -/
noncomputable def Rd (H : Finset (AddCircle N)) (x0 d : ℝ) : Finset (Fin Cs.m) :=
  univ.filter fun r => Cs.offR H x0 r ∧ Cs.lr r = Cs.a - d

open Classical in
/-- columns of drop `d` -/
noncomputable def Cd (H : Finset (AddCircle N)) (y0 d : ℝ) : Finset (Fin Cs.n) :=
  univ.filter fun c => Cs.offC H y0 c ∧ Cs.lc c = Cs.b - d

open Classical in
/-- colors of length `T − d` outside `[x₀ + y₀; T]` -/
noncomputable def E (d : ℝ) : Finset (Fin Cs.l) :=
  univ.filter fun q => q ∉ Cs.CT ∧ Cs.g q = Cs.a + Cs.b - d

lemma mem_Rd {H : Finset (AddCircle N)} {x0 d : ℝ} {r : Fin Cs.m} :
    r ∈ Cs.Rd H x0 d ↔ Cs.offR H x0 r ∧ Cs.lr r = Cs.a - d := by simp [Rd]
lemma mem_Cd {H : Finset (AddCircle N)} {y0 d : ℝ} {c : Fin Cs.n} :
    c ∈ Cs.Cd H y0 d ↔ Cs.offC H y0 c ∧ Cs.lc c = Cs.b - d := by simp [Cd]
lemma mem_E {d : ℝ} {q : Fin Cs.l} : q ∈ Cs.E d ↔ q ∉ Cs.CT ∧ Cs.g q = Cs.a + Cs.b - d := by
  simp [E]

lemma disjoint_CT_E (d : ℝ) : Disjoint Cs.CT (Cs.E d) :=
  Finset.disjoint_left.2 fun _ hq hq' => (Cs.mem_E.1 hq').1 hq

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 d : ℝ}

lemma S8d.disjoint_Rd_Rmax (D : Cs.S8d H x0 y0 d) : Disjoint (Cs.Rd H x0 d) Cs.Rmax :=
  Finset.disjoint_left.2 fun r hr hr' => by
    have := (Cs.mem_Rd.1 hr).2; have := (Cs.mem_Rmax r).1 hr'; linarith [D.d0]

lemma S8d.disjoint_Cd_Cmax (D : Cs.S8d H x0 y0 d) : Disjoint (Cs.Cd H y0 d) Cs.Cmax :=
  Finset.disjoint_left.2 fun c hc hc' => by
    have := (Cs.mem_Cd.1 hc).2; have := (Cs.mem_Cmax c).1 hc'; linarith [D.d0]

/-- the weight of `E` comes from (rows of drop `d`, largest columns) and (largest rows, columns
of drop `d`) -/
lemma S8d.cardE (D : Cs.S8d H x0 y0 d) :
    ((Cs.E d).card : ℝ) = Cs.wsum (Cs.Rd H x0 d) Cs.Cmax (Cs.E d) +
      Cs.wsum Cs.Rmax (Cs.Cd H y0 d) (Cs.E d) := by
  refine Cs.card_eq_wsum_two _ _ _ _ _ (D.disjoint_Rd_Rmax hN4) fun r c hW hq => ?_
  obtain ⟨hq1, hq2⟩ := Cs.mem_E.1 hq
  rcases D.S.pos_drop hN4 D.hdR D.hdC hW hq1 hq2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨Cs.mem_Rd.2 ⟨h1, h2⟩, h3⟩
  · exact Or.inr ⟨h1, Cs.mem_Cd.2 ⟨h2, h3⟩⟩

lemma S8d.rows_le (D : Cs.S8d H x0 y0 d) :
    (H.card : ℝ) + Cs.wsum Cs.Rmax (Cs.Cd H y0 d) (Cs.E d) ≤ Cs.P * Cs.Rmax.card := by
  rw [← D.S.wsum_CT hN4]; exact Cs.wsum_rows_le _ _ _ _ _ (Cs.disjoint_CT_E d)

lemma S8d.cols_le (D : Cs.S8d H x0 y0 d) :
    (H.card : ℝ) + Cs.wsum (Cs.Rd H x0 d) Cs.Cmax (Cs.E d) ≤ Cs.Q * Cs.Cmax.card := by
  rw [← D.S.wsum_CT hN4]; exact Cs.wsum_cols_le _ _ _ _ _ (Cs.disjoint_CT_E d)

/-- a row of drop `d` with the largest columns: `v` distinct colors of `E` -/
lemma S8d.v_le_E (D : Cs.S8d H x0 y0 d) {r : Fin Cs.m} (hr : r ∈ Cs.Rd H x0 d) :
    Cs.Cmax.card ≤ (Cs.E d).card := by
  obtain ⟨h1, h2⟩ := Cs.mem_Rd.1 hr
  refine Finset.card_le_card_of_injOn (fun c => Cs.col r c) (fun c hc => ?_) (fun c hc c' hc' he => ?_)
  · obtain ⟨a1, a2, _⟩ := D.S.dropR_color hN4 D.hdR D.hdC h1 h2 hc
    exact Cs.mem_E.2 ⟨a1, a2⟩
  · have e1 := (D.S.dropR_color hN4 D.hdR D.hdC h1 h2 hc).2.2
    have e2 := (D.S.dropR_color hN4 D.hdR D.hdC h1 h2 hc').2.2
    simp only at he
    rw [he, e2] at e1
    exact col_inj_row hN4 (by rw [(Cs.mem_Cmax c).1 hc, (Cs.mem_Cmax c').1 hc']) e1.symm

lemma S8d.u_le_E (D : Cs.S8d H x0 y0 d) {c : Fin Cs.n} (hc : c ∈ Cs.Cd H y0 d) :
    Cs.Rmax.card ≤ (Cs.E d).card := by
  obtain ⟨h1, h2⟩ := Cs.mem_Cd.1 hc
  refine Finset.card_le_card_of_injOn (fun r => Cs.col r c) (fun r hr => ?_) (fun r hr r' hr' he => ?_)
  · obtain ⟨a1, a2, _⟩ := D.S.dropC_color hN4 D.hdR D.hdC h1 h2 hr
    exact Cs.mem_E.2 ⟨a1, a2⟩
  · have e1 := (D.S.dropC_color hN4 D.hdR D.hdC h1 h2 hr).2.2
    have e2 := (D.S.dropC_color hN4 D.hdR D.hdC h1 h2 hr').2.2
    simp only at he
    rw [he, e2] at e1
    exact row_inj_col hN4 (by rw [(Cs.mem_Rmax r).1 hr, (Cs.mem_Rmax r').1 hr']) e1.symm

/-- only rows attaining the least drop is impossible -/
lemma S8d.not_only_rows (D : Cs.S8d H x0 y0 d) (hPQ : Cs.Q ≤ Cs.P)
    (hR : (Cs.Rd H x0 d).Nonempty) (hC : Cs.Cd H y0 d = ∅) : False := by
  obtain ⟨r, hr⟩ := hR
  have e := D.cardE hN4
  rw [hC, wsum_empty_mid, add_zero] at e
  have h1 := D.cols_le hN4
  have h2 : (Cs.Cmax.card : ℝ) ≤ (Cs.E d).card := by exact_mod_cast D.v_le_E hN4 hr
  have h3 : (Cs.Cmax.card : ℝ) ≤ H.card := by exact_mod_cast D.S.v_le
  have hh : (1 : ℝ) ≤ H.card := by exact_mod_cast Finset.card_pos.2 ⟨0, D.S.hH.zero_mem⟩
  have hQ : Cs.Q ≤ 3 / 2 := by linarith [Cs.PQ]
  have hv0 : (0 : ℝ) ≤ Cs.Cmax.card := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hQ hv0]

/-- the arithmetic of Step 8 when only columns attain the least drop -/
lemma S8d.only_cols_arith (D : Cs.S8d H x0 y0 d)
    (hR : Cs.Rd H x0 d = ∅) (hC : (Cs.Cd H y0 d).Nonempty) :
    Cs.P = 2 ∧ Cs.Q = 1 ∧ Cs.Rmax.card = H.card ∧ Cs.Cmax.card = H.card ∧
      ((Cs.E d).card : ℝ) = H.card ∧
      Cs.wsum Cs.Rmax (Cs.Cd H y0 d) (Cs.E d) = H.card := by
  obtain ⟨c, hc⟩ := hC
  have e := D.cardE hN4
  rw [hR, wsum_empty_left, zero_add] at e
  have h1 := D.rows_le hN4
  have h1' := D.cols_le hN4
  rw [hR, wsum_empty_left, add_zero] at h1'
  have h2 : (Cs.Rmax.card : ℝ) ≤ (Cs.E d).card := by exact_mod_cast D.u_le_E hN4 hc
  have hu : (Cs.Rmax.card : ℝ) ≤ H.card := by exact_mod_cast D.S.u_le
  have hv : (Cs.Cmax.card : ℝ) ≤ H.card := by exact_mod_cast D.S.v_le
  have hh : (1 : ℝ) ≤ H.card := by exact_mod_cast Finset.card_pos.2 ⟨0, D.S.hH.zero_mem⟩
  have hu1 : (1 : ℝ) ≤ Cs.Rmax.card := by
    obtain ⟨r, hr, _⟩ := D.S.row0; exact_mod_cast Finset.card_pos.2 ⟨r, hr⟩
  have hP2 : Cs.P ≤ 2 := by linarith [Cs.PQ, Cs.oneQ]
  -- `h ≤ (P − 1) u ≤ (P − 1) h` forces `P = 2`
  have hPu : (H.card : ℝ) ≤ (Cs.P - 1) * Cs.Rmax.card := by nlinarith
  have hP : Cs.P = 2 := by
    by_contra hne
    have hlt : Cs.P < 2 := lt_of_le_of_ne hP2 hne
    nlinarith [mul_le_mul_of_nonneg_right (le_of_lt hlt) (Nat.cast_nonneg (α := ℝ) Cs.Rmax.card)]
  have hQ : Cs.Q = 1 := by linarith [Cs.PQ]
  rw [hP] at hPu h1
  rw [hQ] at h1'
  have huh : (Cs.Rmax.card : ℝ) = H.card := by linarith
  have hvh : (Cs.Cmax.card : ℝ) = H.card := by linarith
  refine ⟨hP, hQ, by exact_mod_cast huh, by exact_mod_cast hvh, by linarith, by linarith⟩

/-- the arithmetic of Step 8 when both rows and columns attain the least drop -/
lemma S8d.both_arith (D : Cs.S8d H x0 y0 d)
    (hR : (Cs.Rd H x0 d).Nonempty) (hC : (Cs.Cd H y0 d).Nonempty) :
    Cs.Rmax.card = H.card ∧ Cs.Cmax.card = H.card ∧ ((Cs.E d).card : ℝ) = H.card ∧
      Cs.wsum Cs.Rmax (Cs.Cd H y0 d) (Cs.E d) = (Cs.P - 1) * H.card ∧
      Cs.wsum (Cs.Rd H x0 d) Cs.Cmax (Cs.E d) = (Cs.Q - 1) * H.card := by
  obtain ⟨r, hr⟩ := hR
  obtain ⟨c, hc⟩ := hC
  have e := D.cardE hN4
  have h1 := D.rows_le hN4
  have h1' := D.cols_le hN4
  have h2 : (Cs.Rmax.card : ℝ) ≤ (Cs.E d).card := by exact_mod_cast D.u_le_E hN4 hc
  have h2' : (Cs.Cmax.card : ℝ) ≤ (Cs.E d).card := by exact_mod_cast D.v_le_E hN4 hr
  have hu : (Cs.Rmax.card : ℝ) ≤ H.card := by exact_mod_cast D.S.u_le
  have hv : (Cs.Cmax.card : ℝ) ≤ H.card := by exact_mod_cast D.S.v_le
  have hP1 := Cs.oneP
  have hQ1 := Cs.oneQ
  have hPQ := Cs.PQ
  have key : (Cs.Rmax.card : ℝ) = H.card ∧ (Cs.Cmax.card : ℝ) = H.card := by
    rcases le_total (Cs.Rmax.card : ℝ) Cs.Cmax.card with huv | hvu
    · have a1 : Cs.P * Cs.Rmax.card ≤ Cs.P * Cs.Cmax.card :=
        mul_le_mul_of_nonneg_left huv (by linarith)
      have a0 : Cs.P * Cs.Cmax.card + Cs.Q * Cs.Cmax.card = 3 * Cs.Cmax.card := by
        rw [← add_mul, hPQ]
      have hvh : (Cs.Cmax.card : ℝ) = H.card := by linarith
      have a2 : Cs.P * Cs.Rmax.card ≥ Cs.P * H.card := by nlinarith
      exact ⟨le_antisymm hu (le_of_mul_le_mul_left a2 (by linarith)), hvh⟩
    · have a1 : Cs.Q * Cs.Cmax.card ≤ Cs.Q * Cs.Rmax.card :=
        mul_le_mul_of_nonneg_left hvu (by linarith)
      have a0 : Cs.P * Cs.Rmax.card + Cs.Q * Cs.Rmax.card = 3 * Cs.Rmax.card := by
        rw [← add_mul, hPQ]
      have huh : (Cs.Rmax.card : ℝ) = H.card := by linarith
      have a2 : Cs.Q * Cs.Cmax.card ≥ Cs.Q * H.card := by nlinarith
      exact ⟨huh, le_antisymm hv (le_of_mul_le_mul_left a2 (by linarith))⟩
  obtain ⟨huh, hvh⟩ := key
  rw [huh] at h1 h2
  rw [hvh] at h1' h2'
  have a0 : Cs.P * H.card + Cs.Q * H.card = 3 * H.card := by rw [← add_mul, hPQ]
  refine ⟨by exact_mod_cast huh, by exact_mod_cast hvh, by linarith, by linarith, by linarith⟩

end Cells

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 d : ℝ}

/-- a row of drop `d` starting at `x₀ + t` with the largest columns gives all of `E`, the arcs of
`[x₀ + y₀ + t; T − d]` -/
lemma S8d.E_shape_of_row (D : Cs.S8d H x0 y0 d) (hv : Cs.Cmax.card = H.card)
    (hE : (Cs.E d).card = H.card) {r : Fin Cs.m} {t : ℝ} (hr : r ∈ Cs.Rd H x0 d)
    (ht : Cs.sr r = x0 + t) :
    (∀ q ∈ Cs.E d, ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d)) ∧
    (∀ η ∈ H, ∃ q ∈ Cs.E d, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d)) := by
  classical
  obtain ⟨h1, h2⟩ := Cs.mem_Rd.1 hr
  have hK : ∀ c ∈ Cs.Cmax, ∀ η : AddCircle N, Cs.Jc c = η +ᵥ arc N y0 Cs.b →
      Cs.Kq (Cs.col r c) = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d) := by
    intro c hc η hJ
    rw [(D.S.dropR_color hN4 D.hdR D.hdC h1 h2 hc).2.2, hJ, Ir, h2, ht,
      arc_add_vadd η (by linarith [Cs.lr_pos r]) (b_pos hN4).le]
    congr 2 <;> ring
  have hmem : ∀ c ∈ Cs.Cmax, Cs.col r c ∈ Cs.E d := fun c hc => by
    obtain ⟨a1, a2, _⟩ := D.S.dropR_color hN4 D.hdR D.hdC h1 h2 hc
    exact Cs.mem_E.2 ⟨a1, a2⟩
  have hinj : Set.InjOn (fun c => Cs.col r c) Cs.Cmax := by
    intro c hc c' hc' he
    have e1 := (D.S.dropR_color hN4 D.hdR D.hdC h1 h2 hc).2.2
    have e2 := (D.S.dropR_color hN4 D.hdR D.hdC h1 h2 hc').2.2
    simp only at he
    rw [he, e2] at e1
    exact col_inj_row hN4 (by rw [(Cs.mem_Cmax c).1 hc, (Cs.mem_Cmax c').1 hc']) e1.symm
  have himg : Cs.Cmax.image (fun c => Cs.col r c) = Cs.E d := by
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq; exact hmem c hc
    · rw [Finset.card_image_of_injOn hinj, hv, hE]
  refine ⟨fun q hq => ?_, fun η hη => ?_⟩
  · rw [← himg] at hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨η, hη, hJ⟩ := D.S.colsM c hc
    exact ⟨η, hη, hK c hc η hJ⟩
  · obtain ⟨c, hc, hJ⟩ := D.S.allC hN4 hv η hη
    exact ⟨_, hmem c hc, hK c hc η hJ⟩

/-- a column of drop `d` starting at `y₀ + t` with the largest rows gives all of `E` -/
lemma S8d.E_shape_of_col (D : Cs.S8d H x0 y0 d) (hu : Cs.Rmax.card = H.card)
    (hE : (Cs.E d).card = H.card) {c : Fin Cs.n} {t : ℝ} (hc : c ∈ Cs.Cd H y0 d)
    (ht : Cs.sc c = y0 + t) :
    (∀ q ∈ Cs.E d, ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d)) ∧
    (∀ η ∈ H, ∃ q ∈ Cs.E d, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d)) := by
  classical
  obtain ⟨h1, h2⟩ := Cs.mem_Cd.1 hc
  have hK : ∀ r ∈ Cs.Rmax, ∀ η : AddCircle N, Cs.Ir r = η +ᵥ arc N x0 Cs.a →
      Cs.Kq (Cs.col r c) = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d) := by
    intro r hr η hI
    rw [(D.S.dropC_color hN4 D.hdR D.hdC h1 h2 hr).2.2, hI, Jc, h2, ht,
      vadd_add_arc η (a_pos hN4).le (by linarith [Cs.lc_pos c])]
    congr 2 <;> ring
  have hmem : ∀ r ∈ Cs.Rmax, Cs.col r c ∈ Cs.E d := fun r hr => by
    obtain ⟨a1, a2, _⟩ := D.S.dropC_color hN4 D.hdR D.hdC h1 h2 hr
    exact Cs.mem_E.2 ⟨a1, a2⟩
  have hinj : Set.InjOn (fun r => Cs.col r c) Cs.Rmax := by
    intro r hr r' hr' he
    have e1 := (D.S.dropC_color hN4 D.hdR D.hdC h1 h2 hr).2.2
    have e2 := (D.S.dropC_color hN4 D.hdR D.hdC h1 h2 hr').2.2
    simp only at he
    rw [he, e2] at e1
    exact row_inj_col hN4 (by rw [(Cs.mem_Rmax r).1 hr, (Cs.mem_Rmax r').1 hr']) e1.symm
  have himg : Cs.Rmax.image (fun r => Cs.col r c) = Cs.E d := by
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq; exact hmem r hr
    · rw [Finset.card_image_of_injOn hinj, hu, hE]
  refine ⟨fun q hq => ?_, fun η hη => ?_⟩
  · rw [← himg] at hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨η, hη, hI⟩ := D.S.rowsM r hr
    exact ⟨η, hη, hK r hr η hI⟩
  · obtain ⟨r, hr, hI⟩ := D.S.allR hN4 hu η hη
    exact ⟨_, hmem r hr, hK r hr η hI⟩

/-- rows of drop `d` start in `x₀ + t + H` -/
lemma S8d.Rd_shape (D : Cs.S8d H x0 y0 d) {t : ℝ}
    (hsh : ∀ q ∈ Cs.E d, ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d)) :
    ∀ r ∈ Cs.Rd H x0 d, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N (x0 + t) (Cs.a - d) := by
  intro r hr
  obtain ⟨h1, h2⟩ := Cs.mem_Rd.1 hr
  obtain ⟨c0, hc0, hJ⟩ := D.S.col0
  obtain ⟨a1, a2, a3⟩ := D.S.dropR_color hN4 D.hdR D.hdC h1 h2 hc0
  obtain ⟨η, hη, hK⟩ := hsh _ (Cs.mem_E.2 ⟨a1, a2⟩)
  rw [a3, hJ, Ir, h2, arc_add_arc (by linarith [Cs.lr_pos r]) (b_pos hN4).le,
    show Cs.a - d + Cs.b = Cs.a + Cs.b - d by ring] at hK
  have hs := arc_eq_vadd_start (by linarith [Cs.lr_pos r, b_pos hN4 (Cs := Cs)])
    (by linarith [Cs.lr_le r, b_le hN4 (Cs := Cs), Cs.lr_pos r]) hK
  refine ⟨η, hη, ?_⟩
  rw [Ir, h2]
  refine arc_eq_vadd ?_
  rw [AddCircle.coe_add, AddCircle.coe_add] at hs
  rw [AddCircle.coe_add]
  have : ((Cs.sr r : ℝ) : AddCircle N) = η + (x0 : AddCircle N) + (t : AddCircle N) := by
    have h' : ((Cs.sr r : ℝ) : AddCircle N) = η + (((x0 + y0 : ℝ) : AddCircle N) + t) - y0 := by
      rw [← hs]; abel
    rw [h', AddCircle.coe_add]; abel
  rw [this]; abel

/-- columns of drop `d` start in `y₀ + t + H` -/
lemma S8d.Cd_shape (D : Cs.S8d H x0 y0 d) {t : ℝ}
    (hsh : ∀ q ∈ Cs.E d, ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d)) :
    ∀ c ∈ Cs.Cd H y0 d, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N (y0 + t) (Cs.b - d) := by
  intro c hc
  obtain ⟨h1, h2⟩ := Cs.mem_Cd.1 hc
  obtain ⟨r0, hr0, hI⟩ := D.S.row0
  obtain ⟨a1, a2, a3⟩ := D.S.dropC_color hN4 D.hdR D.hdC h1 h2 hr0
  obtain ⟨η, hη, hK⟩ := hsh _ (Cs.mem_E.2 ⟨a1, a2⟩)
  rw [a3, hI, Jc, h2, arc_add_arc (a_pos hN4).le (by linarith [Cs.lc_pos c]),
    show Cs.a + (Cs.b - d) = Cs.a + Cs.b - d by ring] at hK
  have hs := arc_eq_vadd_start (by linarith [Cs.lc_pos c, a_pos hN4 (Cs := Cs)])
    (by linarith [Cs.lc_le c, a_le hN4 (Cs := Cs), Cs.lc_pos c]) hK
  refine ⟨η, hη, ?_⟩
  rw [Jc, h2]
  refine arc_eq_vadd ?_
  rw [AddCircle.coe_add, AddCircle.coe_add] at hs
  rw [AddCircle.coe_add]
  have : ((Cs.sc c : ℝ) : AddCircle N) = η + (y0 : AddCircle N) + (t : AddCircle N) := by
    have h' : ((Cs.sc c : ℝ) : AddCircle N) = η + (((x0 + y0 : ℝ) : AddCircle N) + t) - x0 := by
      rw [← hs]; abel
    rw [h', AddCircle.coe_add]; abel
  rw [this]; abel

end Cells

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 d : ℝ}

lemma wsum_le_Q (R : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n)) (Z : Finset (Fin Cs.l)) :
    Cs.wsum R C Z ≤ Cs.Q * C.card := by
  have := Cs.wsum_cols_le R ∅ C Z ∅ (Finset.disjoint_empty_right Z)
  rw [wsum_empty_left, add_zero] at this; exact this

lemma wsum_le_P (R : Finset (Fin Cs.m)) (C : Finset (Fin Cs.n)) (Z : Finset (Fin Cs.l)) :
    Cs.wsum R C Z ≤ Cs.P * R.card := by
  have := Cs.wsum_rows_le R C ∅ Z ∅ (Finset.disjoint_empty_right Z)
  rw [wsum_empty_mid, add_zero] at this; exact this

/-- the colors of `CT ∪ E` cover `[x₀ + y₀; T]` -/
lemma S8.hset_sub' (S : Cs.S8 H x0 y0) (Z : Finset (Fin Cs.l)) (hZ : Cs.CT ⊆ Z) :
    hset H (x0 + y0) (Cs.a + Cs.b) ⊆ ⋃ q ∈ Z, Cs.Kq q := fun w hw => by
  obtain ⟨q, hq, hw⟩ := mem_iUnion₂.1 (S.hset_sub hN4 hw)
  exact mem_iUnion₂.2 ⟨q, hZ hq, hw⟩

lemma hset_sub_of_all {Z : Finset (Fin Cs.l)} {σ c : ℝ}
    (h : ∀ η ∈ H, ∃ q ∈ Z, Cs.Kq q = η +ᵥ arc N σ c) : hset H σ c ⊆ ⋃ q ∈ Z, Cs.Kq q := by
  intro w hw
  obtain ⟨η, hη, hw⟩ := mem_iUnion₂.1 hw
  obtain ⟨q, hq, he⟩ := h η hη
  exact mem_iUnion₂.2 ⟨q, hq, he ▸ hw⟩

lemma sum_lr_univ (hR : Cs.Rmax = Finset.univ) : (Cs.m : ℝ) * Cs.a = 1 := by
  rw [← Cs.lenr]
  have : ∑ r : Fin Cs.m, Cs.lr r = ∑ r : Fin Cs.m, Cs.a :=
    Finset.sum_congr rfl fun r _ => (Cs.mem_Rmax r).1 (hR ▸ Finset.mem_univ r)
  rw [show (∑ r : Fin Cs.m, (Cs.er r - Cs.sr r)) = ∑ r : Fin Cs.m, Cs.lr r from rfl, this]
  simp

/-- **Step 8, only columns attain the least drop**: the first form -/
theorem S8d.only_cols (D : Cs.S8d H x0 y0 d) (hR : Cs.Rd H x0 d = ∅)
    (hC : (Cs.Cd H y0 d).Nonempty) : ∃ t, Cs.Form1 H x0 y0 t d := by
  classical
  obtain ⟨hP, hQ, hu, hv, hE, hβ⟩ := D.only_cols_arith hN4 hR hC
  have hE' : (Cs.E d).card = H.card := by exact_mod_cast hE
  obtain ⟨cs, hcs⟩ := hC
  set t : ℝ := Cs.sc cs - y0
  have ht : Cs.sc cs = y0 + t := by simp only [t]; ring
  obtain ⟨Esh, Eall⟩ := D.E_shape_of_col hN4 hu hE' hcs ht
  have Cdsh := D.Cd_shape hN4 Esh
  have hlc : ∀ c ∈ Cs.Cd H y0 d, Cs.lc c = Cs.b - d := fun c hc => (Cs.mem_Cd.1 hc).2
  have hco := cols_coset hN4 D.S.hH (Cs.Cd H y0 d) (y0 + t) (Cs.b - d) hlc Cdsh
  have hCdh : (Cs.Cd H y0 d).card = H.card := by
    refine le_antisymm hco.1 ?_
    have := wsum_le_Q hN4 Cs.Rmax (Cs.Cd H y0 d) (Cs.E d)
    rw [hβ, hQ, one_mul] at this; exact_mod_cast this
  have Cdall := hco.2 hCdh
  -- saturations
  have satCd : ∀ c ∈ Cs.Cd H y0 d, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Cs.E d :=
    Cs.sat_cols' Cs.Rmax _ _ (by rw [hβ, hQ, hCdh, one_mul])
  have satCm : ∀ c ∈ Cs.Cmax, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT :=
    Cs.sat_cols' Cs.Rmax _ _ (by rw [D.S.wsum_CT hN4, hQ, hv, one_mul])
  have satRm : ∀ r ∈ Cs.Rmax, ∀ c, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d := by
    refine Cs.sat_rows' Cs.Rmax Finset.univ _ ?_
    rw [Cs.wsum_union _ _ (Cs.disjoint_CT_E d), hP, hu]
    have := Cs.wsum_mono_rect Cs.CT (subset_refl Cs.Rmax) (Finset.subset_univ Cs.Cmax)
    have := Cs.wsum_mono_rect (Cs.E d) (subset_refl Cs.Rmax) (Finset.subset_univ (Cs.Cd H y0 d))
    rw [D.S.wsum_CT hN4] at *
    linarith
  have hdb : d < Cs.b := by linarith [hlc cs hcs, Cs.lc_pos cs]
  -- Step 6
  have hall := Cs.step6 hN4 D.S.hH x0 y0 t d D.d0.le hdb.le Cs.Rmax (Cs.Cmax ∪ Cs.Cd H y0 d)
    D.S.rowsM
    (fun c hc => by
      rcases Finset.mem_union.1 hc with hc | hc
      · obtain ⟨η, hη, he⟩ := D.S.colsM c hc; exact ⟨η, hη, Or.inl he⟩
      · obtain ⟨η, hη, he⟩ := Cdsh c hc; exact ⟨η, hη, Or.inr he⟩)
    D.S.row0
    (fun η hη => by
      obtain ⟨c, hc, he⟩ := D.S.allC hN4 hv η hη
      exact ⟨c, Finset.mem_union_left _ hc, he⟩)
    (fun η hη => by
      obtain ⟨c, hc, he⟩ := Cdall η hη
      exact ⟨c, Finset.mem_union_right _ hc, he⟩)
    (Cs.CT ∪ Cs.E d) (D.S.hset_sub' hN4 _ Finset.subset_union_left)
    (hset_sub_of_all hN4 fun η hη => by
      obtain ⟨q, hq, he⟩ := Eall η hη; exact ⟨q, Finset.mem_union_right _ hq, he⟩)
    (fun q hq => by
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨η, hη, he⟩ := D.S.ctF q hq
        exact ⟨η, hη, 0, zero_le_one, by simpa using he⟩
      · obtain ⟨η, hη, he⟩ := Esh q hq
        exact ⟨η, hη, 1, le_rfl, by simpa using he⟩)
    (fun r c hW hrc => by
      rcases hrc with hr | hc
      · exact satRm r hr c hW
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact Finset.mem_union_left _ (satCm c hc r hW)
        · exact Finset.mem_union_right _ (satCd c hc r hW))
    (fun r r' hr hr' => by
      rw [(Cs.mem_Rmax r').1 hr']
      exact lt_of_le_of_ne (Cs.lr_le_a r) fun e => hr ((Cs.mem_Rmax r).2 e))
    (fun c c' hc hc' => by
      have hcm : c ∉ Cs.Cmax := fun h => hc (Finset.mem_union_left _ h)
      have hcd : c ∉ Cs.Cd H y0 d := fun h => hc (Finset.mem_union_right _ h)
      have hoff := D.S.offC_of_not_max hN4 hv hcm
      have h1 := D.hdC c hoff
      have h2 : Cs.lc c ≠ Cs.b - d := fun e => hcd (Cs.mem_Cd.2 ⟨hoff, e⟩)
      have h3 : Cs.lc c < Cs.b - d := lt_of_le_of_ne (by linarith) h2
      rcases Finset.mem_union.1 hc' with hc' | hc'
      · rw [(Cs.mem_Cmax c').1 hc']; linarith [D.d0]
      · rw [hlc c' hc']; exact h3)
  -- counting: `l = 2h`, so all rows are largest and all columns are largest or of drop `d`
  have hl : Cs.l = 2 * H.card := by
    have : Cs.CT ∪ Cs.E d = Finset.univ := Finset.eq_univ_of_forall hall
    have h2 := congrArg Finset.card this
    rw [Finset.card_union_of_disjoint (Cs.disjoint_CT_E d), D.S.cardCT, hE', Finset.card_univ,
      Fintype.card_fin] at h2
    omega
  have hRm : Cs.Rmax = Finset.univ := Cs.Rmax_eq_univ_of_card (by
    have := Cs.mP; rw [hP, hl] at this; push_cast at this
    rw [hu]; linarith)
  have hCU : Cs.Cmax ∪ Cs.Cd H y0 d = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have := Cs.nQ; rw [hQ, hl] at this; push_cast at this
    rw [Finset.card_union_of_disjoint (D.disjoint_Cd_Cmax hN4).symm, hv, hCdh, Fintype.card_fin]
    exact_mod_cast (by linarith : (Cs.n : ℝ) = H.card + H.card).symm
  refine ⟨t, ⟨D.S.hH, D.d0.le, hdb, fun r => D.S.rowsM r (hRm ▸ Finset.mem_univ r), fun c => ?_,
    ?_, ?_, ⟨cs, ?_⟩, ?_, ?_, fun η hη => ?_⟩⟩
  · have hc : c ∈ Cs.Cmax ∪ Cs.Cd H y0 d := hCU ▸ Finset.mem_univ c
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨η, hη, he⟩ := D.S.colsM c hc; exact ⟨η, hη, Or.inl he⟩
    · obtain ⟨η, hη, he⟩ := Cdsh c hc; exact ⟨η, hη, Or.inr he⟩
  · obtain ⟨r, _, he⟩ := D.S.row0; exact ⟨r, he⟩
  · obtain ⟨c, _, he⟩ := D.S.col0; exact ⟨c, he⟩
  · rw [Jc, hlc cs hcs, ht]
  · rw [← hu, hRm, Finset.card_univ, Fintype.card_fin]; exact sum_lr_univ hN4 hRm
  · rw [← Cs.lenc]
    rw [show (∑ c : Fin Cs.n, (Cs.ec c - Cs.sc c)) = ∑ c : Fin Cs.n, Cs.lc c from rfl,
      ← Finset.sum_subset (Finset.subset_univ (Cs.Cmax ∪ Cs.Cd H y0 d)) (fun c _ hc =>
        absurd (hCU ▸ Finset.mem_univ c) hc),
      Finset.sum_union (D.disjoint_Cd_Cmax hN4).symm,
      Finset.sum_congr rfl fun c hc => (Cs.mem_Cmax c).1 hc,
      Finset.sum_congr rfl fun c hc => hlc c hc, Finset.sum_const, Finset.sum_const, hv, hCdh,
      nsmul_eq_mul, nsmul_eq_mul]
  · obtain ⟨q0, hq0, he0⟩ := D.S.ctAll 0 D.S.hH.zero_mem
    obtain ⟨q1, hq1, he1⟩ := Eall η hη
    rw [zero_vadd] at he0
    rw [← he0, ← he1]
    exact Cs.gdis fun e => (Cs.mem_E.1 hq1).1 (e ▸ hq0)

end Cells

lemma nsmul_mem_arc {x : AddCircle N} {σ ℓ : ℝ} (k : ℕ) (hx : x ∈ arc N σ ℓ) :
    k • x ∈ arc N (k * σ) (k * ℓ) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨k * y, ⟨mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg _), ?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg (α := ℝ) k); linarith
  · rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

lemma arc_shift_sub {σ e ℓ : ℝ} (he : 0 ≤ e) : arc N (σ + e) ℓ ⊆ arc N σ (e + ℓ) := by
  rintro _ ⟨y, hy, rfl⟩; exact ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩

lemma hset_shift {H : Finset (AddCircle N)} (hH : IsFinSub H) {σ δ e c c' : ℝ} {η : AddCircle N}
    (hη : η ∈ H) (hδ : ((δ : ℝ) : AddCircle N) = η + e) (he : 0 ≤ e) (hc : e + c' ≤ c) :
    hset H (σ + δ) c' ⊆ hset H σ c := by
  intro w hw
  obtain ⟨η', hη', hw⟩ := mem_iUnion₂.1 hw
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := Set.mem_vadd_set.1 hw
  refine mem_iUnion₂.2 ⟨η' + η, hH.add_mem _ hη' _ hη, Set.mem_vadd_set.2
    ⟨_, ⟨y - δ + e, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩, ?_⟩⟩
  have h1 : ((δ - e : ℝ) : AddCircle N) = η := by rw [AddCircle.coe_sub, hδ]; abel
  have : ((y : ℝ) : AddCircle N) = ((y - δ + e : ℝ) : AddCircle N) + η := by
    rw [← h1, ← AddCircle.coe_add]; congr 1; ring
  rw [vadd_eq_add, vadd_eq_add, this]; abel

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 d : ℝ}

/-- the domains of the containment principle for the families `[x₀ + y₀; T]`, `[x₀ + y₀ + t; T − d]` -/
lemma S8d.domA (D : Cs.S8d H x0 y0 d) {t : ℝ} {Z : Finset (Fin Cs.l)}
    (hZ : ∀ q ∈ Z, (∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0) (Cs.a + Cs.b)) ∨
      (∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d)))
    {x : AddCircle N} (hx : x +ᵥ arc N y0 Cs.b ⊆ ⋃ q ∈ Z, Cs.Kq q) :
    x ∈ hset H x0 Cs.a ∨ x ∈ hset H (x0 + t) (Cs.a - d) := by
  obtain ⟨q, hq, hsub⟩ := Cs.in_one hN4 Z x y0 Cs.b (b_pos hN4).le hx
  have hT : Cs.a + Cs.b < N := by linarith [a_le hN4 (Cs := Cs), b_le hN4 (Cs := Cs)]
  rcases hZ q hq with ⟨η, hη, he⟩ | ⟨η, hη, he⟩
  · rw [he] at hsub
    have := mem_hset_of_vadd_subset hN.out D.S.hH hη (b_pos hN4).le hT hsub
    rw [show x0 + y0 - y0 = x0 by ring, show Cs.a + Cs.b - Cs.b = Cs.a by ring] at this
    exact Or.inl this
  · rw [he] at hsub
    have := mem_hset_of_vadd_subset hN.out D.S.hH hη (b_pos hN4).le (by linarith [D.d0]) hsub
    rw [show x0 + y0 + t - y0 = x0 + t by ring, show Cs.a + Cs.b - d - Cs.b = Cs.a - d by ring]
      at this
    exact Or.inr this

lemma S8d.domB (D : Cs.S8d H x0 y0 d) {t : ℝ} {Z : Finset (Fin Cs.l)}
    (hZ : ∀ q ∈ Z, (∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0) (Cs.a + Cs.b)) ∨
      (∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d)))
    {y : AddCircle N} (hy : y +ᵥ arc N x0 Cs.a ⊆ ⋃ q ∈ Z, Cs.Kq q) :
    y ∈ hset H y0 Cs.b ∨ y ∈ hset H (y0 + t) (Cs.b - d) := by
  obtain ⟨q, hq, hsub⟩ := Cs.in_one hN4 Z y x0 Cs.a (a_pos hN4).le hy
  have hT : Cs.a + Cs.b < N := by linarith [a_le hN4 (Cs := Cs), b_le hN4 (Cs := Cs)]
  rcases hZ q hq with ⟨η, hη, he⟩ | ⟨η, hη, he⟩
  · rw [he] at hsub
    have := mem_hset_of_vadd_subset hN.out D.S.hH hη (a_pos hN4).le hT hsub
    rw [show x0 + y0 - x0 = y0 by ring, show Cs.a + Cs.b - Cs.a = Cs.b by ring] at this
    exact Or.inl this
  · rw [he] at hsub
    have := mem_hset_of_vadd_subset hN.out D.S.hH hη (a_pos hN4).le (by linarith [D.d0]) hsub
    rw [show x0 + y0 + t - x0 = y0 + t by ring, show Cs.a + Cs.b - d - Cs.a = Cs.b - d by ring]
      at this
    exact Or.inr this

/-- multiplication by `2h` on `[x₀; a] ∪ [x₀ + t; a − d]` when `2t ∈ H + [0, 2d]` -/
lemma two_h_mem (hH : IsFinSub H) {x : AddCircle N} {x0 t a d e : ℝ} {η : AddCircle N}
    (hη : η ∈ H) (h2t : ((2 * t : ℝ) : AddCircle N) = η + e) (he0 : 0 ≤ e) (he : e ≤ 2 * d)
    (ha : (H.card : ℝ) * a ≤ 1)
    (hx : x ∈ hset H x0 a ∨ x ∈ hset H (x0 + t) (a - d)) :
    (2 * H.card) • x ∈ arc N ((2 * H.card : ℕ) * x0) 2 := by
  rw [mul_nsmul']
  rcases hx with hx | hx
  · have h1 := nsmul_mem_arc 2 (hset_nsmul hH hx)
    refine arc_mono_len ?_ (by convert h1 using 2; push_cast; ring)
    push_cast; linarith
  · have h1 := nsmul_mem_arc 2 (hset_nsmul hH hx)
    have hc : (((2 : ℕ) : ℝ) * ((H.card : ℝ) * (x0 + t)) : AddCircle N) =
        (((2 * H.card : ℕ) * x0 + H.card * e : ℝ) : AddCircle N) := by
      have : ((2 : ℕ) : ℝ) * ((H.card : ℝ) * (x0 + t)) = (2 * H.card : ℕ) * x0 + H.card * (2 * t) := by
        push_cast; ring
      rw [this, AddCircle.coe_add, AddCircle.coe_add, ← nsmul_eq_mul (H.card) (2 * t),
        ← nsmul_eq_mul (H.card) e, AddCircle.coe_nsmul, AddCircle.coe_nsmul, h2t, smul_add,
        hH.card_nsmul hη, zero_add]
    rw [arc_eq_of_coe_eq hc] at h1
    have h2 := arc_shift_sub (N := N) (σ := ((2 * H.card : ℕ) * x0 : ℝ))
      (ℓ := ((2 : ℕ) : ℝ) * ((H.card : ℝ) * (a - d))) (mul_nonneg (Nat.cast_nonneg _) he0) h1
    refine arc_mono_len ?_ h2
    have : (H.card : ℝ) * e ≤ H.card * (2 * d) := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    push_cast; nlinarith

/-- **Step 8, both attain the least drop, `2t ∈ H + [0, 2d]`**: alternative (i) -/
theorem S8d.both_alt1 (D : Cs.S8d H x0 y0 d) (hu : Cs.Rmax.card = H.card)
    (hv : Cs.Cmax.card = H.card) {t : ℝ}
    (Esh : ∀ q ∈ Cs.E d, ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d))
    (Eall : ∀ η ∈ H, ∃ q ∈ Cs.E d, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d))
    (satRm : ∀ r ∈ Cs.Rmax, ∀ c, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d)
    (satCm : ∀ c ∈ Cs.Cmax, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d)
    {η₂ : AddCircle N} {e : ℝ} (hη₂ : η₂ ∈ H) (h2t : ((2 * t : ℝ) : AddCircle N) = η₂ + e)
    (he0 : 0 ≤ e) (he : e ≤ 2 * d) : Cs.Alt1 := by
  classical
  set Zf := Cs.CT ∪ Cs.E d
  have hZ : ∀ q ∈ Zf, (∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0) (Cs.a + Cs.b)) ∨
      (∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d)) := fun q hq => by
    rcases Finset.mem_union.1 hq with hq | hq
    · exact Or.inl (D.S.ctF q hq)
    · exact Or.inr (Esh q hq)
  have hZ0 := D.S.hset_sub' hN4 Zf Finset.subset_union_left
  have hZ1 : hset H (x0 + y0 + t) (Cs.a + Cs.b - d) ⊆ ⋃ q ∈ Zf, Cs.Kq q :=
    hset_sub_of_all hN4 fun η hη => by
      obtain ⟨q, hq, he⟩ := Eall η hη; exact ⟨q, Finset.mem_union_right _ hq, he⟩
  obtain ⟨r0, hr0, hI0⟩ := D.S.row0
  obtain ⟨c0, hc0, hJ0⟩ := D.S.col0
  have hcont := Cs.containment hN4 Cs.Rmax Cs.Cmax Zf ⟨r0, hr0⟩ ⟨c0, hc0⟩
    (fun r c hW hrc => hrc.elim (fun hr => satRm r hr c hW) (fun hc => satCm c hc r hW))
    (fun r r' hr hr' => by
      rw [(Cs.mem_Rmax r').1 hr']
      exact lt_of_le_of_ne (Cs.lr_le_a r) fun e => hr ((Cs.mem_Rmax r).2 e))
    (fun c c' hc hc' => by
      rw [(Cs.mem_Cmax c').1 hc']
      exact lt_of_le_of_ne (Cs.lc_le_b c) fun e => hc ((Cs.mem_Cmax c).2 e))
    (fun r hr x hx c hc => by
      obtain ⟨η1, hη1, hI⟩ := D.S.rowsM r hr
      obtain ⟨η2, hη2, hJ⟩ := D.S.colsM c hc
      rw [hI] at hx
      rw [hJ]
      exact (vadd_subset_hset D.S.hH (vadd_arc_sub_hset hη1 _ _ hx) hη2).trans hZ0)
    (fun c hc y hy r hr => by
      obtain ⟨η1, hη1, hI⟩ := D.S.rowsM r hr
      obtain ⟨η2, hη2, hJ⟩ := D.S.colsM c hc
      rw [hJ] at hy
      rw [hI]
      have := vadd_subset_hset (τ := x0) (c' := Cs.a) D.S.hH (vadd_arc_sub_hset hη2 _ _ hy) hη1
      rw [add_comm y0, add_comm Cs.b] at this
      exact this.trans hZ0)
    (fun x y hx hy => by
      have hx' := D.domA hN4 hZ (hJ0 ▸ hx c0 hc0)
      have hy' := D.domB hN4 hZ (hI0 ▸ hy r0 hr0)
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
      · exact hZ0 (add_mem_hset D.S.hH hx' hy')
      · have := add_mem_hset D.S.hH hx' hy'
        rw [show x0 + (y0 + t) = x0 + y0 + t by ring,
          show Cs.a + (Cs.b - d) = Cs.a + Cs.b - d by ring] at this
        exact hZ1 this
      · have := add_mem_hset D.S.hH hx' hy'
        rw [show x0 + t + y0 = x0 + y0 + t by ring,
          show Cs.a - d + Cs.b = Cs.a + Cs.b - d by ring] at this
        exact hZ1 this
      · have := add_mem_hset D.S.hH hx' hy'
        rw [show x0 + t + (y0 + t) = x0 + y0 + 2 * t by ring,
          show Cs.a - d + (Cs.b - d) = Cs.a + Cs.b - 2 * d by ring] at this
        exact hZ0 (hset_shift D.S.hH hη₂ h2t he0 (by linarith) this))
  have ha : (H.card : ℝ) * Cs.a ≤ 1 := by rw [← hu]; exact ua_le hN4
  have hb : (H.card : ℝ) * Cs.b ≤ 1 := by rw [← hv]; exact vb_le hN4
  refine ⟨2 * H.card, by have := Finset.card_pos.2 ⟨0, D.S.hH.zero_mem⟩; omega,
    ((2 * H.card : ℕ) * x0 : ℝ), ((2 * H.card : ℕ) * y0 : ℝ), fun r x hx => ?_, fun c y hy => ?_⟩
  · exact two_h_mem hN4 D.S.hH hη₂ h2t he0 he ha
      (D.domA hN4 hZ (hJ0 ▸ hcont.1 r x hx c0 hc0))
  · exact two_h_mem hN4 D.S.hH hη₂ h2t he0 he hb
      (D.domB hN4 hZ (hI0 ▸ hcont.2.1 c y hy r0 hr0))

end Cells

lemma vadd_arc_add_vadd_arc {σ τ ℓ ℓ' : ℝ} (η₁ η₂ : AddCircle N) (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    (η₁ +ᵥ arc N σ ℓ) + (η₂ +ᵥ arc N τ ℓ') = (η₁ + η₂) +ᵥ arc N (σ + τ) (ℓ + ℓ') := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective η₁
  rw [← arc_eq_vadd (σ := e + σ) (by rw [AddCircle.coe_add]), arc_add_vadd _ hℓ hℓ',
    arc_eq_vadd (σ := e + σ + τ) (σ₀ := σ + τ) (η := (e : AddCircle N))
      (by rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_add]; abel), vadd_vadd, add_comm]

lemma shift_of_mem_hset {H : Finset (AddCircle N)} (hH : IsFinSub H) {x : AddCircle N} {δ c : ℝ}
    (hx : x ∈ H) (h : x ∈ hset H (-δ) c) :
    ∃ η ∈ H, ∃ e : ℝ, 0 ≤ e ∧ e ≤ c ∧ ((δ : ℝ) : AddCircle N) = η + e := by
  obtain ⟨η', hη', h⟩ := mem_iUnion₂.1 h
  obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := Set.mem_vadd_set.1 h
  refine ⟨η' + -x, hH.add_mem _ hη' _ (hH.neg_mem _ hx), y + δ, by linarith [hy.1],
    by linarith [hy.2], ?_⟩
  rw [vadd_eq_add] at he
  rw [AddCircle.coe_add, ← he]; abel

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 d : ℝ}

/-- with the largest weights spent on `CT ∪ E`, every other color is filled by two offending
intervals and has length at most `T − 2d` -/
lemma S8d.g_le_2d (D : Cs.S8d H x0 y0 d) (hu : Cs.Rmax.card = H.card)
    (hv : Cs.Cmax.card = H.card)
    (satRm : ∀ r ∈ Cs.Rmax, ∀ c, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d)
    (satCm : ∀ c ∈ Cs.Cmax, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d)
    {q : Fin Cs.l} (hq : q ∉ Cs.CT ∪ Cs.E d) :
    Cs.g q ≤ Cs.a + Cs.b - 2 * d ∧ ∀ r c, 0 < Cs.W r c → Cs.col r c = q →
      Cs.offR H x0 r ∧ Cs.offC H y0 c := by
  have key : ∀ r c, 0 < Cs.W r c → Cs.col r c = q → Cs.offR H x0 r ∧ Cs.offC H y0 c :=
    fun r c hW hrc => ⟨D.S.offR_of_not_max hN4 hu fun hr => hq (hrc ▸ satRm r hr c hW),
      D.S.offC_of_not_max hN4 hv fun hc => hq (hrc ▸ satCm c hc r hW)⟩
  obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
  obtain ⟨h1, h2⟩ := key r c hW rfl
  have := D.hdR r h1
  have := D.hdC c h2
  refine ⟨?_, key⟩
  have e : Cs.g (Cs.col r c) = Cs.lr r + Cs.lc c := Cs.fill r c hW
  linarith

end Cells

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 d : ℝ}

/-- a cell of two intervals of drop `d`, when `2t ∉ H + [0, 2d]`, is its own color, of length
`T − 2d`, outside `CT ∪ E` -/
lemma S8d.F_cell (D : Cs.S8d H x0 y0 d) (hu : Cs.Rmax.card = H.card)
    (hv : Cs.Cmax.card = H.card) {t : ℝ}
    (Eall : ∀ η ∈ H, ∃ q ∈ Cs.E d, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d))
    (Esh : ∀ q ∈ Cs.E d, ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d))
    (Rdsh : ∀ r ∈ Cs.Rd H x0 d, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N (x0 + t) (Cs.a - d))
    (Cdsh : ∀ c ∈ Cs.Cd H y0 d, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N (y0 + t) (Cs.b - d))
    (satRm : ∀ r ∈ Cs.Rmax, ∀ c, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d)
    (satCm : ∀ c ∈ Cs.Cmax, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d)
    (h2t : ¬ ∃ η ∈ H, ∃ e : ℝ, 0 ≤ e ∧ e ≤ 2 * d ∧ ((2 * t : ℝ) : AddCircle N) = η + e)
    {r : Fin Cs.m} {c : Fin Cs.n} (hr : r ∈ Cs.Rd H x0 d) (hc : c ∈ Cs.Cd H y0 d) :
    Cs.col r c ∉ Cs.CT ∪ Cs.E d ∧ Cs.g (Cs.col r c) = Cs.a + Cs.b - 2 * d ∧
      Cs.Kq (Cs.col r c) = Cs.Ir r + Cs.Jc c ∧
      ∃ η ∈ H, Cs.Ir r + Cs.Jc c = η +ᵥ arc N (x0 + y0 + 2 * t) (Cs.a + Cs.b - 2 * d) := by
  have hNp : (0 : ℝ) < N := hN.out
  have hda : d < Cs.a := by linarith [(Cs.mem_Rd.1 hr).2, Cs.lr_pos r]
  have hdb : d < Cs.b := by linarith [(Cs.mem_Cd.1 hc).2, Cs.lc_pos c]
  have hT : Cs.a + Cs.b < N := by linarith [a_le hN4 (Cs := Cs), b_le hN4 (Cs := Cs)]
  obtain ⟨η1, hη1, hI⟩ := Rdsh r hr
  obtain ⟨η2, hη2, hJ⟩ := Cdsh c hc
  have hcell : Cs.Ir r + Cs.Jc c = (η1 + η2) +ᵥ arc N (x0 + y0 + 2 * t) (Cs.a + Cs.b - 2 * d) := by
    rw [hI, hJ, vadd_arc_add_vadd_arc _ _ (by linarith) (by linarith)]
    congr 2 <;> ring
  have hη12 : η1 + η2 ∈ H := D.S.hH.add_mem _ hη1 _ hη2
  have hsubK := Cs.cell_sub hN4 r c
  -- not in `CT`
  have hnCT : Cs.col r c ∉ Cs.CT := by
    intro hq
    obtain ⟨η, hη, hK⟩ := D.S.ctF _ hq
    rw [hcell, hK] at hsubK
    have := mem_hset_of_vadd_subset hNp D.S.hH hη (by linarith) hT hsubK
    rw [show x0 + y0 - (x0 + y0 + 2 * t) = -(2 * t) by ring,
      show Cs.a + Cs.b - (Cs.a + Cs.b - 2 * d) = 2 * d by ring] at this
    exact h2t (shift_of_mem_hset D.S.hH hη12 this)
  -- not in `E`
  have hnE : Cs.col r c ∉ Cs.E d := by
    intro hq
    obtain ⟨η, hη, hK⟩ := Esh _ hq
    rw [hcell, hK] at hsubK
    have := mem_hset_of_vadd_subset hNp D.S.hH hη (by linarith) (by linarith [D.d0]) hsubK
    rw [show x0 + y0 + t - (x0 + y0 + 2 * t) = -t by ring,
      show Cs.a + Cs.b - d - (Cs.a + Cs.b - 2 * d) = d by ring] at this
    obtain ⟨η', hη', e, he0, he1, hte⟩ := shift_of_mem_hset D.S.hH hη12 this
    -- then `[x₀ + y₀ + t; T − d]` lies in `[x₀ + y₀; T]`: an `E` color inside a `CT` color
    obtain ⟨q1, hq1, hK1⟩ := Eall 0 D.S.hH.zero_mem
    rw [zero_vadd] at hK1
    have : Cs.Kq q1 ⊆ ⋃ q ∈ Cs.CT, Cs.Kq q := by
      rw [hK1]
      exact (subset_of_eq (by rfl)).trans ((show arc N (x0 + y0 + t) (Cs.a + Cs.b - d) ⊆
        hset H (x0 + y0) (Cs.a + Cs.b) from fun w hw =>
          hset_shift (σ := x0 + y0) (c := Cs.a + Cs.b) (c' := Cs.a + Cs.b - d) D.S.hH hη' hte he0
            (by linarith) (mem_iUnion₂.2 ⟨0, D.S.hH.zero_mem,
            by rw [zero_vadd]; exact hw⟩)).trans (D.S.hset_sub hN4))
    exact (Cs.mem_E.1 hq1).1 (Cs.mem_of_sub _ _ this)
  have hn : Cs.col r c ∉ Cs.CT ∪ Cs.E d := by
    rw [Finset.mem_union]; push_neg; exact ⟨hnCT, hnE⟩
  have hle := (D.g_le_2d hN4 hu hv satRm satCm hn).1
  have hge := Cs.len_le hN4 r c
  have hlr := (Cs.mem_Rd.1 hr).2
  have hlc := (Cs.mem_Cd.1 hc).2
  have hg : Cs.g (Cs.col r c) = Cs.a + Cs.b - 2 * d := by linarith
  refine ⟨hn, hg, ?_, ⟨_, hη12, hcell⟩⟩
  have hsub := Cs.cell_sub hN4 r c
  rw [Ir, Jc, arc_add_arc (Cs.lr_pos r).le (Cs.lc_pos c).le, Kq, hg,
    show Cs.lr r + Cs.lc c = Cs.a + Cs.b - 2 * d by linarith] at hsub ⊢
  exact (arc_eq_of_subset (by linarith) (by linarith [D.d0]) hsub).symm

end Cells

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 d : ℝ}

/-- **Step 8, both attain the least drop, `2t ∉ H + [0, 2d]`**: the second form -/
theorem S8d.both_form2 (D : Cs.S8d H x0 y0 d) (hu : Cs.Rmax.card = H.card)
    (hv : Cs.Cmax.card = H.card)
    (hα : Cs.wsum (Cs.Rd H x0 d) Cs.Cmax (Cs.E d) = (Cs.Q - 1) * H.card)
    (hβ : Cs.wsum Cs.Rmax (Cs.Cd H y0 d) (Cs.E d) = (Cs.P - 1) * H.card)
    (hE : ((Cs.E d).card : ℝ) = H.card) {t : ℝ} {rs : Fin Cs.m} (hrs : rs ∈ Cs.Rd H x0 d)
    (ht : Cs.sr rs = x0 + t) (hC : (Cs.Cd H y0 d).Nonempty)
    (Eall : ∀ η ∈ H, ∃ q ∈ Cs.E d, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d))
    (Esh : ∀ q ∈ Cs.E d, ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d))
    (Rdsh : ∀ r ∈ Cs.Rd H x0 d, ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N (x0 + t) (Cs.a - d))
    (Cdsh : ∀ c ∈ Cs.Cd H y0 d, ∃ η ∈ H, Cs.Jc c = η +ᵥ arc N (y0 + t) (Cs.b - d))
    (satRm : ∀ r ∈ Cs.Rmax, ∀ c, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d)
    (satCm : ∀ c ∈ Cs.Cmax, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d)
    (h2t : ¬ ∃ η ∈ H, ∃ e : ℝ, 0 ≤ e ∧ e ≤ 2 * d ∧ ((2 * t : ℝ) : AddCircle N) = η + e) :
    Cs.Form2 H x0 y0 t d := by
  classical
  have hP1 := Cs.oneP
  have hQ1 := Cs.oneQ
  have hPQ := Cs.PQ
  have hh : (1 : ℝ) ≤ H.card := by exact_mod_cast Finset.card_pos.2 ⟨0, D.S.hH.zero_mem⟩
  set Rd := Cs.Rd H x0 d
  set Cd := Cs.Cd H y0 d
  set F := (Rd ×ˢ Cd).image (fun p => Cs.col p.1 p.2) with hFdef
  have memF : ∀ q, q ∈ F ↔ ∃ r ∈ Rd, ∃ c ∈ Cd, Cs.col r c = q := by
    intro q
    simp only [hFdef, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨r, c, ⟨hr, hc⟩, rfl⟩; exact ⟨r, hr, c, hc, rfl⟩
    · rintro ⟨r, hr, c, hc, rfl⟩; exact ⟨r, c, ⟨hr, hc⟩, rfl⟩
  have Fc : ∀ r ∈ Rd, ∀ c ∈ Cd, _ := fun r hr c hc =>
    D.F_cell hN4 hu hv Eall Esh Rdsh Cdsh satRm satCm h2t hr hc
  have hlr : ∀ r ∈ Rd, Cs.lr r = Cs.a - d := fun r hr => (Cs.mem_Rd.1 hr).2
  have hlc : ∀ c ∈ Cd, Cs.lc c = Cs.b - d := fun c hc => (Cs.mem_Cd.1 hc).2
  have hFn : ∀ q ∈ F, q ∉ Cs.CT ∪ Cs.E d := fun q hq => by
    obtain ⟨r, hr, c, hc, rfl⟩ := (memF q).1 hq; exact (Fc r hr c hc).1
  have hFg : ∀ q ∈ F, Cs.g q = Cs.a + Cs.b - 2 * d := fun q hq => by
    obtain ⟨r, hr, c, hc, rfl⟩ := (memF q).1 hq; exact (Fc r hr c hc).2.1
  have dEF : Disjoint (Cs.E d) F := Finset.disjoint_left.2 fun q hq hq' =>
    hFn q hq' (Finset.mem_union_right _ hq)
  have dCTEF : Disjoint (Cs.CT ∪ Cs.E d) F := Finset.disjoint_left.2 fun q hq hq' => hFn q hq' hq
  have hda : d < Cs.a := by linarith [hlr rs hrs, Cs.lr_pos rs]
  obtain ⟨c1', hc1'⟩ := hC
  have hdb : d < Cs.b := by linarith [hlc c1' hc1', Cs.lc_pos c1']
  -- the weight of `F` comes from (rows of drop `d`, columns of drop `d`)
  have hFw : (F.card : ℝ) = Cs.wsum Rd Cd F := Cs.card_eq_wsum _ _ _ fun r c hW hq => by
    have hn := hFn _ hq
    obtain ⟨h1, h2⟩ := (D.g_le_2d hN4 hu hv satRm satCm hn).2 r c hW rfl
    have e : Cs.lr r + Cs.lc c = Cs.a + Cs.b - 2 * d := by rw [← hFg _ hq]; exact (Cs.fill r c hW).symm
    have := D.hdR r h1
    have := D.hdC c h2
    exact ⟨Cs.mem_Rd.2 ⟨h1, by linarith⟩, Cs.mem_Cd.2 ⟨h2, by linarith⟩⟩
  -- counting
  have hcoR := rows_coset hN4 D.S.hH Rd (x0 + t) (Cs.a - d) hlr Rdsh
  have hcoC := cols_coset hN4 D.S.hH Cd (y0 + t) (Cs.b - d) hlc Cdsh
  have hu' : (Rd.card : ℝ) ≤ H.card := by exact_mod_cast hcoR.1
  have hv' : (Cd.card : ℝ) ≤ H.card := by exact_mod_cast hcoC.1
  have hFu : (Rd.card : ℝ) ≤ F.card := by
    have : Rd.card ≤ F.card := by
      refine Finset.card_le_card_of_injOn (fun r => Cs.col r c1') (fun r hr => (memF _).2
        ⟨r, hr, c1', hc1', rfl⟩) (fun r hr r' hr' he => ?_)
      have e1 := (Fc r hr c1' hc1').2.2.1
      have e2 := (Fc r' hr' c1' hc1').2.2.1
      simp only at he
      rw [he, e2] at e1
      exact row_inj_col hN4 (by rw [hlr r hr, hlr r' hr']) e1.symm
    exact_mod_cast this
  have hFv : (Cd.card : ℝ) ≤ F.card := by
    have : Cd.card ≤ F.card := by
      refine Finset.card_le_card_of_injOn (fun c => Cs.col rs c) (fun c hc => (memF _).2
        ⟨rs, hrs, c, hc, rfl⟩) (fun c hc c' hc' he => ?_)
      have e1 := (Fc rs hrs c hc).2.2.1
      have e2 := (Fc rs hrs c' hc').2.2.1
      simp only at he
      rw [he, e2] at e1
      exact col_inj_row hN4 (by rw [hlc c hc, hlc c' hc']) e1.symm
    exact_mod_cast this
  have hrow := Cs.wsum_rows_le Rd Cs.Cmax Cd (Cs.E d) F dEF
  have hcol := Cs.wsum_cols_le Cs.Rmax Rd Cd (Cs.E d) F dEF
  rw [hα, ← hFw] at hrow
  rw [hβ, ← hFw] at hcol
  have a1 : Cs.P * Rd.card ≤ Cs.P * H.card := mul_le_mul_of_nonneg_left hu' (by linarith)
  have a2 : Cs.Q * Cd.card ≤ Cs.Q * H.card := mul_le_mul_of_nonneg_left hv' (by linarith)
  have a3 : Cs.P * Rd.card ≤ Cs.P * F.card := mul_le_mul_of_nonneg_left hFu (by linarith)
  have a4 : Cs.Q * Cd.card ≤ Cs.Q * F.card := mul_le_mul_of_nonneg_left hFv (by linarith)
  have a5 : Cs.P * H.card + Cs.Q * H.card = 3 * H.card := by rw [← add_mul, hPQ]
  have a6 : Cs.P * F.card + Cs.Q * F.card = 3 * F.card := by rw [← add_mul, hPQ]
  have hFh : (F.card : ℝ) = H.card := by nlinarith
  have hRdh : (Rd.card : ℝ) = H.card := by
    refine le_antisymm hu' (le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < Cs.P))
    nlinarith
  have hCdh : (Cd.card : ℝ) = H.card := by
    refine le_antisymm hv' (le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < Cs.Q))
    nlinarith
  have hPeq : Cs.P = Cs.Q := by
    rw [hRdh, hFh] at hrow
    rw [hCdh, hFh] at hcol
    have b1 : Cs.Q * H.card ≤ Cs.P * H.card := by linarith
    have b2 : Cs.P * H.card ≤ Cs.Q * H.card := by linarith
    exact le_antisymm (le_of_mul_le_mul_right b2 (by linarith))
      (le_of_mul_le_mul_right b1 (by linarith))
  have hP32 : Cs.P = 3 / 2 := by linarith
  have hRdh' : Rd.card = H.card := by exact_mod_cast hRdh
  have hCdh' : Cd.card = H.card := by exact_mod_cast hCdh
  have Rdall := hcoR.2 hRdh'
  have Cdall := hcoC.2 hCdh'
  -- saturations of the intervals of drop `d`
  have satRd : ∀ r ∈ Rd, ∀ c, 0 < Cs.W r c → Cs.col r c ∈ Cs.E d ∪ F := by
    refine Cs.sat_rows' Rd Finset.univ _ ?_
    rw [Cs.wsum_union _ _ dEF]
    have := Cs.wsum_mono_rect (Cs.E d) (subset_refl Rd) (Finset.subset_univ Cs.Cmax)
    have := Cs.wsum_mono_rect F (subset_refl Rd) (Finset.subset_univ Cd)
    rw [hα] at *
    rw [hRdh]
    nlinarith
  have satCd : ∀ c ∈ Cd, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Cs.E d ∪ F := by
    refine Cs.sat_cols' Finset.univ Cd _ ?_
    rw [Cs.wsum_union _ _ dEF]
    have := Cs.wsum_mono_rect (Cs.E d) (Finset.subset_univ Cs.Rmax) (subset_refl Cd)
    have := Cs.wsum_mono_rect F (Finset.subset_univ Rd) (subset_refl Cd)
    rw [hβ] at *
    rw [hCdh]
    nlinarith
  -- the families
  have hIrs : Cs.Ir rs = arc N (x0 + t) (Cs.a - d) := by rw [Ir, hlr rs hrs, ht]
  obtain ⟨c1, hc1, hJ1⟩ := Cdall 0 D.S.hH.zero_mem
  rw [zero_vadd] at hJ1
  have Fall : ∀ η ∈ H, ∃ q ∈ F, Cs.Kq q = η +ᵥ arc N (x0 + y0 + 2 * t) (Cs.a + Cs.b - 2 * d) := by
    intro η hη
    obtain ⟨c, hc, hJ⟩ := Cdall η hη
    refine ⟨_, (memF _).2 ⟨rs, hrs, c, hc, rfl⟩, ?_⟩
    rw [(Fc rs hrs c hc).2.2.1, hIrs, hJ, arc_add_vadd η (by linarith) (by linarith)]
    congr 2 <;> ring
  have Fsh : ∀ q ∈ F, ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0 + 2 * t) (Cs.a + Cs.b - 2 * d) := by
    intro q hq
    obtain ⟨r, hr, c, hc, rfl⟩ := (memF q).1 hq
    obtain ⟨_, _, hK, η, hη, he⟩ := Fc r hr c hc
    exact ⟨η, hη, hK.trans he⟩
  obtain ⟨r0, hr0, hI0⟩ := D.S.row0
  obtain ⟨c0, hc0, hJ0⟩ := D.S.col0
  set Zf := Cs.CT ∪ Cs.E d ∪ F
  have sub1 : Cs.CT ∪ Cs.E d ⊆ Zf := Finset.subset_union_left
  have hall := Cs.step5 hN4 D.S.hH x0 y0 t d D.d0.le hda.le hdb.le (Cs.Rmax ∪ Rd) (Cs.Cmax ∪ Cd)
    (fun r hr => by
      rcases Finset.mem_union.1 hr with hr | hr
      · obtain ⟨η, hη, he⟩ := D.S.rowsM r hr; exact ⟨η, hη, Or.inl he⟩
      · obtain ⟨η, hη, he⟩ := Rdsh r hr; exact ⟨η, hη, Or.inr he⟩)
    (fun c hc => by
      rcases Finset.mem_union.1 hc with hc | hc
      · obtain ⟨η, hη, he⟩ := D.S.colsM c hc; exact ⟨η, hη, Or.inl he⟩
      · obtain ⟨η, hη, he⟩ := Cdsh c hc; exact ⟨η, hη, Or.inr he⟩)
    ⟨r0, Finset.mem_union_left _ hr0, hI0⟩ ⟨rs, Finset.mem_union_right _ hrs, hIrs⟩
    ⟨c0, Finset.mem_union_left _ hc0, hJ0⟩ ⟨c1, Finset.mem_union_right _ hc1, hJ1⟩ Zf
    (D.S.hset_sub' hN4 Zf (Finset.subset_union_left.trans sub1))
    (hset_sub_of_all hN4 fun η hη => by
      obtain ⟨q, hq, he⟩ := Eall η hη; exact ⟨q, sub1 (Finset.mem_union_right _ hq), he⟩)
    (hset_sub_of_all hN4 fun η hη => by
      obtain ⟨q, hq, he⟩ := Fall η hη; exact ⟨q, Finset.mem_union_right _ hq, he⟩)
    (fun q hq => by
      rcases Finset.mem_union.1 hq with hq | hq
      · rcases Finset.mem_union.1 hq with hq | hq
        · obtain ⟨η, hη, he⟩ := D.S.ctF q hq
          exact ⟨η, hη, 0, by norm_num, by simpa using he⟩
        · obtain ⟨η, hη, he⟩ := Esh q hq
          exact ⟨η, hη, 1, by norm_num, by simpa using he⟩
      · obtain ⟨η, hη, he⟩ := Fsh q hq
        exact ⟨η, hη, 2, le_rfl, by simpa using he⟩)
    (fun r c hW hrc => by
      rcases hrc with hr | hc
      · rcases Finset.mem_union.1 hr with hr | hr
        · exact sub1 (satRm r hr c hW)
        · rcases Finset.mem_union.1 (satRd r hr c hW) with h | h
          · exact sub1 (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact sub1 (satCm c hc r hW)
        · rcases Finset.mem_union.1 (satCd c hc r hW) with h | h
          · exact sub1 (Finset.mem_union_right _ h)
          · exact Finset.mem_union_right _ h)
    (fun r r' hr hr' => by
      have hrm : r ∉ Cs.Rmax := fun h => hr (Finset.mem_union_left _ h)
      have hrd : r ∉ Rd := fun h => hr (Finset.mem_union_right _ h)
      have hoff := D.S.offR_of_not_max hN4 hu hrm
      have h1 := D.hdR r hoff
      have h2 : Cs.lr r ≠ Cs.a - d := fun e => hrd (Cs.mem_Rd.2 ⟨hoff, e⟩)
      have h3 : Cs.lr r < Cs.a - d := lt_of_le_of_ne (by linarith) h2
      rcases Finset.mem_union.1 hr' with hr' | hr'
      · rw [(Cs.mem_Rmax r').1 hr']; linarith [D.d0]
      · rw [hlr r' hr']; exact h3)
    (fun c c' hc hc' => by
      have hcm : c ∉ Cs.Cmax := fun h => hc (Finset.mem_union_left _ h)
      have hcd : c ∉ Cd := fun h => hc (Finset.mem_union_right _ h)
      have hoff := D.S.offC_of_not_max hN4 hv hcm
      have h1 := D.hdC c hoff
      have h2 : Cs.lc c ≠ Cs.b - d := fun e => hcd (Cs.mem_Cd.2 ⟨hoff, e⟩)
      have h3 : Cs.lc c < Cs.b - d := lt_of_le_of_ne (by linarith) h2
      rcases Finset.mem_union.1 hc' with hc' | hc'
      · rw [(Cs.mem_Cmax c').1 hc']; linarith [D.d0]
      · rw [hlc c' hc']; exact h3)
  -- counting: `l = 3h`, `m = n = 2h`
  have hl : (Cs.l : ℝ) = 3 * H.card := by
    have : Zf = Finset.univ := Finset.eq_univ_of_forall hall
    have h2 := congrArg Finset.card this
    rw [Finset.card_union_of_disjoint dCTEF, Finset.card_union_of_disjoint (Cs.disjoint_CT_E d),
      Finset.card_univ, Fintype.card_fin] at h2
    rw [← h2]; push_cast; rw [D.S.cardCT, hE, hFh]; ring
  have hRU : Cs.Rmax ∪ Rd = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have := Cs.mP; rw [hP32, hl] at this
    rw [Finset.card_union_of_disjoint (D.disjoint_Rd_Rmax hN4).symm, hu, hRdh', Fintype.card_fin]
    exact_mod_cast (by linarith : (Cs.m : ℝ) = H.card + H.card).symm
  have hCU : Cs.Cmax ∪ Cd = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have := Cs.nQ; rw [← hPeq, hP32, hl] at this
    rw [Finset.card_union_of_disjoint (D.disjoint_Cd_Cmax hN4).symm, hv, hCdh', Fintype.card_fin]
    exact_mod_cast (by linarith : (Cs.n : ℝ) = H.card + H.card).symm
  obtain ⟨q0, hq0, he0⟩ := D.S.ctAll 0 D.S.hH.zero_mem
  rw [zero_vadd] at he0
  obtain ⟨q1, hq1, he1⟩ := Eall 0 D.S.hH.zero_mem
  rw [zero_vadd] at he1
  refine ⟨D.S.hH, D.d0.le, hda, hdb, fun r => ?_, fun c => ?_, ⟨r0, hI0⟩, ⟨rs, hIrs⟩, ⟨c0, hJ0⟩,
    ⟨c1, hJ1⟩, ?_, ?_, fun η hη => ?_, fun η hη => ?_, fun η hη => ?_⟩
  · have hr : r ∈ Cs.Rmax ∪ Rd := hRU ▸ Finset.mem_univ r
    rcases Finset.mem_union.1 hr with hr | hr
    · obtain ⟨η, hη, he⟩ := D.S.rowsM r hr; exact ⟨η, hη, Or.inl he⟩
    · obtain ⟨η, hη, he⟩ := Rdsh r hr; exact ⟨η, hη, Or.inr he⟩
  · have hc : c ∈ Cs.Cmax ∪ Cd := hCU ▸ Finset.mem_univ c
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨η, hη, he⟩ := D.S.colsM c hc; exact ⟨η, hη, Or.inl he⟩
    · obtain ⟨η, hη, he⟩ := Cdsh c hc; exact ⟨η, hη, Or.inr he⟩
  · rw [← Cs.lenr]
    rw [show (∑ r : Fin Cs.m, (Cs.er r - Cs.sr r)) = ∑ r : Fin Cs.m, Cs.lr r from rfl,
      ← Finset.sum_subset (Finset.subset_univ (Cs.Rmax ∪ Rd)) (fun r _ hr =>
        absurd (hRU ▸ Finset.mem_univ r) hr),
      Finset.sum_union (D.disjoint_Rd_Rmax hN4).symm,
      Finset.sum_congr rfl fun r hr => (Cs.mem_Rmax r).1 hr,
      Finset.sum_congr rfl fun r hr => hlr r hr, Finset.sum_const, Finset.sum_const, hu, hRdh',
      nsmul_eq_mul, nsmul_eq_mul]
  · rw [← Cs.lenc]
    rw [show (∑ c : Fin Cs.n, (Cs.ec c - Cs.sc c)) = ∑ c : Fin Cs.n, Cs.lc c from rfl,
      ← Finset.sum_subset (Finset.subset_univ (Cs.Cmax ∪ Cd)) (fun c _ hc =>
        absurd (hCU ▸ Finset.mem_univ c) hc),
      Finset.sum_union (D.disjoint_Cd_Cmax hN4).symm,
      Finset.sum_congr rfl fun c hc => (Cs.mem_Cmax c).1 hc,
      Finset.sum_congr rfl fun c hc => hlc c hc, Finset.sum_const, Finset.sum_const, hv, hCdh',
      nsmul_eq_mul, nsmul_eq_mul]
  · obtain ⟨q, hq, he⟩ := Eall η hη
    rw [← he0, ← he]
    exact Cs.gdis fun e => (Cs.mem_E.1 hq).1 (e ▸ hq0)
  · obtain ⟨q, hq, he⟩ := Fall η hη
    rw [← he0, ← he]
    exact Cs.gdis fun e => hFn q hq (e ▸ Finset.mem_union_left _ hq0)
  · obtain ⟨q, hq, he⟩ := Fall η hη
    rw [← he1, ← he]
    exact Cs.gdis fun e => hFn q hq (e ▸ Finset.mem_union_right _ hq1)

end Cells

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 : ℝ}

open Classical in
/-- **Step 8 (case `(1,1)`)**: alternative (i), the first form or the second form -/
theorem S8.classify (S : Cs.S8 H x0 y0) (hPQ : Cs.Q ≤ Cs.P) :
    Cs.Alt1 ∨ (∃ t d, Cs.Form1 H x0 y0 t d) ∨ (∃ t d, Cs.Form2 H x0 y0 t d) := by
  by_cases hno : (∀ r, ¬ Cs.offR H x0 r) ∧ (∀ c, ¬ Cs.offC H y0 c)
  · exact Or.inl (S.alt1_of_noff hN4 hno.1 hno.2)
  set DS : Finset ℝ := ((Finset.univ.filter fun r => Cs.offR H x0 r).image fun r => Cs.a - Cs.lr r) ∪
    ((Finset.univ.filter fun c => Cs.offC H y0 c).image fun c => Cs.b - Cs.lc c) with hDS
  have hne : DS.Nonempty := by
    rw [not_and_or] at hno
    rcases hno with h | h
    · push_neg at h
      obtain ⟨r, hr⟩ := h
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simpa using hr))⟩
    · push_neg at h
      obtain ⟨c, hc⟩ := h
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa using hc))⟩
  set d := DS.min' hne
  have hdR : ∀ r, Cs.offR H x0 r → d ≤ Cs.a - Cs.lr r := fun r hr =>
    DS.min'_le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simpa using hr)))
  have hdC : ∀ c, Cs.offC H y0 c → d ≤ Cs.b - Cs.lc c := fun c hc =>
    DS.min'_le _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa using hc)))
  have hmem := DS.min'_mem hne
  have hatt : (∃ r, Cs.offR H x0 r ∧ Cs.a - Cs.lr r = d) ∨ (∃ c, Cs.offC H y0 c ∧ Cs.b - Cs.lc c = d) := by
    rcases Finset.mem_union.1 hmem with h | h
    · obtain ⟨r, hr, he⟩ := Finset.mem_image.1 h
      exact Or.inl ⟨r, by simpa using hr, he⟩
    · obtain ⟨c, hc, he⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨c, by simpa using hc, he⟩
  have hd0 : 0 < d := by
    rcases hatt with ⟨r, hr, he⟩ | ⟨c, hc, he⟩
    · rw [← he]; linarith [S.offR_lt hN4 hr]
    · rw [← he]; linarith [S.offC_lt hN4 hc]
  have D : Cs.S8d H x0 y0 d := ⟨S, hd0, hdR, hdC⟩
  rcases (Cs.Rd H x0 d).eq_empty_or_nonempty with hR | hR <;>
    rcases (Cs.Cd H y0 d).eq_empty_or_nonempty with hC | hC
  · exfalso
    rcases hatt with ⟨r, hr, he⟩ | ⟨c, hc, he⟩
    · have : r ∈ Cs.Rd H x0 d := Cs.mem_Rd.2 ⟨hr, by linarith⟩
      rw [hR] at this; simp at this
    · have : c ∈ Cs.Cd H y0 d := Cs.mem_Cd.2 ⟨hc, by linarith⟩
      rw [hC] at this; simp at this
  · obtain ⟨t, hF⟩ := D.only_cols hN4 hR hC
    exact Or.inr (Or.inl ⟨t, d, hF⟩)
  · exact (D.not_only_rows hN4 hPQ hR hC).elim
  · obtain ⟨hu, hv, hE, hβ, hα⟩ := D.both_arith hN4 hR hC
    have hE' : (Cs.E d).card = H.card := by exact_mod_cast hE
    obtain ⟨rs, hrs⟩ := hR
    set t : ℝ := Cs.sr rs - x0
    have ht : Cs.sr rs = x0 + t := by simp only [t]; ring
    obtain ⟨Esh, Eall⟩ := D.E_shape_of_row hN4 hv hE' hrs ht
    have Rdsh := D.Rd_shape hN4 Esh
    have Cdsh := D.Cd_shape hN4 Esh
    have hP1 := Cs.oneP
    have hQ1 := Cs.oneQ
    have satRm : ∀ r ∈ Cs.Rmax, ∀ c, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d := by
      refine Cs.sat_rows' Cs.Rmax Finset.univ _ ?_
      rw [Cs.wsum_union _ _ (Cs.disjoint_CT_E d), hu]
      have := Cs.wsum_mono_rect Cs.CT (subset_refl Cs.Rmax) (Finset.subset_univ Cs.Cmax)
      have := Cs.wsum_mono_rect (Cs.E d) (subset_refl Cs.Rmax) (Finset.subset_univ (Cs.Cd H y0 d))
      rw [S.wsum_CT hN4, hβ] at *
      nlinarith
    have satCm : ∀ c ∈ Cs.Cmax, ∀ r, 0 < Cs.W r c → Cs.col r c ∈ Cs.CT ∪ Cs.E d := by
      refine Cs.sat_cols' Finset.univ Cs.Cmax _ ?_
      rw [Cs.wsum_union _ _ (Cs.disjoint_CT_E d), hv]
      have := Cs.wsum_mono_rect Cs.CT (Finset.subset_univ Cs.Rmax) (subset_refl Cs.Cmax)
      have := Cs.wsum_mono_rect (Cs.E d) (Finset.subset_univ (Cs.Rd H x0 d)) (subset_refl Cs.Cmax)
      rw [S.wsum_CT hN4, hα] at *
      nlinarith
    by_cases h2t : ∃ η ∈ H, ∃ e : ℝ, 0 ≤ e ∧ e ≤ 2 * d ∧ ((2 * t : ℝ) : AddCircle N) = η + e
    · obtain ⟨η, hη, e, he0, he, h2⟩ := h2t
      exact Or.inl (D.both_alt1 hN4 hu hv Esh Eall satRm satCm hη h2 he0 he)
    · exact Or.inr (Or.inr ⟨t, d, D.both_form2 hN4 hu hv hα hβ hE hrs ht hC Eall Esh Rdsh Cdsh
        satRm satCm h2t⟩)

end Cells

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs}

lemma sum_lc_univ (hC : Cs.Cmax = Finset.univ) : (Cs.n : ℝ) * Cs.b = 1 := by
  rw [← Cs.lenc]
  have : ∑ c : Fin Cs.n, Cs.lc c = ∑ c : Fin Cs.n, Cs.b :=
    Finset.sum_congr rfl fun c _ => (Cs.mem_Cmax c).1 (hC ▸ Finset.mem_univ c)
  rw [show (∑ c : Fin Cs.n, (Cs.ec c - Cs.sc c)) = ∑ c : Fin Cs.n, Cs.lc c from rfl, this]
  simp

/-- a largest row plus a largest column is its color -/
lemma max_Kq {r : Fin Cs.m} {c : Fin Cs.n} (hr : r ∈ Cs.Rmax) (hc : c ∈ Cs.Cmax) :
    Cs.Kq (Cs.col r c) = Cs.Ir r + Cs.Jc c := by
  obtain ⟨h1, h2⟩ := Cs.max_cell hN4 r c ((Cs.mem_Rmax r).1 hr) ((Cs.mem_Cmax c).1 hc)
  rw [Kq, h1, arc_eq_of_coe_eq h2, Cs.Ir_eq r hr, Cs.Jc_eq c hc,
    arc_add_arc (a_pos hN4).le (b_pos hN4).le]

/-- two largest cells at starts not differing by `η` are disjoint -/
lemma disj_max {r r' : Fin Cs.m} {c c' : Fin Cs.n} (hr : r ∈ Cs.Rmax) (hr' : r' ∈ Cs.Rmax)
    (hc : c ∈ Cs.Cmax) (hc' : c' ∈ Cs.Cmax) {σ σ' : ℝ} {η : AddCircle N}
    (h1 : Cs.Ir r + Cs.Jc c = arc N σ (Cs.a + Cs.b))
    (h2 : Cs.Ir r' + Cs.Jc c' = η +ᵥ arc N σ' (Cs.a + Cs.b))
    (hne : ((σ : ℝ) : AddCircle N) ≠ η + σ') :
    Disjoint (arc N σ (Cs.a + Cs.b)) (η +ᵥ arc N σ' (Cs.a + Cs.b)) := by
  rw [← h1, ← h2, ← max_Kq hN4 hr hc, ← max_Kq hN4 hr' hc']
  refine Cs.gdis fun e => hne ?_
  have : arc N σ (Cs.a + Cs.b) = η +ᵥ arc N σ' (Cs.a + Cs.b) := by
    rw [← h1, ← h2, ← max_Kq hN4 hr hc, ← max_Kq hN4 hr' hc', e]
  exact arc_eq_vadd_start (by linarith [a_pos hN4 (Cs := Cs), b_pos hN4 (Cs := Cs)])
    (by linarith [a_le hN4 (Cs := Cs), b_le hN4 (Cs := Cs)]) this

open Classical in
/-- `2h` rows in two moved families of `h`: each family has all `h` copies -/
lemma two_families {H : Finset (AddCircle N)} (hH : IsFinSub H) {ρ₁ ρ₂ : ℝ}
    (hall : ∀ r, Cs.lr r = Cs.a ∧ ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N ρ₁ Cs.a ∨
      Cs.Ir r = η +ᵥ arc N ρ₂ Cs.a) (hm : Cs.m = 2 * H.card) :
    (∀ η ∈ H, ∃ r, Cs.Ir r = η +ᵥ arc N ρ₁ Cs.a) ∧ (∀ η ∈ H, ∃ r, Cs.Ir r = η +ᵥ arc N ρ₂ Cs.a) := by
  set R1 := Finset.univ.filter fun r => ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N ρ₁ Cs.a
  set R2 := Finset.univ.filter fun r => ∃ η ∈ H, Cs.Ir r = η +ᵥ arc N ρ₂ Cs.a
  have h1 := rows_coset hN4 hH R1 ρ₁ Cs.a (fun r _ => (hall r).1) fun r hr => by simpa [R1] using hr
  have h2 := rows_coset hN4 hH R2 ρ₂ Cs.a (fun r _ => (hall r).1) fun r hr => by simpa [R2] using hr
  have hU : R1 ∪ R2 = Finset.univ := Finset.eq_univ_of_forall fun r => by
    obtain ⟨_, η, hη, he | he⟩ := hall r
    · exact Finset.mem_union_left _ (by simp only [R1, Finset.mem_filter]; exact ⟨mem_univ _, η, hη, he⟩)
    · exact Finset.mem_union_right _ (by simp only [R2, Finset.mem_filter]; exact ⟨mem_univ _, η, hη, he⟩)
  have hc : (Finset.univ : Finset (Fin Cs.m)).card ≤ R1.card + R2.card :=
    hU ▸ Finset.card_union_le R1 R2
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have e1 : R1.card = H.card := by omega
  have e2 : R2.card = H.card := by omega
  exact ⟨fun η hη => by obtain ⟨r, _, he⟩ := h1.2 e1 η hη; exact ⟨r, he⟩,
    fun η hη => by obtain ⟨r, _, he⟩ := h2.2 e2 η hη; exact ⟨r, he⟩⟩

end Cells

lemma ne_vadd_of_not_mem {H : Finset (AddCircle N)} (hH : IsFinSub H) {σ δ : ℝ} {η : AddCircle N}
    (hδ : ((δ : ℝ) : AddCircle N) ∉ H) (hη : η ∈ H) :
    ((σ : ℝ) : AddCircle N) ≠ η + ((σ + δ : ℝ) : AddCircle N) := by
  intro e
  apply hδ
  have h0 : η + ((δ : ℝ) : AddCircle N) = 0 := by
    calc η + ((δ : ℝ) : AddCircle N) = η + ((σ + δ : ℝ) : AddCircle N) - σ := by
          rw [AddCircle.coe_add]; abel
      _ = 0 := by rw [← e]; abel
  rw [← neg_eq_of_add_eq_zero_right h0]; exact hH.neg_mem _ hη

namespace Cells

variable (hN4 : 4 < N)
include hN4

open Classical in
/-- **Lemma classify** (paper w5-contact.tex): at equality `P + Q = 3`, alternative (i) or one of
the two forms of alternative (ii) -/
theorem classify (hPQ : Cs.Q ≤ Cs.P) :
    Cs.Alt1 ∨ (∃ H x0 y0 t d, Cs.Form1 H x0 y0 t d) ∨ (∃ H x0 y0 t d, Cs.Form2 H x0 y0 t d) := by
  obtain ⟨i, j, hi1, hj1, hi2, hj2, hXH, hYH, hne⟩ := Cs.kneser_step hN4 hPQ
  obtain ⟨r0, hr0⟩ := Cs.exists_a
  obtain ⟨c0, hc0⟩ := Cs.exists_b
  have hXne : Cs.X.Nonempty := ⟨_, (Cs.mem_X_iff _).2 ⟨r0, (Cs.mem_Rmax r0).2 hr0, rfl⟩⟩
  have hYne : Cs.Y.Nonempty := ⟨_, (Cs.mem_Y_iff _).2 ⟨c0, (Cs.mem_Cmax c0).2 hc0, rfl⟩⟩
  have hXYne : (Cs.X + Cs.Y).Nonempty := hXne.add hYne
  have hHsub : IsFinSub (Cs.X + Cs.Y).addStab := isFinSub_addStab' hXYne
  have hTN : 2 * (Cs.a + Cs.b) < N := by linarith [a_le hN4 (Cs := Cs), b_le hN4 (Cs := Cs)]
  have ha0 := (a_pos hN4 (Cs := Cs)).le
  have hb0 := (b_pos hN4 (Cs := Cs)).le
  interval_cases i <;> interval_cases j
  · obtain ⟨x0, y0, S⟩ := Cs.s8_of_kneser hN4 hXH hYH
    rcases S.classify hN4 hPQ with h | ⟨t, d, h⟩ | ⟨t, d, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨_, x0, y0, t, d, h⟩)
    · exact Or.inr (Or.inr ⟨_, x0, y0, t, d, h⟩)
  · obtain ⟨_, hXc, hYc, hP, hQ⟩ := hne (by decide)
    obtain ⟨hRm, hCn, x0, y0, t, hrows, hcols, ht, ⟨r1, hI1⟩, ⟨c1, hJ1⟩, ⟨c2, hJ2⟩⟩ :=
      Cs.step7_12 hN4 hXH hXc hYc hYH hP hQ
    set H := (Cs.X + Cs.Y).addStab
    have hm : (Cs.m : ℝ) = H.card := by
      have : Cs.X.card = Cs.m := by rw [Cs.card_X, hRm, Finset.card_univ, Fintype.card_fin]
      rw [← this, hXc]; push_cast; ring
    have hn : (Cs.n : ℝ) = 2 * H.card := by
      have : Cs.Y.card = Cs.n := by rw [Cs.card_Y, hCn, Finset.card_univ, Fintype.card_fin]
      rw [← this, hYc]; push_cast; ring
    have hRc : (Finset.univ : Finset (Fin Cs.m)).card = H.card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast hm
    have allR := (rows_coset hN4 hHsub Finset.univ x0 Cs.a
      (fun r _ => (Cs.mem_Rmax r).1 (hRm ▸ Finset.mem_univ r)) fun r _ => hrows r).2 hRc
    refine Or.inr (Or.inl ⟨H, x0, y0, t, 0, ⟨hHsub, le_rfl, b_pos hN4, hrows,
      fun c => by simpa using hcols c, ⟨r1, hI1⟩, ⟨c1, hJ1⟩, ⟨c2, by simpa using hJ2⟩, ?_, ?_,
      fun η hη => ?_⟩⟩)
    · rw [← hm]; exact sum_lr_univ hN4 hRm
    · have := sum_lc_univ hN4 hCn; rw [hn] at this; linarith
    · obtain ⟨r, -, hI⟩ := allR η hη
      rw [sub_zero]
      refine disj_max hN4 (hRm ▸ Finset.mem_univ r1) (hRm ▸ Finset.mem_univ r)
        (hCn ▸ Finset.mem_univ c1) (hCn ▸ Finset.mem_univ c2) (σ' := x0 + y0 + t) ?_ ?_
        (ne_vadd_of_not_mem hHsub ht hη)
      · rw [hI1, hJ1, arc_add_arc ha0 hb0]
      · rw [hI, hJ2, vadd_add_arc η ha0 hb0]; congr 2; ring
  · exact absurd rfl (hne (by decide)).1
  · obtain ⟨_, hXc, hYc, hP, hQ⟩ := hne (by decide)
    obtain ⟨hRm, hCn, -, x0, y0, t, hrows, hcols, ht, ⟨r1, hI1⟩, ⟨r2, hI2⟩, ⟨c1, hJ1⟩,
      ⟨c2, hJ2⟩⟩ := Cs.step7_22 hN4 hXH hYH hXc hYc hP hQ
    set H := (Cs.X + Cs.Y).addStab
    have hm : Cs.m = 2 * H.card := by
      have : Cs.X.card = Cs.m := by rw [Cs.card_X, hRm, Finset.card_univ, Fintype.card_fin]
      rw [← this]; exact_mod_cast hXc
    have hn : Cs.n = 2 * H.card := by
      have : Cs.Y.card = Cs.n := by rw [Cs.card_Y, hCn, Finset.card_univ, Fintype.card_fin]
      rw [← this]; exact_mod_cast hYc
    have hma : (H.card : ℝ) * Cs.a = 1 / 2 := by
      have := sum_lr_univ hN4 hRm; rw [hm] at this; push_cast at this; linarith
    have hnb : (H.card : ℝ) * Cs.b = 1 / 2 := by
      have := sum_lc_univ hN4 hCn; rw [hn] at this; push_cast at this; linarith
    by_cases h2t : ((2 * t : ℝ) : AddCircle N) ∈ H
    · refine Or.inl ⟨2 * H.card, by have := Finset.card_pos.2 ⟨0, hHsub.zero_mem⟩; omega,
        ((2 * H.card : ℕ) * x0 : ℝ), ((2 * H.card : ℕ) * y0 : ℝ), fun r x hx => ?_,
        fun c y hy => ?_⟩
      · refine two_h_mem hN4 hHsub (t := t) (e := 0) (d := 0) (a := Cs.a) h2t (by simp) le_rfl (by norm_num)
          (by linarith) ?_
        obtain ⟨η, hη, he | he⟩ := hrows r <;> rw [he] at hx
        · exact Or.inl (vadd_arc_sub_hset hη _ _ hx)
        · exact Or.inr (by rw [sub_zero]; exact vadd_arc_sub_hset hη _ _ hx)
      · refine two_h_mem hN4 hHsub (t := t) (e := 0) (d := 0) (a := Cs.b) h2t (by simp) le_rfl (by norm_num)
          (by linarith) ?_
        obtain ⟨η, hη, he | he⟩ := hcols c <;> rw [he] at hy
        · exact Or.inl (vadd_arc_sub_hset hη _ _ hy)
        · exact Or.inr (by rw [sub_zero]; exact vadd_arc_sub_hset hη _ _ hy)
    · obtain ⟨all1, all2⟩ := two_families hN4 hHsub
        (fun r => ⟨(Cs.mem_Rmax r).1 (hRm ▸ Finset.mem_univ r), hrows r⟩) hm
      have mR : ∀ r, r ∈ Cs.Rmax := fun r => hRm ▸ Finset.mem_univ r
      have mC : ∀ c, c ∈ Cs.Cmax := fun c => hCn ▸ Finset.mem_univ c
      refine Or.inr (Or.inr ⟨H, x0, y0, t, 0, ⟨hHsub, le_rfl, a_pos hN4, b_pos hN4,
        fun r => by simpa using hrows r, fun c => by simpa using hcols c, ⟨r1, hI1⟩,
        ⟨r2, by simpa using hI2⟩, ⟨c1, hJ1⟩, ⟨c2, by simpa using hJ2⟩, by linarith,
        by linarith, fun η hη => ?_, fun η hη => ?_, fun η hη => ?_⟩⟩)
      · obtain ⟨r, hI⟩ := all1 η hη
        rw [sub_zero]
        refine disj_max hN4 (mR r1) (mR r) (mC c1) (mC c2) (σ' := x0 + y0 + t) ?_ ?_
          (ne_vadd_of_not_mem hHsub ht hη)
        · rw [hI1, hJ1, arc_add_arc ha0 hb0]
        · rw [hI, hJ2, vadd_add_arc η ha0 hb0]; congr 2; ring
      · obtain ⟨r, hI⟩ := all2 η hη
        rw [mul_zero, sub_zero]
        refine disj_max hN4 (mR r1) (mR r) (mC c1) (mC c2) (σ' := x0 + y0 + 2 * t) ?_ ?_
          (ne_vadd_of_not_mem hHsub h2t hη)
        · rw [hI1, hJ1, arc_add_arc ha0 hb0]
        · rw [hI, hJ2, vadd_add_arc η ha0 hb0]; congr 2; ring
      · obtain ⟨r, hI⟩ := all2 η hη
        rw [mul_zero, sub_zero]
        have := ne_vadd_of_not_mem (σ := x0 + y0 + t) hHsub ht hη
        rw [show x0 + y0 + t + t = x0 + y0 + 2 * t by ring] at this
        refine disj_max hN4 (mR r1) (mR r) (mC c2) (mC c2) ?_ ?_ this
        · rw [hI1, hJ2, arc_add_arc ha0 hb0]; congr 1; ring
        · rw [hI, hJ2, vadd_add_arc η ha0 hb0]; congr 2; ring

end Cells

end BridgePlan.Contact
