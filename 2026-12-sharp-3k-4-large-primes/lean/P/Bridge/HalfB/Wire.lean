import P.Bridge.HalfB.Gap
import P.Bridge.HalfB.OneSide

/-!
# Block `HalfB`: Lemma w8b-outliers from separation, oneside and twosides

w8b-s4.tex, proof of Lemma w8b-outliers from Lemmas w8b-clusters–w8b-twosides. With the diagonal scale `w`
of `Gap.lean`, an *outlier* of side `i` is a point `x` with `4x − p > w` and `L_i − x > w` (it lies in the
middle window `Mid · m`).

* `TwoSidesFin`: the finite content of Lemma w8b-twosides: if two sides have outliers, the three
  high-deficit sets through the cut `N = 8w + 16W + 16` are progressions of one step `g ≥ 2` (the
  remaining case (b), which the first half's `HighSparseStmt` excludes along `Uf`).
* `outliers_of`: `OutliersStmt` from the separation bound (`SepStmt`, all sequences), `TwoSidesFin` and
  `HighSparseStmt`; the one-set case is `oneside` (halfb4).
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open HalfAI LowDensity

namespace Out

/-- Side `i` has an outlier for the scale `w`. -/
def Outl {p : ℕ} (c : LiftCfg p) (w : ℤ) (i : Fin 3) : Prop :=
  ∃ x ∈ c.S i, w < 4 * x - p ∧ w < c.L i - x

/-- The cut of Lemma w8b-twosides. -/
def tsN {p : ℕ} (c : LiftCfg p) (w : ℤ) : ℤ := 8 * w + 16 * c.W + 16

/-- **Lemma w8b-twosides**, finite content. -/
def TwoSidesFin : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p) (w : ℤ) (m : ℕ),
    Extremal A B C → c.IsLiftOf (side A B C) → 10 ≤ trioR A B C → 1 ≤ m → Good c w m → 0 ≤ w →
    1000 * (m : ℤ) * (w + c.W + 1) ≤ p → (∃ i j, i ≠ j ∧ Outl c w i ∧ Outl c w j) →
    ∃ g ≥ 2, CommonProg c.toConfig (tsN c w) g

/-- In a `Good` configuration with `w` small, the high deficits through `tsN` are at most `w`. -/
theorem H_le_w {p : ℕ} {c : LiftCfg p} {w : ℤ} {m : ℕ} (hm : 1 ≤ m) (hg : Good c w m) (hw : 0 ≤ w)
    (hsize : 1000 * (m : ℤ) * (w + c.W + 1) ≤ p) (i : Fin 3) {v : ℤ}
    (hv : v ∈ c.toConfig.H (tsN c w) i) : v ≤ w := by
  rw [Config.mem_H, Config.mem_dfc] at hv
  obtain ⟨⟨hs, hv0, hvL⟩, hvN⟩ := hv
  simp only [LiftCfg.toConfig] at hs hvL hvN
  have hL := abs_le.1 (hg.hL i)
  have hW : 0 < c.W := LiftCfg.W_toConfig c ▸ c.toConfig.W_pos
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hmw : (m : ℤ) * (w + c.W + 1) ≥ w + c.W + 1 := by nlinarith
  unfold tsN at hvN
  rcases hg.cls i _ hs with h | h | h
  · exfalso; nlinarith
  · simpa using h
  · exfalso
    obtain ⟨-, h2⟩ := h
    -- `x = L − v ≥ p/2 − 9w − 16W − 16`, so `m (p − 2x) < 2p`
    have : (m : ℤ) * (p - 2 * (c.L i - v)) ≤ m * (19 * w + 32 * c.W + 32) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    nlinarith

/-- **Lemma w8b-outliers** (sequence form). -/
theorem outliers_of [PlanHyps] (hHS : HighSparseStmt)
    (hSep : ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), QInput F c → SepStmt F c)
    (hTS : TwoSidesFin) : OutliersStmt := by
  classical
  intro F c hQ k hk
  obtain ⟨m, hm, hwp, hwW, hgood⟩ := scale_of_gap F c hQ.1 (gap_of_sep F c hQ.1 (hSep F c hQ))
  set w := wsc F c m
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    simp only [w, wsc]
    have : (0 : ℤ) ≤ (F.p n : ℤ) / (max (kn F c m n) 1 : ℕ) := Int.ediv_nonneg (by positivity)
      (by positivity)
    positivity
  -- the size condition, eventually
  have hsize : ∀ᶠ n in Uf, 1000 * (m : ℤ) * (w n + (c n).W + 1) ≤ F.p n ∧
      4 * (k : ℤ) * w n ≤ F.p n := by
    filter_upwards [hwp (4000 * m + 4 * k), hwW 1, Out.eventually_ge_atTop_of_hyper 0,
      eventually_p_ge F (4000 * m)] with n h1 h2 _ h4
    have hW : 0 < (c n).W := LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos
    have h4' : (4000 * m : ℤ) ≤ F.p n := by exact_mod_cast h4
    have hwn := hw0 n
    push_cast at h1 h2
    constructor
    · nlinarith
    · nlinarith
  by_contra hno
  have hbad := (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 hno
  -- eventually some side has an outlier
  have hout : ∀ᶠ n in Uf, ∃ i, Outl (c n) (w n) i := by
    filter_upwards [hbad, hsize] with n hn ⟨_, hk4⟩
    simp only [not_forall, not_or, not_le] at hn
    obtain ⟨i, x, hx, h1, h2⟩ := hn
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
    have hpk : 4 * w n ≤ (F.p n : ℤ) / k := (Int.le_ediv_iff_mul_le hk0).2 (by linarith)
    have := hw0 n
    exact ⟨i, x, hx, by omega, by omega⟩
  -- one side or at least two
  have hsplit : ∀ᶠ n in Uf, (∃ i j, i ≠ j ∧ Outl (c n) (w n) i ∧ Outl (c n) (w n) j) ∨
      (∃ i, Outl (c n) (w n) i ∧ ∀ j, j ≠ i → ¬ Outl (c n) (w n) j) := by
    filter_upwards [hout] with n ⟨i, hi⟩
    by_cases h : ∃ j, j ≠ i ∧ Outl (c n) (w n) j
    · obtain ⟨j, hj, hj'⟩ := h; exact Or.inl ⟨i, j, hj.symm, hi, hj'⟩
    · push Not at h; exact Or.inr ⟨i, hi, h⟩
  rcases Ultrafilter.eventually_or.1 hsplit with h2 | h1
  · -- two sides: Lemma w8b-twosides, then HIGHSPARSE
    have hprog : ∀ᶠ n in Uf, ∃ g ≥ 2, CommonProg (c n).toConfig (tsN (c n) (w n)) g := by
      filter_upwards [h2, hsize, hgood, hQ.1.lift, eventually_r_ge F 10] with n hn ⟨hs, _⟩ hg hl hr
      letI := F.fact n
      exact hTS (F.p n) (F.A n) (F.B n) (F.C n) (c n) (w n) m (F.extremal n) hl hr hm hg (hw0 n) hs hn
    let d : ℕ → ℕ := fun n =>
      if hh : ∃ g ≥ 2, CommonProg (c n).toConfig (tsN (c n) (w n)) g then
        (Classical.choose hh).toNat else 2
    have hd : ∀ᶠ n in Uf, 2 ≤ d n ∧ CommonProg (c n).toConfig (tsN (c n) (w n)) (d n) := by
      filter_upwards [hprog] with n hn
      simp only [d, dif_pos hn]
      obtain ⟨hg, hcp⟩ := Classical.choose_spec hn
      rw [Int.toNat_of_nonneg (by omega)]
      exact ⟨by omega, hcp⟩
    have hN0 : ∀ n, 0 ≤ tsN (c n) (w n) := fun n => by
      have hW : 0 < (c n).W := LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos
      have := hw0 n; unfold tsN; omega
    apply hHS F c hQ.1 ⟨((2 ^ (10 ^ 12) : ℤ) : ℝ), ?_⟩ (fun n => (tsN (c n) (w n)).toNat) d ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hQ.2.1] with n ⟨_, hq⟩
      have h1 : (c n).q ≤ |(c n).q| := le_abs_self _
      have h2 := (Int.cast_le (R := ℝ)).2 (h1.trans hq)
      rw [Int.cast_mul] at h2
      exact h2
    · intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      filter_upwards [hwp (16 * K), eventually_small F c hQ.1 (64 * K + 1) (by omega)] with n h1 ⟨hW, _, _⟩
      have hp : (0 : ℝ) < F.p n := by have := (F.fact n).out.pos; exact_mod_cast this
      have e : ((tsN (c n) (w n)).toNat : ℝ) = (tsN (c n) (w n) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hN0 n)
      rw [e]
      have hWp : 0 < (c n).W := LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos
      have hKN : (K : ℤ) * tsN (c n) (w n) ≤ F.p n := by
        unfold tsN; push_cast at h1 hW
        have hK0 : (0 : ℤ) ≤ K := by positivity
        nlinarith
      have hKN' : (K : ℝ) * (tsN (c n) (w n) : ℝ) ≤ F.p n := by exact_mod_cast hKN
      have hN' : (0 : ℝ) ≤ tsN (c n) (w n) := by exact_mod_cast hN0 n
      rw [div_lt_iff₀ hε] at hK
      have a1 := mul_le_mul_of_nonneg_right hK.le hN'
      have a2 := mul_le_mul_of_nonneg_left hKN' hε.le
      nlinarith
    · intro M
      obtain ⟨K, hK⟩ := exists_nat_gt M
      filter_upwards [hwW K] with n hW
      have hW0 : (0 : ℝ) < (c n).W := by
        have := LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos; exact_mod_cast this
      have e : ((tsN (c n) (w n)).toNat : ℝ) = (tsN (c n) (w n) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (hN0 n)
      rw [e]
      have hW' : (K : ℤ) * (c n).W ≤ tsN (c n) (w n) := by
        unfold tsN; have := hw0 n
        have hWp : 0 < (c n).W := LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos
        linarith
      have hW'' : (K : ℝ) * (c n).W ≤ tsN (c n) (w n) := by exact_mod_cast hW'
      have a1 := mul_le_mul_of_nonneg_right hK.le hW0.le
      linarith
    · filter_upwards [hd] with n hn using hn.1
    · filter_upwards [hd] with n ⟨_, hcp⟩ i v hv
      rw [Int.toNat_of_nonneg (hN0 n)] at hv
      simp only [LiftCfg.defic, mem_filter, mem_image] at hv
      obtain ⟨⟨s, hs, rfl⟩, h0, hle⟩ := hv
      have : (c n).L i - s ∈ (c n).toConfig.H (tsN (c n) (w n)) i := by
        simp only [Config.H, Config.dfc, LiftCfg.toConfig, mem_filter, mem_image]
        exact ⟨⟨s, hs, rfl⟩, hle⟩
      exact ((hcp i _).1 this).2.1
    · intro ε hε
      filter_upwards [hsize, hgood] with n ⟨hsz, _⟩ hg
      have hW0 : (0 : ℝ) < (c n).W := by
        have := LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos; exact_mod_cast this
      have hempty : ∀ i, ((c n).defic i ((tsN (c n) (w n)).toNat / 2 + 1)
          (tsN (c n) (w n)).toNat).card = 0 := by
        intro i
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv
        simp only [LiftCfg.defic, mem_filter, mem_image] at hv
        obtain ⟨⟨s, hs, rfl⟩, h1, h2⟩ := hv
        rw [Int.toNat_of_nonneg (hN0 n)] at h2
        have hmem : (c n).L i - s ∈ (c n).toConfig.H (tsN (c n) (w n)) i := by
          simp only [Config.H, Config.dfc, LiftCfg.toConfig, mem_filter, mem_image]
          exact ⟨⟨s, hs, rfl⟩, h2⟩
        have := H_le_w hm hg (hw0 n) hsz i hmem
        have h1' : ((tsN (c n) (w n)).toNat / 2 + 1 : ℕ) ≤ ((c n).L i - s) := h1
        have e1 : (((tsN (c n) (w n)).toNat / 2 + 1 : ℕ) : ℤ) = tsN (c n) (w n) / 2 + 1 := by
          push_cast; rw [Int.toNat_of_nonneg (hN0 n)]
        rw [e1] at h1'
        have hWp : 0 < (c n).W := LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos
        unfold tsN at h1'
        omega
      simp only [hempty, Finset.sum_const_zero, Nat.cast_zero]
      positivity
  · -- one side: Lemma w8b-oneside
    obtain ⟨n, ⟨i, hi, hnot⟩, ⟨hs, _⟩, hg, hl, -⟩ :=
      (h1.and (hsize.and (hgood.and (hQ.1.lift.and (eventually_r_ge F 10))))).exists
    letI := F.fact n
    set p := F.p n
    set cc := c n
    set ww := w n
    have hww := hw0 n
    have hW : 0 < cc.W := LiftCfg.W_toConfig cc ▸ cc.toConfig.W_pos
    -- the largest outlier
    set O := (cc.S i).filter (fun x => ww < 4 * x - p ∧ ww < cc.L i - x)
    have hOne : O.Nonempty := by
      obtain ⟨x, hx, h1, h2⟩ := hi; exact ⟨x, mem_filter.2 ⟨hx, h1, h2⟩⟩
    set x := O.max' hOne
    have hxO : x ∈ O := max'_mem O hOne
    obtain ⟨hx, hx1, hx2⟩ := mem_filter.1 hxO
    have hmid : Mid p m x := by
      rcases hg.cls i x hx with h | h | h
      · omega
      · omega
      · exact h
    obtain ⟨hm1, hm2⟩ := hmid
    have hLi := abs_le.1 (hg.hL i)
    -- the other two sides
    obtain ⟨Y, Z, hiY, hYZ, hiZ, hYn, hZn⟩ : ∃ Y Z : Fin 3, i ≠ Y ∧ Y ≠ Z ∧ i ≠ Z ∧
        ¬ Outl cc ww Y ∧ ¬ Outl cc ww Z := by
      refine ⟨i + 1, i + 2, by fin_cases i <;> decide, by fin_cases i <;> decide,
        by fin_cases i <;> decide, hnot _ (by fin_cases i <;> decide),
        hnot _ (by fin_cases i <;> decide)⟩
    have core : ∀ V, ¬ Outl cc ww V → ∀ y ∈ cc.S V, 4 * y ≤ p + 4 * ww ∨ cc.L V - ww ≤ y := by
      intro V hV y hy
      simp only [Outl, not_exists, not_and, not_lt] at hV
      by_cases h : 4 * y - p ≤ ww
      · left; omega
      · right; have := hV y hy (by omega); omega
    set a : ℤ := (p : ℤ) / (2 * m) with ha
    have hm2' : (0 : ℤ) < 2 * m := by omega
    have ha1 : 2 * m * a ≤ p := by
      rw [ha]; have := Int.ediv_mul_le (p : ℤ) (ne_of_gt hm2'); linarith
    have ha2 : 8 * ww < a := by
      have : 8 * ww + 1 ≤ a := by
        rw [ha]; apply (Int.le_ediv_iff_mul_le hm2').2
        nlinarith
      omega
    apply oneside (F.extremal n) cc hl hiY hYZ hiZ (w := ww) (a := a) (x := x) hww ha2
      (fun j => by have := hg.hL j; linarith) (by have := hg.hq; linarith)
      (core Y hYn) (core Z hZn) hx ?_ ?_ ?_
    · have : (m : ℤ) * (8 * a) ≤ m * (4 * x - p) := by nlinarith
      have := le_of_mul_le_mul_left this (by omega : (0 : ℤ) < m)
      linarith
    · have : (m : ℤ) * (4 * a) ≤ m * (p - 2 * x) := by nlinarith
      have := le_of_mul_le_mul_left this (by omega : (0 : ℤ) < m)
      linarith
    · intro x' hx' hlt
      by_contra hle
      push Not at hle
      -- `x'` would be a larger outlier
      have hx'O : x' ∈ O := by
        refine mem_filter.2 ⟨hx', by omega, ?_⟩
        -- `L − x' ≥ L − x − w > w`
        have : (m : ℤ) * (2 * (cc.L i - x) - 4 * ww) ≥ 2 * p - m * (5 * ww) := by nlinarith
        nlinarith
      have := le_max' O x' hx'O
      omega

end Out

end BridgePlan.HalfB
