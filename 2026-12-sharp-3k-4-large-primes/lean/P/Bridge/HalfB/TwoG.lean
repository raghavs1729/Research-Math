import P.Bridge.HalfB.TwoF

/-!
# Block `HalfB`: Lemma w8b-twosides, case `q < 0`, (a) common interval tips

w8b-s4.tex, Lemma w8b-twosides (a). If all `H_V = [0, h_V − 1]` and `Y ≠ X` has outliers with
`P_Y = 0`, then `Y` has at least four runs in direction `1` (`PlanHyps.four_runs`); besides the run of
`0` and the run `[L_Y − h_Y + 1, L_Y]`, two runs begin in the interior; the least outlier `y` of `Y`
leaves the holes `y − 1, …, y − (h_X − 1)`, another interior run start `y'` leaves `y' − 1`: `h_X`
slack positions of the pair `(Y, Z)`, so `ε_X ≥ 1` (`eps_pos`). Summed over the sides this contradicts
the budget (`case_a`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity HalfAI

namespace Two

variable {p : ℕ} {c : LiftCfg p} {w : ℤ} {m : ℕ}

/-- **`ε_X ≥ 1`** under common interval tips. -/
theorem TS.eps_pos [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hrr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) (hint : CommonProg c.toConfig (Out.tsN c w) 1)
    {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (hY : ∃ y, IsOut c w Y y)
    (hPY : c.toConfig.P (Out.tsN c w) Y = 0) (hhX : 2 ≤ c.toConfig.h (Out.tsN c w) X) :
    c.toConfig.h (Out.tsN c w) X ≤ c.toConfig.d (Out.tsN c w) X := by
  classical
  set K := c.toConfig with hK
  set N := Out.tsN c w with hN
  have hN0 : 0 ≤ N := by have := hT.w0; have := hT.W1; simp only [hN, Out.tsN]; omega
  have hHint : ∀ V v, v ∈ K.H N V ↔ 0 ≤ v ∧ v ≤ K.h N V - 1 := fun V v => by
    rw [hint V v]; simp
  -- the low window of `Y` is full
  have hlow : ∀ x, 0 ≤ x → x ≤ N - K.m Y → x ∈ c.S Y := by
    intro x h0 h1
    by_contra hx
    have : 0 < (Icc 0 (N - K.m Y) \ K.S Y).card := card_pos.2 ⟨x, mem_sdiff.2 ⟨mem_Icc.2 ⟨h0, h1⟩, hx⟩⟩
    unfold Config.P at hPY; omega
  -- `h_X − 1 ≤ w`
  have hhw : K.h N X - 1 ≤ w := by
    have := (hHint X (K.h N X - 1)).2 ⟨by omega, le_rfl⟩
    exact Out.H_le_w hT.m1 hT.good hT.w0 hT.size X this
  have hD0 := D_nonneg h c hl Y
  have hm : K.m Y = K.D Y - c.q := rfl
  have hmN : K.m Y ≤ N := by
    have h1 : K.D Y ≤ 2 * K.W - 2 - 2 * |K.q| := D_le_W h c hl Y
    have hKW : K.W = c.W := LiftCfg.W_toConfig c
    have hKq : |K.q| = |c.q| := rfl
    have hD0' : 0 ≤ K.D Y := hD0
    have := le_abs_self c.q; have := neg_abs_le c.q; have := hT.good.hq; have := hT.w0
    simp only [hN, Out.tsN]; omega
  -- four runs of `Y`
  have hruns : 4 ≤ ((c.S Y).filter (fun x => x - 1 ∉ c.S Y)).card := by
    obtain ⟨d, hd, hr⟩ := runs_side_le c hl
    have hext := extremal_pair A B C h (j3 Y) (k3 Y) (by fin_cases Y <;> decide)
    rw [side_third] at hext
    have hr4 : 10 ≤ trioR (side A B C (3 - j3 Y - k3 Y)) (side A B C (j3 Y)) (side A B C (k3 Y)) := by
      rw [trioR_pair A B C (j3 Y) (k3 Y) (by fin_cases Y <;> decide)]; exact hrr
    rw [side_third] at hr4
    have h4 := four_runs hext hr4 d hd
    have := hr Y
    unfold zruns at this
    omega
  -- interior run starts
  set St := (c.S Y).filter (fun x => x - 1 ∉ c.S Y) with hSt
  have hLY := c.sub Y (c.L Y) (c.L_mem Y)
  have hStI : St ⊆ {0, c.L Y - K.h N Y + 1} ∪ St.filter (fun x => N - K.m Y < x ∧ x < c.L Y - N) := by
    intro x hx
    obtain ⟨hxS, hx1⟩ := mem_filter.1 hx
    have hxb := c.sub Y x hxS
    by_cases hi : N - K.m Y < x ∧ x < c.L Y - N
    · exact mem_union_right _ (mem_filter.2 ⟨hx, hi⟩)
    · apply mem_union_left
      simp only [mem_insert, mem_singleton]
      rcases not_and_or.1 hi with h1 | h1
      · -- low: only `0`
        left
        by_contra h0
        exact hx1 (hlow (x - 1) (by omega) (by omega))
      · -- high: the deficit `L − x` is in `H_Y = [0, h_Y − 1]`
        right
        have hdx : c.L Y - x ∈ K.H N Y := K.mem_H.2 ⟨K.mem_dfc.2 ⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hxS,
          by show (0 : ℤ) ≤ c.L Y - x; omega, by show c.L Y - x ≤ c.L Y; omega⟩, by omega⟩
        have := ((hHint Y _).1 hdx).2
        by_contra hne
        apply hx1
        have hdx1 : c.L Y - (x - 1) ∈ K.H N Y := (hHint Y _).2 ⟨by omega, by omega⟩
        have := (K.mem_dfc.1 (K.mem_H.1 hdx1).1).1
        simpa [hK, HalfAI.LiftCfg.toConfig, show c.L Y - (c.L Y - (x - 1)) = x - 1 by ring] using this
  have hcount := (card_le_card hStI).trans (card_union_le _ _)
  have hpair := card_le_two (a := (0 : ℤ)) (b := c.L Y - K.h N Y + 1)
  have hInt2 : 2 ≤ (St.filter (fun x => N - K.m Y < x ∧ x < c.L Y - N)).card := by omega
  -- the least outlier `y`
  obtain ⟨y0, hy0⟩ := hY
  set Jo := (c.S Y).filter (fun x => w < 4 * x - p ∧ w < c.L Y - x) with hJo
  have hJne : Jo.Nonempty := ⟨y0, mem_filter.2 ⟨hy0.1, hy0.2.1, hy0.2.2⟩⟩
  set y := Jo.min' hJne with hydef
  have hyJ := min'_mem Jo hJne
  obtain ⟨hyS, hy1, hy2⟩ := mem_filter.1 hyJ
  have hyo : IsOut c w Y y := ⟨hyS, hy1, hy2⟩
  have hint' := hT.out_int h hl hyo
  have hholes : ∀ j, 1 ≤ j → j ≤ w → y - j ∉ c.S Y := by
    intro j hj1 hjw hS
    have := hT.out_down hyo (by omega) hjw
    have := min'_le Jo (y - j) (mem_filter.2 ⟨hS, this.1, this.2⟩)
    omega
  -- another interior run start `y' ≠ y`
  obtain ⟨y', hy'I, hy'ne⟩ : ∃ y' ∈ St.filter (fun x => N - K.m Y < x ∧ x < c.L Y - N), y' ≠ y := by
    by_contra hno
    push Not at hno
    have : St.filter (fun x => N - K.m Y < x ∧ x < c.L Y - N) ⊆ {y} := fun x hx => by
      rw [mem_singleton]; exact hno x hx
    have := card_le_card this; simp at this; omega
  obtain ⟨hy'St, hy'1, hy'2⟩ := mem_filter.1 hy'I
  obtain ⟨hy'S, hy'm⟩ := mem_filter.1 hy'St
  have hy'low : N + 1 - K.m Y ≤ y' - 1 := by
    by_contra hc; push Not at hc
    exact hy'm (hlow (y' - 1) (by have := le_abs_self c.q; have := hT.good.hq; omega) (by omega))
  -- the hole set
  set Hs := ((Icc 1 (K.h N X - 1)).image (fun j => y - j)) ∪ {y' - 1} with hHs
  have hdisj : Disjoint ((Icc 1 (K.h N X - 1)).image (fun j => y - j)) {y' - 1} := by
    rw [disjoint_singleton_right]
    intro hm'
    obtain ⟨j, hj, e⟩ := mem_image.1 hm'
    rw [mem_Icc] at hj
    rcases eq_or_lt_of_le hj.1 with hj1 | hj1
    · apply hy'ne; omega
    · exact hholes (j - 1) (by omega) (by omega) (by rw [show y - (j - 1) = y' by omega]; exact hy'S)
  have hHsc : Hs.card = K.h N X := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ sub_right_injective, Int.card_Icc,
      card_singleton]
    omega
  have hHsD : Hs.image (fun u => K.L Y - u) ⊆ K.Dset N Y Z := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    rcases mem_union.1 hu with hu | hu
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hu
      rw [mem_Icc] at hj
      have hjH : j ∈ K.H N X := (hHint X j).2 ⟨by omega, by omega⟩
      exact Config.slack_pos (K := K) hXY hYZ hXZ hyS hint'.1 hj.1 (K.mem_H.1 hjH).1
        (by linarith [hint'.2]) (hholes j hj.1 (by omega))
    · rw [mem_singleton] at hu; subst hu
      have h1H : (1 : ℤ) ∈ K.H N X := (hHint X 1).2 ⟨by norm_num, by omega⟩
      exact Config.slack_pos (K := K) hXY hYZ hXZ hy'S (by show y' ≤ c.L Y - N - 1; omega) le_rfl
        (K.mem_H.1 h1H).1 hy'low hy'm
  have h5 := card_le_card hHsD
  rw [card_image_of_injective _ sub_right_injective] at h5
  have h6 : (Hs.card : ℤ) ≤ (K.Dset N Y Z).card := by exact_mod_cast h5
  rw [hHsc, K.card_D N hXY hYZ hXZ] at h6
  exact h6

end Two

end BridgePlan.HalfB

namespace BridgePlan.HalfB

open LowDensity HalfAI

namespace Two

variable {p : ℕ} {c : LiftCfg p} {w : ℤ} {m : ℕ}

/-- The general facts at the cut `N` (both signs of `q`). -/
structure Facts (c : LiftCfg p) (N : ℤ) : Prop where
  hn : 0 ≤ N
  hw : c.toConfig.Window N
  D0 : ∀ V, 0 ≤ c.toConfig.D V
  DN : ∀ V, c.toConfig.D V ≤ N
  FN : ∀ V, ∀ s ∈ c.toConfig.FF N V, s ≤ N
  bet0 : ∀ V, 0 ≤ c.toConfig.bet N V
  lam0 : ∀ V, 0 ≤ c.toConfig.lam N V
  eps0 : ∀ V, 0 ≤ c.toConfig.eps N V
  F3 : ∃ V, 3 ≤ (c.toConfig.FF N V).card
  Hw : ∀ V, ∀ v ∈ c.toConfig.H N V, 8 * v ≤ N

theorem TS.facts [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) {i j : Fin 3} (hij : i ≠ j)
    (hi : ∃ y, IsOut c w i y) (hj : ∃ y, IsOut c w j y) : Facts c (Out.tsN c w) := by
  classical
  set K := c.toConfig with hK
  set N := Out.tsN c w with hN
  have hW := hT.W1; have hw0 := hT.w0
  have hKW : K.W = c.W := LiftCfg.W_toConfig c
  have hKq : |K.q| = |c.q| := rfl
  have hqw := hT.good.hq
  have hq1 := le_abs_self c.q; have hq2 := neg_abs_le c.q
  have hD0 : ∀ V, 0 ≤ K.D V := fun V => D_nonneg h c hl V
  have hDW : ∀ V, K.D V ≤ 2 * c.W - 2 - 2 * |c.q| := fun V => by
    have := D_le_W h c hl V
    have e : c.toConfig.W = c.W := LiftCfg.W_toConfig c
    rw [e] at this; exact this
  have hHle := fun V v (hv : v ∈ K.H N V) => Out.H_le_w hT.m1 hT.good hT.w0 hT.size V hv
  have hNdef : N = 8 * w + 16 * c.W + 16 := rfl
  have hQs : 2 * N + 1 ≤ K.Qs := by
    have hQ : K.Qs = c.L 0 + c.L 1 + c.L 2 - p - c.q := rfl
    have hL := fun V => abs_le.1 (hT.good.hL V)
    have hs := hT.size
    have hm : (1 : ℤ) ≤ m := by exact_mod_cast hT.m1
    have : (1000 : ℤ) * (w + c.W + 1) ≤ 1000 * m * (w + c.W + 1) := by nlinarith
    rw [hQ]; linarith [(hL 0).1, (hL 1).1, (hL 2).1]
  have hwin : K.Window N := ⟨fun V => by
    have := hDW V; have e : K.m V = K.D V - c.q := rfl; rw [e]; omega, hQs⟩
  have hFN : ∀ V, ∀ s ∈ K.FF N V, s ≤ N := by
    intro V s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    have := hHle _ a ha; have := hHle _ b hb; omega
  have heps : ∀ V, 0 ≤ K.eps N V := fun V => by
    have := hT.eps_nonneg h hl hij hi hj V; unfold Config.eps; linarith
  obtain ⟨X, -, hX⟩ := Finset.exists_max_image Finset.univ (fun i => (c.S i).card) Finset.univ_nonempty
  refine ⟨by omega, hwin, hD0, fun V => by have := hDW V; show K.D V ≤ N; omega, hFN,
    fun V => ?_, fun V => Config.lam_nonneg (by omega) V (hFN V), heps, ⟨X, ?_⟩, fun V v hv => ?_⟩
  · have := e_nonneg h c hl V
    unfold Config.bet; linarith [heps (j3 V), heps (k3 V)]
  · exact F_card_ge_D h hr c hl X (hX _ (mem_univ _)) (hX _ (mem_univ _)) (by have := hDW X; show K.D X ≤ N; omega)
  · have := hHle V v hv; omega

/-- All counts are at least `2` for `q < 0`. -/
theorem Facts.h_two {N : ℤ} (hF : Facts c N) (hq : c.q < 0) (V : Fin 3) : 2 ≤ c.toConfig.h N V := by
  classical
  set K := c.toConfig
  obtain ⟨-, -, -, -, -, hoD⟩ := K.qneg_facts hF.hw hF.hn hq hF.D0 hF.bet0 hF.lam0
  have h1 := fun V => Config.one_le_h (K := K) hF.hn V
  have hb : ∀ V, 0 ≤ K.bet N V := hF.bet0; have th0 := fun V => th_nonneg (K := K) hF.hn V
  have hq' : K.q < 0 := hq
  have hPt : 0 ≤ K.Ptot N := by
    unfold Config.Ptot Config.P; positivity
  by_contra hc; push Not at hc
  have hV1 : K.h N V = 1 := by linarith [h1 V]
  obtain ⟨X0, hX0⟩ := hF.F3
  have hcard := card_add_le (s := K.H N (j3 X0)) (t := K.H N (k3 X0))
  have hcard' : 3 ≤ (K.H N (j3 X0)).card * (K.H N (k3 X0)).card := le_trans hX0 hcard
  have e1 : ((K.H N (j3 X0)).card : ℤ) = K.h N (j3 X0) := rfl
  have e2 : ((K.H N (k3 X0)).card : ℤ) = K.h N (k3 X0) := rfl
  have hprod : 3 ≤ K.h N (j3 X0) * K.h N (k3 X0) := by rw [← e1, ← e2]; exact_mod_cast hcard'
  have oV := hoD V; have := hb V; have := th0 V
  have oj := hoD (j3 V); have := hb (j3 V); have := th0 (j3 V)
  have ok := hoD (k3 V); have := hb (k3 V); have := th0 (k3 V)
  simp only [Config.j3_k3, Config.k3_j3, Config.j3_k3', Config.k3_k3] at oj ok
  have hj := h1 (j3 V); have hk := h1 (k3 V)
  have : X0 = V ∨ X0 = j3 V ∨ X0 = k3 V := by fin_cases V <;> fin_cases X0 <;> simp [j3, k3]
  rcases this with rfl | rfl | rfl
  · rw [hV1] at oV; nlinarith
  · simp only [Config.j3_k3, Config.k3_j3] at hprod; rw [hV1] at hprod oV oj ok; linarith
  · simp only [Config.j3_k3', Config.k3_k3] at hprod; rw [hV1] at hprod oV oj ok; linarith

/-- The counting core of case (a), for an abstract configuration. -/
theorem _root_.BridgePlan.HalfB.Config.case_a_core {K : Config p} {N : ℤ} (hw : K.Window N) (hn : 0 ≤ N)
    (hq : K.q < 0) (hD0 : ∀ V, 0 ≤ K.D V) (hbet : ∀ V, 0 ≤ K.bet N V) (hlam : ∀ V, 0 ≤ K.lam N V)
    (heps : ∀ V, 0 ≤ K.eps N V) (he : ∀ V, 0 ≤ K.e V) (O : Fin 3 → Prop) {i j : Fin 3} (hij : i ≠ j)
    (hi : O i) (hj : O j)
    (hpos : ∀ X Y, X ≠ Y → O Y → K.P N Y = 0 → 1 ≤ K.eps N X) : False := by
  classical
  obtain ⟨hq12, hP1, hq2P, -, hB, -⟩ := K.qneg_facts hw hn hq hD0 hbet hlam
  have th0 := fun V => BridgePlan.HalfB.th_nonneg (K := K) hn V
  have hP0 : ∀ V, 0 ≤ K.P N V := fun V => by unfold Config.P; positivity
  have betdef : ∀ V, K.bet N V = K.e V + K.eps N (j3 V) + K.eps N (k3 V) := fun V => rfl
  have hPt : K.Ptot N = K.P N 0 + K.P N 1 + K.P N 2 := rfl
  have := hP0 0; have := hP0 1; have := hP0 2
  rcases (show K.Ptot N = 0 ∨ K.Ptot N = 1 by omega) with hP | hP
  · have hPV : ∀ V, K.P N V = 0 := fun V => by
      fin_cases V <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega
    have hall : ∀ X, 1 ≤ K.eps N X := by
      intro X
      by_cases hXi : X = i
      · rw [hXi]; exact hpos i j hij hj (hPV j)
      · exact hpos X i hXi hi (hPV i)
    have := th0 0; have := th0 1; have := th0 2; have := hlam 0; have := hlam 1; have := hlam 2
    have := he 0; have := he 1; have := he 2
    have := hall 0; have := hall 1; have := hall 2
    rw [betdef 0, betdef 1, betdef 2] at hB
    simp only [j3, k3, Fin.isValue, Fin.reduceAdd] at hB
    omega
  · have hq1 : K.q = -1 := by
      rcases hq12 with h' | h'
      · exact h'
      · exact absurd (hq2P h') (by omega)
    have h0 : ∀ V, K.bet N V = 0 := by
      have := th0 0; have := th0 1; have := th0 2; have := hlam 0; have := hlam 1; have := hlam 2
      have := hbet 0; have := hbet 1; have := hbet 2
      intro V; fin_cases V <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega
    have heps0 : ∀ V, K.eps N V = 0 := by
      intro V
      have h1 := h0 (j3 V); rw [betdef] at h1
      have := he (j3 V); have := heps (j3 (j3 V)); have := heps (k3 (j3 V)); have := heps V
      fin_cases V <;> simp [j3, k3] at * <;> omega
    obtain ⟨U, hU⟩ : ∃ U, K.P N U = 1 := by
      by_contra hno; push_neg at hno
      have := hno 0; have := hno 1; have := hno 2; omega
    have hPo : ∀ V, V ≠ U → K.P N V = 0 := by
      intro V hV
      have hP' : K.P N 0 + K.P N 1 + K.P N 2 = 1 := by rw [← hPt]; exact hP
      fin_cases U <;> fin_cases V <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ne_eq, not_true_eq_false] at hU hV ⊢ <;> first | exact absurd rfl hV | omega
    obtain ⟨Y, hYU, hY⟩ : ∃ Y, Y ≠ U ∧ O Y := by
      by_cases hiU : i = U
      · exact ⟨j, fun e => hij (hiU.trans e.symm), hj⟩
      · exact ⟨i, hiU, hi⟩
    obtain ⟨X, hX1, -⟩ := Config.third3 Y U
    have := hpos X Y hX1 hY (hPo Y hYU)
    rw [heps0 X] at this; omega

/-- **Lemma w8b-twosides (a)**: common interval tips are impossible. -/
theorem TS.case_a [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) (hq : c.q < 0)
    {i j : Fin 3} (hij : i ≠ j) (hi : ∃ y, IsOut c w i y) (hj : ∃ y, IsOut c w j y)
    (hint : CommonProg c.toConfig (Out.tsN c w) 1) : False := by
  have hF := hT.facts h hr hl hij hi hj
  refine Config.case_a_core hF.hw hF.hn hq hF.D0 hF.bet0 hF.lam0 hF.eps0 (fun V => e_nonneg h c hl V)
    (fun Y => ∃ y, IsOut c w Y y) hij hi hj ?_
  intro X Y hXY hY hPY
  obtain ⟨Z, hZ1, hZ2⟩ := Config.third3 X Y
  have := hT.eps_pos h hr hl hint hXY (Ne.symm hZ2) (Ne.symm hZ1) hY hPY (hF.h_two hq X)
  unfold Config.eps; linarith

end Two

end BridgePlan.HalfB
