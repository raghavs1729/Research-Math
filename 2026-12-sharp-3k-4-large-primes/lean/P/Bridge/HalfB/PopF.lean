import P.Bridge.HalfB.PopE

/-!
# Block `HalfB`: Lemma w8b-populated at one index

Steps (1)–(5) assembled at one index (`populated_fin`): if the two sides other than `X` have at most `ζ`
high deficits through `64W`, with `ζ` tiny against `W` and `W` tiny against `p`, and the sides are close
to `[0, 1/4]`, we reach a contradiction. `κ` stands for the constant `2^(10^12)` of `|q| ≤ κ max E`
(kept abstract), `J` for the number of doublings of step (2) (`2^J ≥ 2(κ + 2)`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

namespace Config

variable {p : ℕ} {K : Config p}

/-- `h_X ≤ 1 + |H_X ∩ [1, G]| + a_V` once `D_V + b ≤ G`. -/
theorem h_le_Hw {n G : ℤ} (hn : 0 ≤ n) {X V : Fin 3} (hXV : X ≠ V) (hG : K.D V + K.bq ≤ G) :
    K.h n X ≤ 1 + (K.Hw n G X).card + K.aH n V := by
  classical
  have hc := K.hole_count hn hXV
  have hcov : K.H n X ⊆ {0} ∪ K.Hw n G X ∪ (K.H n X).filter (fun v => K.D V + K.bq < v) := by
    intro v hv
    have hv0 := H_nonneg hv
    rcases eq_or_lt_of_le hv0 with h | h
    · simp [← h]
    · by_cases hvG : v ≤ G
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hv, by omega, hvG⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hv, by omega⟩)
  have := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  simp only [card_singleton] at this
  unfold h
  have : ((K.H n X).card : ℤ) ≤ 1 + (K.Hw n G X).card +
      ((K.H n X).filter (fun v => K.D V + K.bq < v)).card := by exact_mod_cast this
  linarith

theorem H_mono {n n' : ℤ} (hnn : n ≤ n') (i : Fin 3) : K.H n i ⊆ K.H n' i := by
  intro v hv; rw [K.mem_H] at hv ⊢; exact ⟨hv.1, by linarith [hv.2]⟩

theorem h_mono {n n' : ℤ} (hnn : n ≤ n') (i : Fin 3) : K.h n i ≤ K.h n' i := by
  unfold h; exact_mod_cast card_le_card (H_mono hnn i)

theorem maxE_ge (i : Fin 3) : K.E i ≤ K.maxE := by
  unfold maxE
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem maxE_le {B : ℤ} (h0 : K.E 0 ≤ B) (h1 : K.E 1 ≤ B) (h2 : K.E 2 ≤ B) : K.maxE ≤ B :=
  max_le h0 (max_le h1 h2)

end Config

theorem LiftCfg.E_toConfig {p : ℕ} (c : HalfAI.LiftCfg p) (i : Fin 3) : c.toConfig.E i = c.E i := by
  simp only [Config.E, Config.x, Config.r, HalfAI.LiftCfg.E, HalfAI.LiftCfg.r, HalfAI.LiftCfg.sz,
    HalfAI.LiftCfg.toConfig]; ring

theorem LiftCfg.maxE_toConfig {p : ℕ} (c : HalfAI.LiftCfg p) : c.toConfig.maxE = c.maxE := by
  simp only [Config.maxE, HalfAI.LiftCfg.maxE, LiftCfg.E_toConfig]

variable {p : ℕ} [Fact p.Prime]


/-- Step (4)'s contradiction at one index. -/
theorem pop_step4 {K : Config p} {N W A ζ : ℤ} {X V O : Fin 3} (hXV : X ≠ V) (hVO : V ≠ O) (hXO : X ≠ O)
    (hW1 : 1 ≤ W) (hA0 : 0 < A) (hζ0 : 0 ≤ ζ) (hWp : 1000000 * W ≤ p) (hN : N = 32 * W)
    (hmV : -3 * W ≤ K.m V) (hbig : K.d N X < (K.Hw N (4 * W) X).card)
    (hHc : W ≤ 2 * A * ((K.Hw N (4 * W) X).card : ℤ)) (hd : K.d N X ≤ 3 * ζ) (hAz : A * (3 * ζ) ≤ W)
    (hquar : 10000 * A * (((K.S V \ Icc 0 ((p : ℤ) / 4)).card : ℕ) : ℤ) ≤ p)
    {y : ℤ} (hy : y ∈ K.S V) (hy3 : 3 * (p : ℤ) < 10 * y) (hyL : y < K.L V - N) : False := by
  set G := 4 * W with hG
  set Hc : ℤ := ((K.Hw N G X).card : ℤ) with hHcdef
  have hp0 : (0 : ℤ) ≤ p := by positivity
  set Q : ℤ := (p : ℤ) / (250 * W) with hQ
  have h250 : 0 < 250 * W := by positivity
  have hQ1 : Q * (250 * W) ≤ p := Int.ediv_mul_le _ h250.ne'
  have hQ2 : (p : ℤ) < (Q + 1) * (250 * W) := by
    have e1 := Int.emod_lt_of_pos (p : ℤ) h250
    have e2 := Int.emod_add_mul_ediv (p : ℤ) (250 * W)
    linarith
  have hQ3 : 4000 ≤ Q := by
    have : (4000 : ℤ) * (250 * W) ≤ p := by linarith
    by_contra hc; push Not at hc
    have : (Q + 1) * (250 * W) ≤ 4000 * (250 * W) := mul_le_mul_of_nonneg_right (by omega) h250.le
    linarith
  set M' : ℕ := (Q - 2).toNat with hM'
  have hM'' : (M' : ℤ) = Q - 2 := Int.toNat_of_nonneg (by omega)
  have hQW : Q ≤ W * Q := le_mul_of_one_le_left (by omega) hW1
  have hwin : (2 * G + 1) * (M' : ℤ) ≤ 9 * (W * Q) := by
    rw [hM'', hG]; nlinarith
  have hS := K.step4 hXV hVO hXO (by omega) hy (by linarith) M'
    (fun v hv h1 h2 => K.step_of_big hXV hVO hXO hbig hv (by linarith) (by linarith)) (by linarith)
    (by linarith)
  have e2 : 2 * A * ((M' : ℤ) * Hc) ≥ (M' : ℤ) * W := by
    have := mul_le_mul_of_nonneg_left hHc (show (0 : ℤ) ≤ M' by positivity)
    linarith
  have e3 : A * ((M' : ℤ) * Hc) ≤ A * ((((K.S V \ Icc 0 ((p : ℤ) / 4)).card : ℕ) : ℤ) + 3 * ζ) :=
    mul_le_mul_of_nonneg_left (by linarith) hA0.le
  have e4 : (M' : ℤ) * W = W * Q - 2 * W := by rw [hM'']; ring
  linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma w8b-populated**, at one index (contrapositive form). -/
theorem populated_fin [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) (κ J : ℕ)
    (hκ : |c.q| ≤ κ * c.maxE) (hJ : 2 * (κ + 2) ≤ 2 ^ J) (X : Fin 3) (ζ : ℤ) (hζ0 : 0 ≤ ζ)
    (hYs : c.toConfig.h (64 * c.W) (j3 X) ≤ ζ) (hZs : c.toConfig.h (64 * c.W) (k3 X) ≤ ζ)
    (hζW : 10000 * (κ + 2) * 4 ^ J * (ζ + 1) ≤ c.W)
    (hpW : 1000000 * (κ + 2) * c.W ≤ p) (hL : ∀ i, 1000 * |2 * c.L i - p| ≤ p)
    (hquar : ∀ i, 10000 * (κ + 2) * (((c.S i \ Icc 0 ((p : ℤ) / 4)).card : ℕ) : ℤ) ≤ p)
    (hquar2 : ∀ i, 10 * (((Icc 0 ((p : ℤ) / 4) \ c.S i).card : ℕ) : ℤ) ≤ p) : False := by
  classical
  set K := c.toConfig with hK
  set W := c.W with hWdef
  have hKW : K.W = W := LiftCfg.W_toConfig c
  have hW1 : 1 ≤ W := by have := K.W_pos; rw [hKW] at this; omega
  have hκ0 : (0 : ℤ) ≤ κ := by positivity
  have hJ0 : (1 : ℤ) ≤ 4 ^ J := one_le_pow₀ (by norm_num)
  have hp0 : (0 : ℤ) ≤ p := by positivity
  -- basic bounds
  have hqK : K.q = c.q := rfl
  have hEW : ∀ i, |K.E i| ≤ W - 1 - |c.q| := fun i => by have := K.E_abs_le_W i; rw [hKW] at this; exact this
  have hDW : ∀ i, K.D i ≤ 2 * W - 2 - 2 * |c.q| := fun i => by
    have := D_le_W h c hl i; rw [hKW] at this; exact this
  have hD0 : ∀ i, 0 ≤ K.D i := fun i => D_nonneg h c hl i
  have he0 : ∀ i, 0 ≤ K.e i := fun i => e_nonneg h c hl i
  have hqa := abs_nonneg c.q
  have hqW : |c.q| ≤ W - 1 := by have := hEW 0; have := abs_nonneg (K.E 0); linarith
  have hq1 := le_abs_self c.q; have hq2 := neg_abs_le c.q
  have hm : ∀ i, K.m i = K.D i - c.q := fun i => rfl
  have hLlin : ∀ i, 1000 * (2 * c.L i - p) ≤ p ∧ -(p : ℤ) ≤ 1000 * (2 * c.L i - p) := fun i => by
    have := le_abs_self (2 * c.L i - p); have := neg_abs_le (2 * c.L i - p)
    constructor <;> linarith [hL i]
  have hQs : K.Qs = c.L 0 + c.L 1 + c.L 2 - p - c.q := rfl
  have hWp : 1000000 * W ≤ p := by nlinarith
  set N := 32 * W with hN
  set M := 64 * W with hM
  have hMN : M = 2 * N := by rw [hM, hN]; ring
  have hwinN : K.Window N := ⟨fun i => by rw [hm]; linarith [hDW i], by
    rw [hQs]; linarith [(hLlin 0).2, (hLlin 1).2, (hLlin 2).2]⟩
  have hwinM : K.Window M := ⟨fun i => by rw [hm]; linarith [hDW i], by
    rw [hQs]; linarith [(hLlin 0).2, (hLlin 1).2, (hLlin 2).2]⟩
  have hS1M : K.S1 M X ζ := ⟨hwinM, by omega, fun V => by linarith [hDW V], hD0, he0, hYs, hZs⟩
  have hS1N : K.S1 N X ζ := ⟨hwinN, by omega, fun V => by linarith [hDW V], hD0, he0,
    le_trans (K.h_mono (by omega) _) hYs, le_trans (K.h_mono (by omega) _) hZs⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hS1N.bounds
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12⟩ := hS1M.bounds
  have nn := fun V => K.aH_nonneg N V; have mm := fun V => K.aH_nonneg M V
  have sn := fun V => K.sig_nonneg V; have bn := K.bq_nonneg
  have dN := fun V => Config.d_nonneg (K := K) N V; have dM := fun V => Config.d_nonneg (K := K) M V
  have := nn X; have := nn (j3 X); have := nn (k3 X); have := mm X; have := mm (j3 X); have := mm (k3 X)
  have := sn X; have := sn (j3 X); have := sn (k3 X)
  have := dN X; have := dN (j3 X); have := dN (k3 X); have := dM X; have := dM (j3 X); have := dM (k3 X)
  -- `h_X(N) ≥ W/(κ+2) − 2ζ`
  have hmaxE : K.maxE ≤ K.h N X + 2 * ζ := by
    have hX0 : 0 ≤ K.h N X := by unfold Config.h; positivity
    have : ∀ i, K.E i ≤ K.h N X + 2 * ζ := by
      intro i
      have : i = X ∨ i = j3 X ∨ i = k3 X := by fin_cases X <;> fin_cases i <;> simp [j3, k3]
      rcases this with rfl | rfl | rfl <;> linarith
    exact Config.maxE_le (this 0) (this 1) (this 2)
  have hmaxE' : c.maxE = K.maxE := (LiftCfg.maxE_toConfig c).symm
  have hEgeq : ∀ i, -K.maxE ≤ K.E i := fun i => by
    have := K.D_eq_E i
    have a := K.maxE_ge (j3 i); have b := K.maxE_ge (k3 i)
    have : K.E i ≤ K.maxE := K.maxE_ge i
    have hj : K.E (j3 i) + K.E (k3 i) ≥ 3 := by linarith [hD0 i, he0 i]
    -- the sum over the other two is at least `3`; any `E` is then `≥ 3 − maxE`
    have : i = j3 (k3 i) := by fin_cases i <;> rfl
    have := K.D_eq_E (j3 i)
    have := K.D_eq_E (k3 i)
    simp only [Config.j3_k3, Config.k3_j3, Config.j3_k3', Config.k3_k3] at *
    linarith [hD0 (j3 i), he0 (j3 i), hD0 (k3 i), he0 (k3 i)]
  have hmaxE1 : 1 ≤ K.maxE := by
    have := K.D_eq_E X; have := K.maxE_ge (j3 X); have := K.maxE_ge (k3 X)
    linarith [hD0 X, he0 X]
  have hWE : W ≤ (κ + 2) * K.maxE := by
    have hW' : K.W = 1 + |K.q| + max |K.E 0| (max |K.E 1| |K.E 2|) := rfl
    have habs : ∀ i, |K.E i| ≤ K.maxE := fun i => abs_le.2 ⟨hEgeq i, K.maxE_ge i⟩
    have : max |K.E 0| (max |K.E 1| |K.E 2|) ≤ K.maxE := max_le (habs 0) (max_le (habs 1) (habs 2))
    rw [hKW] at hW'
    rw [hmaxE'] at hκ
    have : (κ : ℤ) * K.maxE + K.maxE + 1 ≤ (κ + 2) * K.maxE := by nlinarith
    rw [hqK] at hW'
    linarith
  have hhX : W ≤ (κ + 2) * (K.h N X + 2 * ζ) :=
    le_trans hWE (mul_le_mul_of_nonneg_left hmaxE (by positivity))
  -- `h_X(N)` is large
  have hbig : 10000 * 4 ^ J * (ζ + 1) ≤ K.h N X + 2 * ζ := by
    by_contra hc; push Not at hc
    have : (κ + 2 : ℤ) * (K.h N X + 2 * ζ) < (κ + 2) * (10000 * 4 ^ J * (ζ + 1)) :=
      mul_lt_mul_of_pos_left hc (by positivity)
    linarith
  have hζ4 : ζ + 1 ≤ 4 ^ J * (ζ + 1) := le_mul_of_one_le_left (by linarith) hJ0
  -- **step (2)**: `|q|` is small
  have hqs : |c.q| ≤ 50 * 4 ^ J * (ζ + 1) := by
    have h4z : 0 ≤ 4 ^ J * ζ := by positivity
    rcases le_or_gt 0 c.q with hq0 | hq0
    · have hJq : K.q ≤ 2 ^ J * min K.q (K.D (j3 X)) := by
        rcases le_total K.q (K.D (j3 X)) with hle | hle
        · rw [min_eq_left hle]
          have : (1 : ℤ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
          rw [hqK]; exact le_mul_of_one_le_left hq0 this
        · rw [min_eq_right hle]
          have hJ' : (2 * (κ + 2) : ℤ) ≤ 2 ^ J := by exact_mod_cast hJ
          have hD1 : K.h N X - 1 - 3 * ζ ≤ K.D (j3 X) := n2
          have hq3 : K.q ≤ W := by rw [hqK]; linarith
          have hpos : 0 ≤ K.h N X - 1 - 3 * ζ := by linarith
          have h1 : (2 * (κ + 2) : ℤ) * (K.h N X - 1 - 3 * ζ) ≤ 2 ^ J * K.D (j3 X) :=
            mul_le_mul hJ' hD1 hpos (by positivity)
          have h2 : 0 ≤ (κ + 2 : ℤ) * (K.h N X - 2 - 8 * ζ) := mul_nonneg (by positivity) (by linarith)
          linarith
      have := hS1N.q_small hq0 J hJq
      rw [abs_of_nonneg hq0]; rw [hqK] at this; linarith
    · have : -1 - c.q ≤ K.bq := le_max_left _ _
      have := nn (j3 X); have := nn (k3 X); have := sn X; have := dN X
      rw [abs_of_neg hq0]; linarith
  -- **step (3)**: deficits of `Y, Z` through `N` are at most `21ζ`
  have hXY : X ≠ j3 X := by fin_cases X <;> decide
  have hXZ : X ≠ k3 X := by fin_cases X <;> decide
  have hYZ : j3 X ≠ k3 X := by fin_cases X <;> decide
  have hhXM : K.h N X ≤ K.h M X := K.h_mono (by omega) X
  have hhM2 : 2 * K.h M X ≤ M := by
    have := K.h_le_D (by omega : (0:ℤ) ≤ M) hXY (hD0 _)
    linarith [hDW (j3 X)]
  have def3 : ∀ V, V = j3 X ∨ V = k3 X → ∀ v ∈ K.H M V, 2 * v ≤ M → v ≤ 21 * ζ := by
    intro V hV v hv hvM
    rcases hV with rfl | rfl
    · exact K.deficit_small hXY hXZ hYZ m5 (by linarith) (by linarith) m12 (by linarith) hhM2 hv hvM
    · exact K.deficit_small hXZ hXY hYZ.symm m3 (by linarith) (by linarith) m12 (by linarith) hhM2 hv hvM
  -- constants
  set A : ℤ := κ + 2 with hA
  have hA0 : 0 < A := by positivity
  have hAz : A * (ζ + 1) * 10000 ≤ W := by
    have := mul_le_mul_of_nonneg_left hζ4 hA0.le
    nlinarith
  have hAhX : 2 * A * (K.h N X - 1 - 3 * ζ) ≥ W := by
    have : A * (K.h N X - 1 - 3 * ζ) = A * (K.h N X + 2 * ζ) - A * (5 * ζ + 1) := by ring
    have h5 : A * (5 * ζ + 1) ≤ 5 * (A * (ζ + 1)) := by nlinarith
    nlinarith
  -- **step (4)**: no point of `Y` or `Z` in `(0.3p, L − N)`
  have step4' : ∀ V O : Fin 3, X ≠ V → V ≠ O → X ≠ O → ∀ y ∈ c.S V, 10 * y ≤ 3 * p ∨ c.L V - N ≤ y := by
    intro V O hXV hVO hXO y hy
    by_contra hcon
    push Not at hcon
    obtain ⟨hy3, hyL⟩ := hcon
    have hDV : K.D V + K.bq ≤ 4 * W := by linarith [hDW V]
    have hHw := K.h_le_Hw (n := N) (G := 4 * W) (by omega) hXV hDV
    have haV : K.aH N V ≤ 3 * ζ := by
      have : V = j3 X ∨ V = k3 X := by
        fin_cases X <;> fin_cases V <;> simp_all [j3, k3]
      rcases this with rfl | rfl <;> linarith
    have hHc : W ≤ 2 * A * ((K.Hw N (4 * W) X).card : ℤ) := by
      have : 2 * A * (K.h N X - 1 - 3 * ζ) ≤ 2 * A * ((K.Hw N (4 * W) X).card : ℤ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      linarith
    have hAz3 : A * (3 * ζ) ≤ W := by nlinarith
    have hbig' : K.d N X < (K.Hw N (4 * W) X).card := by
      by_contra hc; push Not at hc
      have : 2 * A * ((K.Hw N (4 * W) X).card : ℤ) ≤ 2 * A * (3 * ζ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    exact pop_step4 hXV hVO hXO hW1 hA0 hζ0 hWp hN (by rw [hm V]; linarith [hD0 V])
      hbig' hHc (by linarith) hAz3 (by have := hquar V; rw [hA]; exact this) hy (by linarith) hyL
  -- **step (5)**: a contact on `(Y, Z)` gives a contradiction
  have hcore : ∀ V, V = j3 X ∨ V = k3 X → ∀ s ∈ c.S V, ¬ HiW c (21 * ζ) V s → 10 * s ≤ 3 * p := by
    intro V hV s hs hns
    obtain ⟨O, hO1, hO2⟩ : ∃ O, O ≠ X ∧ O ≠ V := Config.third3 X V
    have hXV : X ≠ V := by rcases hV with rfl | rfl <;> assumption
    rcases step4' V O hXV hO2.symm hO1.symm s hs with h1 | h1
    · exact h1
    · exfalso; apply hns
      have hsb := c.sub V s hs
      have hmem : c.L V - s ∈ K.H M V := by
        rw [K.mem_H, K.mem_dfc]
        refine ⟨⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hs,
          by show (0 : ℤ) ≤ c.L V - s; linarith, by show c.L V - s ≤ c.L V; linarith⟩,
          by show c.L V - s ≤ M; linarith⟩
      have := def3 V hV _ hmem (by linarith)
      unfold HiW; linarith
  have hL100 : ∀ i, 100 * |2 * c.L i - p| ≤ p := fun i => by
    have := hL i; have := abs_nonneg (2 * c.L i - p); linarith
  -- a nonzero core point of `Y`
  obtain ⟨s0, hs0, hs01, hs02⟩ : ∃ s ∈ c.S (j3 X), 1 ≤ s ∧ s ≤ (p : ℤ) / 4 := by
    by_contra hno
    push Not at hno
    have hsub : Icc 1 ((p : ℤ) / 4) ⊆ Icc 0 ((p : ℤ) / 4) \ c.S (j3 X) := by
      intro s hs
      rw [mem_Icc] at hs
      exact mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, hs.2⟩, fun h' => by have := hno s h' hs.1; omega⟩
    have hcI := card_le_card hsub
    rw [Int.card_Icc] at hcI
    have hq2' := hquar2 (j3 X)
    have h4 := Int.ediv_mul_le (p : ℤ) (show (4 : ℤ) ≠ 0 by norm_num)
    have h4' := Int.emod_add_mul_ediv (p : ℤ) 4
    have h4'' := Int.emod_lt_of_pos (p : ℤ) (show (0 : ℤ) < 4 by norm_num)
    have h4''' := Int.emod_nonneg (p : ℤ) (show (4 : ℤ) ≠ 0 by norm_num)
    have e1 : ((((p : ℤ) / 4 + 1 - 1).toNat : ℕ) : ℤ) = (p : ℤ) / 4 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have e2 : (((p : ℤ) / 4 + 1 - 1).toNat : ℤ) ≤ ((Icc 0 ((p : ℤ) / 4) \ c.S (j3 X)).card : ℤ) := by
      exact_mod_cast hcI
    linarith
  have hs0c : ¬ HiW c (21 * ζ) (j3 X) s0 := by
    unfold HiW
    have := (hLlin (j3 X)).2
    have h4 := Int.ediv_mul_le (p : ℤ) (show (4 : ℤ) ≠ 0 by norm_num)
    linarith
  have hcon := contact_w h (by omega) c hl (w := 21 * ζ) (j3 X) (k3 X) hYZ
    ⟨by linarith, by linarith, hL100 _, hL100 _, hcore _ (Or.inl rfl), hcore _ (Or.inr rfl)⟩
    hs0 (by omega) hs0c
  exact step5 c hS1N hcon (hcore _ (Or.inl rfl)) (hcore _ (Or.inr rfl)) hL100 (by linarith)
    (fun i => by rw [abs_le]; constructor <;> linarith [hm i, hD0 i, hDW i]) (by linarith)
    (by linarith) (by linarith)

end BridgePlan.HalfB
