import P.Bridge.HalfA.Gap

/-!
# HIGHSPARSE, weak cut (HIGHSPARSE l.11, 32–36: "Making the cut exact"), finite form

Cut `N`, all deficits through `N` multiples of `d ≥ 2`, tail `T` = number of deficits in `(N/2, N]` over
the three sides, `q ≤ C · max E`, `N ≥ 12W + 2`. If `T = 0` the cut is exact; otherwise, when
`W ≥ 60(C+1)(T+1)`, the truncated high sums force every deficit through `N/2` to be `≤ 3W`, so
`⌊N/2⌋` is an exact cut. Either way `highsparse_exact` applies.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

def tr (c : LiftCfg p) (N : ℤ) (j : Fin 3) : Finset ℤ := c.defic j 0 (N / 2)
def Ft (c : LiftCfg p) (N : ℤ) (i : Fin 3) : Finset ℤ := c.tr N (i + 1) + c.tr N (i + 2)
def tail (c : LiftCfg p) (N : ℤ) (j : Fin 3) : ℤ := (c.defic j (N / 2 + 1) N).card
def tht (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := (c.Ft N i).card - c.hc N (i + 1) - c.hc N (i + 2) + 1
def wst (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := (c.D i + c.aa) / 2 + 1 + c.Pp N i - (c.Ft N i).card

theorem tr_card (hN : c.Cut N) (j : Fin 3) : ((c.tr N j).card : ℤ) + c.tail N j = c.hc N j := by
  classical
  have e := card_filter_add_card_filter_not (s := c.defic j 0 N) (· ≤ N / 2)
  have e1 : (c.defic j 0 N).filter (· ≤ N / 2) = c.tr N j := by
    ext v; simp only [tr, defic, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩; have := hN.N_nonneg; exact ⟨⟨h1, h2, by omega⟩, h4⟩
  have e2 : (c.defic j 0 N).filter (fun v => ¬ v ≤ N / 2) = c.defic j (N / 2 + 1) N := by
    ext v; simp only [defic, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩; have := hN.N_nonneg; exact ⟨⟨h1, by omega, h3⟩, by omega⟩
  rw [e1, e2] at e
  unfold tail hc; omega

theorem th_ws_eq (i : Fin 3) : c.th N i + c.ws N i = c.tht N i + c.wst N i := by
  unfold th ws tht wst; ring

theorem tht_ge (hN : c.Cut N) (i : Fin 3) : -(c.tail N (i + 1) + c.tail N (i + 2)) ≤ c.tht N i := by
  have z1 : (0 : ℤ) ∈ c.tr N (i + 1) := by
    simp only [tr, defic, mem_filter, mem_image]
    exact ⟨⟨_, c.L_mem _, by ring⟩, le_refl _, by have := hN.N_nonneg; omega⟩
  have z2 : (0 : ℤ) ∈ c.tr N (i + 2) := by
    simp only [tr, defic, mem_filter, mem_image]
    exact ⟨⟨_, c.L_mem _, by ring⟩, le_refl _, by have := hN.N_nonneg; omega⟩
  have h1 := cauchy_davenport_add_of_linearOrder_isCancelAdd ⟨0, z1⟩ ⟨0, z2⟩
  have h2 : 1 ≤ (c.tr N (i + 1)).card := card_pos.2 ⟨0, z1⟩
  have t1 := tr_card hN (i + 1); have t2 := tr_card hN (i + 2)
  unfold tht Ft; omega

/-- A truncated deficit above `D*` on side `i+1` costs a low hole of side `i` per truncated deficit
of side `i+2`. -/
theorem holes_ge_tr (hN : c.Cut N) (i : Fin 3) {v : ℤ} (hv : v ∈ c.tr N (i + 1))
    (hvD : c.D i + c.aa < v) : ((c.tr N (i + 2)).card : ℤ) ≤ c.Pp N i := by
  classical
  have hmq := m_add_qp (c := c) i
  have hD := c.D_eq i
  have hmi : c.m i = c.q' - c.L i := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  have hN0 := hN.N_nonneg
  simp only [tr, defic, mem_filter, mem_image] at hv
  obtain ⟨⟨y, hy, rfl⟩, hv0, hv1⟩ := hv
  have := card_le_card_of_injOn (s := c.tr N (i + 2))
    (t := (Icc c.qp (N - c.m i)).filter (· ∉ c.S i)) (fun t => c.L (i + 1) - y + t - c.m i)
    (by intro t ht
        simp only [tr, defic, coe_filter, mem_image, Set.mem_ofPred_eq] at ht
        obtain ⟨⟨z, hz, rfl⟩, ht0, ht1⟩ := ht
        simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
        refine ⟨⟨by omega, by omega⟩, fun hx => ?_⟩
        exact c.avoid' i hx hy hz
          (by rw [show c.L (i + 1) - y + (c.L (i + 2) - z) - c.m i + y + z - c.q = p by omega]))
    (by intro a _ b _ h; simp only at h; omega)
  unfold Pp holes; exact_mod_cast this

theorem wst_nonneg (hN : c.Cut N) {d : ℤ} (hd : 2 ≤ d) (hdiv : c.DivCut N d) (i : Fin 3) :
    0 ≤ c.wst N i := by
  classical
  have hd0 : 0 < d := by omega
  have hDa : 0 ≤ c.D i + c.aa := by have := hN.hDnn i; have := aa_nonneg (c := c); omega
  have hN0 := hN.N_nonneg
  have trsub : ∀ j, c.tr N j ⊆ c.defic j 0 N := by
    intro j v hv; simp only [tr, defic, mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1, by omega⟩
  -- low part
  have k1 : (((c.Ft N i).filter (· ≤ c.D i + c.aa)).card : ℤ) ≤ (c.D i + c.aa) / 2 + 1 := by
    have := card_le_of_dvd ((c.Ft N i).filter (· ≤ c.D i + c.aa)) (c.D i + c.aa) d hd hDa
      (by intro s hs
          simp only [mem_filter, Ft] at hs
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs.1
          have := (defic_mem hN (trsub _ ha)).1; have := (defic_mem hN (trsub _ hb)).1
          exact ⟨by omega, hs.2, dvd_add (hdiv _ a (trsub _ ha)) (hdiv _ b (trsub _ hb))⟩)
    have := div_le_half (c.D i + c.aa) d hd hDa
    omega
  -- high part
  have k2 : ((c.Ft N i).filter (fun s => ¬ s ≤ c.D i + c.aa)).card ≤
      ((Icc c.qp (N - c.m i)).filter (· ∉ c.S i)).card := by
    have hmq := m_add_qp (c := c) i
    have hD := c.D_eq i
    have hmi : c.m i = c.q' - c.L i := rfl
    have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
      unfold q' P; fin_cases i <;> simp <;> ring
    apply card_le_card_of_injOn (fun s => s - c.m i)
    · intro s hs
      simp only [coe_filter, Ft, Set.mem_ofPred_eq] at hs
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs.1
      simp only [tr, defic, mem_filter, mem_image] at ha hb
      obtain ⟨⟨y, hy, rfl⟩, ha0, ha1⟩ := ha
      obtain ⟨⟨z, hz, rfl⟩, hb0, hb1⟩ := hb
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, fun hx => ?_⟩
      exact c.avoid' i hx hy hz (by rw [show c.L (i + 1) - y + (c.L (i + 2) - z) - c.m i + y + z - c.q = p by omega])
    · intro a _ b _ h; simp only at h; omega
  have s1 := card_filter_add_card_filter_not (s := c.Ft N i) (· ≤ c.D i + c.aa)
  unfold wst Pp holes
  push_cast at k2
  omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- Total tail `T`. -/
def T3 (c : LiftCfg p) (N : ℤ) : ℤ := c.tail N 0 + c.tail N 1 + c.tail N 2

theorem tail_nonneg (j : Fin 3) : 0 ≤ c.tail N j := by unfold tail; exact Int.natCast_nonneg _

theorem aux_W {W q X M C T : ℤ} (hW : W = 1 + |q| + X) (hX : X ≤ M) (hq : |q| ≤ C * M + 2 + 2 * T) :
    W ≤ (C + 1) * M + 3 + 2 * T := by rw [hW]; linarith

theorem aux_mE {C M W T : ℤ} (hC : 0 ≤ C) (hT : 0 ≤ T) (h1 : W ≤ (C + 1) * M + 3 + 2 * T)
    (h2 : 60 * (C + 1) * (T + 1) ≤ W) : 57 + 58 * T ≤ M := by
  have h3 : 0 ≤ C * (2 * T + 3) := mul_nonneg hC (by omega)
  have h4 : (C + 1) * (57 + 58 * T) ≤ (C + 1) * M := by nlinarith
  exact le_of_mul_le_mul_left h4 (by omega)

set_option maxHeartbeats 4000000 in
/-- With `W ≥ 60(C+1)(T+1)` and `q ≤ C · max E`, every truncated deficit is at most `3W`. -/
theorem tr_le_3W (hN : c.Cut N) {d : ℤ} (hd : 2 ≤ d) (hdiv : c.DivCut N d) (he : ∀ i, 0 ≤ c.ee i)
    (C : ℤ) (hC : 0 ≤ C) (hqC : c.q ≤ C * c.maxE) (hW : 60 * (C + 1) * (c.T3 N + 1) ≤ c.W) :
    ∀ j, ∀ v ∈ c.tr N j, v ≤ 3 * c.W := by
  -- nonnegativity and the budget
  have htot := sparse_total hN
  have ids := fun i => sparse_identity hN i
  have tw := fun i => th_ws_eq (c := c) (N := N) i
  have tg := fun i => tht_ge hN i
  have wn := fun i => wst_nonneg hN hd hdiv i
  have bn : ∀ i, 0 ≤ c.bt N i := fun i => by
    have := he i; have := dd_nonneg hN (i + 1); have := dd_nonneg hN (i + 2); unfold bt; omega
  have on := fun i => (os_bounds (c := c) i).1
  have Pn := fun i => Pp_nonneg (c := c) (N := N) i
  have sn := fun i => sig_nonneg (c := c) i
  have an := aa_nonneg (c := c)
  have tn := fun j => tail_nonneg (c := c) (N := N) j
  have Ecut : ∀ i, c.E i ≤ c.hc N (i + 1) + c.hc N (i + 2) := by
    intro i
    have := cut_identity hN i; have := gg_nonneg hN i
    have := Pn (i + 1); have := Pn (i + 2); unfold hc; omega
  have DE := fun i => D_from_E (c := c) i
  have Dn := hN.hDnn
  -- explicit instances
  have i0 := ids 0; have i1 := ids 1; have i2 := ids 2
  have g0 := tg 0; have g1 := tg 1; have g2 := tg 2
  have E0 := Ecut 0; have E1 := Ecut 1; have E2 := Ecut 2
  have D0 := DE 0; have D1 := DE 1; have D2 := DE 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at i0 i1 i2 g0 g1 g2 E0 E1 E2 D0 D1 D2
  have w0 := tw 0; have w1 := tw 1; have w2 := tw 2
  have W0 := wn 0; have W1 := wn 1; have W2 := wn 2
  have b0 := bn 0; have b1 := bn 1; have b2 := bn 2
  have o0 := on 0; have o1 := on 1; have o2 := on 2
  have P0 := Pn 0; have P1 := Pn 1; have P2 := Pn 2
  have s0 := sn 0; have s1 := sn 1; have s2 := sn 2
  have t0 := tn 0; have t1 := tn 1; have t2 := tn 2
  have e0 := he 0; have e1 := he 1; have e2 := he 2
  have dn0 := Dn 0; have dn1 := Dn 1; have dn2 := Dn 2
  -- `max E`, `W`
  have mE0 : c.E 0 ≤ c.maxE := le_max_left _ _
  have mE1 : c.E 1 ≤ c.maxE := le_trans (le_max_left _ _) (le_max_right _ _)
  have mE2 : c.E 2 ≤ c.maxE := le_trans (le_max_right _ _) (le_max_right _ _)
  have mEx : c.maxE = c.E 0 ∨ c.maxE = c.E 1 ∨ c.maxE = c.E 2 := by
    unfold maxE; rcases le_total (c.E 1) (c.E 2) with h | h
    · rw [max_eq_right h]; rcases le_total (c.E 0) (c.E 2) with h' | h'
      · right; right; exact max_eq_right h'
      · left; exact max_eq_left h'
    · rw [max_eq_left h]; rcases le_total (c.E 0) (c.E 1) with h' | h'
      · right; left; exact max_eq_right h'
      · left; exact max_eq_left h'
  have hWdef : c.W = 1 + |c.q| + max |c.E 0| (max |c.E 1| |c.E 2|) := rfl
  have aE0 : |c.E 0| ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := le_max_left _ _
  have aE1 : |c.E 1| ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := le_trans (le_max_left _ _) (le_max_right _ _)
  have aE2 : |c.E 2| ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := le_trans (le_max_right _ _) (le_max_right _ _)
  have aEx : max |c.E 0| (max |c.E 1| |c.E 2|) = |c.E 0| ∨ max |c.E 0| (max |c.E 1| |c.E 2|) = |c.E 1| ∨
      max |c.E 0| (max |c.E 1| |c.E 2|) = |c.E 2| := by
    rcases le_total |c.E 1| |c.E 2| with h | h
    · rw [max_eq_right h]; rcases le_total |c.E 0| |c.E 2| with h' | h'
      · right; right; exact max_eq_right h'
      · left; exact max_eq_left h'
    · rw [max_eq_left h]; rcases le_total |c.E 0| |c.E 1| with h' | h'
      · right; left; exact max_eq_right h'
      · left; exact max_eq_left h'
  have abq := abs_nonneg c.q
  have hqa : -1 - c.q ≤ c.aa := le_max_right _ _
  have hqabs : c.q ≤ |c.q| ∧ -c.q ≤ |c.q| := ⟨le_abs_self _, neg_le_abs _⟩
  have habsq : |c.q| = c.q ∨ |c.q| = -c.q := abs_choice _
  have aE : ∀ i, |c.E i| = c.E i ∨ |c.E i| = -c.E i := fun i => abs_choice _
  have aE0' := aE 0; have aE1' := aE 1; have aE2' := aE 2
  -- the tail sum bounds
  unfold T3 at hW
  set T := c.tail N 0 + c.tail N 1 + c.tail N 2 with hT
  -- `max E ≥ 57 + 58 T`
  have Elo : ∀ i, 3 - c.maxE ≤ c.E i := by
    intro i
    have := DE (i + 2); have := Dn (i + 2); have := he (i + 2)
    rw [fin3_21, fin3_22] at *
    have hm : c.E (i + 1) ≤ c.maxE := by
      have : i + 1 = 0 ∨ i + 1 = 1 ∨ i + 1 = 2 := by fin_cases i <;> simp
      rcases this with h | h | h <;> rw [h] <;> assumption
    omega
  have absE : ∀ i, |c.E i| ≤ c.maxE := by
    intro i
    have hm : c.E i ≤ c.maxE := by
      fin_cases i
      · exact mE0
      · exact mE1
      · exact mE2
    have := Elo i
    have hmx2 : 2 ≤ c.maxE := by rcases mEx with h | h | h <;> omega
    rw [abs_le]; constructor <;> omega
  have hmaxabs : max |c.E 0| (max |c.E 1| |c.E 2|) ≤ c.maxE :=
    max_le (absE 0) (max_le (absE 1) (absE 2))
  have ha2 : c.aa ≤ 1 + 2 * T := by omega
  have hq1 : |c.q| ≤ C * c.maxE + 2 + 2 * T := by
    have hmx2 : 0 ≤ c.maxE := by rcases mEx with h | h | h <;> omega
    have : 0 ≤ C * c.maxE := mul_nonneg hC hmx2
    rcases habsq with h | h <;> rw [h] <;> omega
  have hWle : c.W ≤ (C + 1) * c.maxE + 3 + 2 * T := aux_W hWdef hmaxabs hq1
  have hmE' : 57 + 58 * T ≤ c.maxE := aux_mE hC (by omega) hWle hW
  -- every truncated tip set is larger than every `P⁺`
  have hPs : c.Pp N 0 + c.Pp N 1 + c.Pp N 2 ≤ 2 + 2 * T := by omega
  have hU : ∀ k, c.hc N 0 + c.hc N 1 + c.hc N 2 - 3 - 6 * T ≤ 3 * c.hc N k := by
    intro k; fin_cases k <;> simp <;> omega
  have hUu : ∀ k, 3 * c.hc N k ≤ c.hc N 0 + c.hc N 1 + c.hc N 2 + 5 + 12 * T := by
    intro k; fin_cases k <;> simp <;> omega
  have hU0 := hU 0; have hU1 := hU 1; have hU2 := hU 2
  have hV0 := hUu 0; have hV1 := hUu 1; have hV2 := hUu 2
  have hmU : 3 * c.maxE ≤ 2 * (c.hc N 0 + c.hc N 1 + c.hc N 2) + 5 + 12 * T := by
    rcases mEx with h | h | h <;> omega
  have hbig : ∀ k i, c.Pp N i < (c.tr N k).card := by
    intro k i
    have trc := tr_card hN (c := c) (N := N) k
    have hPi : c.Pp N i ≤ 2 + 2 * T := by fin_cases i <;> simp <;> omega
    have := hU k
    have htk : c.tail N k ≤ T := by fin_cases k <;> simp <;> omega
    omega
  -- conclusion
  intro j v hv
  by_contra hlt; push Not at hlt
  have hDa : ∀ i, c.D i + c.aa ≤ 3 * c.W := by
    intro i
    have hWge : c.maxE + |c.q| + 1 ≤ c.W := by
      have hmm : c.maxE ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := by
        rcases mEx with h | h | h <;> rw [h]
        · exact (le_abs_self _).trans aE0
        · exact (le_abs_self _).trans aE1
        · exact (le_abs_self _).trans aE2
      rw [hWdef]; linarith
    fin_cases i <;> simp <;> rcases mEx with h | h | h <;> omega
  have hj : j = (j + 2) + 1 := by fin_cases j <;> decide
  have hv' : v ∈ c.tr N ((j + 2) + 1) := hj ▸ hv
  have := holes_ge_tr hN (j + 2) hv' (by have := hDa (j + 2); omega)
  have := hbig ((j + 2) + 2) (j + 2)
  omega

end LiftCfg

/-- **HIGHSPARSE, weak cut, finite form** (HIGHSPARSE l.11, 32–36). -/
theorem highsparse_weak (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N d : ℤ) (hN : c.Cut N) (hd : 2 ≤ d) (hdiv : c.DivCut N d) (K : ℤ) (hK : 0 ≤ K)
    (hqK : c.q ≤ K * c.maxE) (hNW : 12 * c.W + 2 ≤ N)
    (hT : c.T3 N = 0 ∨ 60 * (K + 1) * (c.T3 N + 1) ≤ c.W) : False := by
  have he := (odd_D_of_lift hE c hc (by omega)).2
  rcases hT with hT | hT
  · -- the cut is exact
    have hsp : c.Sparse N := by
      intro j v hv
      by_contra hlt; push Not at hlt
      have hm : v ∈ c.defic j (N / 2 + 1) N := by
        simp only [LiftCfg.defic, mem_filter] at hv ⊢; exact ⟨hv.1, by omega, hv.2.2⟩
      have := card_pos.2 ⟨v, hm⟩
      have t0 := LiftCfg.tail_nonneg (c := c) (N := N) 0
      have t1 := LiftCfg.tail_nonneg (c := c) (N := N) 1
      have t2 := LiftCfg.tail_nonneg (c := c) (N := N) 2
      unfold LiftCfg.T3 at hT
      have : c.tail N j = 0 := by fin_cases j <;> simp <;> omega
      unfold LiftCfg.tail at this; omega
    exact highsparse_exact hL3 hE c hc hr N d hN hsp hd hdiv
  · have h3W := LiftCfg.tr_le_3W hN hd hdiv he K hK hqK hT
    have hW1 : 1 ≤ c.W := by
      have := abs_nonneg c.q; have := abs_nonneg (c.E 0)
      have : |c.E 0| ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := le_max_left _ _
      unfold LiftCfg.W; omega
    have hN' : c.Cut (N / 2) := {
      hDnn := hN.hDnn
      hD := fun i => by
        have := hN.hD i
        -- `D_i + a ≤ 3W ≤ N/2`
        have hD3 : c.D i + c.aa ≤ 3 * c.W := by
          have hDE := LiftCfg.D_from_E (c := c) i
          have hmx : ∀ k, c.E k ≤ c.W - 1 - |c.q| := by
            intro k
            have hk : |c.E k| ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := by
              fin_cases k
              · exact le_max_left _ _
              · exact le_trans (le_max_left _ _) (le_max_right _ _)
              · exact le_trans (le_max_right _ _) (le_max_right _ _)
            have := le_abs_self (c.E k); unfold LiftCfg.W; omega
          have := hmx (i + 1); have := hmx (i + 2); have := he i; have := abs_nonneg c.q
          have hqa : c.aa ≤ 1 + |c.q| := by
            unfold LiftCfg.aa; have := neg_le_abs c.q; omega
          omega
        omega
      hQ := by have := hN.hQ; have := hN.N_nonneg; omega
      hL := fun i => by have := hN.hL i; have := hN.N_nonneg; omega }
    have hsp' : c.Sparse (N / 2) := by
      intro j v hv; have := h3W j v hv; omega
    have hdiv' : c.DivCut (N / 2) d := by
      intro j v hv; apply hdiv j v
      simp only [LiftCfg.defic, mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1, by have := hN.N_nonneg; omega⟩
    exact highsparse_exact hL3 hE c hc hr (N / 2) d hN' hsp' hd hdiv'

end BridgePlan.HalfA

-- ===== Seq =====

/-!
# HIGHSPARSE along the ultrafilter (interface statement `HighSparseStmt`)

From the finite weak-cut theorem `highsparse_weak`: eventually along `Uf` the cut is a `Cut`, the lift
is of an extremal failure with `r ≥ 10`, and the tail condition holds with `ε = 1/(120(K+1))`.
Inputs: 1.5(c) (`DiamPairStmt`) and 2.3 (`LossGeThreeStmt`).
-/

open Finset Filter

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

theorem Da_le_3W (he : ∀ i, 0 ≤ c.ee i) (i : Fin 3) : c.D i + c.aa ≤ 3 * c.W := by
  have hDE := D_from_E (c := c) i
  have hmx : ∀ k, c.E k ≤ c.W - 1 - |c.q| := by
    intro k
    have hk : |c.E k| ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := by
      fin_cases k
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have := le_abs_self (c.E k); unfold W; omega
  have := hmx (i + 1); have := hmx (i + 2); have := he i; have := abs_nonneg c.q
  have hqa : c.aa ≤ 1 + |c.q| := by unfold aa; have := neg_le_abs c.q; omega
  have hW1 : 1 ≤ c.W := by
    have := abs_nonneg (c.E 0)
    have : |c.E 0| ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := le_max_left _ _
    unfold W; omega
  omega

theorem maxE_nonneg (hD : ∀ i, 0 ≤ c.D i) (he : ∀ i, 0 ≤ c.ee i) : 0 ≤ c.maxE := by
  have := D_from_E (c := c) 0; have := hD 0; have := he 0
  have h1 : c.E 1 ≤ c.maxE := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : c.E 2 ≤ c.maxE := le_trans (le_max_right _ _) (le_max_right _ _)
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at *
  omega

end LiftCfg

/-- **HIGHSPARSE** (interface statement), from 1.5(c) and 2.3. -/
theorem highSparse_proved (hdp : DiamPairStmt) (hL3 : LossGeThreeStmt) : HighSparseStmt := by
  intro F c hS ⟨C, hC⟩ N d hN0 hNW hd hdiv htail
  set K : ℤ := max 0 ⌈C⌉ with hK
  have hK0 : 0 ≤ K := le_max_left _ _
  have hKC : C ≤ K := by
    have := Int.le_ceil C
    have : (⌈C⌉ : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 0 ⌈C⌉
    linarith
  have hε : (0 : ℝ) < 1 / (120 * ((K : ℝ) + 1)) := by
    have : (0 : ℝ) ≤ K := by exact_mod_cast hK0
    positivity
  have hp_large : ∀ᶠ n in Uf, 10000 ≤ F.p n :=
    Nat.hyperfilter_le_atTop ((eventually_ge_atTop 10000).mono fun n hn => le_trans hn (F.mono.id_le n))
  have hev := (hS.lift.and ((hS.diam (1 / 100) (by norm_num)).and ((hS.size (1 / 100) (by norm_num)).and
    ((hS.qsmall (1 / 100) (by norm_num)).and ((hN0 (1 / 100) (by norm_num)).and ((hNW 14).and
    (hC.and (hd.and (hdiv.and ((htail _ hε).and hp_large))))))))))
  obtain ⟨n, hlift, hdiam, hsize, hqs, hNn, hMW, hCn, hdn, hdivn, htn, hpn⟩ := hev.exists
  have := F.fact n
  set p := F.p n with hpdef
  set cc := c n
  have hpR : (10000 : ℝ) ≤ p := by exact_mod_cast hpn
  -- integer forms of the estimates
  have hL : ∀ i, 49 * (p : ℤ) ≤ 100 * cc.L i ∧ 100 * cc.L i ≤ 51 * p := by
    intro i
    have h := abs_le.1 (hdiam i)
    constructor
    · have : (49 : ℝ) * p ≤ 100 * cc.L i := by linarith [h.1]
      exact_mod_cast this
    · have : (100 : ℝ) * cc.L i ≤ 51 * p := by linarith [h.2]
      exact_mod_cast this
  have hsz : ∀ i, 24 * (p : ℤ) ≤ 100 * cc.sz i ∧ 100 * cc.sz i ≤ 26 * p := by
    intro i
    have h := abs_le.1 (hsize i)
    constructor
    · have : (24 : ℝ) * p ≤ 100 * cc.sz i := by linarith [h.1]
      exact_mod_cast this
    · have : (100 : ℝ) * cc.sz i ≤ 26 * p := by linarith [h.2]
      exact_mod_cast this
  have hq : 100 * |cc.q| ≤ (p : ℤ) := by
    have : (100 : ℝ) * |(cc.q : ℝ)| ≤ p := by linarith [hqs]
    have h2 : ((|cc.q| : ℤ) : ℝ) = |(cc.q : ℝ)| := by push_cast; rfl
    have : ((100 * |cc.q| : ℤ) : ℝ) ≤ ((p : ℤ) : ℝ) := by push_cast; rw [← h2] at this; push_cast at this ⊢; linarith
    exact_mod_cast this
  have hNp : 100 * (N n : ℤ) ≤ p := by
    have : (100 : ℝ) * (N n : ℝ) ≤ p := by linarith [hNn]
    exact_mod_cast this
  have hWN : 14 * cc.W ≤ (N n : ℤ) := by
    have : ((14 * cc.W : ℤ) : ℝ) ≤ ((N n : ℤ) : ℝ) := by push_cast; exact hMW
    exact_mod_cast this
  -- extremal data
  have hE := F.extremal n
  have hlift' : cc.IsLiftOf (side (F.A n) (F.B n) (F.C n)) := hlift
  have hrr := cc.r_of_lift hlift'
  have hr10 : 10 ≤ trioR (F.A n) (F.B n) (F.C n) := by
    rw [← hrr]; unfold LiftCfg.r
    have := hsz 0; have := hsz 1; have := hsz 2
    omega
  have he := (odd_D_of_lift hE cc hlift' (by omega)).2
  have hDnn := cc.D_nonneg_of_lift hdp hE hlift'
  have hW1 : 1 ≤ cc.W := by
    have := abs_nonneg cc.q; have := abs_nonneg (cc.E 0)
    have : |cc.E 0| ≤ max |cc.E 0| (max |cc.E 1| |cc.E 2|) := le_max_left _ _
    unfold LiftCfg.W; omega
  have hCut : cc.Cut (N n) := {
    hDnn := hDnn
    hD := fun i => by have := LiftCfg.Da_le_3W he i; omega
    hQ := by
      have hQ' : cc.q' = cc.L 0 + cc.L 1 + cc.L 2 - p - cc.q := rfl
      have := hL 0; have := hL 1; have := hL 2; have := le_abs_self cc.q; omega
    hL := fun i => by have := hL i; omega }
  have hmE0 := LiftCfg.maxE_nonneg hDnn he
  have hqK : cc.q ≤ K * cc.maxE := by
    have : (cc.q : ℝ) ≤ K * cc.maxE := by
      have : (0 : ℝ) ≤ cc.maxE := by exact_mod_cast hmE0
      nlinarith [hCn]
    exact_mod_cast this
  have hd2 : (2 : ℤ) ≤ d n := by exact_mod_cast hdn
  -- the tail condition
  have hT : cc.T3 (N n) = 0 ∨ 60 * (K + 1) * (cc.T3 (N n) + 1) ≤ cc.W := by
    have hTe : (cc.T3 (N n) : ℝ) ≤ 1 / (120 * ((K : ℝ) + 1)) * cc.W := by
      have : cc.T3 (N n) = ((∑ i, (cc.defic i ((N n : ℤ) / 2 + 1) (N n)).card : ℕ) : ℤ) := by
        unfold LiftCfg.T3 LiftCfg.tail; push_cast [Fin.sum_univ_three]; ring
      rw [this]; push_cast; exact_mod_cast htn
    have hT0 : 0 ≤ cc.T3 (N n) := by
      unfold LiftCfg.T3
      have := LiftCfg.tail_nonneg (c := cc) (N := (N n : ℤ)) 0
      have := LiftCfg.tail_nonneg (c := cc) (N := (N n : ℤ)) 1
      have := LiftCfg.tail_nonneg (c := cc) (N := (N n : ℤ)) 2
      omega
    have hK0' : (0 : ℝ) ≤ K := by exact_mod_cast hK0
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
    have key : (120 * ((K : ℝ) + 1)) * cc.T3 (N n) ≤ cc.W := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hTe; linarith
    rcases lt_or_ge cc.W (120 * (K + 1)) with hlt | hge
    · left
      have : (120 * ((K : ℝ) + 1)) * cc.T3 (N n) < 120 * ((K : ℝ) + 1) := by
        have : (cc.W : ℝ) < 120 * ((K : ℝ) + 1) := by exact_mod_cast hlt
        linarith
      have : (cc.T3 (N n) : ℝ) < 1 := by
        by_contra h; push Not at h; nlinarith
      have : cc.T3 (N n) < 1 := by exact_mod_cast this
      omega
    · right
      have key' : 120 * (K + 1) * cc.T3 (N n) ≤ cc.W := by exact_mod_cast key
      nlinarith
  exact highsparse_weak hL3 hE cc hlift' hr10 (N n) (d n) hCut hd2 hdivn K hK0 hqK (by omega) hT

end BridgePlan.HalfA
