import P.Bridge.HalfB.Half6

/-!
# Block `HalfB`: the half turn, Shape II

w8b-s5.tex, proof of Proposition w8-S5, Shape II: `α_a > q̂ = α_b = α_c`, `a = a_a = 1`, `e = 0`.
* `shapeII_neither`: `A` meets neither (then `2b = α_a − q̂ = 3`, `h_B + h_C = q̂ + 3`, the counts are
  `q̂/2 + 1, q̂/2 + 2`, and the progression with `q̂/2 + 2` terms has step `1`, so `m_A ∈ H_V`).
* `shapeII`: Shape II.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config APz

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

namespace ContArith
theorem neither_arith (q xa ta tb tc ma mb mc ha hb hc σa σb σc da db dc ψa n Jb Jc sa sb sc : ℤ)
    (hq : 2 ≤ q) (hxa : q + 1 < xa) (ea : xa = tb + tc + 1 - ma) (eb : q + 1 = ta + tc + 1 - mb)
    (ec : q + 1 = ta + tb + 1 - mc) (nAB : tb < mc) (h1 : hb + hc ≤ xa)
    (ma_eq : ma = (ha + hb + hc) + ha - 3 - db - dc - σb - σc - 1 - 1 - q)
    (mb_eq : mb = (ha + hb + hc) + hb - 3 - da - dc - σa - σc - 0 - 1 - q)
    (mc_eq : mc = (ha + hb + hc) + hc - 3 - da - db - σa - σb - 0 - 1 - q)
    (g : 0 ≤ 3 * ha - (ha + hb + hc) + 1 - σa - db - dc)
    (g5 : q + 1 - 2 * n ≤ ψa) (hw : 2 * ψa = q + 2 - xa + 2 * (ha + hb + hc) - 6 * ha - 2 * σa)
    (hJb : Jb = q + 1 - sb) (hJc : Jc = q + 1 - sc) (nb : n ≤ Jb) (nc : n ≤ Jc)
    (s0 : σa = q + 1 - sb - sc) (s1 : σb = q + 1 - sa - sc) (s2 : σc = q + 1 - sa - sb)
    (σ0 : 0 ≤ σa) (d0 : 0 ≤ da) (d1 : 0 ≤ db) (d2 : 0 ≤ dc) :
    xa = q + 4 ∧ σa = 0 ∧ σb = σc ∧ db = 0 ∧ dc = 0 ∧ hb + hc = q + 4 ∧
      3 * ha - (ha + hb + hc) + 1 - σa - db - dc = 0 ∧ 2 * Jc = q + 1 ∧ 2 * Jb = q + 1 := by
  have S1 : 2 * (hb + hc) = 2 * ta + (xa - q - 1) + 3 + 2 * da + 2 * σa := by linarith
  have S2 : q + 1 ≤ ta := by linarith
  have S3 : q + 4 + 2 * da + 2 * σa ≤ xa := by linarith
  have S4 : xa ≤ q + 4 - 2 * σa - 2 * db - 2 * dc := by linarith
  have hσa : σa = 0 := by linarith
  have hda : da = 0 := by linarith
  have hdb : db = 0 := by linarith
  have hdc : dc = 0 := by linarith
  have hx : xa = q + 4 := by linarith
  have hta : ta = q + 1 := by linarith
  have hn : 2 * n = q + 1 := by linarith
  have hJ1 : n = Jb := by linarith
  have hJ2 : n = Jc := by linarith
  refine ⟨hx, hσa, by linarith, hdb, hdc, by linarith, by linarith, by linarith, by linarith⟩

end ContArith

namespace S5

variable (hS : S5 K N)
include hS

/-- A progression from `0` with `(q + 5)/2` terms inside `[0, q + 2]` has step `1`; then
`m_a ∈ H_V`. -/
theorem step_one {V W a : Fin 3} {g : ℤ} (hg : 0 < g) (hV : K.H N V = ap 0 g (K.H N V).card)
    (htV : K.t N V ≤ K.q + 2) (hhV : 2 * K.h N V = K.q + 5) (hmV : K.m a < K.t N V)
    (hm1 : 1 ≤ K.m a) (hF : K.m a ∉ K.H N V + K.H N W) : False := by
  have hn := hS.n_nn
  have hh : K.h N V = ((K.H N V).card : ℤ) := rfl
  have hlast : g * ((K.H N V).card - 1 : ℤ) ∈ K.H N V := by
    have h1 : 1 ≤ (K.H N V).card := by omega
    have h' : g * ((K.H N V).card - 1 : ℤ) ∈ ap 0 g (K.H N V).card :=
      mem_ap.2 ⟨(K.H N V).card - 1, by omega, by push_cast [Nat.cast_sub h1]; ring⟩
    rwa [← hV] at h'
  have := le_t hlast
  have hq := hS.q2
  have hg1 : g = 1 := by
    by_contra hne
    have : 2 ≤ g := by omega
    have : 2 * ((K.H N V).card - 1 : ℤ) ≤ g * ((K.H N V).card - 1 : ℤ) :=
      mul_le_mul_of_nonneg_right this (by omega)
    omega
  subst hg1
  have hm : K.m a ∈ K.H N V := by
    rw [hV, mem_ap0 (by norm_num)]
    refine ⟨by omega, one_dvd _, ?_⟩
    have hmax : K.t N V ∈ ap 0 1 (K.H N V).card := by rw [← hV]; exact t_mem hn V
    obtain ⟨j, hj, hj'⟩ := mem_ap.1 hmax
    have : (j : ℤ) ≤ (K.H N V).card - 1 := by omega
    omega
  exact hF (mem_add.2 ⟨_, hm, 0, zero_mem_H hn W, by ring⟩)

/-- **Shape II, `A` meets neither.** -/
theorem shapeII_neither {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : K.q + 1 < K.aa N a) (hyb : K.aa N b = K.q + 1) (hzc : K.aa N c = K.q + 1)
    (hA1 : K.Ap N = 1) (hPb : K.Pp N b = 0) (hPc : K.Pp N c = 0) (he : esum (K := K) = 0)
    (nAB : K.t N b < K.m c) (nAC : K.t N c < K.m b) (MBC : K.m a < K.t N c)
    (MCB : K.m a < K.t N b) : False := by
  have hn := hS.n_nn
  have hq := hS.q2
  have e0 : ∀ l, K.e l = 0 := by
    have := hS.e0 0; have := hS.e0 1; have := hS.e0 2
    simp only [esum] at he
    intro l; fin_cases l <;> simp <;> omega
  have hAp : K.Ap N = K.Pp N a + K.Pp N b + K.Pp N c := by
    have := sum3 (fun i => K.Pp N i) hab hbc hac; simp only [Ap]; linarith
  have hPa : K.Pp N a = 1 := by omega
  have ea := K.aa_eq N hab hbc hac
  have eb := K.aa_eq N hab.symm hac hbc
  have ec := K.aa_eq N hac.symm hab hbc.symm
  -- (1), (2): `h_b + h_c ≤ α_a` and the identity for `2(h_b + h_c)`
  have h1 := hS.meet_each hbc hac.symm hab.symm MBC MCB
  have ma := hS.m_eq' hab hbc hac
  have mb := hS.m_eq' hab.symm hac hbc
  have mc := hS.m_eq' hac.symm hab hbc.symm
  have hU : K.U N = K.h N a + K.h N b + K.h N c := by
    have := sum3 (fun i => K.h N i) hab hbc hac; simp only [U]; linarith
  -- (4): `g_a ≥ 0`
  have g := hS.pairc hab hbc hac MCB MBC
  -- (5): Lemma w8b-five (g) for `a` with `b = q̂`
  have ta : K.q + 1 ≤ K.t N a := by omega
  have g5 := hS.five_g'' hab hbc hac (K.q + 1) (by omega) (by omega) (by omega) ta
  -- (3): Lemma w8b-five (b)
  have fb := five_b_sum hS.hc
  rw [← sum3 (fun i => K.aa N i) hab hbc hac, ← sum3 (fun i => K.ss N i) hab hbc hac] at fb
  have ba := five_b' hS.hc a
  have bb := five_b' hS.hc b
  have bc := five_b' hS.hc c
  have hΨ := sum3 (fun i => K.ss N i) hab hbc hac
  have hPt : K.Ptot N = K.P N a + K.P N b + K.P N c := by
    have := sum3 (fun i => K.P N i) hab hbc hac; simp only [Ptot]; linarith
  have hSg : Sg (K := K) = K.sg a + K.sg b + K.sg c := by
    have := sum3 (fun i => K.sg i) hab hbc hac; simp only [Sg]; linarith
  have fa := five_a hS.hc a; have fbb := five_a hS.hc b; have fc := five_a hS.hc c
  -- (6): `T_a ∩ [0, q] ⊆ J_b ∩ J_c`
  have Tb := TT_sub_JJ (K := K) hn (X := b) (Y := a) (Z := c) hab.symm hac hbc hyb
  have Tc := TT_sub_JJ (K := K) hn (X := c) (Y := a) (Z := b) hac.symm hab hbc.symm hzc
  have cTb := card_le_card Tb
  have cTc := card_le_card Tc
  have cTa := card_TT (K := K) N a
  have cJb := card_JJ hS.hc.q_nn b
  have cJc := card_JJ hS.hc.q_nn c
  have sa := sg_eq (K := K) hab hbc hac
  have sb := sg_eq (K := K) hab.symm hac hbc
  have sc := sg_eq (K := K) hac.symm hab hbc.symm
  have σ0 := sg_nonneg hS.hc a; have σ1 := sg_nonneg hS.hc b; have σ2 := sg_nonneg hS.hc c
  have d0 := d_nonneg (K := K) N a; have d1 := d_nonneg (K := K) N b
  have d2 := d_nonneg (K := K) N c
  have ea0 := e0 a; have eb0 := e0 b; have ec0 := e0 c
  have ssa : K.ss N a = K.d N a + K.t N a - 2 * K.h N a + 2 := rfl
  have cTb' : (((K.TT N a).card : ℕ) : ℤ) ≤ ((K.JJ b).card : ℤ) := by exact_mod_cast cTb
  have cTc' : (((K.TT N a).card : ℕ) : ℤ) ≤ ((K.JJ c).card : ℤ) := by exact_mod_cast cTc
  -- the conclusions of the comparison
  rw [hPa, hA1] at g
  have hw : 2 * K.ss N a = K.q + 2 - K.aa N a + 2 * (K.h N a + K.h N b + K.h N c) - 6 * K.h N a -
      2 * K.sg a := by
    rw [hPb] at fbb; rw [hPc] at fc
    rw [hPt, ← hΨ] at ba bb bc
    rw [hU] at ba bb bc
    linarith
  have key := ContArith.neither_arith K.q (K.aa N a) (K.t N a) (K.t N b) (K.t N c) (K.m a) (K.m b)
    (K.m c) (K.h N a) (K.h N b) (K.h N c) (K.sg a) (K.sg b) (K.sg c) (K.d N a) (K.d N b) (K.d N c)
    (K.ss N a) ((K.TT N a).card) ((K.JJ b).card) ((K.JJ c).card) (K.s a) (K.s b) (K.s c) hq hxa ea
    (by rw [← hyb]; exact eb) (by rw [← hzc]; exact ec) nAB h1
    (by rw [ma, hU, ea0, hPa, hA1]; ring) (by rw [mb, hU, eb0, hPb, hA1]; ring)
    (by rw [mc, hU, ec0, hPc, hA1]; ring) (by rw [ea0] at g; linarith)
    (by rw [cTa]; exact g5) hw (by rw [cJb]) (by rw [cJc]) cTb' cTc' sa sb sc σ0 d0 d1 d2
  obtain ⟨hx4, σa0, σbc, db0, dc0, hbc4, g0, hJc, hJb⟩ := key
  -- (8), (9): `h_b, h_c ≤ q̂/2 + 2`
  have MBC' : K.m a + 1 ≤ K.t N c := MBC
  have MCB' : K.m a + 1 ≤ K.t N b := MCB
  have tb2 : K.t N b ≤ K.q + 2 := by linarith
  have tc2 : K.t N c ≤ K.q + 2 := by linarith
  have hbB : K.h N b ≤ ((K.JJ c).card : ℤ) + 2 := by
    have l1 : ((K.H N b).card : ℤ) ≤ cnt (K.H N b) (K.t N b - (K.q + 1)) + 2 := by
      rcases le_or_gt (-1) (K.t N b - (K.q + 1)) with h | h
      · have := cnt_le_add (K.H N b) (u := -1) (v := K.t N b - (K.q + 1)) h
        rw [cnt_neg_one (fun w hw => H_nonneg hw)] at this; linarith
      · have := cnt_anti (K.H N b) h.le
        rw [cnt_neg_one (fun w hw => H_nonneg hw)] at this; linarith
    have := card_TT (K := K) N b
    rw [uu_eq] at this
    have := card_le_card (TT_sub_JJ (K := K) hn (X := c) (Y := b) (Z := a) hbc.symm hab.symm
      hac.symm hzc)
    have : (((K.TT N b).card : ℕ) : ℤ) ≤ ((K.JJ c).card : ℤ) := by exact_mod_cast this
    have : K.h N b = ((K.H N b).card : ℤ) := rfl
    linarith
  have hcC : K.h N c ≤ ((K.JJ b).card : ℤ) + 2 := by
    have l1 : ((K.H N c).card : ℤ) ≤ cnt (K.H N c) (K.t N c - (K.q + 1)) + 2 := by
      rcases le_or_gt (-1) (K.t N c - (K.q + 1)) with h | h
      · have := cnt_le_add (K.H N c) (u := -1) (v := K.t N c - (K.q + 1)) h
        rw [cnt_neg_one (fun w hw => H_nonneg hw)] at this; linarith
      · have := cnt_anti (K.H N c) h.le
        rw [cnt_neg_one (fun w hw => H_nonneg hw)] at this; linarith
    have := card_TT (K := K) N c
    rw [uu_eq] at this
    have := card_le_card (TT_sub_JJ (K := K) hn (X := b) (Y := c) (Z := a) hbc hac.symm hab.symm hyb)
    have : (((K.TT N c).card : ℕ) : ℤ) ≤ ((K.JJ b).card : ℤ) := by exact_mod_cast this
    have : K.h N c = ((K.H N c).card : ℤ) := rfl
    linarith
  -- (11): progressions
  obtain ⟨a1, a2, a3, a4⟩ := hS.pair_nums hab hbc hac MCB MBC
  rw [hU, e0] at a4
  have hcard : ∀ {V W : Fin 3}, K.h N V ≠ K.h N W → K.H N V ≠ K.H N W := fun h e => h (by
    simp only [Config.h]; rw [e])
  rcases hS.outcome hab hbc hac MCB MBC (by linarith) (by linarith) with ⟨gg, hg, hHb, hHc⟩ | ⟨e, -, -⟩
  · -- (12): the progression with `q̂/2 + 2` terms has step `1`
    have hor : 2 * K.h N b = K.q + 5 ∨ 2 * K.h N c = K.q + 5 := by
      clear * - hbB hcC hJb hJc hbc4; omega
    have hm1 := hS.m_pos a
    rcases hor with hb5 | hc5
    · exact hS.step_one hg hHb tb2 hb5 MCB hm1 (hS.FFp hab hbc hac)
    · exact hS.step_one hg hHc tc2 hc5 MBC hm1 (by rw [add_comm]; exact hS.FFp hab hbc hac)
  · exact hcard (by clear * - hbB hcC hJb hJc hbc4; omega) e

end S5

end BridgePlan.HalfB
