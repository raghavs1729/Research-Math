import P.Bridge.HalfB.FiveE
import P.Bridge.HalfB.SeamStep1

/-!
# Block `HalfB`: the seam at a negative lift, Steps 1–2 for a configuration

w8b-s4.tex, Lemma w8b-seamid, Lemma w8b-seampath, Proposition w8b-seam Steps 1–2, at a fixed prime,
for a lift of an extremal failure on a clean cut (`CutFacts`, `16 |q| ≤ N`) with `q ≤ −1`. The window of
the cut notation is `N` itself.

* `path_gen`: (w8b-om) under the contact bound (w8b-K), for either sign of `q`: if
  `0 ≤ v ≤ t_X − α_Y, t_X − α_Z` then `ω_X ≤ v + 2|H_X ∩ (v, ∞)|` (generalizes `five_g`).
* `ups_le_P`, `m_nmem`: Lemma w8b-seamid (a) (any `q` with `m_X ≥ 0`).
* `alpha_nonpos`: Step 1 (`SeamStep1.step1` for the configuration): `α_X ≤ 0` for every `X`.
* `step2`: `ΣP = 0`, all `ψ_X ≥ 0`, and (w8b-seamid (e)) `e + 3b + 2Σψ − Σα = 3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local

variable {p : ℕ} [Fact p.Prime]

/-- Distinct indices: the last two are the other two in some order. -/
theorem others {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (b = j3 a ∧ c = k3 a) ∨ (b = k3 a ∧ c = j3 a) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [j3, k3] <;> decide

theorem sum3 (f : Fin 3 → ℤ) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    f a + f b + f c = f 0 + f 1 + f 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> ring

namespace Config

variable {q : ℕ} (K : Config p)

theorem aa_eq (n : ℤ) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    K.aa n a = K.t n b + K.t n c + 1 - K.m a := by
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [aa] <;> ring

theorem FF_eq (n : ℤ) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    K.FF n a = K.H n b + K.H n c := by
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [FF]; rw [add_comm]

theorem m_nmem (n : ℤ) (i : Fin 3) : K.m i ∉ K.FF n i := by
  intro h; exact FF_hole h (by rw [sub_self]; exact K.zero_mem i)

/-- Lemma w8b-seamid (a): at most `P_X` sums above `m_X` (sums at most `n`). -/
theorem ups_le_P {n : ℤ} (i : Fin 3) (hm : 0 ≤ K.m i) (hsum : ∀ s ∈ K.FF n i, s ≤ n) :
    ups (K.H n (j3 i)) (K.H n (k3 i)) (K.m i) ≤ K.P n i := by
  unfold ups P
  exact_mod_cast card_le_card_of_injOn (fun s => s - K.m i)
    (fun s hs => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hs
      simp only [coe_sdiff, coe_Icc, Set.mem_diff, Set.mem_Icc, mem_coe]
      have := hsum s hs.1
      exact ⟨⟨by omega, by omega⟩, FF_hole hs.1⟩)
    (fun a _ b _ h => by simpa using h)

end Config

/-- High deficits through `N` are at most `N / 16`. -/
theorem H_small (c : HalfAI.LiftCfg p) {N : ℤ} (hf : CutFacts c N) (j : Fin 3) :
    ∀ v ∈ c.toConfig.H N j, 16 * v ≤ N := by
  intro v hv
  rw [Config.mem_H, Config.mem_dfc] at hv
  obtain ⟨⟨hs, hv0, -⟩, hvN⟩ := hv
  by_cases hh : Hi c N j (c.L j - v)
  · unfold Hi at hh; linarith
  · have := hf.core j (c.L j - v) hs hh; have := hf.L_lo j; have := hf.Np
    simp only [HalfAI.LiftCfg.toConfig] at *
    omega

/-- The arithmetic of `path_gen`: the core points of the contact are interior. -/
theorem path_arith (p N Lx Ly Lz y z tY tZ q : ℤ) (hN : 0 < N) (hNp : 16 * N ≤ p)
    (lx : 32 * Lx + N ≥ 16 * p) (ly : 32 * Ly + N ≥ 16 * p) (lz : 32 * Lz + N ≥ 16 * p)
    (ux : 32 * Lx ≤ 16 * p + N) (uy : 32 * Ly ≤ 16 * p + N) (uz : 32 * Lz ≤ 16 * p + N)
    (cy : 64 * y ≤ 16 * p + N) (cz : 64 * z ≤ 16 * p + N) (ty : 16 * tY ≤ N) (tz : 16 * tZ ≤ N)
    (hq1 : -N ≤ 16 * q) (hqN : 16 * q ≤ N) (hmin : Ly - tY ≤ y + z ∨ Lz - tZ ≤ y + z) :
    N + 1 ≤ Ly - y ∧ Ly - y ≤ (Lx + Ly + Lz - p - q) - N - 1 ∧
      N + 1 ≤ Lz - z ∧ Lz - z ≤ (Lx + Ly + Lz - p - q) - N - 1 := by
  rcases hmin with h | h <;> refine ⟨by omega, by omega, by omega, by omega⟩

/-- **(w8b-om) under (w8b-K)**, any sign of `q`. -/
theorem path_gen [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (i : Fin 3) (v : ℤ) (hv0 : 0 ≤ v)
    (hvY : v ≤ c.toConfig.t N i - c.toConfig.aa N (j3 i))
    (hvZ : v ≤ c.toConfig.t N i - c.toConfig.aa N (k3 i)) :
    c.toConfig.cc N i ≤ v + 2 * cnt (c.toConfig.H N i) v := by
  classical
  set K := c.toConfig with hK
  have hN := hf.N_pos
  have hn : 0 ≤ N := hN.le
  obtain ⟨y, hy, z, hz, hy0, hz0, hmin⟩ := seam6 h hr c hl hf (j3 i) (k3 i) (by fin_cases i <;> decide)
  have tY := H_small c hf _ _ (Config.t_mem (K := K) hn (j3 i))
  have tZ := H_small c hf _ _ (Config.t_mem (K := K) hn (k3 i))
  have hmin' : c.L (j3 i) - K.t N (j3 i) ≤ y + z ∨ c.L (k3 i) - K.t N (k3 i) ≤ y + z := by
    rcases le_total (c.L (j3 i) - K.t N (j3 i)) (c.L (k3 i) - K.t N (k3 i)) with e | e
    · left; rw [min_eq_left e] at hmin; exact hmin
    · right; rw [min_eq_right e] at hmin; exact hmin
  have hQs : K.Qs = c.L i + c.L (j3 i) + c.L (k3 i) - p - c.q := by
    simp only [Config.Qs, hK, HalfAI.LiftCfg.toConfig]
    fin_cases i <;> simp [j3, k3] <;> ring
  have hq1 : -N ≤ 16 * c.q := by have := neg_abs_le c.q; linarith
  have hq2 : 16 * c.q ≤ N := by have := le_abs_self c.q; linarith
  obtain ⟨a1, a2, a3, a4⟩ := path_arith p N (c.L i) (c.L (j3 i)) (c.L (k3 i)) y z _ _ c.q hN hf.Np
    (hf.L_lo i) (hf.L_lo _) (hf.L_lo _) (hf.L_hi i) (hf.L_hi _) (hf.L_hi _)
    (hf.core _ y hy hy0) (hf.core _ z hz hz0) tY tZ hq1 hq2 hmin'
  rw [← hQs] at a2 a4
  have hyV : c.L (j3 i) - y ∈ K.V N (j3 i) := by
    have hb := c.sub _ y hy
    exact (Config.mem_V_iff (K := K) hb.1 hb.2 (by simp only [Config.J, mem_Icc]; exact ⟨a1, a2⟩)).2 hy
  have hzV : c.L (k3 i) - z ∈ K.V N (k3 i) := by
    have hb := c.sub _ z hz
    exact (Config.mem_V_iff (K := K) hb.1 hb.2 (by simp only [Config.J, mem_Icc]; exact ⟨a3, a4⟩)).2 hz
  have mu1 := min'_le _ _ hyV
  have mu2 := min'_le _ _ hzV
  have eY : K.aa N (j3 i) = K.t N (k3 i) + K.t N i + 1 - K.m (j3 i) := by
    simp only [Config.aa, Config.j3_k3, Config.k3_j3]
  have eZ : K.aa N (k3 i) = K.t N i + K.t N (j3 i) + 1 - K.m (k3 i) := by
    simp only [Config.aa, Config.j3_k3', Config.k3_k3]
  have mY : K.m (j3 i) = K.Qs - c.L (j3 i) := by
    have := K.L_sub_Qs (j3 i); have e : K.L (j3 i) = c.L (j3 i) := rfl; omega
  have mZ : K.m (k3 i) = K.Qs - c.L (k3 i) := by
    have := K.L_sub_Qs (k3 i); have e : K.L (k3 i) = c.L (k3 i) := rfl; omega
  have hv : ((v.toNat : ℕ) : ℤ) <
      K.Qs - (K.V N (j3 i)).min' ⟨_, hyV⟩ - (K.V N (k3 i)).min' ⟨_, hzV⟩ := by
    rw [Int.toNat_of_nonneg hv0]
    rcases hmin' with e | e <;> omega
  have main := K.seam7_config N hn i ⟨_, hyV⟩ ⟨_, hzV⟩ _ hv
  rw [Int.toNat_of_nonneg hv0] at main
  simp only [Config.cc, cnt]
  linarith

/-- The window and size facts at a negative lift. -/
theorem neg_facts (c : HalfAI.LiftCfg p) {N : ℤ} (hf : CutFacts c N) (hq : 16 * |c.q| ≤ N)
    (hq0 : c.q ≤ -1) (hD : ∀ i, 0 ≤ c.toConfig.D i) :
    c.toConfig.Window N ∧ (∀ i, 1 ≤ c.toConfig.m i) ∧
      (∀ i, ∀ s ∈ c.toConfig.FF N i, s ≤ N) := by
  set K := c.toConfig with hK
  have hN := hf.N_pos; have hNp := hf.Np
  have l0 := hf.L_lo 0; have l1 := hf.L_lo 1; have l2 := hf.L_lo 2
  have u0 := hf.L_hi 0; have u1 := hf.L_hi 1; have u2 := hf.L_hi 2
  have hq1 : -N ≤ 16 * c.q := by have := neg_abs_le c.q; linarith
  have hm : ∀ i, 1 ≤ K.m i ∧ K.m i ≤ N := by
    intro i
    have := hD i
    simp only [Config.m, Config.D, hK, HalfAI.LiftCfg.toConfig] at this ⊢
    fin_cases i <;> simp only [j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd] at * <;> omega
  refine ⟨⟨fun i => (hm i).2, ?_⟩, fun i => (hm i).1, fun i s hs => ?_⟩
  · simp only [Config.Qs, hK, HalfAI.LiftCfg.toConfig]; omega
  · obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.1 hs
    have := H_small c hf _ v hv; have := H_small c hf _ w hw; omega

/-- `e = p − 4r − 9` is even. -/
theorem esum_even (K : Config p) (hp : p ≠ 2) : (K.e 0 + K.e 1 + K.e 2) % 2 = 0 := by
  have ho : (p : ℤ) % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp
    · omega
  simp only [Config.e, Config.r]; omega

/-- The inputs of Step 1 for a labelling `(a, b, c)`. -/
theorem ax_of [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (hq0 : c.q ≤ -1) {a b d : Fin 3} (hab : a ≠ b) (hbd : b ≠ d)
    (had : a ≠ d) :
    let K := c.toConfig
    SeamStep1.Ax (K.H N a) (K.H N b) (K.H N d) (K.t N a) (K.t N b) (K.t N d) (K.m a) (K.m b) (K.m d)
      (K.P N a) (K.P N b) (K.P N d) (K.d N a) (K.d N b) (K.d N d) (K.e a) (K.e b) (K.e d) (-1 - c.q) := by
  intro K
  have hn : 0 ≤ N := hf.N_pos.le
  have hD := D_nonneg h c hl
  obtain ⟨hw, hm1, hsum⟩ := neg_facts c hf hq hq0 hD
  have side : ∀ i, (0 : ℤ) ∈ K.H N i ∧ (∀ w ∈ K.H N i, 0 ≤ w) ∧ K.t N i ∈ K.H N i ∧
      ∀ w ∈ K.H N i, w ≤ K.t N i := fun i =>
    ⟨Config.zero_mem_H hn i, fun w hw => Config.H_nonneg hw, Config.t_mem hn i,
      fun w hw => Config.le_t hw⟩
  have nm : ∀ {i j l : Fin 3}, i ≠ j → j ≠ l → i ≠ l → K.m i ∉ K.H N j + K.H N l := by
    intro i j l h1 h2 h3; rw [← K.FF_eq N h1 h2 h3]; exact K.m_nmem N i
  have up : ∀ {i j l : Fin 3}, i ≠ j → j ≠ l → i ≠ l → ups (K.H N j) (K.H N l) (K.m i) ≤ K.P N i := by
    intro i j l h1 h2 h3
    have := K.ups_le_P i (le_trans zero_le_one (hm1 i)) (hsum i)
    rcases others h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rw [ups_comm]; exact this
  have idm : ∀ {i j l : Fin 3}, i ≠ j → j ≠ l → i ≠ l → K.m i = ((K.H N a).card + (K.H N b).card +
      (K.H N d).card : ℤ) + (K.H N i).card - 2 - (-1 - c.q) - (K.P N a + K.P N b + K.P N d) -
      K.P N i - K.e i - K.d N j - K.d N l := by
    intro i j l h1 h2 h3
    have e1 := K.m_identity hw i
    have e2 := sum3 (fun i => ((K.H N i).card : ℤ)) hab hbd had
    have e3 := sum3 (fun i => K.P N i) hab hbd had
    simp only [Config.U, Config.Ptot, Config.h] at e1
    have e4 : K.d N (j3 i) + K.d N (k3 i) = K.d N j + K.d N l := by
      rcases others h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    have : K.q = c.q := rfl
    linarith
  have pth : ∀ {i j l : Fin 3}, i ≠ j → j ≠ l → i ≠ l → ∀ v : ℤ, 0 ≤ v →
      v ≤ K.t N i - (K.t N l + K.t N i + 1 - K.m j) → v ≤ K.t N i - (K.t N i + K.t N j + 1 - K.m l) →
      2 * ((K.H N i).card : ℤ) - 2 - K.d N i ≤ v + 2 * cnt (K.H N i) v := by
    intro i j l h1 h2 h3 v hv0 hv1 hv2
    have ej := K.aa_eq N h2 (Ne.symm h3) (Ne.symm h1)
    have el := K.aa_eq N (Ne.symm h3) h1 (Ne.symm h2)
    have hp := path_gen h hr c hl hf hq i v hv0
    rcases others h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp (by rw [ej]; linarith) (by rw [el]; linarith)
    · exact hp (by rw [el]; linarith) (by rw [ej]; linarith)
  have hp2 : p ≠ 2 := by have := hf.Np; have := hf.N_pos; omega
  exact ⟨side a, side b, side d, hm1 a, hm1 b, hm1 d, nm hab hbd had, nm hab.symm had hbd,
    nm had.symm hab hbd.symm, up hab hbd had, up hab.symm had hbd, up had.symm hab hbd.symm,
    by unfold Config.P; positivity, by unfold Config.P; positivity, by unfold Config.P; positivity,
    Config.d_nonneg _ _, Config.d_nonneg _ _, Config.d_nonneg _ _,
    e_nonneg h c hl a, e_nonneg h c hl b, e_nonneg h c hl d, by omega,
    by have := esum_even K hp2; have := sum3 K.e hab hbd had; omega,
    idm hab hbd had, idm hab.symm had hbd, idm had.symm hab hbd.symm,
    pth hab hbd had,
    fun v h0 h1 h2 => pth hab.symm had hbd v h0 (by linarith) (by linarith),
    fun v h0 h1 h2 => pth had.symm hab hbd.symm v h0 (by linarith) (by linarith)⟩

/-- **Proposition w8b-seam, Step 1**: at a negative lift every `α_X ≤ 0`. -/
theorem alpha_nonpos [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (hq0 : c.q ≤ -1) (i : Fin 3) : c.toConfig.aa N i ≤ 0 := by
  set K := c.toConfig with hK
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image univ (fun i => K.aa N i) univ_nonempty
  have hb : a ≠ j3 a := by fin_cases a <;> decide
  have hd : j3 a ≠ k3 a := by fin_cases a <;> decide
  have hbd : a ≠ k3 a := by fin_cases a <;> decide
  suffices K.aa N a ≤ 0 from le_trans (ha i (mem_univ _)) this
  rcases le_total (K.aa N (k3 a)) (K.aa N (j3 a)) with e | e
  · have ax := ax_of h hr c hl hf hq hq0 hb hd hbd
    have e1 := K.aa_eq N hb hd hbd
    have e2 := K.aa_eq N hb.symm hbd hd
    have e3 := K.aa_eq N hbd.symm hb hd.symm
    have s1 := SeamStep1.step1 ax (by have := ha (j3 a) (mem_univ _); linarith)
      (by linarith)
    linarith
  · have ax := ax_of h hr c hl hf hq hq0 hbd hd.symm hb
    have e1 := K.aa_eq N hbd hd.symm hb
    have e2 := K.aa_eq N hbd.symm hb hd.symm
    have e3 := K.aa_eq N hb.symm hbd hd
    have s1 := SeamStep1.step1 ax (by have := ha (k3 a) (mem_univ _); linarith)
      (by linarith)
    linarith

/-- **Proposition w8b-seam, Step 2** (counting part): `ΣP = 0`, all `ψ_X ≥ 0`, and
`e + 3b + 2Σψ − Σα = 3` with `b = −1 − q`. -/
theorem step2 [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (hq0 : c.q ≤ -1) :
    let K := c.toConfig
    K.Ptot N = 0 ∧ (∀ i, 0 ≤ K.ss N i) ∧ (∀ i, K.aa N i ≤ 0) ∧
      (K.e 0 + K.e 1 + K.e 2) + 3 * (-1 - c.q) + 2 * (K.ss N 0 + K.ss N 1 + K.ss N 2) -
        (K.aa N 0 + K.aa N 1 + K.aa N 2) = 3 := by
  intro K
  have hn : 0 ≤ N := hf.N_pos.le
  have hal := alpha_nonpos h hr c hl hf hq hq0
  have hss : ∀ i, 0 ≤ K.ss N i := by
    intro i
    have := path_gen h hr c hl hf hq i (K.t N i) (Config.H_nonneg (Config.t_mem hn i))
      (by have := hal (j3 i); linarith) (by have := hal (k3 i); linarith)
    rw [cnt_top (fun w hw => Config.le_t hw)] at this
    simp only [Config.cc, Config.ss] at this ⊢; linarith
  obtain ⟨hw, -, -⟩ := neg_facts c hf hq hq0 (D_nonneg h c hl)
  have si := (K.sum_identity hw).1
  have e0 := e_nonneg h c hl 0; have e1 := e_nonneg h c hl 1; have e2 := e_nonneg h c hl 2
  have p0 : 0 ≤ K.P N 0 := by unfold Config.P; positivity
  have p1 : 0 ≤ K.P N 1 := by unfold Config.P; positivity
  have p2 : 0 ≤ K.P N 2 := by unfold Config.P; positivity
  have a0 := hal 0; have a1 := hal 1; have a2 := hal 2
  have s0 := hss 0; have s1 := hss 1; have s2 := hss 2
  have hq' : K.q = c.q := rfl
  have hP : K.Ptot N = 0 := by
    simp only [Config.Ptot] at si ⊢
    have : 4 * (K.P N 0 + K.P N 1 + K.P N 2) ≤ 3 := by
      have : 0 ≤ -1 - K.q := by omega
      linarith
    omega
  refine ⟨hP, hss, hal, ?_⟩
  simp only [Config.Ptot] at si hP
  rw [hq'] at si
  linarith

end BridgePlan.HalfB
