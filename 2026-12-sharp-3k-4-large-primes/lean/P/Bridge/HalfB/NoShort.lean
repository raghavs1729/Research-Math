import P.Bridge.HalfB.NoShortA

/-!
# Block `HalfB`: **Proposition w8b-noshort** at a fixed prime

Paper w8b-s4.tex, Proposition w8b-noshort: on a lift of an extremal failure (`r ≥ 10`), a clean cut
`CleanCut k` (`k ≥ 16`) with `q ≥ 1` and no common-step progression tips, every set is long: `D_X > q`
(i.e. `m_X > 0`). The hypothesis "no common-step tips" is the one of `QoneFinite` and `QgeTwoFinite`
(it is Lemma w8b-tips; step one is `tips_one`).

Three short sets: the sum of Lemma w8b-pos (d) leaves two `θ` zero; counts `≥ 2` by Lemma w8b-pos (c);
common-step tips. One short set `X`: (w8b-ns2) twice makes the two long sets equal (`long_struct`,
`eq_of_parts`, `ident_false`). Two short sets: (w8b-ns2) and (d) give `θ_X = θ_Y = 0`, counts `≥ 2`,
common-step tips.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Config

section
variable {p : ℕ} {K : Config p}

theorem th_nonneg {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) : 0 ≤ K.th n i := by
  have := _root_.cauchy_davenport_add_of_linearOrder_isCancelAdd ⟨_, zero_mem_H (K := K) hn (j3 i)⟩
    ⟨_, zero_mem_H (K := K) hn (k3 i)⟩
  have h1 : 1 ≤ (K.H n (j3 i)).card := card_pos.2 ⟨_, zero_mem_H (K := K) hn (j3 i)⟩
  unfold th FF h; omega

theorem shortF {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) (hs : K.D i < K.q) :
    K.h n (j3 i) + K.h n (k3 i) - 1 + K.th n i ≤ K.q + 1 - K.s i + K.Pp n i := by
  have h1 := F_card_le hc i
  have h2 := card_JJ hc.q_nn i
  have hm : max (K.m i) 0 = 0 := max_eq_right (by simp only [m]; omega)
  rw [hm] at h1
  unfold th; omega

theorem longF {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) (hl : K.q < K.D i) :
    K.h n (j3 i) + K.h n (k3 i) - 1 + K.th n i ≤ K.D i + 1 - K.s i + K.Pp n i := by
  have h1 := F_card_le hc i
  have h2 := card_JJ hc.q_nn i
  have hm : max (K.m i) 0 = K.m i := max_eq_left (by simp only [m]; omega)
  rw [hm] at h1
  unfold th; simp only [m] at h1; omega

theorem two_zero (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c ≤ 1) :
    (a = 0 ∧ b = 0) ∨ (b = 0 ∧ c = 0) ∨ (c = 0 ∧ a = 0) := by omega

theorem counts_two (h0 h1 h2 : ℤ) (a0 : 1 ≤ h0) (a1 : 1 ≤ h1) (a2 : 1 ≤ h2)
    (b0 : h0 + h1 + h2 - 1 ≤ 3 * h0) (b1 : h0 + h1 + h2 - 1 ≤ 3 * h1)
    (hs : ¬ (h1 * h2 ≤ 2 ∧ h2 * h0 ≤ 2 ∧ h0 * h1 ≤ 2)) (b2 : h1 ≤ h2 ∨ h0 + h1 + h2 - 1 ≤ 3 * h2)
    (b3 : h0 ≤ h2 ∨ h0 + h1 + h2 - 1 ≤ 3 * h2) :
    2 ≤ h0 ∧ 2 ≤ h1 ∧ 2 ≤ h2 := by
  by_contra hn
  apply hs
  rcases (show (h0 = 1 ∧ h1 = 1 ∧ h2 = 1) ∨ (h0 = 1 ∧ h1 = 1 ∧ h2 = 2) ∨
      (h0 = 1 ∧ h1 = 2 ∧ h2 = 1) ∨ (h0 = 2 ∧ h1 = 1 ∧ h2 = 1) by omega) with
    ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;> subst e0 e1 e2 <;> norm_num

end

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
/-- **Proposition w8b-noshort.** -/
theorem noshort [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {k : ℕ} (hk : 16 ≤ k) {N : ℤ}
    (hcut : CleanCut k c.toConfig N) (hq1 : 1 ≤ c.q)
    (hnp : ∀ g ≥ 1, ¬ CommonProg c.toConfig N g) : ∀ i, c.q < c.toConfig.D i := by
  set K := c.toConfig with hK
  have hf := cutFacts hk hcut
  have hqN := clean_q hk hcut
  have hqa : |c.q| = c.q := abs_of_nonneg (by omega)
  have hc : K.CutHyp N := cutHyp_of_facts c hf (D_nonneg h c hl) (by omega)
    (by have : K.q = c.q := rfl; rw [this, hqa] at hqN; exact hqN)
  have he : ∀ l, 0 ≤ K.e l := e_nonneg h c hl
  have hq1' : 1 ≤ K.q := hq1
  have hn := hc.n_nn
  have hsmall : ¬ (K.h N 1 * K.h N 2 ≤ 2 ∧ K.h N 2 * K.h N 0 ≤ 2 ∧ K.h N 0 * K.h N 1 ≤ 2) := by
    rintro ⟨s0, s1, s2⟩
    exact small_counts_false h hr c hl hc (fun i => by fin_cases i <;> assumption)
  -- per-index facts
  have hb : ∀ l, 0 ≤ K.beta N l := fun l => by
    have := d_nonneg (K := K) N (j3 l); have := d_nonneg (K := K) N (k3 l); have := he l
    simp only [beta]; omega
  have hD := fun l => D_identity hc l
  have hth := fun l => th_nonneg (K := K) hn l
  have hsg := fun l => sg_nonneg hc l
  have hPp := fun l => Pp_nonneg (K := K) N l
  have hh := fun l => one_le_h (K := K) hn l
  have hne := fun l => D_ne_q (K := K) hn l
  have hU : K.U N = K.h N 0 + K.h N 1 + K.h N 2 := rfl
  have hAp : K.Ap N = K.Pp N 0 + K.Pp N 1 + K.Pp N 2 := rfl
  have hsgd : ∀ l, K.sg l = K.q + 1 - K.s (j3 l) - K.s (k3 l) := fun l => rfl
  intro i0
  by_contra hcon
  have hcon' : ¬ K.q < K.D i0 := hcon
  have hshort0 : K.D i0 < K.q := by have := hne i0; push Not at hcon'; omega
  -- the three patterns
  by_cases hall : ∀ l, K.D l < K.q
  · -- three short sets
    have sb := fun l => short_bound hc l (hall l)
    have s0 := sb 0; have s1 := sb 1; have s2 := sb 2
    simp only [beta, Ap, U, j3, k3, Fin.isValue, Fin.reduceAdd] at s0 s1 s2
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
    simp only [beta, j3, k3, Fin.isValue, Fin.reduceAdd] at b0 b1 b2
    have t0 := hth 0; have t1 := hth 1; have t2 := hth 2
    have p0 := hPp 0; have p1 := hPp 1; have p2 := hPp 2
    have hcnt := counts_two (K.h N 0) (K.h N 1) (K.h N 2) (hh 0) (hh 1) (hh 2) (by linarith)
      (by linarith) hsmall (Or.inr (by linarith)) (Or.inr (by linarith))
    have hc2 : ∀ l, 2 ≤ K.h N l := fun l => by fin_cases l <;> simp <;> omega
    rcases two_zero (K.th N 0) (K.th N 1) (K.th N 2) t0 t1 t2 (by linarith) with
      ⟨z1, z2⟩ | ⟨z1, z2⟩ | ⟨z1, z2⟩
    · obtain ⟨g, hg, hp⟩ := commonProg_of_theta hn 0 z1 z2 hc2; exact hnp g hg hp
    · obtain ⟨g, hg, hp⟩ := commonProg_of_theta hn 1 z1 z2 hc2; exact hnp g hg hp
    · obtain ⟨g, hg, hp⟩ := commonProg_of_theta hn 2 z1 z2 hc2; exact hnp g hg hp
  push Not at hall
  obtain ⟨l0, hl0⟩ := hall
  have hlong0 : K.q < K.D l0 := by have := hne l0; omega
  -- one short set: the two long sets are equal
  have one_short : ∀ i, K.D i < K.q → K.q < K.D (j3 i) → K.q < K.D (k3 i) → False := by
    intro i hX hY hZ
    have sX := shortF hc i hX
    have lY := longF hc (j3 i) hY
    have lZ := longF hc (k3 i) hZ
    rw [j3_k3, k3_j3] at lY
    rw [j3_k3', k3_k3] at lZ
    have dX := hD i; have dY := hD (j3 i); have dZ := hD (k3 i)
    rw [j3_k3, k3_j3] at dY
    rw [j3_k3', k3_k3] at dZ
    have gX := hsgd i; have gY := hsgd (j3 i); have gZ := hsgd (k3 i)
    rw [j3_k3, k3_j3] at gY
    rw [j3_k3', k3_k3] at gZ
    have hUi := U_eq (K := K) N i
    have bX := hb i; have bY := hb (j3 i); have bZ := hb (k3 i)
    have := hth i; have := hth (j3 i); have := hth (k3 i)
    have := hPp i; have := hPp (j3 i); have := hPp (k3 i)
    have := hsg i; have := hsg (j3 i); have := hsg (k3 i)
    have hApi : K.Ap N = K.Pp N i + K.Pp N (j3 i) + K.Pp N (k3 i) := by
      fin_cases i <;> simp [Ap, j3, k3] <;> ring
    -- all terms of (w8b-ns2) vanish
    have ehh : K.h N (j3 i) = K.h N (k3 i) := by linarith
    have ePY : K.Pp N (j3 i) = 0 := by linarith
    have ePZ : K.Pp N (k3 i) = 0 := by linarith
    have ebY : K.beta N (j3 i) = 0 := by linarith
    have ebZ : K.beta N (k3 i) = 0 := by linarith
    have etX : K.th N i = 0 := by linarith
    have etY : K.th N (j3 i) = 0 := by linarith
    have etZ : K.th N (k3 i) = 0 := by linarith
    -- equality in Lemma w8b-pos (b) for `Y` and `Z`
    have cY := card_JJ hc.q_nn (j3 i)
    have cZ := card_JJ hc.q_nn (k3 i)
    have eqY : ((K.FF N (j3 i)).card : ℤ) = K.m (j3 i) + (K.JJ (j3 i)).card := by
      have := F_card_le hc (j3 i)
      rw [max_eq_left (by simp only [m]; omega)] at this
      unfold th at etY; rw [j3_k3, k3_j3] at etY; simp only [m] at this ⊢; linarith
    have eqZ : ((K.FF N (k3 i)).card : ℤ) = K.m (k3 i) + (K.JJ (k3 i)).card := by
      have := F_card_le hc (k3 i)
      rw [max_eq_left (by simp only [m]; omega)] at this
      unfold th at etZ; rw [j3_k3', k3_k3] at etZ; simp only [m] at this ⊢; linarith
    obtain ⟨mY, leY, chY⟩ := long_struct hc (j3 i) hY ePY eqY
    obtain ⟨mZ, leZ, chZ⟩ := long_struct hc (k3 i) hZ ePZ eqZ
    -- `H_Y = H_Z`
    have hHH : ∀ v, v ∈ K.H N (j3 i) ↔ v ∈ K.H N (k3 i) := by
      rcases (show K.h N (j3 i) = 1 ∨ 2 ≤ K.h N (j3 i) by have := hh (j3 i); omega) with e1 | e2
      · have e1' : K.h N (k3 i) = 1 := by omega
        have s1 : K.H N (j3 i) = {0} := by
          unfold Config.h at e1
          obtain ⟨a, ha⟩ := card_eq_one.1 (by exact_mod_cast e1 : (K.H N (j3 i)).card = 1)
          rw [ha]; have := zero_mem_H (K := K) hn (j3 i); rw [ha] at this
          rw [mem_singleton] at this; rw [this]
        have s2 : K.H N (k3 i) = {0} := by
          unfold Config.h at e1'
          obtain ⟨a, ha⟩ := card_eq_one.1 (by exact_mod_cast e1' : (K.H N (k3 i)).card = 1)
          rw [ha]; have := zero_mem_H (K := K) hn (k3 i); rw [ha] at this
          rw [mem_singleton] at this; rw [this]
        intro v; rw [s1, s2]
      · obtain ⟨d, hd, a1, a2⟩ := prog_of_theta hn i etX e2 (by omega)
        intro v; rw [a1, a2, ehh]
    have hFF : K.FF N (j3 i) = K.FF N (k3 i) := by
      unfold FF
      rw [j3_k3, k3_j3, j3_k3', k3_k3]
      have : K.H N (k3 i) = K.H N (j3 i) := by ext v; exact (hHH v).symm
      rw [this, add_comm]
    have hDD : K.D (j3 i) = K.D (k3 i) := by
      have a := leZ _ (hFF ▸ mY); have b := leY _ (hFF.symm ▸ mZ); omega
    have hLL : K.L (j3 i) = K.L (k3 i) := by
      have e1 : K.D (j3 i) = K.L (k3 i) + K.L i - p := by simp only [D, j3_k3, k3_j3]
      have e2 : K.D (k3 i) = K.L i + K.L (j3 i) - p := by simp only [D, j3_k3', k3_k3]
      omega
    have hlow : ∀ v, 0 ≤ v → v ≤ K.q → (v ∈ K.S (j3 i) ↔ v ∈ K.S (j3 (j3 i))) := by
      intro v h0 hv
      rw [j3_k3]
      have kY := chY (K.q - v); have kZ := chZ (K.q - v)
      have mY' : K.q - v ∈ K.JJ (j3 i) ↔ v ∉ K.S (j3 i) := by
        simp only [JJ, mem_filter, mem_Icc, sub_sub_cancel]
        exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
      have mZ' : K.q - v ∈ K.JJ (k3 i) ↔ v ∉ K.S (k3 i) := by
        simp only [JJ, mem_filter, mem_Icc, sub_sub_cancel]
        exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
      rw [mY'] at kY; rw [mZ'] at kZ; rw [hFF, hDD] at kY
      constructor
      · intro a; by_contra b
        exact (kY.2 ⟨by omega, by omega, (kZ.1 b).2.2⟩) a
      · intro a; by_contra b
        exact (kZ.2 ⟨by omega, by omega, (kY.1 b).2.2⟩) a
    -- `d = 0`
    have hd0 := fun l => d_nonneg (K := K) N l
    have dXz : K.d N i = 0 := by
      have := hd0 i; have := hd0 (j3 i); have := hd0 (k3 i); have := he (j3 i)
      simp only [beta, j3_k3, k3_j3] at ebY; omega
    have dYz : K.d N (j3 i) = 0 := by
      have := hd0 i; have := hd0 (j3 i); have := hd0 (k3 i); have := he (k3 i)
      simp only [beta, j3_k3', k3_k3] at ebZ; omega
    have dZz : K.d N (k3 i) = 0 := by
      have := hd0 i; have := hd0 (j3 i); have := hd0 (k3 i); have := he (j3 i)
      simp only [beta, j3_k3, k3_j3] at ebY; omega
    have eY : K.e (j3 i) = 0 := by
      have := hd0 i; have := hd0 (k3 i); have := he (j3 i)
      simp only [beta, j3_k3, k3_j3] at ebY; omega
    have heq := eq_of_parts hc (j3 i) (by rw [j3_k3]; exact hLL) hlow ePY (by rw [j3_k3]; exact ePZ)
      (fun w hw => V_eq_of_d0 (j3 i) dYz (by rw [j3_k3]; exact dZz) hw)
      (fun v => by rw [j3_k3]; exact hHH v)
    apply ident_false h (by omega) c hl (i := j3 i) (j := j3 (j3 i)) (by fin_cases i <;> decide) heq
    left
    rw [trioR_lift c hl]
    have : K.x (j3 i) = K.r + 3 := by simp only [e] at eY; omega
    exact this
  -- two short sets `X = i`, `Y = j3 i`, the long `Z = k3 i`
  have two_short : ∀ i, K.D i < K.q → K.D (j3 i) < K.q → K.q < K.D (k3 i) → False := by
    intro i hX hY hZ
    have sX := shortF hc i hX
    have sY := shortF hc (j3 i) hY
    rw [j3_k3, k3_j3] at sY
    have lZ := longF hc (k3 i) hZ
    rw [j3_k3', k3_k3] at lZ
    have bdX := short_bound hc i hX
    have bdY := short_bound hc (j3 i) hY
    have dZ := hD (k3 i)
    rw [j3_k3', k3_k3] at dZ
    have gX := hsgd i; have gY := hsgd (j3 i); have gZ := hsgd (k3 i)
    rw [j3_k3, k3_j3] at gY
    rw [j3_k3', k3_k3] at gZ
    have hUi := U_eq (K := K) N i
    have bX := hb i; have bY := hb (j3 i); have bZ := hb (k3 i)
    have := hth i; have := hth (j3 i); have := hth (k3 i)
    have := hPp i; have := hPp (j3 i); have := hPp (k3 i)
    have := hsg i; have := hsg (j3 i); have := hsg (k3 i)
    have hApi : K.Ap N = K.Pp N i + K.Pp N (j3 i) + K.Pp N (k3 i) := by
      fin_cases i <;> simp [Ap, j3, k3] <;> ring
    have etX : K.th N i = 0 := by linarith
    have etY : K.th N (j3 i) = 0 := by linarith
    have c1 : K.h N (j3 i) ≤ K.h N (k3 i) := by linarith
    have c2 : K.h N i ≤ K.h N (k3 i) := by linarith
    have hsmall' : ¬ (K.h N (j3 i) * K.h N (k3 i) ≤ 2 ∧ K.h N (k3 i) * K.h N i ≤ 2 ∧
        K.h N i * K.h N (j3 i) ≤ 2) := by
      rintro ⟨a, b, cc⟩; apply hsmall
      fin_cases i <;> simp only [j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceAdd] at a b cc ⊢ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    have hcnt := counts_two (K.h N i) (K.h N (j3 i)) (K.h N (k3 i)) (hh _) (hh _) (hh _)
      (by linarith) (by linarith) hsmall' (Or.inl c1) (Or.inl c2)
    have hc2 : ∀ l, 2 ≤ K.h N l := fun l => by
      fin_cases i <;> fin_cases l <;> simp only [j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceAdd] at hcnt ⊢ <;> omega
    obtain ⟨g, hg, hp⟩ := commonProg_of_theta hn i etX etY hc2
    exact hnp g hg hp
  -- the patterns with one or two short sets
  have hlt : ∀ l, K.D l < K.q ∨ K.q < K.D l := fun l => lt_or_gt_of_ne (hne l)
  rcases hlt 0 with a0 | a0 <;> rcases hlt 1 with a1 | a1 <;> rcases hlt 2 with a2 | a2
  · have : ∀ l, K.D l < K.q := fun l => by fin_cases l <;> assumption
    exact absurd (this l0) (by omega)
  · exact two_short 0 a0 a1 a2
  · exact two_short 2 a2 a0 a1
  · exact one_short 0 a0 a1 a2
  · exact two_short 1 a1 a2 a0
  · exact one_short 1 a1 a2 a0
  · exact one_short 2 a2 a0 a1
  · have : ∀ l, K.q < K.D l := fun l => by fin_cases l <;> assumption
    exact absurd (this i0) (by omega)

end BridgePlan.HalfB
