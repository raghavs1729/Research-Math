import P.Bridge.HalfB.Pos
import P.Bridge.HalfB.Ident
import P.Bridge.HalfB.Contact
import P.Bridge.HalfB.Diams
import P.Bridge.HalfB.Endgame

/-!
# Block `HalfB`: from a clean cut to the cut notation; common tips of step one, no short set
(paper w8b-s4.tex, Lemma w8b-tips, first part)

* `cutHyp_of_facts`: `CutFacts` (consequences of `CleanCut k`, `k ≥ 16`), `D_X ≥ 0` (input (I1), from
  B1's `diam_pair` statement: `D_nonneg`), `0 ≤ q` and `16 q ≤ N` give `CutHyp` (Pos.lean).
* `card_T`: the uncoloured integers of the interior, `J ∖ (V_Z ∪ (Qs − V_Y))`, number `d_X`.
* `gap_count`: a red/blue sequence whose blue–red jumps are at least `h` has `h − 1` blanks.
* `d_ge`: with step-one tips (`CommonProg … 1`) and `Y, Z` long, a contact on `(Y, Z)` gives
  `d_X ≥ h_X − 1` (paper, "No short set", the claim; colours in high coordinates).
* `tips_allLong`: with step-one tips, all three sets long is impossible (the sum of the `D_X`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

section
variable {p : ℕ}

/-- `CleanCut k` with `k ≥ 16` bounds the lift: `16 |q| ≤ N`. -/
theorem clean_q {K : Config p} {k : ℕ} (hk : 16 ≤ k) {N : ℤ} (h : CleanCut k K N) :
    16 * |K.q| ≤ N := by
  obtain ⟨-, -, hW, -⟩ := h
  have hk' : (16 : ℤ) ≤ k := by exact_mod_cast hk
  have hq : |K.q| ≤ K.W := by
    unfold Config.W; have := abs_nonneg (K.E 0)
    have : 0 ≤ max |K.E 0| (max |K.E 1| |K.E 2|) := le_trans (abs_nonneg _) (le_max_left _ _)
    linarith
  have hW0 : 0 ≤ K.W := le_trans (abs_nonneg _) hq
  have := mul_le_mul_of_nonneg_right hk' hW0
  linarith

/-- From the clean-cut facts to the cut notation's hypotheses. -/
theorem cutHyp_of_facts (c : HalfAI.LiftCfg p) {N : ℤ} (hf : CutFacts c N)
    (hD : ∀ i, 0 ≤ c.toConfig.D i) (hq0 : 0 ≤ c.q) (hqN : 16 * c.q ≤ N) :
    c.toConfig.CutHyp N := by
  have hN := hf.N_pos; have hNp := hf.Np
  have l0 := hf.L_lo 0; have l1 := hf.L_lo 1; have l2 := hf.L_lo 2
  have u0 := hf.L_hi 0; have u1 := hf.L_hi 1; have u2 := hf.L_hi 2
  refine ⟨hN.le, hq0, hD, fun i => ?_, ?_, fun i v hv => ?_⟩
  · simp only [Config.D, HalfAI.LiftCfg.toConfig]
    fin_cases i <;> simp only [j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd] <;> omega
  · simp only [Config.Qs, HalfAI.LiftCfg.toConfig]; omega
  · rw [Config.mem_H, Config.mem_dfc] at hv
    obtain ⟨⟨hs, hv0, -⟩, hvN⟩ := hv
    simp only [HalfAI.LiftCfg.toConfig] at hs hvN ⊢
    by_cases hh : Hi c N i (c.L i - v)
    · unfold Hi at hh; omega
    · have := hf.core i _ hs hh
      have := hf.L_lo i
      omega

end

section
variable {p : ℕ} [Fact p.Prime]

/-- Input (I1) in a lift: `D_X ≥ 0` (B1 `diam_pair`, statement). -/
theorem D_nonneg [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) (i : Fin 3) : 0 ≤ c.toConfig.D i := by
  obtain ⟨d, hd, t, hX, -⟩ := hl
  have hdiam : ∀ j, DiamLE d (side A B C j) (c.L j).toNat := by
    intro j
    refine ⟨t j, (c.L j).toNat + 1, by push_cast; omega, ?_⟩
    rw [hX j]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    have hb := c.sub j z hz
    refine mem_image.2 ⟨z.toNat, mem_range.2 (by omega), ?_⟩
    have : ((z.toNat : ℕ) : ZMod p) = (z : ZMod p) := by
      have := Int.toNat_of_nonneg hb.1
      exact_mod_cast congrArg (fun u : ℤ => (u : ZMod p)) this
    rw [this]; ring
  have hp := diam_pair_any A B C h d hd (j3 i) (k3 i) (by fin_cases i <;> decide) _ _
    (hdiam (j3 i)) (hdiam (k3 i))
  have a1 := c.sub (j3 i) _ (c.L_mem (j3 i))
  have a2 := c.sub (k3 i) _ (c.L_mem (k3 i))
  simp only [Config.D, HalfAI.LiftCfg.toConfig]
  have e1 : ((c.L (j3 i)).toNat : ℤ) = c.L (j3 i) := Int.toNat_of_nonneg a1.1
  have e2 : ((c.L (k3 i)).toNat : ℤ) = c.L (k3 i) := Int.toNat_of_nonneg a2.1
  have : (p : ℤ) ≤ ((c.L (j3 i)).toNat : ℤ) + ((c.L (k3 i)).toNat : ℤ) := by exact_mod_cast hp
  omega

/-- Input (I9) in a lift: `e_X ≥ 0`. -/
theorem e_nonneg {A B C : Finset (ZMod p)} (h : Extremal A B C) (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) (i : Fin 3) : 0 ≤ c.toConfig.e i := by
  have ha := adm_side h.bad.1 i
  have hd : 0 ≤ delta (trioR A B C) (side A B C i) (side A B C (j3 i)) (side A B C (k3 i)) := by
    unfold delta; split_ifs <;> norm_num
  have h3 : ((side A B C i).card : ℤ) ≥ trioR A B C + 3 := by linarith
  rw [card_side c hl i, trioR_lift c hl] at h3
  simp only [Config.e, Config.x]
  simp only [HalfAI.LiftCfg.toConfig] at h3 ⊢
  omega

end

namespace Config

variable {p : ℕ} {K : Config p}

/-- The uncoloured integers of the interior number `d_X`. -/
theorem card_T (n : ℤ) (i : Fin 3) :
    (((K.J n) \ (K.V n (k3 i) ∪ (K.V n (j3 i)).image (fun w => K.Qs - w))).card : ℤ) = K.d n i := by
  have memV : ∀ {j : Fin 3} {w : ℤ}, w ∈ K.V n j ↔ w ∈ K.dfc j ∧ n + 1 ≤ w ∧ w ≤ K.Qs - n - 1 := by
    intro j w; simp only [V, J, mem_filter, mem_Icc]
  have hsub : (K.V n (k3 i) ∪ (K.V n (j3 i)).image (fun w => K.Qs - w)) ⊆ K.J n := by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · exact (mem_filter.1 hw).2
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
      have := (memV.1 hu).2
      simp only [J, mem_Icc]; omega
  have hdisj : Disjoint (K.V n (k3 i)) ((K.V n (j3 i)).image (fun w => K.Qs - w)) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hw'
    have hz := (K.mem_dfc.1 (memV.1 hw).1).1
    have hy := (K.mem_dfc.1 (memV.1 hu).1).1
    apply K.avoid_cyc i (by simpa using K.L_mem i) hy hz
    have hs := K.sumL i
    exact ⟨1, by linarith⟩
  have h1 := card_sdiff_add_card_inter (K.J n)
    (K.V n (k3 i) ∪ (K.V n (j3 i)).image (fun w => K.Qs - w))
  rw [inter_eq_right.2 hsub, card_union_of_disjoint hdisj,
    card_image_of_injective _ (sub_right_injective)] at h1
  unfold d; omega

/-- Between a blue `a` and a red `b ≥ a`, with every blue–red jump `≥ h`, at least `h − 1` blanks. -/
theorem gap_count (Zs Ys T : Finset ℤ) (a b h : ℤ) (hab : a ≤ b) (ha : a ∈ Zs) (hb : b ∈ Ys)
    (hcov : ∀ w, a ≤ w → w ≤ b → w ∉ Zs → w ∉ Ys → w ∈ T)
    (hrule : ∀ u ∈ Zs, ∀ v ∈ Ys, u ≤ v → h ≤ v - u) : h - 1 ≤ T.card := by
  have hne1 : (Zs.filter (fun u => a ≤ u ∧ u ≤ b)).Nonempty :=
    ⟨a, mem_filter.2 ⟨ha, le_rfl, hab⟩⟩
  set u := (Zs.filter (fun u => a ≤ u ∧ u ≤ b)).max' hne1 with hu
  have hum := max'_mem _ hne1
  rw [← hu] at hum
  obtain ⟨huZ, hu1, hu2⟩ := mem_filter.1 hum
  have hne2 : (Ys.filter (fun v => u ≤ v ∧ v ≤ b)).Nonempty :=
    ⟨b, mem_filter.2 ⟨hb, hu2, le_rfl⟩⟩
  set v := (Ys.filter (fun v => u ≤ v ∧ v ≤ b)).min' hne2 with hv
  have hvm := min'_mem _ hne2
  rw [← hv] at hvm
  obtain ⟨hvY, hv1, hv2⟩ := mem_filter.1 hvm
  have hgap := hrule u huZ v hvY hv1
  have hsub : Ioo u v ⊆ T := by
    intro w hw
    rw [mem_Ioo] at hw
    apply hcov w (by omega) (by omega)
    · intro hwZ
      have : w ≤ u := by rw [hu]; exact le_max' _ _ (mem_filter.2 ⟨hwZ, by omega, by omega⟩)
      omega
    · intro hwY
      have : v ≤ w := by rw [hv]; exact min'_le _ _ (mem_filter.2 ⟨hwY, by omega, by omega⟩)
      omega
  have := card_le_card hsub
  rw [Int.card_Ioo] at this
  omega

/-- Step-one tips: `H_X = [0, h_X − 1]`. -/
theorem mem_H_of_prog {n : ℤ} (hp : CommonProg K n 1) {i : Fin 3} {v : ℤ} :
    v ∈ K.H n i ↔ 0 ≤ v ∧ v ≤ K.h n i - 1 := by
  rw [hp i v]; simp

/-- Step-one tips: `F_X = [0, h_Y + h_Z − 2]`. -/
theorem mem_FF_of_prog {n : ℤ} (hp : CommonProg K n 1) {i : Fin 3} {s : ℤ} (h0 : 0 ≤ s)
    (h1 : s ≤ K.h n (j3 i) + K.h n (k3 i) - 2) (hY : 1 ≤ K.h n (j3 i)) (hZ : 1 ≤ K.h n (k3 i)) :
    s ∈ K.FF n i := by
  refine mem_add.2 ⟨min s (K.h n (j3 i) - 1), (mem_H_of_prog hp).2 ⟨by omega, by omega⟩,
    s - min s (K.h n (j3 i) - 1), (mem_H_of_prog hp).2 ⟨by omega, by omega⟩, by ring⟩

theorem one_le_h {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) : 1 ≤ K.h n i := by
  unfold h; have := card_pos.2 ⟨_, zero_mem_H (K := K) hn i⟩; omega

theorem U_eq (n : ℤ) (i : Fin 3) : K.U n = K.h n i + K.h n (j3 i) + K.h n (k3 i) := by
  fin_cases i <;> simp [U, j3, k3] <;> ring

/-- With step-one tips a long set has `m_X ≥ h_Y + h_Z − 1`. -/
theorem m_ge_of_prog {n : ℤ} (hc : K.CutHyp n) (hp : CommonProg K n 1) (i : Fin 3)
    (hlong : K.q < K.D i) : K.h n (j3 i) + K.h n (k3 i) - 1 ≤ K.m i := by
  by_contra hlt
  push Not at hlt
  have hm : K.m i = K.D i - K.q := rfl
  have hmem := mem_FF_of_prog hp (i := i) (s := K.m i) (by omega) (by omega)
    (one_le_h hc.n_nn _) (one_le_h hc.n_nn _)
  exact FF_hole hmem (by simpa using K.zero_mem i)

/-- **Lemma w8b-tips, no short set.** With step-one tips and `d_X ≥ h_X − 1` for every `X`, the three
sets cannot all be long. -/
theorem tips_allLong {n : ℤ} (hc : K.CutHyp n) (hq1 : 1 ≤ K.q) (hp : CommonProg K n 1)
    (hlong : ∀ i, K.q < K.D i) (hd : ∀ i, K.h n i - 1 ≤ K.d n i) (he : ∀ i, 0 ≤ K.e i) :
    False := by
  have hm := fun i => m_ge_of_prog hc hp i (hlong i)
  have hD := fun i => D_identity hc i
  have hsg : ∀ i, 0 ≤ K.sg i := fun i => by
    have := card_JJ_sub_j hc.q_nn (j3 i)
    rw [k3_j3] at this; rw [← this]; positivity
  have hPp : ∀ i, 0 ≤ K.Pp n i := fun i => by unfold Pp; positivity
  have m0 := hm 0; have m1 := hm 1; have m2 := hm 2
  have D0 := hD 0; have D1 := hD 1; have D2 := hD 2
  have := hsg 0; have := hsg 1; have := hsg 2
  have := hPp 0; have := hPp 1; have := hPp 2
  have := hd 0; have := hd 1; have := hd 2
  have := he 0; have := he 1; have := he 2
  simp only [m, beta, Ap, U, j3, k3, Fin.isValue, Fin.reduceAdd] at *
  linarith

end Config

/-- The arithmetic of `d_ge` (case: the high summand of the contact is `z'`, with deficit `≤ hZ − 1`). -/
theorem tips_arith (p N Lx Ly Lz y z y' z' q hX hY hZ : ℤ) (hN : 0 < N) (hNp : 16 * N ≤ p)
    (lx : 32 * Lx + N ≥ 16 * p) (ly : 32 * Ly + N ≥ 16 * p) (lz : 32 * Lz + N ≥ 16 * p)
    (ux : 32 * Lx ≤ 16 * p + N) (uy : 32 * Ly ≤ 16 * p + N) (uz : 32 * Lz ≤ 16 * p + N)
    (cy : 64 * y ≤ 16 * p + N) (cz : 64 * z ≤ 16 * p + N) (hy' : 0 ≤ y') (he : y + z = y' + z')
    (hz1 : 16 * (Lz - z') ≤ N) (hz2 : Lz - z' ≤ hZ - 1)
    (hDY : q + hX + hZ - 1 ≤ Lz + Lx - p) (hDZ : q + hX + hY - 1 ≤ Lx + Ly - p) (hhX : 1 ≤ hX)
    (hhY : 1 ≤ hY) :
    N + 1 ≤ y ∧ N + 1 ≤ z ∧ hX ≤ (Lx + Ly + Lz - p - q - (Ly - y)) - (Lz - z) ∧
      N + 1 ≤ Lz - z ∧ Lz - z ≤ (Lx + Ly + Lz - p - q) - N - 1 ∧
      N + 1 ≤ (Lx + Ly + Lz - p - q) - (Ly - y) ∧
      (Lx + Ly + Lz - p - q) - (Ly - y) ≤ (Lx + Ly + Lz - p - q) - N - 1 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

section
variable {p : ℕ}

open Config in
/-- **Lemma w8b-tips, the claim of "No short set"**: with step-one tips, `Y = j3 i` and `Z = k3 i` long,
a contact on `(Y, Z)` gives `d_X ≥ h_X − 1`. In high coordinates: `a = L_Z − z` (`z` a core point of the
contact) lies in `V_Z`, `b = Qs − (L_Y − y)` has `Qs − b ∈ V_Y`, both in the interior, `b − a ≥ h_X`, and no
point of `V_Z` lies below a point of `Qs − V_Y` at a distance `< h_X` (`[0, h_X − 1] = H_X`). -/
theorem d_ge (c : HalfAI.LiftCfg p) {N : ℤ} (hf : CutFacts c N) (hp : CommonProg c.toConfig N 1)
    (i : Fin 3) (hcon : Contact c N (j3 i) (k3 i))
    (hY : c.toConfig.q + c.toConfig.h N i + c.toConfig.h N (k3 i) - 1 ≤ c.toConfig.D (j3 i))
    (hZ : c.toConfig.q + c.toConfig.h N i + c.toConfig.h N (j3 i) - 1 ≤ c.toConfig.D (k3 i)) :
    c.toConfig.h N i - 1 ≤ c.toConfig.d N i := by
  classical
  set K := c.toConfig with hK
  obtain ⟨y, hy, z, hz, y', hy', z', hz', hy0, hz0, hmix, he⟩ := hcon
  have hN := hf.N_pos; have hNp := hf.Np
  have l0 := hf.L_lo 0; have l1 := hf.L_lo 1; have l2 := hf.L_lo 2
  have u0 := hf.L_hi 0; have u1 := hf.L_hi 1; have u2 := hf.L_hi 2
  have cy := hf.core _ y hy hy0
  have cz := hf.core _ z hz hz0
  have by' := c.sub _ y' hy'
  have bz' := c.sub _ z' hz'
  have hhY := one_le_h (K := K) hN.le (j3 i)
  have hhZ := one_le_h (K := K) hN.le (k3 i)
  have hhX := one_le_h (K := K) hN.le i
  -- the high summand of the contact has deficit at most `h − 1`
  have hdef : ∀ j : Fin 3, ∀ s ∈ c.S j, Hi c N j s → c.L j - s ≤ K.h N j - 1 := by
    intro j s hs hhi
    have hb := c.sub j s hs
    unfold Hi at hhi
    have : c.L j - s ∈ K.H N j := by
      rw [Config.mem_H, Config.mem_dfc]
      exact ⟨⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hs, by linarith only [hb.2], by
        simp only [hK, HalfAI.LiftCfg.toConfig]; linarith only [hb.1]⟩,
        by linarith only [hhi, hb.2]⟩
    exact ((mem_H_of_prog hp).1 this).2
  have hQs : K.Qs = c.L 0 + c.L 1 + c.L 2 - p - c.q := rfl
  have hDY : K.D (j3 i) = c.L (k3 i) + c.L i - p := by
    simp only [Config.D, j3_k3, k3_j3, hK, HalfAI.LiftCfg.toConfig]
  have hDZ : K.D (k3 i) = c.L i + c.L (j3 i) - p := by
    simp only [Config.D, j3_k3', k3_k3, hK, HalfAI.LiftCfg.toConfig]
  have hsum : c.L i + c.L (j3 i) + c.L (k3 i) = c.L 0 + c.L 1 + c.L 2 := by
    fin_cases i <;> simp [j3, k3] <;> ring
  have hq : K.q = c.q := rfl
  -- both core points of the contact are large, and the jump is at least `h_X`
  have lY := hf.L_lo (j3 i); have uY := hf.L_hi (j3 i)
  have lZ := hf.L_lo (k3 i); have uZ := hf.L_hi (k3 i)
  have lX := hf.L_lo i; have uX := hf.L_hi i
  rw [hDY] at hY; rw [hDZ] at hZ
  rw [hq] at hY hZ
  have key : N + 1 ≤ y ∧ N + 1 ≤ z ∧
      K.h N i ≤ (K.Qs - (c.L (j3 i) - y)) - (c.L (k3 i) - z) ∧
      N + 1 ≤ c.L (k3 i) - z ∧ c.L (k3 i) - z ≤ K.Qs - N - 1 ∧
      N + 1 ≤ K.Qs - (c.L (j3 i) - y) ∧ K.Qs - (c.L (j3 i) - y) ≤ K.Qs - N - 1 := by
    rw [hQs, ← hsum]
    by_cases hz'h : Hi c N (k3 i) z'
    · have d1 := hdef _ z' hz' hz'h
      unfold Hi at hz'h
      exact tips_arith p N (c.L i) (c.L (j3 i)) (c.L (k3 i)) y z y' z' c.q _ _ _ hN hNp lX lY lZ
        uX uY uZ cy cz by'.1 he hz'h d1 hY hZ hhX hhY
    · have hy'h : Hi c N (j3 i) y' := hmix.2 hz'h
      have d1 := hdef _ y' hy' hy'h
      unfold Hi at hy'h
      have := tips_arith p N (c.L i) (c.L (k3 i)) (c.L (j3 i)) z y z' y' c.q _ _ _ hN hNp lX lZ lY
        uX uZ uY cz cy bz'.1 (by rw [add_comm, he, add_comm]) hy'h d1
        (by linarith only [hZ]) (by linarith only [hY]) hhX hhZ
      obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := this
      refine ⟨t2, t1, by linarith only [t3], by linarith only [t7], by linarith only [t6],
        by linarith only [t5], by linarith only [t4]⟩
  obtain ⟨hyN, hzN, hjump, ha1, ha2, hb1, hb2⟩ := key
  set a := c.L (k3 i) - z
  set b := K.Qs - (c.L (j3 i) - y)
  have hT := card_T (K := K) N i
  rw [← hT]
  refine gap_count (K.dfc (k3 i)) ((K.dfc (j3 i)).image (fun w => K.Qs - w)) _ a b _
    (by linarith only [hjump, hhX])
    ?_ ?_ ?_ ?_
  · rw [Config.mem_dfc]
    have hb := c.sub _ z hz
    exact ⟨by simpa [a, hK, HalfAI.LiftCfg.toConfig] using hz, by linarith only [hb.2], by
      simp only [hK, HalfAI.LiftCfg.toConfig]; linarith only [hb.1]⟩
  · refine mem_image.2 ⟨c.L (j3 i) - y, ?_, rfl⟩
    rw [Config.mem_dfc]
    have hb := c.sub _ y hy
    exact ⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hy, by linarith only [hb.2], by
      simp only [hK, HalfAI.LiftCfg.toConfig]; linarith only [hb.1]⟩
  · intro w hw1 hw2 hwZ hwY
    simp only [mem_sdiff, mem_union, mem_image, not_or, not_exists, not_and]
    refine ⟨by simp only [Config.J, mem_Icc]; constructor <;> linarith only [hw1, hw2, ha1, hb2],
      fun hv => hwZ (mem_filter.1 hv).1,
      fun u hu he => hwY (mem_image.2 ⟨u, (mem_filter.1 hu).1, he⟩)⟩
  · intro u hu v hv huv
    obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
    by_contra hlt
    push Not at hlt
    have hmem : K.Qs - v' - u ∈ K.H N i :=
      (mem_H_of_prog hp).2 ⟨by linarith only [huv], by linarith only [hlt]⟩
    have hx := (K.mem_dfc.1 (K.mem_H.1 hmem).1).1
    have hyv := (K.mem_dfc.1 hv').1
    have hzu := (K.mem_dfc.1 hu).1
    apply K.avoid_cyc i hx hyv hzu
    have hs := K.sumL i
    exact ⟨1, by linarith⟩

end

end BridgePlan.HalfB
