import P.Bridge.HalfB.QoneC

/-!
# Block `HalfB`: Lemma w8b-qone, Step 3 (ii)

* `Mc`: the core maximum `M_X` (largest point with `16(L − x) > N`), with `p/8 < M_X ≤ p/4 + N/64`.
* `ii_arith`: the arithmetic of Step 3 (ii) under `μ = ±2` (`2M_U + z_U ≤ u + r + 2` for the two other
  sets against Lemma w8b-contact3 for `X` of maximal size).
* `step3ii`: `T^Δ` (all origins deleted) is not solved.
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Qone

variable {p : ℕ}

/-- The core maximum. -/
noncomputable def Mc (K : Config p) (N : ℤ) (i : Fin 3) : ℤ :=
  if h : ((K.S i).filter (fun x => N < 16 * (K.L i - x))).Nonempty then
    ((K.S i).filter (fun x => N < 16 * (K.L i - x))).max' h else 0

theorem Mc_spec {K : Config p} {N : ℤ} (hQ : QCut K N) (i : Fin 3) :
    Mc K N i ∈ K.S i ∧ N < 16 * (K.L i - Mc K N i) ∧
      (∀ x ∈ K.S i, N < 16 * (K.L i - x) → x ≤ Mc K N i) ∧ (p : ℤ) / 8 < Mc K N i ∧
      64 * Mc K N i ≤ 16 * p + N := by
  have hb := hQ.big; have hN := hQ.N64; have hNp := hQ.Np; have hl := hQ.L_lo i
  have hu := hQ.L_hi i
  set e : ℤ := 249 * (p : ℤ) / 1000
  have he : e ∈ (K.S i).filter (fun x => N < 16 * (K.L i - x)) :=
    mem_filter.2 ⟨hQ.full i e (by omega) (by omega), by omega⟩
  have hne : ((K.S i).filter (fun x => N < 16 * (K.L i - x))).Nonempty := ⟨e, he⟩
  have hm := max'_mem _ hne
  rw [mem_filter] at hm
  have hle := le_max' _ e he
  unfold Mc; rw [dif_pos hne]
  refine ⟨hm.1, hm.2, fun x hx h => le_max' _ x (mem_filter.2 ⟨hx, h⟩), by omega,
    hQ.core i _ hm.1 hm.2⟩

/-- The arithmetic of Step 3 (ii). -/
theorem ii_arith {p r xX xY xZ LX LY LZ tX tY tZ MY MZ lY lZ y z : ℤ}
    (hsum : xX + xY + xZ = p - r) (hxX : r + 3 ≤ xX) (hlY : lY ≤ 3) (hlZ : lZ ≤ 3)
    (aY : 2 * (MY + 1) - 2 * lY ≤ xY + r) (bY : 2 * (MY + 1) - (2 * (LY - tY + 2) - p) ≤ xY + r)
    (aZ : 2 * (MZ + 1) - 2 * lZ ≤ xZ + r) (bZ : 2 * (MZ + 1) - (2 * (LZ - tZ + 2) - p) ≤ xZ + r)
    (hy : LY - y ≤ MY) (hz : LZ - z ≤ MZ)
    (hc3 : tX + 3 - max (tZ + tX + 1 - (LZ + LX - p - 1)) (tX + tY + 1 - (LX + LY - p - 1)) ≤
      (LX + LY + LZ - p - 1) - y - z) : False := by
  rcases le_total (tZ + tX + 1 - (LZ + LX - p - 1)) (tX + tY + 1 - (LX + LY - p - 1)) with h | h
  · rw [max_eq_right h] at hc3; omega
  · rw [max_eq_left h] at hc3; omega

variable [Fact p.Prime]

section

variable {A B C : Finset (ZMod p)} {c : HalfAI.LiftCfg p} {N : ℤ}

theorem Mc_chg (hQ : QCut c.toConfig N) (i : Fin 3) (del : Bool) :
    Mc c.toConfig N i + 1 ∈ chg c.toConfig N i del := by
  obtain ⟨h1, h2, -, h4, -⟩ := Mc_spec hQ i
  rw [mem_chg]
  refine ⟨fun _ => by omega, Or.inr ⟨_, h1, ?_⟩⟩
  unfold ff; rw [if_neg (by omega), if_neg (by omega)]

theorem t_facts (hQ : QCut c.toConfig N) (hf : CutFacts c N) (i : Fin 3) :
    c.L i - c.toConfig.t N i ∈ c.S i ∧ 16 * c.toConfig.t N i ≤ N ∧ 0 ≤ c.toConfig.t N i ∧
      c.L i - c.toConfig.t N i + 2 ∈ chg c.toConfig N i true := by
  have hN := hQ.N64; have hb := hQ.big; have hNp := hQ.Np; have hl := hQ.L_lo i
  have ht := Config.t_mem (K := c.toConfig) (by omega : (0 : ℤ) ≤ N) i
  have h16 := H_small c hf i _ ht
  rw [Config.mem_H, Config.mem_dfc] at ht
  obtain ⟨⟨hs, h0, -⟩, -⟩ := ht
  have kL : c.toConfig.L i = c.L i := rfl
  rw [kL] at hs
  refine ⟨hs, h16, h0, ?_⟩
  rw [mem_chg]
  refine ⟨fun _ => by omega, Or.inr ⟨_, hs, ?_⟩⟩
  unfold ff; rw [if_neg (by omega), if_pos (by rw [kL]; omega)]

/-- **Step 3 (ii)**: `T^Δ` is not solved. -/
theorem step3ii [PlanHyps] (h : Extremal A B C) (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C))
    (hf : CutFacts c N) (hQ : QCut c.toConfig N) (hlp : ∀ i, lp c.toConfig i ≤ 3) {d : ZMod p}
    (hd : d ≠ 0) (t : Fin 3 → ZMod p)
    (hsol : Solved (trioR (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2)) (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2)) : False := by
  have hR := trioR_all hl hQ hd t
  have hcs := card_all hQ (c := c)
  have hge := side_ge h hl
  have hre := trioR_eq hl
  have hadm : ∀ k, trioR (ZS c.toConfig N d t allT 0) (ZS c.toConfig N d t allT 1)
      (ZS c.toConfig N d t allT 2) + 3 ≤ (chg c.toConfig N k (allT k)).card := by
    intro k; rw [hR]; simp only [allT]; rw [hcs k]; exact hge k
  have ho := outcome_zs hQ hd t allT hsol hadm
  rw [hR] at ho
  have hA : ∀ i, allT i = true := fun _ => rfl
  unfold Outc at ho; simp only [hA] at ho
  have hb8 := lp_le8 hQ (c := c)
  have g0 := hge 0; have g1 := hge 1; have g2 := hge 2
  have c0 := hcs 0; have c1 := hcs 1; have c2' := hcs 2
  rcases ho with ha | hb
  · have e0 := ha 0 _ (top_chg hQ 0 true) _ (lp_chg hQ true (hb8 0))
    have e1 := ha 1 _ (top_chg hQ 1 true) _ (lp_chg hQ true (hb8 1))
    have hD := D_nonneg h c hl 2
    simp only [Config.D, j3, k3] at hD
    have k0 : c.toConfig.L 0 = c.L 0 := rfl
    have k1 : c.toConfig.L 1 = c.L 1 := rfl
    have u0 := hlp 0; have u1 := hlp 1
    simp only [Fin.isValue, Fin.reduceAdd] at hD
    omega
  · -- a set of maximal size
    obtain ⟨X, -, hX⟩ := exists_max_image (univ : Finset (Fin 3)) (fun l => (c.S l).card)
      univ_nonempty
    have hqN : 16 * |c.q| ≤ N := by
      have hq : c.q = 1 := hQ.q1
      rw [hq]; have := hQ.N64; norm_num; omega
    obtain ⟨y, hy, z, hz, hc3⟩ := contact3 h hr c hl hf hqN X (hX _ (mem_univ _)) (hX _ (mem_univ _))
    -- the interior deficits are deficits of core points
    have core_of : ∀ {j : Fin 3} {w : ℤ}, w ∈ c.toConfig.V N j →
        c.L j - w ≤ Mc c.toConfig N j := by
      intro j w hw
      simp only [Config.V, Config.J, mem_filter, mem_Icc] at hw
      obtain ⟨hw1, hw2, -⟩ := hw
      rw [Config.mem_dfc] at hw1
      exact (Mc_spec hQ j).2.2.1 _ hw1.1 (by
        have kL : c.toConfig.L j = c.L j := rfl; rw [kL]; omega)
    have hy' := core_of hy; have hz' := core_of hz
    -- the lengths of `φ`
    have phis : ∀ U : Fin 3,
        2 * (Mc c.toConfig N U + 1) - 2 * lp c.toConfig U ≤ (c.S U).card + trioR A B C ∧
        2 * (Mc c.toConfig N U + 1) - (2 * (c.L U - c.toConfig.t N U + 2) - p) ≤
          (c.S U).card + trioR A B C := by
      intro U
      obtain ⟨-, -, -, m4, m5⟩ := Mc_spec hQ U
      obtain ⟨-, t2, t3, t4⟩ := t_facts hQ hf U
      have hb0 := hQ.big; have hN := hQ.N64; have hNp := hQ.Np; have hl0 := hQ.L_lo U
      have kL : c.toConfig.L U = c.L U := rfl
      have l2 := (lp_spec hQ U).2.1
      have f1 := hb.1 U _ (Mc_chg hQ U true) _ (lp_chg hQ true (hb8 U))
      have f2 := hb.1 U _ (Mc_chg hQ U true) _ t4
      rw [hcs U] at f1 f2
      unfold Cover.phi at f1 f2
      have q1 : 8 * (Mc c.toConfig N U + 1) ≤ 3 * (p : ℤ) := by omega
      have q2 : 8 * lp c.toConfig U ≤ 3 * (p : ℤ) := by have := hb8 U; omega
      have q3 : ¬ (8 * (c.L U - c.toConfig.t N U + 2) ≤ 3 * (p : ℤ)) := by omega
      rw [if_pos q1, if_pos q2] at f1
      rw [if_pos q1, if_neg q3] at f2
      exact ⟨f1, f2⟩
    -- the quantities of contact3
    have hQs : c.toConfig.Qs = c.L X + c.L (j3 X) + c.L (k3 X) - p - 1 := by
      simp only [Config.Qs, HalfAI.LiftCfg.toConfig]
      have := hQ.q1; simp only [HalfAI.LiftCfg.toConfig] at this; rw [this]
      fin_cases X <;> simp [j3, k3] <;> ring
    have hmY : c.toConfig.m (j3 X) = c.L (k3 X) + c.L X - p - 1 := by
      have := hQ.q1; simp only [HalfAI.LiftCfg.toConfig] at this
      simp only [Config.m, Config.D, HalfAI.LiftCfg.toConfig, this, Config.j3_k3, Config.k3_j3]
    have hmZ : c.toConfig.m (k3 X) = c.L X + c.L (j3 X) - p - 1 := by
      have := hQ.q1; simp only [HalfAI.LiftCfg.toConfig] at this
      simp only [Config.m, Config.D, HalfAI.LiftCfg.toConfig, this, Config.j3_k3', Config.k3_k3]
    have haY : c.toConfig.aa N (j3 X) =
        c.toConfig.t N (k3 X) + c.toConfig.t N X + 1 - c.toConfig.m (j3 X) := by
      simp only [Config.aa, Config.j3_k3, Config.k3_j3]
    have haZ : c.toConfig.aa N (k3 X) =
        c.toConfig.t N X + c.toConfig.t N (j3 X) + 1 - c.toConfig.m (k3 X) := by
      simp only [Config.aa, Config.j3_k3', Config.k3_k3]
    rw [haY, haZ, hmY, hmZ, hQs] at hc3
    have hsum := sum3 (fun l => ((c.S l).card : ℤ)) (a := X) (b := j3 X) (c := k3 X)
      (by fin_cases X <;> decide) (by fin_cases X <;> decide) (by fin_cases X <;> decide)
    obtain ⟨aY, bY⟩ := phis (j3 X)
    obtain ⟨aZ, bZ⟩ := phis (k3 X)
    exact ii_arith (p := p) (r := trioR A B C) (by rw [hsum]; linarith) (hge X) (hlp _) (hlp _)
      aY bY aZ bZ hy' hz' hc3

end

end BridgePlan.HalfB.Qone
