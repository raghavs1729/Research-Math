import P.Bridge.HalfB.TwoJ
import P.Bridge.HalfB.Wire

/-!
# Block `HalfB`: Lemma w8b-twosides, assembly

* `TS.qneg`: for `q < 0`, either the tips are common progression tips with a step `g ≥ 2`, or a
  contradiction: (c) two vanishing `θ` give common progression tips (`g = 1` is excluded by (a));
  otherwise `q = −1`, `ΣP = 0` and the counts are equal, and (d) makes `Y = Z`, against (I:adm)
  (`ident_false`).
* `twoSidesFin`: the statement `TwoSidesFin` of `Wire.lean` (case `q > 0`: `case_qpos`; `q ≠ 0`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity HalfAI

namespace Two

variable {p : ℕ} {c : LiftCfg p} {w : ℤ} {m : ℕ}

theorem ne_j3 (X : Fin 3) : X ≠ j3 X := by fin_cases X <;> decide
theorem ne_k3 (X : Fin 3) : X ≠ k3 X := by fin_cases X <;> decide
theorem j3_ne_k3 (X : Fin 3) : j3 X ≠ k3 X := by fin_cases X <;> decide
theorem cover3 (X V : Fin 3) : V = X ∨ V = j3 X ∨ V = k3 X := by
  fin_cases X <;> fin_cases V <;> simp [j3, k3]

/-- **Case (d)** concluded: `q = −1`, `ΣP = 0`, equal counts are impossible. -/
theorem TS.case_d [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) (hq : c.q < 0)
    {i j : Fin 3} (hij : i ≠ j) (hi : ∃ y, IsOut c w i y) (hj : ∃ y, IsOut c w j y)
    (hq1 : c.q = -1) (hP0 : ∀ V, c.toConfig.P (Out.tsN c w) V = 0)
    (hh : ∀ V, c.toConfig.h (Out.tsN c w) V = c.toConfig.h (Out.tsN c w) 0) : False := by
  have hF := hT.facts h hr hl hij hi hj
  have h2 := hF.h_two hq 0
  rcases Config.d_reduce hF.hw hF.hn hq1 hP0 hh h2 hF.bet0 hF.eps0 (fun V => e_nonneg h c hl V) hF.FN
    with hint | ⟨X, hYi, hZi, hd, hL, he⟩
  · exact hT.case_a h hr hl hq hij hi hj hint
  set hh0 := c.toConfig.h (Out.tsN c w) 0
  have hHYZ : c.toConfig.H (Out.tsN c w) (j3 X) = c.toConfig.H (Out.tsN c w) (k3 X) := by
    ext v; rw [hYi, hZi]
  have hV : ∀ u ∈ c.toConfig.J (Out.tsN c w), u ∈ c.toConfig.V (Out.tsN c w) (j3 X) ↔
      u ∈ c.toConfig.V (Out.tsN c w) (k3 X) := by
    by_cases hX : ∃ y, IsOut c w X y
    · exact hT.d1 h hl (ne_j3 X) (j3_ne_k3 X) (ne_k3 X) hX hHYZ (by rw [hd, hh]) (by rw [hd, hh])
    · have hiX : i ≠ X := fun e => hX (e ▸ hi)
      have hjX : j ≠ X := fun e => hX (e ▸ hj)
      have hY : ∃ y, IsOut c w (j3 X) y := by
        rcases cover3 X i with e | e | e
        · exact absurd e hiX
        · exact e ▸ hi
        · rcases cover3 X j with e' | e' | e'
          · exact absurd e' hjX
          · exact e' ▸ hj
          · exact absurd (e.trans e'.symm) hij
      have hZ : ∃ y, IsOut c w (k3 X) y := by
        rcases cover3 X i with e | e | e
        · exact absurd e hiX
        · rcases cover3 X j with e' | e' | e'
          · exact absurd e' hjX
          · exact absurd (e.trans e'.symm) hij
          · exact e' ▸ hj
        · exact e ▸ hi
      exact hT.d2 h hl (ne_j3 X) (j3_ne_k3 X) (ne_k3 X) hY hZ h2 hHYZ hYi (hh _) (hh _) (hd _) (hd _) hL
  have heq : c.S (j3 X) = c.S (k3 X) :=
    Config.eq_sides (K := c.toConfig) (n := Out.tsN c w) hL (hP0 _) (hP0 _) hV (fun v => by rw [hHYZ])
  apply ident_false h (by omega) c hl (j3_ne_k3 X) heq (Or.inl ?_)
  have hr' := trioR_lift c hl
  have : c.toConfig.e (j3 X) = c.toConfig.x (j3 X) - c.toConfig.r - 3 := rfl
  have hx : c.toConfig.x (j3 X) = (c.S (j3 X)).card := rfl
  omega

/-- **Lemma w8b-twosides, case `q < 0`**. -/
theorem TS.qneg [PlanHyps] [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C)) (hT : TS c w m) (hq : c.q < 0)
    {i j : Fin 3} (hij : i ≠ j) (hi : ∃ y, IsOut c w i y) (hj : ∃ y, IsOut c w j y) :
    ∃ g ≥ 2, CommonProg c.toConfig (Out.tsN c w) g := by
  have hF := hT.facts h hr hl hij hi hj
  have hq' : c.toConfig.q < 0 := hq
  obtain ⟨hq12, hP1, hq2P, -, hB, hoD⟩ :=
    c.toConfig.qneg_facts hF.hw hF.hn hq' hF.D0 hF.bet0 hF.lam0
  have th0 := fun V => th_nonneg (K := c.toConfig) hF.hn V
  have hP0 : ∀ V, 0 ≤ c.toConfig.P (Out.tsN c w) V := fun V => by unfold Config.P; positivity
  have hPt : c.toConfig.Ptot (Out.tsN c w) = c.toConfig.P (Out.tsN c w) 0 +
      c.toConfig.P (Out.tsN c w) 1 + c.toConfig.P (Out.tsN c w) 2 := rfl
  have hb := hF.bet0; have hla := hF.lam0
  have o0 := hoD 0; have o1 := hoD 1; have o2 := hoD 2
  simp only [j3, k3, Fin.isValue, Fin.reduceAdd] at o0 o1 o2
  have := th0 0; have := th0 1; have := th0 2; have := hb 0; have := hb 1; have := hb 2
  have := hla 0; have := hla 1; have := hla 2; have := hP0 0; have := hP0 1; have := hP0 2
  have key : (c.toConfig.th (Out.tsN c w) 0 = 0 ∧ c.toConfig.th (Out.tsN c w) 1 = 0) ∨
      (c.toConfig.th (Out.tsN c w) 1 = 0 ∧ c.toConfig.th (Out.tsN c w) 2 = 0) ∨
      (c.toConfig.th (Out.tsN c w) 2 = 0 ∧ c.toConfig.th (Out.tsN c w) 0 = 0) ∨
      (c.q = -1 ∧ c.toConfig.Ptot (Out.tsN c w) = 0 ∧
        c.toConfig.h (Out.tsN c w) 1 = c.toConfig.h (Out.tsN c w) 0 ∧
        c.toConfig.h (Out.tsN c w) 2 = c.toConfig.h (Out.tsN c w) 0) := by
    have e : c.toConfig.q = c.q := rfl
    omega
  have prog : ∀ X : Fin 3, c.toConfig.th (Out.tsN c w) X = 0 →
      c.toConfig.th (Out.tsN c w) (j3 X) = 0 → ∃ g ≥ 2, CommonProg c.toConfig (Out.tsN c w) g := by
    intro X a b
    obtain ⟨g, hg, hp⟩ := Config.commonProg_of_theta hF.hn X a b (fun l => hF.h_two hq l)
    rcases eq_or_lt_of_le hg with e | e
    · rw [← e] at hp; exact absurd (hT.case_a h hr hl hq hij hi hj hp) id
    · exact ⟨g, by omega, hp⟩
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨e1, e2, e3, e4⟩
  · exact prog 0 a b
  · exact prog 1 a b
  · exact prog 2 a b
  · exfalso
    refine hT.case_d h hr hl hq hij hi hj e1 (fun V => ?_) (fun V => ?_)
    · rcases cover3 0 V with rfl | rfl | rfl <;> (try simp only [j3, k3, Fin.isValue, Fin.reduceAdd]) <;> omega
    · rcases cover3 0 V with rfl | rfl | rfl <;> (try simp only [j3, k3, Fin.isValue, Fin.reduceAdd]) <;> omega

/-- **Lemma w8b-twosides** (finite form): with outliers on two sides, the tips through `tsN` are
common progression tips with a step `g ≥ 2`. -/
theorem twoSidesFin [PlanHyps] : Out.TwoSidesFin := by
  intro p _ A B C c w m h hl hr hm hg hw hs hout
  obtain ⟨i, j, hij, hi, hj⟩ := hout
  have hT : TS c w m := ⟨hg, hw, hm, hs⟩
  have hi' : ∃ y, IsOut c w i y := by obtain ⟨x, hx, h1, h2⟩ := hi; exact ⟨x, hx, h1, h2⟩
  have hj' : ∃ y, IsOut c w j y := by obtain ⟨x, hx, h1, h2⟩ := hj; exact ⟨x, hx, h1, h2⟩
  rcases lt_trichotomy c.q 0 with hq | hq | hq
  · exact hT.qneg h hr hl hq hij hi' hj'
  · exact absurd hq c.toConfig.q_ne_zero
  · exfalso
    have hF := hT.facts h hr hl hij hi' hj'
    have e : c.toConfig.q = c.q := rfl
    have hc : c.toConfig.CutHyp (Out.tsN c w) := ⟨hF.hn, by omega, hF.D0, hF.DN, hF.hw.2,
      fun V v hv => by have := hF.Hw V v hv; have := Config.H_nonneg hv; omega⟩
    refine c.toConfig.case_qpos hc (by omega) hF.bet0 hF.lam0 ?_ hF.F3
    by_contra hno
    push_neg at hno
    have h0 := hF.D0 0; have h1 := hF.D0 1; have h2 := hF.D0 2
    have a0 := hno 0; have a1 := hno 1; have a2 := hno 2
    have hsum : c.toConfig.D 0 + c.toConfig.D 1 + c.toConfig.D 2 =
        2 * (c.toConfig.L 0 + c.toConfig.L 1 + c.toConfig.L 2) - 3 * p := by
      simp only [Config.D, j3, k3, Fin.isValue, Fin.reduceAdd]; ring
    have hW := hT.W1
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have hp2 : (2 : ℤ) < p := by nlinarith
    rcases (Fact.out : p.Prime).eq_two_or_odd with h2' | hodd
    · omega
    · omega

end Two

end BridgePlan.HalfB
