import P.Bridge.HalfB.QoneA

/-!
# Block `HalfB`: Lemma w8b-qone, Steps 1 and 2

w8b-s4.tex, proof of Lemma w8b-qone. With `lp i = 2 + j_i` the least positive element of side `i`:
* `smaller_outc`: a changed trio with `|Δ| ≤ 2` and `Σ n ≥ 6` gives the outcome of Lemma w8b-cover,
  with `ℓ_i + ℓ_j ≤ p − 1`.
* `step1`: `j_X ≤ 3` (`Δ = {X}`; under `μ = ±1` the two other sets are too long, under `μ = ±2` their
  contact survives).
* `step2`: `j_X ≤ 1` (`Δ = {X, Y}` with `Y` the set of the high summand of a contact of the two
  other sets).
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Qone

variable {p : ℕ} [Fact p.Prime]

section

variable {A B C : Finset (ZMod p)} {c : HalfAI.LiftCfg p} {N : ℤ}

theorem zero_chg' {K : Config p} {i : Fin 3} {del : Bool} (h : del = false) : (0 : ℤ) ∈ chg K N i del :=
  h ▸ zero_chg i

theorem lp_chg {K : Config p} (hQ : QCut K N) {i : Fin 3} (del : Bool) (hlp : lp K i ≤ (p : ℤ) / 8) :
    lp K i ∈ chg K N i del := by
  obtain ⟨h1, h2, -⟩ := lp_spec hQ i
  rw [mem_chg]
  exact ⟨fun _ => by omega, Or.inr ⟨lp K i, h1, by unfold ff; rw [if_pos hlp]⟩⟩

/-- The lower bounds `n_i` of the low elements. -/
theorem hn_lp {K : Config p} (hQ : QCut K N) (del : Fin 3 → Bool) :
    ∀ i, ∀ a ∈ K.S i, 0 ≤ a → a ≤ (p : ℤ) / 8 → (del i = true → a ≠ 0) →
      (if del i = true then lp K i else 0) ≤ a := by
  intro i a ha h0 _ hd
  split_ifs with h
  · exact (lp_spec hQ i).2.2 a ha (by have := hd h; omega)
  · exact h0

/-- **The outcome for `|Δ| ≤ 2`.** -/
theorem smaller_outc (h : Extremal A B C) (hl : c.IsLiftOf (side A B C)) (hQ : QCut c.toConfig N)
    (del : Fin 3 → Bool) (hdel : ∃ i, del i = false)
    (h6 : 6 ≤ (if del 0 = true then lp c.toConfig 0 else 0) +
      (if del 1 = true then lp c.toConfig 1 else 0) + (if del 2 = true then lp c.toConfig 2 else 0)) :
    ∃ r' : ℤ, Outc c.toConfig N del r' ∧ ∀ i j, i ≠ j →
      ((chg c.toConfig N i (del i)).card + (chg c.toConfig N j (del j)).card : ℤ) + 2 * r' ≤ p - 3 := by
  obtain ⟨d, hd, t, -, ht⟩ := lift_data hl hQ.q1
  have h5 := avoid5 hQ del (fun i => if del i = true then lp c.toConfig i else 0) (hn_lp hQ del) h6
  have hsol := solved_smaller h hl hQ hd ht del hdel h5
  obtain ⟨hlt, hge⟩ := sizes_smaller h hl hQ del hdel
  have hR := zs_trioR hQ hd t del
  have hadm : ∀ k, trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1)
      (ZS c.toConfig N d t del 2) + 3 ≤ (chg c.toConfig N k (del k)).card := by
    intro k; have := hge k; rw [hR]; omega
  refine ⟨_, outcome_zs hQ hd t del hsol hadm, fun i j hij => ?_⟩
  have a0 := hadm 0; have a1 := hadm 1; have a2 := hadm 2
  rw [hR] at a0 a1 a2 ⊢
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

/-- **Step 1**: `j_X ≤ 3`. -/
theorem step1 [PlanHyps] (h : Extremal A B C) (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C))
    (hf : CutFacts c N) (hQ : QCut c.toConfig N) (X : Fin 3) : lp c.toConfig X ≤ 5 := by
  by_contra hX
  push_neg at hX
  set del : Fin 3 → Bool := fun i => decide (i = X) with hdel
  have hd1 : del (j3 X) = false := by simp [hdel, j3]
  have hd2 : del (k3 X) = false := by simp [hdel, k3]
  have h6 : 6 ≤ (if del 0 = true then lp c.toConfig 0 else 0) +
      (if del 1 = true then lp c.toConfig 1 else 0) + (if del 2 = true then lp c.toConfig 2 else 0) := by
    fin_cases X <;> simp [hdel] at hX ⊢ <;> omega
  obtain ⟨r', ho, hpair⟩ := smaller_outc h hl hQ del ⟨j3 X, hd1⟩ h6
  have hne : j3 X ≠ k3 X := by fin_cases X <;> decide
  rcases ho with ha | hb
  · have e1 := ha (j3 X) _ (top_chg hQ (j3 X) (del (j3 X))) 0 (zero_chg' hd1)
    have e2 := ha (k3 X) _ (top_chg hQ (k3 X) (del (k3 X))) 0 (zero_chg' hd2)
    have e3 := hpair (j3 X) (k3 X) hne
    have hD := D_nonneg h c hl X
    simp only [Config.D] at hD
    have k1 : c.toConfig.L (j3 X) = c.L (j3 X) := rfl
    have k2 : c.toConfig.L (k3 X) = c.L (k3 X) := rfl
    omega
  · obtain ⟨Y, Z, hYZ, y0, hy0, z0, hz0, y1, hy1, z1, hz1, c1, c2, c3, c4, hs⟩ :=
      contact_nf h (by omega) hl hf hne
    have hdZ : del Z = false := by rcases hYZ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    have hYZ' : Y ≠ Z := by rcases hYZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
    exact kill_two (r' := r') hQ hb.2 hYZ' hy0 hz0 hy1 hz1 c1 c2 c3 c4 hs (fun h' => by rw [hdZ] at h'; cases h')

/-- **Step 2**: `j_X ≤ 1`. -/
theorem step2 [PlanHyps] (h : Extremal A B C) (hr : 10 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C))
    (hf : CutFacts c N) (hQ : QCut c.toConfig N) (X : Fin 3) : lp c.toConfig X ≤ 3 := by
  have h1 := step1 h hr hl hf hQ X
  by_contra hX
  push_neg at hX
  have hne : j3 X ≠ k3 X := by fin_cases X <;> decide
  obtain ⟨Y, Z, hYZ, y0, hy0, z0, hz0, y1, hy1, z1, hz1, c1, c2, c3, c4, hs⟩ :=
    contact_nf h (by omega) hl hf hne
  have hXY : X ≠ Y := by rcases hYZ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> fin_cases X <;> decide
  have hXZ : X ≠ Z := by rcases hYZ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> fin_cases X <;> decide
  have hYZ' : Y ≠ Z := by rcases hYZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
  set del : Fin 3 → Bool := fun i => decide (i = X ∨ i = Y) with hdel
  have hdX : del X = true := by simp [hdel]
  have hdY : del Y = true := by simp [hdel]
  have hdZ : del Z = false := by simp [hdel, hXZ.symm, hYZ'.symm]
  have lY := (lp_spec hQ Y).2.1
  have h6 : 6 ≤ (if del 0 = true then lp c.toConfig 0 else 0) +
      (if del 1 = true then lp c.toConfig 1 else 0) + (if del 2 = true then lp c.toConfig 2 else 0) := by
    have := sum3 (fun i => if del i = true then lp c.toConfig i else 0) hXY hYZ' hXZ
    simp only [hdX, hdY, hdZ, if_true] at this
    simp only [Bool.false_eq_true, if_false] at this
    omega
  obtain ⟨r', ho, hpair⟩ := smaller_outc h hl hQ del ⟨Z, hdZ⟩ h6
  rcases ho with ha | hb
  · have hb8 : lp c.toConfig X ≤ (p : ℤ) / 8 := by have := hQ.big; omega
    have e1 := ha X _ (top_chg hQ X (del X)) _ (lp_chg hQ (del X) hb8)
    have e2 := ha Z _ (top_chg hQ Z (del Z)) 0 (zero_chg' hdZ)
    have e3 := hpair X Z hXZ
    have hD := D_nonneg h c hl Y
    have hLL : c.toConfig.D Y = c.L X + c.L Z - p := by
      simp only [Config.D]
      rcases others hXY.symm hXZ hYZ' with ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [← e, ← e']; rfl
      · rw [← e, ← e']; simp only [HalfAI.LiftCfg.toConfig]; ring
    have k1 : c.toConfig.L X = c.L X := rfl
    have k2 : c.toConfig.L Z = c.L Z := rfl
    omega
  · exact kill_two (r' := r') hQ hb.2 hYZ' hy0 hz0 hy1 hz1 c1 c2 c3 c4 hs (fun h' => by rw [hdZ] at h'; cases h')

end

end BridgePlan.HalfB.Qone
