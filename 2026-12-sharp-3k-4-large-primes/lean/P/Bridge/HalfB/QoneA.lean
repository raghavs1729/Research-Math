import P.Bridge.HalfB.ChangedZ
import P.Bridge.HalfB.Ident
import P.Bridge.HalfB.Contact
import P.Bridge.HalfB.SeamNeg
import P.Bridge.HalfB.Tips

/-!
# Block `HalfB`: Lemma w8b-qone, changed trios of smaller excess (Steps 1 and 2)

w8b-s4.tex, proof of Lemma w8b-qone, "Admissible changed trios with smaller `r` are impossible",
Step 1 (`j_X ≤ 3`) and Step 2 (`j_X ≤ 1`). Here `lp i = 2 + j_i` is the least positive element of
side `i` (`1 ∉ S_i` as `q = 1`).
* `zs_card`, `zs_trioR`, `zs_avoids`: the residue trio `T^Δ`.
* `solved_smaller`: for `|Δ| ≤ 2` (and `Σ n ≥ 6`) the changed trio is admissible of smaller excess,
  hence solved (`Extremal.least`).
* `outcome_zs`: the outcome of Lemma w8b-cover for a solved `T^Δ`.
* `kill_two`: under `μ = ±2` a surviving contact is impossible.
* `step1`, `step2`.
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Qone

variable {p : ℕ} [Fact p.Prime]

/-- The least positive element of side `i`. -/
noncomputable def lp (K : Config p) (i : Fin 3) : ℤ :=
  if h : ((K.S i).filter (fun x => 0 < x)).Nonempty then ((K.S i).filter (fun x => 0 < x)).min' h
  else 0

/-- `1 ∉ S_i` (forbidden sum `0 + 0 + 1`). -/
theorem one_nmem {K : Config p} (hq : K.q = 1) (i : Fin 3) : (1 : ℤ) ∉ K.S i := by
  intro h1
  have z0 := K.zero_mem 0; have z1 := K.zero_mem 1; have z2 := K.zero_mem 2
  fin_cases i
  · exact K.avoid 1 h1 0 z1 0 z2 ⟨0, by rw [hq]; ring⟩
  · exact K.avoid 0 z0 1 h1 0 z2 ⟨0, by rw [hq]; ring⟩
  · exact K.avoid 0 z0 0 z1 1 h1 ⟨0, by rw [hq]; ring⟩

theorem lp_spec {K : Config p} {N : ℤ} (hQ : QCut K N) (i : Fin 3) :
    lp K i ∈ K.S i ∧ 2 ≤ lp K i ∧ ∀ x ∈ K.S i, 0 < x → lp K i ≤ x := by
  have hne : ((K.S i).filter (fun x => 0 < x)).Nonempty := by
    refine ⟨K.L i, mem_filter.2 ⟨K.L_mem i, ?_⟩⟩
    have := hQ.L_lo i; have := hQ.big; have := hQ.Np; omega
  have hm := min'_mem _ hne
  rw [mem_filter] at hm
  unfold lp; rw [dif_pos hne]
  refine ⟨hm.1, ?_, fun x hx hx0 => min'_le _ _ (mem_filter.2 ⟨hx, hx0⟩)⟩
  by_contra hlt
  have h1 : ((K.S i).filter (fun x => 0 < x)).min' hne = 1 := by omega
  rw [h1] at hm
  exact one_nmem hQ.q1 i hm.1

/-- The outcome of Lemma w8b-cover for a changed trio of excess `r'`. -/
def Outc (K : Config p) (N : ℤ) (del : Fin 3 → Bool) (r' : ℤ) : Prop :=
  (∀ i, ∀ u ∈ chg K N i (del i), ∀ u' ∈ chg K N i (del i),
      u - u' ≤ (chg K N i (del i)).card + r') ∨
    ((∀ i, ∀ u ∈ chg K N i (del i), ∀ u' ∈ chg K N i (del i),
      Cover.phi p u - Cover.phi p u' ≤ (chg K N i (del i)).card + r') ∧
     (∀ i j, i ≠ j → ∀ u ∈ chg K N i (del i), ∀ u' ∈ chg K N i (del i),
      ∀ v ∈ chg K N j (del j), ∀ v' ∈ chg K N j (del j), u + v = u' + v' →
        Cover.phi p u + Cover.phi p v = Cover.phi p u' + Cover.phi p v'))

section

variable {A B C : Finset (ZMod p)} {c : HalfAI.LiftCfg p} {N : ℤ}

/-- The data of the lift at `q = 1`. -/
theorem lift_data (hl : c.IsLiftOf (side A B C)) (hq : c.q = 1) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∃ t : Fin 3 → ZMod p,
      (∀ i, side A B C i = (c.S i).image (fun z : ℤ => d * (z : ZMod p) + t i)) ∧
      (1 : ZMod p) * d + t 0 + t 1 + t 2 = 0 := by
  obtain ⟨d, hd, t, hX, hs⟩ := hl
  refine ⟨d, hd, t, hX, ?_⟩
  rw [hq] at hs; push_cast at hs; exact hs

theorem delta_bd (r : ℤ) (X Y Z : Finset (ZMod p)) : 0 ≤ delta r X Y Z ∧ delta r X Y Z ≤ 1 := by
  unfold delta; split_ifs <;> norm_num

/-- Sizes of the changed trio. -/
theorem zs_trioR (hQ : QCut c.toConfig N) {d : ZMod p} (hd : d ≠ 0) (t : Fin 3 → ZMod p)
    (del : Fin 3 → Bool) :
    trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1) (ZS c.toConfig N d t del 2) =
      p - ((chg c.toConfig N 0 (del 0)).card + (chg c.toConfig N 1 (del 1)).card +
        (chg c.toConfig N 2 (del 2)).card : ℤ) := by
  simp only [trioR, card_ZS hQ hd]; ring

/-- The sides of `T` have at least `r + 3` elements. -/
theorem side_ge (h : Extremal A B C) (hl : c.IsLiftOf (side A B C)) (k : Fin 3) :
    trioR A B C + 3 ≤ (c.S k).card := by
  have := adm_side h.bad.1 k
  have := (delta_bd (trioR A B C) (side A B C k) (side A B C (j3 k)) (side A B C (k3 k))).1
  rw [card_side c hl k] at *; linarith

theorem trioR_eq (hl : c.IsLiftOf (side A B C)) :
    trioR A B C = p - ((c.S 0).card + (c.S 1).card + (c.S 2).card : ℤ) := by
  have h0 := card_side c hl 0; have h1 := card_side c hl 1; have h2 := card_side c hl 2
  simp only [side] at h0 h1 h2
  simp only [trioR, h0, h1, h2]; ring

/-- Sizes of a changed trio with `|Δ| ≤ 2`. -/
theorem sizes_smaller (h : Extremal A B C) (hl : c.IsLiftOf (side A B C))
    (hQ : QCut c.toConfig N) (del : Fin 3 → Bool) (hdel : ∃ i, del i = false) :
    p - ((chg c.toConfig N 0 (del 0)).card + (chg c.toConfig N 1 (del 1)).card +
        (chg c.toConfig N 2 (del 2)).card : ℤ) ≤ trioR A B C - 1 ∧
      ∀ k, trioR A B C + 3 ≤ (chg c.toConfig N k (del k)).card := by
  have hc := card_chg hQ
  have hr := trioR_eq hl
  have hb : ∀ i, (if del i = true then (1 : ℤ) else 0) ≤ 1 ∧ 0 ≤ (if del i = true then (1 : ℤ) else 0) :=
    fun i => by split_ifs <;> norm_num
  have c0 := hc 0 (del 0); have c1 := hc 1 (del 1); have c2 := hc 2 (del 2)
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
  obtain ⟨i, hi⟩ := hdel
  refine ⟨?_, fun k => ?_⟩
  · have hz : (if del i = true then (1 : ℤ) else 0) = 0 := by rw [hi]; rfl
    simp only [show ∀ i, c.toConfig.S i = c.S i from fun _ => rfl] at c0 c1 c2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] at hz <;>
      omega
  · have := side_ge h hl k; have := hc k (del k); have := hb k
    simp only [show ∀ i, c.toConfig.S i = c.S i from fun _ => rfl] at *
    omega

/-- **Admissible changed trios of smaller excess are solved.** -/
theorem solved_smaller (h : Extremal A B C) (hl : c.IsLiftOf (side A B C))
    (hQ : QCut c.toConfig N) {d : ZMod p} (hd : d ≠ 0) {t : Fin 3 → ZMod p}
    (ht : (1 : ZMod p) * d + t 0 + t 1 + t 2 = 0) (del : Fin 3 → Bool) (hdel : ∃ i, del i = false)
    (h5 : ∀ a ∈ chg c.toConfig N 0 (del 0), ∀ b ∈ chg c.toConfig N 1 (del 1),
      ∀ e ∈ chg c.toConfig N 2 (del 2), ¬ ((p : ℤ) ∣ a + b + e - 5)) :
    Solved (trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1) (ZS c.toConfig N d t del 2))
      (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1) (ZS c.toConfig N d t del 2) := by
  obtain ⟨hlt, hge⟩ := sizes_smaller h hl hQ del hdel
  have hR := zs_trioR hQ hd t del
  have hcard := card_ZS hQ hd t del
  have hne : ∀ i, (ZS c.toConfig N d t del i).Nonempty := fun i =>
    ⟨_, mem_image.2 ⟨_, mid_chg hQ i (del i), rfl⟩⟩
  have hadm : Admissible (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1)
      (ZS c.toConfig N d t del 2) := by
    refine ⟨hne 0, hne 1, hne 2, avoids_ZS hd t ht del h5, ?_, ?_, ?_⟩
    · have := (delta_bd (trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1)
        (ZS c.toConfig N d t del 2)) (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1)
        (ZS c.toConfig N d t del 2)).2
      have := hge 0; rw [hcard 0]; linarith
    · have := (delta_bd (trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1)
        (ZS c.toConfig N d t del 2)) (ZS c.toConfig N d t del 1) (ZS c.toConfig N d t del 0)
        (ZS c.toConfig N d t del 2)).2
      have := hge 1; rw [hcard 1]; linarith
    · have := (delta_bd (trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1)
        (ZS c.toConfig N d t del 2)) (ZS c.toConfig N d t del 2) (ZS c.toConfig N d t del 0)
        (ZS c.toConfig N d t del 1)).2
      have := hge 2; rw [hcard 2]; linarith
  by_contra hns
  have := h.least _ _ _ ⟨hadm, hns⟩
  linarith

/-- The outcome of Lemma w8b-cover for a solved changed trio. -/
theorem outcome_zs (hQ : QCut c.toConfig N) {d : ZMod p} (hd : d ≠ 0) (t : Fin 3 → ZMod p)
    (del : Fin 3 → Bool)
    (hsol : Solved (trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1)
      (ZS c.toConfig N d t del 2))
      (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1) (ZS c.toConfig N d t del 2))
    (hadm : ∀ k, trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1)
      (ZS c.toConfig N d t del 2) + 3 ≤ (chg c.toConfig N k (del k)).card) :
    Outc c.toConfig N del (trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1)
      (ZS c.toConfig N d t del 2)) := by
  obtain ⟨e, he, h0, h1, h2⟩ := hsol
  have hcard := card_ZS hQ hd t del
  have hed : e * d⁻¹ ≠ 0 := mul_ne_zero he (inv_ne_zero hd)
  have hcov : ∀ i, CoveredBy (e * d⁻¹) ((chg c.toConfig N i (del i)).card +
      trioR (ZS c.toConfig N d t del 0) (ZS c.toConfig N d t del 1) (ZS c.toConfig N d t del 2) + 1)
      ((chg c.toConfig N i (del i)).image (fun z : ℤ => (z : ZMod p))) := by
    intro i
    apply covered_int hd (τ := tt d t i)
    rw [← hcard i]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact outcome hQ del hed _ (zs_trioR hQ hd t del) hcov hadm

/-- **Under `μ = ±2` a surviving contact is impossible.** -/
theorem kill_two {K : Config p} (hQ : QCut K N) {del : Fin 3 → Bool} {r' : ℤ}
    (hb : ∀ i j, i ≠ j → ∀ u ∈ chg K N i (del i), ∀ u' ∈ chg K N i (del i),
      ∀ v ∈ chg K N j (del j), ∀ v' ∈ chg K N j (del j), u + v = u' + v' →
        Cover.phi p u + Cover.phi p v = Cover.phi p u' + Cover.phi p v')
    {Y Z : Fin 3} (hYZ : Y ≠ Z) {y0 z0 y1 z1 : ℤ}
    (hy0 : y0 ∈ K.S Y) (hz0 : z0 ∈ K.S Z) (hy1 : y1 ∈ K.S Y) (hz1 : z1 ∈ K.S Z)
    (cy0 : N < 16 * (K.L Y - y0)) (cz0 : N < 16 * (K.L Z - z0)) (hy1h : 16 * (K.L Y - y1) ≤ N)
    (cz1 : N < 16 * (K.L Z - z1)) (hs : y0 + z0 = y1 + z1) (hz1d : del Z = true → z1 ≠ 0) :
    False := by
  obtain ⟨m1, m2, m3, m4, b1, b2, b3, b4⟩ := contact_chg hQ (dY := del Y) (dZ := del Z) hy0 hz0 hy1
    hz1 cy0 cz0 hy1h cz1 hs hz1d
  have := hb Y Z hYZ _ m1 _ m3 _ m2 _ m4 (by linarith)
  unfold Cover.phi at this
  rw [if_pos b1, if_pos b2, if_neg (by omega), if_pos b4] at this
  have := hQ.big
  omega

/-- A contact in normal form: core points `y₀, z₀`, a high point `y₁` and a core point `z₁`. -/
theorem contact_nf [PlanHyps] (h : Extremal A B C) (hr : 1 ≤ trioR A B C) (hl : c.IsLiftOf (side A B C))
    (hf : CutFacts c N) {Y Z : Fin 3} (hYZ : Y ≠ Z) :
    ∃ Y' Z' : Fin 3, ((Y' = Y ∧ Z' = Z) ∨ (Y' = Z ∧ Z' = Y)) ∧
      ∃ y0 ∈ c.S Y', ∃ z0 ∈ c.S Z', ∃ y1 ∈ c.S Y', ∃ z1 ∈ c.S Z',
        N < 16 * (c.L Y' - y0) ∧ N < 16 * (c.L Z' - z0) ∧ 16 * (c.L Y' - y1) ≤ N ∧
        N < 16 * (c.L Z' - z1) ∧ y0 + z0 = y1 + z1 := by
  obtain ⟨y, hy, z, hz, y', hy', z', hz', hy0, hz0, hmix, he⟩ := contact h hr c hl hf Y Z hYZ
  unfold Hi at hy0 hz0 hmix
  by_cases hh : 16 * (c.L Y - y') ≤ N
  · exact ⟨Y, Z, Or.inl ⟨rfl, rfl⟩, y, hy, z, hz, y', hy', z', hz', by omega, by omega, hh,
      by have := hmix.1 hh; omega, he⟩
  · have h2 : 16 * (c.L Z - z') ≤ N := by
      by_contra h3; exact hh (hmix.2 h3)
    exact ⟨Z, Y, Or.inr ⟨rfl, rfl⟩, z, hz, y, hy, z', hz', y', hy', by omega, by omega, h2,
      by omega, by linarith⟩

end

end BridgePlan.HalfB.Qone
