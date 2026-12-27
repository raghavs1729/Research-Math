import P.Bridge.Limit.Base
import P.Bridge.Limit.Fourier

/-!
# Block `Limit`: no simultaneous gain (3.1; LARGEPRIMES l.305–332, BALANCE (1))

`no_simultaneous_gain'` follows from two named
hypotheses, both theorems of the low-density library:

* `RemovalHyp`: the arithmetic removal lemma in `ℤ/p` (lowdensity `removal_zmod`,
  `LowDensity/LargePrime/Removal.lean`, with `η = 27 · triangleRemovalBound (κ/27) > 0`);
* `BalanceCoversHyp`: the finite criterion of BALANCE (1) with its covers: gains `≥ 3h+1` and losses
  `≤ h` give one direction in which every side `X` lies in a progression of `|X| + r + 2h + 1` terms,
  and all sizes are `≤ r + 4h` (lowdensity `Extremal.finite_criterion` gives the sizes; the covers in
  one direction are the intermediate `crit43_step4`/`crit43_zmod_cover` of
  `LowDensity/LargePrime/Criterion.lean`, applied in the direction of the solved new trio).

The finite step is `gain_step`; the passage to the sequence uses the diagonal `exists_diag` along the
fixed `Uf` (no subsequence).
-/

open Filter Topology LowDensity Finset

namespace BridgePlan

/-- lowdensity `removal_zmod`, restated. -/
def RemovalHyp : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ (p : ℕ) [Fact p.Prime] (A₁ A₂ A₃ : Finset (ZMod p)),
    (trip A₁ A₂ A₃ 0 : ℝ) < η * (p : ℝ) ^ 2 →
    ∃ D₁ D₂ D₃ : Finset (ZMod p), D₁ ⊆ A₁ ∧ D₂ ⊆ A₂ ∧ D₃ ⊆ A₃ ∧
      (D₁.card : ℝ) ≤ κ * p ∧ (D₂.card : ℝ) ≤ κ * p ∧ (D₃.card : ℝ) ≤ κ * p ∧
      Avoids (A₁ \ D₁) (A₂ \ D₂) (A₃ \ D₃)

/-- BALANCE (1) with covers in one direction (lowdensity `Criterion.lean`), restated. -/
def BalanceCoversHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C A' B' C' : Finset (ZMod p)) (h : ℕ), Extremal A B C →
    Avoids A' B' C' → (A \ A').card ≤ h → (B \ B').card ≤ h → (C \ C').card ≤ h →
    A.card + 3 * h + 1 ≤ A'.card → B.card + 3 * h + 1 ≤ B'.card → C.card + 3 * h + 1 ≤ C'.card →
    ∃ d : ZMod p, d ≠ 0 ∧
      CoveredBy d (A.card + trioR A B C + 2 * h + 1) A ∧
      CoveredBy d (B.card + trioR A B C + 2 * h + 1) B ∧
      CoveredBy d (C.card + trioR A B C + 2 * h + 1) C ∧
      (A.card : ℤ) ≤ trioR A B C + 4 * h ∧ (B.card : ℤ) ≤ trioR A B C + 4 * h ∧
      (C.card : ℤ) ≤ trioR A B C + 4 * h

section Finite

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem CoveredBy.mono {d : ZMod p} {L L' : ℤ} {X : Finset (ZMod p)} (h : CoveredBy d L X)
    (hL : L ≤ L') : CoveredBy d L' X := by
  obtain ⟨a, n, hn, hX⟩ := h
  exact ⟨a, n, hn.trans hL, hX⟩

omit [Fact p.Prime] in
theorem DiamLE.mono {d : ZMod p} {X : Finset (ZMod p)} {n m : ℕ} (h : DiamLE d X n) (hnm : n ≤ m) :
    DiamLE d X m :=
  CoveredBy.mono h (by linarith [(Nat.cast_le (α := ℤ)).2 hnm])

/-- `4r + 9 ≤ p` for an admissible trio. -/
theorem four_r_le {A B C : Finset (ZMod p)} (h : Admissible A B C) :
    4 * trioR A B C + 9 ≤ (p : ℤ) := by
  obtain ⟨-, -, -, -, cA, cB, cC⟩ := h
  have := delta_nonneg' (trioR A B C) A B C
  have := delta_nonneg' (trioR A B C) B A C
  have := delta_nonneg' (trioR A B C) C A B
  have hr : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  linarith

/-- An integer below a nonnegative real bound lies below its natural floor. -/
theorem int_le_natFloor {m : ℤ} {y : ℝ} (h : (m : ℝ) ≤ y) : m ≤ (⌊y⌋₊ : ℤ) := by
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (Nat.cast_nonneg _)
  · have e : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm.le
    have : m.toNat ≤ ⌊y⌋₊ := Nat.le_floor (by rw [e]; exact h)
    omega

/-- **The finite step of 3.1.** Supersets gaining `≥ c p` on each side whose zero triples are few
enough for removal at scale `κ ≤ c/5` force a common direction with all three diameters
`≤ (1/2 + 6κ) p`. -/
theorem gain_step (hB : BalanceCoversHyp) {c κ η : ℝ} (hκ : 0 < κ)
    (hκc : κ ≤ c / 5) (hη : ∀ (A₁ A₂ A₃ : Finset (ZMod p)),
      (trip A₁ A₂ A₃ 0 : ℝ) < η * (p : ℝ) ^ 2 →
      ∃ D₁ D₂ D₃ : Finset (ZMod p), D₁ ⊆ A₁ ∧ D₂ ⊆ A₂ ∧ D₃ ⊆ A₃ ∧
        (D₁.card : ℝ) ≤ κ * p ∧ (D₂.card : ℝ) ≤ κ * p ∧ (D₃.card : ℝ) ≤ κ * p ∧
        Avoids (A₁ \ D₁) (A₂ \ D₂) (A₃ \ D₃))
    {A B C A' B' C' : Finset (ZMod p)} (hE : Extremal A B C)
    (hsub : A ⊆ A' ∧ B ⊆ B' ∧ C ⊆ C')
    (hgain : c * p ≤ (A'.card : ℝ) - A.card ∧ c * p ≤ (B'.card : ℝ) - B.card ∧
      c * p ≤ (C'.card : ℝ) - C.card)
    (htrip : (trip A' B' C' 0 : ℝ) < η * (p : ℝ) ^ 2) (hp : 1 ≤ c / 5 * p) :
    ∃ d : ZMod p, d ≠ 0 ∧ DiamLE d A ⌊(1 / 2 + 6 * κ) * p⌋₊ ∧ DiamLE d B ⌊(1 / 2 + 6 * κ) * p⌋₊ ∧
      DiamLE d C ⌊(1 / 2 + 6 * κ) * p⌋₊ := by
  classical
  obtain ⟨D₁, D₂, D₃, -, -, -, c₁, c₂, c₃, hav⟩ := hη A' B' C' htrip
  set h : ℕ := ⌊κ * p⌋₊ with hh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hκp : 0 ≤ κ * p := by positivity
  have hhle : (h : ℝ) ≤ κ * p := Nat.floor_le hκp
  -- losses and gains for one side
  have side : ∀ (X X' D : Finset (ZMod p)), X ⊆ X' → (D.card : ℝ) ≤ κ * p →
      c * p ≤ (X'.card : ℝ) - X.card → (X \ (X' \ D)).card ≤ h ∧ X.card + 3 * h + 1 ≤ (X' \ D).card := by
    intro X X' D hXX' hD hg
    have hDh : D.card ≤ h := Nat.le_floor hD
    refine ⟨(card_le_card fun x hx => ?_).trans hDh, ?_⟩
    · by_contra hxD
      exact (mem_sdiff.1 hx).2 (mem_sdiff.2 ⟨hXX' (mem_sdiff.1 hx).1, hxD⟩)
    · have h1 := card_le_card_sdiff_add_card (s := X') (t := D)
      have h2 : (X'.card : ℝ) ≤ ((X' \ D).card : ℝ) + D.card := by exact_mod_cast h1
      have h3 : ((X.card + 3 * h + 1 : ℕ) : ℝ) ≤ ((X' \ D).card : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast h3
  obtain ⟨lA, gA⟩ := side A A' D₁ hsub.1 c₁ hgain.1
  obtain ⟨lB, gB⟩ := side B B' D₂ hsub.2.1 c₂ hgain.2.1
  obtain ⟨lC, gC⟩ := side C C' D₃ hsub.2.2 c₃ hgain.2.2
  obtain ⟨d, hd, cvA, cvB, cvC, sA, sB, sC⟩ := hB p A B C _ _ _ h hE hav lA lB lC gA gB gC
  have h4 := four_r_le hE.bad.1
  have bound : ∀ x : ℤ, x ≤ trioR A B C + 4 * h →
      x + trioR A B C + 2 * h ≤ (⌊(1 / 2 + 6 * κ) * p⌋₊ : ℤ) := by
    intro x hx
    apply int_le_natFloor
    have hx' : (x : ℝ) ≤ (trioR A B C : ℝ) + 4 * h := by exact_mod_cast hx
    have h4' : 4 * (trioR A B C : ℝ) + 9 ≤ p := by exact_mod_cast h4
    push_cast
    nlinarith
  refine ⟨d, hd, CoveredBy.mono cvA ?_, CoveredBy.mono cvB ?_, CoveredBy.mono cvC ?_⟩
  · linarith [bound _ sA]
  · linarith [bound _ sB]
  · linarith [bound _ sC]

end Finite

/-- The statement of `no_simultaneous_gain` (3.1), from removal and BALANCE (1) with covers. -/
theorem no_simultaneous_gain' (hR : RemovalHyp) (hB : BalanceCoversHyp) (F : FailSeq)
    (hHT : ¬ HalfTurn F) (c : ℝ) (hc : 0 < c)
    (A' B' C' : (n : ℕ) → Finset (ZMod (F.p n)))
    (hsub : ∀ n, F.A n ⊆ A' n ∧ F.B n ⊆ B' n ∧ F.C n ⊆ C' n)
    (hgain : ∀ᶠ n in Uf, c * F.p n ≤ ((A' n).card : ℝ) - (F.A n).card ∧
      c * F.p n ≤ ((B' n).card : ℝ) - (F.B n).card ∧ c * F.p n ≤ ((C' n).card : ℝ) - (F.C n).card)
    (htrip : LittleO (fun n => letI := F.fact n; (trip (A' n) (B' n) (C' n) 0 : ℝ))
      (fun n => (F.p n : ℝ) ^ 2)) :
    False := by
  classical
  -- the scale at stage `k`
  set κ : ℕ → ℝ := fun k => min (c / 5) (1 / (6 * (k + 1))) with hκdef
  have hκ0 : ∀ k, 0 < κ k := fun k => lt_min (by linarith) (by positivity)
  have hκc : ∀ k, κ k ≤ c / 5 := fun k => min_le_left _ _
  have hκ6 : ∀ k, 6 * κ k ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have := min_le_right (c / 5) (1 / (6 * ((k : ℝ) + 1)))
    have e : 6 * (1 / (6 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by field_simp
    simp only [hκdef]; linarith
  choose η hη0 hη using fun k => hR (κ k) (hκ0 k)
  -- conditions at stage `k`
  set P : ℕ → ℕ → Prop := fun k n =>
    (c * F.p n ≤ ((A' n).card : ℝ) - (F.A n).card ∧
      c * F.p n ≤ ((B' n).card : ℝ) - (F.B n).card ∧ c * F.p n ≤ ((C' n).card : ℝ) - (F.C n).card) ∧
    (letI := F.fact n; (trip (A' n) (B' n) (C' n) 0 : ℝ)) < η k * (F.p n : ℝ) ^ 2 ∧
    1 ≤ c / 5 * F.p n with hPdef
  have hP : ∀ k, ∀ᶠ n in Uf, P k n := by
    intro k
    have h1 := htrip (η k / 2) (by linarith [hη0 k])
    have h2 := F.tendsto_p.eventually (eventually_ge_atTop (5 / c))
    filter_upwards [hgain, h1, h2] with n hn1 hn2 hn3
    refine ⟨hn1, ?_, ?_⟩
    · have hp := F.p_pos n
      have : (0 : ℝ) < η k / 2 * (F.p n : ℝ) ^ 2 := by have := hη0 k; positivity
      rw [abs_of_nonneg (Nat.cast_nonneg _)] at hn2
      nlinarith [hη0 k]
    · rw [div_le_iff₀ hc] at hn3
      linarith
  obtain ⟨σ, hσ, hσP⟩ := exists_diag P hP
  -- the direction chosen at each index
  set good : (n : ℕ) → ZMod (F.p n) → Prop := fun n d => d ≠ 0 ∧ ∀ i : Fin 3,
    DiamLE (d) (F.X i n) ⌊(1 / 2 + 6 * κ (σ n)) * F.p n⌋₊ with hgood
  have hex : ∀ᶠ n in Uf, ∃ d, good n d := by
    filter_upwards [hσP] with n hn
    have := F.fact n
    obtain ⟨hg, ht, hp⟩ := hn (σ n) le_rfl
    obtain ⟨d, hd, dA, dB, dC⟩ := gain_step hB (hκ0 (σ n)) (hκc (σ n)) (hη (σ n) (F.p n))
      (F.extremal n) (hsub n) hg ht hp
    refine ⟨d, hd, fun i => ?_⟩
    fin_cases i
    · exact dA
    · exact dB
    · exact dC
  let d : (n : ℕ) → ZMod (F.p n) := fun n => if h : ∃ d, good n d then h.choose else 0
  have hd : ∀ᶠ n in Uf, good n (d n) := by
    filter_upwards [hex] with n hn
    simp only [d, dif_pos hn]
    exact hn.choose_spec
  apply hHT
  refine ⟨d, hd.mono fun n hn => hn.1, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  filter_upwards [hd, hσ K] with n hn hKn i
  refine DiamLE.mono (hn.2 i) (Nat.floor_le_floor ?_)
  have hp := F.p_pos n
  have h1 : 6 * κ (σ n) ≤ 1 / ((σ n : ℝ) + 1) := hκ6 (σ n)
  have h2 : 1 / ((σ n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hKn 1)
  nlinarith

end BridgePlan


/-!
# Block `Limit`: small shifts have few exits (3.2; LARGEPRIMES l.353–371)

`small_shift_exits'` follows from the hypotheses of
`no_simultaneous_gain'` (`RemovalHyp`, `BalanceCoversHyp`) and two more theorems of the low-density library:

* `RunExchangeHyp`: lowdensity `Extremal.run_exchange` (`LargePrime/Sizes.lean`) for every ordered
  pair of sides (lowdensity gets the other orders from `Extremal.rotate`, `Extremal.swap`);
* `LowDensityHyp`: lowdensity `trio_lowDensity_unconditional` (`MainZ.lean`): an admissible trio with
  `230 (r+3) ≤ p` is solved.

Proof (as in the source): Fourier inversion bounds the triple counts at `-jd_n` (`j = 1, 2, 3`) by
`3εp²` once the phases of the first `J` coordinates are within `ε` of `1` (`trip_shift_small`);
adjoining to each side its translate gives `o(p²)` zero triples (`lim_trip_shU_zero`); a proportional
exit on one side gives proportional exits on all three by exchange, hence proportional gains,
excluded by 3.1.
-/

open Finset Filter Topology
open scoped Pointwise

namespace BridgePlan

open LowDensity

/-- lowdensity `Extremal.run_exchange`, for all ordered pairs of sides. -/
def RunExchangeHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → ∀ t : ZMod p, t ≠ 0 →
    ∀ i j : Fin 3, i ≠ j → 0 < ovl (side A B C j) t →
      ((side A B C i).card : ℤ) - ovl (side A B C i) t ≤
        2 * (((side A B C j).card : ℤ) - ovl (side A B C j) t) - 1

/-- lowdensity `trio_lowDensity_unconditional`. -/
def LowDensityHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Admissible A B C →
    230 * (trioR A B C + 3) ≤ (p : ℤ) → Solved (trioR A B C) A B C

section Finite

variable {p : ℕ} [Fact p.Prime]

theorem exits_add_ovl (X : Finset (ZMod p)) (t : ZMod p) : exits X t + ovl X t = X.card := by
  classical
  have h1 := Finset.card_sdiff_add_card_inter (tr X t) X
  have h2 : (tr X t).card = X.card := Finset.card_image_of_injective _ (add_left_injective t)
  unfold exits ovl
  rw [Finset.inter_comm] at h1
  unfold tr at h1 h2 ⊢
  omega

theorem exits_zero (X : Finset (ZMod p)) : exits X 0 = 0 := by
  unfold exits tr; simp

theorem card_limShU (X : Finset (ZMod p)) (t : ZMod p) :
    (limShU X t).card = X.card + exits X t := by
  classical
  unfold limShU exits tr
  rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]

theorem trip_zero_of_avoids {A B C : Finset (ZMod p)} (h : Avoids A B C) : trip A B C 0 = 0 := by
  unfold trip
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y, z⟩ hx h0
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
  obtain ⟨hy, hz⟩ := Finset.mem_product.mp hx2
  exact h x hx1 y hy z hz h0

/-- Fourier step: if every frequency outside `S` has `|Â(k)| < εp` and every frequency of `S` has
phase within `ε` of `1` at `t`, then `F(-t) ≤ 3εp²`. -/
theorem trip_shift_small {A B C : Finset (ZMod p)} (h0 : trip A B C 0 = 0) (t : ZMod p) {ε : ℝ}
    (hε : 0 < ε) (S : Finset (ZMod p)) (hS : ∀ k, k ≠ 0 → k ∉ S → ‖fhat A k‖ < ε * p)
    (hph : ∀ k ∈ S, ‖chi k t - 1‖ ≤ ε) :
    (trip A B C (-t) : ℝ) ≤ 3 * ε * (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine lim_trip_le A B C h0 (-t) (3 * ε) fun k => ?_
  rw [neg_neg]
  by_cases hk0 : k = 0
  · subst hk0
    have : chi (0 : ZMod p) t = 1 := by unfold chi; rw [zero_mul, AddChar.map_zero_eq_one]
    rw [this, sub_self, norm_zero, mul_zero]; positivity
  by_cases hkS : k ∈ S
  · have h1 : ‖fhat A k‖ ≤ p := (norm_sum_le _ _).trans (by
      simp only [lim_norm_chi, Finset.sum_const, nsmul_eq_mul, mul_one]; exact lim_card_le A)
    have h2 := hph k hkS
    nlinarith [norm_nonneg (fhat A k), norm_nonneg (chi k t - 1)]
  · have h1 := hS k hk0 hkS
    have h2 : ‖chi k t - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [lim_norm_chi, norm_one]; norm_num)
    nlinarith [norm_nonneg (fhat A k), norm_nonneg (chi k t - 1)]

end Finite

/-- The phase of a retained coordinate at a multiple of a shift is read off the grid map. -/
theorem chi_freq_eq (F : FailSeq) (L : LimitGroup F) (n m j : ℕ) (x : ZMod (F.p n)) :
    @chi (F.p n) (F.fact n) (L.freq n m) ((j : ZMod (F.p n)) * x) =
      ((AddCircle.toCircle (j • (L.φ n x) m) : Circle) : ℂ) := by
  have := F.fact n
  have e : L.freq n m * ((j : ZMod (F.p n)) * x) = j • (L.freq n m * x) := by
    rw [nsmul_eq_mul]; ring
  unfold chi
  rw [e, ZMod.stdAddChar_apply]
  simp only [LimitGroup.φ, gridMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  change ((AddCircle.toCircle (ZMod.toAddCircle (j • (L.freq n m * x))) : Circle) : ℂ) = _
  rw [map_nsmul]

/-- Along a shift sequence converging to zero in `Amb`, each retained phase tends to `1`. -/
theorem phase_tendsto (F : FailSeq) (L : LimitGroup F) (d : (n : ℕ) → ZMod (F.p n))
    (hd : Tendsto (fun n => L.φ n (d n)) Uf (𝓝 0)) (m j : ℕ) :
    Tendsto (fun n => ‖@chi (F.p n) (F.fact n) (L.freq n m) ((j : ZMod (F.p n)) * d n) - 1‖) Uf
      (𝓝 0) := by
  have hc : Continuous fun v : Amb => ((AddCircle.toCircle (j • v m) : Circle) : ℂ) :=
    continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp ((continuous_apply m).nsmul j))
  have h1 := (hc.tendsto 0).comp hd
  simp only [Pi.zero_apply, smul_zero, AddCircle.toCircle_zero, Circle.coe_one] at h1
  have h2 := (h1.sub_const 1).norm
  simp only [sub_self, norm_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, chi_freq_eq]

theorem FailSeq.R_le_X (F : FailSeq) (n : ℕ) (i : Fin 3) : F.r n + 3 ≤ ((F.X i n).card : ℤ) := by
  have h1 := F.R_le_A n
  have h2 : ((F.A n).card : ℤ) ≤ (F.B n).card := by exact_mod_cast F.sortedAB n
  have h3 : ((F.B n).card : ℤ) ≤ (F.C n).card := by exact_mod_cast F.sortedBC n
  fin_cases i
  · exact h1
  · exact h1.trans h2
  · exact h1.trans (h2.trans h3)

/-- The triple counts at `-j d_n` are `o(p²)` for shifts tending to zero (Fourier inversion). -/
theorem trip_small_shift (F : FailSeq) (L : LimitGroup F)
    (hL : ∀ ε > 0, ∃ J : ℕ, ∀ᶠ n in Uf, ∀ k : ZMod (F.p n), k ≠ 0 →
      (∃ i, ε * F.p n ≤ ‖∑ x ∈ F.X i n, @chi (F.p n) (F.fact n) k x‖) → ∃ j < J, L.freq n j = k)
    (d : (n : ℕ) → ZMod (F.p n)) (hd : Tendsto (fun n => L.φ n (d n)) Uf (𝓝 0)) (j : ℕ) :
    LittleO (fun n => (@trip (F.p n) (F.fact n) (F.A n) (F.B n) (F.C n)
      (-((j : ZMod (F.p n)) * d n)) : ℝ)) (fun n => (F.p n : ℝ) ^ 2) := by
  intro ε hε
  have hε' : 0 < ε / 3 := by linarith
  obtain ⟨J, hJ⟩ := hL (ε / 3) hε'
  have hph : ∀ᶠ n in Uf, ∀ m ∈ Finset.range J,
      ‖@chi (F.p n) (F.fact n) (L.freq n m) ((j : ZMod (F.p n)) * d n) - 1‖ < ε / 3 :=
    (Finset.range J).eventually_all.2 fun m _ =>
      (tendsto_order.1 (phase_tendsto F L d hd m j)).2 _ hε'
  filter_upwards [hJ, hph] with n hn hphn
  have := F.fact n
  have h0 : trip (F.A n) (F.B n) (F.C n) 0 = 0 :=
    trip_zero_of_avoids (F.extremal n).bad.1.2.2.2.1
  have key := trip_shift_small h0 ((j : ZMod (F.p n)) * d n) hε'
    ((Finset.range J).image (L.freq n)) (fun k hk0 hkS => by
      by_contra hc
      obtain ⟨m, hm, rfl⟩ := hn k hk0 ⟨0, not_lt.1 hc⟩
      exact hkS (Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, rfl⟩))
    (fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
      exact (hphn m hm).le)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  linarith

/-- The statement of `small_shift_exits` (3.2). -/
theorem small_shift_exits' (hR : RemovalHyp) (hB : BalanceCoversHyp) (hRE : RunExchangeHyp)
    (hLD : LowDensityHyp) (F : FailSeq) (hHT : ¬ HalfTurn F) (L : LimitGroup F)
    (hL : ∀ ε > 0, ∃ J : ℕ, ∀ᶠ n in Uf, ∀ k : ZMod (F.p n), k ≠ 0 →
      (∃ i, ε * F.p n ≤ ‖∑ x ∈ F.X i n, @chi (F.p n) (F.fact n) k x‖) → ∃ j < J, L.freq n j = k)
    (d : (n : ℕ) → ZMod (F.p n)) (hd : Tendsto (fun n => L.φ n (d n)) Uf (𝓝 0)) (i : Fin 3) :
    LittleO (fun n => (@exits (F.p n) (F.fact n) (F.X i n) (d n) : ℝ)) (fun n => (F.p n : ℝ)) := by
  -- zero triples of the shifted unions
  have hU : LittleO (fun n => (@trip (F.p n) (F.fact n) (@limShU _ (F.fact n) (F.A n) (d n))
      (@limShU _ (F.fact n) (F.B n) (d n)) (@limShU _ (F.fact n) (F.C n) (d n)) 0 : ℝ))
      (fun n => (F.p n : ℝ) ^ 2) := by
    intro ε hε
    have e7 : 0 < ε / 7 := by linarith
    filter_upwards [trip_small_shift F L hL d hd 1 _ e7, trip_small_shift F L hL d hd 2 _ e7,
      trip_small_shift F L hL d hd 3 _ e7] with n h1 h2 h3
    have := F.fact n
    have h0 : trip (F.A n) (F.B n) (F.C n) 0 = 0 :=
      trip_zero_of_avoids (F.extremal n).bad.1.2.2.2.1
    have hb := lim_trip_shU_zero (F.A n) (F.B n) (F.C n) h0 (d n)
    have hb' : (trip (limShU (F.A n) (d n)) (limShU (F.B n) (d n)) (limShU (F.C n) (d n)) 0 : ℝ) ≤
        3 * (trip (F.A n) (F.B n) (F.C n) (-d n) : ℝ) +
          3 * (trip (F.A n) (F.B n) (F.C n) (-(2 * d n)) : ℝ) +
            (trip (F.A n) (F.B n) (F.C n) (-(3 * d n)) : ℝ) := by exact_mod_cast hb
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at h1 h2 h3 ⊢
    linarith
  by_contra hcon
  simp only [LittleO, not_forall] at hcon
  obtain ⟨ε, hε, hne⟩ := hcon
  have hbig := Uf_not_eventually hne
  set c : ℝ := min (ε / 2) (1 / 230) with hcdef
  have hc : 0 < c := lt_min (by linarith) (by norm_num)
  have hgainj : ∀ j : Fin 3, ∀ᶠ n in Uf,
      c * F.p n ≤ (@exits (F.p n) (F.fact n) (F.X j n) (d n) : ℝ) := by
    intro j
    filter_upwards [hbig] with n hn
    have := F.fact n
    have hp := F.p_pos n
    rw [abs_of_nonneg (Nat.cast_nonneg _), not_le] at hn
    have hd0 : d n ≠ 0 := by
      rintro h; rw [h, exits_zero, Nat.cast_zero] at hn; nlinarith
    by_cases hji : j = i
    · subst hji; nlinarith [min_le_left (ε / 2) (1 / 230)]
    have hej := exits_add_ovl (F.X j n) (d n)
    have hei := exits_add_ovl (F.X i n) (d n)
    rcases Nat.eq_zero_or_pos (ovl (F.X j n) (d n)) with h0 | hpos
    · -- the whole side exits: `|X_j| ≥ R > p / 230`
      have hRX := F.R_le_X n j
      have hlow : (F.p n : ℤ) < 230 * (F.r n + 3) := by
        by_contra hc'
        exact (F.extremal n).bad.2 (hLD _ _ _ _ (F.extremal n).bad.1 (not_lt.1 hc'))
      have h1 : (F.p n : ℝ) < 230 * ((F.X j n).card : ℝ) := by
        have : (F.p n : ℤ) < 230 * ((F.X j n).card : ℤ) := by linarith
        exact_mod_cast this
      have h2 : ((F.X j n).card : ℝ) = exits (F.X j n) (d n) := by
        rw [h0, add_zero] at hej; exact_mod_cast hej.symm
      nlinarith [min_le_right (ε / 2) (1 / 230)]
    · have := hRE _ _ _ _ (F.extremal n) (d n) hd0 i j (Ne.symm hji) hpos
      have h3 : (exits (F.X i n) (d n) : ℤ) ≤ 2 * (exits (F.X j n) (d n) : ℤ) - 1 := by
        have e1 : ((F.X i n).card : ℤ) = exits (F.X i n) (d n) + ovl (F.X i n) (d n) := by
          exact_mod_cast hei.symm
        have e2 : ((F.X j n).card : ℤ) = exits (F.X j n) (d n) + ovl (F.X j n) (d n) := by
          exact_mod_cast hej.symm
        simp only [FailSeq.X] at e1 e2 ⊢
        linarith
      have h4 : (exits (F.X i n) (d n) : ℝ) ≤ 2 * (exits (F.X j n) (d n) : ℝ) - 1 := by
        exact_mod_cast h3
      nlinarith [min_le_left (ε / 2) (1 / 230)]
  refine no_simultaneous_gain' hR hB F hHT c hc (fun n => @limShU _ (F.fact n) (F.A n) (d n))
    (fun n => @limShU _ (F.fact n) (F.B n) (d n)) (fun n => @limShU _ (F.fact n) (F.C n) (d n))
    (fun n => ⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩)
    ?_ hU
  filter_upwards [hgainj 0, hgainj 1, hgainj 2] with n h0 h1 h2
  have := F.fact n
  simp only [card_limShU, Nat.cast_add, add_sub_cancel_left]
  exact ⟨h0, h1, h2⟩

end BridgePlan
