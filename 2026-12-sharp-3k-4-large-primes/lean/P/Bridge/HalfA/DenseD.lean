import P.Bridge.HalfA.DenseC
import P.Bridge.HalfA.Three11
import P.Bridge.HalfA.Height

-- ===== DenseThree =====

/-!
# The dense case at index three is impossible (LIMITFORMS l.63–71; THREERESIDUES)

With the zero fibre mod `3` full on `[0, 1/(2g)]` and a divisible cut of linear length: `3 ∤ Q`
(`h_not_dvd_Q`); points of residue `Q (mod 3)` sit at `Q + o(p)` (`top_points`); two sides have such points
(else the height of `Height.lean` contradicts 1.5(b)); each of them is a low outlier `x = L − v ≤ q` by
DENSEFOUR at divisor three (`dense_three_extremal`), so `q > 0` and two sides are active, contradicting
`threeResidues`.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks LowDensity

theorem dense_three_case (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hni : NoIntIsoStmt) (F : FailSeq)
    (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) (hq0 : ∀ᶠ n in Uf, (c n).q ≠ 0)
    {g : ℤ} (hg1 : 1 ≤ g) (h3g : (3 : ℤ) ∣ g)
    (hfib : ∀ r : ℤ, (3 : ℤ) ∣ r → ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g →
      dens (fun n => cls ((c n).V 0) g (r % g)) F.p t = t)
    {δ : ℝ} (hδ : 0 < δ) (hcut : ∀ᶠ n in Uf, ∀ i, ∀ v ∈ (c n).defic i 0 ⌊δ * F.p n⌋, (3 : ℤ) ∣ v) : False := by
  classical
  have hg0 : 0 < g := by omega
  obtain ⟨ρQ, -, -, hQ⟩ := uf_mod (fun n => (c n).q') hg1
  have hnd : ¬ (3 : ℤ) ∣ ρQ := h_not_dvd_Q hdp F c hS hg1 h3g hfib hQ
  set lam := (-ρQ) % 3 with hlamdef
  have hlam : lam % 3 ≠ 0 := by omega
  -- points of residue `Q (mod 3)` are at the top
  have htop : ∀ δ₁ > (0 : ℝ), ∀ᶠ n in Uf, ∀ X : Fin 3, ∀ v ∈ (c n).V X, (3 : ℤ) ∣ v - ρQ →
      ((c n).q' : ℝ) - δ₁ * F.p n ≤ v := by
    intro δ₁ hδ₁
    have hall : ∀ᶠ n in Uf, ∀ X : Fin 3, ∀ t ∈ range g.toNat, (3 : ℤ) ∣ (t : ℤ) - ρQ →
        ∀ v ∈ (c n).V X, g ∣ v - t → ((c n).q' : ℝ) - δ₁ * F.p n ≤ v := by
      refine eventually_all.2 fun X => (eventually_all_finset _).2 fun t ht => ?_
      by_cases h3 : (3 : ℤ) ∣ (t : ℤ) - ρQ
      · have htg : (t : ℤ) < g := by have := mem_range.1 ht; omega
        filter_upwards [top_points hdp F c hS hg1 h3g hfib hQ X (Nat.cast_nonneg t) htg h3 δ₁ hδ₁]
          with n hn _ v hv hvt
        exact hn v hv hvt
      · exact Eventually.of_forall fun n h => absurd h h3
    filter_upwards [hall] with n hn X v hv h3v
    have ht0 : 0 ≤ v % g := Int.emod_nonneg _ hg0.ne'
    have htg : v % g < g := Int.emod_lt_of_pos _ hg0
    have e := Int.emod_add_mul_ediv v g
    refine hn X (v % g).toNat (mem_range.2 (by omega)) ?_ v hv ?_
    · rw [Int.toNat_of_nonneg ht0]
      have : v % g - ρQ = (v - ρQ) - g * (v / g) := by linarith
      rw [this]; exact dvd_sub h3v (dvd_mul_of_dvd_left h3g _)
    · rw [Int.toNat_of_nonneg ht0]; exact ⟨v / g, by linarith⟩
  set δ' := min δ (1 / 10)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ 1 / 10 := min_le_right _ _
  -- the good indices
  have hgood : ∀ᶠ n in Uf, (letI := F.fact n; (c n).IsLiftOf (fun i => F.X i n)) ∧
      10 ≤ trioR (F.A n) (F.B n) (F.C n) ∧ (c n).Cut ⌊δ' * F.p n⌋ ∧
      δ' / 2 * F.p n ≤ (⌊δ' * F.p n⌋ : ℝ) ∧ (1000 : ℝ) ≤ F.p n ∧
      (∀ i, ∀ v ∈ (c n).defic i 0 ⌊δ * F.p n⌋, (3 : ℤ) ∣ v) ∧
      (∀ X : Fin 3, ∀ v ∈ (c n).V X, (3 : ℤ) ∣ v - ρQ → ((c n).q' : ℝ) - δ' / 8 * F.p n ≤ v) ∧
      (c n).q ≠ 0 ∧ g ∣ (c n).q' - ρQ ∧ (∀ i, ((c n).D i : ℝ) ≤ δ' / 4 * F.p n) := by
    filter_upwards [linear_cut hdp F c hS hδ' hδ'2, hcut, htop (δ' / 8) (by positivity), hq0, hQ,
      D_small F c hS 0 (δ' / 4) (by positivity), D_small F c hS 1 (δ' / 4) (by positivity),
      D_small F c hS 2 (δ' / 4) (by positivity)] with n hlc hc ht hq hQn hD0 hD1 hD2
    refine ⟨hlc.1, hlc.2.1, hlc.2.2.1, hlc.2.2.2.1, hlc.2.2.2.2, hc, ht, hq, hQn, fun i => ?_⟩
    fin_cases i
    · exact (abs_le.1 hD0).2
    · exact (abs_le.1 hD1).2
    · exact (abs_le.1 hD2).2
  -- two sides carry points of residue `Q (mod 3)`
  set A : ℕ → Fin 3 → Prop := fun n j => ∃ v ∈ (c n).V j, (3 : ℤ) ∣ v - ρQ
  have htwo : ∀ᶠ n in Uf, ∃ i : Fin 3, A n (i + 1) ∧ A n (i + 2) := by
    filter_upwards [hgood] with n hn
    obtain ⟨hl, hr, hN, hNb, hbig, hc, -, -, -, hD⟩ := hn
    have := F.fact n
    by_contra hcon
    push Not at hcon
    -- a side `i₀` such that the two others carry no such point
    have hex : ∃ i₀ : Fin 3, ∀ j, j ≠ i₀ → ¬ A n j := by
      by_cases h0 : A n 0
      · refine ⟨0, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · exact hcon 2 h0
        · intro h2; exact hcon 1 h2 h0
      · by_cases h1 : A n 1
        · refine ⟨1, fun j hj => ?_⟩
          fin_cases j
          · exact h0
          · exact absurd rfl hj
          · exact hcon 0 h1
        · refine ⟨2, fun j hj => ?_⟩
          fin_cases j
          · exact h0
          · exact h1
          · exact absurd rfl hj
    obtain ⟨i₀, hi₀⟩ := hex
    have hp3 : (F.p n : ℤ) % 3 ≠ 0 := by
      intro h
      have hdvd : (3 : ℕ) ∣ F.p n := by omega
      have := (Nat.Prime.eq_one_or_self_of_dvd (F.fact n).out 3 hdvd)
      have : (1000 : ℝ) ≤ F.p n := hbig
      rcases ‹3 = 1 ∨ 3 = F.p n› with h' | h'
      · omega
      · have : (F.p n : ℝ) = 3 := by exact_mod_cast h'.symm
        linarith
    set k : ℤ := if (lam - F.p n) % 3 = 0 then 1 else 2
    have hk : k = 1 ∨ k = 2 := by simp only [k]; split_ifs <;> simp
    have hkp : (k * lam - F.p n) % 3 = 0 := by
      simp only [k]; split_ifs with h
      · simpa using h
      · have hl3 : lam % 3 = 1 ∨ lam % 3 = 2 := by omega
        have hp3' : (F.p n : ℤ) % 3 = 1 ∨ (F.p n : ℤ) % 3 = 2 := by omega
        rcases hl3 with h1 | h1 <;> rcases hp3' with h2 | h2 <;> omega
    refine index_three_height hni (F.extremal n) (c n) hl (by omega) i₀ k lam hlam hk hkp
      (fun j hj s hs => ?_) (fun j hj s hs hsD => ?_)
    · have hv : (c n).L j - s ∈ (c n).V j := LiftCfg.mem_V.2 ⟨s, hs, rfl⟩
      have hnot : ¬ (3 : ℤ) ∣ (c n).L j - s - ρQ := fun h => hi₀ j hj ⟨_, hv, h⟩
      omega
    · have hv : (c n).L j - s ∈ (c n).V j := LiftCfg.mem_V.2 ⟨s, hs, rfl⟩
      have hs0 := (c n).sub j s hs
      have hle : (c n).L j - s ≤ ⌊δ * F.p n⌋ := by
        have h1 : (((c n).L j - s : ℤ) : ℝ) ≤ δ' / 4 * F.p n := by
          have := hD i₀; have : (((c n).L j - s : ℤ) : ℝ) ≤ (c n).D i₀ := by exact_mod_cast hsD
          linarith
        apply Int.le_floor.2
        have : δ' / 4 * F.p n ≤ δ * F.p n := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _); linarith
        linarith
      have h3 := hc j _ (by
        simp only [LiftCfg.defic, mem_filter]
        exact ⟨by simpa [LiftCfg.V] using hv, by omega, hle⟩)
      omega
  obtain ⟨i, hi⟩ := uf_choose' htwo
  obtain ⟨n, ⟨hl, hr, hN, hNb, hbig, hc, ht, hq, hQn, -⟩, hA1, hA2⟩ := (hgood.and hi).exists
  have := F.fact n
  set N := ⌊δ' * F.p n⌋
  have hdiv3 : (c n).DivCut N 3 := fun j v hv => by
    refine hc j v ?_
    simp only [LiftCfg.defic, mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1, hv.2.2.trans (Int.floor_mono (mul_le_mul_of_nonneg_right hδ'1 (Nat.cast_nonneg _)))⟩
  have h3Q : (3 : ℤ) ∣ (c n).q' - ρQ := dvd_trans h3g hQn
  -- each side with such a point is active, and `q > 0`
  have hact : ∀ W : Fin 3, A n W → 0 < (c n).q ∧ (c n).ActiveO W := by
    rintro W ⟨v, hv, h3v⟩
    obtain ⟨x, hx, hxv⟩ := LiftCfg.mem_V.1 hv
    have hx0 := (c n).sub W x hx
    have hvt := ht W v hv h3v
    have hm : (3 : ℤ) ∣ (c n).m W + x := by
      have : (c n).m W + x = ((c n).q' - ρQ) - (v - ρQ) := by unfold LiftCfg.m; linarith
      rw [this]; exact dvd_sub h3Q h3v
    have hxN : x ≤ N - (c n).m W := by
      have : (x : ℝ) ≤ N - (c n).m W := by
        have e : ((c n).m W : ℝ) = (c n).q' - (c n).L W := by unfold LiftCfg.m; push_cast; ring
        have e2 : (x : ℝ) = (c n).L W - v := by have : x = (c n).L W - v := by linarith
                                                exact_mod_cast this
        have : δ' / 8 * F.p n ≤ δ' / 2 * F.p n := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _); linarith
        rw [e, e2]; linarith
      exact_mod_cast this
    have hlow : ¬ (c n).qp ≤ x := fun h => dense_three_extremal hL3 (F.extremal n) (c n) hl hr N hN hdiv3 W x hx h hxN hm
    have hqp : (c n).qp = max 0 ((c n).q + 1) := rfl
    have hq1 : 0 < (c n).q := by
      rw [hqp] at hlow; push Not at hlow
      have : 0 ≤ (c n).q := by
        by_contra h; push Not at h; rw [max_eq_left (by omega)] at hlow; omega
      omega
    refine ⟨hq1, x, hx, ?_, ?_⟩
    · rw [hqp, max_eq_right (by omega)] at hlow; push Not at hlow; omega
    · have haa : (c n).aa = 0 := by unfold LiftCfg.aa; exact max_eq_left (by omega)
      unfold LiftCfg.oo
      rw [haa, add_zero]
      have hD : (c n).q - (c n).D W - x = v - (c n).q' := by
        unfold LiftCfg.D LiftCfg.q'; linarith
      have e := Int.emod_add_mul_ediv ((c n).D W) 3
      have : (c n).q - (c n).D W % 3 - x = (v - ρQ) - ((c n).q' - ρQ) + 3 * ((c n).D W / 3) := by linarith
      rw [this]
      exact dvd_add (dvd_sub h3v h3Q) (dvd_mul_right 3 _)
  obtain ⟨hq1, hX⟩ := hact (i + 1) hA1
  obtain ⟨-, hY⟩ := hact (i + 2) hA2
  exact threeResidues hL3 (F.extremal n) (c n) hl hr N hN hdiv3 hq1 (i + 1) (i + 2)
    (by fin_cases i <;> decide) hX hY

end BridgePlan.HalfA
