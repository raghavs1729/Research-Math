import P.Bridge.HalfA.Gap4
import P.Bridge.HalfA.Height
import P.Bridge.HalfA.Three11
import P.Bridge.HalfA.Limit
import P.Bridge.HalfA.Classes
import P.Bridge.HalfA.Addition
import P.Bridge.HalfA.DenseA
import P.Bridge.HalfA.DenseD
import P.Bridge.HalfA.Halve
import P.Bridge.HalfA.Endpoint5
import P.Bridge.HalfA.Endpoint7
import P.Bridge.HalfA.DenseIdx
import P.Bridge.HalfA.ExtEnd
import P.Bridge.HalfA.Outlier
import P.Bridge.HalfA.Scale2
import P.Bridge.HalfA.Transl
import P.Bridge.HalfA.ExtCount
import P.Bridge.HalfA.ExtDich

/-! Root of block `HalfA`: every file of `P/Bridge/HalfA/` is imported, directly or through the files
above (only the maximal files are listed). This module assembles the proof of LIMITFORMS. -/

-- ===== HalveFacts =====

/-!
# LIMITFORMS assembled (items 2.4–2.7)

Index two (LIMITFORMS l.61–63): evens fill `[0, p/2]`, odd points sit at `Q + o(p)`; the halved lift is
in the common setting, ENDPOINT puts its forbidden lift within `K max E`, and it is sparse at zero, so the
sparse case applies. Then `LimitFormsStmt` from `limit_setting`, `class_profiles_all`, `zero_dichotomy`,
`sparse_case`, `dense_index`, `dense_divcut`, `dense_h_le_three`, `dense_three_case` and the index-two case.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks LowDensity

/-- A positive profile increment gives a point in the window eventually. -/
theorem window_point {T : ℕ → Finset ℤ} {p : ℕ → ℕ} (hP : Profile T p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hpos : dens T p a < dens T p b) : ∀ᶠ n in Uf, ∃ k ∈ T n, a * p n < k ∧ (k : ℝ) ≤ b * p n := by
  have hlim := (dens_tendsto hP (ha.trans hab)).sub (dens_tendsto hP ha)
  filter_upwards [(tendsto_order.1 hlim).1 0 (by linarith), hP.big 1] with n hn hp1
  have hp : 0 < p n := hp1
  rw [ratio_sub n hp hab] at hn
  have : 0 < ((T n).filter (fun z : ℤ => a * p n < (z : ℝ) ∧ (z : ℝ) ≤ b * p n)).card := by
    by_contra h0; push Not at h0
    rw [Nat.le_zero.1 h0] at hn; simp at hn
  obtain ⟨k, hk⟩ := card_pos.1 this
  simp only [mem_filter] at hk
  exact ⟨k, hk.1, hk.2.1, hk.2.2⟩

/-- **Evens reach `p/2`** (the zero class mod `g`, `g` even, is the identity on `[0, 1/(2g)]`). -/
theorem even_high (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {g : ℤ} (hg1 : 1 ≤ g) (h2g : (2 : ℤ) ∣ g)
    (h0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g → dens (fun n => cls ((c n).V 0) g (0 % g)) F.p t = t) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ X : Fin 3, ∃ v ∈ (c n).V X, v % 2 = 0 ∧ (1 / 2 - ε) * F.p n ≤ v := by
  intro ε hε
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set κ : ℝ := 1 / 2 / g
  have hκ : 0 < κ := by positivity
  set ε' := min (ε / (2 * g)) (κ / 2)
  have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'1 : ε' ≤ ε / (2 * g) := min_le_left _ _
  have hε'2 : ε' ≤ κ / 2 := min_le_right _ _
  refine eventually_all.2 fun X => ?_
  have hP := cls_profile (V_profile F c X) hg0 le_rfl hg0
  have e1 := side_to_zero hdp F c hS hg1 X 0 hκ.le le_rfl
  have e2 := side_to_zero hdp F c hS hg1 X 0 (show 0 ≤ κ - ε' by linarith) (by linarith)
  rw [Int.zero_emod] at e1 e2
  have f1 := h0 κ hκ.le le_rfl
  have f2 := h0 (κ - ε') (by linarith) (by linarith)
  rw [Int.zero_emod] at f1 f2
  have hpos : dens (fun n => cls ((c n).V X) g 0) F.p (κ - ε') < dens (fun n => cls ((c n).V X) g 0) F.p κ := by
    rw [e1, e2, f1, f2]; linarith
  filter_upwards [window_point hP (by linarith) (by linarith) hpos] with n hn
  obtain ⟨k, hk, hk1, -⟩ := hn
  refine ⟨0 + g * k, (mem_cls hg0.ne').1 hk, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := h2g
    rw [show 0 + g * k = 2 * (m * k) by rw [hm]; ring]; exact Int.mul_emod_right 2 _
  · push_cast
    have hp0 : (0 : ℝ) ≤ F.p n := Nat.cast_nonneg _
    have h1 : (g : ℝ) * ((κ - ε') * F.p n) < g * k := mul_lt_mul_of_pos_left hk1 hgr
    have h2 : (g : ℝ) * κ = 1 / 2 := by simp only [κ]; field_simp
    have h3 : (g : ℝ) * ε' ≤ ε / 2 := by
      calc (g : ℝ) * ε' ≤ g * (ε / (2 * g)) := mul_le_mul_of_nonneg_left hε'1 hgr.le
        _ = ε / 2 := by field_simp
    nlinarith

/-- **Odd points sit at `Q + o(p)`** (index two). -/
theorem odd_top (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {g : ℤ} (hg1 : 1 ≤ g) (h2g : (2 : ℤ) ∣ g)
    (hfib : ∀ r : ℤ, (2 : ℤ) ∣ r → ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g →
      dens (fun n => cls ((c n).V 0) g (r % g)) F.p t = t)
    {ρQ : ℤ} (hQ : ∀ᶠ n in Uf, g ∣ (c n).q' - ρQ) (hodd : ¬ (2 : ℤ) ∣ ρQ) :
    ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, ∀ X : Fin 3, ∀ v ∈ (c n).V X, v % 2 = 1 → ((c n).q' : ℝ) - δ * F.p n ≤ v := by
  intro δ hδ
  have hg0 : 0 < g := by omega
  have hall : ∀ᶠ n in Uf, ∀ X : Fin 3, ∀ t ∈ range g.toNat, (2 : ℤ) ∣ (t : ℤ) - ρQ →
      ∀ v ∈ (c n).V X, g ∣ v - t → ((c n).q' : ℝ) - δ * F.p n ≤ v := by
    refine eventually_all.2 fun X => (eventually_all_finset _).2 fun t ht => ?_
    by_cases h2 : (2 : ℤ) ∣ (t : ℤ) - ρQ
    · have htg : (t : ℤ) < g := by have := mem_range.1 ht; omega
      filter_upwards [top_points hdp F c hS hg1 h2g hfib hQ X (Nat.cast_nonneg t) htg h2 δ hδ]
        with n hn _ v hv hvt
      exact hn v hv hvt
    · exact Eventually.of_forall fun n h => absurd h h2
  filter_upwards [hall] with n hn X v hv hv1
  have ht0 : 0 ≤ v % g := Int.emod_nonneg _ hg0.ne'
  have htg : v % g < g := Int.emod_lt_of_pos _ hg0
  have e := Int.emod_add_mul_ediv v g
  refine hn X (v % g).toNat (mem_range.2 (by omega)) ?_ v hv ?_
  · rw [Int.toNat_of_nonneg ht0]
    have h2v : (2 : ℤ) ∣ v - ρQ := by omega
    have : v % g - ρQ = (v - ρQ) - g * (v / g) := by linarith
    rw [this]; exact dvd_sub h2v (dvd_mul_of_dvd_left h2g _)
  · rw [Int.toNat_of_nonneg ht0]; exact ⟨v / g, by linarith⟩

-- ===== HalveSetting =====

theorem hS_le {p : ℕ} {c : LiftCfg p} {M : Fin 3 → ℤ} (hM : c.HalveData M) (i : Fin 3) {B : ℤ}
    (hB1 : M i / 2 ≤ B) (hB2 : ∀ v ∈ c.V i, v % 2 ≠ 0 → (M i + p - v) / 2 ≤ B) : ∀ x ∈ c.hS M i, x ≤ B := by
  intro x hx
  obtain ⟨v, hv', rfl⟩ := mem_image.1 hx
  by_cases h : v % 2 = 0
  · exact ((LiftCfg.hv_bounds hM i hv').2.2.1 h).trans hB1
  · have : hv p (M i) v = (M i + p - v) / 2 := by simp only [hv, h, if_false]
    rw [this]; exact hB2 v hv' h

/-- **The halved lifts are in the common setting.** -/
theorem halve_setting (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    (M : ℕ → Fin 3 → ℤ) (hHD : ∀ᶠ n in Uf, (c n).HalveData (M n))
    (hMlow : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i, (1 / 2 - ε) * F.p n ≤ M n i)
    (htop : ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, ∀ X : Fin 3, ∀ v ∈ (c n).V X, v % 2 ≠ 0 → ((c n).q' : ℝ) - δ * F.p n ≤ v) :
    ∃ c'' : (n : ℕ) → LiftCfg (F.p n), HalfSetting F c'' ∧
      ∀ᶠ n in Uf, ∃ h : (c n).HalveData (M n), c'' n = (c n).halve h := by
  classical
  set c'' : (n : ℕ) → LiftCfg (F.p n) := fun n => if h : (c n).HalveData (M n) then (c n).halve h else c n
  have hc'' : ∀ᶠ n in Uf, ∃ h : (c n).HalveData (M n), c'' n = (c n).halve h :=
    hHD.mono fun n hn => ⟨hn, by simp only [c'', dif_pos hn]⟩
  have hQ := q'_tendsto F c hS
  -- upper bound on the halved diameters
  have hup : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i, ((c'' n).L i : ℝ) ≤ (1 / 2 + ε) * F.p n := by
    intro ε hε
    filter_upwards [hc'', hS.diam (ε / 4) (by positivity), htop (ε / 4) (by positivity),
      (tendsto_order.1 hQ).1 (1 / 2 - ε / 4) (by linarith), (V_profile F c 0).big 1] with n hn hL ht hQn hp1
    obtain ⟨h, he⟩ := hn
    intro i
    have hp : (0 : ℝ) < F.p n := by exact_mod_cast hp1
    rw [lt_div_iff₀ hp] at hQn
    rw [he]
    show ((((c n).hS (M n) i).max' ((c n).hS_nonempty h i) : ℤ) : ℝ) ≤ _
    have hMi := LiftCfg.V_range (h.mem i)
    have hLi := (abs_le.1 (hL i)).2
    have hMr : (M n i : ℝ) ≤ (1 / 2 + ε / 4) * F.p n := by
      have : (M n i : ℝ) ≤ (c n).L i := by exact_mod_cast hMi.2
      linarith
    set B : ℤ := ⌊(1 / 2 + ε) * F.p n⌋
    have hB : ((c n).hS (M n) i).max' ((c n).hS_nonempty h i) ≤ B := by
      refine max'_le _ _ _ (hS_le h i ?_ fun v hv hv2 => ?_)
      · apply Int.le_floor.2
        have : ((M n i / 2 : ℤ) : ℝ) ≤ (M n i : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have := Int.ediv_mul_le (M n i) (by norm_num : (2 : ℤ) ≠ 0)
          exact_mod_cast this
        nlinarith
      · apply Int.le_floor.2
        have hvt := ht i v hv hv2
        have : (((M n i + F.p n - v) / 2 : ℤ) : ℝ) ≤ ((M n i : ℝ) + F.p n - v) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have := Int.ediv_mul_le (M n i + F.p n - v) (by norm_num : (2 : ℤ) ≠ 0)
          exact_mod_cast this
        nlinarith
    have : ((((c n).hS (M n) i).max' ((c n).hS_nonempty h i) : ℤ) : ℝ) ≤ B := by exact_mod_cast hB
    exact this.trans (Int.floor_le _)
  have hlift : ∀ᶠ n in Uf, (letI := F.fact n; (c'' n).IsLiftOf (fun i => F.X i n)) := by
    filter_upwards [hc'', hS.lift] with n hn hl
    obtain ⟨h, he⟩ := hn
    have := F.fact n
    rw [he]; exact LiftCfg.halve_lift h hl
  refine ⟨c'', ⟨hlift, fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩, hc''⟩
  · -- diameters
    filter_upwards [hup ε hε, hlift] with n hu hl i
    have := F.fact n
    have hD := (c'' n).D_nonneg_of_lift hdp (F.extremal n) hl (i + 1)
    have hDe := (c'' n).D_eq (i + 1)
    have e1 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
    have e2 : i + 1 + 2 = i := by fin_cases i <;> rfl
    rw [e1, e2] at hDe
    have h2 := hu (i + 2)
    have hDr : ((c'' n).D (i + 1) : ℝ) = (c'' n).L (i + 2) + (c'' n).L i - F.p n := by exact_mod_cast hDe
    have hD' : (0 : ℝ) ≤ (c'' n).D (i + 1) := by exact_mod_cast hD
    rw [abs_le]; constructor <;> nlinarith [hu i]
  · -- sizes
    filter_upwards [hS.size ε hε, hc''] with n hs hn i
    obtain ⟨h, he⟩ := hn
    rw [he, LiftCfg.halve_sz]; exact hs i
  · -- the new forbidden lift is small
    filter_upwards [hc'', hS.diam (ε / 4) (by positivity), hMlow (ε / 4) (by positivity),
      (tendsto_order.1 hQ).1 (1 / 2 - ε / 4) (by linarith), (tendsto_order.1 hQ).2 (1 / 2 + ε / 4) (by linarith),
      (V_profile F c 0).big 1] with n hn hL hM hQ1 hQ2 hp1
    obtain ⟨h, he⟩ := hn
    have hp : (0 : ℝ) < F.p n := by exact_mod_cast hp1
    rw [lt_div_iff₀ hp] at hQ1; rw [div_lt_iff₀ hp] at hQ2
    rw [he, LiftCfg.halve_q]
    have h2 := (c n).qq_two h
    have hq2 : (((M n 0 + M n 1 + M n 2 - F.p n - (c n).q') / 2 : ℤ) : ℝ) =
        ((M n 0 : ℝ) + M n 1 + M n 2 - F.p n - (c n).q') / 2 := by
      have : ((2 * ((M n 0 + M n 1 + M n 2 - F.p n - (c n).q') / 2) : ℤ) : ℝ) =
          ((M n 0 + M n 1 + M n 2 - F.p n - (c n).q' : ℤ) : ℝ) := by rw [h2]
      push_cast at this; linarith
    rw [hq2]
    have hMup : ∀ i, (M n i : ℝ) ≤ (1 / 2 + ε / 4) * F.p n := fun i => by
      have : (M n i : ℝ) ≤ (c n).L i := by exact_mod_cast (LiftCfg.V_range (h.mem i)).2
      linarith [(abs_le.1 (hL i)).2]
    have a0 := hM 0; have a1 := hM 1; have a2 := hM 2
    have b0 := hMup 0; have b1 := hMup 1; have b2 := hMup 2
    rw [abs_le]; constructor <;> nlinarith

-- ===== EndpointShift =====

theorem cdist_ge {p : ℕ} (hp : 0 < p) {x : ℤ} (h1 : -(3 * (p : ℤ)) ≤ 4 * x) (h2 : 4 * x ≤ -(p : ℤ)) :
    (p : ℤ) ≤ 4 * cdist p x := by
  unfold cdist
  have hx : x % (p : ℤ) = x + p := by
    rw [← Int.add_emod_right x p]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hx]
  rcases min_cases (x + (p : ℤ)) ((p : ℤ) - (x + p)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega

theorem maxE_le_W {p : ℕ} (c : LiftCfg p) : c.maxE ≤ c.W := by
  unfold LiftCfg.maxE LiftCfg.W
  have h0 := le_abs_self (c.E 0); have h1 := le_abs_self (c.E 1); have h2 := le_abs_self (c.E 2)
  have := abs_nonneg c.q
  have m1 : max (c.E 0) (max (c.E 1) (c.E 2)) ≤ max |c.E 0| (max |c.E 1| |c.E 2|) :=
    max_le_max h0 (max_le_max h1 h2)
  omega

/-- **ENDPOINT moves the forbidden lift next to `0`** in a sequence in the common setting (the other end
is at distance `p/2 + o(p)`). Generic constant `K`. -/
theorem endpoint_shift (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) {K : ℤ} (hK : 0 < K)
    (hEP : ∀ᶠ n in Uf, min (cdist (F.p n) (c n).q) (cdist (F.p n) ((c n).q - (c n).P)) ≤ K * (c n).maxE) :
    ∃ c3 : (n : ℕ) → LiftCfg (F.p n), HalfSetting F c3 ∧
      (∀ᶠ n in Uf, (c3 n).q ≠ 0 ∧ |(c3 n).q| ≤ K * (c3 n).maxE) ∧ ∀ n, ∃ k : ℤ, c3 n = (c n).shift k := by
  classical
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hp0 : ∀ n, 0 < F.p n := fun n => (F.fact n).out.pos
  have hk : ∀ n, ∃ k : ℤ, |(c n).q + k * F.p n| = cdist (F.p n) (c n).q := fun n => LiftCfg.exists_rep (hp0 n) _
  choose k hk using hk
  set c3 : (n : ℕ) → LiftCfg (F.p n) := fun n => (c n).shift (k n)
  have hq3 : ∀ n, (c3 n).q = (c n).q + k n * F.p n := fun n => rfl
  have hmax : ∀ n, (c3 n).maxE = (c n).maxE := fun n =>
    LiftCfg.maxE_congr (c := c n) (c' := c3 n) (fun i => rfl) (fun i => rfl)
  -- the far end is not within `K max E`
  have hgood : ∀ᶠ n in Uf, |(c3 n).q| ≤ K * (c3 n).maxE := by
    have hP : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, |((c n).P : ℝ) - F.p n / 2| ≤ ε * F.p n := by
      intro ε hε
      filter_upwards [hS.diam (ε / 3) (by positivity)] with n hL
      have a := abs_le.1 (hL 0); have b := abs_le.1 (hL 1); have d := abs_le.1 (hL 2)
      unfold LiftCfg.P; push_cast; rw [abs_le]; constructor <;> linarith
    filter_upwards [hEP, hP (1 / 100) (by norm_num), hS.qsmall (1 / 100) (by norm_num),
      W_small F c hS (1 / (100 * K)) (by positivity)] with n he hPn hqn hW
    have hpr : (0 : ℝ) < F.p n := by exact_mod_cast hp0 n
    have hfar : (F.p n : ℤ) ≤ 4 * cdist (F.p n) ((c n).q - (c n).P) := by
      apply cdist_ge (hp0 n)
      · have : (-(3 * (F.p n : ℝ))) ≤ 4 * (((c n).q : ℝ) - (c n).P) := by
          have := (abs_le.1 hPn).2; have := (abs_le.1 hqn).1; linarith
        exact_mod_cast this
      · have : 4 * (((c n).q : ℝ) - (c n).P) ≤ -(F.p n : ℝ) := by
          have := (abs_le.1 hPn).1; have := (abs_le.1 hqn).2; linarith
        exact_mod_cast this
    have hKm : 4 * (K * (c n).maxE) < F.p n := by
      have h1 : ((c n).maxE : ℝ) ≤ (c n).W := by exact_mod_cast maxE_le_W (c n)
      have h2 : (K : ℝ) * (c n).maxE ≤ K * (1 / (100 * K) * F.p n) :=
        mul_le_mul_of_nonneg_left (h1.trans hW) hKr.le
      have h3 : (K : ℝ) * (1 / (100 * K) * F.p n) = F.p n / 100 := by field_simp
      have : (4 * (K * (c n).maxE) : ℝ) < F.p n := by nlinarith
      exact_mod_cast this
    have hnear : cdist (F.p n) (c n).q ≤ K * (c n).maxE := by
      rcases min_cases (cdist (F.p n) (c n).q) (cdist (F.p n) ((c n).q - (c n).P)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at he; exact he
      · rw [h] at he; omega
    rw [hq3, hk n, hmax n]; exact hnear
  refine ⟨c3, ⟨?_, hS.diam, hS.size, fun ε hε => ?_⟩, ?_, fun n => ⟨k n, rfl⟩⟩
  · filter_upwards [hS.lift] with n hl
    have := F.fact n
    exact (c n).shift_lift (k n) hl
  · filter_upwards [hgood, W_small F c hS (ε / K) (by positivity)] with n hg hW
    have h1 : ((c n).maxE : ℝ) ≤ (c n).W := by exact_mod_cast maxE_le_W (c n)
    have h2 : (|(c3 n).q| : ℝ) ≤ K * (c n).maxE := by rw [← hmax n]; exact_mod_cast hg
    have h3 : (K : ℝ) * (c n).maxE ≤ K * (ε / K * F.p n) := mul_le_mul_of_nonneg_left (h1.trans hW) hKr.le
    have h4 : (K : ℝ) * (ε / K * F.p n) = ε * F.p n := by field_simp
    linarith
  · filter_upwards [hgood] with n hg
    refine ⟨fun h0 => (c3 n).avoid 0 ((c3 n).zero_mem 0) 0 ((c3 n).zero_mem 1) 0 ((c3 n).zero_mem 2) ?_, hg⟩
    rw [h0]; simp

-- ===== HalveSparse =====

/-- **Odd points are few** (index two): at most `o(p)` of them on each side. -/
theorem odd_few (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    (hodd : ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, ∀ X : Fin 3, ∀ v ∈ (c n).V X, v % 2 ≠ 0 → ((c n).q' : ℝ) - δ * F.p n ≤ v) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ X : Fin 3,
      ((((c n).V X).filter (fun v => v % 2 ≠ 0)).card : ℝ) ≤ ε * F.p n := by
  intro ε hε
  have hQ := q'_tendsto F c hS
  filter_upwards [hodd (ε / 4) (by positivity), hS.diam (ε / 8) (by positivity),
    (tendsto_order.1 hQ).1 (1 / 2 - ε / 8) (by linarith), inv_small (V_profile F c 0) (show 0 < ε / 4 by positivity),
    (V_profile F c 0).big 1] with n hn hL hQn hinv hp1 X
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast hp1
  rw [lt_div_iff₀ hp] at hQn
  have hsub : ((c n).V X).filter (fun v => v % 2 ≠ 0) ⊆ Icc ⌈((c n).q' : ℝ) - ε / 4 * F.p n⌉ ((c n).L X) := by
    intro v hv
    simp only [mem_filter] at hv
    exact mem_Icc.2 ⟨Int.ceil_le.2 (hn X v hv.1 hv.2), (LiftCfg.V_range hv.1).2⟩
  have hc := card_le_card hsub
  rw [Int.card_Icc] at hc
  have hce := Int.ceil_lt_add_one (((c n).q' : ℝ) - ε / 4 * F.p n)
  have hLX := (abs_le.1 (hL X)).2
  have hc' : ((((c n).V X).filter (fun v => v % 2 ≠ 0)).card : ℤ) ≤
      max 0 ((c n).L X + 1 - ⌈((c n).q' : ℝ) - ε / 4 * F.p n⌉) := by
    have : ((((c n).L X + 1 - ⌈((c n).q' : ℝ) - ε / 4 * F.p n⌉).toNat : ℕ) : ℤ) =
        max ((c n).L X + 1 - ⌈((c n).q' : ℝ) - ε / 4 * F.p n⌉) 0 := Int.toNat_eq_max _
    rw [max_comm] at this
    omega
  have : (1 : ℝ) ≤ ε / 4 * F.p n := hinv
  have hce' : (((c n).q' : ℝ) - ε / 4 * F.p n) ≤ ⌈((c n).q' : ℝ) - ε / 4 * F.p n⌉ := Int.le_ceil _
  rcases le_total 0 ((c n).L X + 1 - ⌈((c n).q' : ℝ) - ε / 4 * F.p n⌉) with hm | hm
  · rw [max_eq_right hm] at hc'
    have h1 : ((((c n).V X).filter (fun v => v % 2 ≠ 0)).card : ℝ) ≤
        ((c n).L X : ℝ) + 1 - ⌈((c n).q' : ℝ) - ε / 4 * F.p n⌉ := by exact_mod_cast hc'
    linarith
  · rw [max_eq_left hm] at hc'
    have h1 : ((((c n).V X).filter (fun v => v % 2 ≠ 0)).card : ℝ) ≤ 0 := by exact_mod_cast hc'
    nlinarith

/-- **The halved lift is sparse at zero** (its points below `p/8` come from odd points). -/
theorem halve_sparse (F : FailSeq) (c c3 : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    (hS3 : HalfSetting F c3) (M : ℕ → Fin 3 → ℤ)
    (hV3 : ∀ᶠ n in Uf, ∀ T : Fin 3, ∀ v3 ∈ (c3 n).V T, ∃ v ∈ (c n).V T, v3 = (c3 n).L T - hv (F.p n) (M n T) v)
    (heven : ∀ᶠ n in Uf, ∀ T : Fin 3, ∀ v ∈ (c n).V T, v % 2 = 0 → hv (F.p n) (M n T) v ≤ M n T / 2)
    (hM : ∀ᶠ n in Uf, ∀ T : Fin 3, M n T ≤ (c n).L T)
    (hodd : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ X : Fin 3,
      ((((c n).V X).filter (fun v => v % 2 ≠ 0)).card : ℝ) ≤ ε * F.p n)
    {g₃ : ℤ} (hg₃ : 1 ≤ g₃) (hg₃' : g₃ ≤ 10) (T : Fin 3) {r : ℤ} (hr0 : 0 ≤ r) (hrg : r < g₃) :
    dens (fun n => cls ((c3 n).V T) g₃ r) F.p (1 / (16 * g₃)) = 0 := by
  classical
  have hg0 : 0 < g₃ := by omega
  have hgr : (0 : ℝ) < g₃ := by exact_mod_cast hg0
  have hP := cls_profile (V_profile F c3 T) hg0 hr0 hrg
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (dens_nonneg hP (by positivity))
  rw [zero_add]
  refine le_of_tendsto (dens_tendsto hP (by positivity)) ?_
  filter_upwards [hV3, heven, hM, hodd ε hε, hS.diam (1 / 64) (by norm_num), hS3.diam (1 / 64) (by norm_num),
    inv_small (V_profile F c 0) (show 0 < (1 : ℝ) / 160 by norm_num)] with n hv3 hev hMn hod hL hL3 hinv
  have hp : (0 : ℝ) < F.p n := by
    by_contra h; push Not at h
    have : (1 : ℝ) / 160 * F.p n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) h
    linarith
  unfold ratio cntR
  rw [div_le_iff₀ hp]
  -- class points up to `p/(16 g)` give points of `V₃` up to `p/8`, which come from odd points
  set W3 := ((c3 n).V T).filter (fun v3 : ℤ => (v3 : ℝ) ≤ F.p n / 8)
  have ha : ((cls ((c3 n).V T) g₃ r).filter (fun z : ℤ => (z : ℝ) ≤ 1 / (16 * g₃) * F.p n)).card ≤ W3.card := by
    refine card_le_card_of_injOn (fun k => r + g₃ * k) (fun k hk => ?_) (fun k _ k' _ h => ?_)
    · simp only [coe_filter, Set.mem_setOf_eq] at hk
      simp only [W3, coe_filter, Set.mem_setOf_eq]
      refine ⟨(mem_cls hg0.ne').1 hk.1, ?_⟩
      have h1 : (g₃ : ℝ) * k ≤ g₃ * (1 / (16 * g₃) * F.p n) := mul_le_mul_of_nonneg_left hk.2 hgr.le
      have h2 : (g₃ : ℝ) * (1 / (16 * g₃) * F.p n) = F.p n / 16 := by field_simp
      have hr' : (r : ℝ) ≤ 10 := by have : r ≤ 10 := by omega
                                    exact_mod_cast this
      push_cast; nlinarith
    · simp only at h
      exact mul_left_cancel₀ hg0.ne' (by linarith)
  have hb : W3 ⊆ (((c n).V T).filter (fun v => v % 2 ≠ 0)).image (fun v => (c3 n).L T - hv (F.p n) (M n T) v) := by
    intro v3 hv3'
    simp only [W3, mem_filter] at hv3'
    obtain ⟨v, hvV, rfl⟩ := hv3 T v3 hv3'.1
    refine mem_image.2 ⟨v, mem_filter.2 ⟨hvV, fun h2 => ?_⟩, rfl⟩
    have h1 := hev T v hvV h2
    have h3 := hMn T
    have hLT := (abs_le.1 (hL T)).2
    have hL3T := (abs_le.1 (hL3 T)).1
    have h4 : ((M n T / 2 : ℤ) : ℝ) ≤ (M n T : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have := Int.ediv_mul_le (M n T) (by norm_num : (2 : ℤ) ≠ 0)
      exact_mod_cast this
    have h5 : (hv (F.p n) (M n T) v : ℝ) ≤ (M n T / 2 : ℤ) := by exact_mod_cast h1
    have h6 : (M n T : ℝ) ≤ (c n).L T := by exact_mod_cast h3
    have h7 := hv3'.2
    push_cast at h7
    nlinarith
  have hinj := ha.trans ((card_le_card hb).trans card_image_le)
  have := hod T
  have h1 : (((cls ((c3 n).V T) g₃ r).filter (fun z : ℤ => (z : ℝ) ≤ 1 / (16 * g₃) * F.p n)).card : ℝ) ≤
      ((((c n).V T).filter (fun v => v % 2 ≠ 0))).card := by exact_mod_cast hinj
  linarith

-- ===== DenseTwo =====

theorem endpointK_of (hEP : EndpointStmt) : EndpointK (2 ^ (10 ^ 12)) := hEP

/-- The largest even element (`0` if none). -/
def maxEven (V : Finset ℤ) : ℤ :=
  if h : (V.filter (fun v => v % 2 = 0)).Nonempty then (V.filter (fun v => v % 2 = 0)).max' h else 0

theorem maxEven_spec {V : Finset ℤ} (h0 : (0 : ℤ) ∈ V) :
    maxEven V ∈ V ∧ maxEven V % 2 = 0 ∧ ∀ v ∈ V, v % 2 = 0 → v ≤ maxEven V := by
  have hne : (V.filter (fun v => v % 2 = 0)).Nonempty := ⟨0, mem_filter.2 ⟨h0, by norm_num⟩⟩
  have hm := max'_mem _ hne
  simp only [maxEven, dif_pos hne]
  exact ⟨(mem_filter.1 hm).1, (mem_filter.1 hm).2, fun v hv he => le_max' _ _ (mem_filter.2 ⟨hv, he⟩)⟩

/-- **The dense case at index two** (LIMITFORMS l.61–63): the halved lift, moved next to `0` by ENDPOINT,
is in the common setting and sparse at zero, so it converges to the quarter interval. -/
theorem dense_two_case (hHS : HighSparseStmt) (hHG : HighGapStmt) (hdp : DiamPairStmt) (hL3 : LossGeThreeStmt)
    (hEx : ExchangeStmt) {K : ℤ} (hK : 0 < K) (hEPK : EndpointK K) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hS : HalfSetting F c) {g : ℤ} (hg1 : 1 ≤ g) (h2g : (2 : ℤ) ∣ g)
    (hfib : ∀ r : ℤ, (2 : ℤ) ∣ r → ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g →
      dens (fun n => cls ((c n).V 0) g (r % g)) F.p t = t) :
    ∃ c3 : (n : ℕ) → LiftCfg (F.p n), HalfSetting F c3 ∧
      (∀ᶠ n in Uf, (c3 n).q ≠ 0 ∧ |(c3 n).q| ≤ K * (c3 n).maxE) ∧ QuarterLimit F c3 := by
  classical
  obtain ⟨ρQ, -, -, hQ⟩ := uf_mod (fun n => (c n).q') hg1
  have hnd : ¬ (2 : ℤ) ∣ ρQ := h_not_dvd_Q hdp F c hS hg1 h2g hfib hQ
  have hqodd : ∀ᶠ n in Uf, (c n).q' % 2 = 1 := by
    filter_upwards [hQ] with n hn
    have := dvd_trans h2g hn
    omega
  have hpodd : ∀ᶠ n in Uf, (F.p n : ℤ) % 2 = 1 := by
    filter_upwards [(V_profile F c 0).big 3] with n hn
    rcases (F.fact n).out.eq_two_or_odd with h | h
    · omega
    · omega
  set M : ℕ → Fin 3 → ℤ := fun n i => maxEven ((c n).V i)
  have hHD : ∀ᶠ n in Uf, (c n).HalveData (M n) := by
    filter_upwards [hqodd, hpodd] with n hq hp
    have hs := fun i => maxEven_spec ((c n).zero_mem_V i)
    exact ⟨fun i => (hs i).1, fun i => (hs i).2.1, fun i => (hs i).2.2, hp, hq⟩
  have h0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g → dens (fun n => cls ((c n).V 0) g (0 % g)) F.p t = t :=
    hfib 0 (dvd_zero 2)
  have hMlow : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, ∀ i, (1 / 2 - ε) * F.p n ≤ M n i := by
    intro ε hε
    filter_upwards [even_high hdp F c hS hg1 h2g h0 ε hε] with n hn i
    obtain ⟨v, hv, he, hle⟩ := hn i
    have := (maxEven_spec ((c n).zero_mem_V i)).2.2 v hv he
    have : (v : ℝ) ≤ M n i := by exact_mod_cast this
    linarith
  have htop : ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, ∀ X : Fin 3, ∀ v ∈ (c n).V X, v % 2 ≠ 0 →
      ((c n).q' : ℝ) - δ * F.p n ≤ v := by
    intro δ hδ
    filter_upwards [odd_top hdp F c hS hg1 h2g hfib hQ hnd δ hδ] with n hn X v hv h2
    exact hn X v hv (by omega)
  obtain ⟨c'', hS'', hc''⟩ := halve_setting hdp F c hS M hHD hMlow htop
  -- ENDPOINT on the halved lifts
  have hEP'' : ∀ᶠ n in Uf, min (cdist (F.p n) (c'' n).q) (cdist (F.p n) ((c'' n).q - (c'' n).P)) ≤
      K * (c'' n).maxE := by
    filter_upwards [hS''.lift, linear_cut hdp F c hS (by norm_num : (0 : ℝ) < 1 / 10) le_rfl] with n hl hlc
    have := F.fact n
    exact hEPK (F.p n) (F.A n) (F.B n) (F.C n) (c'' n) (F.extremal n) hl hlc.2.1
  obtain ⟨c3, hS3, hq3, hsh⟩ := endpoint_shift F c'' hS'' hK hEP''
  -- class data of the new lift
  obtain ⟨g₃, Kb₃, hD₃⟩ := class_profiles_all hL3 hdp hEx hK F c3 hS3 (hq3.mono fun n h => h.2)
  have hD₃' : ClassData F c3 g₃ Kb₃ := hD₃
  obtain ⟨hg₃1, hg₃10, -⟩ := hD₃
  have hgr : (0 : ℝ) < g₃ := by exact_mod_cast (show (0 : ℤ) < g₃ by omega)
  -- sparse at zero
  have hV3 : ∀ᶠ n in Uf, ∀ T : Fin 3, ∀ v3 ∈ (c3 n).V T, ∃ v ∈ (c n).V T,
      v3 = (c3 n).L T - hv (F.p n) (M n T) v := by
    filter_upwards [hc''] with n hn T v3 hv3
    obtain ⟨h, he⟩ := hn
    obtain ⟨k, hk⟩ := hsh n
    obtain ⟨s, hs, rfl⟩ := LiftCfg.mem_V.1 hv3
    have hsS : s ∈ (c n).hS (M n) T := by
      have : (c3 n).S T = (c'' n).S T := by rw [hk]; rfl
      rw [this, he] at hs; exact hs
    obtain ⟨v, hv', rfl⟩ := mem_image.1 hsS
    exact ⟨v, hv', rfl⟩
  have heven : ∀ᶠ n in Uf, ∀ T : Fin 3, ∀ v ∈ (c n).V T, v % 2 = 0 → hv (F.p n) (M n T) v ≤ M n T / 2 := by
    filter_upwards [hHD] with n h T v hv' he
    exact (LiftCfg.hv_bounds h T hv').2.2.1 he
  have hM : ∀ᶠ n in Uf, ∀ T : Fin 3, M n T ≤ (c n).L T := by
    filter_upwards [hHD] with n h T
    exact (LiftCfg.V_range (h.mem T)).2
  have hsp : ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g₃ →
      dens (fun n => cls ((c3 n).V T) g₃ r) F.p (1 / (16 * g₃)) = 0 := fun T r hr0 hrg =>
    halve_sparse F c c3 hS hS3 M hV3 heven hM (odd_few F c hS htop) hg₃1 hg₃10 T hr0 hrg
  exact ⟨c3, hS3, hq3, sparse_case hHS hHG hdp F c3 hS3 (hq3.mono fun n h => h.2) hD₃' (by positivity) hsp⟩

-- ===== LimitFormsProof =====

/-- **LIMITFORMS + THREERESIDUES** (items 2.4–2.7), from 1.5(c) (`DiamPairStmt`), 2.3 (`LossGeThreeStmt`),
1.5(b) (`NoIntIsoStmt`), EXCHANGE (3) (`ExchangeStmt`), HIGHSPARSE, HIGHGAP and ENDPOINT. -/
theorem limitForms_of (hdp : DiamPairStmt) (hL3 : LossGeThreeStmt) (hni : NoIntIsoStmt) (hEx : ExchangeStmt)
    (hHS : HighSparseStmt) (hHG : HighGapStmt) (hEP : EndpointStmt) : LimitFormsStmt := by
  classical
  intro F hHT
  obtain ⟨K, hKdef⟩ : ∃ K : ℤ, K = 2 ^ (10 ^ 12) := ⟨_, rfl⟩
  have hK : 0 < K := hKdef ▸ pow_pos (by norm_num) _
  have hEPK : EndpointK K := hKdef ▸ endpointK_of hEP
  obtain ⟨c, hS, hq⟩ := limit_setting hdp hEP F hHT
  rw [← hKdef] at hq
  rw [← hKdef]
  clear hKdef
  obtain ⟨g, Kb, hD⟩ := class_profiles_all hL3 hdp hEx hK F c hS (hq.mono fun n h => h.2)
  have hD' : ClassData F c g Kb := hD
  obtain ⟨hg1, hg10, hdat⟩ := hD
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set Lp : Fin 3 → ℤ → Set ℝ := fun T r => limPts (chPts (fun n => cls ((c n).V T) g r) F.p
      (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1))
  -- a uniform gap below all positive limit breakpoints
  have hgap : ∀ (T : Fin 3) (r : ℕ), (r : ℤ) < g → ∃ e > (0 : ℝ), ∀ β ∈ Lp T r, β ∉ Set.Ioo 0 e := by
    intro T r hr
    obtain ⟨-, C, -, -, -, hC, -⟩ := hdat T r (Nat.cast_nonneg r) hr
    exact limPts_gap _ C hC
  choose! e he0 he using hgap
  have hrange : ∀ r ∈ range g.toNat, (r : ℤ) < g := fun r hr => by have := mem_range.1 hr; omega
  obtain ⟨m, hm0, hm⟩ := uniform_pos (univ ×ˢ range g.toNat) (fun x => e x.1 x.2)
    (fun x hx => he0 x.1 x.2 (hrange x.2 (mem_product.1 hx).2))
  set η₁ := min m (1 / 4 / g) / 2
  have hmin1 := min_le_left m (1 / 4 / g)
  have hmin2 := min_le_right m (1 / 4 / g)
  have hminpos : 0 < min m (1 / 4 / g) := lt_min hm0 (by positivity)
  have hη₁ : 0 < η₁ := by positivity
  have hη₁m : η₁ < m := by simp only [η₁]; linarith
  have hη₁κ : η₁ < 1 / 2 / g := by
    have : (1 : ℝ) / 4 / g < 1 / 2 / g := by
      apply div_lt_div_of_pos_right _ hgr; norm_num
    simp only [η₁]; linarith
  have hκ1 : (1 : ℝ) / 2 / g ≤ 1 := by
    rw [div_le_iff₀ hgr]; have : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    linarith
  -- each class is `0` or the identity on `[0, η₁]`
  have hdich : ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g →
      (∀ t, 0 ≤ t → t ≤ η₁ → dens (fun n => cls ((c n).V T) g r) F.p t = 0) ∨
        (∀ t, 0 ≤ t → t ≤ η₁ → dens (fun n => cls ((c n).V T) g r) F.p t = t) := by
    intro T r hr0 hrg
    obtain ⟨hP, C, -, -, -, -, hpc⟩ := hdat T r hr0 hrg
    refine zero_dichotomy hP hη₁ fun s u hs hsu hu => hpc s u hs.le hsu (by linarith) fun β hβ hβL => ?_
    have hr' : r.toNat ∈ range g.toNat := mem_range.2 (by omega)
    have h1 := hm (T, r.toNat) (mem_product.2 ⟨mem_univ _, hr'⟩)
    simp only at h1
    have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    have h2 := he T r.toNat (by omega) β (by rw [hcast]; exact hβL)
    exact h2 ⟨lt_of_lt_of_le hs hβ.1, by linarith [hβ.2]⟩
  by_cases hall : ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g → dens (fun n => cls ((c n).V T) g r) F.p η₁ = 0
  · exact ⟨c, hS, hq, sparse_case hHS hHG hdp F c hS (hq.mono fun n h => h.2) hD' hη₁ hall⟩
  · push Not at hall
    obtain ⟨T, r₀, hr0, hrg, hne⟩ := hall
    have hid : ∀ t, 0 ≤ t → t ≤ η₁ → dens (fun n => cls ((c n).V T) g r₀) F.p t = t := by
      rcases hdich T r₀ hr0 hrg with h | h
      · exact absurd (h η₁ hη₁.le le_rfl) hne
      · exact h
    have hrr : r₀ % g = r₀ := Int.emod_eq_of_lt hr0 hrg
    have hr₀ : ∀ t, 0 ≤ t → t ≤ η₁ → dens (fun n => cls ((c n).V 0) g (r₀ % g)) F.p t = t := by
      intro t ht0 ht
      have := side_to_zero hdp F c hS hg1 T r₀ ht0 (ht.trans hη₁κ.le)
      rw [hrr] at this ⊢
      rw [← this]; exact hid t ht0 ht
    obtain ⟨h, h2, hhg, hreal, hfib⟩ := dense_index hdp F c hS hg1 hη₁ hη₁κ hr₀
    obtain ⟨δ, hδ, hcut⟩ := dense_divcut F c hg1 hhg hreal
    have h3 := dense_h_le_three hL3 hdp F c hS hδ hcut
    have hh : h = 2 ∨ h = 3 := by omega
    rcases hh with rfl | rfl
    · exact dense_two_case hHS hHG hdp hL3 hEx hK hEPK F c hS hg1 hhg hfib
    · exact (dense_three_case hL3 hdp hni F c hS (hq.mono fun n h => h.1) hg1 hhg hfib hδ hcut).elim

/-- **LIMITFORMS** with HIGHSPARSE and HIGHGAP discharged: from 1.5(c), 2.3, 1.5(b), EXCHANGE (3), block B2's
`four_runs` and `runs_le_zruns` (as statements) and ENDPOINT. -/
theorem limitForms_proved (hdp : DiamPairStmt) (hL3 : LossGeThreeStmt) (hni : NoIntIsoStmt) (hEx : ExchangeStmt)
    (hFR : FourRunsStmt) (hRL : RunsLeStmt) (hEP : EndpointStmt) : LimitFormsStmt :=
  limitForms_of hdp hL3 hni hEx (highSparse_proved hdp hL3) (highGap_proved hdp hL3 hFR hRL) hEP

/-- **ENDPOINT from its interior and exterior cases** (explicit constant `2^(10^12)`). -/
theorem endpoint_of_cases (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hInt : EndInterior (2 ^ (10 ^ 12)))
    (hExt : EndExterior (2 ^ (10 ^ 12))) : EndpointStmt := by
  have hK : (100 : ℤ) ≤ 2 ^ (10 ^ 12) :=
    calc (100 : ℤ) ≤ 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (10 ^ 12) := pow_le_pow_right₀ (by norm_num) (by norm_num)
  exact endpointK_of_cases hL3 hdp hK hInt hExt

-- ===== ExternalOutliers =====

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- **No external outlier** (TIPS l.85–99): two dense ends of index `3`, low outlier indices `F_V` through
`K` (`K ≥ D/3 + 1`, `6K + N < q`), `Y = 1` with `f_Y > 0` maximal and all its outlier indices beyond
`m = D₁/3`, labels `D₀ ≤ D₂`; size data as in `strip_outlier_false`. -/
theorem outer_outlier_false {N K : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hq : 2 * N < c.q)
    (hq' : 2 * N < c.q') (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → 3 ∣ x) (h3D : ∀ i, 3 ∣ c.D i)
    (hK : ∀ i, c.D i / 3 + 1 ≤ K) (hKq : 6 * K + N < c.q)
    (hF : (c.outF 1 K).Nonempty) (hmax : (c.outF 0 K).card ≤ (c.outF 1 K).card ∧
      (c.outF 2 K).card ≤ (c.outF 1 K).card)
    (hbeyond : ∀ s ∈ c.outF 1 K, c.D 1 / 3 < s) (hnl : c.D 0 ≤ c.D 2)
    (he : ∀ i, 0 ≤ c.ee i) (hodd : (c.D 0 + c.D 1 + c.D 2) % 2 = 1)
    (hlarge : 2 ≤ c.D 1 / 3 ∨ 2 ≤ c.D 2 / 3 ∨ 2 ≤ c.D 0 / 3)
    (htXZ : c.ee 0 = 0 → c.ee 2 = 0 → 2 ≤ c.D 1 / 3) (htYZ : c.ee 1 = 0 → c.ee 2 = 0 → 2 ≤ c.D 0 / 3) :
    False := by
  have h30 := h3D 0; have h31 := h3D 1; have h32 := h3D 2
  have hK0 := hK 0; have hK1 := hK 1; have hK2 := hK 2
  have hm0 : 0 ≤ c.D 1 / 3 := by have := (hD 1).1; omega
  obtain ⟨b0, b1, b2⟩ := c.budgets hD hq hq' hlo
  have sX := c.seven_X (K := K) hD hq hq' hlo h31 (by omega) (by omega)
  have sZ := c.seven_Z (K := K) hD hq hq' hlo h31 (by omega) (by omega)
  have sY := c.seven_Y (K := K) hD hq hq' hlo h30 h32 (by omega) (by omega) hKq
  have f0 := c.D_from_E 0; have f1 := c.D_from_E 1; have f2 := c.D_from_E 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at f0 f1 f2
  -- integer addition at `d = m` and `d = m + 1`
  have am := c.add_outliers (K := K) (d := c.D 1 / 3) hm0 hF (fun s hs => (hbeyond s hs).le)
  have am1 := c.add_outliers (K := K) (d := c.D 1 / 3 + 1) (by omega) hF (fun s hs => hbeyond s hs)
  -- direct candidate losses
  have lZm := c.lost_ge_missing 2 (c.D 1) (c.D 1 / 3)
  have lXm := c.lost_ge_missing 0 (c.D 1) (c.D 1 / 3)
  have lXn := c.lost_ge_missing 0 (c.D 2) (c.D 2 / 3)
  have lZl := c.lost_ge_missing 2 (c.D 0) (c.D 0 / 3)
  have gX := c.hMiss_growth 0 (d := c.D 2 / 3) (d' := c.D 1 / 3 + 1) (by have := (hD 2).1; omega)
  have gZ := c.hMiss_growth 2 (d := c.D 0 / 3) (d' := c.D 1 / 3 + 1) (by have := (hD 0).1; omega)
  have nn : ∀ F : Finset ℤ, (0 : ℤ) ≤ F.card := fun F => by positivity
  have := nn (lostI (c.chS 2 (c.D 1)) (c.D 1 / 3)); have := nn (lostI (c.chS 1 (c.D 2)) (c.D 2 / 3))
  have := nn (lostI (c.chS 0 (c.D 2)) (c.D 2 / 3)); have := nn (lostI (c.chS 2 (c.D 0)) (c.D 0 / 3))
  have := nn (lostI (c.chS 1 (c.D 0)) (c.D 0 / 3)); have := nn (lostI (c.chS 0 (c.D 1)) (c.D 1 / 3))
  have he0 := he 0; have he1 := he 1; have he2 := he 2
  have hmx0 : ((c.outF 0 K).card : ℤ) ≤ (c.outF 1 K).card := by exact_mod_cast hmax.1
  have hmx2 : ((c.outF 2 K).card : ℤ) ≤ (c.outF 1 K).card := by exact_mod_cast hmax.2
  change ((c.hMiss 2 K).card : ℤ) - (c.outF 1 K).card ≤ _ at sX
  change ((c.hMiss 0 K).card : ℤ) - (c.outF 1 K).card ≤ _ at sZ
  change ((c.hMiss 0 K).card : ℤ) + (c.hMiss 2 K).card - (c.outF 0 K).card - (c.outF 2 K).card ≤ _ at sY
  change ((c.hMiss 2 (c.D 1 / 3)).card : ℤ) ≤ _ at lZm
  change ((c.hMiss 0 (c.D 1 / 3)).card : ℤ) ≤ _ at lXm
  change ((c.hMiss 0 (c.D 2 / 3)).card : ℤ) ≤ _ at lXn
  change ((c.hMiss 2 (c.D 0 / 3)).card : ℤ) ≤ _ at lZl
  refine DenseNum.outside (m := c.D 1 / 3) (n := c.D 2 / 3) (l := c.D 0 / 3)
    (x := c.D 2 / 3 + c.D 1 / 3 + 2 - c.E 0) (y := c.D 2 / 3 + c.D 0 / 3 + 2 - c.E 1)
    (z := c.D 0 / 3 + c.D 1 / 3 + 2 - c.E 2) (ex := c.ee 0) (ey := c.ee 1) (ez := c.ee 2)
    ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨he0, he1, he2⟩, by omega,
      by omega, by omega, by omega, hlarge, htXZ, htYZ⟩ (by omega) ?_
  exact DenseNum.rounded (a := (c.hMiss 0 (c.D 1 / 3 + 1)).card) (b := (c.hMiss 2 (c.D 1 / 3 + 1)).card)
    (c := (c.hMiss 0 (c.D 2 / 3)).card) (d := (c.hMiss 2 (c.D 0 / 3)).card)
    (by omega) (by omega) (by omega) (by omega)

/-- Symmetric size data for two dense ends of index `3`. -/
structure DenseData3 (c : LiftCfg p) : Prop where
  ee_nonneg : ∀ i, 0 ≤ c.ee i
  odd : (c.D 0 + c.D 1 + c.D 2) % 2 = 1
  large : ∃ i, 2 ≤ c.D i / 3
  tied : ∀ i, c.ee (i + 1) = 0 → c.ee (i + 2) = 0 → 2 ≤ c.D i / 3

theorem DenseData3.rot {c : LiftCfg p} (h : DenseData3 c) : DenseData3 c.rot where
  ee_nonneg i := by rw [rot_ee]; exact h.ee_nonneg _
  odd := by rw [rot_D, rot_D, rot_D]; have := h.odd; simp only [show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]; omega
  large := by obtain ⟨i, hi⟩ := h.large; exact ⟨i + 2, by rw [rot_D]; simpa [add_assoc] using hi⟩
  tied i := by
    rw [rot_ee, rot_ee, rot_D]
    have := h.tied (i + 1)
    simpa only [add_assoc, add_comm (1 : Fin 3)] using this

theorem DenseData3.swap {c : LiftCfg p} (h : DenseData3 c) : DenseData3 c.swap02 where
  ee_nonneg i := by
    fin_cases i
    · exact (swap02_ee0 (c := c)) ▸ h.ee_nonneg 2
    · exact (swap02_ee1 (c := c)) ▸ h.ee_nonneg 1
    · exact (swap02_ee2 (c := c)) ▸ h.ee_nonneg 0
  odd := by rw [swap02_D0, swap02_D1, swap02_D2]; have := h.odd; omega
  large := by
    obtain ⟨i, hi⟩ := h.large
    fin_cases i
    · exact ⟨2, by show 2 ≤ c.swap02.D 2 / 3; rw [swap02_D2]; exact hi⟩
    · exact ⟨1, by show 2 ≤ c.swap02.D 1 / 3; rw [swap02_D1]; exact hi⟩
    · exact ⟨0, by show 2 ≤ c.swap02.D 0 / 3; rw [swap02_D0]; exact hi⟩
  tied i := by
    fin_cases i
    · intro a b
      change c.swap02.ee 1 = 0 at a; change c.swap02.ee 2 = 0 at b
      rw [swap02_ee1] at a; rw [swap02_ee2] at b
      show 2 ≤ c.swap02.D 0 / 3; rw [swap02_D0]
      exact h.tied 2 (by change c.ee 0 = 0; exact b) (by change c.ee 1 = 0; exact a)
    · intro a b
      change c.swap02.ee 2 = 0 at a; change c.swap02.ee 0 = 0 at b
      rw [swap02_ee2] at a; rw [swap02_ee0] at b
      show 2 ≤ c.swap02.D 1 / 3; rw [swap02_D1]
      exact h.tied 1 (by change c.ee 2 = 0; exact b) (by change c.ee 0 = 0; exact a)
    · intro a b
      change c.swap02.ee 0 = 0 at a; change c.swap02.ee 1 = 0 at b
      rw [swap02_ee0] at a; rw [swap02_ee1] at b
      show 2 ≤ c.swap02.D 2 / 3; rw [swap02_D2]
      exact h.tied 0 (by change c.ee 1 = 0; exact b) (by change c.ee 2 = 0; exact a)

/-- Hypotheses of the dense-dense outlier argument, symmetric in the sides. -/
structure DenseSetting3 (c : LiftCfg p) (N K : ℤ) : Prop where
  hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N
  hq : 2 * N < c.q
  hq' : 2 * N < c.q'
  hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → 3 ∣ x
  h3D : ∀ i, 3 ∣ c.D i
  hK : ∀ i, c.D i / 3 + 1 ≤ K
  hKq : 6 * K + N < c.q

theorem DenseSetting3.rot {c : LiftCfg p} {N K : ℤ} (h : DenseSetting3 c N K) : DenseSetting3 c.rot N K where
  hD i := by rw [rot_D]; exact h.hD _
  hq := h.hq
  hq' := by rw [rot_q']; exact h.hq'
  hlo j := h.hlo (j + 1)
  h3D i := by rw [rot_D]; exact h.h3D _
  hK i := by rw [rot_D]; exact h.hK _
  hKq := h.hKq

theorem DenseSetting3.swap {c : LiftCfg p} {N K : ℤ} (h : DenseSetting3 c N K) : DenseSetting3 c.swap02 N K where
  hD i := by
    fin_cases i
    · show 0 ≤ c.swap02.D 0 ∧ c.swap02.D 0 ≤ N; rw [swap02_D0]; exact h.hD 2
    · show 0 ≤ c.swap02.D 1 ∧ c.swap02.D 1 ≤ N; rw [swap02_D1]; exact h.hD 1
    · show 0 ≤ c.swap02.D 2 ∧ c.swap02.D 2 ≤ N; rw [swap02_D2]; exact h.hD 0
  hq := h.hq
  hq' := by rw [swap02_q']; exact h.hq'
  hlo j := by
    fin_cases j
    · exact h.hlo 2
    · exact h.hlo 1
    · exact h.hlo 0
  h3D i := by
    fin_cases i
    · show 3 ∣ c.swap02.D 0; rw [swap02_D0]; exact h.h3D 2
    · show 3 ∣ c.swap02.D 1; rw [swap02_D1]; exact h.h3D 1
    · show 3 ∣ c.swap02.D 2; rw [swap02_D2]; exact h.h3D 0
  hK i := by
    fin_cases i
    · show c.swap02.D 0 / 3 + 1 ≤ K; rw [swap02_D0]; exact h.hK 2
    · show c.swap02.D 1 / 3 + 1 ≤ K; rw [swap02_D1]; exact h.hK 1
    · show c.swap02.D 2 / 3 + 1 ≤ K; rw [swap02_D2]; exact h.hK 0
  hKq := h.hKq

/-- Low outliers on side `1`, maximal, labels `D₀ ≤ D₂`. -/
theorem low_outlier_core {N K : ℤ} (hs : DenseSetting3 c N K) (hd : DenseData3 c)
    (hF : (c.outF 1 K).Nonempty) (hmax : (c.outF 0 K).card ≤ (c.outF 1 K).card ∧
      (c.outF 2 K).card ≤ (c.outF 1 K).card) (hnl : c.D 0 ≤ c.D 2) : False := by
  have hlarge : 2 ≤ c.D 1 / 3 ∨ 2 ≤ c.D 2 / 3 ∨ 2 ≤ c.D 0 / 3 := by
    obtain ⟨i, hi⟩ := hd.large
    fin_cases i
    · exact Or.inr (Or.inr hi)
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
  have htXZ : c.ee 0 = 0 → c.ee 2 = 0 → 2 ≤ c.D 1 / 3 := fun a b => hd.tied 1 b a
  have htYZ : c.ee 1 = 0 → c.ee 2 = 0 → 2 ≤ c.D 0 / 3 := fun a b => hd.tied 0 a b
  by_cases hstrip : ∃ s ∈ c.outF 1 K, s ≤ c.D 1 / 3
  · obtain ⟨s, hsF, hsm⟩ := hstrip
    simp only [outF, mem_filter, mem_Icc] at hsF
    exact c.strip_outlier_false hs.hD hs.hq hs.hq' hs.hlo hs.h3D hsF.2 hsF.1.1 hsm hnl hd.ee_nonneg hd.odd
      hlarge htXZ htYZ
  · push Not at hstrip
    exact c.outer_outlier_false hs.hD hs.hq hs.hq' hs.hlo hs.h3D hs.hK hs.hKq hF hmax hstrip hnl
      hd.ee_nonneg hd.odd hlarge htXZ htYZ

/-- Low outliers on side `1`, maximal. -/
theorem low_outlier_at1 {N K : ℤ} (hs : DenseSetting3 c N K) (hd : DenseData3 c)
    (hF : (c.outF 1 K).Nonempty) (hmax : (c.outF 0 K).card ≤ (c.outF 1 K).card ∧
      (c.outF 2 K).card ≤ (c.outF 1 K).card) : False := by
  by_cases hnl : c.D 0 ≤ c.D 2
  · exact low_outlier_core hs hd hF hmax hnl
  · exact low_outlier_core (c := c.swap02) hs.swap hd.swap hF ⟨hmax.2, hmax.1⟩
      (by rw [swap02_D0, swap02_D2]; omega)

/-- **No low outlier** at two dense ends of index `3` (TIPS l.71–99). -/
theorem low_outlier_false {N K : ℤ} (hs : DenseSetting3 c N K) (hd : DenseData3 c)
    (hF : ∃ V, (c.outF V K).Nonempty) : False := by
  obtain ⟨V, hV⟩ := hF
  have hpos : 0 < (c.outF V K).card := card_pos.2 hV
  set f0 := (c.outF 0 K).card with hf0
  set f1 := (c.outF 1 K).card with hf1
  set f2 := (c.outF 2 K).card with hf2
  have hVle : (c.outF V K).card ≤ max f0 (max f1 f2) := by
    fin_cases V
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  by_cases h1 : f0 ≤ f1 ∧ f2 ≤ f1
  · exact low_outlier_at1 hs hd (card_pos.1 (by omega)) h1
  by_cases h2 : f0 ≤ f2 ∧ f1 ≤ f2
  · -- `Y = 2`: rotate once
    exact low_outlier_at1 (c := c.rot) hs.rot hd.rot (card_pos.1 (show 0 < f2 by omega))
      ⟨show f1 ≤ f2 from h2.2, show f0 ≤ f2 from h2.1⟩
  · -- `Y = 0`: rotate twice
    exact low_outlier_at1 (c := c.rot.rot) hs.rot.rot hd.rot.rot (card_pos.1 (show 0 < f0 by omega))
      ⟨show f2 ≤ f0 by omega, show f1 ≤ f0 by omega⟩

theorem swapEnds_ee (i : Fin 3) : c.swapEnds.ee i = c.ee i := by
  unfold ee r; simp only [swapEnds_sz]

theorem DenseData3.swapEnds {c : LiftCfg p} (h : DenseData3 c) : DenseData3 c.swapEnds where
  ee_nonneg i := by rw [swapEnds_ee]; exact h.ee_nonneg i
  odd := by simp only [swapEnds_D]; exact h.odd
  large := by simpa only [swapEnds_D] using h.large
  tied i := by simp only [swapEnds_ee, swapEnds_D]; exact h.tied i

/-- **No high outlier** (the low case after `swapEnds`). -/
theorem high_outlier_false {N K : ℤ} (hs : DenseSetting3 c.swapEnds N K) (hd : DenseData3 c)
    (hF : ∃ V, (c.swapEnds.outF V K).Nonempty) : False :=
  low_outlier_false hs hd.swapEnds hF

/-- **No outlier at all** (TIPS l.101): residues `0, λ` only, `λ ≡ L ≡ −p`, and the height
`2t − p·1_{t ≡ λ}` of the deficits contradicts `NoIntIsoStmt` (`index_three_height`). -/
theorem no_outlier_false (hni : NoIntIsoStmt) [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) (hr : 1 ≤ trioR A B C) {N : ℤ} (hp3 : (p : ℤ) % 3 ≠ 0)
    (h3D : ∀ i, 3 ∣ c.D i) (hq3 : c.q % 3 ≠ 0) (hq'3 : c.q' % 3 ≠ 0) (hDN : ∀ i, c.D i ≤ N)
    (hhi : ∀ j, ∀ v ∈ c.V j, v ≤ N → 3 ∣ v) (hnone : ∀ j, ∀ x ∈ c.S j, x % 3 ≠ c.q % 3) : False := by
  have d0 := c.D_eq 0; have d1 := c.D_eq 1; have d2 := c.D_eq 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at d0 d1 d2
  have h30 := h3D 0; have h31 := h3D 1; have h32 := h3D 2
  have hqq : c.q + c.q' = c.L 0 + c.L 1 + c.L 2 - p := by unfold q' P; ring
  -- all `L ≡ λ`, `q ≡ q' ≡ −λ`
  have hL : ∀ j, c.L j % 3 = c.L 0 % 3 := by intro j; fin_cases j <;> simp <;> omega
  have hL1 := hL 1; have hL2 := hL 2
  have hq : 3 ∣ c.q + c.L 0 := by
    have a1 : c.q % 3 = 1 ∨ c.q % 3 = 2 := by omega
    have a2 : c.q' % 3 = 1 ∨ c.q' % 3 = 2 := by omega
    have a3 : c.L 0 % 3 = 0 ∨ c.L 0 % 3 = 1 ∨ c.L 0 % 3 = 2 := by omega
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 | a3 <;> omega
  have hl0 : c.L 0 % 3 = 1 ∨ c.L 0 % 3 = 2 := by omega
  apply index_three_height hni hE c hc hr 0 2 (c.L 0) (by omega) (Or.inr rfl) (by omega)
  · intro j _ s hs
    have := hnone j s hs
    have := hL j
    rcases hl0 with h | h <;> omega
  · intro j _ s hs hle
    have hv : c.L j - s ∈ c.V j := mem_image.2 ⟨s, hs, rfl⟩
    have := hhi j _ hv (hle.trans (hDN 0))
    omega

/-- **Two dense ends of index `3`** (TIPS "Both ends dense", l.71–101): every point of residue `q (mod 3)`
(an outlier) lies within `3K` of `q` (low) or its deficit within `3K` of `q'` (high); then low outliers,
high outliers and the absence of outliers are all impossible. -/
theorem dense3_false (hni : NoIntIsoStmt) [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) (hr : 1 ≤ trioR A B C) {N K : ℤ} (hs : DenseSetting3 c N K)
    (hs' : DenseSetting3 c.swapEnds N K) (hd : DenseData3 c) (hp3 : (p : ℤ) % 3 ≠ 0)
    (hq3 : c.q % 3 ≠ 0) (hq'3 : c.q' % 3 ≠ 0) (hhi : ∀ j, ∀ v ∈ c.V j, v ≤ N → 3 ∣ v)
    (hloc : ∀ j, ∀ x ∈ c.S j, x % 3 = c.q % 3 →
      (∃ s, 0 ≤ s ∧ s ≤ K ∧ x = c.q - 3 * s) ∨ (∃ s, 0 ≤ s ∧ s ≤ K ∧ c.L j - x = c.q' - 3 * s)) : False := by
  by_cases hex : ∃ j, ∃ x ∈ c.S j, x % 3 = c.q % 3
  · obtain ⟨j, x, hx, hxq⟩ := hex
    rcases hloc j x hx hxq with ⟨s, hs0, hsK, rfl⟩ | ⟨s, hs0, hsK, hdef⟩
    · exact low_outlier_false hs hd ⟨j, ⟨s, mem_filter.2 ⟨mem_Icc.2 ⟨hs0, hsK⟩, hx⟩⟩⟩
    · refine high_outlier_false hs' hd ⟨j, ⟨s, mem_filter.2 ⟨mem_Icc.2 ⟨hs0, hsK⟩, ?_⟩⟩⟩
      rw [swapEnds_q, swapEnds_S, ← hdef]
      exact mem_image.2 ⟨x, hx, rfl⟩
  · push Not at hex
    exact no_outlier_false hni hE hc hr hp3 hs.h3D hq3 hq'3 (fun i => (hs.hD i).2) hhi hex

/-- **Two dense ends** (I8, TIPS "Both ends dense"): low points through `N` multiples of `h ≥ 2`, high deficits
of `k ≥ 2`; a collision on every pair, three opposite a largest side; then `h = k = 3` and `dense3_false`. -/
theorem dense_dense_false (hni : NoIntIsoStmt) [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) (hr : 1 ≤ trioR A B C) {h k N K : ℤ} (hh : 2 ≤ h) (hk : 2 ≤ k)
    (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → h ∣ x) (hhi : ∀ j, ∀ v ∈ c.V j, v ≤ N → k ∣ v)
    (hcoll : ∀ i, (c.colS i).Nonempty) (h3max : ∀ i, (∀ j, c.sz j ≤ c.sz i) → 3 ≤ (c.colS i).card)
    (he : ∀ i, 0 ≤ c.ee i) (hodd : (c.D 0 + c.D 1 + c.D 2) % 2 = 1)
    (hK : ∀ i, c.D i / 3 + 1 ≤ K) (hKq : 6 * K + N < c.q) (hKq' : 6 * K + N < c.q')
    (hp3 : (p : ℤ) % 3 ≠ 0) (hqh : ¬ h ∣ c.q) (hq'k : ¬ k ∣ c.q')
    (hloc : h = 3 → k = 3 → (∀ i, 3 ∣ c.D i) → ∀ j, ∀ x ∈ c.S j, x % h = c.q % h →
      (∃ s, 0 ≤ s ∧ s ≤ K ∧ x = c.q - h * s) ∨ (∃ s, 0 ≤ s ∧ s ≤ K ∧ c.L j - x = c.q' - k * s)) : False := by
  have hee : ∀ i, c.ee i = c.sz i - c.r - 3 := fun i => rfl
  obtain ⟨i0, hi0⟩ := c.exists_max
  have h3e : c.ee 0 + c.ee 1 + c.ee 2 = 0 → ∀ i, 3 ≤ (c.colS i).card := by
    intro h0 i
    apply h3max i
    have := he 0; have := he 1; have := he 2
    have e0 := hee 0; have e1 := hee 1; have e2 := hee 2
    intro j; fin_cases j <;> fin_cases i <;> simp <;> omega
  have f0 := c.D_from_E 0; have f1 := c.D_from_E 1; have f2 := c.D_from_E 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl] at f0 f1 f2
  obtain ⟨rfl, rfl⟩ := c.dense_index_three (e := c.ee 0 + c.ee 1 + c.ee 2) hh hk hD hq hq' hlo hhi hcoll
    ⟨i0, h3max i0 hi0⟩ h3e ⟨by have := he 0; have := he 1; have := he 2; omega, by omega⟩ (by omega)
  -- `3 ∣ D_i` from a collision
  have h3D : ∀ i, 3 ∣ c.D i := fun i => by
    obtain ⟨s, hs⟩ := hcoll i
    have := c.colS_sub i (hD i).2 hlo hhi hs
    simp only [mem_filter] at this
    have := dvd_add this.2.1 this.2.2
    rwa [show s + (c.D i - s) = c.D i by ring] at this
  have cnt : ∀ i, 3 ≤ (c.colS i).card → 2 ≤ c.D i / 3 := fun i h3 => by
    have := card_le_card (c.colS_sub i (hD i).2 hlo hhi)
    have := ap_count (hD i).1 (by norm_num : (0 : ℤ) < 3) (h := 3) (k := 3) (D := c.D i)
      (fun t a _ => a)
    omega
  have hd : DenseData3 c :=
    { ee_nonneg := he, odd := hodd, large := ⟨i0, cnt i0 (h3max i0 hi0)⟩,
      tied := fun i a b => cnt i (h3max i (by
        have := he i; have e0 := hee i; have e1 := hee (i + 1); have e2 := hee (i + 2)
        intro j; fin_cases i <;> fin_cases j <;> simp at a b e0 e1 e2 this ⊢ <;> omega)) }
  have hs : DenseSetting3 c N K := ⟨hD, hq, hq', hlo, h3D, hK, hKq⟩
  have hs' : DenseSetting3 c.swapEnds N K :=
    ⟨fun i => by rw [swapEnds_D]; exact hD i, by rw [swapEnds_q]; exact hq', by rw [swapEnds_q']; exact hq,
      fun j x hx => hhi j x (by rw [← swapEnds_S]; exact hx), fun i => by rw [swapEnds_D]; exact h3D i,
      fun i => by rw [swapEnds_D]; exact hK i, by rw [swapEnds_q]; exact hKq'⟩
  exact dense3_false hni hE hc hr hs hs' hd hp3 (fun h0 => hqh (Int.dvd_of_emod_eq_zero h0))
    (fun h0 => hq'k (Int.dvd_of_emod_eq_zero h0)) hhi (hloc rfl rfl h3D)

-- ===== InteriorReduction =====

theorem swapEnds_E (i : Fin 3) : c.swapEnds.E i = c.E i := by
  unfold E r; simp only [swapEnds_sz, swapEnds_L]

theorem swapEnds_hiC (i : Fin 3) (N : ℤ) : c.swapEnds.hiC i N = c.loC i N := by
  unfold hiC loC; rw [swapEnds_V]

/-- A dense end of index `h` in the coordinates `T` (`c.S` low, `c.V` high) of length `Q` at the cut `N`:
the points through `N` are multiples of `h`, and every multiple of `h` in `[N/4, Q]` is a sum of points of
any two distinct sides (the sum assertion of ENDPOINT l.77). -/
def DenseEnd (T : Fin 3 → Finset ℤ) (Q N h : ℤ) : Prop :=
  2 ≤ h ∧ (∀ j, ∀ x ∈ T j, x ≤ N → h ∣ x) ∧
    ∀ j k, j ≠ k → ∀ t, N / 4 ≤ t → t ≤ Q → h ∣ t → ∃ y ∈ T j, ∃ z ∈ T k, y + z = t

end LiftCfg

open LiftCfg in
/-- **The interior structure** (ENDPOINT (E2)–(E4), I1–I5; a named statement): at one cut `N`, half cut
`M`, each end is either sparse (few points of the sparse ends in `(M, N]`) or dense with the sum
assertion. -/
def InteriorStructureStmt (K : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p), Extremal A B C →
    c.IsLiftOf (side A B C) → 10 ≤ trioR A B C → 0 < c.q → c.q < c.P →
      K * c.maxE < c.q → K * c.maxE < c.P - c.q →
    ∃ M N : ℤ, 0 ≤ M ∧ 2 * M ≤ N ∧ (∀ i, c.D i ≤ M) ∧ 12 * (2 * c.maxE + 1) ≤ N ∧ 2 * N < c.q ∧
      2 * N < c.q' ∧
      ((100 * ((c.nEnds 0 N - c.nEnds 0 M) + (c.nEnds 1 N - c.nEnds 1 M) + (c.nEnds 2 N - c.nEnds 2 M)) ≤ c.maxE) ∨
       (∃ h, DenseEnd c.S c.q N h ∧ 100 * ((((c.hiC 0 N).card : ℤ) - (c.hiC 0 M).card) +
          (((c.hiC 1 N).card : ℤ) - (c.hiC 1 M).card) + (((c.hiC 2 N).card : ℤ) - (c.hiC 2 M).card)) ≤ c.maxE) ∨
       (∃ k, DenseEnd c.V c.q' N k ∧ 100 * ((((c.loC 0 N).card : ℤ) - (c.loC 0 M).card) +
          (((c.loC 1 N).card : ℤ) - (c.loC 1 M).card) + (((c.loC 2 N).card : ℤ) - (c.loC 2 M).card)) ≤ c.maxE) ∨
       (∃ h k, DenseEnd c.S c.q N h ∧ DenseEnd c.V c.q' N k))

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- The setup facts used by the interior endgames (TIPS l.13–17). -/
theorem interior_setup (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C) :
    (∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * c.maxE) ∧
    (3 ≤ c.maxE ∧ c.maxE + 3 ≤ c.E 0 + c.E 1 + c.E 2 ∧ 7 ≤ c.E 0 + c.E 1 + c.E 2) ∧
    (∀ i, 0 ≤ c.ee i) ∧ (c.D 0 + c.D 1 + c.D 2) % 2 = 1 ∧
    (c.ee 0 + c.ee 1 + c.ee 2 = 0 → 2 ≤ c.D 0 ∧ 2 ≤ c.D 1 ∧ 2 ≤ c.D 2) ∧
    c.D 0 + c.D 1 + c.D 2 = 2 * (c.E 0 + c.E 1 + c.E 2) - 9 - (c.ee 0 + c.ee 1 + c.ee 2) ∧
    (c.D 1 + c.D 2 ≤ (c.E 0 + c.E 1 + c.E 2) + c.E 0 - 6 ∧
      c.D 0 + c.D 2 ≤ (c.E 0 + c.E 1 + c.E 2) + c.E 1 - 6 ∧ c.D 0 + c.D 1 ≤ (c.E 0 + c.E 1 + c.E 2) + c.E 2 - 6) ∧
    (∀ i, (∀ j, c.sz j ≤ c.sz i) → 3 ≤ (c.colS i).card) := by
  obtain ⟨hW3, hEb, hDb, he, -, -, -⟩ := endpoint_setup hL3 hdp hE c hc hr
  have hodd := (odd_D_of_lift hE c hc (by omega)).1
  have h3max : ∀ i, (∀ j, c.sz j ≤ c.sz i) → 3 ≤ (c.colS i).card := fun i hi =>
    lastHoleLift_proved hL3 p A B C c hE hc hr i hi
  have f0 := c.D_from_E 0; have f1 := c.D_from_E 1; have f2 := c.D_from_E 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl] at f0 f1 f2
  have hee : ∀ i, c.ee i = c.sz i - c.r - 3 := fun i => rfl
  have he0 := he 0; have he1 := he 1; have he2 := he 2
  have hD0 := hDb 0; have hD1 := hDb 1; have hD2 := hDb 2
  have hE0 := hEb 0; have hE1 := hEb 1; have hE2 := hEb 2
  obtain ⟨X, hX⟩ := c.exists_maxE'
  obtain ⟨i0, hi0⟩ := c.exists_max
  have hbig := c.D_ge_two i0 (h3max i0 hi0)
  have htied : c.ee 0 + c.ee 1 + c.ee 2 = 0 → 2 ≤ c.D 0 ∧ 2 ≤ c.D 1 ∧ 2 ≤ c.D 2 := by
    intro h0
    have e0 := hee 0; have e1 := hee 1; have e2 := hee 2
    have all : ∀ i, ∀ j, c.sz j ≤ c.sz i := by intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
    exact ⟨c.D_ge_two 0 (h3max 0 (all 0)), c.D_ge_two 1 (h3max 1 (all 1)), c.D_ge_two 2 (h3max 2 (all 2))⟩
  have hoddm : (c.D 0 + c.D 1 + c.D 2) % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
  refine ⟨fun i => ⟨(hDb i).1, by have := (hDb i).2; omega⟩, ⟨hW3, ?_, ?_⟩, he, hoddm, htied, by omega,
    ⟨by omega, by omega, by omega⟩, h3max⟩
  · fin_cases X <;> simp at hX <;> omega
  · have hbig' : 2 ≤ c.D 0 + c.D 1 + c.D 2 := by fin_cases i0 <;> simp at hbig <;> omega
    rcases eq_or_lt_of_le (show 0 ≤ c.ee 0 + c.ee 1 + c.ee 2 by omega) with h0 | h0
    · have := htied h0.symm; omega
    · omega

/-- `p ≢ 0 (mod 3)` for a lifted extremal failure (`p = 4r + 9 + e ≥ 49`). -/
theorem p_mod_three [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C) (hc : c.IsLiftOf (side A B C))
    (hr : 10 ≤ trioR A B C) : (p : ℤ) % 3 ≠ 0 := by
  have hrr := c.r_of_lift hc
  have h0 := c.size_ge_of_lift hE hc 0; have h1 := c.size_ge_of_lift hE hc 1; have h2 := c.size_ge_of_lift hE hc 2
  have hp : (49 : ℤ) ≤ p := by unfold LiftCfg.r LiftCfg.sz at hrr h0 h1 h2; omega
  intro h3
  have : (3 : ℕ) ∣ p := by exact_mod_cast Int.dvd_of_emod_eq_zero h3
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Fact.out : p.Prime)).1 this
  omega

/-- **The interior case from the interior structure** (ENDPOINT l.73–97 given I1–I5). -/
theorem endInterior_of_structure (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hni : NoIntIsoStmt) {K : ℤ}
    (hstr : InteriorStructureStmt K) : EndInterior K := by
  intro p _ A B C c hE hc hr hq0 hqP hK1 hK2
  obtain ⟨hDb, hW, he, hodd, htied, htot, hpair, h3max⟩ := c.interior_setup hL3 hdp hE hc hr
  obtain ⟨M, N, hM, hMN, hDM, hN, hq, hq', hcase⟩ := hstr p A B C c hE hc hr hq0 hqP hK1 hK2
  have hDN : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N := fun i => ⟨(hDb i).1, by have := hDM i; omega⟩
  have hDM' : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ M := fun i => ⟨(hDb i).1, hDM i⟩
  have heven : 0 ≤ c.ee 0 + c.ee 1 + c.ee 2 ∧ (c.ee 0 + c.ee 1 + c.ee 2) % 2 = 0 := by
    have := he 0; have := he 1; have := he 2; omega
  rcases hcase with h2s | ⟨h, ⟨hh, hdiv, -⟩, hη⟩ | ⟨k, ⟨hk, hdiv, -⟩, hη⟩ | ⟨h, k, hlo, hhi⟩
  · exact c.two_sparse_end hDN hM hMN hq hq' hW h2s
  · exact c.one_sparse_end hh hDM' hM hMN hq hq' hdiv hW hη heven htied htot hpair
  · -- the low end sparse: reverse the ends
    refine c.swapEnds.one_sparse_end (h := k) (W := c.maxE) hk (fun i => by rw [swapEnds_D]; exact hDM' i) hM hMN
      (by rw [swapEnds_q]; exact hq') (by rw [swapEnds_q']; exact hq)
      (fun i x hx hxN => hdiv i x (by rw [← swapEnds_S]; exact hx) hxN)
      (by simp only [swapEnds_E]; exact hW) (by simp only [swapEnds_hiC]; exact hη) (e := c.ee 0 + c.ee 1 + c.ee 2)
      heven (by simp only [swapEnds_D]; exact htied) (by simp only [swapEnds_D, swapEnds_E]; exact htot)
      (by simp only [swapEnds_D, swapEnds_E]; exact hpair)
  · obtain ⟨hh, hdivL, hsumL⟩ := hlo
    obtain ⟨hk, hdivH, hsumH⟩ := hhi
    have hr1 : 1 ≤ trioR A B C := by omega
    have hW3 := hW.1
    refine c.dense_dense_false hni hE hc hr1 (K := N / 12) hh hk hDN hq hq' hdivL hdivH
      (fun i => by
        obtain ⟨s, hs, hs'⟩ := collision_exists hni hE c hc hr1 i
        exact ⟨s, mem_filter.2 ⟨hs, hs'⟩⟩) h3max he hodd
      (fun i => by have := hDb i; omega) (by omega) (by omega) (c.p_mod_three hE hc hr) ?_ ?_ ?_
    · -- `h ∤ q`
      intro hdq
      obtain ⟨y, hy, z, hz, hyz⟩ := hsumL 1 2 (by decide) c.q (by omega) le_rfl hdq
      exact c.avoid_low hy hz hyz
    · -- `k ∤ q'`
      intro hdq
      obtain ⟨y, hy, z, hz, hyz⟩ := hsumH 1 2 (by decide) c.q' (by omega) le_rfl hdq
      exact c.hi_avoid (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide)
        (q'_perm (by decide) (by decide) (by decide)) (zero_mem_V 0) hy hz (by rw [add_zero]; exact hyz)
    · -- outlier localization from the sum assertions
      rintro rfl rfl h3D j x hx hxq
      obtain ⟨a, b, hja, hjb, hab, hcov⟩ : ∃ a b : Fin 3, j ≠ a ∧ j ≠ b ∧ a ≠ b ∧ ∀ i, i = j ∨ i = a ∨ i = b := by
        fin_cases j
        · exact ⟨1, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
        · exact ⟨0, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
        · exact ⟨0, 1, by decide, by decide, by decide, fun i => by fin_cases i <;> simp⟩
      have hxs := c.sub j x hx
      have hmj := c.margin_le j
      rcases le_or_gt x c.q with hxle | hxgt
      · -- low outlier
        left
        have h3t : 3 ∣ c.q - x := by omega
        by_cases hbig : N / 4 ≤ c.q - x
        · exfalso
          obtain ⟨y, hy, z, hz, hyz⟩ := hsumL a b hab (c.q - x) hbig (by omega) h3t
          exact c.avoid_three hja hjb hab hx hy hz (by omega) |>.elim
        · obtain ⟨s, hs⟩ := h3t
          exact ⟨s, by omega, by omega, by omega⟩
      · -- high outlier
        right
        have hv : c.L j - x ∈ c.V j := mem_image.2 ⟨x, hx, rfl⟩
        have hDj := h3D j
        have h3u : 3 ∣ c.q' - (c.L j - x) := by
          have hP : c.q' = c.P - c.q := rfl
          have : c.D j = c.P - c.L j := rfl
          omega
        by_cases hbig : N / 4 ≤ c.q' - (c.L j - x)
        · exfalso
          obtain ⟨y, hy, z, hz, hyz⟩ := hsumH a b hab (c.q' - (c.L j - x)) hbig (by omega) h3u
          have hq'p := q'_perm (c := c) hja hjb hab
          exact c.hi_avoid hja hjb hab hq'p hv hy hz (by omega)
        · obtain ⟨s, hs⟩ := h3u
          have := hDb j
          exact ⟨s, by omega, by omega, by omega⟩

end LiftCfg

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- Tail counts for an even cut. -/
theorem tail_diff (V : Finset ℤ) {N : ℤ} (hN0 : 0 ≤ N) (hN : N % 2 = 0) :
    ((V.filter (· ≤ N)).card : ℤ) - ((V.filter (· ≤ N / 2)).card : ℤ) =
      ((V.filter (fun x => N < 2 * x ∧ x ≤ N)).card : ℤ) := by
  have hsplit : V.filter (· ≤ N) = V.filter (· ≤ N / 2) ∪ V.filter (fun x => N < 2 * x ∧ x ≤ N) := by
    ext x; simp only [mem_filter, mem_union]; constructor
    · rintro ⟨hx, h⟩; by_cases h2 : x ≤ N / 2
      · left; exact ⟨hx, h2⟩
      · right; exact ⟨hx, by omega, h⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hx, h2⟩
  have hdisj : Disjoint (V.filter (· ≤ N / 2)) (V.filter (fun x => N < 2 * x ∧ x ≤ N)) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; omega
  rw [hsplit, card_union_of_disjoint hdisj]; push_cast; ring

/-- Slacks of all pairs at both ends are at most `5W`. -/
theorem slacks_le (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * c.maxE - 3) (hEl : ∀ i, 3 - c.maxE ≤ c.E i)
    (hq0 : 0 ≤ c.q) (hq'0 : 0 ≤ c.q') :
    ∀ i j, i ≠ j → c.sigLo i j ≤ 5 * c.maxE ∧ c.sigHi i j ≤ 5 * c.maxE := by
  have ss : ∀ Z' : Fin 3, c.sigLo (Z' + 1) (Z' + 2) + c.sigHi (Z' + 1) (Z' + 2) ≤ 5 * c.maxE := fun Z' => by
    have := c.slack_sum (fun i => (hD i).1) Z'
    have := hD (Z' + 1); have := hD (Z' + 2); have := hEl Z'
    omega
  have pos : ∀ Z' : Fin 3, 0 ≤ c.sigLo (Z' + 1) (Z' + 2) ∧ 0 ≤ c.sigHi (Z' + 1) (Z' + 2) := fun Z' =>
    ⟨c.sigLo_nonneg hq0 (by fin_cases Z' <;> decide), c.sigHi_nonneg hq'0 (by fin_cases Z' <;> decide)⟩
  intro i j hij
  have key : ∀ Z' : Fin 3, c.sigLo (Z' + 1) (Z' + 2) ≤ 5 * c.maxE ∧ c.sigHi (Z' + 1) (Z' + 2) ≤ 5 * c.maxE :=
    fun Z' => by have := ss Z'; have := pos Z'; omega
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact key 0 | exact key 1 | exact key 2
    | (rw [sigLo_comm, sigHi_comm]; first | exact key 0 | exact key 1 | exact key 2)

end LiftCfg

open LiftCfg in
/-- **The interior structure** (ENDPOINT (E2)–(E4), I1–I5): proved from TIPS setup, EXCHANGE and the
block, scale, translation and propagation arguments. -/
theorem interiorStructure_proved (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hEx : ExchangeStmt) :
    InteriorStructureStmt (2 ^ (10 ^ 12)) := by
  intro p _ A B C c hE hc hr hq0 hqP hK1 hK2
  obtain ⟨hW3, hEb, hDb, he, -, hsz, hL⟩ := endpoint_setup hL3 hdp hE c hc hr
  have hKt : ∀ n : ℕ, n ≤ 10 ^ 12 → (2 : ℤ) ^ n ≤ 2 ^ (10 ^ 12) := fun n hn => pow_le_pow_right₀ (by norm_num) hn
  set K : ℤ := 2 ^ (10 ^ 12) with hKdef
  have hK6000 : (6000 : ℤ) ≤ K := by
    have := hKt 13 (by norm_num)
    have h13 : (2 : ℤ) ^ 13 = 8192 := by norm_num
    linarith
  obtain ⟨t₁, ht₁a, ht₁b, ht₁c⟩ : ∃ t₁ : ℕ, 80 ≤ t₁ + 1 ∧ t₁ + 2 ≤ 10 ^ 12 ∧
      ((t₁ + 1 - 80 : ℕ) : ℤ) = 200000001 := ⟨80 + 200000000, by norm_num, by norm_num, by norm_num⟩
  have hpow1 : (2 : ℤ) ^ (t₁ + 2) ≤ K := hKt _ ht₁b
  clear_value K
  clear hKt hKdef
  set W := c.maxE with hWdef
  have hW0 : (0 : ℤ) < W := by omega
  have hq'def : c.q' = c.P - c.q := rfl
  have h6q : 6000 * W < c.q := by nlinarith
  have h6q' : 6000 * W < c.q' := by rw [hq'def]; nlinarith
  have hqp : c.q < p := by
    have h0 := hL 0; have h1 := hL 1; have h2 := hL 2
    rw [abs_le] at h0 h1 h2
    unfold LiftCfg.P at hqP
    omega
  obtain ⟨g, hg1, hg10, hcost⟩ := c.common_step hEx hE hc hW3 (fun i => (hEb i).1) hDb he hsz hL h6q h6q' hqp
  set Wn : ℕ := W.toNat with hWndef
  have hWn : (Wn : ℤ) = W := Int.toNat_of_nonneg (by omega)
  have hWn1 : 1 ≤ Wn := by omega
  classical
  set dom : Fin 3 × Bool → Finset ℤ := fun d => if d.2 then c.V d.1 else c.S d.1 with hdom
  have hcost' : ∀ d (j : ℤ), 0 ≤ j → j ≤ 2 * (Wn : ℤ) → (Blocks.wcost (dom d) (j * g) : ℤ) ≤ 2652 * W := by
    rintro ⟨T, b⟩ j hj0 hj
    rw [hWn] at hj
    cases b
    · exact hcost T j hj0 hj
    · show (Blocks.wcost (c.V T) (j * g) : ℤ) ≤ 2652 * W
      rw [wcost_V]; exact hcost T j hj0 hj
  have hpt₁ : (0 : ℤ) < 2 ^ t₁ := by positivity
  obtain ⟨nb, hnbv⟩ : ∃ nb : ℕ, ((nb : ℕ) : ℤ) = 4 * 2 ^ t₁ := ⟨2 ^ (t₁ + 2), by push_cast; rw [pow_add]; ring⟩
  have hnb : 2 * (2 ^ t₁ * (Wn : ℤ)) < (nb : ℤ) * Wn := by
    rw [hnbv, hWn]; nlinarith
  have hcard : (Fintype.card (Fin 3 × Bool) : ℤ) = 6 := by simp
  have hT : 576 * (Fintype.card (Fin 3 × Bool) * g) * (2 * (Wn : ℤ) - 1) * (2652 * W) <
      ((t₁ + 1 - 80 : ℕ) : ℤ) * Wn * Wn := by
    rw [hcard, hWn, ht₁c]
    have hgW : g * W ≤ 10 * W := by nlinarith
    nlinarith
  obtain ⟨t, htI, hlabs, htail⟩ := Blocks.scale_labels dom hg1 hWn1 hcost' 80 t₁ ht₁a
    (by have : (2 : ℤ) ^ 22 * g ≤ 2 ^ 22 * 10 := by nlinarith
        have h2 : (2 : ℤ) ^ 22 * 10 ≤ 2 ^ 80 := by norm_num
        linarith) nb hnb hT
  rw [hWn] at htail
  have htI' := mem_Icc.1 htI
  set N : ℤ := 2 ^ t * W with hNdef
  have hpt80 : (2 : ℤ) ^ 80 ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) htI'.1
  have hptt1 : (2 : ℤ) ^ t ≤ 2 ^ t₁ := pow_le_pow_right₀ (by norm_num) htI'.2
  have hNbig : 2 ^ 80 * W ≤ N := mul_le_mul_of_nonneg_right hpt80 hW0.le
  have hN0 : 0 ≤ N := by positivity
  have hK4 : 4 * 2 ^ t ≤ K := by
    have : (2 : ℤ) ^ (t₁ + 2) = 4 * 2 ^ t₁ := by rw [pow_add]; ring
    linarith
  have h4N : 4 * N ≤ K * W := by rw [hNdef]; nlinarith
  have h2N : 2 * N < c.q := by nlinarith
  have h2N' : 2 * N < c.q' := by rw [hq'def]; nlinarith
  have hNeven : N % 2 = 0 := by
    have : (2 : ℤ) ^ t = 2 * 2 ^ (t - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hNdef, this, show (2 : ℤ) * 2 ^ (t - 1) * W = 2 * (2 ^ (t - 1) * W) by ring]
    exact Int.mul_emod_right _ _
  obtain ⟨wA0, wB1, wB1B, wB1N, wNB, wfit, wBQ, wAB, s1, s2, s3⟩ := Blocks.window_facts hg1 hg10 hW3 hNbig
  have hsl := c.slacks_le hDb (fun i => (hEb i).1) hq0.le (by omega)
  have hΛ : 4 * (2 * W - 1) * (2652 * W) + 2 * W * W = W * (21218 * W - 10608) := by ring
  have hΛW : W * (21218 * W - 10608) / W = 21218 * W - 10608 := Int.mul_ediv_cancel_left _ hW0.ne'
  have hnbW : 2 * N / g - 1 < (nb : ℤ) * Wn := by
    rw [hWn]; have : 2 * N / g ≤ 2 * N := Int.ediv_le_self _ (by omega)
    have h' := hnb; rw [hWn] at h'
    have hNt1 : N ≤ 2 ^ t₁ * W := mul_le_mul_of_nonneg_right hptt1 hW0.le
    linarith
  have hlab : ∀ b : Bool, ∀ j, ∀ r, 0 ≤ r → r < g →
      (Blocks.EmptyAt (dom (j, b)) g r Wn nb N →
        W * ((Blocks.resPts (dom (j, b)) g r (r + g * (N / (2 ^ 20 * g))) (r + g * (2 * N / g - 1))).card : ℤ) ≤
          W * (21218 * W - 10608)) ∧
      (¬ Blocks.EmptyAt (dom (j, b)) g r Wn nb N →
        W * ((Blocks.resHoles (dom (j, b)) g r (r + g * (N / (2 ^ 20 * g))) (r + g * (2 * N / g - 1))).card : ℤ) ≤
          W * (21218 * W - 10608)) := by
    intro b j r hr0 hrg
    have := hlabs (j, b) r (mem_Ico.2 ⟨hr0, hrg⟩)
    have hNWn : (2 : ℤ) ^ t * (Wn : ℤ) = N := by rw [hWn]
    have hΛ' : 4 * (2 * (Wn : ℤ) - 1) * (2652 * W) + 2 * (Wn : ℤ) * Wn = (Wn : ℤ) * (21218 * W - 10608) := by
      rw [hWn]; ring
    rw [hNWn, hΛ'] at this
    have h := Blocks.label_of_scale (V := dom (j, b)) (r := r) hg1 hWn1 wA0 (by rw [hWn]; exact wAB) hnbW this
    rw [hWn] at h
    exact h
  have size1 : 2 * (W * (21218 * W - 10608)) + 2 * W * (5 * W) < W * ((2 * N / g - 1) - N / (2 ^ 20 * g)) := by
    have := mul_lt_mul_of_pos_left s1 hW0; linarith
  have size2 : 2 * (W * (21218 * W - 10608)) + W * (5 * W) < W * (N / (2 * g) - N / (2 ^ 20 * g) - 1) := by
    have := mul_lt_mul_of_pos_left s2 hW0; linarith
  have size3 : 2 * (g * (N / (2 ^ 20 * g)) + g + 1 + g * (W * (21218 * W - 10608) / W)) + 2 * (5 * W) <
      (N / 4) / g := by rw [hΛW]; exact s3
  have hlow := Blocks.end_structure (T := c.S) (Q := c.q) (N := N) (g := g) (W := W)
    (Λ := W * (21218 * W - 10608)) (σ := 5 * W) (A := N / (2 ^ 20 * g)) (B := 2 * N / g - 1) (B₁ := N / (2 * g))
    (fun j r => Blocks.EmptyAt (dom (j, false)) g r Wn nb N) hg1 (by omega) hq0.le
    (fun j x hx => (c.sub j x hx).1) (fun i j hij x hx y hy => c.avoid_two hij hx hy)
    (fun i j k hij hik hjk x hx y hy z hz => by
      have := c.avoid_three hij.symm hjk hik hy hx hz
      intro h; exact this (by linarith))
    (fun i j hij => (hsl i j hij).1) (hlab false) wA0 wB1 wB1B wB1N wNB wfit (by linarith) hN0 size1 size2 size3
  have hhigh := Blocks.end_structure (T := c.V) (Q := c.q') (N := N) (g := g) (W := W)
    (Λ := W * (21218 * W - 10608)) (σ := 5 * W) (A := N / (2 ^ 20 * g)) (B := 2 * N / g - 1) (B₁ := N / (2 * g))
    (fun j r => Blocks.EmptyAt (dom (j, true)) g r Wn nb N) hg1 (by omega) (by omega)
    (fun j x hx => (V_range hx).1)
    (fun i j hij x hx y hy => by
      obtain ⟨k, hki, hkj⟩ := Blocks.third_side i j hij
      have := c.hi_avoid hki hkj hij (q'_perm hki hkj hij) (zero_mem_V k) hx hy
      intro h; exact this (by linarith))
    (fun i j k hij hik hjk x hx y hy z hz => by
      have := c.hi_avoid hij hik hjk (q'_perm hij hik hjk) hx hy hz
      intro h; exact this (by linarith))
    (fun i j hij => (hsl i j hij).2) (hlab true) wA0 wB1 wB1B wB1N wNB wfit (by linarith) hN0 size1 size2 size3
  have hDM : ∀ i, c.D i ≤ N / 2 := fun i => by have := hDb i; omega
  refine ⟨N / 2, N, by omega, by omega, hDM, by omega, h2N, h2N', ?_⟩
  have tS : ∀ j, ((c.loC j N).card : ℤ) - (c.loC j (N / 2)).card =
      ((c.S j).filter (fun x => N < 2 * x ∧ x ≤ N)).card := fun j => tail_diff (c.S j) hN0 hNeven
  have tV : ∀ j, ((c.hiC j N).card : ℤ) - (c.hiC j (N / 2)).card =
      ((c.V j).filter (fun x => N < 2 * x ∧ x ≤ N)).card := fun j => tail_diff (c.V j) hN0 hNeven
  have hsumd : ∀ d, ∑ r ∈ Ico (0 : ℤ) g, ((Blocks.tailPts (dom d) g r N).card : ℤ) =
      ((dom d).filter (fun x => N < 2 * x ∧ x ≤ N)).card := fun d => Blocks.tailPts_sum (dom d) hg1 N
  have hnn : ∀ pr ∈ univ ×ˢ Ico (0 : ℤ) g, (0 : ℤ) ≤ ((Blocks.tailPts (dom pr.1) g pr.2 N).card : ℤ) :=
    fun _ _ => by positivity
  -- the tails of the classes of one end
  have endsum : ∀ b : Bool, (∀ j, ∀ r, 0 ≤ r → r < g → Blocks.EmptyAt (dom (j, b)) g r Wn nb N) →
      100 * ∑ j : Fin 3, ((dom (j, b)).filter (fun x => N < 2 * x ∧ x ≤ N)).card ≤ W := by
    intro b hb
    set S1 := ((univ : Finset (Fin 3)).image (fun j => (j, b))) ×ˢ Ico (0 : ℤ) g
    have hsub : S1 ⊆ (univ ×ˢ Ico (0 : ℤ) g).filter (fun pr => Blocks.EmptyAt (dom pr.1) g pr.2 Wn nb N) := by
      rintro ⟨d, r⟩ hd
      simp only [S1, mem_product, mem_image, mem_univ, true_and, mem_Ico] at hd
      obtain ⟨⟨j, rfl⟩, hr0, hrg⟩ := hd
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_Ico.2 ⟨hr0, hrg⟩⟩, hb j r hr0 hrg⟩
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun pr hpr _ => hnn pr (mem_filter.1 hpr).1)
    rw [sum_product, sum_image (fun a _ b _ h => by simpa using h)] at hle
    simp only [hsumd] at hle
    have : (∑ j : Fin 3, (((dom (j, b)).filter (fun x => N < 2 * x ∧ x ≤ N)).card : ℤ)) =
        ∑ j : Fin 3, (((dom (j, b)).filter (fun x => N < 2 * x ∧ x ≤ N)).card : ℕ) := by push_cast; rfl
    push_cast at this ⊢
    linarith
  rcases hlow with hLE | ⟨h, hh, hdivL, hsumL⟩ <;> rcases hhigh with hHE | ⟨k, hk, hdivH, hsumH⟩
  · left
    have hfull : (univ : Finset (Fin 3 × Bool)) ×ˢ Ico (0 : ℤ) g ⊆
        (univ ×ˢ Ico (0 : ℤ) g).filter (fun pr => Blocks.EmptyAt (dom pr.1) g pr.2 Wn nb N) := by
      rintro ⟨⟨j, b⟩, r⟩ hmem
      have hr := mem_Ico.1 (mem_product.1 hmem).2
      refine mem_filter.2 ⟨hmem, ?_⟩
      cases b
      · exact hLE j r hr.1 hr.2
      · exact hHE j r hr.1 hr.2
    have hle := sum_le_sum_of_subset_of_nonneg hfull (fun pr hpr _ => hnn pr (mem_filter.1 hpr).1)
    rw [sum_product] at hle
    simp only [hsumd] at hle
    rw [Fintype.sum_prod_type] at hle
    simp only [Fintype.sum_bool, hdom, Fin.sum_univ_three, Bool.false_eq_true, if_false, if_true] at hle
    unfold nEnds
    have := tS 0; have := tS 1; have := tS 2; have := tV 0; have := tV 1; have := tV 2
    simp only [loC, hiC] at *
    push_cast at *
    linarith
  · right; right; left
    refine ⟨k, ⟨hk, hdivH, hsumH⟩, ?_⟩
    have e1 := endsum false hLE
    simp only [hdom, Fin.sum_univ_three, Bool.false_eq_true, if_false] at e1
    have := tS 0; have := tS 1; have := tS 2
    push_cast at *
    linarith
  · right; left
    refine ⟨h, ⟨hh, hdivL, hsumL⟩, ?_⟩
    have e2 := endsum true hHE
    simp only [hdom, Fin.sum_univ_three, if_true] at e2
    have := tV 0; have := tV 1; have := tV 2
    push_cast at *
    linarith
  · right; right; right
    exact ⟨h, k, ⟨hh, hdivL, hsumL⟩, ⟨hk, hdivH, hsumH⟩⟩

/-- ENDPOINT from the interior structure and the exterior case. -/
theorem endpoint_of_structure (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hni : NoIntIsoStmt)
    (hstr : InteriorStructureStmt (2 ^ (10 ^ 12))) (hExt : EndExterior (2 ^ (10 ^ 12))) : EndpointStmt :=
  endpoint_of_cases hL3 hdp (LiftCfg.endInterior_of_structure hL3 hdp hni hstr) hExt


/-- **ENDPOINT from the exterior case alone** (the interior case is proved: `interiorStructure_proved`). -/
theorem endpoint_of_exterior (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hni : NoIntIsoStmt) (hEx : ExchangeStmt)
    (hExt : EndExterior (2 ^ (10 ^ 12))) : EndpointStmt :=
  endpoint_of_structure hL3 hdp hni (interiorStructure_proved hL3 hdp hEx) hExt

/-- The interior case of ENDPOINT. -/
theorem endInterior_proved (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hni : NoIntIsoStmt) (hEx : ExchangeStmt) :
    EndInterior (2 ^ (10 ^ 12)) :=
  LiftCfg.endInterior_of_structure hL3 hdp hni (interiorStructure_proved hL3 hdp hEx)

-- ===== ExteriorReduction =====

open LiftCfg in
/-- **The exterior structure** (ENDPOINT X1–X6, l.24–63; a named statement): at a cut `N` with
`10⁶W ≤ N` and `10⁶N ≤ a, b`, some side is nearly full through `N` at both ends. -/
def ExteriorFullStmt (K : ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p), Extremal A B C →
    c.IsLiftOf (side A B C) → 10 ≤ trioR A B C → c.P < c.q → c.q < p →
      K * c.maxE < c.q - c.P → K * c.maxE < p - c.q →
    ∃ (X : Fin 3) (N : ℤ), 1000000 * c.maxE ≤ N ∧ 1000000 * N ≤ c.q - c.P ∧ 1000000 * N ≤ (p : ℤ) - c.q ∧
      N + 1 - N / 1000 ≤ (((c.S X).filter (· ≤ N)).card : ℤ) ∧
      N + 1 - N / 1000 ≤ (((c.V X).filter (· ≤ N)).card : ℤ)

/-- **The exterior case from the exterior structure** (X7–X8 given X1–X6). -/
theorem endExterior_of_full (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hG : IntThreeKStmt)
    (hni : NoIntIsoStmt) {K : ℤ} (hfull : ExteriorFullStmt K) : EndExterior K := by
  intro p _ A B C c hE hc hr hPq hqp hK1 hK2
  obtain ⟨hW3, hEb, hDb, -⟩ := endpoint_setup hL3 hdp hE c hc hr
  obtain ⟨X, N, hN, ha, hb, hfS, hfV⟩ := hfull p A B C c hE hc hr hPq hqp hK1 hK2
  exact c.exterior_endgame hG hni hE hc (by omega) X hW3 (fun i => (hEb i).1) hDb hPq hqp hN ha hb hfS hfV

/-- **ENDPOINT from the exterior structure** (all other inputs are named statements of the plan). -/
theorem endpoint_of_full (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hni : NoIntIsoStmt) (hEx : ExchangeStmt)
    (hG : IntThreeKStmt) (hfull : ExteriorFullStmt (2 ^ (10 ^ 12))) : EndpointStmt :=
  endpoint_of_exterior hL3 hdp hni hEx (endExterior_of_full hL3 hdp hG hni hfull)

-- ===== ExteriorStructure =====

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- **One exterior end** (ENDPOINT l.57–63 via `parity_of_near`): if the deficits of `X` have an odd point
through `M`, then `Y` misses at most `17W` positions of `[0, N₀]` at the low end. -/
theorem ext_low_full (hG : IntThreeKStmt) (hEG : ExchangeGainStmt) [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (hc : c.IsLiftOf (side A B C)) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {W N₀ M : ℤ} (hW3 : 3 ≤ W) (hEl : ∀ i, 3 - W ≤ c.E i)
    (hDb : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * W - 3) (hee : ∀ i, c.r + 3 ≤ c.sz i) (hPq : c.P < c.q)
    (hqp : c.q < p) (hN : 100 * (19 * W + 10) ≤ N₀) (hM : 100 * N₀ ≤ M) (ha : 2 * M < c.q - c.P)
    (hb : 2 * M < (p : ℤ) - c.q) (hodd : ∃ u ∈ c.V X, u ≤ M ∧ ¬ (2 : ℤ) ∣ u) :
    N₀ + 1 - 17 * W ≤ (((c.S Y).filter (· ≤ N₀)).card : ℤ) := by
  classical
  set a := c.q - c.P with ha_def
  set Q := a + c.D X with hQ_def
  have slo := (c.ext_slacks hXY hXZ hYZ hW3 hEl hDb hPq hqp).1
  have dX := hDb X; have dY := hDb Y; have dZ := hDb Z
  have hLY := c.L_sum_eq X Y Z hXY hXZ hYZ
  have hDX : c.D X = c.P - c.L X := rfl
  have hDZ : c.D Z = c.P - c.L Z := rfl
  have hDY : c.D Y = c.P - c.L Y := rfl
  set Zt := ((c.S Z).filter (· ≤ Q)).image (fun z => Q - z) with hZt
  have hZt0 : ∀ z ∈ Zt, 0 ≤ z ∧ z ≤ Q := by
    intro z hz
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
    have := (c.sub Z z' (mem_filter.1 hz').1).1; have := (mem_filter.1 hz').2
    constructor <;> linarith
  have hZtc : Zt.card = ((c.S Z).filter (· ≤ Q)).card :=
    card_image_of_injective _ (fun x y h => by simpa using h)
  have hdisj : ∀ y ∈ c.S Y, y ∉ Zt := by
    intro y hy hyZ
    obtain ⟨z', hz', hzz⟩ := mem_image.1 hyZ
    exact c.ext_low_avoid hXY hXZ hYZ hy (mem_filter.1 hz').1 (zero_mem_V X) (by linarith)
  have hQ0 : 0 ≤ Q := by linarith
  have hH := holes_card (c.S Y) Zt (fun y hy => (c.sub Y y hy).1) hZt0 hdisj hQ0
  have htr : ∀ z ∈ Zt, ∀ u ∈ c.V X, z + u ≤ Q → z + u ∉ c.S Y := by
    intro z hz u hu _ hy
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
    exact c.ext_low_avoid hXY hXZ hYZ hy (mem_filter.1 hz').1 hu (by ring)
  have hcY : ∀ n, 0 ≤ n → n ≤ 2 * M → n + 1 - 2 * W ≤ 2 * (((c.S Y).filter (· ≤ n)).card : ℤ) := by
    intro n hn0 hn
    have := c.low_count hEG hE hc (i := Y) (j := X) (k := Z) hXY.symm hYZ hXZ hn0 (by linarith) (by linarith)
      dZ.1 hqp (hee Y)
    linarith
  have hcU : ∀ n, 0 ≤ n → n ≤ M → n + 1 - 2 * W ≤ 2 * (((c.V X).filter (· ≤ n)).card : ℤ) := by
    intro n hn0 hn
    have := c.high_count hEG hE hc (i := X) (j := Y) (k := Z) hXY hXZ hYZ hn0 (by linarith) (by linarith)
      dZ.1 hPq (hee X)
    linarith
  by_cases hnear : ∃ z ∈ Zt, z ≤ N₀
  · exfalso
    obtain ⟨z₀, hz₀, hz₀N⟩ := hnear
    obtain ⟨u, hu, huM, hu2⟩ := hodd
    exact hu2 (parity_of_near hG (Y := c.S Y) (Zt := Zt) (U := c.V X) (Q := Q) (M := M) (N₀ := N₀)
      (σ := 17 * W) (D := 2 * W) (fun y hy => (c.sub Y y hy).1) (fun z hz => (hZt0 z hz).1)
      (fun v hv => (V_range hv).1) (zero_mem_V X) hdisj (by rw [hZtc] at hH; linarith) htr hcY hcU
      (by linarith) (by linarith) (by linarith) hM (by linarith) hz₀ hz₀N u hu huM)
  · push Not at hnear
    have hsub : Icc 0 N₀ ⊆ (c.S Y).filter (· ≤ N₀) ∪ (Icc 0 Q).filter (fun x => x ∉ c.S Y ∧ x ∉ Zt) := by
      intro x hx
      rw [mem_Icc] at hx
      by_cases hxY : x ∈ c.S Y
      · exact mem_union_left _ (mem_filter.2 ⟨hxY, hx.2⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨mem_Icc.2 ⟨hx.1, by linarith⟩, hxY, fun hxZ => ?_⟩)
        have := hnear x hxZ; linarith
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [Int.card_Icc] at h1
    have h2 : ((N₀ + 1 - 0).toNat : ℤ) = N₀ + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
    have h3 : (((N₀ + 1 - 0).toNat : ℕ) : ℤ) ≤ (((c.S Y).filter (· ≤ N₀)).card : ℤ) +
        ((Icc 0 Q).filter (fun x => x ∉ c.S Y ∧ x ∉ Zt)).card := by exact_mod_cast h1
    rw [hZtc] at hH
    linarith

/-- The high exterior end: the low end of the reversed lift. -/
theorem ext_high_full (hG : IntThreeKStmt) (hEG : ExchangeGainStmt) [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (hc : c.IsLiftOf (side A B C)) {X Y Z : Fin 3} (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) {W N₀ M : ℤ} (hW3 : 3 ≤ W) (hEl : ∀ i, 3 - W ≤ c.E i)
    (hDb : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * W - 3) (hee : ∀ i, c.r + 3 ≤ c.sz i) (hPq : c.P < c.q)
    (hqp : c.q < p) (hN : 100 * (19 * W + 10) ≤ N₀) (hM : 100 * N₀ ≤ M) (ha : 2 * M < c.q - c.P)
    (hb : 2 * M < (p : ℤ) - c.q) (hodd : ∃ u ∈ c.S X, u ≤ M ∧ ¬ (2 : ℤ) ∣ u) :
    N₀ + 1 - 17 * W ≤ (((c.V Y).filter (· ≤ N₀)).card : ℤ) := by
  have hP : c.rev.P = c.P := rfl
  have hq : c.rev.q = c.L 0 + c.L 1 + c.L 2 - c.q := rfl
  have hPdef : c.P = c.L 0 + c.L 1 + c.L 2 - p := rfl
  have hE' : ∀ i, c.rev.E i = c.E i := c.swapEnds_E
  have hr : c.rev.r = c.r := by
    show (p : ℤ) - c.rev.sz 0 - c.rev.sz 1 - c.rev.sz 2 = p - c.sz 0 - c.sz 1 - c.sz 2
    rw [c.rev_sz 0, c.rev_sz 1, c.rev_sz 2]
  have hV : c.rev.V X = c.S X := c.swapEnds_V X
  have h := ext_low_full (c := c.rev) hG hEG hE (c.rev_lift hc) hXY hXZ hYZ hW3
    (fun i => by rw [hE']; exact hEl i) hDb (fun i => by rw [hr, c.rev_sz i]; exact hee i)
    (by rw [hP, hq]; linarith) (by rw [hq]; linarith) hN hM (by rw [hP, hq]; linarith) (by rw [hq]; linarith)
    (by rw [hV]; exact hodd)
  exact h

end LiftCfg

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- **Parity of `D` from a collision** (ENDPOINT l.61–62): `D_i = y + z + v + w` with low points and high
deficits of the other two sides, so evenness of those four sets through `M ≥ D_i` makes `D_i` even. -/
theorem D_even_of (hni : NoIntIsoStmt) [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) (hr : 1 ≤ trioR A B C) (i : Fin 3) {M : ℤ} (hM : c.D i ≤ M)
    (hS1 : ∀ u ∈ c.S (i + 1), u ≤ M → (2 : ℤ) ∣ u) (hS2 : ∀ u ∈ c.S (i + 2), u ≤ M → (2 : ℤ) ∣ u)
    (hV1 : ∀ u ∈ c.V (i + 1), u ≤ M → (2 : ℤ) ∣ u) (hV2 : ∀ u ∈ c.V (i + 2), u ≤ M → (2 : ℤ) ∣ u) :
    (2 : ℤ) ∣ c.D i := by
  obtain ⟨s, hs, hsp⟩ := collision_exists hni hE c hc hr i
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hs
  obtain ⟨y', hy', z', hz', hyz⟩ := mem_add.1 hsp
  obtain ⟨d1, d2, d12⟩ := LiftCfg.distinct3 i
  have hL := c.L_sum_eq i (i + 1) (i + 2) d1 d2 d12
  have hD : c.D i = c.P - c.L i := rfl
  have hv : c.L (i + 1) - y' ∈ c.V (i + 1) := mem_V.2 ⟨y', hy', rfl⟩
  have hw : c.L (i + 2) - z' ∈ c.V (i + 2) := mem_V.2 ⟨z', hz', rfl⟩
  have r1 := (c.sub _ y hy).1; have r2 := (c.sub _ z hz).1
  have r3 := (V_range hv).1; have r4 := (V_range hw).1
  have hsum : y + z + (c.L (i + 1) - y') + (c.L (i + 2) - z') = c.D i := by linarith
  have e1 := hS1 y hy (by linarith); have e2 := hS2 z hz (by linarith)
  have e3 := hV1 _ hv (by linarith); have e4 := hV2 _ hw (by linarith)
  rw [← hsum]
  exact dvd_add (dvd_add (dvd_add e1 e2) e3) e4

/-- A set nearly full through `N₀` has an odd point there. -/
theorem odd_of_full {T : Finset ℤ} (hT : ∀ u ∈ T, 0 ≤ u) {N₀ W : ℤ} (hW0 : 0 ≤ W) (hN : 34 * W < N₀)
    (hf : N₀ + 1 - 17 * W ≤ ((T.filter (· ≤ N₀)).card : ℤ)) : ∃ u ∈ T, u ≤ N₀ ∧ ¬ (2 : ℤ) ∣ u := by
  by_contra hno
  push Not at hno
  have h := ap_card_le (B := T.filter (· ≤ N₀)) (d := 2) (b₀ := 0) (M := N₀) (by norm_num)
    (by have := hf; have := Nat.cast_nonneg (α := ℤ) (T.filter (· ≤ N₀)).card; linarith)
    (fun y hy => ⟨hT y (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩)
    (fun y hy => by obtain ⟨k, hk⟩ := hno y (mem_filter.1 hy).1 (mem_filter.1 hy).2; exact ⟨k, by linarith⟩)
  linarith

/-- **One side full at both exterior ends** (ENDPOINT l.57–63). -/
theorem ext_side_full (hG : IntThreeKStmt) (hEG : ExchangeGainStmt) (hni : NoIntIsoStmt) [Fact p.Prime]
    {A B C : Finset (ZMod p)} (hE : Extremal A B C) (hc : c.IsLiftOf (side A B C)) (hr1 : 1 ≤ trioR A B C)
    {W N₀ M : ℤ} (hW3 : 3 ≤ W) (hEl : ∀ i, 3 - W ≤ c.E i)
    (hDb : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ 2 * W - 3) (hee : ∀ i, c.r + 3 ≤ c.sz i) (hPq : c.P < c.q)
    (hqp : c.q < p) (hN : 100 * (19 * W + 10) ≤ N₀) (hM : 100 * N₀ ≤ M) (ha : 2 * M < c.q - c.P)
    (hb : 2 * M < (p : ℤ) - c.q) :
    ∃ X : Fin 3, N₀ + 1 - 17 * W ≤ (((c.S X).filter (· ≤ N₀)).card : ℤ) ∧
      N₀ + 1 - 17 * W ≤ (((c.V X).filter (· ≤ N₀)).card : ℤ) := by
  -- some low or high end of some side has an odd point through `M`
  have hJ : ∃ J : Fin 3, (∃ u ∈ c.S J, u ≤ M ∧ ¬ (2 : ℤ) ∣ u) ∨ (∃ u ∈ c.V J, u ≤ M ∧ ¬ (2 : ℤ) ∣ u) := by
    by_contra hno
    push Not at hno
    have hev : ∀ i, (2 : ℤ) ∣ c.D i := fun i =>
      D_even_of hni hE hc hr1 i (by have := hDb i; linarith) (hno (i + 1)).1 (hno (i + 2)).1 (hno (i + 1)).2
        (hno (i + 2)).2
    obtain ⟨m, hm⟩ := (odd_D_of_lift hE c hc (by omega)).1
    obtain ⟨k0, hk0⟩ := hev 0; obtain ⟨k1, hk1⟩ := hev 1; obtain ⟨k2, hk2⟩ := hev 2
    omega
  obtain ⟨J, hJ⟩ := hJ
  obtain ⟨d1, d2, d12⟩ := LiftCfg.distinct3 J
  have hN' : N₀ ≤ M := by linarith
  have h34 : 34 * W < N₀ := by linarith
  rcases hJ with hS | hV
  · -- odd low point of `J`: the high ends of `J + 1`, `J + 2` are full
    have v1 := ext_high_full hG hEG hE hc d1 d2 d12 hW3 hEl hDb hee hPq hqp hN hM ha hb hS
    have v2 := ext_high_full hG hEG hE hc d2 d1 d12.symm hW3 hEl hDb hee hPq hqp hN hM ha hb hS
    obtain ⟨u, hu, huN, hu2⟩ := odd_of_full (fun v hv => (V_range hv).1) (by linarith) h34 v1
    have s2 := ext_low_full hG hEG hE hc (X := J + 1) (Y := J + 2) (Z := J) d12 d1.symm d2.symm hW3 hEl hDb hee
      hPq hqp hN hM ha hb ⟨u, hu, by linarith, hu2⟩
    exact ⟨J + 2, s2, v2⟩
  · -- odd high deficit of `J`: the low ends of `J + 1`, `J + 2` are full
    have s1 := ext_low_full hG hEG hE hc d1 d2 d12 hW3 hEl hDb hee hPq hqp hN hM ha hb hV
    have s2 := ext_low_full hG hEG hE hc d2 d1 d12.symm hW3 hEl hDb hee hPq hqp hN hM ha hb hV
    obtain ⟨u, hu, huN, hu2⟩ := odd_of_full (fun v hv => (c.sub _ v hv).1) (by linarith) h34 s1
    have v2 := ext_high_full hG hEG hE hc (X := J + 1) (Y := J + 2) (Z := J) d12 d1.symm d2.symm hW3 hEl hDb hee
      hPq hqp hN hM ha hb ⟨u, hu, by linarith, hu2⟩
    exact ⟨J + 2, s2, v2⟩

end LiftCfg

/-- **The exterior structure** (`ExteriorFullStmt`, ENDPOINT X1–X6) from EXCHANGE (1), the integer `3k − 4`
theorem and `NoIntIsoStmt`. -/
theorem exteriorFull_proved (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hni : NoIntIsoStmt)
    (hEG : ExchangeGainStmt) (hG : IntThreeKStmt) : ExteriorFullStmt (2 ^ (10 ^ 12)) := by
  intro p _ A B C c hE hc hr hPq hqp hK1 hK2
  obtain ⟨hW3, hEb, hDb, he, -⟩ := endpoint_setup hL3 hdp hE c hc hr
  have hKt : ∀ n : ℕ, n ≤ 10 ^ 12 → (2 : ℤ) ^ n ≤ 2 ^ (10 ^ 12) := fun n hn => pow_le_pow_right₀ (by norm_num) hn
  set K : ℤ := 2 ^ (10 ^ 12) with hKdef
  have hK : (10000000000000 : ℤ) ≤ K := by
    have := hKt 44 (by norm_num)
    have h44 : (2 : ℤ) ^ 44 = 17592186044416 := by norm_num
    linarith
  clear_value K
  clear hKt hKdef
  set W := c.maxE with hWdef
  have hee : ∀ i, c.r + 3 ≤ c.sz i := fun i => by have := he i; unfold LiftCfg.ee at this; linarith
  have hKW : 10000000000000 * W ≤ K * W := mul_le_mul_of_nonneg_right hK (by omega)
  obtain ⟨X, hfS, hfV⟩ := c.ext_side_full hG hEG hni hE hc (by omega) (N₀ := 10000000 * W) (M := 1000000000 * W)
    hW3 (fun i => (hEb i).1) hDb hee hPq hqp (by linarith) (by linarith) (by linarith) (by linarith)
  have hdiv : (10000000 * W) / 1000 = 10000 * W := by
    rw [show (10000000 : ℤ) * W = 1000 * (10000 * W) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine ⟨X, 10000000 * W, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [hdiv]; linarith
  · rw [hdiv]; linarith

/-- **ENDPOINT** from the named inputs (all of ENDPOINT's own steps are proved). -/
theorem endpoint_proved (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hni : NoIntIsoStmt) (hEx : ExchangeStmt)
    (hEG : ExchangeGainStmt) (hG : IntThreeKStmt) : EndpointStmt :=
  endpoint_of_full hL3 hdp hni hEx hG (exteriorFull_proved hL3 hdp hni hEG hG)

/-- **LIMITFORMS** with ENDPOINT proved: from the named inputs 1.5(c) `DiamPairStmt`, 2.3 `LossGeThreeStmt`,
1.5(b) `NoIntIsoStmt`, EXCHANGE (3) `ExchangeStmt`, EXCHANGE (1) `ExchangeGainStmt`, G Theorem 1.1
`IntThreeKStmt`, and B2's `FourRunsStmt`, `RunsLeStmt`. -/
theorem limitForms_final (hdp : DiamPairStmt) (hL3 : LossGeThreeStmt) (hni : NoIntIsoStmt) (hEx : ExchangeStmt)
    (hEG : ExchangeGainStmt) (hG : IntThreeKStmt) (hFR : FourRunsStmt) (hRL : RunsLeStmt) : LimitFormsStmt :=
  limitForms_proved hdp hL3 hni hEx hFR hRL (endpoint_proved hL3 hdp hni hEx hEG hG)

end BridgePlan.HalfA
