import P.Bridge.HalfA.Step
import P.Bridge.HalfA.Pieces

-- ===== ExchangeInt =====

/-!
# EXCHANGE (3) and its integer form (LIMITFORMS l.41, TIPS l.31: "Use EXCHANGE to transfer to the
other sides")

`ExchangeStmt` is EXCHANGE (3) (EXCHANGE l.27–31), taken through its statement. For a lift and a
small shift `s` the run count modulo `p` in the step `d₀ s` is the integer exit count `wcost S_i s =
wcost V_i s`; with `e ≥ 0` EXCHANGE gives `wcost V_Y s ≤ 2 wcost V_T s`.
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

/-- **EXCHANGE (3)** (statement). -/
def ExchangeStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → ∀ d : ZMod p, d ≠ 0 →
    ∀ i j : Fin 3, i ≠ j → runs (side A B C i) d < (side A B C i).card →
      (runs (side A B C j) d : ℤ) ≤
        runs (side A B C i) d - 1 + max 1 (trioR A B C + 3 - (side A B C i).card + runs (side A B C i) d)

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

theorem wcost_V (i : Fin 3) (s : ℤ) : Blocks.wcost (c.V i) s = Blocks.wcost (c.S i) s := by
  rw [← Blocks.wcost_neg (c.S i) s, Blocks.wcost_eq, Blocks.wcost_eq]
  unfold V
  rw [filter_image, card_image_of_injective _ (fun a b h => by simpa using h)]
  congr 1; apply filter_congr
  intro z hz
  simp only [mem_image, not_exists, not_and]
  constructor
  · intro h hzs; exact h (z + -s) hzs (by ring)
  · intro h w hw hw'; exact h (by rwa [show z + -s = w by linarith])

theorem runs_lift [Fact p.Prime] {X : Fin 3 → Finset (ZMod p)} (d₀ : ZMod p) (hd₀ : d₀ ≠ 0)
    (t : Fin 3 → ZMod p) (hX : ∀ i, X i = (c.S i).image (fun z : ℤ => d₀ * (z : ZMod p) + t i))
    (i : Fin 3) {s : ℤ} (hs0 : 0 ≤ s) (hsp : c.L i + s < p) :
    runs (X i) (d₀ * (s : ZMod p)) = Blocks.wcost (c.S i) s := by
  classical
  rw [← Blocks.wcost_neg, Blocks.wcost_eq]
  unfold runs
  rw [hX i, filter_image]
  rw [card_image_of_injOn]
  · congr 1; apply filter_congr
    intro z hz
    have hz' := c.sub i z hz
    simp only [mem_image, not_exists, not_and]
    constructor
    · intro h hzs
      exact h (z + -s) hzs (by push_cast; ring)
    · intro h w hw hw'
      apply h
      have hw2 := c.sub i w hw
      -- `w ≡ z − s (mod p)` with both in `(−p, p)` apart
      have h1 : ((w - (z + -s) : ℤ) : ZMod p) = 0 := by
        push_cast
        have := congrArg (fun x => x - t i) hw'
        simp only [add_sub_cancel_right] at this
        have h2 : d₀ * ((w : ZMod p) - ((z : ZMod p) - s)) = 0 := by rw [mul_sub]; rw [this]; ring
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hd₀
        · rw [show (w : ZMod p) - ((z : ZMod p) + -(s : ZMod p)) = (w : ZMod p) - ((z : ZMod p) - s) by ring]
          exact h3
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      obtain ⟨k, hk⟩ := h1
      have : k = 0 := by
        rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
        · nlinarith
        · exact hk0
        · nlinarith
      rw [this, mul_zero] at hk
      rwa [show z + -s = w by linarith]
  · intro a ha b hb h
    have ha' := c.sub i a (mem_filter.1 (mem_coe.1 ha)).1
    have hb' := c.sub i b (mem_filter.1 (mem_coe.1 hb)).1
    have hlt := c.L_lt i
    simp only at h
    have h1 : ((a - b : ℤ) : ZMod p) = 0 := by
      push_cast
      have h2 : d₀ * ((a : ZMod p) - b) = 0 := by rw [mul_sub]; linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hd₀
      · exact h3
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    obtain ⟨k, hk⟩ := h1
    have : k = 0 := by
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · nlinarith
      · exact hk0
      · nlinarith
    rw [this, mul_zero] at hk
    linarith

/-- **EXCHANGE, integer form**: `wcost V_Y s ≤ 2 wcost V_T s` for small `s ≥ 0` (`e_T ≥ 0`). -/
theorem exchange_int (hEx : ExchangeStmt) [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) {T Y : Fin 3} (hTY : T ≠ Y) (he : 0 ≤ c.ee T) {s : ℤ} (hs0 : 0 ≤ s)
    (hsT : c.L T + s < p) (hsY : c.L Y + s < p) (hadj : Blocks.wcost (c.S T) s < (c.S T).card) :
    (Blocks.wcost (c.V Y) s : ℤ) ≤ 2 * Blocks.wcost (c.V T) s := by
  rw [wcost_V, wcost_V]
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · subst h0; simp [Blocks.wcost_zero]
  have hrr := c.r_of_lift hc
  have hcard := c.card_of_lift hc T
  obtain ⟨d₀, hd₀, t, hX, -⟩ := hc
  have hs : (s : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨k, hk⟩ := h
    have hL := (c.sub T 0 (c.zero_mem T)).2
    have : k = 0 := by
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · nlinarith
      · exact hk0
      · nlinarith
    rw [this, mul_zero] at hk; omega
  have hd : d₀ * (s : ZMod p) ≠ 0 := mul_ne_zero hd₀ hs
  have rT := runs_lift d₀ hd₀ t hX T hs0 hsT
  have rY := runs_lift d₀ hd₀ t hX Y hs0 hsY
  have h := hEx p A B C hE (d₀ * (s : ZMod p)) hd T Y hTY (by rw [rT, hcard]; exact hadj)
  rw [rT, rY, hcard] at h
  have hee : c.ee T = c.sz T - c.r - 3 := rfl
  have : trioR A B C + 3 - ((c.S T).card : ℤ) + Blocks.wcost (c.S T) s ≤ Blocks.wcost (c.S T) s := by
    rw [← hrr]; unfold sz at hee; omega
  have hm : max 1 (trioR A B C + 3 - ((c.S T).card : ℤ) + Blocks.wcost (c.S T) s) ≤
      1 + Blocks.wcost (c.S T) s := max_le (by omega) (by omega)
  omega

end LiftCfg

end BridgePlan.HalfA

-- ===== IndexStepExt =====

/-!
# The step for a lifted extremal failure (TIPS (3) at one index)

At the index `X` of the maximal `E`: `max E ≥ 3` (LASTHOLE), `E_i ≥ 3 − E_X`, `D_i ≤ 2E_X`; with `q` small
against `q'` and the diameters, `index_step` applies. `uf_choose`: a finite choice is eventually
constant along `Uf`.
-/

open Finset Filter

namespace BridgePlan.HalfA

open LowDensity

theorem uf_choose {α : Type*} [Fintype α] {Q : α → ℕ → Prop} (h : ∀ᶠ n in Uf, ∃ x, Q x n) :
    ∃ x, ∀ᶠ n in Uf, Q x n := by
  by_contra hcon
  push Not at hcon
  have : ∀ x, ∀ᶠ n in Uf, ¬ Q x n := hcon
  have hall : ∀ᶠ n in Uf, ∀ x, ¬ Q x n := Filter.eventually_all.2 this
  obtain ⟨n, h1, h2⟩ := (h.and hall).exists
  obtain ⟨x, hx⟩ := h1
  exact h2 x hx

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

theorem exists_maxE (c : LiftCfg p) : ∃ X, c.E X = c.maxE := by
  unfold maxE
  rcases le_total (c.E 1) (c.E 2) with h | h
  · rcases le_total (c.E 0) (c.E 2) with h' | h'
    · exact ⟨2, by rw [max_eq_right h, max_eq_right h']⟩
    · exact ⟨0, by rw [max_eq_right h, max_eq_left h']⟩
  · rcases le_total (c.E 0) (c.E 1) with h' | h'
    · exact ⟨1, by rw [max_eq_left h, max_eq_right h']⟩
    · exact ⟨0, by rw [max_eq_left h, max_eq_left h']⟩

theorem E_le_maxE (i : Fin 3) : c.E i ≤ c.maxE := by
  unfold maxE
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

end LiftCfg

/-- **The step at one index of a lifted extremal failure.** -/
theorem index_step_ext (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) {p : ℕ} [Fact p.Prime]
    {A B C : Finset (ZMod p)} (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C))
    (hr : 10 ≤ trioR A B C) (hq' : 4 * c.maxE + 2 * |c.q| < c.q') (hqL : ∀ i, c.q ≤ c.L i) :
    ∃ X Y : Fin 3, Y ≠ X ∧ c.E X = c.maxE ∧ 3 ≤ c.maxE ∧ ∃ g K : ℤ, 1 ≤ g ∧ g ≤ 10 ∧ 1 ≤ K ∧ c.maxE ≤ 6 * K ∧
      K ≤ 2 * c.maxE + |c.q| ∧ ∀ T : Fin 3, T ≠ Y → ∀ j : ℤ, 0 ≤ j →
        (Blocks.wcost (c.V T) (j * g) : ℤ) ≤ (39 + j / K) * (2 * (7 * c.maxE + 3 + 2 * |c.q|)) := by
  have hD := c.D_nonneg_of_lift hdp hE hc
  have he := (odd_D_of_lift hE c hc (by omega)).2
  obtain ⟨i0, hi0⟩ := LiftCfg.exists_max c
  have h3 := lastHoleLift_proved hL3 p A B C c hE hc hr i0 hi0
  have hD2 := LiftCfg.D_ge_two (c := c) i0 h3
  have hE3 := LiftCfg.E_ge_three he hD2
  obtain ⟨X, hX⟩ := LiftCfg.exists_maxE c
  have hEl : ∀ i, 3 - c.E X ≤ c.E i := by
    intro i
    -- `D_{k} = E_i + E_j − 3 − e_k ≥ 0` for the index `k` with `{i, j, k}` all distinct
    have h1 := c.D_from_E (i + 1); have h2 := c.D_from_E (i + 2)
    have := hD (i + 1); have := he (i + 1)
    have := LiftCfg.E_le_maxE (c := c) X
    rw [LiftCfg.fin3_11, LiftCfg.fin3_12] at h1
    have := LiftCfg.E_le_maxE (c := c) (i + 2)
    omega
  have hDE : ∀ i, c.D i ≤ 2 * c.E X := by
    intro i
    have h := c.D_from_E i; have := he i
    have := LiftCfg.E_le_maxE (c := c) (i + 1); have := LiftCfg.E_le_maxE (c := c) (i + 2)
    omega
  have hqE : 0 ≤ |c.q| := abs_nonneg _
  obtain ⟨Y, hYX, g, K, hg1, hg10, hK, -, hK6, hKu, hT⟩ := LiftCfg.index_step X hD (by omega) hEl hDE (hqL _)
    (by have := hDE (X + 2); have := hDE (X + 1); omega)
  exact ⟨X, Y, hYX, hX, hE3, g, K, hg1, hg10, hK, by omega, by omega,
    fun T hTY j hj => by rw [← hX]; exact hT T hTY j hj⟩

end BridgePlan.HalfA

-- ===== SettingFacts =====

/-!
# Index facts in the common setting

Eventually along `Uf` (any `ε ≤ 1/100`): `max E ≤ 3εp`, `|q| ≤ εp`, `4 max E + 2|q| < q'`, `q ≤ L_i`,
`r ≥ 10`, `p ≥ 1000`.
-/

namespace BridgePlan.HalfA

open Finset Filter LowDensity

theorem setting_facts (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∀ᶠ n in Uf, ((c n).maxE : ℝ) ≤ 3 * ε * F.p n ∧ |((c n).q : ℝ)| ≤ ε * F.p n ∧
      4 * (c n).maxE + 2 * |(c n).q| < (c n).q' ∧ (∀ i, (c n).q ≤ (c n).L i) ∧
      10 ≤ (F.p n : ℤ) - (c n).sz 0 - (c n).sz 1 - (c n).sz 2 ∧ 1000 ≤ F.p n := by
  have hp_large : ∀ᶠ n in Uf, 1000 ≤ F.p n :=
    Nat.hyperfilter_le_atTop ((eventually_ge_atTop 1000).mono fun n hn => le_trans hn (F.mono.id_le n))
  filter_upwards [hS.diam ε hε, hS.size ε hε, hS.qsmall ε hε, hp_large] with n hL hs hq hpn
  have hp : (1000 : ℝ) ≤ F.p n := by exact_mod_cast hpn
  have hL' : ∀ i, (F.p n : ℝ) / 2 - ε * F.p n ≤ (c n).L i ∧ ((c n).L i : ℝ) ≤ F.p n / 2 + ε * F.p n :=
    fun i => by have := abs_le.1 (hL i); constructor <;> linarith
  have hs' : ∀ i, (F.p n : ℝ) / 4 - ε * F.p n ≤ (c n).sz i ∧ ((c n).sz i : ℝ) ≤ F.p n / 4 + ε * F.p n :=
    fun i => by have := abs_le.1 (hs i); constructor <;> linarith
  have hE : ∀ i, ((c n).E i : ℝ) ≤ 3 * ε * F.p n := by
    intro i
    have h := (c n).E_eq i
    have h' : ((c n).E i : ℝ) = (c n).L i - F.p n + (c n).sz (i + 1) + (c n).sz (i + 2) := by exact_mod_cast h
    obtain ⟨-, a⟩ := hL' i; obtain ⟨-, b⟩ := hs' (i + 1); obtain ⟨-, d⟩ := hs' (i + 2)
    rw [h']; linarith
  have hmax : ((c n).maxE : ℝ) ≤ 3 * ε * F.p n := by
    unfold LiftCfg.maxE; push_cast; exact max_le (hE 0) (max_le (hE 1) (hE 2))
  have hmaxl : ((c n).maxE : ℝ) ≥ -(3 * ε * F.p n) := by
    have h := (c n).E_eq 0
    have h' : ((c n).E 0 : ℝ) = (c n).L 0 - F.p n + (c n).sz (0 + 1) + (c n).sz (0 + 2) := by exact_mod_cast h
    obtain ⟨a, -⟩ := hL' 0; obtain ⟨b, -⟩ := hs' (0 + 1); obtain ⟨d, -⟩ := hs' (0 + 2)
    have : ((c n).E 0 : ℝ) ≤ (c n).maxE := by exact_mod_cast LiftCfg.E_le_maxE (c := c n) 0
    linarith
  have hq1 := le_abs_self ((c n).q : ℝ); have hq2 := neg_abs_le ((c n).q : ℝ)
  refine ⟨hmax, hq, ?_, fun i => ?_, ?_, hpn⟩
  · have hQ : ((c n).q' : ℝ) = (c n).L 0 + (c n).L 1 + (c n).L 2 - F.p n - (c n).q := by
      have : (c n).q' = (c n).L 0 + (c n).L 1 + (c n).L 2 - F.p n - (c n).q := rfl
      exact_mod_cast this
    obtain ⟨a0, -⟩ := hL' 0; obtain ⟨a1, -⟩ := hL' 1; obtain ⟨a2, -⟩ := hL' 2
    have : ((4 * (c n).maxE + 2 * |(c n).q| : ℤ) : ℝ) < ((c n).q' : ℝ) := by
      push_cast; rw [hQ]; nlinarith
    exact_mod_cast this
  · obtain ⟨a, -⟩ := hL' i
    have : ((c n).q : ℝ) ≤ (c n).L i := by nlinarith
    exact_mod_cast this
  · obtain ⟨-, a0⟩ := hs' 0; obtain ⟨-, a1⟩ := hs' 1; obtain ⟨-, a2⟩ := hs' 2
    have : (10 : ℝ) ≤ ((F.p n : ℤ) - (c n).sz 0 - (c n).sz 1 - (c n).sz 2 : ℤ) := by push_cast; nlinarith
    exact_mod_cast this

end BridgePlan.HalfA

-- ===== ClassProfiles =====

/-!
# Class profiles along `Uf` (TIPS l.33; LIMITFORMS l.41–43)

In the common setting with `|q| ≤ K₀ max E`: one source side `Y` and one step `1 ≤ g ≤ 10` (constant
along `Uf`), block lengths `K_n`, such that for both `T ≠ Y` and every class `r` mod `g` the profile of
`cls V_T g r` is empty or full off at most `C` limit breakpoints.
-/

namespace BridgePlan.HalfA

open Finset Filter LowDensity Blocks

theorem cls_sub {p : ℕ} (c : LiftCfg p) (T : Fin 3) {g r z : ℤ} (hg : 1 ≤ g) (hr0 : 0 ≤ r) (hrg : r < g)
    (hz : z ∈ cls (c.V T) g r) : 0 ≤ z ∧ z ≤ (p : ℤ) := by
  rw [mem_cls (by omega)] at hz
  have h := LiftCfg.V_range hz
  have hL := c.L_lt T
  have hz0 : 0 ≤ z := by
    by_contra h'; push Not at h'
    have : g * z ≤ -g := by nlinarith
    omega
  exact ⟨hz0, by nlinarith⟩

theorem class_profiles (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) {K0 : ℤ} (hK0 : 0 < K0)
    (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    (hq : ∀ᶠ n in Uf, |(c n).q| ≤ K0 * (c n).maxE) :
    ∃ (Y : Fin 3) (g : ℤ) (Kb : ℕ → ℤ), 1 ≤ g ∧ g ≤ 10 ∧ ∀ T : Fin 3, T ≠ Y → ∀ r : ℤ, 0 ≤ r → r < g →
      Profile (fun n => cls ((c n).V T) g r) F.p ∧ ∃ C : ℕ,
        (∀ P : Finset ℝ, (∀ β ∈ P, β ∈ limPts (chPts (fun n => cls ((c n).V T) g r) F.p
            (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1))) → P.card ≤ C) ∧
        ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 →
          (∀ β ∈ Set.Icc s u, β ∉ limPts (chPts (fun n => cls ((c n).V T) g r) F.p
            (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1))) →
          dens (fun n => cls ((c n).V T) g r) F.p u - dens (fun n => cls ((c n).V T) g r) F.p s = 0 ∨
          dens (fun n => cls ((c n).V T) g r) F.p u - dens (fun n => cls ((c n).V T) g r) F.p s = u - s := by
  classical
  set B : ℕ → ℤ := fun n => 2 * (7 * (c n).maxE + 3 + 2 * |(c n).q|) with hBdef
  set Pk : Fin 3 → ℤ → ℕ → ℤ → Prop := fun Y g n K => 1 ≤ K ∧ 3 ≤ (c n).maxE ∧ (c n).maxE ≤ 6 * K ∧
    K ≤ 2 * (c n).maxE + |(c n).q| ∧ ∀ T : Fin 3, T ≠ Y → ∀ j : ℤ, 0 ≤ j →
      (wcost ((c n).V T) (j * g) : ℤ) ≤ (39 + j / K) * B n with hPk
  have hev : ∀ᶠ n in Uf, ∃ x : Fin 3 × Fin 10, ∃ K, Pk x.1 (((x.2 : ℕ) : ℤ) + 1) n K := by
    filter_upwards [hS.lift, setting_facts F c hS (1 / 100) (by norm_num) le_rfl] with n hl hf
    obtain ⟨-, -, hq', hqL, hr, -⟩ := hf
    have := F.fact n
    have hr' : 10 ≤ trioR (F.A n) (F.B n) (F.C n) := by
      rw [← (c n).r_of_lift hl]; unfold LiftCfg.r; exact hr
    obtain ⟨X, Y, hYX, hX, hE3, g, K, hg1, hg10, hK, hK6, hKu, hT⟩ :=
      index_step_ext hL3 hdp (F.extremal n) (c n) hl hr' hq' hqL
    refine ⟨(Y, ⟨(g - 1).toNat, by omega⟩), K, hK, hE3, hK6, hKu, fun T hTY j hj => ?_⟩
    have : (((⟨(g - 1).toNat, by omega⟩ : Fin 10) : ℕ) : ℤ) + 1 = g := by
      simp only; rw [Int.toNat_of_nonneg (by omega)]; ring
    simp only [this]
    exact hT T hTY j hj
  obtain ⟨⟨Y, k⟩, hYk⟩ := uf_choose hev
  set g : ℤ := ((k : ℕ) : ℤ) + 1 with hgdef
  have hg1 : 1 ≤ g := by omega
  have hg10 : g ≤ 10 := by have := k.2; omega
  set Kb : ℕ → ℤ := fun n => if h : ∃ K, Pk Y g n K then h.choose else 1 with hKbdef
  have hKb : ∀ᶠ n in Uf, Pk Y g n (Kb n) := hYk.mono fun n h => by
    simp only [hKbdef, dif_pos h]; exact h.choose_spec
  refine ⟨Y, g, Kb, hg1, hg10, fun T hTY r hr0 hrg => ?_⟩
  set Tn : ℕ → Finset ℤ := fun n => cls ((c n).V T) g r
  set Wn : ℕ → ℕ := fun n => (Kb n).toNat
  set nbn : ℕ → ℕ := fun n => F.p n / (Kb n).toNat + 1
  have hProf : Profile Tn F.p := by
    refine ⟨Filter.Eventually.of_forall fun n z hz => cls_sub (c n) T hg1 hr0 hrg hz, fun M => ?_⟩
    exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop M).mono fun n hn => le_trans hn (F.mono.id_le n))
  refine ⟨hProf, ?_⟩
  -- the block data at each good index
  have hblk : ∀ᶠ n in Uf, minT Tn Wn nbn n ≤ 392 * B n ∧
      (Wn n : ℤ) * ((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card ≤ 784 * B n := by
    filter_upwards [hKb] with n hn
    obtain ⟨hK1, hE3, hK6, hKu, hT⟩ := hn
    have hWK : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
    have hB0 : 0 ≤ B n := by simp only [hBdef]; have := abs_nonneg (c n).q; omega
    have := blocks_of_step (V := (c n).V T) (g := g) (r := r) (K := Kb n) (B := B n) (W := Wn n)
      (n := nbn n) (by omega) (by omega) hK1 (by rw [hWK]; omega) hB0 (fun j hj _ => hT T hTY j hj)
    exact this
  set C : ℕ := (784 * (90 + 24 * K0)).toNat with hCdef
  have hch : ∀ᶠ n in Uf, (chPts Tn F.p Wn nbn n).card ≤ C := by
    filter_upwards [hblk, hKb, hq] with n hb hn hqn
    obtain ⟨hK1, hE3, hK6, hKu, -⟩ := hn
    have hWK : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
    have h1 : (chPts Tn F.p Wn nbn n).card ≤ ((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card :=
      card_image_le
    have hBK : B n ≤ (90 + 24 * K0) * Kb n := by
      simp only [hBdef]
      have : |(c n).q| ≤ 6 * K0 * Kb n := by nlinarith
      nlinarith
    have h2 : (((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card : ℤ) ≤ 784 * (90 + 24 * K0) := by
      have := hb.2; rw [hWK] at this
      have h3 : Kb n * (((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card : ℤ) ≤
          Kb n * (784 * (90 + 24 * K0)) := by nlinarith
      exact le_of_mul_le_mul_left h3 (by omega)
    have : (((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card : ℤ) ≤ (C : ℤ) := by
      rw [hCdef, Int.toNat_of_nonneg (by nlinarith)]; exact h2
    omega
  have hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (Wn n : ℝ) + minT Tn Wn nbn n ≤ ε * F.p n := by
    intro ε hε
    set ε' := min (ε / 40000) (1 / 100)
    have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
    filter_upwards [hblk, hKb, setting_facts F c hS ε' hε' (min_le_right _ _),
      inv_small hProf (show 0 < ε / 8000 by positivity)] with n hb hn hf hinv
    obtain ⟨hK1, hE3, hK6, hKu, -⟩ := hn
    obtain ⟨hm, hqs, -⟩ := hf
    have hWK : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
    have hW : (Wn n : ℝ) ≤ 2 * (c n).maxE + |((c n).q : ℝ)| := by
      have : ((Wn n : ℕ) : ℤ) ≤ 2 * (c n).maxE + |(c n).q| := by rw [hWK]; exact hKu
      have h' : (((Wn n : ℕ) : ℤ) : ℝ) ≤ ((2 * (c n).maxE + |(c n).q| : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'; exact h'
    have hM : (minT Tn Wn nbn n : ℝ) ≤ 784 * (7 * (c n).maxE + 3 + 2 * |((c n).q : ℝ)|) := by
      have : (minT Tn Wn nbn n : ℝ) ≤ ((392 * B n : ℤ) : ℝ) := by exact_mod_cast hb.1
      simp only [hBdef] at this; push_cast at this; linarith
    have he1 : ε' ≤ ε / 40000 := min_le_left _ _
    have hp0 : (0 : ℝ) ≤ F.p n := Nat.cast_nonneg _
    have : ε' * F.p n ≤ ε / 40000 * F.p n := mul_le_mul_of_nonneg_right he1 hp0
    linarith
  refine ⟨C, fun P hP => limPts_card _ C hch P hP, fun s u hs hsu hu hX => ?_⟩
  refine (profile_pieces hProf Wn nbn ?_ ?_ hsmall hs hsu hu hX).imp (fun h => h.1) (fun h => h.1)
  · filter_upwards [hKb] with n hn
    obtain ⟨hK1, -⟩ := hn
    have : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
    omega
  · filter_upwards [hKb] with n hn
    obtain ⟨hK1, -⟩ := hn
    have hW : 0 < Wn n := by have : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega); omega
    have := Nat.lt_div_mul_add (a := F.p n) hW
    have : F.p n < (F.p n / Wn n + 1) * Wn n := by rw [add_mul, one_mul]; exact this
    exact_mod_cast this


theorem class_profiles_all (hL3 : LossGeThreeStmt) (hdp : DiamPairStmt) (hEx : ExchangeStmt) {K0 : ℤ} (hK0 : 0 < K0)
    (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    (hq : ∀ᶠ n in Uf, |(c n).q| ≤ K0 * (c n).maxE) :
    ∃ (g : ℤ) (Kb : ℕ → ℤ), 1 ≤ g ∧ g ≤ 10 ∧ ∀ T : Fin 3, ∀ r : ℤ, 0 ≤ r → r < g →
      Profile (fun n => cls ((c n).V T) g r) F.p ∧ ∃ C : ℕ,
        (∀ᶠ n in Uf, minT (fun n => cls ((c n).V T) g r) (fun n => (Kb n).toNat)
            (fun n => F.p n / (Kb n).toNat + 1) n ≤ 20000 * (c n).W) ∧
        (∀ᶠ n in Uf, (chPts (fun n => cls ((c n).V T) g r) F.p (fun n => (Kb n).toNat)
            (fun n => F.p n / (Kb n).toNat + 1) n).card ≤ C) ∧
        (∀ᶠ n in Uf, 1 ≤ (Kb n).toNat ∧ (Kb n : ℤ) ≤ 2 * (c n).W) ∧
        (∀ P : Finset ℝ, (∀ β ∈ P, β ∈ limPts (chPts (fun n => cls ((c n).V T) g r) F.p
            (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1))) → P.card ≤ C) ∧
        ∀ s u : ℝ, 0 ≤ s → s ≤ u → u ≤ 1 →
          (∀ β ∈ Set.Icc s u, β ∉ limPts (chPts (fun n => cls ((c n).V T) g r) F.p
            (fun n => (Kb n).toNat) (fun n => F.p n / (Kb n).toNat + 1))) →
          dens (fun n => cls ((c n).V T) g r) F.p u - dens (fun n => cls ((c n).V T) g r) F.p s = 0 ∨
          dens (fun n => cls ((c n).V T) g r) F.p u - dens (fun n => cls ((c n).V T) g r) F.p s = u - s := by
  classical
  set B : ℕ → ℤ := fun n => 2 * (7 * (c n).maxE + 3 + 2 * |(c n).q|) with hBdef
  set Pk : Fin 3 → ℤ → ℕ → ℤ → Prop := fun Y g n K => 1 ≤ K ∧ 3 ≤ (c n).maxE ∧ (c n).maxE ≤ 6 * K ∧
    K ≤ 2 * (c n).maxE + |(c n).q| ∧ ∀ T : Fin 3, T ≠ Y → ∀ j : ℤ, 0 ≤ j →
      (wcost ((c n).V T) (j * g) : ℤ) ≤ (39 + j / K) * B n with hPk
  have hev : ∀ᶠ n in Uf, ∃ x : Fin 3 × Fin 10, ∃ K, Pk x.1 (((x.2 : ℕ) : ℤ) + 1) n K := by
    filter_upwards [hS.lift, setting_facts F c hS (1 / 100) (by norm_num) le_rfl] with n hl hf
    obtain ⟨-, -, hq', hqL, hr, -⟩ := hf
    have := F.fact n
    have hr' : 10 ≤ trioR (F.A n) (F.B n) (F.C n) := by
      rw [← (c n).r_of_lift hl]; unfold LiftCfg.r; exact hr
    obtain ⟨X, Y, hYX, hX, hE3, g, K, hg1, hg10, hK, hK6, hKu, hT⟩ :=
      index_step_ext hL3 hdp (F.extremal n) (c n) hl hr' hq' hqL
    refine ⟨(Y, ⟨(g - 1).toNat, by omega⟩), K, hK, hE3, hK6, hKu, fun T hTY j hj => ?_⟩
    have : (((⟨(g - 1).toNat, by omega⟩ : Fin 10) : ℕ) : ℤ) + 1 = g := by
      simp only; rw [Int.toNat_of_nonneg (by omega)]; ring
    simp only [this]
    exact hT T hTY j hj
  obtain ⟨⟨Y, k⟩, hYk⟩ := uf_choose hev
  set g : ℤ := ((k : ℕ) : ℤ) + 1 with hgdef
  have hg1 : 1 ≤ g := by omega
  have hg10 : g ≤ 10 := by have := k.2; omega
  set Kb : ℕ → ℤ := fun n => if h : ∃ K, Pk Y g n K then h.choose else 1 with hKbdef
  have hKb : ∀ᶠ n in Uf, Pk Y g n (Kb n) := hYk.mono fun n h => by
    simp only [hKbdef, dif_pos h]; exact h.choose_spec
  refine ⟨g, Kb, hg1, hg10, fun T r hr0 hrg => ?_⟩
  set Tn : ℕ → Finset ℤ := fun n => cls ((c n).V T) g r
  set Wn : ℕ → ℕ := fun n => (Kb n).toNat
  set nbn : ℕ → ℕ := fun n => F.p n / (Kb n).toNat + 1
  have hProf : Profile Tn F.p := by
    refine ⟨Filter.Eventually.of_forall fun n z hz => cls_sub (c n) T hg1 hr0 hrg hz, fun M => ?_⟩
    exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop M).mono fun n hn => le_trans hn (F.mono.id_le n))
  refine ⟨hProf, ?_⟩
  -- the block data at each good index
  have hblk : ∀ᶠ n in Uf, minT Tn Wn nbn n ≤ 392 * (2 * B n) ∧
      (Wn n : ℤ) * ((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card ≤ 784 * (2 * B n) := by
    have hp_large : ∀ᶠ n in Uf, 10000 ≤ F.p n :=
      Nat.hyperfilter_le_atTop ((eventually_ge_atTop 10000).mono fun n hn => le_trans hn (F.mono.id_le n))
    filter_upwards [hKb, hS.lift, hS.diam (1 / 10000) (by norm_num), hS.size (1 / 10000) (by norm_num),
      setting_facts F c hS (1 / 10000) (by norm_num) (by norm_num), hp_large] with n hn hl hdi hsz hf hpl
    obtain ⟨hK1, hE3, hK6, hKu, hT⟩ := hn
    obtain ⟨hm, hqs, -, -, -, hp1000⟩ := hf
    have := F.fact n
    have hWK : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
    have hB0 : 0 ≤ B n := by simp only [hBdef]; have := abs_nonneg (c n).q; omega
    have hp : (10000 : ℝ) ≤ F.p n := by exact_mod_cast hpl
    have hstep : ∀ j : ℤ, 0 ≤ j → j < 2 * (Wn n : ℤ) →
        (wcost ((c n).V T) (j * g) : ℤ) ≤ (39 + j / Kb n) * (2 * B n) := by
      intro j hj hjW
      by_cases hTY : T = Y
      · -- the source side: EXCHANGE against `Y + 1`
        have hT0 : Y + 1 ≠ Y := LiftCfg.fin3_ne1 Y
        have h1 := hT (Y + 1) hT0 j hj
        have hjK : j / Kb n ≤ 1 := by
          rw [Int.ediv_le_iff_le_mul (by omega)]; rw [hWK] at hjW; omega
        have hj0 : 0 ≤ j / Kb n := Int.ediv_nonneg hj (by omega)
        have hsmall : (j * g : ℤ) ≤ 20 * (2 * (c n).maxE + |(c n).q|) := by
          rw [hWK] at hjW; nlinarith
        have hmR : ((c n).maxE : ℝ) ≤ 3 * (1 / 10000) * F.p n := hm
        have hjgR : ((j * g : ℤ) : ℝ) ≤ 20 * (2 * (3 * (1 / 10000) * F.p n) + 1 / 10000 * F.p n) := by
          have h1 : ((j * g : ℤ) : ℝ) ≤ ((20 * (2 * (c n).maxE + |(c n).q|) : ℤ) : ℝ) := by exact_mod_cast hsmall
          push_cast at h1 ⊢
          linarith [hmR, hqs]
        have hL : ∀ i, ((c n).L i : ℝ) + (j * g : ℤ) < F.p n := by
          intro i; have := abs_le.1 (hdi i); linarith
        have hBR : ((41 * B n : ℤ) : ℝ) < ((c n).sz (Y + 1) : ℝ) := by
          simp only [hBdef]
          push_cast
          have := abs_le.1 (hsz (Y + 1))
          linarith [hmR, hqs]
        have hadj : wcost ((c n).S (Y + 1)) (j * g) < ((c n).S (Y + 1)).card := by
          rw [← LiftCfg.wcost_V]
          have : (wcost ((c n).V (Y + 1)) (j * g) : ℤ) < ((c n).S (Y + 1)).card := by
            have hlt : (39 + j / Kb n) * B n ≤ 41 * B n := by nlinarith
            have hsz' : ((41 * B n : ℤ)) < (c n).sz (Y + 1) := by exact_mod_cast hBR
            unfold LiftCfg.sz at hsz'
            linarith
          exact_mod_cast this
        have he := (odd_D_of_lift (F.extremal n) (c n) hl (by
          have hr := (c n).r_of_lift hl
          rw [← hr]; unfold LiftCfg.r
          have := abs_le.1 (hsz 0); have := abs_le.1 (hsz 1); have := abs_le.1 (hsz 2)
          have : (10 : ℝ) ≤ ((F.p n : ℤ) - (c n).sz 0 - (c n).sz 1 - (c n).sz 2 : ℤ) := by push_cast; nlinarith
          have : (10 : ℤ) ≤ (F.p n : ℤ) - (c n).sz 0 - (c n).sz 1 - (c n).sz 2 := by exact_mod_cast this
          omega)).2
        have hex := LiftCfg.exchange_int hEx (F.extremal n) hl (T := Y + 1) (Y := Y) hT0 (he _)
          (by nlinarith) (by exact_mod_cast hL (Y + 1)) (by exact_mod_cast hL Y) hadj
        rw [hTY]; linarith
      · exact (hT T hTY j hj).trans (by nlinarith [Int.ediv_nonneg hj (show (0 : ℤ) ≤ Kb n by omega)])
    have := blocks_of_step (V := (c n).V T) (g := g) (r := r) (K := Kb n) (B := 2 * B n) (W := Wn n)
      (n := nbn n) (by omega) (by omega) hK1 (by rw [hWK]; omega) (by omega) hstep
    exact this
  set C : ℕ := (1568 * (90 + 24 * K0)).toNat with hCdef
  have hch : ∀ᶠ n in Uf, (chPts Tn F.p Wn nbn n).card ≤ C := by
    filter_upwards [hblk, hKb, hq] with n hb hn hqn
    obtain ⟨hK1, hE3, hK6, hKu, -⟩ := hn
    have hWK : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
    have h1 : (chPts Tn F.p Wn nbn n).card ≤ ((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card :=
      card_image_le
    have hBK : B n ≤ (90 + 24 * K0) * Kb n := by
      simp only [hBdef]
      have : |(c n).q| ≤ 6 * K0 * Kb n := by nlinarith
      nlinarith
    have h2 : (((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card : ℤ) ≤ 1568 * (90 + 24 * K0) := by
      have := hb.2; rw [hWK] at this
      have h3 : Kb n * (((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card : ℤ) ≤
          Kb n * (1568 * (90 + 24 * K0)) := by nlinarith
      exact le_of_mul_le_mul_left h3 (by omega)
    have : (((range (nbn n - 1)).filter (change (Tn n) 0 (Wn n))).card : ℤ) ≤ (C : ℤ) := by
      rw [hCdef, Int.toNat_of_nonneg (by nlinarith)]; exact h2
    omega
  have hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (Wn n : ℝ) + minT Tn Wn nbn n ≤ ε * F.p n := by
    intro ε hε
    set ε' := min (ε / 80000) (1 / 100)
    have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
    filter_upwards [hblk, hKb, setting_facts F c hS ε' hε' (min_le_right _ _),
      inv_small hProf (show 0 < ε / 16000 by positivity)] with n hb hn hf hinv
    obtain ⟨hK1, hE3, hK6, hKu, -⟩ := hn
    obtain ⟨hm, hqs, -⟩ := hf
    have hWK : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
    have hW : (Wn n : ℝ) ≤ 2 * (c n).maxE + |((c n).q : ℝ)| := by
      have : ((Wn n : ℕ) : ℤ) ≤ 2 * (c n).maxE + |(c n).q| := by rw [hWK]; exact hKu
      have h' : (((Wn n : ℕ) : ℤ) : ℝ) ≤ ((2 * (c n).maxE + |(c n).q| : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h'; exact h'
    have hM : (minT Tn Wn nbn n : ℝ) ≤ 1568 * (7 * (c n).maxE + 3 + 2 * |((c n).q : ℝ)|) := by
      have : (minT Tn Wn nbn n : ℝ) ≤ ((392 * (2 * B n) : ℤ) : ℝ) := by exact_mod_cast hb.1
      simp only [hBdef] at this; push_cast at this; linarith
    have he1 : ε' ≤ ε / 80000 := min_le_left _ _
    have hp0 : (0 : ℝ) ≤ F.p n := Nat.cast_nonneg _
    have : ε' * F.p n ≤ ε / 80000 * F.p n := mul_le_mul_of_nonneg_right he1 hp0
    linarith
  have hW : ∀ n, (c n).maxE ≤ (c n).W - 1 - |(c n).q| := by
    intro n
    have h0 := le_abs_self ((c n).E 0); have h1 := le_abs_self ((c n).E 1); have h2 := le_abs_self ((c n).E 2)
    have : (c n).maxE ≤ max |(c n).E 0| (max |(c n).E 1| |(c n).E 2|) :=
      max_le_max h0 (max_le_max h1 h2)
    unfold LiftCfg.W; omega
  refine ⟨C, ?_, hch, ?_, fun P hP => limPts_card _ C hch P hP, fun s u hs hsu hu hX => ?_⟩
  · filter_upwards [hblk, hKb] with n hb hn
    obtain ⟨-, hE3, -⟩ := hn
    have := hW n; have := abs_nonneg (c n).q
    have h1 := hb.1
    simp only [hBdef] at h1
    nlinarith
  · filter_upwards [hKb] with n hn
    obtain ⟨hK1, hE3, hK6, hKu, -⟩ := hn
    have := hW n; have := abs_nonneg (c n).q
    exact ⟨by have : ((Kb n).toNat : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
              omega, by omega⟩
  refine (profile_pieces hProf Wn nbn ?_ ?_ hsmall hs hsu hu hX).imp (fun h => h.1) (fun h => h.1)
  · filter_upwards [hKb] with n hn
    obtain ⟨hK1, -⟩ := hn
    have : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega)
    omega
  · filter_upwards [hKb] with n hn
    obtain ⟨hK1, -⟩ := hn
    have hW : 0 < Wn n := by have : ((Wn n : ℕ) : ℤ) = Kb n := Int.toNat_of_nonneg (by omega); omega
    have := Nat.lt_div_mul_add (a := F.p n) hW
    have : F.p n < (F.p n / Wn n + 1) * Wn n := by rw [add_mul, one_mul]; exact this
    exact_mod_cast this

end BridgePlan.HalfA
