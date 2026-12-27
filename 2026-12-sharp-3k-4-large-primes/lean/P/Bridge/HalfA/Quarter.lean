import P.Bridge.HalfA.Shape
import P.Bridge.HalfA.Reflect
import P.Bridge.HalfA.Hi

-- ===== DensRev =====

/-!
# From high coordinates to original coordinates (LIMITFORMS l.53)

`dens_rev`: for `T_n = L_n − U_n` with `L_n / p_n → λ`: `dens_T(y) = dens_U(1) − dens_U(λ − y)` on `[0, λ]`.
-/

open Finset Filter Topology

namespace BridgePlan.HalfA

variable {U : ℕ → Finset ℤ} {p : ℕ → ℕ}

theorem cnt_rev (S : Finset ℤ) (L : ℤ) (y : ℝ) :
    cntR (S.image (fun x => L - x)) y = S.card - (S.filter (fun x : ℤ => (x : ℝ) < L - y)).card := by
  unfold cntR
  have h1 : (S.image (fun x => L - x)).filter (fun z : ℤ => (z : ℝ) ≤ y) =
      (S.filter (fun x : ℤ => ¬ (x : ℝ) < L - y)).image (fun x => L - x) := by
    ext z; simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩; refine ⟨x, ⟨hx, ?_⟩, rfl⟩; push_cast at h; push Not; linarith
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩; push Not at h; exact ⟨⟨x, hx, rfl⟩, by push_cast; linarith⟩
  rw [h1, card_image_of_injective _ (fun a b h => by simpa using h)]
  have := card_filter_add_card_filter_not (s := S) (fun x : ℤ => (x : ℝ) < L - y)
  omega

theorem lt_count_near (S : Finset ℤ) (a : ℝ) :
    |((S.filter (fun x : ℤ => (x : ℝ) < a)).card : ℝ) - cntR S a| ≤ 2 := by
  have h1 : (S.filter (fun x : ℤ => (x : ℝ) < a)).card ≤ cntR S a :=
    card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.le⟩
  have h2 : cntR S (a - 1) ≤ (S.filter (fun x : ℤ => (x : ℝ) < a)).card :=
    card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by linarith⟩
  have h3 := cntR_diff_le S (a - 1) a
  rw [abs_le] at h3 ⊢
  have : |a - (a - 1)| = 1 := by rw [show a - (a - 1) = 1 by ring, abs_one]
  rw [this] at h3
  have h1' : ((S.filter (fun x : ℤ => (x : ℝ) < a)).card : ℝ) ≤ cntR S a := by exact_mod_cast h1
  have h2' : (cntR S (a - 1) : ℝ) ≤ (S.filter (fun x : ℤ => (x : ℝ) < a)).card := by exact_mod_cast h2
  constructor <;> linarith [h3.1, h3.2]

theorem dens_rev (hPU : Profile U p) (Ln : ℕ → ℤ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hL : Tendsto (fun n => (Ln n : ℝ) / p n) Uf (𝓝 lam))
    (hPT : Profile (fun n => (U n).image (fun x => Ln n - x)) p) {y : ℝ} (hy0 : 0 ≤ y) (hyl : y ≤ lam) :
    dens (fun n => (U n).image (fun x => Ln n - x)) p y = dens U p 1 - dens U p (lam - y) := by
  have hT := dens_tendsto hPT hy0
  have h1 := dens_tendsto hPU (show (0 : ℝ) ≤ 1 by norm_num)
  have h2 := ratio_moving hPU (a := lam - y) (by linarith) (fun n => (Ln n : ℝ) - y * p n)
    (by
      have := hL.sub (tendsto_const_nhds (x := y))
      refine this.congr' ?_
      filter_upwards [hPU.big 1] with n hn
      have hp : (0 : ℝ) < p n := by exact_mod_cast hn
      field_simp)
  have hcomb := h1.sub h2
  -- the two limits agree
  have hlim : Tendsto (fun n => ratio (fun n => (U n).image (fun x => Ln n - x)) p y n) Uf
      (𝓝 (dens U p 1 - dens U p (lam - y))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hcomb) (ε / 2) (by positivity), hPU.sub,
      inv_small hPU (show 0 < ε / 6 by positivity)] with n hn hsub hinv
    have hp : (0 : ℝ) < p n := by
      have : (0 : ℝ) < ε / 6 * p n := by linarith
      by_contra h; push Not at h; nlinarith
    rw [Real.dist_eq] at hn ⊢
    have hall : (cntR (U n) ((1 : ℝ) * p n) : ℝ) = (U n).card := by
      unfold cntR; rw [filter_true_of_mem]
      intro x hx; have := (hsub x hx).2; simp only [one_mul]; exact_mod_cast this
    have hr := cnt_rev (U n) (Ln n) (y * p n)
    have hnear := lt_count_near (U n) ((Ln n : ℝ) - y * p n)
    unfold ratio at hn ⊢
    rw [hr, Nat.cast_sub (card_filter_le _ _)]
    rw [hall] at hn
    have key : |((U n).card - ((U n).filter (fun x : ℤ => (x : ℝ) < (Ln n : ℝ) - y * p n)).card : ℝ) / p n -
        ((U n).card / p n - (cntR (U n) ((Ln n : ℝ) - y * p n) : ℝ) / p n)| ≤ ε / 2 := by
      rw [show ((U n).card - ((U n).filter (fun x : ℤ => (x : ℝ) < (Ln n : ℝ) - y * p n)).card : ℝ) / p n -
          ((U n).card / p n - (cntR (U n) ((Ln n : ℝ) - y * p n) : ℝ) / p n) =
          -(((U n).filter (fun x : ℤ => (x : ℝ) < (Ln n : ℝ) - y * p n)).card - cntR (U n) ((Ln n : ℝ) - y * p n)) / p n
          by field_simp; ring]
      rw [abs_div, abs_neg, abs_of_pos hp, div_le_iff₀ hp]
      linarith
    calc _ ≤ |((U n).card - ((U n).filter (fun x : ℤ => (x : ℝ) < (Ln n : ℝ) - y * p n)).card : ℝ) / p n -
          ((U n).card / p n - (cntR (U n) ((Ln n : ℝ) - y * p n) : ℝ) / p n)| +
          |((U n).card / p n - (cntR (U n) ((Ln n : ℝ) - y * p n) : ℝ) / p n) -
            (dens U p 1 - dens U p (lam - y))| := abs_sub_le _ _ _
      _ < ε := by linarith
  exact tendsto_nhds_unique hT hlim

end BridgePlan.HalfA

-- ===== QuarterOfDens =====

namespace BridgePlan.HalfA

open Finset Filter Topology

variable {S : ℕ → Finset ℤ} {p : ℕ → ℕ}

/-- The profile `min(y, 1/4)` (and total `1/4`) gives `|S △ [0, p/4]| = o(p)`. -/
theorem quarter_of_dens (hP : Profile S p) (h1 : dens S p 1 = 1 / 4)
    (hy : ∀ y, 0 ≤ y → y ≤ 1 / 2 → dens S p y = min y (1 / 4)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
      ((((S n) \ Icc 0 ((p n : ℤ) / 4)).card + ((Icc 0 ((p n : ℤ) / 4)) \ S n).card : ℕ) : ℝ) ≤ ε * p n := by
  intro ε hε
  set δ := min (ε / 16) (1 / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ ε / 16 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 16 := min_le_right _ _
  -- points above `p/4`
  have hA := dens_tendsto hP (show (0 : ℝ) ≤ 1 by norm_num)
  have hB := ratio_moving hP (a := 1 / 4) (by norm_num) (fun n => (p n : ℝ) / 4 - 1)
    (by
      have h0 : Tendsto (fun n => (1 : ℝ) / p n) Uf (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro e he
        filter_upwards [inv_small hP (show 0 < e / 2 by positivity)] with n hinv
        have hp : (0 : ℝ) < p n := by
          have : (0 : ℝ) < e / 2 * p n := by linarith
          by_contra h; push Not at h; nlinarith
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hp]; linarith
      have := (tendsto_const_nhds (x := (1 : ℝ) / 4)).sub h0
      simp only [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [hP.big 1] with n hn
      have hp : (0 : ℝ) < p n := by exact_mod_cast hn
      field_simp)
  have hAB := hA.sub hB
  rw [h1, hy (1 / 4) (by norm_num) (by norm_num), min_self, sub_self] at hAB
  have hfull := full_of_dens hP (a := δ) (b := 1 / 4 - δ) hδ.le (by linarith)
    (by rw [hy _ (by linarith) (by linarith), hy _ hδ.le (by linarith), min_eq_left (by linarith),
            min_eq_left (by linarith)])
  filter_upwards [(tendsto_order.1 hAB).2 (ε / 2) (by positivity), hfull (ε / 8) (by positivity),
    inv_small hP (show 0 < ε / 16 by positivity), hP.sub] with n h1n h2n hinv hsub
  have hp : (0 : ℝ) < p n := by
    have : (0 : ℝ) < ε / 16 * p n := by linarith
    by_contra h; push Not at h; nlinarith
  -- part 1
  have e1 : ((S n) \ Icc 0 ((p n : ℤ) / 4)).card ≤
      ((S n).filter (fun z : ℤ => (p n : ℝ) / 4 - 1 < (z : ℝ) ∧ (z : ℝ) ≤ 1 * p n)).card := by
    apply card_le_card
    intro z hz
    obtain ⟨hzS, hzI⟩ := mem_sdiff.1 hz
    have := hsub z hzS
    rw [mem_Icc] at hzI
    have hz4 : (p n : ℤ) / 4 < z := by push Not at hzI; exact hzI this.1
    have h4 := Int.emod_add_mul_ediv (p n : ℤ) 4
    have h4' := Int.emod_lt_of_pos (p n : ℤ) (show (0 : ℤ) < 4 by norm_num)
    have : ((p n : ℤ) : ℝ) / 4 - 1 < (z : ℝ) := by
      have : (p n : ℤ) < 4 * z + 4 := by omega
      have : ((p n : ℤ) : ℝ) < 4 * z + 4 := by exact_mod_cast this
      linarith
    refine mem_filter.2 ⟨hzS, by push_cast at this; exact this, ?_⟩
    have := (hsub z hzS).2; simp only [one_mul]; exact_mod_cast this
  have e1' := cntR_le_Icc (S n) ((p n : ℝ) / 4 - 1) (1 * p n) (by linarith)
  unfold ratio at h1n
  -- part 2
  set a := ⌈δ * p n⌉
  set b := ⌊(1 / 4 - δ) * p n⌋
  have e2 : (Icc 0 ((p n : ℤ) / 4)) \ S n ⊆ ((Icc a b) \ S n) ∪ (Icc 0 (a - 1) ∪ Icc (b + 1) ((p n : ℤ) / 4)) := by
    intro z hz
    obtain ⟨hzI, hzS⟩ := mem_sdiff.1 hz
    rw [mem_Icc] at hzI
    by_cases h1 : z < a
    · exact mem_union_right _ (mem_union_left _ (mem_Icc.2 ⟨hzI.1, by omega⟩))
    by_cases h2 : b < z
    · exact mem_union_right _ (mem_union_right _ (mem_Icc.2 ⟨by omega, hzI.2⟩))
    push Not at h1 h2
    exact mem_union_left _ (mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hzS⟩)
  have c1 := card_le_card e2
  have c2 := card_union_le ((Icc a b) \ S n) (Icc 0 (a - 1) ∪ Icc (b + 1) ((p n : ℤ) / 4))
  have c3 := card_union_le (Icc 0 (a - 1)) (Icc (b + 1) ((p n : ℤ) / 4))
  have ca := Int.ceil_lt_add_one (δ * p n); have cb := Int.lt_floor_add_one ((1 / 4 - δ) * p n)
  have h4 := Int.emod_add_mul_ediv (p n : ℤ) 4
  have h4' := Int.emod_nonneg (p n : ℤ) (by norm_num : (4 : ℤ) ≠ 0)
  have d1 : ((Icc 0 (a - 1)).card : ℝ) ≤ δ * p n + 1 := by
    rw [Int.card_Icc]
    rcases le_total 0 (a - 1 + 1 - 0) with h | h
    · rw [show (((a - 1 + 1 - 0).toNat : ℕ) : ℝ) = ((a - 1 + 1 - 0 : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h]]
      push_cast; linarith
    · rw [Int.toNat_of_nonpos h]; simp; nlinarith
  have d2 : ((Icc (b + 1) ((p n : ℤ) / 4)).card : ℝ) ≤ δ * p n + 1 := by
    rw [Int.card_Icc]
    rcases le_total 0 ((p n : ℤ) / 4 + 1 - (b + 1)) with h | h
    · rw [show ((((p n : ℤ) / 4 + 1 - (b + 1)).toNat : ℕ) : ℝ) = (((p n : ℤ) / 4 + 1 - (b + 1) : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h]]
      have : (((p n : ℤ) / 4 : ℤ) : ℝ) ≤ (p n : ℝ) / 4 := by
        have : 4 * ((p n : ℤ) / 4) ≤ (p n : ℤ) := by omega
        have : ((4 * ((p n : ℤ) / 4) : ℤ) : ℝ) ≤ ((p n : ℤ) : ℝ) := by exact_mod_cast this
        push_cast at this; linarith
      push_cast; push_cast at this; linarith
    · rw [Int.toNat_of_nonpos h]; simp; nlinarith
  have hsum : ((((S n) \ Icc 0 ((p n : ℤ) / 4)).card : ℕ) : ℝ) ≤ ε / 2 * p n := by
    have : (((S n) \ Icc 0 ((p n : ℤ) / 4)).card : ℝ) ≤
        ((S n).filter (fun z : ℤ => (p n : ℝ) / 4 - 1 < (z : ℝ) ∧ (z : ℝ) ≤ 1 * p n)).card := by
      exact_mod_cast e1
    rw [← e1'] at this
    rw [← sub_div, div_lt_iff₀ hp] at h1n
    linarith
  have hsum2 : ((((Icc 0 ((p n : ℤ) / 4)) \ S n).card : ℕ) : ℝ) ≤ ε / 2 * p n := by
    have : (((Icc 0 ((p n : ℤ) / 4)) \ S n).card : ℝ) ≤ (((Icc a b) \ S n).card : ℝ) +
        ((Icc 0 (a - 1)).card + (Icc (b + 1) ((p n : ℤ) / 4)).card) := by
      exact_mod_cast c1.trans (c2.trans (Nat.add_le_add_left c3 _))
    have : δ * p n ≤ ε / 16 * p n := mul_le_mul_of_nonneg_right hδ1 hp.le
    linarith
  push_cast
  linarith

end BridgePlan.HalfA

-- ===== QuarterOfCommon =====

/-!
# A common profile: quarter interval or HIGHGAP (LIMITFORMS l.53)

If the three high-coordinate profiles agree on `[0, 1/2]`, are empty or full off a finite set and have
total `1/4`, then either the common profile is `(x − 1/4)₊` and `QuarterLimit` holds, or it has a
full-then-empty pattern, i.e. empty-then-full intervals in original coordinates on all three sides,
excluded by `HighGapStmt`.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology

theorem S_eq_image {p : ℕ} (c : LiftCfg p) (i : Fin 3) : (c.V i).image (fun x => c.L i - x) = c.S i := by
  unfold LiftCfg.V; rw [image_image]
  convert image_id (s := c.S i) using 2
  funext x; simp

theorem V_profile (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (i : Fin 3) :
    Profile (fun n => (c n).V i) F.p := by
  refine ⟨Filter.Eventually.of_forall fun n z hz => ?_, fun M => ?_⟩
  · have := LiftCfg.V_range hz; have := (c n).L_lt i; constructor <;> omega
  · exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop M).mono fun n hn => le_trans hn (F.mono.id_le n))

theorem S_profile (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (i : Fin 3) :
    Profile (fun n => (c n).S i) F.p := by
  refine ⟨Filter.Eventually.of_forall fun n z hz => ?_, fun M => ?_⟩
  · have := (c n).sub i z hz; have := (c n).L_lt i; constructor <;> omega
  · exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop M).mono fun n hn => le_trans hn (F.mono.id_le n))

theorem dens_zero_V (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (i : Fin 3) :
    dens (fun n => (c n).V i) F.p 0 = 0 := by
  have h := dens_tendsto (V_profile F c i) le_rfl
  refine tendsto_nhds_unique h ?_
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [inv_small (V_profile F c i) (show 0 < ε / 2 by positivity)] with n hinv
  have hp : (0 : ℝ) < F.p n := by
    have : (0 : ℝ) < ε / 2 * F.p n := by linarith
    by_contra h; push Not at h; nlinarith
  rw [Real.dist_eq, sub_zero, ratio, zero_mul, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
  have : cntR ((c n).V i) 0 ≤ 1 := by
    unfold cntR
    have : ((c n).V i).filter (fun z : ℤ => (z : ℝ) ≤ 0) ⊆ {0} := by
      intro z hz
      rw [mem_filter] at hz
      have := (LiftCfg.V_range hz.1).1
      have : (z : ℝ) ≤ 0 := hz.2
      have : z ≤ 0 := by exact_mod_cast this
      rw [mem_singleton]; omega
    simpa using card_le_card this
  have : (cntR ((c n).V i) 0 : ℝ) ≤ 1 := by exact_mod_cast this
  linarith

theorem L_tendsto (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c) (i : Fin 3) :
    Tendsto (fun n => ((c n).L i : ℝ) / F.p n) Uf (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hS.diam (ε / 2) (by positivity), (V_profile F c i).big 1] with n hn hp1
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast hp1
  rw [Real.dist_eq, show ((c n).L i : ℝ) / F.p n - 1 / 2 = (((c n).L i : ℝ) - F.p n / 2) / F.p n by field_simp,
    abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have := hn i; have : 0 < ε * F.p n := mul_pos hε hp; linarith

/-- **A common profile gives the quarter interval** (LIMITFORMS l.53), from `HighGapStmt`. -/
theorem quarter_of_common (hHG : HighGapStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hS : HalfSetting F c) (B : Finset ℝ)
    (hcommon : ∀ i : Fin 3, ∀ x, 0 ≤ x → x ≤ 1 / 2 →
      dens (fun n => (c n).V i) F.p x = dens (fun n => (c n).V 0) F.p x)
    (hV1 : ∀ i, dens (fun n => (c n).V i) F.p 1 = 1 / 4)
    (hpiece : ∀ s u, 0 ≤ s → s ≤ u → u ≤ 1 / 2 → (∀ β ∈ B, β ∉ Set.Icc s u) →
      dens (fun n => (c n).V 0) F.p u = dens (fun n => (c n).V 0) F.p s ∨
      dens (fun n => (c n).V 0) F.p u - dens (fun n => (c n).V 0) F.p s = u - s) :
    QuarterLimit F c := by
  set D := dens (fun n => (c n).V 0) F.p
  have hP0 := V_profile F c 0
  set G : ℝ → ℝ := fun x => D (max x 0)
  have hmono : ∀ s u, s ≤ u → G s ≤ G u := fun s u h =>
    dens_mono hP0 (le_max_right _ _) (max_le_max h le_rfl)
  have hlip : ∀ s u, s ≤ u → G u - G s ≤ u - s := by
    intro s u h
    have := dens_lip hP0 (le_max_right s 0) (max_le_max h (le_refl 0))
    have : max u 0 - max s 0 ≤ u - s := by
      rcases le_total 0 s with h1 | h1 <;> rcases le_total 0 u with h2 | h2 <;>
        simp only [max_eq_left, max_eq_right, h1, h2] <;> linarith
    simp only [G]; linarith
  have hG0 : G 0 = 0 := by simp only [G, max_self]; exact dens_zero_V F c 0
  have hD12 : D (1 / 2) = 1 / 4 := by
    have h1 := hV1 0
    have hle := dens_mono hP0 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    refine le_antisymm (by rw [← h1]; exact hle) (le_of_forall_pos_lt_add fun ε hε => ?_)
    have hlim := (dens_tendsto hP0 (show (0 : ℝ) ≤ 1 by norm_num)).sub
      (dens_tendsto hP0 (show (0 : ℝ) ≤ 1 / 2 by norm_num))
    have hev : ∀ᶠ n in Uf, ratio (fun n => (c n).V 0) F.p 1 n - ratio (fun n => (c n).V 0) F.p (1 / 2) n ≤ ε / 2 := by
      filter_upwards [hS.diam (ε / 8) (by positivity), inv_small hP0 (show 0 < ε / 8 by positivity),
        hP0.big 1] with n hd hinv hp1
      have hp : (0 : ℝ) < F.p n := by exact_mod_cast hp1
      rw [ratio_sub n hp1 (show (1 / 2 : ℝ) ≤ 1 by norm_num), div_le_iff₀ hp]
      set M : ℝ := max ((c n).L 0 : ℝ) (1 / 2 * F.p n)
      have hsub : ((c n).V 0).filter (fun z : ℤ => 1 / 2 * F.p n < (z : ℝ) ∧ (z : ℝ) ≤ 1 * F.p n) ⊆
          ((c n).V 0).filter (fun z : ℤ => 1 / 2 * F.p n < (z : ℝ) ∧ (z : ℝ) ≤ M) := by
        intro z hz
        simp only [mem_filter] at hz ⊢
        refine ⟨hz.1, hz.2.1, le_trans ?_ (le_max_left _ _)⟩
        exact_mod_cast (LiftCfg.V_range hz.1).2
      have := card_le_card hsub
      have h2 := card_Ioc_real ((c n).V 0) (1 / 2 * F.p n) M (le_max_right _ _)
      have h3 := abs_le.1 (hd 0)
      have hM : M ≤ F.p n / 2 + ε / 8 * F.p n := max_le (by linarith [h3.2]) (by
        have : 0 ≤ ε / 8 * F.p n := by positivity
        linarith)
      have : ((((c n).V 0).filter (fun z : ℤ => 1 / 2 * F.p n < (z : ℝ) ∧ (z : ℝ) ≤ 1 * F.p n)).card : ℝ) ≤
          (((c n).V 0).filter (fun z : ℤ => 1 / 2 * F.p n < (z : ℝ) ∧ (z : ℝ) ≤ M)).card := by
        exact_mod_cast this
      linarith
    have := le_of_tendsto hlim hev
    linarith
  have hG12 : G (1 / 2) = 1 / 4 := by simp only [G, max_eq_left (show (0 : ℝ) ≤ 1 / 2 by norm_num)]; exact hD12
  have hpieceG : ∀ s u, 0 ≤ s → s ≤ u → u ≤ 1 / 2 → (∀ β ∈ B, β ∉ Set.Icc s u) →
      G u = G s ∨ G u - G s = u - s := by
    intro s u hs hsu hu hB
    simp only [G, max_eq_left hs, max_eq_left (hs.trans hsu)]
    exact hpiece s u hs hsu hu hB
  -- original coordinates
  have hSrev : ∀ i y, 0 ≤ y → y ≤ 1 / 2 →
      dens (fun n => (c n).S i) F.p y = 1 / 4 - D (1 / 2 - y) := by
    intro i y hy0 hy
    have hfun : (fun n => (c n).S i) = (fun n => ((c n).V i).image (fun x => (c n).L i - x)) := by
      funext n; rw [S_eq_image]
    have := dens_rev (V_profile F c i) (fun n => (c n).L i) (lam := 1 / 2) (by norm_num) (L_tendsto F c hS i)
      (by rw [← hfun]; exact S_profile F c i) hy0 hy
    rw [← hfun] at this
    rw [this, hV1 i, hcommon i _ (by linarith) (by linarith)]
  rcases shape_dichotomy G B hmono hlip hG0 hG12 hpieceG with hshape | ⟨a, b, c', d, ha, hab, hbc, hcd, hd, hGab, hGcd⟩
  · -- the quarter interval
    have hq : ∀ i, ∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
        (((((c n).S i) \ Icc 0 ((F.p n : ℤ) / 4)).card + ((Icc 0 ((F.p n : ℤ) / 4)) \ (c n).S i).card : ℕ) : ℝ)
          ≤ ε * F.p n := by
      intro i
      refine quarter_of_dens (S_profile F c i) ?_ fun y hy0 hy => ?_
      · -- total `1/4`
        have h1 := dens_tendsto (S_profile F c i) (show (0 : ℝ) ≤ 1 by norm_num)
        have h2 := dens_tendsto (V_profile F c i) (show (0 : ℝ) ≤ 1 by norm_num)
        rw [hV1 i] at h2
        refine tendsto_nhds_unique h1 (h2.congr' ?_)
        filter_upwards [(V_profile F c i).sub, (S_profile F c i).sub] with n hv hs
        unfold ratio cntR
        congr 2
        rw [filter_true_of_mem (fun z hz => by have := (hv z hz).2; simp only [one_mul]; exact_mod_cast this),
          filter_true_of_mem (fun z hz => by have := (hs z hz).2; simp only [one_mul]; exact_mod_cast this)]
        show ((c n).V i).card = ((c n).S i).card
        rw [← S_eq_image (c n) i, card_image_of_injective _ (fun a b h => by simpa using h)]
      · rw [hSrev i y hy0 hy]
        have := hshape (1 / 2 - y) (by linarith) (by linarith)
        simp only [G, max_eq_left (show (0 : ℝ) ≤ 1 / 2 - y by linarith)] at this
        rw [this]
        rcases le_total y (1 / 4) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    intro ε hε
    filter_upwards [hq 0 ε hε, hq 1 ε hε, hq 2 ε hε] with n h0 h1 h2
    intro i; fin_cases i
    exacts [h0, h1, h2]
  · -- a full-then-empty pattern: HIGHGAP
    exfalso
    have hDab : D b - D a = b - a := by
      simp only [G, max_eq_left (show (0 : ℝ) ≤ a by linarith), max_eq_left (show (0 : ℝ) ≤ b by linarith)] at hGab
      exact hGab
    have hDcd : D d = D c' := by
      simp only [G, max_eq_left (show (0 : ℝ) ≤ c' by linarith), max_eq_left (show (0 : ℝ) ≤ d by linarith)] at hGcd
      exact hGcd
    refine hHG F c hS (fun _ => 1 / 2 - d) (fun _ => 1 / 2 - c') (fun _ => 1 / 2 - b) (fun _ => 1 / 2 - a)
      (fun _ => ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩) ?_ ?_
    · intro ε hε
      have h : ∀ i, ∀ᶠ n in Uf, ((((c n).S i).filter (fun x : ℤ => (1 / 2 - d) * F.p n < (x : ℝ) ∧
          (x : ℝ) < (1 / 2 - c') * F.p n)).card : ℝ) ≤ ε * F.p n := by
        intro i
        refine empty_of_dens (S_profile F c i) (by linarith) (by linarith) ?_ ε hε
        rw [hSrev i _ (by linarith) (by linarith), hSrev i _ (by linarith) (by linarith),
          show (1 / 2 : ℝ) - (1 / 2 - c') = c' by ring, show (1 / 2 : ℝ) - (1 / 2 - d) = d by ring, hDcd]
      filter_upwards [h 0, h 1, h 2] with n h0 h1 h2
      intro i; fin_cases i
      exacts [h0, h1, h2]
    · intro ε hε
      have h : ∀ i, ∀ᶠ n in Uf, (((Icc ⌈(1 / 2 - b) * F.p n⌉ ⌊(1 / 2 - a) * F.p n⌋) \ (c n).S i).card : ℝ) ≤
          ε * F.p n := by
        intro i
        refine full_of_dens (S_profile F c i) (by linarith) (by linarith) ?_ ε hε
        rw [hSrev i _ (by linarith) (by linarith), hSrev i _ (by linarith) (by linarith),
          show (1 / 2 : ℝ) - (1 / 2 - a) = a by ring, show (1 / 2 : ℝ) - (1 / 2 - b) = b by ring]
        linarith
      filter_upwards [h 0, h 1, h 2] with n h0 h1 h2
      intro i; fin_cases i
      exacts [h0, h1, h2]

end BridgePlan.HalfA

