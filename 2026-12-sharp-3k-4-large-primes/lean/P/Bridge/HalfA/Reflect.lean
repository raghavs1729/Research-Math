import P.Bridge.HalfA.Lim
import P.Bridge.HalfA.Basic

-- ===== ReflectCount =====

/-!
# Reflection of profiles (TIPS l.35; LIMITFORMS l.43, "common to the three sides by reflection")

Finite form: if `Y, Z ⊆ ℕ` have no pair summing to `Q`, then for `0 ≤ t ≤ Q`
`#(Y ∩ [0,t]) + #(Z ∩ [Q−t, Q]) ≤ t + 1` and `≥ t + 1 − σ`, `σ = Q + 1 − #(Y ∩ [0,Q]) − #(Z ∩ [0,Q])`.
-/

open Finset

namespace BridgePlan.HalfA

theorem refl_count (Y Z : Finset ℤ) (Q t : ℤ) (h0 : 0 ≤ t) (htQ : t ≤ Q) (hY : ∀ y ∈ Y, 0 ≤ y)
    (hZ : ∀ z ∈ Z, 0 ≤ z) (hd : ∀ y ∈ Y, ∀ z ∈ Z, y + z ≠ Q) :
    ((Y.filter (· ≤ t)).card : ℤ) + (Z.filter (fun z => Q - t ≤ z ∧ z ≤ Q)).card ≤ t + 1 ∧
      ((Y.filter (· ≤ Q)).card : ℤ) + (Z.filter (· ≤ Q)).card - (Q - t) ≤
        ((Y.filter (· ≤ t)).card : ℤ) + (Z.filter (fun z => Q - t ≤ z ∧ z ≤ Q)).card := by
  classical
  constructor
  · set Z₁ := (Z.filter (fun z => Q - t ≤ z ∧ z ≤ Q)).image (· - (Q - t))
    have hZ₁ : Z₁.card = (Z.filter (fun z => Q - t ≤ z ∧ z ≤ Q)).card :=
      card_image_of_injective _ (fun a b h => by simpa using h)
    have h := disj_count (Y.filter (· ≤ t)) Z₁ t h0 (fun y hy => hY y (mem_filter.1 hy).1)
      (fun z hz => by
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hz; have := (mem_filter.1 hw).2; omega)
      (fun y hy z hz => by
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
        have := hd y (mem_filter.1 hy).1 w (mem_filter.1 hw).1; omega)
    have e1 : (Y.filter (· ≤ t)).filter (· ≤ t) = Y.filter (· ≤ t) := by
      rw [filter_filter]; congr 1; ext y; simp
    have e2 : Z₁.filter (· ≤ t) = Z₁ := filter_true_of_mem fun z hz => by
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hz; have := (mem_filter.1 hw).2; omega
    rw [e1, e2, hZ₁] at h
    exact h
  · by_cases htQ' : t = Q
    · subst htQ'
      have : Z.filter (fun z => t - t ≤ z ∧ z ≤ t) = Z.filter (· ≤ t) := by
        apply filter_congr; intro z hz; have := hZ z hz; constructor
        · exact fun h => h.2
        · exact fun h => ⟨by omega, h⟩
      rw [this]; omega
    · set Y₂ := (Y.filter (fun y => t < y ∧ y ≤ Q)).image (· - (t + 1))
      set Z₂ := Z.filter (· ≤ Q - t - 1)
      have hY₂ : Y₂.card = (Y.filter (fun y => t < y ∧ y ≤ Q)).card :=
        card_image_of_injective _ (fun a b h => by simpa using h)
      have h := disj_count Y₂ Z₂ (Q - t - 1) (by omega)
        (fun y hy => by obtain ⟨w, hw, rfl⟩ := mem_image.1 hy; have := (mem_filter.1 hw).2; omega)
        (fun z hz => hZ z (mem_filter.1 hz).1)
        (fun y hy z hz => by
          obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
          have := hd w (mem_filter.1 hw).1 z (mem_filter.1 hz).1; omega)
      have e1 : Y₂.filter (· ≤ Q - t - 1) = Y₂ := filter_true_of_mem fun y hy => by
        obtain ⟨w, hw, rfl⟩ := mem_image.1 hy; have := (mem_filter.1 hw).2; omega
      have e2 : Z₂.filter (· ≤ Q - t - 1) = Z₂ := by rw [filter_filter]; congr 1; ext z; simp
      rw [e1, e2, hY₂] at h
      -- splitting the two counts
      have sY : (Y.filter (· ≤ Q)).card = (Y.filter (· ≤ t)).card + (Y.filter (fun y => t < y ∧ y ≤ Q)).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext y; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨hy, h⟩; by_cases h' : y ≤ t
            · exact Or.inl ⟨hy, h'⟩
            · exact Or.inr ⟨hy, by omega, h⟩
          · rintro (⟨hy, h⟩ | ⟨hy, -, h⟩) <;> exact ⟨hy, by omega⟩
        · rw [disjoint_left]; intro y h1 h2
          simp only [mem_filter] at h1 h2; omega
      have sZ : (Z.filter (· ≤ Q)).card = (Z.filter (fun z => Q - t ≤ z ∧ z ≤ Q)).card + Z₂.card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext z; simp only [Z₂, mem_filter, mem_union]
          constructor
          · rintro ⟨hz, h⟩; by_cases h' : Q - t ≤ z
            · exact Or.inl ⟨hz, h', h⟩
            · exact Or.inr ⟨hz, by omega⟩
          · rintro (⟨hz, -, h⟩ | ⟨hz, h⟩) <;> exact ⟨hz, by omega⟩
        · rw [disjoint_left]; intro z h1 h2
          simp only [Z₂, mem_filter] at h1 h2; omega
      have : (Z₂.card : ℤ) = (Z₂.filter (· ≤ Q - t - 1)).card := by rw [e2]
      push_cast [sY, sZ]
      omega

end BridgePlan.HalfA

-- ===== ReflectProfile =====

open Filter Topology

namespace BridgePlan.HalfA

variable {T : ℕ → Finset ℤ} {p : ℕ → ℕ}

theorem cntR_diff_le (S : Finset ℤ) (x y : ℝ) :
    |(cntR S y : ℝ) - cntR S x| ≤ |y - x| + 1 := by
  rcases le_total x y with h | h
  · rw [cntR_le_Icc S x y h, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by linarith)]
    exact card_Ioc_real S x y h
  · rw [abs_sub_comm, cntR_le_Icc S y x h, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm,
      abs_of_nonneg (by linarith)]
    exact card_Ioc_real S y x h

/-- Counting at moving positions `a_n` with `a_n / p_n → a`. -/
theorem ratio_moving (hP : Profile T p) {a : ℝ} (ha : 0 ≤ a) (x : ℕ → ℝ)
    (hx : Tendsto (fun n => x n / p n) Uf (𝓝 a)) :
    Tendsto (fun n => (cntR (T n) (x n) : ℝ) / p n) Uf (𝓝 (dens T p a)) := by
  have h1 := dens_tendsto hP ha
  have hdiff : Tendsto (fun n => (cntR (T n) (x n) : ℝ) / p n - ratio T p a n) Uf (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hx' := (Metric.tendsto_nhds.1 hx) (ε / 2) (by positivity)
    filter_upwards [hx', inv_small hP (show 0 < ε / 4 by positivity)] with n hn hinv
    have hp : (0 : ℝ) < p n := by
      have : (0 : ℝ) < ε / 4 * p n := by linarith
      by_contra h; push Not at h; nlinarith
    rw [Real.dist_eq] at hn ⊢
    rw [sub_zero, ratio, ← sub_div, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    have := cntR_diff_le (T n) (a * p n) (x n)
    have hxa : |x n - a * p n| = |x n / p n - a| * p n := by
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp
    rw [hxa] at this
    have : |x n / p n - a| * p n ≤ ε / 2 * p n := mul_le_mul_of_nonneg_right hn.le hp.le
    nlinarith
  have := h1.add hdiff
  simp only [add_zero] at this
  refine this.congr fun n => ?_
  ring

end BridgePlan.HalfA

namespace BridgePlan.HalfA

open Finset Filter Topology

variable {Y Z : ℕ → Finset ℤ} {p : ℕ → ℕ}

theorem cntR_int (S : Finset ℤ) (t : ℤ) : cntR S (t : ℝ) = (S.filter (· ≤ t)).card := by
  unfold cntR; congr 1; ext z; simp only [mem_filter, Int.cast_le]

/-- **Reflection of profiles**: two sides avoiding the sum `Q_n` (`Q_n / p_n → κ`) with `o(p)` slack
satisfy `dens_Y(x) + dens_Z(κ) − dens_Z(κ − x) = x` on `[0, κ]`. -/
theorem reflect_profile (hPY : Profile Y p) (hPZ : Profile Z p) (Qn : ℕ → ℤ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hQ : Tendsto (fun n => (Qn n : ℝ) / p n) Uf (𝓝 κ)) (hQ0 : ∀ᶠ n in Uf, 0 ≤ Qn n)
    (hd : ∀ᶠ n in Uf, ∀ y ∈ Y n, ∀ z ∈ Z n, y + z ≠ Qn n)
    (hσ : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
      ((Qn n + 1 - ((Y n).filter (· ≤ Qn n)).card - ((Z n).filter (· ≤ Qn n)).card : ℤ) : ℝ) ≤ ε * p n)
    {x : ℝ} (hx0 : 0 ≤ x) (hxκ : x ≤ κ) :
    dens Y p x + (dens Z p κ - dens Z p (κ - x)) = x := by
  set t : ℕ → ℤ := fun n => max 0 (min ⌊x * p n⌋ (Qn n))
  -- `t_n / p_n → x`
  have ht : Tendsto (fun n => (t n : ℝ) / p n) Uf (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 hQ) (ε / 2) (by positivity), inv_small hPY (show 0 < ε / 2 by positivity),
      hQ0] with n hn hinv hq0
    have hp : (0 : ℝ) < p n := by
      have : (0 : ℝ) < ε / 2 * p n := by linarith
      by_contra h; push Not at h; nlinarith
    rw [Real.dist_eq] at hn ⊢
    have hQr : |(Qn n : ℝ) - κ * p n| < ε / 2 * p n := by
      have : |(Qn n : ℝ) - κ * p n| = |(Qn n : ℝ) / p n - κ| * p n := by
        rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp
      rw [this]; exact mul_lt_mul_of_pos_right hn hp
    have fl := Int.floor_le (x * p n); have fl' := Int.lt_floor_add_one (x * p n)
    have hq0' : (0 : ℝ) ≤ Qn n := by exact_mod_cast hq0
    have hxp : x * p n ≤ κ * p n := mul_le_mul_of_nonneg_right hxκ hp.le
    have key : |(t n : ℝ) - x * p n| < ε * p n := by
      have hxp0 : 0 ≤ x * p n := mul_nonneg hx0 hp.le
      have hfl0 : 0 ≤ ⌊x * p n⌋ := Int.floor_nonneg.2 hxp0
      simp only [t]
      rcases le_total ⌊x * p n⌋ (Qn n) with h | h
      · rw [min_eq_left h, max_eq_right hfl0]
        rw [abs_lt]; constructor <;> push_cast <;> nlinarith [abs_lt.1 hQr]
      · rw [min_eq_right h, max_eq_right hq0]
        have h' : ((Qn n : ℤ) : ℝ) ≤ (⌊x * p n⌋ : ℝ) := by exact_mod_cast h
        rw [abs_lt]; constructor <;> nlinarith [abs_lt.1 hQr]
    rw [show (t n : ℝ) / p n - x = ((t n : ℝ) - x * p n) / p n by field_simp, abs_div, abs_of_pos hp,
      div_lt_iff₀ hp]
    exact key
  have hA := ratio_moving hPY hx0 (fun n => (t n : ℝ)) ht
  have hB := ratio_moving hPZ hκ (fun n => (Qn n : ℝ)) hQ
  have hC := ratio_moving hPZ (a := κ - x) (by linarith) (fun n => (Qn n : ℝ) - t n - 1)
    (by
      have h1 : Tendsto (fun n => (1 : ℝ) / p n) Uf (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        filter_upwards [inv_small hPY (show 0 < ε / 2 by positivity)] with n hinv
        have hp : (0 : ℝ) < p n := by
          have : (0 : ℝ) < ε / 2 * p n := by linarith
          by_contra h; push Not at h; nlinarith
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hp]; linarith
      have := (hQ.sub ht).sub h1
      simp only [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [hPY.big 1] with n hn
      have hp : (0 : ℝ) < p n := by exact_mod_cast hn
      field_simp)
  have hsum := (hA.add hB).sub hC
  -- the same combination tends to `x`
  have hsum' : Tendsto (fun n => (cntR (Y n) (t n) : ℝ) / p n + (cntR (Z n) (Qn n) : ℝ) / p n -
      (cntR (Z n) ((Qn n : ℝ) - t n - 1) : ℝ) / p n) Uf (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.1 ht) (ε / 2) (by positivity), hσ (ε / 4) (by positivity),
      inv_small hPY (show 0 < ε / 4 by positivity), hd, hQ0, hPY.sub, hPZ.sub] with n hn hs hinv hdn hq0 hsY hsZ
    have hp : (0 : ℝ) < p n := by
      have : (0 : ℝ) < ε / 4 * p n := by linarith
      by_contra h; push Not at h; nlinarith
    have ht0 : 0 ≤ t n := le_max_left _ _
    have htQ : t n ≤ Qn n := max_le hq0 (min_le_right _ _)
    obtain ⟨r1, r2⟩ := refl_count (Y n) (Z n) (Qn n) (t n) ht0 htQ (fun y hy => (hsY y hy).1)
      (fun z hz => (hsZ z hz).1) hdn
    have e1 : (cntR (Y n) (t n) : ℝ) = ((Y n).filter (· ≤ t n)).card := by exact_mod_cast cntR_int (Y n) (t n)
    have e2 : (cntR (Z n) (Qn n) : ℝ) - cntR (Z n) ((Qn n : ℝ) - t n - 1) =
        ((Z n).filter (fun z => Qn n - t n ≤ z ∧ z ≤ Qn n)).card := by
      rw [cntR_le_Icc _ _ _ (by have : (0 : ℝ) ≤ t n := by exact_mod_cast ht0
                                linarith)]
      congr 2; ext z; simp only [mem_filter]
      constructor
      · rintro ⟨hz, h1, h2⟩; refine ⟨hz, ?_, by exact_mod_cast h2⟩
        have : ((Qn n - t n - 1 : ℤ) : ℝ) < z := by push_cast; exact h1
        have := Int.cast_lt.1 this; omega
      · rintro ⟨hz, h1, h2⟩; refine ⟨hz, ?_, by exact_mod_cast h2⟩
        have : ((Qn n - t n - 1 : ℤ) : ℝ) < z := by exact_mod_cast (show Qn n - t n - 1 < z by omega)
        push_cast at this; exact this
    rw [Real.dist_eq] at hn ⊢
    have hcomb : (cntR (Y n) (t n) : ℝ) / p n + (cntR (Z n) (Qn n) : ℝ) / p n -
        (cntR (Z n) ((Qn n : ℝ) - t n - 1) : ℝ) / p n =
        ((((Y n).filter (· ≤ t n)).card : ℝ) + ((Z n).filter (fun z => Qn n - t n ≤ z ∧ z ≤ Qn n)).card) / p n := by
      rw [← e1, ← e2]; ring
    rw [hcomb]
    have r1' : ((((Y n).filter (· ≤ t n)).card : ℝ) + ((Z n).filter (fun z => Qn n - t n ≤ z ∧ z ≤ Qn n)).card)
        ≤ t n + 1 := by exact_mod_cast r1
    have r2' : (((Y n).filter (· ≤ Qn n)).card : ℝ) + ((Z n).filter (· ≤ Qn n)).card - (Qn n - t n) ≤
        ((((Y n).filter (· ≤ t n)).card : ℝ) + ((Z n).filter (fun z => Qn n - t n ≤ z ∧ z ≤ Qn n)).card) := by
      exact_mod_cast r2
    push_cast at hs
    have hdist : |((((Y n).filter (· ≤ t n)).card : ℝ) + ((Z n).filter (fun z => Qn n - t n ≤ z ∧ z ≤ Qn n)).card) / p n
        - (t n : ℝ) / p n| ≤ ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
      constructor <;> nlinarith
    calc _ ≤ |((((Y n).filter (· ≤ t n)).card : ℝ) + ((Z n).filter (fun z => Qn n - t n ≤ z ∧ z ≤ Qn n)).card) / p n
          - (t n : ℝ) / p n| + |(t n : ℝ) / p n - x| := abs_sub_le _ _ _
      _ < ε := by linarith
  have := tendsto_nhds_unique hsum hsum'
  linarith

end BridgePlan.HalfA
