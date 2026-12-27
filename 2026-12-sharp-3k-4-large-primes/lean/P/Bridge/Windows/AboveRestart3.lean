import P.Bridge.Windows.AboveRestart2

/-!
# Above four: the restart (diagonal over `ε`)

`restart`: from the restart step at `ε = ε₀/(j+1)` along a diagonal `j = J n → ∞`, a new multiplier
whose configuration puts `A` and `B` on arcs of length exactly `σ - 1`.
-/

open Finset Filter Topology Set
open scoped Pointwise

namespace BridgePlan.Above

open LowDensity Windows

variable {F : FailSeq} (hG : GoodLimit F)

/-- **Diagonal along the ultrafilter.** -/
theorem diag (P : ℕ → ℕ → Prop) (h : ∀ j, ∀ᶠ n in Uf, P j n) :
    ∃ J : ℕ → ℕ, (∀ᶠ n in Uf, P (J n) n) ∧ ∀ K, ∀ᶠ n in Uf, K ≤ J n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun j => ∀ i ≤ j, P i n) n, ?_, ?_⟩
  · filter_upwards [h 0] with n hn
    have := Nat.findGreatest_spec (P := fun j => ∀ i ≤ j, P i n) (m := 0) (Nat.zero_le n)
      (fun i hi => by rw [Nat.le_zero.1 hi]; exact hn)
    exact this _ le_rfl
  · intro K
    have hK : ∀ᶠ n in Uf, ∀ i ≤ K, P i n := by
      rw [show (∀ᶠ n in Uf, ∀ i ≤ K, P i n) ↔ ∀ i ≤ K, ∀ᶠ n in Uf, P i n from
        Filter.eventually_all_finite (Set.finite_le_nat K) |>.trans (by simp)]
      exact fun i _ => h i
    have hge : ∀ᶠ n in Uf, K ≤ n := by
      have : (Uf : Filter ℕ) ≤ atTop := by
        rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
      exact this (eventually_ge_atTop K)
    filter_upwards [hK, hge] with n hn hKn
    exact Nat.le_findGreatest hKn hn

open Classical in
/-- **The restart.** -/
theorem restart (hL4 : 4 < 1 / hG.α) (m : (n : ℕ) → ZMod (F.p n)) (hm : ∀ᶠ n in Uf, m n ≠ 0)
    (cA cB a b σ : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hD : a + b < 1 / hG.α) (hσ3 : σ < 3)
    (hσ1 : 1 ≤ σ)
    (hAm : Φ hG m F.A (cA + a) - Φ hG m F.A cA = 1)
    (hBm : Φ hG m F.B (cB + b) - Φ hG m F.B cB = 1)
    (hσ : Φ hG m (fun n => F.A n + F.B n) (cA + cB + (a + b)) -
      Φ hG m (fun n => F.A n + F.B n) (cA + cB) = σ) :
    ∃ m' : (n : ℕ) → ZMod (F.p n), ∃ _ : ∀ᶠ n in Uf, m' n ≠ 0,
      (∃ c, Φ hG m' F.A (c + (σ - 1)) - Φ hG m' F.A c = 1) ∧
      (∃ c, Φ hG m' F.B (c + (σ - 1)) - Φ hG m' F.B c = 1) := by
  have ha := alpha_pos hG
  set L := 1 / hG.α with hL
  set ε₀ := min (1 / 100) (min ((3 - σ) / 40) (min ((L - a - b) / 8) ((L - 2 * σ + 2) / 40)))
    with hε₀
  have hε₀0 : 0 < ε₀ := by
    refine lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hε₀1 : ε₀ ≤ 1 / 100 := min_le_left _ _
  have hε₀2 : ε₀ ≤ (3 - σ) / 40 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀3 : ε₀ ≤ (L - a - b) / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀4 : ε₀ ≤ (L - 2 * σ + 2) / 40 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set εj : ℕ → ℝ := fun j => ε₀ / (j + 1) with hεj
  have hεj0 : ∀ j, 0 < εj j := fun j => by positivity
  have hεjle : ∀ j, εj j ≤ ε₀ := fun j => by
    simp only [hεj]; rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- the data predicate
  set Q : (j : ℕ) → (n : ℕ) → ZMod (F.p n) × ℝ × ℝ → Prop := fun j n x =>
    x.1 ≠ 0 ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ L) ∧ (0 ≤ x.2.2 ∧ x.2.2 ≤ L) ∧
      (badCount x.1⁻¹ (F.A n) hG.α x.2.1 (σ - 1 + 7 * εj j) : ℝ) ≤ εj j * (hG.α * F.p n) ∧
      (badCount x.1⁻¹ (F.B n) hG.α x.2.2 (σ - 1 + 7 * εj j) : ℝ) ≤ εj j * (hG.α * F.p n) with hQ
  have hstep : ∀ j, ∀ᶠ n in Uf, ∃ x, Q j n x := by
    intro j
    filter_upwards [restart_step hG m hm cA cB a b σ (εj j) ha0 hb0 hσ3 hL4 (hεj0 j)
      ((hεjle j).trans hε₀1) ((hεjle j).trans hε₀2) ((hεjle j).trans hε₀3) ((hεjle j).trans hε₀4)
      hAm hBm hσ] with n ⟨d, hd, PA, PB, hPA, hPB, hbA, hbB⟩
    exact ⟨(d, PA, PB), hd, hPA, hPB, hbA, hbB⟩
  obtain ⟨J, hJ, hJinf⟩ := diag (fun j n => ∃ x, Q j n x) hstep
  set data : (n : ℕ) → ZMod (F.p n) × ℝ × ℝ := fun n =>
    if h : ∃ x, Q (J n) n x then h.choose else (1, 0, 0) with hdata
  have hdQ : ∀ᶠ n in Uf, Q (J n) n (data n) := by
    filter_upwards [hJ] with n hn
    simp only [hdata, dif_pos hn]
    exact hn.choose_spec
  set m' : (n : ℕ) → ZMod (F.p n) := fun n => (data n).1⁻¹ with hm'
  have hm'0 : ∀ᶠ n in Uf, m' n ≠ 0 := by
    filter_upwards [hdQ] with n hn
    letI := F.fact n
    exact inv_ne_zero hn.1
  refine ⟨m', hm'0, ?_, ?_⟩
  · -- `A`
    refine mass_arc hG m' F.A 1 (Φ_per hG m' F.A 1 (by rw [one_mul]; exact hG.sizeA))
      (Φ_lip hG m' F.A hm'0) (σ - 1) (by linarith) (by linarith)
      (fun n => min (max (data n).2.1 0) L) (fun n => ⟨le_min (le_max_right _ _) (by linarith),
        min_le_right _ _⟩) ?_
    intro η hη
    have hK : ∃ K : ℕ, ε₀ / (K + 1) ≤ η / 7 := by
      obtain ⟨K, hK⟩ := exists_nat_gt (7 * ε₀ / η)
      refine ⟨K, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_lt_iff₀ hη] at hK; nlinarith
    obtain ⟨K, hK⟩ := hK
    filter_upwards [hdQ, hJinf K] with n hn hKn
    obtain ⟨-, hP1, -, hbA, -⟩ := hn
    have hεn : εj (J n) ≤ η / 7 := by
      simp only [hεj]
      calc ε₀ / ((J n : ℝ) + 1) ≤ ε₀ / ((K : ℝ) + 1) := by
            apply div_le_div_of_nonneg_left hε₀0.le (by positivity)
            have : (K : ℝ) ≤ J n := by exact_mod_cast hKn
            linarith
        _ ≤ η / 7 := hK
    have hclamp : min (max (data n).2.1 0) L = (data n).2.1 := by
      rw [max_eq_left hP1.1, min_eq_left hP1.2]
    simp only [hclamp]
    refine le_trans ?_ (hbA.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    have : (F.A n).filter (fun x => ¬ ∃ j : ℤ, (data n).2.1 - η ≤ (ph m' n x + j) / hG.α ∧
        (ph m' n x + j) / hG.α ≤ (data n).2.1 + (σ - 1) + η) ⊆
        (F.A n).filter (fun x => ¬ ∃ j : ℤ, (data n).2.1 ≤ (ph1 (data n).1⁻¹ x + j) / hG.α ∧
        (ph1 (data n).1⁻¹ x + j) / hG.α ≤ (data n).2.1 + (σ - 1 + 7 * εj (J n))) := by
      intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨hx.1, fun ⟨j, h1, h2⟩ => hx.2 ⟨j, ?_, ?_⟩⟩
      · show (data n).2.1 - η ≤ (ph1 (data n).1⁻¹ x + j) / hG.α; linarith
      · show (ph1 (data n).1⁻¹ x + j) / hG.α ≤ (data n).2.1 + (σ - 1) + η; linarith
    exact_mod_cast Finset.card_le_card this
  · -- `B`
    refine mass_arc hG m' F.B 1 (Φ_per hG m' F.B 1 (by rw [one_mul]; exact hG.sizeB))
      (Φ_lip hG m' F.B hm'0) (σ - 1) (by linarith) (by linarith)
      (fun n => min (max (data n).2.2 0) L) (fun n => ⟨le_min (le_max_right _ _) (by linarith),
        min_le_right _ _⟩) ?_
    intro η hη
    have hK : ∃ K : ℕ, ε₀ / (K + 1) ≤ η / 7 := by
      obtain ⟨K, hK⟩ := exists_nat_gt (7 * ε₀ / η)
      refine ⟨K, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [div_lt_iff₀ hη] at hK; nlinarith
    obtain ⟨K, hK⟩ := hK
    filter_upwards [hdQ, hJinf K] with n hn hKn
    obtain ⟨-, -, hP2, -, hbB⟩ := hn
    have hεn : εj (J n) ≤ η / 7 := by
      simp only [hεj]
      calc ε₀ / ((J n : ℝ) + 1) ≤ ε₀ / ((K : ℝ) + 1) := by
            apply div_le_div_of_nonneg_left hε₀0.le (by positivity)
            have : (K : ℝ) ≤ J n := by exact_mod_cast hKn
            linarith
        _ ≤ η / 7 := hK
    have hclamp : min (max (data n).2.2 0) L = (data n).2.2 := by
      rw [max_eq_left hP2.1, min_eq_left hP2.2]
    simp only [hclamp]
    refine le_trans ?_ (hbB.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    have : (F.B n).filter (fun x => ¬ ∃ j : ℤ, (data n).2.2 - η ≤ (ph m' n x + j) / hG.α ∧
        (ph m' n x + j) / hG.α ≤ (data n).2.2 + (σ - 1) + η) ⊆
        (F.B n).filter (fun x => ¬ ∃ j : ℤ, (data n).2.2 ≤ (ph1 (data n).1⁻¹ x + j) / hG.α ∧
        (ph1 (data n).1⁻¹ x + j) / hG.α ≤ (data n).2.2 + (σ - 1 + 7 * εj (J n))) := by
      intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨hx.1, fun ⟨j, h1, h2⟩ => hx.2 ⟨j, ?_, ?_⟩⟩
      · show (data n).2.2 - η ≤ (ph1 (data n).1⁻¹ x + j) / hG.α; linarith
      · show (ph1 (data n).1⁻¹ x + j) / hG.α ≤ (data n).2.2 + (σ - 1) + η; linarith
    exact_mod_cast Finset.card_le_card this

end BridgePlan.Above
