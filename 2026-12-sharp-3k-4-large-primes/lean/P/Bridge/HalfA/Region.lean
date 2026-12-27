import P.Bridge.HalfA.Pieces

-- ===== SparseRegion =====

/-!
# A sparse region near zero (TIPS l.33–37; LIMITFORMS l.47, "majority-occupied blocks end at `o(p)`")

A class whose profile vanishes on `[0, η']`, with no `Uf`-limit breakpoint in `(0, η']`: for every fixed
`δ > 0` the inner blocks of `(δp, η'p]` are eventually majority-out; along `Uf` a diagonal `b_n → 0`
keeps this, and then `(b_n p, η' p]` carries at most the minority total plus `2W` points.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

variable {T : ℕ → Finset ℤ} {p : ℕ → ℕ}

theorem dens_nonneg (hP : Profile T p) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ dens T p t :=
  ge_of_tendsto (dens_tendsto hP ht) (Eventually.of_forall fun n =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem sparse_region (hP : Profile T p) (W nb : ℕ → ℕ) (hW1 : ∀ᶠ n in Uf, 1 ≤ W n)
    (hcov : ∀ᶠ n in Uf, (p n : ℤ) < (nb n : ℤ) * W n)
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (W n : ℝ) + minT T W nb n ≤ ε * p n)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hX : ∀ β ∈ Set.Ioc 0 η, β ∉ limPts (chPts T p W nb)) (hzero : dens T p η = 0) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, b n ≤ ε) ∧
      ∀ᶠ n in Uf, (cntI (T n) ⌊b n * p n⌋ ⌊η * p n⌋ : ℤ) ≤ minT T W nb n + 2 * W n := by
  set Pr : ℝ → ℕ → Prop := fun δ n => ∀ k ∈ inner (W n) (nb n) ⌊δ * p n⌋ ⌊η * p n⌋, ¬ maj (T n) 0 (W n) k
  have hmono : ∀ δ δ' n, δ ≤ δ' → Pr δ n → Pr δ' n := by
    intro δ δ' n hδ h k hk
    apply h k
    simp only [Blocks.inner, Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, lt_of_le_of_lt (Int.floor_mono (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))) hk.2.1,
      hk.2.2⟩
  have hsmallδ : ∀ δ, 0 < δ → δ < η → ∀ᶠ n in Uf, Pr δ n := by
    intro δ hδ hδη
    rcases profile_pieces hP W nb hW1 hcov hsmall hδ.le hδη.le hη1
      (fun β hβ => hX β ⟨lt_of_lt_of_le hδ hβ.1, hβ.2⟩) with h | h
    · exact h.2
    · exfalso
      have := dens_nonneg hP hδ.le
      linarith [h.1]
  have hPr : ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, Pr δ n := by
    intro δ hδ
    filter_upwards [hsmallδ (min δ (η / 2)) (lt_min hδ (by linarith)) (lt_of_le_of_lt (min_le_right _ _)
      (by linarith))] with n hn
    exact hmono _ _ n (min_le_left _ _) hn
  obtain ⟨b, hb0, hb, hbP⟩ := uf_diagonal Pr hmono hPr
  refine ⟨b, hb0, hb, ?_⟩
  filter_upwards [hbP, hW1, hcov] with n hn hw hc
  refine region_count hw ?_ ?_ hn
  · have : (0 : ℝ) ≤ b n * p n := mul_nonneg (hb0 n).le (Nat.cast_nonneg _)
    have : (0 : ℤ) ≤ ⌊b n * p n⌋ := Int.floor_nonneg.2 this
    omega
  · have h1 : ⌊η * p n⌋ ≤ (p n : ℤ) := by
      have hp0 : (0 : ℝ) ≤ p n := Nat.cast_nonneg _
      have : η * p n ≤ (p n : ℝ) := by nlinarith
      exact Int.floor_le_iff.2 (by rw [Int.cast_natCast]; linarith)
    omega

end BridgePlan.HalfA

-- ===== Scales =====

namespace BridgePlan.HalfA

open Filter

/-- **Scales between `a` and `o(p)`**: for `1 ≤ a = o(p)`, `N₀ = ⌈√(a p)⌉` and `Top = ⌊√(√(a p) p)⌋` satisfy
`N₀ / a → ∞`, `Top / N₀ → ∞` and `Top = o(p)`. -/
theorem scales (p : ℕ → ℕ) (a : ℕ → ℝ) (ha1 : ∀ᶠ n in Uf, 1 ≤ a n)
    (ha : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, a n ≤ ε * p n) :
    ∃ N₀ Top : ℕ → ℤ, (∀ᶠ n in Uf, 0 < N₀ n) ∧ (∀ M : ℝ, ∀ᶠ n in Uf, M * a n ≤ N₀ n) ∧
      (∀ M : ℕ, ∀ᶠ n in Uf, N₀ n * 2 ^ M ≤ Top n) ∧ (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (Top n : ℝ) ≤ ε * p n) := by
  set s : ℕ → ℝ := fun n => Real.sqrt (a n * p n)
  have hp1 : ∀ᶠ n in Uf, (1 : ℝ) ≤ p n := by
    filter_upwards [ha1, ha 1 one_pos] with n h1 h2; linarith
  have hs1 : ∀ᶠ n in Uf, 1 ≤ s n := by
    filter_upwards [ha1, hp1] with n h1 h2
    exact Real.one_le_sqrt.2 (by nlinarith)
  refine ⟨fun n => ⌈s n⌉, fun n => ⌊Real.sqrt (s n * p n)⌋, ?_, fun M => ?_, fun M => ?_, fun ε hε => ?_⟩
  · filter_upwards [hs1] with n h
    exact Int.ceil_pos.2 (by linarith)
  · rcases le_or_gt M 0 with hM | hM
    · filter_upwards [hs1, ha1] with n h h1
      have : (0 : ℝ) ≤ ⌈s n⌉ := by exact_mod_cast (Int.ceil_pos.2 (by linarith : (0 : ℝ) < s n)).le
      nlinarith
    · filter_upwards [ha (1 / M ^ 2) (by positivity), ha1, hp1] with n h h1 hp
      have hMa : M ^ 2 * a n ≤ p n := by
        have := mul_le_mul_of_nonneg_left h (sq_nonneg M)
        rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this; exact this
      have : M * a n ≤ s n := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith)
      exact this.trans (Int.le_ceil _)
  · set cc : ℝ := 2 ^ (M + 1) + 1
    have hc : (1 : ℝ) ≤ cc := by have : (0 : ℝ) ≤ 2 ^ (M + 1) := by positivity
                                 linarith
    filter_upwards [ha (1 / cc ^ 4) (by positivity), ha1, hp1, hs1] with n h h1 hp hs
    have hca : cc ^ 4 * a n ≤ p n := by
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ cc ^ 4)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this; exact this
    -- `c² s ≤ p`
    have h2 : cc ^ 2 * s n ≤ p n := by
      have : s n ≤ p n / cc ^ 2 := (Real.sqrt_le_left (by positivity)).2 (by
        rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith)
      rwa [le_div_iff₀ (by positivity), mul_comm] at this
    have h3 : cc * s n ≤ Real.sqrt (s n * p n) :=
      (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith)
    apply Int.le_floor.2
    push_cast
    have hceil : (⌈s n⌉ : ℝ) ≤ 2 * s n := by
      have := Int.ceil_lt_add_one (s n); linarith
    have h2M : (2 : ℝ) ^ M * 2 ≤ cc := by simp only [cc, pow_succ]; linarith
    have : (⌈s n⌉ : ℝ) * 2 ^ M ≤ cc * s n := by
      have h0 : (0 : ℝ) ≤ 2 ^ M := by positivity
      nlinarith
    linarith
  · filter_upwards [ha (ε ^ 4) (by positivity), ha1, hp1, hs1] with n h h1 hp hs
    have h2 : s n ≤ ε ^ 2 * p n := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    have h3 : Real.sqrt (s n * p n) ≤ ε * p n := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    exact (Int.floor_le _).trans h3

-- ===== ClassProfile =====

open Finset Filter Topology Blocks

theorem cls_nonneg {Y : Finset ℤ} {g r : ℤ} (hg : 0 < g) (hr0 : 0 ≤ r) (hrg : r < g) (hY : ∀ y ∈ Y, 0 ≤ y) :
    ∀ k ∈ cls Y g r, 0 ≤ k := by
  intro k hk
  have := hY _ ((mem_cls hg.ne').1 hk)
  by_contra h; push_neg at h
  have : g * k ≤ -g := by nlinarith
  omega

theorem cls_profile {Y : ℕ → Finset ℤ} {p : ℕ → ℕ} (hPY : Profile Y p) {g r : ℤ} (hg : 0 < g) (hr0 : 0 ≤ r)
    (hrg : r < g) : Profile (fun n => cls (Y n) g r) p := by
  refine ⟨?_, hPY.big⟩
  filter_upwards [hPY.sub] with n hs k hk
  have h0 := cls_nonneg hg hr0 hrg (fun y hy => (hs y hy).1) k hk
  have := hs _ ((mem_cls hg.ne').1 hk)
  refine ⟨h0, ?_⟩
  have : k ≤ g * k := by nlinarith
  omega

theorem tendsto_inv_p {Y : ℕ → Finset ℤ} {p : ℕ → ℕ} (hPY : Profile Y p) (a : ℝ) :
    Tendsto (fun n => a / p n) Uf (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [inv_small hPY (show 0 < ε / (|a| + 1) by positivity)] with n hn
  have hp : (0 : ℝ) < p n := by
    by_contra h; push_neg at h
    have : ε / (|a| + 1) * p n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have h1 : |a| + 1 ≤ (|a| + 1) * (ε / (|a| + 1) * p n) := by nlinarith [abs_nonneg a]
  have h2 : (|a| + 1) * (ε / (|a| + 1) * p n) = ε * p n := by field_simp
  linarith

end BridgePlan.HalfA
