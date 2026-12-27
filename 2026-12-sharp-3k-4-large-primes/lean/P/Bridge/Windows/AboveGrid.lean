import P.Bridge.Windows.AboveGridBasic

/-!
# Above four: the configuration of a multiplier (w5 (D1)–(D3))

For a multiplier `m` (nonzero along the ultrafilter) the primitives
`Φ Y x = lim_Uf cnt m n (Y n) (α x) / (α p_n)` of `A = X₁`, `B = X₂`, `S = A + B` and the Hausdorff
limits `Hs Y` of the positions `(ph a + j)/α` form a `Cfg` (`gridCfg`), with circumference
`L = 1/α > 4`. Inputs: a `GoodLimit` (sizes, `α`), `α < 1/4`, `PairDiam F` (for (D3)), and the
extremality of the failures (saturation, for the mass `3` of `S`).
-/

open Finset Filter Topology Set
open scoped Pointwise

namespace BridgePlan.Above

open LowDensity Windows

variable {F : FailSeq} (hG : GoodLimit F) (m : (n : ℕ) → ZMod (F.p n))

lemma div_le_add_inv {N c d : ℝ} (hd : 0 < d) (h : N ≤ c * d + 1) : N / d ≤ c + 1 / d := by
  rw [div_le_iff₀ hd, add_mul, one_div_mul_cancel hd.ne']; exact h

lemma alpha_pos : 0 < hG.α := by linarith [hG.α_range.1]

/-- Limit primitive of a sequence of sets. -/
noncomputable def Φ (Y : (n : ℕ) → Finset (ZMod (F.p n))) (x : ℝ) : ℝ :=
  ulim fun n => (cnt m n (Y n) (hG.α * x) : ℝ) / (hG.α * F.p n)

/-- Hausdorff limit of the positions `(ph a + j)/α`. -/
def Hs (Y : (n : ℕ) → Finset (ZMod (F.p n))) : Set ℝ :=
  {x | ∀ ε > 0, ∀ᶠ n in Uf, ∃ a ∈ Y n, ∃ j : ℤ, |(ph m n a + j) / hG.α - x| < ε}

variable (Y : (n : ℕ) → Finset (ZMod (F.p n)))

theorem tendsto_Φ (x : ℝ) :
    Tendsto (fun n => (cnt m n (Y n) (hG.α * x) : ℝ) / (hG.α * F.p n)) Uf (𝓝 (Φ hG m Y x)) := by
  have ha := alpha_pos hG
  apply tendsto_ulim ((|hG.α * x| + 2) / hG.α)
  filter_upwards with n
  have hp := p_pos' (F := F) n
  rw [abs_div, abs_of_pos (by positivity : 0 < hG.α * F.p n), div_le_div_iff₀ (by positivity) ha]
  have := cnt_abs_le m n (Y n) (hG.α * x)
  nlinarith

theorem Φ_mono : Monotone (Φ hG m Y) := by
  intro x y h
  have ha := alpha_pos hG
  apply le_of_tendsto_of_tendsto (tendsto_Φ hG m Y x) (tendsto_Φ hG m Y y)
  filter_upwards with n
  have hp := p_pos' (F := F) n
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast cnt_mono m n (Y n) (mul_le_mul_of_nonneg_left h ha.le)

theorem Φ_lip (hm : ∀ᶠ n in Uf, m n ≠ 0) (x y : ℝ) (h : x ≤ y) :
    Φ hG m Y y - Φ hG m Y x ≤ y - x := by
  have ha := alpha_pos hG
  have h1 := (tendsto_Φ hG m Y y).sub (tendsto_Φ hG m Y x)
  have h2 : Tendsto (fun n => (y - x) + 1 / (hG.α * F.p n)) Uf (𝓝 ((y - x) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_p.const_mul_atTop ha))
  rw [add_zero] at h2
  apply le_of_tendsto_of_tendsto h1 h2
  filter_upwards [hm] with n hmn
  haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
  have hp := p_pos' (F := F) n
  rw [← sub_div, div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
  have e := cnt_sub m n (Y n) (hG.α * x) (hG.α * y)
  have e2 := cnt_sub m n Finset.univ (hG.α * x) (hG.α * y)
  rw [cnt_univ m n hmn, cnt_univ m n hmn] at e2
  have hle : ∑ z ∈ Y n, cw m n z (hG.α * x) (hG.α * y) ≤ ∑ z : ZMod (F.p n), cw m n z (hG.α * x) (hG.α * y) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      cw_nonneg m n z (mul_le_mul_of_nonneg_left h ha.le)
  have hc1 := Int.ceil_lt_add_one (hG.α * y * F.p n)
  have hc2 := Int.le_ceil (hG.α * x * F.p n)
  have : ((cnt m n (Y n) (hG.α * y) - cnt m n (Y n) (hG.α * x) : ℤ) : ℝ) ≤
      ((⌈hG.α * y * F.p n⌉ - ⌈hG.α * x * F.p n⌉ : ℤ) : ℝ) := by exact_mod_cast (e.trans_le hle).trans_eq e2.symm
  push_cast at this
  nlinarith

theorem Φ_per (c : ℝ) (hc : Tendsto (fun n => ((Y n).card : ℝ) / F.p n) Uf (𝓝 (c * hG.α))) (x : ℝ) :
    Φ hG m Y (x + 1 / hG.α) = Φ hG m Y x + c := by
  have ha := alpha_pos hG
  have h1 := tendsto_Φ hG m Y (x + 1 / hG.α)
  have h2 : Tendsto (fun n => (cnt m n (Y n) (hG.α * x) : ℝ) / (hG.α * F.p n) +
      ((Y n).card : ℝ) / F.p n / hG.α) Uf (𝓝 (Φ hG m Y x + c * hG.α / hG.α)) :=
    (tendsto_Φ hG m Y x).add (hc.div_const _)
  rw [mul_div_cancel_right₀ _ ha.ne'] at h2
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  have hp := p_pos' (F := F) n
  rw [show hG.α * (x + 1 / hG.α) = hG.α * x + 1 by field_simp, cnt_add_one]
  push_cast; field_simp

lemma Φ_le_of_eventually {x y x' y' : ℝ} (Z : (n : ℕ) → Finset (ZMod (F.p n)))
    (h : ∀ᶠ n in Uf, cnt m n (Y n) (hG.α * y) - cnt m n (Y n) (hG.α * x) ≤
      cnt m n (Z n) (hG.α * y') - cnt m n (Z n) (hG.α * x')) :
    Φ hG m Y y - Φ hG m Y x ≤ Φ hG m Z y' - Φ hG m Z x' := by
  have ha := alpha_pos hG
  apply le_of_tendsto_of_tendsto ((tendsto_Φ hG m Y y).sub (tendsto_Φ hG m Y x))
    ((tendsto_Φ hG m Z y').sub (tendsto_Φ hG m Z x'))
  filter_upwards [h] with n hn
  have hp := p_pos' (F := F) n
  rw [← sub_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hn

theorem isClosed_Hs : IsClosed (Hs hG m Y) := by
  apply isClosed_of_closure_subset
  intro x hx ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by linarith)
  filter_upwards [hy (ε / 2) (by linarith)] with n ⟨a, ha, j, hj⟩
  refine ⟨a, ha, j, ?_⟩
  rw [Real.dist_eq] at hxy
  calc |(ph m n a + j) / hG.α - x| ≤ |(ph m n a + j) / hG.α - y| + |y - x| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by rw [abs_sub_comm y x]; linarith
    _ = ε := by ring

theorem Hs_per (x : ℝ) (j : ℤ) (hx : x ∈ Hs hG m Y) : x + j * (1 / hG.α) ∈ Hs hG m Y := by
  intro ε hε
  filter_upwards [hx ε hε] with n ⟨a, ha, j', hj'⟩
  refine ⟨a, ha, j' + j, ?_⟩
  have ha' := alpha_pos hG
  rw [show (ph m n a + ((j' + j : ℤ) : ℝ)) / hG.α - (x + j * (1 / hG.α)) =
    (ph m n a + j') / hG.α - x by push_cast; field_simp; ring]
  exact hj'

theorem supp_Hs (x : ℝ) (hx : InSupp (Φ hG m Y) x) : x ∈ Hs hG m Y := by
  by_contra hn
  simp only [Hs, mem_setOf_eq, not_forall] at hn
  obtain ⟨ε, hε, hne⟩ := hn
  have ha := alpha_pos hG
  have hev : ∀ᶠ n in Uf, ¬ ∃ a ∈ Y n, ∃ j : ℤ, |(ph m n a + j) / hG.α - x| < ε :=
    (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 hne
  have := hx (ε / 2) (by linarith)
  apply this.ne'
  have h := Φ_le_of_eventually hG m Y (x := x - ε / 2) (y := x + ε / 2) (x' := 0) (y' := 0) Y (by
    filter_upwards [hev] with n hn
    rw [cnt_eq_of_none m n (Y n) (t₁ := hG.α * (x - ε / 2)) (t₂ := hG.α * (x + ε / 2))
      (by nlinarith) ?_]
    · simp
    · intro a ha' j ⟨h1, h2⟩
      apply hn ⟨a, ha', j, ?_⟩
      rw [abs_lt]; constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ ha]; nlinarith
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ ha]; nlinarith)
  simp only [sub_self] at h
  linarith [Φ_mono hG m Y (show x - ε / 2 ≤ x + ε / 2 by linarith)]

/-- (D1) domination, for `X + Y ⊆ Z`. -/
theorem Φ_dom (X Z : (n : ℕ) → Finset (ZMod (F.p n))) (hXYZ : ∀ n, ∀ a ∈ X n, ∀ b ∈ Y n, a + b ∈ Z n)
    (hm : ∀ᶠ n in Uf, m n ≠ 0) (x : ℝ) (hx : x ∈ Hs hG m X) (u v : ℝ) (huv : u ≤ v) :
    Φ hG m Y (v - x) - Φ hG m Y (u - x) ≤ Φ hG m Z v - Φ hG m Z u := by
  have ha := alpha_pos hG
  rcases huv.lt_or_eq with huv | rfl
  swap; · simp
  apply le_of_forall_pos_lt_add
  intro δ hδ
  set η := min (δ / 4) ((v - u) / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ δ / 4 := min_le_left _ _
  have hη2 : η ≤ (v - u) / 4 := min_le_right _ _
  have key := Φ_le_of_eventually hG m Y (x := u - x + η) (y := v - x - η) (x' := u) (y' := v) Z (by
    filter_upwards [hx (η) hη0] with n ⟨a, ha', j, hj⟩
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ ha, div_lt_iff₀ ha] at hj
    apply cnt_dom m n (Y n) (Z n) a (fun b hb => hXYZ n a ha' b hb) (by nlinarith) j
    · nlinarith
    · nlinarith)
  have l1 := Φ_lip hG m Y hm (v - x - η) (v - x) (by linarith)
  have l2 := Φ_lip hG m Y hm (u - x) (u - x + η) (by linarith)
  linarith

/-- An element outside `Y` with a lift in the window, from a smaller count. -/
lemma exists_of_cnt_lt (n : ℕ) (Y Z : Finset (ZMod (F.p n))) (hYZ : Y ⊆ Z) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) (h : cnt m n Y t₂ - cnt m n Y t₁ < cnt m n Z t₂ - cnt m n Z t₁) :
    ∃ z ∈ Z, z ∉ Y ∧ ∃ j : ℤ, t₁ ≤ ph m n z + j ∧ ph m n z + j < t₂ := by
  rw [cnt_sub, cnt_sub, ← sum_sdiff hYZ] at h
  have h0 : ∑ z ∈ Z \ Y, (0 : ℤ) < ∑ z ∈ Z \ Y, cw m n z t₁ t₂ := by rw [sum_const_zero]; linarith
  obtain ⟨z, hz, hpos⟩ := Finset.exists_lt_of_sum_lt h0
  rw [Finset.mem_sdiff] at hz
  refine ⟨z, hz.1, hz.2, ⌈t₁ - ph m n z⌉, by linarith [Int.le_ceil (t₁ - ph m n z)], ?_⟩
  rw [cw] at hpos
  have := Int.lt_ceil.1 (show ⌈t₁ - ph m n z⌉ < ⌈t₂ - ph m n z⌉ by omega)
  linarith

/-- (D2) holes. -/
theorem Φ_hole (X Y' : (n : ℕ) → Finset (ZMod (F.p n))) (hm : ∀ᶠ n in Uf, m n ≠ 0) (q : ℝ)
    (hq : ∀ ε > 0, Φ hG m (fun n => X n + Y' n) (q + ε) - Φ hG m (fun n => X n + Y' n) (q - ε) < 2 * ε)
    (u v : ℝ) (huv : u ≤ v) :
    (Φ hG m X v - Φ hG m X u) + (Φ hG m Y' (q - u) - Φ hG m Y' (q - v)) ≤ v - u := by
  have ha := alpha_pos hG
  apply le_of_forall_pos_lt_add
  intro δ hδ
  set η := δ / 4 with hη
  have hη0 : 0 < η := by positivity
  set W := fun n => X n + Y' n
  -- eventually a missing sum near `q`
  have hmiss : ∀ᶠ n in Uf, ∃ z, z ∉ X n + Y' n ∧ ∃ j : ℤ, hG.α * (q - η) ≤ ph m n z + j ∧
      ph m n z + j < hG.α * (q + η) := by
    have hlim := (tendsto_Φ hG m W (q + η)).sub (tendsto_Φ hG m W (q - η))
    have hg : Tendsto (fun n => ((⌈hG.α * (q + η) * F.p n⌉ - ⌈hG.α * (q - η) * F.p n⌉ : ℤ) : ℝ) /
        (hG.α * F.p n)) Uf (𝓝 (2 * η)) := by
      -- squeeze between `2η - 1/(αp)` and `2η + 1/(αp)`
      have hinv : Tendsto (fun n => 1 / (hG.α * F.p n)) Uf (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_p.const_mul_atTop ha)
      have lo : Tendsto (fun n => 2 * η - 1 / (hG.α * F.p n)) Uf (𝓝 (2 * η)) := by
        simpa using (tendsto_const_nhds (x := 2 * η)).sub hinv
      have hi : Tendsto (fun n => 2 * η + 1 / (hG.α * F.p n)) Uf (𝓝 (2 * η)) := by
        simpa using (tendsto_const_nhds (x := 2 * η)).add hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi (fun n => ?_) (fun n => ?_)
      · have hp := p_pos' (F := F) n
        have c1 := Int.le_ceil (hG.α * (q + η) * F.p n)
        have c2 := Int.ceil_lt_add_one (hG.α * (q - η) * F.p n)
        show 2 * η - 1 / (hG.α * F.p n) ≤ _
        rw [le_div_iff₀ (by positivity), sub_mul, one_div_mul_cancel (by positivity)]
        push_cast; nlinarith
      · have hp := p_pos' (F := F) n
        have c1 := Int.ceil_lt_add_one (hG.α * (q + η) * F.p n)
        have c2 := Int.le_ceil (hG.α * (q - η) * F.p n)
        show _ ≤ 2 * η + 1 / (hG.α * F.p n)
        rw [div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
        push_cast; nlinarith
    have hlt := hq η hη0
    have ev := (hlim.sub hg).eventually (gt_mem_nhds (show
      Φ hG m W (q + η) - Φ hG m W (q - η) - 2 * η < 0 by linarith))
    filter_upwards [ev, hm] with n hn hmn
    haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
    have hp := p_pos' (F := F) n
    have hlt' : cnt m n (W n) (hG.α * (q + η)) - cnt m n (W n) (hG.α * (q - η)) <
        cnt m n Finset.univ (hG.α * (q + η)) - cnt m n Finset.univ (hG.α * (q - η)) := by
      rw [cnt_univ m n hmn, cnt_univ m n hmn]
      have : ((cnt m n (W n) (hG.α * (q + η)) - cnt m n (W n) (hG.α * (q - η)) : ℤ) : ℝ) <
          ((⌈hG.α * (q + η) * F.p n⌉ - ⌈hG.α * (q - η) * F.p n⌉ : ℤ) : ℝ) := by
        have h' : (cnt m n (W n) (hG.α * (q + η)) : ℝ) / (hG.α * F.p n) -
            (cnt m n (W n) (hG.α * (q - η)) : ℝ) / (hG.α * F.p n) -
            ((⌈hG.α * (q + η) * F.p n⌉ - ⌈hG.α * (q - η) * F.p n⌉ : ℤ) : ℝ) / (hG.α * F.p n) < 0 := hn
        rw [← sub_div, ← sub_div, div_neg_iff] at h'
        rcases h' with ⟨-, h'⟩ | ⟨h', -⟩
        · exact absurd h' (not_lt.2 (by positivity))
        · push_cast at h' ⊢; linarith
      exact_mod_cast this
    obtain ⟨z, -, hz, j, hj1, hj2⟩ := exists_of_cnt_lt m n (W n) Finset.univ (subset_univ _)
      (by nlinarith) hlt'
    exact ⟨z, hz, j, hj1, hj2⟩
  have key : Φ hG m X v - Φ hG m X u + (Φ hG m Y' (q - u - η) - Φ hG m Y' (q - v + η)) ≤ v - u := by
    have hinv : Tendsto (fun n => 1 / (hG.α * F.p n)) Uf (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_p.const_mul_atTop ha)
    apply le_of_tendsto_of_tendsto (((tendsto_Φ hG m X v).sub (tendsto_Φ hG m X u)).add
      ((tendsto_Φ hG m Y' (q - u - η)).sub (tendsto_Φ hG m Y' (q - v + η))))
      (by have := (tendsto_const_nhds (x := v - u)).add hinv; rwa [add_zero] at this)
    filter_upwards [hmiss, hm] with n ⟨z, hz, j, hj1, hj2⟩ hmn
    have hp := p_pos' (F := F) n
    have h := cnt_hole m n hmn (X n) (Y' n) z hz (t₁ := hG.α * u) (t₂ := hG.α * v)
      (s₁ := hG.α * (q - v + η)) (s₂ := hG.α * (q - u - η)) (by nlinarith) j (by nlinarith)
      (by nlinarith)
    have hc1 := Int.ceil_lt_add_one (hG.α * v * F.p n)
    have hc2 := Int.le_ceil (hG.α * u * F.p n)
    have h' : ((cnt m n (X n) (hG.α * v) - cnt m n (X n) (hG.α * u) +
        (cnt m n (Y' n) (hG.α * (q - u - η)) - cnt m n (Y' n) (hG.α * (q - v + η))) : ℤ) : ℝ) ≤
        ((⌈hG.α * v * F.p n⌉ - ⌈hG.α * u * F.p n⌉ : ℤ) : ℝ) := by
      rw [show hG.α * v * F.p n = hG.α * v * F.p n by rfl]; exact_mod_cast h
    push_cast at h'
    rw [← sub_div, ← sub_div, ← add_div]
    apply div_le_add_inv (by positivity)
    nlinarith
  have l1 := Φ_lip hG m Y' hm (q - u - η) (q - u) (by linarith)
  have l2 := Φ_lip hG m Y' hm (q - v) (q - v + η) (by linarith)
  linarith

end BridgePlan.Above
