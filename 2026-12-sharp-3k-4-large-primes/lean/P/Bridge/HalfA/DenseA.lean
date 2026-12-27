import P.Bridge.HalfA.SparseFinish
import P.Bridge.HalfA.Addition

-- ===== DenseShift =====

/-!
# The dense case: residues full near zero (LIMITFORMS l.55–57; TIPS "Otherwise the residues full near
zero form a nonempty subgroup")

Common class functions `cf r = dens (cls V_0 g (r mod g))`. A realized shift `u ≡ ρ` (`u ∈ V_i`,
`0 ≤ u = o(p)`) moves full pieces of `cf r` to `cf (r + ρ)` (`transfer_common`); a class that is the
identity near zero stays so under such shifts (`shift_full_zero`); a class full near zero has realized
`o(p)` points of its residue on every side (`small_points`).
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

/-- A monotone function, `≤ id`, `0` at `0`, full on every `[δ, t − δ]` is the identity at `t`. -/
theorem eq_of_inner_full (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (h0 : f 0 = 0) (hle : f t ≤ t)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ t → f x ≤ f y)
    (hin : ∀ δ, 0 < δ → δ ≤ t / 4 → f (t - δ) - f δ = t - 2 * δ) : f t = t := by
  refine le_antisymm hle (le_of_forall_pos_le_add fun ε hε => ?_)
  set δ := min (t / 4) (ε / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ t / 4 := min_le_left _ _
  have hδ2 : δ ≤ ε / 2 := min_le_right _ _
  have h1 := hin δ hδ hδ1
  have h2 := hmono 0 δ le_rfl hδ.le (by linarith)
  have h3 := hmono (t - δ) t (by linarith) (by linarith) le_rfl
  rw [h0] at h2
  linarith

/-- **Transfer by a realized small shift**, for the common class functions. -/
theorem transfer_common (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hS : HalfSetting F c) {g : ℤ} (hg1 : 1 ≤ g) (i : Fin 3) (u : ℕ → ℤ)
    (hu : ∀ᶠ n in Uf, u n ∈ (c n).V i ∧ 0 ≤ u n) (hus : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (u n : ℝ) ≤ ε * F.p n)
    {ρ : ℤ} (hρ : ∀ᶠ n in Uf, g ∣ u n - ρ) :
    ∀ (r : ℤ) (s t δ : ℝ), 0 ≤ s → 0 < δ → s + 2 * δ ≤ t → t + δ < 1 / 2 / g →
      dens (fun n => cls ((c n).V 0) g (r % g)) F.p t - dens (fun n => cls ((c n).V 0) g (r % g)) F.p s = t - s →
      dens (fun n => cls ((c n).V 0) g ((r + ρ) % g)) F.p (t - δ) -
        dens (fun n => cls ((c n).V 0) g ((r + ρ) % g)) F.p (s + δ) = (t - δ) - (s + δ) := by
  intro r s t δ hs hδ hst htκ hfull
  have hg0 : 0 < g := by omega
  have hiY : i ≠ i + 1 := by fin_cases i <;> decide
  have hiZ : i ≠ i + 2 := by fin_cases i <;> decide
  have hYZ : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hT := shift_transfer (V_profile F c (i + 1)) (V_profile F c (i + 2)) (fun n => (c n).q') u
    (q'_tendsto F c hS) (pair_avoid F c hYZ) (hi_avoid_seq F c hiY hiZ hYZ u (hu.mono fun n h => h.1))
    (hu.mono fun n h => h.2) hus (pair_slack hdp F c hS hYZ) hg0 hρ r s t δ hs hδ hst htκ
  have ht0 : 0 ≤ t := by linarith
  have htκ' : t ≤ 1 / 2 / g := by linarith
  rw [side_to_zero hdp F c hS hg1 (i + 1) r ht0 htκ', side_to_zero hdp F c hS hg1 (i + 1) r hs (by linarith)]
    at hT
  have hT' := hT hfull
  rw [side_to_zero hdp F c hS hg1 (i + 1) (r + ρ) (by linarith) (by linarith),
    side_to_zero hdp F c hS hg1 (i + 1) (r + ρ) (by linarith) (by linarith)] at hT'
  exact hT'

/-- **A shift keeps a class full near zero.** -/
theorem shift_full_zero (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hS : HalfSetting F c) {g : ℤ} (hg1 : 1 ≤ g) (i : Fin 3) (u : ℕ → ℤ)
    (hu : ∀ᶠ n in Uf, u n ∈ (c n).V i ∧ 0 ≤ u n) (hus : ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (u n : ℝ) ≤ ε * F.p n)
    {ρ : ℤ} (hρ : ∀ᶠ n in Uf, g ∣ u n - ρ) (r : ℤ) {η : ℝ} (hη : 0 < η) (hηκ : η < 1 / 2 / g)
    (hr : ∀ t, 0 ≤ t → t ≤ η → dens (fun n => cls ((c n).V 0) g (r % g)) F.p t = t) :
    ∀ t, 0 ≤ t → t ≤ η → dens (fun n => cls ((c n).V 0) g ((r + ρ) % g)) F.p t = t := by
  have hg0 : 0 < g := by omega
  have hP := cls_profile (V_profile F c 0) hg0 (Int.emod_nonneg (r + ρ) hg0.ne') (Int.emod_lt_of_pos (r + ρ) hg0)
  intro t ht0 htη
  rcases ht0.lt_or_eq with ht | ht
  · refine eq_of_inner_full _ ht (dens_zero hP) ?_ (fun x y hx hxy _ => dens_mono hP hx hxy) fun δ hδ hδt => ?_
    · have := dens_lip hP le_rfl ht.le; rw [dens_zero hP] at this; linarith
    · -- shrink `δ` further so that `t + δ' < κ`
      have hfull : dens (fun n => cls ((c n).V 0) g (r % g)) F.p t -
          dens (fun n => cls ((c n).V 0) g (r % g)) F.p 0 = t - 0 := by
        rw [hr t ht.le htη, hr 0 le_rfl hη.le]
      set δ' := min δ ((1 / 2 / g - η) / 2)
      have hδ' : 0 < δ' := lt_min hδ (by linarith)
      have hδ'1 : δ' ≤ δ := min_le_left _ _
      have hδ'2 : δ' ≤ (1 / 2 / g - η) / 2 := min_le_right _ _
      have h1 := transfer_common hdp F c hS hg1 i u hu hus hρ r 0 t δ' le_rfl hδ' (by linarith) (by linarith) hfull
      simp only [zero_add] at h1
      -- `[δ, t − δ] ⊆ [δ', t − δ']`, and the increment there is full by Lipschitz bounds
      have a1 := dens_lip hP hδ'.le (show δ' ≤ δ by linarith)
      have a2 := dens_lip hP (show 0 ≤ t - δ by linarith) (show t - δ ≤ t - δ' by linarith)
      have a3 := dens_lip hP (show 0 ≤ δ by linarith) (show δ ≤ t - δ by linarith)
      linarith
  · subst ht; exact dens_zero hP

/-- **Realized small points of a class full near zero.** -/
theorem small_points (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hS : HalfSetting F c) {g : ℤ} (hg1 : 1 ≤ g) (i : Fin 3) {r : ℤ} (hr0 : 0 ≤ r) (hrg : r < g)
    {η : ℝ} (hη : 0 < η) (hηκ : η ≤ 1 / 2 / g)
    (hr : ∀ t, 0 ≤ t → t ≤ η → dens (fun n => cls ((c n).V 0) g (r % g)) F.p t = t) :
    ∃ u : ℕ → ℤ, (∀ᶠ n in Uf, u n ∈ (c n).V i ∧ 0 ≤ u n) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (u n : ℝ) ≤ ε * F.p n) ∧ ∀ᶠ n in Uf, g ∣ u n - r := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have hrr : r % g = r := Int.emod_eq_of_lt hr0 hrg
  have hP := cls_profile (V_profile F c i) hg0 hr0 hrg
  set Pr : ℝ → ℕ → Prop := fun δ n => ∃ k ∈ cls ((c n).V i) g r, (k : ℝ) ≤ δ * F.p n
  have hmono : ∀ δ δ' n, δ ≤ δ' → Pr δ n → Pr δ' n := fun δ δ' n h ⟨k, hk, hkδ⟩ =>
    ⟨k, hk, hkδ.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩
  have hPr : ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, Pr δ n := by
    intro δ hδ
    set δ' := min δ η
    have hδ' : 0 < δ' := lt_min hδ hη
    have hd : dens (fun n => cls ((c n).V i) g r) F.p δ' = δ' := by
      have := side_to_zero hdp F c hS hg1 i r hδ'.le ((min_le_right _ _).trans hηκ)
      rw [hrr] at this; rw [this]
      have h2 := hr δ' hδ'.le (min_le_right _ _); rw [hrr] at h2; exact h2
    have hlim := dens_tendsto hP hδ'.le
    rw [hd] at hlim
    filter_upwards [(tendsto_order.1 hlim).1 (δ' / 2) (by linarith)] with n hn
    have hpos : 0 < cntR (cls ((c n).V i) g r) (δ' * F.p n) := by
      by_contra h0; push_neg at h0
      have : cntR (cls ((c n).V i) g r) (δ' * F.p n) = 0 := Nat.le_zero.1 h0
      unfold ratio at hn; rw [this] at hn; simp at hn; linarith
    unfold cntR at hpos
    obtain ⟨k, hk⟩ := card_pos.1 hpos
    simp only [mem_filter] at hk
    exact ⟨k, hk.1, hk.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))⟩
  obtain ⟨b, hb0, hb, hbP⟩ := uf_diagonal Pr hmono hPr
  have hex : ∀ n, ∃ k : ℤ, Pr (b n) n → k ∈ cls ((c n).V i) g r ∧ (k : ℝ) ≤ b n * F.p n := fun n => by
    by_cases h : Pr (b n) n
    · obtain ⟨k, hk1, hk2⟩ := h; exact ⟨k, fun _ => ⟨hk1, hk2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose k hk using hex
  refine ⟨fun n => r + g * k n, ?_, fun ε hε => ?_, Eventually.of_forall fun n => Dvd.intro (k n) (by ring)⟩
  · filter_upwards [hbP] with n hn
    have h1 := (hk n hn).1
    refine ⟨(mem_cls hg0.ne').1 h1, ?_⟩
    have := (cls_nonneg hg0 hr0 hrg (fun y hy => (LiftCfg.V_range hy).1) _ h1)
    nlinarith
  · have hg' : (g : ℝ) ≤ 10 * g := by linarith
    filter_upwards [hbP, hb (ε / (2 * g)) (by positivity), inv_small hP (show 0 < ε / (2 * g) by positivity)]
      with n hn hbn hinv
    have h2 := (hk n hn).2
    have hp0 : (0 : ℝ) ≤ F.p n := Nat.cast_nonneg _
    have hrg' : (r : ℝ) < g := by exact_mod_cast hrg
    have hkb : (k n : ℝ) ≤ ε / (2 * g) * F.p n := h2.trans (mul_le_mul_of_nonneg_right hbn hp0)
    push_cast
    have e1 : (g : ℝ) * (ε / (2 * g) * F.p n) = ε / 2 * F.p n := by field_simp
    have e2 : (g : ℝ) * 1 ≤ g * (ε / (2 * g) * F.p n) := mul_le_mul_of_nonneg_left hinv hgr.le
    have := mul_le_mul_of_nonneg_left hkb hgr.le
    nlinarith

-- ===== ClassAdd =====

/-- An empty window just below `Q_n` gives a zero profile increment in the limit. -/
theorem dens_zero_of_window {T : ℕ → Finset ℤ} {p : ℕ → ℕ} (hP : Profile T p) (Qn : ℕ → ℤ) {κ A B τ : ℝ}
    (hQ : Tendsto (fun n => (Qn n : ℝ) / p n) Uf (𝓝 κ)) (hτ : 0 < τ) (hAB : B + 2 * τ ≤ A - 2 * τ)
    (hA0 : 0 ≤ κ - (A - 2 * τ))
    (hemp : ∀ᶠ n in Uf, ∀ z ∈ T n, ¬ ((Qn n : ℝ) - (A - τ) * p n ≤ z ∧ (z : ℝ) ≤ Qn n - (B + τ) * p n)) :
    dens T p (κ - (B + 2 * τ)) - dens T p (κ - (A - 2 * τ)) = 0 := by
  have hlim := (dens_tendsto hP (by linarith : 0 ≤ κ - (B + 2 * τ))).sub (dens_tendsto hP hA0)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hemp, (Metric.tendsto_nhds.1 hQ) τ hτ, hP.big 1] with n hn hQn hp1
  have hp : (0 : ℝ) < p n := by exact_mod_cast hp1
  rw [ratio_sub n (by exact_mod_cast hp1) (by linarith)]
  rw [Real.dist_eq] at hQn
  have e : (Qn n : ℝ) / p n - κ = ((Qn n : ℝ) - κ * p n) / p n := by field_simp
  rw [e, abs_div, abs_of_pos hp, div_lt_iff₀ hp] at hQn
  replace hQn := abs_lt.1 hQn
  symm
  rw [div_eq_zero_iff]; left
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  intro z hz hzI
  apply hn z hz
  obtain ⟨h1, h2⟩ := hQn
  constructor <;> nlinarith [hzI.1, hzI.2]

/-- **Interval addition for the common class functions** (LIMITFORMS l.57; TIPS "Two open intervals
filled in the limit add inside `(0, 1)` to a filled interval in the sum residue"). -/
theorem class_add (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {g : ℤ} (hg1 : 1 ≤ g) (a b : ℤ) {s₁ u₁ s₂ u₂ τ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hτ : 0 < τ)
    (h1 : τ ≤ u₁ - s₁) (h2 : τ ≤ u₂ - s₂) (hκ : u₁ + u₂ ≤ 1 / 2 / g)
    (hne : s₁ + s₂ + 2 * τ ≤ u₁ + u₂ - 2 * τ)
    (ha : dens (fun n => cls ((c n).V 0) g (a % g)) F.p u₁ - dens (fun n => cls ((c n).V 0) g (a % g)) F.p s₁ = u₁ - s₁)
    (hb : dens (fun n => cls ((c n).V 0) g (b % g)) F.p u₂ - dens (fun n => cls ((c n).V 0) g (b % g)) F.p s₂ = u₂ - s₂) :
    dens (fun n => cls ((c n).V 0) g ((a + b) % g)) F.p (u₁ + u₂ - 2 * τ) -
      dens (fun n => cls ((c n).V 0) g ((a + b) % g)) F.p (s₁ + s₂ + 2 * τ) =
        (u₁ + u₂ - 2 * τ) - (s₁ + s₂ + 2 * τ) := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set a' := a % g
  set b' := b % g
  have ha0 : 0 ≤ a' := Int.emod_nonneg _ hg0.ne'
  have hag : a' < g := Int.emod_lt_of_pos _ hg0
  have hb0 : 0 ≤ b' := Int.emod_nonneg _ hg0.ne'
  have hbg : b' < g := Int.emod_lt_of_pos _ hg0
  obtain ⟨ρQ, -, -, hQ⟩ := uf_mod (fun n => (c n).q') hg1
  set c' := (ρQ - a' - b') % g
  have hc0 : 0 ≤ c' := Int.emod_nonneg _ hg0.ne'
  have hcg : c' < g := Int.emod_lt_of_pos _ hg0
  set r'' := (ρQ - c') % g
  have hr0 : 0 ≤ r'' := Int.emod_nonneg _ hg0.ne'
  have hrg : r'' < g := Int.emod_lt_of_pos _ hg0
  have hr'' : (a + b) % g = r'' := by
    have e1 := Int.emod_add_mul_ediv (ρQ - a' - b') g
    have e2 := Int.emod_add_mul_ediv (ρQ - c') g
    have e3 := Int.emod_add_mul_ediv a g
    have e4 := Int.emod_add_mul_ediv b g
    have hmod : (a + b) % g = r'' % g := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd
      ⟨(a / g) + (b / g) - (ρQ - a' - b') / g + (ρQ - c') / g, by simp only [r'', c', a', b'] at *; linarith⟩)
    rw [Int.emod_eq_of_lt hr0 hrg] at hmod
    exact hmod
  -- class sequences
  have hPa := cls_profile (V_profile F c 0) hg0 ha0 hag
  have hPb := cls_profile (V_profile F c 1) hg0 hb0 hbg
  have hPc := cls_profile (V_profile F c 2) hg0 hc0 hcg
  have hFa : FullOn (fun n => cls ((c n).V 0) g a') F.p s₁ u₁ := full_of_dens hPa hs₁ (by linarith) ha.ge
  have hb' : dens (fun n => cls ((c n).V 1) g b') F.p u₂ - dens (fun n => cls ((c n).V 1) g b') F.p s₂ = u₂ - s₂ := by
    have hu2 : u₂ ≤ 1 / 2 / g := by linarith
    have := side_to_zero hdp F c hS hg1 1 b (by linarith) hu2
    have := side_to_zero hdp F c hS hg1 1 b hs₂ (by linarith)
    simp only [b'] at *
    linarith
  have hFb : FullOn (fun n => cls ((c n).V 1) g b') F.p s₂ u₂ := full_of_dens hPb hs₂ (by linarith) hb'.ge
  set Qc : ℕ → ℤ := fun n => ((c n).q' - a' - b' - c') / g
  have hdiv : ∀ᶠ n in Uf, g ∣ (c n).q' - a' - b' - c' := by
    filter_upwards [hQ] with n hn
    obtain ⟨m, hm⟩ := hn
    have e1 := Int.emod_add_mul_ediv (ρQ - a' - b') g
    exact ⟨m + (ρQ - a' - b') / g, by simp only [c'] at *; linarith⟩
  have hav : ∀ᶠ n in Uf, ∀ x ∈ cls ((c n).V 0) g a', ∀ y ∈ cls ((c n).V 1) g b',
      ∀ z ∈ cls ((c n).V 2) g c', x + y + z ≠ Qc n := by
    filter_upwards [hdiv] with n hd x hx y hy z hz hxyz
    rw [mem_cls hg0.ne'] at hx hy hz
    have h := (c n).hi_avoid (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide)
      (q'_eq_perm (c n) (by decide) (by decide) (by decide)) hx hy hz
    obtain ⟨m, hm⟩ := hd
    apply h
    have : Qc n = m := by simp only [Qc]; rw [hm, Int.mul_ediv_cancel_left _ hg0.ne']
    rw [this] at hxyz
    linear_combination g * hxyz - hm
  have hemp := add_empty hPa Qc hav hτ h1 h2 hFa hFb
  -- `Qc / p → κ / g`
  have hQc : Tendsto (fun n => (Qc n : ℝ) / F.p n) Uf (𝓝 (1 / 2 / g)) := by
    have h := ((q'_tendsto F c hS).div_const (g : ℝ)).sub (tendsto_inv_p (V_profile F c 0) ((a' + b' + c') / g))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hdiv] with n hn
    obtain ⟨m, hm⟩ := hn
    have hq : (Qc n : ℝ) = (((c n).q' : ℝ) - a' - b' - c') / g := by
      simp only [Qc]; rw [hm, Int.mul_ediv_cancel_left _ hg0.ne']
      have : (((c n).q' : ℝ) - a' - b' - c') = g * m := by exact_mod_cast hm
      rw [this]; field_simp
    rw [hq]; ring
  have hZ := dens_zero_of_window hPc Qc hQc hτ (by linarith) (by linarith) hemp
  -- reflection of the class `r''` of side `0` against the class `c'` of side `2`
  have hdiv2 : ∀ᶠ n in Uf, g ∣ (c n).q' - r'' - c' := by
    filter_upwards [hQ] with n hn
    obtain ⟨m, hm⟩ := hn
    have e2 := Int.emod_add_mul_ediv (ρQ - c') g
    exact ⟨m + (ρQ - c') / g, by simp only [r''] at *; linarith⟩
  have hR := fun (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2 / (g : ℝ)) => class_reflect (V_profile F c 0) (V_profile F c 2)
    hg0 hr0 hrg hc0 hcg (fun n => (c n).q') (by norm_num : (0 : ℝ) < 1 / 2) (q'_tendsto F c hS)
    (pair_avoid F c (by decide)) (pair_slack hdp F c hS (by decide)) hdiv2 hx0 hx
  have r1 := hR (u₁ + u₂ - 2 * τ) (by linarith) (by linarith)
  have r2 := hR (s₁ + s₂ + 2 * τ) (by linarith) (by linarith)
  rw [hr'']
  linarith

-- ===== WholeFiber =====

/-- `eq_of_inner_full` with the inner condition only for small `δ`. -/
theorem eq_of_inner_full' (f : ℝ → ℝ) {t δ₀ : ℝ} (ht : 0 < t) (hδ₀ : 0 < δ₀) (h0 : f 0 = 0) (hle : f t ≤ t)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ t → f x ≤ f y)
    (hin : ∀ δ, 0 < δ → δ ≤ t / 4 → δ ≤ δ₀ → f (t - δ) - f δ = t - 2 * δ) : f t = t := by
  refine le_antisymm hle (le_of_forall_pos_le_add fun ε hε => ?_)
  set δ := min (min (t / 4) δ₀) (ε / 2)
  have hδ : 0 < δ := lt_min (lt_min (by linarith) hδ₀) (by linarith)
  have hδ1 : δ ≤ t / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ0 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ ε / 2 := min_le_right _ _
  have h1 := hin δ hδ hδ1 hδ0
  have h2 := hmono 0 δ le_rfl hδ.le (by linarith)
  have h3 := hmono (t - δ) t (by linarith) (by linarith) le_rfl
  rw [h0] at h2
  linarith

/-- **The zero fiber is full** (TIPS: "Their whole fibers are full up to null sets by repeated interval
addition"): the zero class, the identity near zero, is the identity on `[0, 1/(2g)]`. -/
theorem zero_class_full (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {g : ℤ} (hg1 : 1 ≤ g) {η : ℝ} (hη : 0 < η)
    (h0 : ∀ t, 0 ≤ t → t ≤ η → dens (fun n => cls ((c n).V 0) g (0 % g)) F.p t = t) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g → dens (fun n => cls ((c n).V 0) g (0 % g)) F.p t = t := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set f := dens (fun n => cls ((c n).V 0) g (0 % g)) F.p
  have hP := cls_profile (V_profile F c 0) hg0 (Int.emod_nonneg 0 hg0.ne') (Int.emod_lt_of_pos 0 hg0)
  have key : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g → t ≤ 2 ^ m * η → f t = t := by
    intro m
    induction m with
    | zero => intro t ht0 _ ht; exact h0 t ht0 (by simpa using ht)
    | succ m ih =>
      intro t ht0 htκ ht
      rcases le_or_gt t (2 ^ m * η) with hle | hgt
      · exact ih t ht0 htκ hle
      · have hpos : 0 < t := lt_of_le_of_lt (by positivity) hgt
        refine eq_of_inner_full f hpos (h0 0 le_rfl hη.le) ?_ (fun x y hx hxy _ => dens_mono hP hx hxy)
          fun δ hδ hδt => ?_
        · have := dens_lip hP le_rfl hpos.le
          change f t - f 0 ≤ t - 0 at this
          have := h0 0 le_rfl hη.le; linarith
        · have hhalf : t / 2 ≤ 2 ^ m * η := by rw [pow_succ] at ht; linarith
          have hf2 : f (t / 2) - f 0 = t / 2 - 0 := by
            rw [ih (t / 2) (by linarith) (by linarith) hhalf, h0 0 le_rfl hη.le]
          have h := class_add hdp F c hS hg1 0 0 (s₁ := 0) (u₁ := t / 2) (s₂ := 0) (u₂ := t / 2) (τ := δ / 2)
            le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hf2 hf2
          simp only [add_zero, zero_add] at h
          have e1 : t / 2 + t / 2 - 2 * (δ / 2) = t - δ := by ring
          have e2 : 2 * (δ / 2) = δ := by ring
          rw [e1, e2] at h
          linarith
  intro t ht0 htκ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (t / η) (by norm_num : (1 : ℝ) < 2)
  exact key m t ht0 htκ (by rw [div_lt_iff₀ hη] at hm; linarith)

/-- **Every class full near zero is full on the whole fiber.** -/
theorem class_full_of_zero (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hS : HalfSetting F c) {g : ℤ} (hg1 : 1 ≤ g)
    (hz : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g → dens (fun n => cls ((c n).V 0) g (0 % g)) F.p t = t)
    (a : ℤ) {η : ℝ} (hη : 0 < η)
    (ha : ∀ t, 0 ≤ t → t ≤ η → dens (fun n => cls ((c n).V 0) g (a % g)) F.p t = t) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g → dens (fun n => cls ((c n).V 0) g (a % g)) F.p t = t := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set f := dens (fun n => cls ((c n).V 0) g (a % g)) F.p
  have hP := cls_profile (V_profile F c 0) hg0 (Int.emod_nonneg a hg0.ne') (Int.emod_lt_of_pos a hg0)
  have hf0 : f 0 = 0 := dens_zero hP
  intro t ht0 htκ
  rcases ht0.lt_or_eq with hpos | heq
  · refine eq_of_inner_full' f hpos (show 0 < min η (t / 2) from lt_min hη (by linarith)) hf0 ?_
      (fun x y hx hxy _ => dens_mono hP hx hxy) fun δ hδ hδt hδ0 => ?_
    · have := dens_lip hP le_rfl hpos.le
      change f t - f 0 ≤ t - 0 at this
      linarith
    · have hδη : δ ≤ η := hδ0.trans (min_le_left _ _)
      have hfa : f δ - f 0 = δ - 0 := by rw [ha δ hδ.le hδη, hf0]
      have hfz : dens (fun n => cls ((c n).V 0) g (0 % g)) F.p (t - δ) -
          dens (fun n => cls ((c n).V 0) g (0 % g)) F.p 0 = (t - δ) - 0 := by
        rw [hz (t - δ) (by linarith) (by linarith), hz 0 le_rfl (by positivity)]
      have h := class_add hdp F c hS hg1 a 0 (s₁ := 0) (u₁ := δ) (s₂ := 0) (u₂ := t - δ) (τ := δ / 4)
        le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hfa hfz
      simp only [add_zero, zero_add] at h
      have e1 : δ + (t - δ) - 2 * (δ / 4) = t - δ / 2 := by ring
      have e2 : 2 * (δ / 4) = δ / 2 := by ring
      rw [e1, e2] at h
      -- `[δ, t − δ] ⊆ [δ/2, t − δ/2]`
      have a1 := dens_lip hP (show 0 ≤ δ / 2 by linarith) (show δ / 2 ≤ δ by linarith)
      have a2 := dens_lip hP (show 0 ≤ t - δ by linarith) (show t - δ ≤ t - δ / 2 by linarith)
      have a3 := dens_lip hP (show 0 ≤ δ by linarith) (show δ ≤ t - δ by linarith)
      linarith
  · subst heq; exact hf0

end BridgePlan.HalfA


-- ===== DenseIndex =====

/-!
# The dense case: the index `h` and a divisible cut (LIMITFORMS l.57–59)

The residues full near zero form a subgroup `hℤ ⊇ gℤ`; `h ≥ 2` by the size (all classes full on
`[0, 1/(2g)]` would give `dens V (1/2) = 1/2 > 1/4`); residues of realized `o(p)` deficits are multiples
of `h`; for some `δ > 0` all deficits `≤ δ p` are eventually multiples of `h`.
-/

namespace BridgePlan.HalfA

open Finset Filter Topology Blocks

/-- **The index of the full residues** (LIMITFORMS l.57). -/
theorem dense_index (hdp : DiamPairStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hS : HalfSetting F c)
    {g : ℤ} (hg1 : 1 ≤ g) {r₀ : ℤ} {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀κ : η₀ < 1 / 2 / g)
    (hr₀ : ∀ t, 0 ≤ t → t ≤ η₀ → dens (fun n => cls ((c n).V 0) g (r₀ % g)) F.p t = t) :
    ∃ h : ℤ, 2 ≤ h ∧ h ∣ g ∧
      (∀ (i : Fin 3) (u : ℕ → ℤ), (∀ᶠ n in Uf, u n ∈ (c n).V i ∧ 0 ≤ u n) →
        (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (u n : ℝ) ≤ ε * F.p n) → ∀ ρ : ℤ, (∀ᶠ n in Uf, g ∣ u n - ρ) → h ∣ ρ) ∧
      ∀ r : ℤ, h ∣ r → ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 / g →
        dens (fun n => cls ((c n).V 0) g (r % g)) F.p t = t := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set κ : ℝ := 1 / 2 / g
  set cf : ℤ → ℝ → ℝ := fun r => dens (fun n => cls ((c n).V 0) g (r % g)) F.p
  set Hs : Set ℤ := {r | ∃ η > (0 : ℝ), η < κ ∧ ∀ t, 0 ≤ t → t ≤ η → cf r t = t}
  have hcfg : ∀ r m : ℤ, cf (r + m * g) = cf r := fun r m => by
    simp only [cf, Int.add_mul_emod_self_right]
  have hshift : ∀ r ∈ Hs, ∀ (i : Fin 3) (u : ℕ → ℤ), (∀ᶠ n in Uf, u n ∈ (c n).V i ∧ 0 ≤ u n) →
      (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (u n : ℝ) ≤ ε * F.p n) → ∀ ρ : ℤ, (∀ᶠ n in Uf, g ∣ u n - ρ) → r + ρ ∈ Hs := by
    rintro r ⟨η, hη, hηκ, hr⟩ i u hu hus ρ hρ
    exact ⟨η, hη, hηκ, shift_full_zero hdp F c hS hg1 i u hu hus hρ r hη hηκ hr⟩
  have hadd : ∀ r ∈ Hs, ∀ s ∈ Hs, r + s ∈ Hs := by
    rintro r hr s ⟨η, hη, hηκ, hs⟩
    have hs' : ∀ t, 0 ≤ t → t ≤ η → dens (fun n => cls ((c n).V 0) g ((s % g) % g)) F.p t = t := by
      intro t h0 h1; rw [Int.emod_emod_of_dvd _ (dvd_refl g)]; exact hs t h0 h1
    obtain ⟨u, hu, hus, hρ⟩ := small_points hdp F c hS hg1 0 (Int.emod_nonneg s hg0.ne')
      (Int.emod_lt_of_pos s hg0) hη hηκ.le hs'
    have h1 := hshift r hr 0 u hu hus (s % g) hρ
    obtain ⟨η', hη', hη'κ, h'⟩ := h1
    refine ⟨η', hη', hη'κ, fun t h0 h1 => ?_⟩
    have := h' t h0 h1
    have e : r + s = (r + s % g) + (s / g) * g := by
      have := Int.emod_add_mul_ediv s g; linarith
    rw [e, hcfg]; exact this
  have hper : ∀ r ∈ Hs, ∀ m : ℤ, r + m * g ∈ Hs := by
    rintro r ⟨η, hη, hηκ, hr⟩ m
    exact ⟨η, hη, hηκ, fun t h0 h1 => by rw [hcfg]; exact hr t h0 h1⟩
  have hr₀H : r₀ ∈ Hs := ⟨η₀, hη₀, hη₀κ, hr₀⟩
  have hmul : ∀ k : ℕ, ((k : ℤ) + 1) * r₀ ∈ Hs := by
    intro k
    induction k with
    | zero => simpa using hr₀H
    | succ k ih =>
      have := hadd _ ih _ hr₀H
      rwa [show ((k : ℤ) + 1) * r₀ + r₀ = (((k + 1 : ℕ) : ℤ) + 1) * r₀ by push_cast; ring] at this
  have h0H : (0 : ℤ) ∈ Hs := by
    have h1 := hmul (g - 1).toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ g - 1), show (g - 1 + 1) * r₀ = 0 + r₀ * g by ring] at h1
    obtain ⟨η, hη, hηκ, hr⟩ := h1
    exact ⟨η, hη, hηκ, fun t h0 h1 => by rw [← hcfg 0 r₀]; exact hr t h0 h1⟩
  -- the subgroup
  set H : AddSubgroup ℤ :=
    { carrier := Hs
      zero_mem' := h0H
      add_mem' := fun {a b} ha hb => hadd a ha b hb
      neg_mem' := fun {a} ha => by
        have hn : ∀ k : ℕ, (k : ℤ) * a ∈ Hs := by
          intro k
          induction k with
          | zero => simpa using h0H
          | succ k ih =>
            have := hadd _ ih _ ha
            rwa [show (k : ℤ) * a + a = ((k + 1 : ℕ) : ℤ) * a by push_cast; ring] at this
        have h1 := hper _ (hn (g - 1).toNat) (-a)
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ g - 1), show (g - 1) * a + -a * g = -a by ring] at h1
        exact h1 }
  obtain ⟨h₀, hh₀⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1 inferInstance
  have hmemH : ∀ r, r ∈ Hs ↔ h₀ ∣ r := by
    intro r
    change r ∈ H ↔ _
    rw [← hh₀, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk, smul_eq_mul, mul_comm]⟩
  have hgH : g ∈ Hs := by have := hper 0 h0H 1; simpa using this
  have hdvd : h₀ ∣ g := (hmemH g).1 hgH
  refine ⟨h₀.natAbs, ?_, Int.natAbs_dvd.2 hdvd, fun i u hu hus ρ hρ => ?_, fun r hr t ht0 htκ => ?_⟩
  · -- `h ≥ 2` by the size
    have hne : h₀ ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hdvd; omega
    by_contra hlt; push Not at hlt
    have h1 : h₀.natAbs = 1 := by have := Int.natAbs_pos.2 hne; omega
    have hall : ∀ r : ℤ, r ∈ Hs := fun r => (hmemH r).2 (by
      rcases Int.natAbs_eq_iff.1 h1 with h | h <;> rw [h] <;> simp)
    -- every class full on `[0, κ]`
    obtain ⟨η, hη, hηκ, h0f⟩ := h0H
    have hz := zero_class_full hdp F c hS hg1 hη h0f
    have hfull : ∀ r : ℤ, ∀ t : ℝ, 0 ≤ t → t ≤ κ → cf r t = t := by
      intro r
      obtain ⟨ηr, hηr, -, hr⟩ := hall r
      exact class_full_of_zero hdp F c hS hg1 hz r hηr hr
    have hgg : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg hg0.le
    have hggr : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by exact_mod_cast hgg
    have hrange : ∀ r ∈ range g.toNat, (r : ℤ) < g := fun r hr => by have := mem_range.1 hr; omega
    have htot := dens_total (V_profile F c 0) g.toNat (by omega)
      (fun r hr => by rw [hgg]; exact cls_profile (V_profile F c 0) hg0 (Nat.cast_nonneg r) (hrange r hr))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [hgg, hggr] at htot
    have hterm : ∀ r ∈ range g.toNat, dens (fun n => cls ((c n).V 0) g (r : ℤ)) F.p (1 / 2 / g) = 1 / 2 / g := by
      intro r hr
      have := hfull r (1 / 2 / g) (by positivity) le_rfl
      simp only [cf, Int.emod_eq_of_lt (Nat.cast_nonneg r) (hrange r hr)] at this
      exact this
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, hggr] at htot
    have h12 : (g : ℝ) * (1 / 2 / g) = 1 / 2 := by field_simp
    rw [h12] at htot
    have hm := dens_mono (V_profile F c 0) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    rw [htot, dens_V_one F c hS 0] at hm
    norm_num at hm
  · have := hshift 0 h0H i u hu hus ρ hρ
    rw [zero_add] at this
    exact Int.natAbs_dvd.2 ((hmemH ρ).1 this)
  · obtain ⟨η, hη, -, h0f⟩ := h0H
    have hz := zero_class_full hdp F c hS hg1 hη h0f
    obtain ⟨ηr, hηr, -, hrf⟩ := (hmemH r).2 (Int.natAbs_dvd.1 hr)
    exact class_full_of_zero hdp F c hS hg1 hz r hηr hrf t ht0 htκ

end BridgePlan.HalfA

