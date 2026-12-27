import P.Bridge.HalfA.Interface

-- ===== UfLimits =====

/-!
# Limits along `Uf` (LIMITFORMS l.43, "passing to limits on scale p")

`uf_lim`: an eventually bounded real sequence has a limit along the ultrafilter `Uf`. `dens T p t`: the
limit of `|T_n ∩ (−∞, t p_n]| / p_n` (sets `T_n ⊆ [0, p_n]`); monotone and `1`-Lipschitz in `t`, and a
zero increment means `o(p)` points in the open interval, a full increment `o(p)` holes.
-/

open Finset Filter Topology

namespace BridgePlan.HalfA

theorem uf_lim (f : ℕ → ℝ) (a b : ℝ) (h : ∀ᶠ n in Uf, f n ∈ Set.Icc a b) :
    ∃ L ∈ Set.Icc a b, Tendsto f Uf (𝓝 L) := by
  have hc : IsCompact (Set.Icc a b) := isCompact_Icc
  obtain ⟨L, hL, hle⟩ := hc.ultrafilter_le_nhds (Ultrafilter.map f (hyperfilter ℕ))
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact h)
  exact ⟨L, hL, by rw [Ultrafilter.coe_map] at hle; exact hle⟩

/-- Points of `T` at most `x`. -/
noncomputable def cntR (T : Finset ℤ) (x : ℝ) : ℕ := (T.filter (fun z : ℤ => (z : ℝ) ≤ x)).card

noncomputable def ratio (T : ℕ → Finset ℤ) (p : ℕ → ℕ) (t : ℝ) (n : ℕ) : ℝ := (cntR (T n) (t * p n) : ℝ) / p n

/-- Sequences of sets inside `[0, p_n]` with `p_n → ∞` along `Uf`. -/
structure Profile (T : ℕ → Finset ℤ) (p : ℕ → ℕ) : Prop where
  sub : ∀ᶠ n in Uf, ∀ z ∈ T n, 0 ≤ z ∧ z ≤ (p n : ℤ)
  big : ∀ M : ℕ, ∀ᶠ n in Uf, M ≤ p n

variable {T : ℕ → Finset ℤ} {p : ℕ → ℕ}

theorem cntR_le_Icc (S : Finset ℤ) (x y : ℝ) (hxy : x ≤ y) :
    (cntR S y : ℝ) - cntR S x = ((S.filter (fun z : ℤ => x < (z : ℝ) ∧ (z : ℝ) ≤ y)).card : ℝ) := by
  unfold cntR
  have : S.filter (fun z : ℤ => (z : ℝ) ≤ y) =
      S.filter (fun z : ℤ => (z : ℝ) ≤ x) ∪ S.filter (fun z : ℤ => x < (z : ℝ) ∧ (z : ℝ) ≤ y) := by
    ext z; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hz, h⟩; by_cases h' : (z : ℝ) ≤ x
      · exact Or.inl ⟨hz, h'⟩
      · exact Or.inr ⟨hz, by linarith, h⟩
    · rintro (⟨hz, h⟩ | ⟨hz, _, h⟩)
      · exact ⟨hz, by linarith⟩
      · exact ⟨hz, h⟩
  rw [this, card_union_of_disjoint]
  · push_cast; ring
  · rw [disjoint_left]; intro z h1 h2
    simp only [mem_filter] at h1 h2; linarith [h1.2, h2.2.1]

/-- Integer points in `(x, y]` number at most `y − x + 1`. -/
theorem card_Ioc_real (S : Finset ℤ) (x y : ℝ) (hxy : x ≤ y) :
    ((S.filter (fun z : ℤ => x < (z : ℝ) ∧ (z : ℝ) ≤ y)).card : ℝ) ≤ y - x + 1 := by
  have hsub : S.filter (fun z : ℤ => x < (z : ℝ) ∧ (z : ℝ) ≤ y) ⊆ Icc (⌊x⌋ + 1) ⌊y⌋ := by
    intro z hz
    simp only [mem_filter] at hz
    refine mem_Icc.2 ⟨?_, Int.le_floor.2 hz.2.2⟩
    have := Int.floor_lt.2 hz.2.1; omega
  have h := card_le_card hsub
  rw [Int.card_Icc] at h
  have h1 := Int.floor_le y; have h2 := Int.lt_floor_add_one x
  have : (((⌊y⌋ + 1 - (⌊x⌋ + 1)).toNat : ℕ) : ℝ) ≤ y - x + 1 := by
    rcases le_total 0 (⌊y⌋ + 1 - (⌊x⌋ + 1)) with h0 | h0
    · rw [show (((⌊y⌋ + 1 - (⌊x⌋ + 1)).toNat : ℕ) : ℝ) = ((⌊y⌋ + 1 - (⌊x⌋ + 1) : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]]
      push_cast; linarith
    · rw [Int.toNat_of_nonpos h0]; simp; linarith
  calc ((S.filter (fun z : ℤ => x < (z : ℝ) ∧ (z : ℝ) ≤ y)).card : ℝ)
      ≤ (((⌊y⌋ + 1 - (⌊x⌋ + 1)).toNat : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ _ := this

theorem cntR_neg (S : Finset ℤ) (hS : ∀ z ∈ S, 0 ≤ z) : cntR S (-1) = 0 := by
  unfold cntR
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z hz h
  have := hS z hz
  have : (0 : ℝ) ≤ z := by exact_mod_cast this
  linarith

theorem ratio_bound (hP : Profile T p) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᶠ n in Uf, ratio T p t n ∈ Set.Icc 0 (t + 1) := by
  filter_upwards [hP.big 2, hP.sub] with n hn hs
  have hp : (0 : ℝ) < p n := by
    have : (2 : ℝ) ≤ p n := by exact_mod_cast hn
    linarith
  have hp2 : (2 : ℝ) ≤ p n := by exact_mod_cast hn
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le, ?_⟩
  rw [ratio, div_le_iff₀ hp]
  have h1 := card_Ioc_real (T n) (-1) (t * p n) (by nlinarith)
  have h2 := cntR_le_Icc (T n) (-1) (t * p n) (by nlinarith)
  rw [cntR_neg (T n) (fun z hz => (hs z hz).1)] at h2
  push_cast at h2
  nlinarith

open Classical in
/-- The limit profile: `dens T p t = lim_Uf |T_n ∩ (−∞, t p_n]| / p_n`. -/
noncomputable def dens (T : ℕ → Finset ℤ) (p : ℕ → ℕ) (t : ℝ) : ℝ :=
  if h : ∃ L : ℝ, Tendsto (ratio T p t) Uf (𝓝 L) then h.choose else 0

theorem dens_tendsto (hP : Profile T p) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (ratio T p t) Uf (𝓝 (dens T p t)) := by
  obtain ⟨L, -, hL⟩ := uf_lim _ 0 (t + 1) (ratio_bound hP t ht)
  have h : ∃ L : ℝ, Tendsto (ratio T p t) Uf (𝓝 L) := ⟨L, hL⟩
  classical
  unfold dens
  simp only [h, dite_true]
  exact h.choose_spec

theorem inv_small (hP : Profile T p) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in Uf, (1 : ℝ) ≤ ε * p n := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  filter_upwards [hP.big M] with n hn
  have : (M : ℝ) ≤ p n := by exact_mod_cast hn
  have : 1 / ε < p n := by linarith
  rw [div_lt_iff₀ hε] at this; linarith

theorem ratio_sub (n : ℕ) (hp : 0 < p n) {t s : ℝ} (hts : t ≤ s) :
    ratio T p s n - ratio T p t n =
      (((T n).filter (fun z : ℤ => t * p n < (z : ℝ) ∧ (z : ℝ) ≤ s * p n)).card : ℝ) / p n := by
  have hp' : (0 : ℝ) < p n := by exact_mod_cast hp
  unfold ratio
  rw [← sub_div, cntR_le_Icc _ _ _ (mul_le_mul_of_nonneg_right hts hp'.le)]

theorem dens_mono (hP : Profile T p) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : dens T p t ≤ dens T p s := by
  refine le_of_tendsto_of_tendsto (dens_tendsto hP ht) (dens_tendsto hP (ht.trans hts)) ?_
  filter_upwards [hP.big 1] with n hn
  have h := ratio_sub (T := T) n hn hts
  have : 0 ≤ ratio T p s n - ratio T p t n := by rw [h]; positivity
  linarith

theorem dens_lip (hP : Profile T p) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    dens T p s - dens T p t ≤ s - t := by
  have hlim := (dens_tendsto hP (ht.trans hts)).sub (dens_tendsto hP ht)
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hb : ∀ᶠ n in Uf, ratio T p s n - ratio T p t n ≤ s - t + ε / 2 := by
    filter_upwards [hP.big 1, inv_small hP (half_pos hε)] with n hn hinv
    have hp' : (0 : ℝ) < p n := by exact_mod_cast hn
    rw [ratio_sub n hn hts, div_le_iff₀ hp']
    have := card_Ioc_real (T n) (t * p n) (s * p n) (mul_le_mul_of_nonneg_right hts hp'.le)
    nlinarith
  have := le_of_tendsto hlim hb
  linarith

/-- A zero increment: `o(p)` points in the open interval. -/
theorem empty_of_dens (hP : Profile T p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : dens T p b ≤ dens T p a) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf,
      (((T n).filter (fun x : ℤ => a * p n < (x : ℝ) ∧ (x : ℝ) < b * p n)).card : ℝ) ≤ ε * p n := by
  intro ε hε
  have hlim := (dens_tendsto hP (ha.trans hab)).sub (dens_tendsto hP ha)
  have hev : ∀ᶠ n in Uf, ratio T p b n - ratio T p a n < ε :=
    (tendsto_order.1 hlim).2 ε (by linarith)
  filter_upwards [hev, hP.big 1] with n h1 hn
  have hp' : (0 : ℝ) < p n := by exact_mod_cast hn
  rw [ratio_sub n hn hab, div_lt_iff₀ hp'] at h1
  have hsub : (T n).filter (fun x : ℤ => a * p n < (x : ℝ) ∧ (x : ℝ) < b * p n) ⊆
      (T n).filter (fun z : ℤ => a * p n < (z : ℝ) ∧ (z : ℝ) ≤ b * p n) := by
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, hx.2.2.le⟩
  have := card_le_card hsub
  have : (((T n).filter (fun x : ℤ => a * p n < (x : ℝ) ∧ (x : ℝ) < b * p n)).card : ℝ) ≤
      ((T n).filter (fun z : ℤ => a * p n < (z : ℝ) ∧ (z : ℝ) ≤ b * p n)).card := by exact_mod_cast this
  linarith

/-- A full increment: `o(p)` holes in the closed interval. -/
theorem full_of_dens (hP : Profile T p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : b - a ≤ dens T p b - dens T p a) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in Uf, (((Icc ⌈a * p n⌉ ⌊b * p n⌋) \ T n).card : ℝ) ≤ ε * p n := by
  intro ε hε
  have hlim := (dens_tendsto hP (ha.trans hab)).sub (dens_tendsto hP ha)
  have hev : ∀ᶠ n in Uf, b - a - ε / 2 < ratio T p b n - ratio T p a n :=
    (tendsto_order.1 hlim).1 _ (by linarith)
  filter_upwards [hev, hP.big 1, inv_small hP (half_pos hε)] with n h1 hn hinv
  have hp' : (0 : ℝ) < p n := by exact_mod_cast hn
  rw [ratio_sub n hn hab, lt_div_iff₀ hp'] at h1
  set I := Icc ⌈a * p n⌉ ⌊b * p n⌋
  have hsub : (T n).filter (fun z : ℤ => a * p n < (z : ℝ) ∧ (z : ℝ) ≤ b * p n) ⊆ I ∩ T n := by
    intro z hz
    simp only [mem_filter] at hz
    exact mem_inter.2 ⟨mem_Icc.2 ⟨Int.ceil_le.2 hz.2.1.le, Int.le_floor.2 hz.2.2⟩, hz.1⟩
  have hc1 := card_le_card hsub
  have hc2 := card_sdiff_add_card_inter I (T n)
  have hI : (I.card : ℝ) ≤ (b - a) * p n + 1 := by
    have h' := card_Ioc_real I (a * p n - 1) (b * p n) (by nlinarith)
    have : I.filter (fun z : ℤ => a * p n - 1 < (z : ℝ) ∧ (z : ℝ) ≤ b * p n) = I := by
      apply filter_true_of_mem
      intro z hz
      obtain ⟨h1, h2⟩ := mem_Icc.1 hz
      have := Int.le_ceil (a * p n); have := Int.ceil_lt_add_one (a * p n)
      have e1 : (⌈a * p n⌉ : ℝ) ≤ z := by exact_mod_cast h1
      have e2 : (z : ℝ) ≤ ⌊b * p n⌋ := by exact_mod_cast h2
      have := Int.floor_le (b * p n)
      constructor <;> linarith
    rw [this] at h'
    -- `I ⊆ [⌈ap⌉, ⌊bp⌋]` has at most `(b − a)p + 1` points
    have hsub2 : I ⊆ (Icc ⌈a * p n⌉ ⌊b * p n⌋) := le_rfl
    have h3 := Int.card_Icc ⌈a * p n⌉ ⌊b * p n⌋
    have := Int.le_ceil (a * p n); have := Int.floor_le (b * p n)
    rcases le_total 0 (⌊b * p n⌋ + 1 - ⌈a * p n⌉) with h0 | h0
    · have : (I.card : ℝ) = ((⌊b * p n⌋ + 1 - ⌈a * p n⌉ : ℤ) : ℝ) := by
        rw [show I.card = (⌊b * p n⌋ + 1 - ⌈a * p n⌉).toNat from h3, ← Int.cast_natCast,
          Int.toNat_of_nonneg h0]
      rw [this]; push_cast; linarith
    · have : I.card = 0 := by rw [show I.card = (⌊b * p n⌋ + 1 - ⌈a * p n⌉).toNat from h3]; omega
      rw [this]; push_cast; nlinarith
  have : ((I \ T n).card : ℝ) + (I ∩ T n).card = I.card := by exact_mod_cast hc2
  have : (((T n).filter (fun z : ℤ => a * p n < (z : ℝ) ∧ (z : ℝ) ≤ b * p n)).card : ℝ) ≤ (I ∩ T n).card := by
    exact_mod_cast hc1
  nlinarith

-- ===== LimitPoints =====

/-- `Uf`-limit points of a sequence of finite sets of reals. -/
def limPts (X : ℕ → Finset ℝ) : Set ℝ := {β | ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, ∃ x ∈ X n, |x - β| < δ}

/-- A closed interval without limit points is eventually avoided (ultrafilter plus compactness). -/
theorem limPts_avoid (X : ℕ → Finset ℝ) {a b : ℝ} (h : ∀ β ∈ Set.Icc a b, β ∉ limPts X) :
    ∀ᶠ n in Uf, ∀ x ∈ X n, x ∉ Set.Icc a b := by
  -- every point has a neighbourhood avoided eventually
  have hloc : ∀ t ∈ Set.Icc a b, ∃ δ > (0 : ℝ), ∀ᶠ n in Uf, ∀ x ∈ X n, ¬ |x - t| < δ := by
    intro t ht
    have := h t ht
    simp only [limPts, Set.mem_setOf_eq, not_forall, exists_prop] at this
    obtain ⟨δ, hδ, hn⟩ := this
    refine ⟨δ, hδ, ?_⟩
    have := (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 hn
    filter_upwards [this] with n hn x hx hlt
    exact hn ⟨x, hx, hlt⟩
  choose! δ hδ hev using hloc
  obtain ⟨F, hcov⟩ := (isCompact_Icc (a := a) (b := b)).elim_finite_subcover
    (fun t : Set.Icc a b => Metric.ball (t : ℝ) (δ t)) (fun _ => Metric.isOpen_ball)
    (fun t ht => Set.mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ t ht)⟩)
  have hall : ∀ᶠ n in Uf, ∀ t ∈ F, ∀ x ∈ X n, ¬ |x - (t : ℝ)| < δ t :=
    (Filter.eventually_all_finset F).2 fun t _ => hev t t.2
  filter_upwards [hall] with n hn x hx hxI
  have := hcov hxI
  rw [Set.mem_iUnion₂] at this
  obtain ⟨t, ht, hxt⟩ := this
  rw [Metric.mem_ball, Real.dist_eq] at hxt
  exact hn t ht x hx hxt

/-- At most `C` limit points if the sets have at most `C` elements eventually. -/
theorem limPts_card (X : ℕ → Finset ℝ) (C : ℕ) (hC : ∀ᶠ n in Uf, (X n).card ≤ C) (P : Finset ℝ)
    (hP : ∀ β ∈ P, β ∈ limPts X) : P.card ≤ C := by
  classical
  by_contra hcon
  push Not at hcon
  -- a common radius separating the points of `P`
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > (0 : ℝ), ∀ β ∈ P, ∀ β' ∈ P, β ≠ β' → 2 * δ ≤ |β - β'| := by
    set D := ((P ×ˢ P).filter (fun x => x.1 ≠ x.2)).image (fun x => |x.1 - x.2|)
    by_cases hD : D.Nonempty
    · refine ⟨D.min' hD / 2, ?_, fun β hβ β' hβ' hne => ?_⟩
      · have := D.min'_mem hD
        simp only [D, mem_image, mem_filter, mem_product] at this
        obtain ⟨x, ⟨-, hx⟩, hxe⟩ := this
        rw [← hxe]; have := abs_pos.2 (sub_ne_zero.2 hx); linarith
      · have : |β - β'| ∈ D := mem_image.2 ⟨(β, β'), mem_filter.2 ⟨mem_product.2 ⟨hβ, hβ'⟩, hne⟩, rfl⟩
        have := D.min'_le _ this; linarith
    · refine ⟨1, one_pos, fun β hβ β' hβ' hne => absurd ⟨|β - β'|, mem_image.2 ⟨(β, β'),
        mem_filter.2 ⟨mem_product.2 ⟨hβ, hβ'⟩, hne⟩, rfl⟩⟩ hD⟩
  have hall : ∀ᶠ n in Uf, ∀ β ∈ P, ∃ x ∈ X n, |x - β| < δ :=
    (Filter.eventually_all_finset P).2 fun β hβ => hP β hβ δ hδ
  obtain ⟨n, hn, hc⟩ := (hall.and hC).exists
  choose! f hf hfd using hn
  have hinj : Set.InjOn f P := by
    intro β hβ β' hβ' he
    by_contra hne
    have h1 := hfd β hβ; have h2 := hfd β' hβ'
    have := hsep β hβ β' hβ' hne
    rw [he] at h1
    have : |β - β'| ≤ |f β' - β| + |f β' - β'| := by
      calc |β - β'| = |(f β' - β') - (f β' - β)| := by ring_nf
        _ ≤ |f β' - β'| + |f β' - β| := abs_sub _ _
        _ = _ := add_comm _ _
    linarith
  have := card_le_card_of_injOn f (fun β hβ => hf β hβ) hinj
  omega

end BridgePlan.HalfA


-- ===== Diagonal =====

namespace BridgePlan.HalfA

open Filter

/-- **Diagonal sequence along `Uf`**: if `P δ n` is monotone in `δ` and holds eventually for every
`δ > 0`, some `b_n → 0` (along `Uf`) has `P (b_n) n` eventually. -/
theorem uf_diagonal (P : ℝ → ℕ → Prop) (hmono : ∀ δ δ' n, δ ≤ δ' → P δ n → P δ' n)
    (hP : ∀ δ > (0 : ℝ), ∀ᶠ n in Uf, P δ n) :
    ∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ (∀ ε > (0 : ℝ), ∀ᶠ n in Uf, b n ≤ ε) ∧ ∀ᶠ n in Uf, P (b n) n := by
  classical
  set k : ℕ → ℕ := fun n => Nat.findGreatest (fun k => P (1 / ((k : ℝ) + 1)) n) n
  refine ⟨fun n => 1 / ((k n : ℝ) + 1), fun n => by positivity, fun ε hε => ?_, ?_⟩
  · obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hev : ∀ᶠ n in Uf, K ≤ n := Nat.hyperfilter_le_atTop (eventually_ge_atTop K)
    filter_upwards [hP (1 / ((K : ℝ) + 1)) (by positivity), hev] with n hn hKn
    have hle : K ≤ k n := Nat.le_findGreatest hKn hn
    have : (1 : ℝ) / ((k n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (K : ℝ) ≤ k n := by exact_mod_cast hle
      linarith
    have : 1 / ((K : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hK; nlinarith
    linarith
  · filter_upwards [hP 1 one_pos] with n hn
    have h0 : P (1 / (((0 : ℕ) : ℝ) + 1)) n := by simpa using hn
    exact Nat.findGreatest_spec (P := fun k => P (1 / ((k : ℝ) + 1)) n) (Nat.zero_le n) h0

end BridgePlan.HalfA

-- ===== LimitGap =====

namespace BridgePlan.HalfA

open Finset

/-- With at most `C` limit points there is a gap `(0, η)` free of them. -/
theorem limPts_gap (X : ℕ → Finset ℝ) (C : ℕ)
    (hC : ∀ P : Finset ℝ, (∀ β ∈ P, β ∈ limPts X) → P.card ≤ C) :
    ∃ η > (0 : ℝ), ∀ β ∈ limPts X, β ∉ Set.Ioo 0 η := by
  classical
  by_contra hcon
  push Not at hcon
  -- build `k` positive limit points for every `k`
  have key : ∀ k : ℕ, ∃ P : Finset ℝ, P.card = k ∧ ∀ β ∈ P, β ∈ limPts X ∧ 0 < β := by
    intro k
    induction k with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨P, hP, hPl⟩ := ih
      set η := if h : P.Nonempty then P.min' h else 1
      have hη : 0 < η := by
        simp only [η]; split_ifs with h
        · exact (hPl _ (P.min'_mem h)).2
        · exact one_pos
      obtain ⟨β, hβ, hβI⟩ := hcon η hη
      have hβP : β ∉ P := by
        intro h
        have hne : P.Nonempty := ⟨β, h⟩
        have : P.min' hne ≤ β := P.min'_le β h
        have hη' : η = P.min' hne := by simp only [η, dif_pos hne]
        linarith [hβI.2]
      refine ⟨insert β P, by rw [card_insert_of_notMem hβP, hP], fun γ hγ => ?_⟩
      rcases mem_insert.1 hγ with rfl | hγ
      · exact ⟨hβ, hβI.1⟩
      · exact hPl γ hγ
  obtain ⟨P, hP, hPl⟩ := key (C + 1)
  have := hC P fun β hβ => (hPl β hβ).1
  omega

end BridgePlan.HalfA
