import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

namespace Circle
namespace S45

open Filter Topology

/-- if `z ^ d` is within `r ^ d` of `1`, then `z` is within `r` of a `d`-th root of unity -/
private theorem exists_root_near {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (z : ℂ)
    (hz : ‖z ^ d - 1‖ < r ^ d) :
    ∃ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ), ‖z - ζ‖ < r := by
  by_contra h
  push Not at h
  have hprim := Complex.isPrimitiveRoot_exp d hd.ne'
  have hprod : z ^ d - 1 = ∏ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ), (z - ζ) := by
    have := congrArg (Polynomial.eval z) (Polynomial.X_pow_sub_one_eq_prod hd hprim)
    simpa [Polynomial.eval_prod] using this
  have hle : r ^ d ≤ ‖z ^ d - 1‖ := by
    rw [hprod, norm_prod]
    calc r ^ d = ∏ _ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ), r := by
          rw [Finset.prod_const, hprim.card_nthRootsFinset]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hr.le) (fun ζ hζ => h ζ hζ)
  linarith

/-- a finite set of complex numbers is uniformly separated -/
private theorem exists_sep (R : Finset ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b → 2 * r ≤ dist a b := by
  classical
  set D := (R ×ˢ R).filter (fun p => p.1 ≠ p.2) with hD
  by_cases hne : D.Nonempty
  · obtain ⟨p, hp, hmin⟩ := D.exists_min_image (fun p => dist p.1 p.2) hne
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    refine ⟨dist p.1 p.2 / 2, by have := dist_pos.2 hp'; linarith, ?_⟩
    intro a ha b hb hab
    have hmem : (a, b) ∈ D :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩
    have := hmin (a, b) hmem
    simp only at this
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro a ha b hb hab
    exact absurd ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩⟩ hne

/-- a continuous function on `(0, ε)` whose `d`-th power tends to `1` at `0⁺` tends to a `d`-th root of unity -/
theorem tendsto_root_of_pow {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Ioo 0 ε)) (hlim : Tendsto (fun s => g s ^ d) (𝓝[>] 0) (𝓝 1)) :
    ∃ ζ : ℂ, ζ ^ d = 1 ∧ Tendsto g (𝓝[>] 0) (𝓝 ζ) := by
  classical
  set R := Polynomial.nthRootsFinset d (1 : ℂ) with hR
  obtain ⟨r0, hr0, hsep⟩ := exists_sep R
  have hev : ∀ r : ℝ, 0 < r → ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖g s ^ d - 1‖ < r ^ d := by
    intro r hr
    have := (Metric.tendsto_nhds.1 hlim) (r ^ d) (pow_pos hr d)
    simpa [dist_eq_norm] using this
  -- a small interval on which `g` stays `r0`-close to the roots
  have hT : {s : ℝ | ‖g s ^ d - 1‖ < r0 ^ d} ∩ Set.Ioo 0 ε ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem (hev r0 hr0) (Ioo_mem_nhdsGT hε)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT
  have hu0 : (0 : ℝ) < u := hu
  have hnear : ∀ s ∈ Set.Ioo 0 u, ∃ ζ ∈ R, ‖g s - ζ‖ < r0 := fun s hs =>
    exists_root_near hd hr0 (g s) (hsub hs).1
  have hcont : ContinuousOn g (Set.Ioo 0 u) := hg.mono fun s hs => (hsub hs).2
  have hs0 : u / 2 ∈ Set.Ioo 0 u := ⟨by linarith, by linarith⟩
  obtain ⟨ζ₀, hζ₀R, hζ₀⟩ := hnear _ hs0
  have hζ₀pow : ζ₀ ^ d = 1 := (Polynomial.mem_nthRootsFinset hd (1 : ℂ)).1 hζ₀R
  -- connectedness: the whole image lies in the ball around `ζ₀`
  have hpre : IsPreconnected (g '' Set.Ioo 0 u) := isPreconnected_Ioo.image g hcont
  have hball : g '' Set.Ioo 0 u ⊆ Metric.ball ζ₀ r0 := by
    refine hpre.subset_left_of_subset_union (v := ⋃ ζ ∈ R.erase ζ₀, Metric.ball ζ r0)
      Metric.isOpen_ball (isOpen_biUnion fun _ _ => Metric.isOpen_ball) ?_ ?_ ?_
    · rw [Set.disjoint_left]
      intro z hz hz'
      obtain ⟨ζ, hζ, hzζ⟩ := Set.mem_iUnion₂.1 hz'
      have hζ' := Finset.mem_erase.1 hζ
      have h1 := hsep ζ hζ'.2 ζ₀ hζ₀R hζ'.1
      have h2 : dist ζ ζ₀ ≤ dist ζ z + dist z ζ₀ := dist_triangle _ _ _
      have h3 : dist z ζ₀ < r0 := hz
      have h4 : dist z ζ < r0 := hzζ
      rw [dist_comm ζ z] at h2
      linarith
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨ζ, hζR, hζ⟩ := hnear s hs
      by_cases hζe : ζ = ζ₀
      · left
        subst hζe
        simpa [Metric.mem_ball, dist_eq_norm] using hζ
      · right
        refine Set.mem_iUnion₂.2 ⟨ζ, Finset.mem_erase.2 ⟨hζe, hζR⟩, ?_⟩
        simpa [Metric.mem_ball, dist_eq_norm] using hζ
    · refine ⟨g (u / 2), ⟨u / 2, hs0, rfl⟩, ?_⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hζ₀
  refine ⟨ζ₀, hζ₀pow, Metric.tendsto_nhds.2 fun η hη => ?_⟩
  have hr : 0 < min η r0 := lt_min hη hr0
  filter_upwards [hev _ hr, Ioo_mem_nhdsGT hu0] with s hs hsu
  obtain ⟨ζ, hζR, hζ⟩ := exists_root_near hd hr (g s) hs
  have hb : dist (g s) ζ₀ < r0 := hball ⟨s, hsu, rfl⟩
  have hζ' : dist (g s) ζ < min η r0 := by rwa [dist_eq_norm]
  have hζe : ζ = ζ₀ := by
    by_contra hne
    have h1 := hsep ζ hζR ζ₀ hζ₀R hne
    have h2 : dist ζ ζ₀ ≤ dist ζ (g s) + dist (g s) ζ₀ := dist_triangle _ _ _
    rw [dist_comm ζ (g s)] at h2
    have := min_le_right η r0
    linarith
  rw [hζe] at hζ'
  exact lt_of_lt_of_le hζ' (min_le_left _ _)

end S45
end Circle
