/-
The 17/16 spectral bound (milestone 2; the working note COVARIANCE, here directly in ZMod p).
For an extremal failure with `|A| ≤ |B| ≤ |C|` and every nontrivial character `χ`:
  |∑_{z ∈ A+B} χ(z)| < s - (17/16) |A|.
Inputs: `Extremal.no_arcs` (angular separation), `pollard_min`, `Extremal.one_le_trioR` (so |A| ≥ 4).
-/
import LowDensity.Spectral
import LowDensity.Pollard

open Finset
open scoped Pointwise

namespace LowDensity

variable {p : ℕ} [Fact p.Prime]

/-! ## Geometry: convex hulls of character images -/

/-- A probability weight on `X`. -/
def IsProb (X : Finset (ZMod p)) (μ : ZMod p → ℝ) : Prop :=
  (∀ x ∈ X, 0 ≤ μ x) ∧ ∑ x ∈ X, μ x = 1

/-- The convex hull of `χ(X)`. -/
noncomputable def hull (k : ZMod p) (X : Finset (ZMod p)) : Set ℂ :=
  convexHull ℝ ((X.image (chi k) : Finset ℂ) : Set ℂ)

theorem chi_injective (k : ZMod p) (hk : k ≠ 0) : Function.Injective (chi (p := p) k) := by
  intro x y hxy
  unfold chi at hxy
  have := ZMod.injective_stdAddChar hxy
  exact mul_left_cancel₀ hk this

theorem chi_mem_hull (k : ZMod p) {X : Finset (ZMod p)} {x : ZMod p} (hx : x ∈ X) :
    chi k x ∈ hull k X :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))

theorem exists_prob_of_mem_hull (k : ZMod p) (hk : k ≠ 0) {X : Finset (ZMod p)} {z : ℂ}
    (hz : z ∈ hull k X) : ∃ μ, IsProb X μ ∧ ∑ x ∈ X, (μ x : ℂ) * chi k x = z := by
  unfold hull at hz
  rw [Finset.mem_convexHull'] at hz
  obtain ⟨w, hw0, hw1, hwz⟩ := hz
  have inj : Set.InjOn (chi k) (X : Set (ZMod p)) := (chi_injective k hk).injOn
  refine ⟨fun x => w (chi k x), ⟨fun x hx => hw0 _ (Finset.mem_image_of_mem _ hx), ?_⟩, ?_⟩
  · rw [← hw1, Finset.sum_image inj]
  · rw [← hwz, Finset.sum_image inj]
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.real_smul]

theorem hull_nearest (k : ZMod p) {X : Finset (ZMod p)} (hX : X.Nonempty) (t : ℂ) :
    ∃ v ∈ hull k X, ∀ w ∈ hull k X, ((starRingEnd ℂ) (t - v) * (w - v)).re ≤ 0 := by
  have hconv : Convex ℝ (hull k X) := convex_convexHull ℝ _
  have hcomp : IsComplete (hull k X) :=
    ((X.image (chi k)).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isComplete
  obtain ⟨x, hx⟩ := hX
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_, chi_mem_hull k hx⟩ hcomp hconv t
  refine ⟨v, hv, fun w hw => ?_⟩
  have := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp hmin w hw
  rwa [Complex.inner, mul_comm] at this

theorem re_conj_mul_le (a b : ℂ) : ((starRingEnd ℂ) a * b).re ≤ ‖a‖ * ‖b‖ :=
  (Complex.re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])

theorem re_conj_mul_self (a : ℂ) : ((starRingEnd ℂ) a * a).re = ‖a‖ ^ 2 := by
  rw [Complex.conj_mul']; exact_mod_cast Complex.ofReal_re _

/-- If every direction sees a point of `χ(Y)` at height `≥ h`, the hull contains the disk of
radius `h`. -/
theorem disk_subset_hull (k : ZMod p) (Y : Finset (ZMod p)) (h : ℝ)
    (hdir : ∀ e : ℂ, ‖e‖ = 1 → ∃ y ∈ Y, h ≤ ((starRingEnd ℂ) e * chi k y).re)
    (t : ℂ) (ht : ‖t‖ ≤ h) : t ∈ hull k Y := by
  have hY : Y.Nonempty := by
    obtain ⟨y, hy, _⟩ := hdir 1 (by simp)
    exact ⟨y, hy⟩
  obtain ⟨v, hv, hmin⟩ := hull_nearest k hY t
  by_contra hcon
  have hne : t - v ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at hcon; exact hcon hv
  have hn : 0 < ‖t - v‖ := norm_pos_iff.mpr hne
  obtain ⟨y, hy, hyh⟩ := hdir ((t - v) / (‖t - v‖ : ℂ)) (by
    rw [norm_div, Complex.norm_real, norm_norm]; exact div_self hn.ne')
  have e1 : (starRingEnd ℂ) ((t - v) / (‖t - v‖ : ℂ)) * chi k y =
      ((starRingEnd ℂ) (t - v) * chi k y) / (‖t - v‖ : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal]; ring
  rw [e1, Complex.div_ofReal_re, le_div_iff₀ hn] at hyh
  have h1 := hmin _ (chi_mem_hull k hy)
  have h2 := re_conj_mul_le (t - v) t
  have h3 := re_conj_mul_self (t - v)
  have h4 : (starRingEnd ℂ) (t - v) * (chi k y - v) = (starRingEnd ℂ) (t - v) * chi k y
      - (starRingEnd ℂ) (t - v) * t + (starRingEnd ℂ) (t - v) * (t - v) := by ring
  rw [h4, Complex.add_re, Complex.sub_re, h3] at h1
  nlinarith [mul_le_mul_of_nonneg_left ht hn.le]

/-- `Extremal.no_arcs` in cosine form. -/
theorem Extremal.no_arcs' {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (k : ZMod p) (hk : k ≠ 0) (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (c1 c2 : ℝ) (hc : c2 < c1)
    (hA : ∀ x ∈ A, c1 ≤ ((starRingEnd ℂ) u * chi k x).re)
    (hB : ∀ y ∈ B, ((starRingEnd ℂ) v * chi k y).re ≤ c2) : False := by
  obtain ⟨x0, hx0⟩ := h.bad.1.1
  obtain ⟨y0, hy0⟩ := h.bad.1.2.1
  have hc1 : c1 ≤ 1 := by
    have := (hA x0 hx0).trans (re_conj_mul_le u (chi k x0))
    rwa [hu, norm_chi, mul_one] at this
  have hc2 : -1 ≤ c2 := by
    have h1 := hB y0 hy0
    have h2 := re_conj_mul_le (-v) (chi k y0)
    rw [norm_neg, hv, norm_chi, mul_one, map_neg, neg_mul, Complex.neg_re] at h2
    linarith
  refine h.no_arcs P k hk u (-v) hu (by rwa [norm_neg]) (Real.arccos c1)
    (Real.pi - Real.arccos c2) (Real.arccos_nonneg _) (by linarith [Real.arccos_le_pi c2]) ?_ ?_ ?_
  · have := Real.arccos_lt_arccos hc2 hc hc1
    linarith
  · intro x hx
    rw [Real.cos_arccos (by linarith) hc1]
    exact hA x hx
  · intro y hy
    rw [Real.cos_pi_sub, Real.cos_arccos hc2 (by linarith), map_neg, neg_mul, Complex.neg_re]
    linarith [hB y hy]

/-- The geometric configuration used by the covariance estimate. -/
def Good (k : ZMod p) (X Y : Finset (ZMod p)) (h : ℝ) : Prop :=
  (∃ μ, IsProb X μ ∧ ‖∑ x ∈ X, (μ x : ℂ) * chi k x‖ = h) ∧
  h * X.card ≤ ‖∑ x ∈ X, chi k x‖ ∧
  ∀ t : ℂ, ‖t‖ = h → ∃ ν, IsProb Y ν ∧ ∑ y ∈ Y, (ν y : ℂ) * chi k y = t

theorem Extremal.good_aux {X Y C : Finset (ZMod p)} (h : Extremal X Y C) (P : Prop211 p)
    (k : ZMod p) (hk : k ≠ 0) (v : ℂ) (hv : v ∈ hull k X)
    (hmin : ∀ w ∈ hull k X, ((starRingEnd ℂ) (0 - v) * (w - v)).re ≤ 0) (hv0 : v ≠ 0) :
    Good k X Y ‖v‖ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set e : ℂ := v / (‖v‖ : ℂ) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_real, norm_norm]; exact div_self hn.ne'
  have key : ∀ x ∈ X, ‖v‖ ≤ ((starRingEnd ℂ) e * chi k x).re := by
    intro x hx
    have h1 := hmin _ (chi_mem_hull k hx)
    have h3 := re_conj_mul_self v
    have h4 : (starRingEnd ℂ) (0 - v) * (chi k x - v) =
        (starRingEnd ℂ) v * v - (starRingEnd ℂ) v * chi k x := by
      rw [zero_sub, map_neg]; ring
    rw [h4, Complex.sub_re, h3] at h1
    have e1 : (starRingEnd ℂ) e * chi k x = ((starRingEnd ℂ) v * chi k x) / (‖v‖ : ℂ) := by
      rw [he, map_div₀, Complex.conj_ofReal]; ring
    rw [e1, Complex.div_ofReal_re, le_div_iff₀ hn]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨μ, hμ, hμv⟩ := exists_prob_of_mem_hull k hk hv
    exact ⟨μ, hμ, by rw [hμv]⟩
  · have h1 : ∑ x ∈ X, ‖v‖ ≤ ∑ x ∈ X, ((starRingEnd ℂ) e * chi k x).re := Finset.sum_le_sum key
    rw [Finset.sum_const, nsmul_eq_mul, ← Complex.re_sum, ← Finset.mul_sum] at h1
    have h2 := re_conj_mul_le e (∑ x ∈ X, chi k x)
    rw [hen, one_mul] at h2
    linarith
  · intro t ht
    apply exists_prob_of_mem_hull k hk
    apply disk_subset_hull k Y ‖v‖ _ t ht.le
    intro d hd
    by_contra hcon
    push Not at hcon
    obtain ⟨y0, hy0⟩ := h.bad.1.2.1
    obtain ⟨y1, hy1, hmax⟩ := Finset.exists_max_image Y
      (fun y => ((starRingEnd ℂ) d * chi k y).re) ⟨y0, hy0⟩
    exact h.no_arcs' P k hk e d hen hd ‖v‖ _ (hcon y1 hy1) key hmax

theorem Extremal.geom {A B C : Finset (ZMod p)} (h : Extremal A B C) (P : Prop211 p)
    (k : ZMod p) (hk : k ≠ 0) : ∃ r : ℝ, 0 ≤ r ∧ (Good k A B r ∨ Good k B A r) := by
  obtain ⟨vA, hvA, hminA⟩ := hull_nearest k h.bad.1.1 0
  obtain ⟨vB, hvB, hminB⟩ := hull_nearest k h.bad.1.2.1 0
  by_cases hA0 : vA = 0
  · by_cases hB0 : vB = 0
    · subst hA0 hB0
      refine ⟨0, le_rfl, Or.inl ⟨?_, ?_, ?_⟩⟩
      · obtain ⟨μ, hμ, hμv⟩ := exists_prob_of_mem_hull k hk hvA
        exact ⟨μ, hμ, by rw [hμv, norm_zero]⟩
      · rw [zero_mul]; exact norm_nonneg _
      · intro t ht
        rw [norm_eq_zero] at ht
        subst ht
        exact exists_prob_of_mem_hull k hk hvB
    · exact ⟨‖vB‖, norm_nonneg _, Or.inr (h.swap.good_aux P k hk vB hvB hminB hB0)⟩
  · exact ⟨‖vA‖, norm_nonneg _, Or.inl (h.good_aux P k hk vA hvA hminA hA0)⟩

/-! ## The covariance estimate -/

theorem pointwise_bounds {ι : Type*} (V : Finset ι) (μ : ι → ℝ) (hμ0 : ∀ y ∈ V, 0 ≤ μ y)
    (hμ1 : ∑ y ∈ V, μ y = 1) (c : ι → ℂ) (hc : ∀ y, ‖c y‖ = 1) (ind : ι → ℝ)
    (hind : ∀ y, ind y = 0 ∨ ind y = 1) (m : ℂ) (hm : m = ∑ y ∈ V, (μ y : ℂ) * c y)
    (Pz : ℝ) (hP : Pz = ∑ y ∈ V, μ y * ind y)
    (G : ℂ) (hG : G = ∑ y ∈ V, ((μ y * ind y : ℝ) : ℂ) * (c y - m)) :
    ‖m‖ ≤ 1 ∧ 0 ≤ Pz ∧ Pz ≤ 1 ∧ ‖G‖ ^ 2 ≤ (1 - ‖m‖ ^ 2) * (Pz * (1 - Pz)) ∧
      ‖G‖ ≤ (1 + ‖m‖) * (1 - Pz) := by
  have hm1 : ‖m‖ ≤ 1 := by
    rw [hm]
    calc ‖∑ y ∈ V, (μ y : ℂ) * c y‖ ≤ ∑ y ∈ V, ‖(μ y : ℂ) * c y‖ := norm_sum_le _ _
      _ = ∑ y ∈ V, μ y := Finset.sum_congr rfl fun y hy => by
          rw [norm_mul, hc, mul_one, Complex.norm_real, Real.norm_of_nonneg (hμ0 y hy)]
      _ = 1 := hμ1
  have hind0 : ∀ y, 0 ≤ ind y := fun y => by rcases hind y with h | h <;> simp [h]
  have hind1 : ∀ y, ind y ≤ 1 := fun y => by rcases hind y with h | h <;> simp [h]
  have hindsq : ∀ y, ind y * ind y = ind y := fun y => by rcases hind y with h | h <;> rw [h] <;> norm_num
  have hP0 : 0 ≤ Pz := by
    rw [hP]; exact Finset.sum_nonneg fun y hy => mul_nonneg (hμ0 y hy) (hind0 y)
  have hP1 : Pz ≤ 1 := by
    rw [hP, ← hμ1]
    exact Finset.sum_le_sum fun y hy => mul_le_of_le_one_right (hμ0 y hy) (hind1 y)
  have hzero : ∑ y ∈ V, (μ y : ℂ) * (c y - m) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hm, ← Complex.ofReal_sum, hμ1]
    simp
  have hcm : ∀ y, ‖c y - m‖ ≤ 1 + ‖m‖ := fun y => (norm_sub_le _ _).trans (by rw [hc])
  have hcm2 : ∀ y, ‖c y - m‖ ^ 2 = 1 + ‖m‖ ^ 2 - 2 * ((starRingEnd ℂ) m * c y).re := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hc, mul_comm (c y)]
    ring
  have hvar : ∑ y ∈ V, μ y * ‖c y - m‖ ^ 2 = 1 - ‖m‖ ^ 2 := by
    simp_rw [hcm2, mul_sub, mul_add]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hμ1]
    have : ∑ y ∈ V, μ y * (2 * ((starRingEnd ℂ) m * c y).re) = 2 * ‖m‖ ^ 2 := by
      have e : (starRingEnd ℂ) m * m = ∑ y ∈ V, (μ y : ℂ) * ((starRingEnd ℂ) m * c y) := by
        nth_rewrite 2 [hm]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [← re_conj_mul_self m, e, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.re_ofReal_mul]; ring
    rw [this]; ring
  refine ⟨hm1, hP0, hP1, ?_, ?_⟩
  · have hG2 : G = ∑ y ∈ V, ((μ y * (ind y - Pz) : ℝ) : ℂ) * (c y - m) := by
      have : ∀ y, ((μ y * (ind y - Pz) : ℝ) : ℂ) * (c y - m) =
          ((μ y * ind y : ℝ) : ℂ) * (c y - m) - (Pz : ℂ) * ((μ y : ℂ) * (c y - m)) := by
        intro y; push_cast; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero, hG]
    have hGle : ‖G‖ ≤ ∑ y ∈ V, μ y * |ind y - Pz| * ‖c y - m‖ := by
      rw [hG2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ0 y hy)]
    have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul V
      (r := fun y => μ y * |ind y - Pz| * ‖c y - m‖)
      (f := fun y => μ y * (ind y - Pz) ^ 2) (g := fun y => μ y * ‖c y - m‖ ^ 2)
      (fun y hy => mul_nonneg (hμ0 y hy) (sq_nonneg _))
      (fun y hy => mul_nonneg (hμ0 y hy) (sq_nonneg _))
      (fun y hy => by
        have : |ind y - Pz| ^ 2 = (ind y - Pz) ^ 2 := sq_abs _
        apply le_of_eq
        calc (μ y * |ind y - Pz| * ‖c y - m‖) ^ 2
            = μ y ^ 2 * |ind y - Pz| ^ 2 * ‖c y - m‖ ^ 2 := by ring
          _ = _ := by rw [this]; ring)
    have hf : ∑ y ∈ V, μ y * (ind y - Pz) ^ 2 = Pz * (1 - Pz) := by
      have : ∀ y, μ y * (ind y - Pz) ^ 2 =
          μ y * ind y - 2 * Pz * (μ y * ind y) + Pz ^ 2 * μ y := by
        intro y
        have := hindsq y
        linear_combination μ y * this
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← hP, hμ1]
      ring
    rw [hf, hvar] at hCS
    have h0 : 0 ≤ ‖G‖ := norm_nonneg _
    nlinarith [pow_le_pow_left₀ h0 hGle 2]
  · have hG3 : G = -∑ y ∈ V, ((μ y * (1 - ind y) : ℝ) : ℂ) * (c y - m) := by
      have : ∀ y, ((μ y * (1 - ind y) : ℝ) : ℂ) * (c y - m) =
          (μ y : ℂ) * (c y - m) - ((μ y * ind y : ℝ) : ℂ) * (c y - m) := by
        intro y; push_cast; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, hzero, zero_sub, neg_neg, hG]
    rw [hG3, norm_neg]
    calc ‖∑ y ∈ V, ((μ y * (1 - ind y) : ℝ) : ℂ) * (c y - m)‖
        ≤ ∑ y ∈ V, ‖((μ y * (1 - ind y) : ℝ) : ℂ) * (c y - m)‖ := norm_sum_le _ _
      _ ≤ ∑ y ∈ V, (1 + ‖m‖) * (μ y - μ y * ind y) := Finset.sum_le_sum fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (hμ0 y hy) (by linarith [hind1 y]))]
          nlinarith [hcm y, mul_nonneg (hμ0 y hy) (by linarith [hind1 y] : 0 ≤ 1 - ind y)]
      _ = (1 + ‖m‖) * (1 - Pz) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hμ1, ← hP]

theorem sum_ind {M : Type*} [AddCommMonoid M] (U S : Finset (ZMod p)) (y : ZMod p)
    (hS : ∀ x ∈ U, x + y ∈ S) (f : ZMod p → M) :
    ∑ z ∈ S, (if z - y ∈ U then f z else 0) = ∑ x ∈ U, f (x + y) := by
  classical
  rw [← Finset.sum_filter]
  have : S.filter (fun z => z - y ∈ U) = U.image (· + y) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hz⟩; exact ⟨z - y, hz, by ring⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨hS x hx, by simpa using hx⟩
  rw [this, Finset.sum_image (add_left_injective y).injOn]

theorem cov_core (k : ZMod p) (U V S : Finset (ZMod p)) (hS : ∀ x ∈ U, ∀ y ∈ V, x + y ∈ S)
    (ω : ℂ) (hω : ‖ω‖ = 1) (μ : ZMod p → ℝ) (hμ : IsProb V μ)
    (m Uh : ℂ) (hm : m = ∑ y ∈ V, (μ y : ℂ) * chi k y) (hUh : Uh = ∑ x ∈ U, chi k x)
    (Δ t E : ℝ) (hΔ : Δ = ∑ z ∈ S, (1 - (ω * chi k z).re)) (ht : t = (ω * m * Uh).re)
    (hE : E = Δ - U.card + t) :
    ‖m‖ ≤ 1 ∧ 0 ≤ E ∧ (1 - ‖m‖ ^ 2) ^ 2 * ‖Uh‖ ^ 2 ≤
      E * ((1 - ‖m‖ ^ 2) * (U.card + t) + (1 + ‖m‖) ^ 2 * E) := by
  classical
  obtain ⟨hμ0, hμ1⟩ := hμ
  set ind : ZMod p → ZMod p → ℝ := fun y z => if z - y ∈ U then 1 else 0 with hind
  set Pz : ZMod p → ℝ := fun z => ∑ y ∈ V, μ y * ind y z with hPz
  set Gz : ZMod p → ℂ := fun z => ∑ y ∈ V, ((μ y * ind y z : ℝ) : ℂ) * (chi k y - m) with hGz
  set w : ZMod p → ℝ := fun z => 1 - (ω * chi k z).re with hw
  have hpt : ∀ z, ‖m‖ ≤ 1 ∧ 0 ≤ Pz z ∧ Pz z ≤ 1 ∧
      ‖Gz z‖ ^ 2 ≤ (1 - ‖m‖ ^ 2) * (Pz z * (1 - Pz z)) ∧ ‖Gz z‖ ≤ (1 + ‖m‖) * (1 - Pz z) :=
    fun z => pointwise_bounds V μ hμ0 hμ1 (chi k) (norm_chi k) (fun y => ind y z)
      (fun y => by simp only [hind]; split_ifs <;> simp) m hm (Pz z) rfl (Gz z) rfl
  obtain ⟨x0, hx0⟩ : V.Nonempty := by
    by_contra hV
    rw [Finset.not_nonempty_iff_eq_empty] at hV
    rw [hV] at hμ1; simp at hμ1
  have hm1 : ‖m‖ ≤ 1 := (hpt 0).1
  have hw0 : ∀ z, 0 ≤ w z := fun z => by
    simp only [hw]; linarith [re_mul_chi_le_one ω hω k z]
  have hw2 : ∀ z, w z ≤ 2 := fun z => by
    simp only [hw]
    have := Complex.abs_re_le_norm (ω * chi k z)
    rw [norm_mul, hω, norm_chi, one_mul, abs_le] at this
    linarith [this.1]
  -- summation over translates
  have H1 : ∀ f : ZMod p → ℝ, ∑ z ∈ S, f z * Pz z = ∑ y ∈ V, μ y * ∑ x ∈ U, f (x + y) := by
    intro f
    simp only [hPz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← sum_ind U S y (fun x hx => hS x hx y hy) (fun z => μ y * f z)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hind]; split_ifs <;> ring
  have H2 : ∀ g : ZMod p → ℂ, ∑ z ∈ S, Gz z * g z =
      ∑ y ∈ V, (μ y : ℂ) * (chi k y - m) * ∑ x ∈ U, g (x + y) := by
    intro g
    simp only [hGz, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← sum_ind U S y (fun x hx => hS x hx y hy) (fun z => (μ y : ℂ) * (chi k y - m) * g z)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hind]; split_ifs <;> simp
  have hzero : ∑ y ∈ V, (μ y : ℂ) * (chi k y - m) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hm, ← Complex.ofReal_sum, hμ1]
    simp
  have S1 : ∑ z ∈ S, Pz z = U.card := by
    have := H1 (fun _ => 1)
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [this, ← Finset.sum_mul, hμ1, one_mul]
  have S2 : ∑ z ∈ S, w z * Pz z = U.card - t := by
    rw [H1 w]
    have : ∀ y, ∑ x ∈ U, w (x + y) = U.card - (ω * chi k y * Uh).re := by
      intro y
      have e : ∑ x ∈ U, ω * chi k (x + y) = ω * chi k y * Uh := by
        rw [hUh, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [chi_add]; ring
      simp only [hw]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Complex.re_sum, e]
    simp_rw [this, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul, ht]
    congr 1
    have e : ω * m * Uh = ∑ y ∈ V, (μ y : ℂ) * (ω * chi k y * Uh) := by
      rw [hm, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, Complex.re_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [Complex.re_ofReal_mul]
  have S3 : ∑ z ∈ S, Gz z = 0 := by
    have := H2 (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    rw [this, ← Finset.sum_mul, hzero, zero_mul]
  have S4 : ∑ z ∈ S, Gz z * (starRingEnd ℂ) (ω * chi k z) =
      ((1 - ‖m‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (ω * Uh) := by
    rw [H2]
    have h1 : ∀ y, ∑ x ∈ U, (starRingEnd ℂ) (ω * chi k (x + y)) =
        (starRingEnd ℂ) (chi k y) * (starRingEnd ℂ) (ω * Uh) := by
      intro y
      rw [hUh, Finset.mul_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [chi_add]; simp only [map_mul]; ring
    have h2 : ∀ y, (μ y : ℂ) * (chi k y - m) * ((starRingEnd ℂ) (chi k y) * (starRingEnd ℂ) (ω * Uh))
        = ((μ y : ℂ) - m * (starRingEnd ℂ) ((μ y : ℂ) * chi k y)) * (starRingEnd ℂ) (ω * Uh) := by
      intro y
      have : chi k y * (starRingEnd ℂ) (chi k y) = 1 := by
        rw [Complex.mul_conj', norm_chi]; simp
      have hc : (starRingEnd ℂ) ((μ y : ℂ) * chi k y) = (μ y : ℂ) * (starRingEnd ℂ) (chi k y) := by
        rw [map_mul, Complex.conj_ofReal]
      rw [hc]
      linear_combination (μ y : ℂ) * (starRingEnd ℂ) (ω * Uh) * this
    simp_rw [h1, h2]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, ← hm,
      ← Complex.ofReal_sum, hμ1, Complex.mul_conj']
    push_cast; ring
  -- the two weighted sums
  have SE : ∑ z ∈ S, w z * (1 - Pz z) = E := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, S2, hE, hΔ]; ring
  have hE0 : 0 ≤ E := by
    rw [← SE]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hw0 z) (by linarith [(hpt z).2.2.1])
  set C : ℝ := 1 - ‖m‖ ^ 2 with hC
  have hC0 : 0 ≤ C := by rw [hC]; nlinarith [norm_nonneg m]
  set Q : ZMod p → ℝ := fun z =>
    (1 - w z / 2) * (C * Pz z) + w z / 2 * ((1 + ‖m‖) ^ 2 * (1 - Pz z)) with hQ
  have SQ : ∑ z ∈ S, Q z = C / 2 * (U.card + t) + (1 + ‖m‖) ^ 2 / 2 * E := by
    have : ∀ z, Q z = C * Pz z - C / 2 * (w z * Pz z) + (1 + ‖m‖) ^ 2 / 2 * (w z * (1 - Pz z)) := by
      intro z; simp only [hQ]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, S1, S2, SE]
    ring
  have hcn : ∀ z, ‖(starRingEnd ℂ) (ω * chi k z) - 1‖ ^ 2 = 2 * w z := by
    intro z
    have h1 : ‖ω * chi k z‖ = 1 := by rw [norm_mul, hω, norm_chi, one_mul]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      RCLike.norm_conj, h1]
    simp [hw]; ring
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun z => ‖Gz z‖ * ‖(starRingEnd ℂ) (ω * chi k z) - 1‖)
    (f := fun z => 2 * (w z * (1 - Pz z))) (g := Q)
    (fun z _ => mul_nonneg (by norm_num) (mul_nonneg (hw0 z) (by linarith [(hpt z).2.2.1])))
    (fun z _ => by
      obtain ⟨_, hP0, hP1, _, _⟩ := hpt z
      simp only [hQ]
      have := hw0 z; have := hw2 z
      have h1 : 0 ≤ C * Pz z := mul_nonneg hC0 hP0
      have h2 : 0 ≤ (1 + ‖m‖) ^ 2 * (1 - Pz z) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - w z / 2) h1,
        mul_nonneg (by linarith : 0 ≤ w z / 2) h2])
    (fun z _ => by
      obtain ⟨_, hP0, hP1, hG1, hG2⟩ := hpt z
      rw [mul_pow, hcn z]
      simp only [hQ]
      have hw0' := hw0 z; have hw2' := hw2 z
      have hG0 : 0 ≤ ‖Gz z‖ := norm_nonneg _
      have hG3 : ‖Gz z‖ ^ 2 ≤ ((1 + ‖m‖) * (1 - Pz z)) ^ 2 := pow_le_pow_left₀ hG0 hG2 2
      have hA : ‖Gz z‖ ^ 2 ≤ (1 - Pz z) * (C * Pz z) := by rw [hC]; linarith
      have hB : ‖Gz z‖ ^ 2 ≤ (1 - Pz z) * ((1 + ‖m‖) ^ 2 * (1 - Pz z)) := by linarith
      have hD : ‖Gz z‖ ^ 2 ≤ (1 - Pz z) * ((1 - w z / 2) * (C * Pz z) +
          w z / 2 * ((1 + ‖m‖) ^ 2 * (1 - Pz z))) := by
        nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ 1 - w z / 2),
          mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ w z / 2)]
      nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * w z)])
  have hnorm : C * ‖Uh‖ ≤ ∑ z ∈ S, ‖Gz z‖ * ‖(starRingEnd ℂ) (ω * chi k z) - 1‖ := by
    have e : ∑ z ∈ S, Gz z * ((starRingEnd ℂ) (ω * chi k z) - 1) =
        (C : ℂ) * (starRingEnd ℂ) (ω * Uh) := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, S3, S4, sub_zero]
    have e2 : ‖(C : ℂ) * (starRingEnd ℂ) (ω * Uh)‖ = C * ‖Uh‖ := by
      rw [norm_mul, RCLike.norm_conj, norm_mul, hω, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hC0]
    rw [← e2, ← e]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => by rw [norm_mul])
  refine ⟨hm1, hE0, ?_⟩
  rw [← Finset.mul_sum, SE, SQ] at hCS
  have h0 : 0 ≤ C * ‖Uh‖ := mul_nonneg hC0 (norm_nonneg _)
  have := pow_le_pow_left₀ h0 hnorm 2
  calc C ^ 2 * ‖Uh‖ ^ 2 = (C * ‖Uh‖) ^ 2 := by ring
    _ ≤ _ := this
    _ ≤ _ := hCS
    _ = _ := by ring

/-! ## Real-variable part of the covariance estimate -/

theorem real_h316 (h : ℝ) (h0 : 0 ≤ h) (h4 : h ≤ 1 / 4)
    (hg : (1 - h - 3 * h ^ 2 + h ^ 3) * h ^ 2 + (19 / 16 * h - 15 / 16 * h ^ 2) * h ≤
      17 / 256 - 15 / 256 * h) : h ≤ 3 / 16 := by
  by_contra hc
  push Not at hc
  have hpos : (0:ℝ) < h := by linarith
  have h5 : 0 ≤ h ^ 5 := by positivity
  have h43 : h ^ 4 ≤ h ^ 3 / 4 := by
    have : h ^ 4 = h ^ 3 * h := by ring
    rw [this]; nlinarith [pow_pos hpos 3]
  have hb : 0 < -(43 / 16) * (h ^ 2 + 3 / 16 * h + 9 / 256) + 35 / 16 * (h + 3 / 16) + 15 / 256 := by
    nlinarith
  have := mul_pos (by linarith : (0:ℝ) < h - 3 / 16) hb
  nlinarith

theorem real_MJ (h : ℝ) (h0 : 0 ≤ h) (h316 : h ≤ 3 / 16) :
    17 / 256 - 15 / 256 * h ≤ 5 / 64 * (1 - h - 3 * h ^ 2 + h ^ 3) := by
  have hb : 0 ≤ 5 / 256 + 15 / 64 * (h + 3 / 16) - 5 / 64 * (h ^ 2 + 3 / 16 * h + 9 / 256) := by
    nlinarith
  have := mul_nonneg (by linarith : (0:ℝ) ≤ 3 / 16 - h) hb
  nlinarith

theorem real_prod (h α β : ℝ) (h0 : 0 ≤ h) (hα : h ≤ α) (hx : h * α ≤ 1 / 16) (hβ : 0 ≤ β)
    (I : (1 - h ^ 2) ^ 2 * α ^ 2 ≤
      (1 / 16 - h * α) * ((1 - h ^ 2) * (1 - h * α) + (1 + h) ^ 2 * (1 / 16 - h * α)))
    (II : (1 - h ^ 2) ^ 2 * β ^ 2 ≤
      (1 / 16 + h * β) * ((1 - h ^ 2) * (1 + h * β) + (1 + h) ^ 2 * (1 / 16 + h * β))) :
    α * β ≤ 5 / 64 := by
  have hα0 : 0 ≤ α := h0.trans hα
  have h4 : h ≤ 1 / 4 := by nlinarith
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = 1 - h - 3 * h ^ 2 + h ^ 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 19 / 16 * h - 15 / 16 * h ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 17 / 256 - 15 / 256 * h := ⟨_, rfl⟩
  have hJ0 : 0 < J := by
    rw [hJ]; nlinarith [mul_nonneg h0 h0, pow_nonneg h0 3, mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 / 4 - h)]
  have hK0 : 0 ≤ K := by
    rw [hK]; nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 / 4 - h)]
  have h1h : (0:ℝ) < 1 + h := by linarith
  have I' : J * α ^ 2 + K * α ≤ M := by
    have e : (1 + h) * (J * α ^ 2 + K * α - M) = (1 - h ^ 2) ^ 2 * α ^ 2 -
        (1 / 16 - h * α) * ((1 - h ^ 2) * (1 - h * α) + (1 + h) ^ 2 * (1 / 16 - h * α)) := by
      rw [hJ, hK, hM]; ring
    have h1 : (1 + h) * (J * α ^ 2 + K * α - M) ≤ 0 := by rw [e]; linarith
    have := nonpos_of_mul_nonpos_right h1 h1h
    linarith
  have II' : J * β ^ 2 - K * β ≤ M := by
    have e : (1 + h) * (J * β ^ 2 - K * β - M) = (1 - h ^ 2) ^ 2 * β ^ 2 -
        (1 / 16 + h * β) * ((1 - h ^ 2) * (1 + h * β) + (1 + h) ^ 2 * (1 / 16 + h * β)) := by
      rw [hJ, hK, hM]; ring
    have h1 : (1 + h) * (J * β ^ 2 - K * β - M) ≤ 0 := by rw [e]; linarith
    have := nonpos_of_mul_nonpos_right h1 h1h
    linarith
  have hg : J * h ^ 2 + K * h ≤ M := by
    have : J * h ^ 2 ≤ J * α ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hα 2) hJ0.le
    have : K * h ≤ K * α := mul_le_mul_of_nonneg_left hα hK0
    linarith
  have h316 : h ≤ 3 / 16 := real_h316 h h0 h4 (by rw [← hJ, ← hK, ← hM]; exact hg)
  have hMJ : M ≤ 5 / 64 * J := by
    rw [hJ, hM]; exact real_MJ h h0 h316
  have hprod : J * (α * β) ≤ M := by
    by_contra hc
    push Not at hc
    have h1 : α * (J * α + K - J * β) < 0 := by
      have : α * (J * α + K - J * β) = J * α ^ 2 + K * α - J * (α * β) := by ring
      rw [this]; linarith
    have h2 : β * (J * β - K - J * α) < 0 := by
      have : β * (J * β - K - J * α) = J * β ^ 2 - K * β - J * (α * β) := by ring
      rw [this]; linarith
    have h3 : J * α + K - J * β < 0 := by
      by_contra h3; push Not at h3
      linarith [mul_nonneg hα0 h3]
    have h5 : J * β - K - J * α < 0 := by
      by_contra h3; push Not at h3
      linarith [mul_nonneg hβ h3]
    linarith
  by_contra hc
  push Not at hc
  have := mul_pos hJ0 (by linarith : (0:ℝ) < α * β - 5 / 64)
  linarith

theorem mono_aux (E E' n t t' Cc D : ℝ) (hE : 0 ≤ E) (hEE : E ≤ E') (hnt : 0 ≤ n + t)
    (htt : t ≤ t') (hC : 0 ≤ Cc) (hD : 0 ≤ D) :
    E * (Cc * (n + t) + D * E) ≤ E' * (Cc * (n + t') + D * E') := by
  apply mul_le_mul hEE _ _ (hE.trans hEE)
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hC)
      (mul_le_mul_of_nonneg_left hEE hD)
  · exact add_nonneg (mul_nonneg hC hnt) (mul_nonneg hD hE)

theorem norm_sum_chi_le (k : ZMod p) (X : Finset (ZMod p)) : ‖∑ x ∈ X, chi k x‖ ≤ X.card := by
  calc ‖∑ x ∈ X, chi k x‖ ≤ ∑ x ∈ X, ‖chi k x‖ := norm_sum_le _ _
    _ = X.card := by simp [norm_chi]

/-- The note's (9): `αβ ≤ 5/64`. -/
theorem cov_prod (k : ZMod p) (X Y S : Finset (ZMod p)) (hS : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ S)
    (hX : X.Nonempty) (hY : Y.Nonempty) (ω : ℂ) (hω : ‖ω‖ = 1) (Δ : ℝ)
    (hΔ : Δ = ∑ z ∈ S, (1 - (ω * chi k z).re))
    (hΔX : Δ ≤ 17 / 16 * X.card) (hΔY : Δ ≤ 17 / 16 * Y.card)
    (h : ℝ) (h0 : 0 ≤ h) (good : Good k X Y h) :
    ‖∑ x ∈ X, chi k x‖ * ‖∑ y ∈ Y, chi k y‖ ≤ 5 / 64 * (X.card * Y.card) := by
  obtain ⟨⟨μ, hμ, hμn⟩, hb, hc⟩ := good
  set Xh := ∑ x ∈ X, chi k x with hXh
  set Yh := ∑ y ∈ Y, chi k y with hYh
  have hnX : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hnY : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hXle : ‖Xh‖ ≤ X.card := norm_sum_chi_le k X
  have hYle : ‖Yh‖ ≤ Y.card := norm_sum_chi_le k Y
  by_cases hX0 : Xh = 0
  · rw [hX0, norm_zero, zero_mul]; positivity
  have hXpos : 0 < ‖Xh‖ := norm_pos_iff.mpr hX0
  -- second inequality: `U = Y`, `V = X`
  obtain ⟨hm1, hE0, hII⟩ := cov_core k Y X S (fun y hy x hx => by rw [add_comm]; exact hS x hx y hy)
    ω hω μ hμ _ Yh rfl hYh Δ _ _ hΔ rfl rfl
  rw [hμn] at hm1 hII
  set t := (ω * (∑ y ∈ X, (μ y : ℂ) * chi k y) * Yh).re with ht
  have htabs : |t| ≤ h * ‖Yh‖ := by
    have := Complex.abs_re_le_norm (ω * (∑ y ∈ X, (μ y : ℂ) * chi k y) * Yh)
    rwa [norm_mul, norm_mul, hω, hμn, one_mul] at this
  rw [abs_le] at htabs
  have hC0 : 0 ≤ 1 - h ^ 2 := by nlinarith
  have hII' := hII.trans (mono_aux _ ((Y.card : ℝ) / 16 + h * ‖Yh‖) _ _ (h * ‖Yh‖) _ _ hE0
    (by linarith [htabs.2]) (by nlinarith [htabs.1]) htabs.2 hC0 (sq_nonneg (1 + h)))
  -- first inequality: `U = X`, `V = Y`
  set tgt : ℂ := -(h : ℂ) * (starRingEnd ℂ) (ω * Xh) / (‖Xh‖ : ℂ) with htgt
  have htn : ‖tgt‖ = h := by
    rw [htgt, norm_div, norm_mul, norm_neg, RCLike.norm_conj, norm_mul, hω, one_mul,
      Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_of_nonneg h0]
    field_simp
  obtain ⟨ν, hν, hνt⟩ := hc tgt htn
  obtain ⟨_, hE0', hI⟩ := cov_core k X Y S hS ω hω ν hν tgt Xh hνt.symm hXh Δ _ _ hΔ rfl rfl
  have ht' : (ω * tgt * Xh).re = -(h * ‖Xh‖) := by
    have hne : (‖Xh‖ : ℂ) ≠ 0 := by exact_mod_cast hXpos.ne'
    have e : ω * tgt * Xh = ((-(h * ‖Xh‖) : ℝ) : ℂ) := by
      have e2 : (starRingEnd ℂ) (ω * Xh) * (ω * Xh) = ((‖Xh‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.conj_mul', norm_mul, hω, one_mul]
      rw [htgt]
      push_cast
      field_simp
      linear_combination (-(h : ℂ)) * e2
    rw [e, Complex.ofReal_re]
  rw [htn, ht'] at hI
  rw [ht'] at hE0'
  have hI' := hI.trans (mono_aux _ ((X.card : ℝ) / 16 - h * ‖Xh‖) _ _ (-(h * ‖Xh‖)) _ _ hE0'
    (by linarith) (by nlinarith) le_rfl hC0 (sq_nonneg (1 + h)))
  -- normalise
  obtain ⟨α, hα⟩ : ∃ α : ℝ, ‖Xh‖ = α * X.card := ⟨‖Xh‖ / X.card, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, ‖Yh‖ = β * Y.card := ⟨‖Yh‖ / Y.card, by field_simp⟩
  rw [hα] at hI' hE0' hb
  rw [hβ] at hII'
  have hβ0 : 0 ≤ β := by
    have : 0 ≤ β * Y.card := by rw [← hβ]; exact norm_nonneg _
    by_contra hc; push Not at hc
    nlinarith [mul_pos_of_neg_of_neg hc (by linarith : -(Y.card : ℝ) < 0)]
  have hhα : h ≤ α := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (by linarith : 0 < h - α) hnX]
  have hx : h * α ≤ 1 / 16 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (by linarith : 0 < h * α - 1 / 16) hnX]
  have hsqX : (0 : ℝ) < (X.card : ℝ) ^ 2 := by positivity
  have hsqY : (0 : ℝ) < (Y.card : ℝ) ^ 2 := by positivity
  have I2 : (1 - h ^ 2) ^ 2 * α ^ 2 ≤
      (1 / 16 - h * α) * ((1 - h ^ 2) * (1 - h * α) + (1 + h) ^ 2 * (1 / 16 - h * α)) := by
    refine le_of_mul_le_mul_left ?_ hsqX
    calc (X.card : ℝ) ^ 2 * ((1 - h ^ 2) ^ 2 * α ^ 2)
        = (1 - h ^ 2) ^ 2 * (α * X.card) ^ 2 := by ring
      _ ≤ _ := hI'
      _ = _ := by ring
  have II2 : (1 - h ^ 2) ^ 2 * β ^ 2 ≤
      (1 / 16 + h * β) * ((1 - h ^ 2) * (1 + h * β) + (1 + h) ^ 2 * (1 / 16 + h * β)) := by
    refine le_of_mul_le_mul_left ?_ hsqY
    calc (Y.card : ℝ) ^ 2 * ((1 - h ^ 2) ^ 2 * β ^ 2)
        = (1 - h ^ 2) ^ 2 * (β * Y.card) ^ 2 := by ring
      _ ≤ _ := hII'
      _ = _ := by ring
  have := real_prod h α β h0 hhα hx hβ0 I2 II2
  rw [hα, hβ]
  have h3 := mul_le_mul_of_nonneg_right this (mul_pos hnX hnY).le
  linarith

/-! ## Representation counts -/

theorem trunc_sq (r a : ℕ) (hr : r ≤ a) : ∀ k, k ≤ a →
    (r - (a - k)) ^ 2 = (r - (a - k)) + 2 * ∑ i ∈ Finset.range k, (r - (a - i)) := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.sub_eq_zero_of_le hr]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    have hcase : (r - (a - (k + 1)) = r - (a - k) + 1) ∨
        (r - (a - (k + 1)) = 0 ∧ r - (a - k) = 0) := by omega
    rcases hcase with h1 | ⟨h1, h2⟩
    · rw [h1]; nlinarith
    · rw [h1]; rw [h2] at ih' ⊢; rw [add_zero]; exact ih'

theorem sum_trunc_le (A B : Finset (ZMod p)) (hA : A.Nonempty) (hab : A.card ≤ B.card)
    (hp : A.card + B.card ≤ p) (i : ℕ) (hi : i < A.card) :
    (∑ z : ZMod p, ((repCount B A z - (A.card - i) : ℕ) : ℝ)) ≤
      i * ((B.card : ℝ) - A.card + i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have : ∀ z : ZMod p, ((repCount B A z - (A.card - 0) : ℕ) : ℝ) = 0 := fun z => by
      have := repCount_le_right B A z
      have h : repCount B A z - (A.card - 0) = 0 := by omega
      rw [h]; simp
    rw [Finset.sum_congr rfl (fun z _ => this z)]; simp
  have hj := pollard_min B A hA hab (by omega) (A.card - i) (by omega) (by omega)
  have hsum := sum_repCount B A
  have hpt : ∀ z : ZMod p, ((repCount B A z - (A.card - i) : ℕ) : ℝ) =
      (repCount B A z : ℝ) - (min (A.card - i) (repCount B A z) : ℕ) := by
    intro z
    have : repCount B A z = (repCount B A z - (A.card - i)) + min (A.card - i) (repCount B A z) := by
      omega
    have h2 : (repCount B A z : ℝ) = ((repCount B A z - (A.card - i) : ℕ) : ℝ) +
        (min (A.card - i) (repCount B A z) : ℕ) := by exact_mod_cast this
    linarith
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ z : ZMod p, (repCount B A z : ℝ)) = (B.card : ℝ) * A.card := by exact_mod_cast hsum
  have h2 : (((A.card - i) * (B.card + A.card - (A.card - i)) : ℕ) : ℝ) ≤
      ∑ z : ZMod p, ((min (A.card - i) (repCount B A z) : ℕ) : ℝ) := by exact_mod_cast hj
  have h3 : (((A.card - i) * (B.card + A.card - (A.card - i)) : ℕ) : ℝ) =
      ((A.card : ℝ) - i) * ((B.card : ℝ) + i) := by
    have e : B.card + A.card - (A.card - i) = B.card + i := by omega
    rw [e]; push_cast [Nat.cast_sub hi.le]; ring
  rw [h1]
  rw [h3] at h2
  nlinarith

theorem sum_i_closed (d : ℝ) (k : ℕ) : (k : ℝ) * (d + k) + 2 * ∑ i ∈ Finset.range k, (i : ℝ) * (d + i)
    = d * k ^ 2 + (2 * (k : ℝ) ^ 3 + k) / 3 := by
  have : ∀ k : ℕ, ∑ i ∈ Finset.range k, (i : ℝ) * (d + i) =
      d * k * (k - 1) / 2 + ((k : ℝ) - 1) * k * (2 * k - 1) / 6 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [this]; ring

/-- The note's (10). -/
theorem sum_trunc_sq_le (A B : Finset (ZMod p)) (hA : A.Nonempty) (hab : A.card ≤ B.card)
    (hp : A.card + B.card ≤ p) (k : ℕ) (hk : k < A.card) :
    (∑ z : ZMod p, ((repCount B A z - (A.card - k) : ℕ) : ℝ) ^ 2) ≤
      ((B.card : ℝ) - A.card) * k ^ 2 + (2 * (k : ℝ) ^ 3 + k) / 3 := by
  have hpt : ∀ z : ZMod p, ((repCount B A z - (A.card - k) : ℕ) : ℝ) ^ 2 =
      ((repCount B A z - (A.card - k) : ℕ) : ℝ) +
        2 * ∑ i ∈ Finset.range k, ((repCount B A z - (A.card - i) : ℕ) : ℝ) := by
    intro z
    have := trunc_sq (repCount B A z) A.card (repCount_le_right B A z) k hk.le
    exact_mod_cast this
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, ← sum_i_closed]
  have h1 := sum_trunc_le A B hA hab hp k hk
  have h2 : ∑ i ∈ Finset.range k, ∑ z : ZMod p, ((repCount B A z - (A.card - i) : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range k, (i : ℝ) * ((B.card : ℝ) - A.card + i) :=
    Finset.sum_le_sum fun i hi =>
      sum_trunc_le A B hA hab hp i ((Finset.mem_range.mp hi).trans hk)
  linarith

theorem chi_two (k z : ZMod p) : chi (2 * k) z = chi k z * chi k z := by
  unfold chi
  rw [← AddChar.map_add_eq_mul]; congr 1; ring

/-- The note's (4), as an identity. -/
theorem sum_w_sq (k : ZMod p) (S : Finset (ZMod p)) (ω : ℂ) (hω : ‖ω‖ = 1) :
    ∑ z ∈ S, (1 - (ω * chi k z).re) ^ 2 = 3 / 2 * S.card - 2 * (ω * ∑ z ∈ S, chi k z).re
      + 1 / 2 * (ω ^ 2 * ∑ z ∈ S, chi (2 * k) z).re := by
  have hpt : ∀ z, (1 - (ω * chi k z).re) ^ 2 = 3 / 2 - 2 * (ω * chi k z).re
      + 1 / 2 * (ω ^ 2 * chi (2 * k) z).re := by
    intro z
    have h1 : ‖ω * chi k z‖ = 1 := by rw [norm_mul, hω, norm_chi, one_mul]
    have h2 : (ω * chi k z).re ^ 2 + (ω * chi k z).im ^ 2 = 1 := by
      have := Complex.sq_norm (ω * chi k z)
      rw [h1, Complex.normSq_apply] at this
      linarith
    have h3 : ω ^ 2 * chi (2 * k) z = (ω * chi k z) * (ω * chi k z) := by rw [chi_two]; ring
    have h4 : ((ω * chi k z) * (ω * chi k z)).re =
        (ω * chi k z).re ^ 2 - (ω * chi k z).im ^ 2 := by rw [Complex.mul_re]; ring
    rw [h3, h4]
    nlinarith
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum, ← Complex.re_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

theorem repCount_eq_zero (A B : Finset (ZMod p)) (z : ZMod p) (hz : z ∉ A + B) :
    repCount B A z = 0 := by
  unfold repCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨u, v⟩ huv
  rw [Finset.mem_product] at huv
  intro h
  apply hz
  have h5 : v + u ∈ A + B := Finset.add_mem_add huv.2 huv.1
  rw [add_comm v u] at h5
  rw [← h]; exact h5

theorem sum_repCount_mul (A B : Finset (ZMod p)) (w : ZMod p → ℝ) :
    ∑ z ∈ A + B, (repCount B A z : ℝ) * w z = ∑ x ∈ A, ∑ y ∈ B, w (x + y) := by
  classical
  rw [Finset.sum_subset (Finset.subset_univ (A + B)) (fun z _ hz => by
    rw [repCount_eq_zero A B z hz]; simp)]
  simp_rw [repCount_eq_sum]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := A)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [add_comm]

/-! ## Final numerics and assembly -/

theorem num_even (κ d : ℝ) (hκ : 2 ≤ κ) (hd : 0 ≤ d) :
    51 / 32 * (2 * κ) * (d * κ ^ 2 + (2 * κ ^ 3 + κ) / 3) < (κ * (59 * d + 50 * κ) / 32) ^ 2 := by
  have h1 : 0 ≤ d * κ ^ 3 := by positivity
  have h2 : 0 ≤ d ^ 2 * κ ^ 2 := by positivity
  have h3 : 4 * κ ^ 2 ≤ κ ^ 4 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ κ - 2) (by linarith : (0:ℝ) ≤ κ + 2), sq_nonneg κ]
  have h4 : 0 < κ ^ 2 := by positivity
  nlinarith

theorem num_odd (κ d : ℝ) (hκ : 2 ≤ κ) (hd : 0 ≤ d) :
    51 / 32 * (2 * κ + 1) * (d * κ ^ 2 + (2 * κ ^ 3 + κ) / 3) <
      ((2 * κ + 1) * (59 * d + 50 * κ - 9) / 64) ^ 2 := by
  have hp : 0 < 2 * κ + 1 := by linarith
  have key : 51 / 32 * (d * κ ^ 2 + (2 * κ ^ 3 + κ) / 3) <
      (2 * κ + 1) * (59 * d + 50 * κ - 9) ^ 2 / 4096 := by
    have h1 : 0 ≤ d * κ ^ 2 := by positivity
    have h2 : 0 ≤ d ^ 2 * κ := by positivity
    have h3 : 0 ≤ d * κ := by positivity
    have h5 : 0 ≤ d ^ 2 := by positivity
    have h6 : 0 ≤ (κ - 2) * κ ^ 2 := by positivity
    have h7 : 0 ≤ (κ - 2) * κ := by nlinarith
    have h8 : 0 ≤ d * (κ - 2) := by nlinarith
    have h9 : 0 ≤ d * κ * (κ - 2) := by nlinarith
    nlinarith
  have := mul_lt_mul_of_pos_left key hp
  nlinarith

theorem final_num (a b kk : ℕ) (ha : 4 ≤ a) (hab : a ≤ b) (hk : kk = a / 2) (Δ Q N : ℝ)
    (hΔ : Δ ≤ 17 / 16 * a) (_hQ0 : 0 ≤ Q)
    (hN : N = ((b : ℝ) - a) * kk ^ 2 + (2 * (kk : ℝ) ^ 3 + kk) / 3)
    (hQ : Q ^ 2 ≤ N * (3 / 2 * Δ))
    (hmain : 59 / 64 * ((a : ℝ) * b) ≤ ((a : ℝ) - kk) * Δ + Q) : False := by
  have hk2 : 2 ≤ kk := by omega
  have hκ : (2 : ℝ) ≤ kk := by exact_mod_cast hk2
  have hd : (0 : ℝ) ≤ (b : ℝ) - a := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hapos : (0 : ℝ) < a := by
    have : (4 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hka : (kk : ℝ) ≤ a := by
    have : kk ≤ a := by omega
    exact_mod_cast this
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have h1 : Q ^ 2 ≤ 51 / 32 * a * N := by nlinarith [mul_le_mul_of_nonneg_left hΔ hN0]
  have h2 : 59 / 64 * ((a : ℝ) * b) - 17 / 16 * a * ((a : ℝ) - kk) ≤ Q := by
    nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ (a : ℝ) - kk)]
  have hcase : a = 2 * kk ∨ a = 2 * kk + 1 := by omega
  obtain ⟨d, hd'⟩ : ∃ d : ℝ, d = (b : ℝ) - a := ⟨_, rfl⟩
  have hb : (b : ℝ) = a + d := by rw [hd']; ring
  rw [← hd'] at hN hd
  rcases hcase with hc | hc
  · have hc' : (a : ℝ) = 2 * kk := by exact_mod_cast hc
    rw [hb, hc'] at h2
    rw [hc', hN] at h1
    have h3 := num_even kk d hκ hd
    have h4 : (0 : ℝ) < kk * (59 * d + 50 * kk) / 32 := by positivity
    have h5 : kk * (59 * d + 50 * kk) / 32 ≤ Q := by linarith
    have h6 := pow_le_pow_left₀ h4.le h5 2
    linarith
  · have hc' : (a : ℝ) = 2 * kk + 1 := by exact_mod_cast hc
    rw [hb, hc'] at h2
    rw [hc', hN] at h1
    have h3 := num_odd kk d hκ hd
    have h4 : (0 : ℝ) < (2 * kk + 1) * (59 * d + 50 * kk - 9) / 64 := by
      have : (0 : ℝ) < 59 * d + 50 * kk - 9 := by linarith
      positivity
    have h5 : (2 * kk + 1) * (59 * d + 50 * kk - 9) / 64 ≤ Q := by linarith
    have h6 := pow_le_pow_left₀ h4.le h5 2
    linarith

theorem Extremal.card_facts {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (K : KnownSmallExcess p) :
    4 ≤ A.card ∧ A.card + B.card + 1 ≤ p ∧ A.card + B.card + 1 ≤ (A + B).card := by
  have hr := h.one_le_trioR K
  obtain ⟨hA, hB, hC, hav, cA, cB, cC⟩ := h.bad.1
  have d0 := delta_nonneg (trioR A B C) A B C
  have hcard := h.card_add
  have hc : 1 ≤ C.card := hC.card_pos
  have hrr : trioR A B C = (p : ℤ) - A.card - B.card - C.card := rfl
  refine ⟨by omega, by omega, by omega⟩

/-- The bound for a character at which `|Ŝ|` does not increase on doubling the frequency. -/
theorem Extremal.cov_max {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (P : Prop211 p) (K : KnownSmallExcess p) (hab : A.card ≤ B.card)
    (k : ZMod p) (hk : k ≠ 0)
    (hmax : ‖∑ z ∈ A + B, chi (2 * k) z‖ ≤ ‖∑ z ∈ A + B, chi k z‖) :
    ‖∑ z ∈ A + B, chi k z‖ < ((A + B).card : ℝ) - 17 / 16 * A.card := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨ha4, hp, hs⟩ := h.card_facts K
  have hAne : A.Nonempty := h.bad.1.1
  have hBne : B.Nonempty := h.bad.1.2.1
  have ha4' : (4 : ℝ) ≤ A.card := by exact_mod_cast ha4
  have hab' : (A.card : ℝ) ≤ B.card := by exact_mod_cast hab
  have hs' : (A.card : ℝ) + B.card + 1 ≤ (A + B).card := by exact_mod_cast hs
  set T := ∑ z ∈ A + B, chi k z with hT
  have hTpos : 0 < ‖T‖ := by linarith
  set ω : ℂ := (starRingEnd ℂ) T / (‖T‖ : ℂ) with hωdef
  have hω : ‖ω‖ = 1 := by
    rw [hωdef, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self hTpos.ne'
  set Δ : ℝ := (A + B).card - ‖T‖ with hΔdef
  have hωT : ω * T = (‖T‖ : ℂ) := by
    rw [hωdef, div_mul_eq_mul_div, Complex.conj_mul']
    have : (‖T‖ : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
    field_simp
  have hΔ : Δ = ∑ z ∈ A + B, (1 - (ω * chi k z).re) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Complex.re_sum,
      ← Finset.mul_sum, ← hT, hωT, Complex.ofReal_re]
  have hΔA : Δ ≤ 17 / 16 * A.card := by rw [hΔdef]; linarith
  have hΔB : Δ ≤ 17 / 16 * B.card := by linarith
  -- (9)
  have h9 : ‖∑ x ∈ A, chi k x‖ * ‖∑ y ∈ B, chi k y‖ ≤ 5 / 64 * ((A.card : ℝ) * B.card) := by
    obtain ⟨r0, hr0, hgood | hgood⟩ := h.geom P k hk
    · exact cov_prod k A B (A + B) (fun x hx y hy => Finset.add_mem_add hx hy) hAne hBne ω hω Δ hΔ
        hΔA hΔB r0 hr0 hgood
    · have := cov_prod k B A (A + B) (fun y hy x hx => by
        rw [add_comm y x]; exact Finset.add_mem_add hx hy) hBne hAne ω hω Δ hΔ hΔB hΔA r0 hr0 hgood
      linarith
  -- (4)
  set w : ZMod p → ℝ := fun z => 1 - (ω * chi k z).re with hw
  have hw0 : ∀ z, 0 ≤ w z := fun z => by
    simp only [hw]; linarith [re_mul_chi_le_one ω hω k z]
  have h4 : ∑ z ∈ A + B, w z ^ 2 ≤ 3 / 2 * Δ := by
    have e := sum_w_sq k (A + B) ω hω
    rw [← hT, hωT, Complex.ofReal_re] at e
    have h1 : (ω ^ 2 * ∑ z ∈ A + B, chi (2 * k) z).re ≤ ‖T‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_pow, hω, one_pow, one_mul]
      exact hmax
    simp only [hw]
    rw [e, hΔdef]; linarith
  -- representation counts
  set kk := A.card / 2 with hkk
  have hkklt : kk < A.card := by omega
  set mm : ZMod p → ℝ := fun z => ((repCount B A z - (A.card - kk) : ℕ) : ℝ) with hmm
  set Q := ∑ z ∈ A + B, mm z * w z with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun z _ => mul_nonneg (Nat.cast_nonneg _) (hw0 z)
  set N : ℝ := ((B.card : ℝ) - A.card) * kk ^ 2 + (2 * (kk : ℝ) ^ 3 + kk) / 3 with hN
  have hm2 : ∑ z ∈ A + B, mm z ^ 2 ≤ N := by
    refine le_trans ?_ (sum_trunc_sq_le A B hAne hab (by omega) kk hkklt)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => sq_nonneg _)
  have hQ2 : Q ^ 2 ≤ N * (3 / 2 * Δ) := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq (A + B) mm w).trans ?_
    exact mul_le_mul hm2 h4 (Finset.sum_nonneg fun z _ => sq_nonneg _)
      ((Finset.sum_nonneg fun z _ => sq_nonneg _).trans hm2)
  have hrep : ∑ z ∈ A + B, (repCount B A z : ℝ) * w z ≤ ((A.card : ℝ) - kk) * Δ + Q := by
    rw [hΔ, Finset.mul_sum, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 : repCount B A z ≤ (A.card - kk) + (repCount B A z - (A.card - kk)) := by omega
    have h2 : (repCount B A z : ℝ) ≤ ((A.card : ℝ) - kk) + mm z := by
      have : ((A.card - kk : ℕ) : ℝ) = (A.card : ℝ) - kk := by
        rw [Nat.cast_sub hkklt.le]
      rw [← this]; simp only [hmm]; exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right h2 (hw0 z)
    simp only [hw] at this ⊢
    linarith
  have hlow : (A.card : ℝ) * B.card - ‖∑ x ∈ A, chi k x‖ * ‖∑ y ∈ B, chi k y‖ ≤
      ∑ z ∈ A + B, (repCount B A z : ℝ) * w z := by
    rw [sum_repCount_mul A B w]
    have e : ∑ x ∈ A, ∑ y ∈ B, w (x + y) =
        (A.card : ℝ) * B.card - (ω * ((∑ x ∈ A, chi k x) * ∑ y ∈ B, chi k y)).re := by
      have e2 : (ω * ((∑ x ∈ A, chi k x) * ∑ y ∈ B, chi k y)).re =
          ∑ x ∈ A, ∑ y ∈ B, (ω * chi k (x + y)).re := by
        rw [Finset.sum_mul_sum, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [chi_add]
      simp only [hw]
      simp_rw [Finset.sum_sub_distrib]
      rw [e2]
      simp
    rw [e]
    have := Complex.re_le_norm (ω * ((∑ x ∈ A, chi k x) * ∑ y ∈ B, chi k y))
    rw [norm_mul, norm_mul, hω, one_mul] at this
    linarith
  exact final_num A.card B.card kk ha4 hab hkk Δ Q N hΔA hQ0 hN hQ2 (by linarith)

theorem Extremal.spectral_covariance {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (P : Prop211 p) (K : KnownSmallExcess p) (hab : A.card ≤ B.card) (hbc : B.card ≤ C.card)
    (k : ZMod p) (hk : k ≠ 0) :
    ‖∑ z ∈ A + B, chi k z‖ < ((A + B).card : ℝ) - 17 / 16 * A.card := by
  classical
  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (ZMod p)).filter (fun j => j ≠ 0))
    (fun j => ‖∑ z ∈ A + B, chi j z‖) ⟨k, by simp [hk]⟩
  have hk0' : k0 ≠ 0 := (Finset.mem_filter.mp hk0).2
  obtain ⟨ha4, hp, _⟩ := h.card_facts K
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have h2k : 2 * k0 ≠ 0 := mul_ne_zero h2 hk0'
  have := h.cov_max P K hab k0 hk0' (hmax (2 * k0) (by simp [h2k]))
  exact (hmax k (by simp [hk])).trans_lt this

end LowDensity

#print axioms LowDensity.Extremal.spectral_covariance
