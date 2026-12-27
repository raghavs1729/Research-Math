import P.Fuchs.Series
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# M4 piece 1: local Frobenius solutions (B2.3b; unitarytest.md l.56–77)

Source: geometry/unitarytest.md l.65–77: "in each local parameter the logarithmic equation has
holomorphic coefficient `C(ξ)` … For a column of exponent `e` start with an eigenvector of that
eigenvalue. In degree `n > 0` the next coefficient is obtained by applying `((e+n)I − C(0))⁻¹` to the
sum of the earlier coefficients multiplied by the corresponding positive-degree coefficients of `C`.
These inverses exist and are bounded in norm by `c/n`. The resulting power series converges."

The multivalued solution `ξ^e Y(ξ)` of `ξ Φ' = C(ξ) Φ` is encoded by its holomorphic factor `Y`:
`ξ^e Y` solves the equation iff `ξ Y' + e Y = C(ξ) Y`.

* `exists_frobenius_solution`: `C` holomorphic on the disc `|ξ| < R` (entrywise), `C(0) v = e v`,
  `det((e+k)I − C(0)) ≠ 0` for all integers `k ≥ 1` (non-resonance) ⇒ a holomorphic `Y` on the
  **whole** disc with `Y(0) = v` and `ξ Y' + e Y = C Y`. (The full radius is used by piece 2.)
* `nonresonant_of_upperTriangular`, `nonresonant_of_lowerTriangular`: for a triangular `C(0)` whose
  diagonal lies in an interval of length `< 1`, every diagonal entry `e` is non-resonant
  (unitarytest.md l.67–68; upper at `0` with `H₀`, lower at `∞` with `−H_∞`).
* `exists_solution_ball`: the regular case `Y' = A Y` on a disc (special case `e = 0`,
  `C(ξ) = ξ A(ξ)`), with the full radius.
-/

open Matrix Metric Set Filter Topology

namespace Fuchs

variable {n : ℕ}

/-- Frobenius solution with the full radius of the coefficient. -/
theorem exists_frobenius_solution {R : ℝ} (_hR : 0 < R) (C : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, DifferentiableOn ℂ (fun ξ => C ξ i j) (ball 0 R))
    {e : ℂ} {v : Fin n → ℂ} (hv : C 0 *ᵥ v = e • v)
    (hres : ∀ k : ℕ, 0 < k → ((e + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - C 0).det ≠ 0) :
    ∃ Y : ℂ → Fin n → ℂ, DifferentiableOn ℂ Y (ball 0 R) ∧ Y 0 = v ∧
      ∀ ξ ∈ ball (0 : ℂ) R, ξ • deriv Y ξ + e • Y ξ = C ξ *ᵥ Y ξ := by
  set c := tcoeff C
  have hc0 : c 0 = C 0 := tcoeff_zero C
  have hv' : c 0 *ᵥ v = e • v := by rw [hc0]; exact hv
  have hres' : ∀ k : ℕ, 0 < k → ((e + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - c 0).det ≠ 0 := by
    rw [hc0]; exact hres
  set y := fcoeff c e v
  set Y : ℂ → Fin n → ℂ := fun ξ => ∑' m, ξ ^ m • y m
  -- everything happens on a disc `|z| < t'` with `t' < t < s < R`
  have local_data : ∀ ξ ∈ ball (0 : ℂ) R, ∃ t' t s Mc D : ℝ, ‖ξ‖ < t' ∧ 0 < t' ∧ t' < t ∧
      t < s ∧ 0 < s ∧ 0 ≤ Mc ∧ (∀ k, mnorm (c k) ≤ Mc / s ^ k) ∧
      (∀ m, ‖y m‖ * t ^ m ≤ D) ∧ s < R := by
    intro ξ hξ
    rw [mem_ball_zero_iff] at hξ
    obtain ⟨t', h1, h2⟩ := exists_between hξ
    obtain ⟨t, h3, h4⟩ := exists_between h2
    obtain ⟨s, h5, h6⟩ := exists_between h4
    have ht' : 0 < t' := (norm_nonneg ξ).trans_lt h1
    obtain ⟨Mc, hMc, hc⟩ := tcoeff_bound hC (ht'.trans (h3.trans h5)) h6
    obtain ⟨D, hD⟩ := fcoeff_growth c hv' hres' (ht'.trans (h3.trans h5)) hMc hc
      (ht'.trans h3) h5
    exact ⟨t', t, s, Mc, D, h1, ht', h3, h5, ht'.trans (h3.trans h5), hMc, hc, hD, h6⟩
  have key : ∀ ξ ∈ ball (0 : ℂ) R, HasSum (fun m => ξ ^ m • y m) (Y ξ) ∧
      HasDerivAt Y (∑' m : ℕ, ((m : ℂ) * ξ ^ (m - 1)) • y m) ξ ∧
      HasSum (fun m : ℕ => ((m : ℂ) * ξ ^ (m - 1)) • y m) (∑' m : ℕ, ((m : ℂ) * ξ ^ (m - 1)) • y m) ∧
      ∀ i l, Summable fun k => ‖ξ ^ k * c k i l‖ := by
    intro ξ hξ
    obtain ⟨t', t, s, Mc, D, hξt', ht', ht't, hts, hs, hMc, hc, hD, -⟩ := local_data ξ hξ
    have ht : 0 < t := ht'.trans ht't
    have hyb : ∀ m, ‖y m‖ ≤ D / t ^ m := fun m => (le_div_iff₀ (by positivity)).mpr (hD m)
    have hr : ‖t' / t‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact (div_lt_one ht).mpr ht't
    have b1 : ∀ z : ℂ, ‖z‖ < t' → ∀ m, ‖z ^ m • y m‖ ≤ D * (t' / t) ^ m := by
      intro z hz m
      rw [norm_smul, norm_pow, div_pow]
      calc ‖z‖ ^ m * ‖y m‖ ≤ t' ^ m * (D / t ^ m) := by
            gcongr; exact hyb m
        _ = D * (t' ^ m / t ^ m) := by ring
    set u : ℕ → ℝ := fun m => D / t' * ((m : ℝ) ^ 1 * (t' / t) ^ m)
    have hu : Summable u := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left _
    have b2 : ∀ z : ℂ, ‖z‖ < t' → ∀ m : ℕ, ‖((m : ℂ) * z ^ (m - 1)) • y m‖ ≤ u m := by
      intro z hz m
      cases m with
      | zero => simp [u]
      | succ m =>
        rw [norm_smul, norm_mul, norm_pow, Complex.norm_natCast, Nat.add_sub_cancel]
        calc ((m + 1 : ℕ) : ℝ) * ‖z‖ ^ m * ‖y (m + 1)‖
            ≤ ((m + 1 : ℕ) : ℝ) * t' ^ m * (D / t ^ (m + 1)) := by
              gcongr; exact hyb _
          _ = u (m + 1) := by
              simp only [u]; have := ht.ne'; have := ht'.ne'; rw [div_pow]; field_simp; ring
    have hpre : IsPreconnected (ball (0 : ℂ) t') := (convex_ball 0 t').isPreconnected
    have hS1 : Summable fun m => ξ ^ m • y m :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity)
        ((div_lt_one ht).mpr ht't)).mul_left D)
        (b1 ξ hξt')
    have hS2 : Summable fun m : ℕ => ((m : ℂ) * ξ ^ (m - 1)) • y m :=
      Summable.of_norm_bounded hu (b2 ξ hξt')
    refine ⟨hS1.hasSum, ?_, hS2.hasSum, fun i l => ?_⟩
    · show HasDerivAt (fun z => ∑' m : ℕ, z ^ m • y m) _ ξ
      refine hasDerivAt_tsum_of_isPreconnected (g := fun (m : ℕ) (z : ℂ) => z ^ m • y m)
        (g' := fun (m : ℕ) (z : ℂ) => ((m : ℂ) * z ^ (m - 1)) • y m) hu isOpen_ball hpre
        (fun m z _ => (hasDerivAt_pow m z).smul_const (y m))
        (fun m z hz => b2 z (mem_ball_zero_iff.mp hz) m) (mem_ball_self ht') ?_
        (mem_ball_zero_iff.mpr hξt')
      exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity)
        ((div_lt_one ht).mpr ht't)).mul_left D)
        (b1 0 (by simpa using ht'))
    · have hq : ‖ξ‖ / s < 1 := (div_lt_one hs).mpr (hξt'.trans (ht't.trans hts))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by positivity) hq).mul_left Mc)
      rw [norm_mul, norm_pow, div_pow]
      have hk : ‖c k i l‖ ≤ mnorm (c k) :=
        (Finset.single_le_sum (f := fun j => ‖c k i j‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖c k i j‖)
            (fun _ _ => by positivity) (Finset.mem_univ i))
      calc ‖ξ‖ ^ k * ‖c k i l‖ ≤ ‖ξ‖ ^ k * (Mc / s ^ k) := by gcongr; exact hk.trans (hc k)
        _ = Mc * (‖ξ‖ ^ k / s ^ k) := by ring
  refine ⟨Y, fun ξ hξ => (key ξ hξ).2.1.differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · simp only [Y]
    rw [tsum_eq_single 0 (fun m hm => by simp [zero_pow hm])]
    simp [y, fcoeff]
  intro ξ hξ
  obtain ⟨hY, hd, hd', hcs⟩ := key ξ hξ
  rw [hd.deriv]
  -- the left side as a series
  have hL : HasSum (fun m => ξ ^ m • ∑ k ∈ Finset.range (m + 1), c (m - k) *ᵥ y k)
      (ξ • ∑' m : ℕ, ((m : ℂ) * ξ ^ (m - 1)) • y m + e • Y ξ) := by
    convert (hd'.const_smul ξ).add (hY.const_smul e) using 1
    ext1 m
    rw [← fcoeff_eq c hv' hres' m]
    cases m with
    | zero => simp [y]
    | succ m =>
      simp only [smul_smul, ← add_smul, Nat.add_sub_cancel]
      congr 1; push_cast; ring
  -- the right side as the same series (Cauchy product, componentwise)
  have hR : HasSum (fun m => ξ ^ m • ∑ k ∈ Finset.range (m + 1), c (m - k) *ᵥ y k)
      (C ξ *ᵥ Y ξ) := by
    refine Pi.hasSum.mpr fun i => ?_
    have hcomp : ∀ l, HasSum (fun m => ∑ k ∈ Finset.range (m + 1),
        (ξ ^ k * y k l) * (ξ ^ (m - k) * c (m - k) i l)) (Y ξ l * C ξ i l) := by
      intro l
      have hYl : HasSum (fun k => ξ ^ k * y k l) (Y ξ l) := by
        simpa using Pi.hasSum.mp hY l
      have hYn : Summable fun k => ‖ξ ^ k * y k l‖ := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          (hY.summable.norm)
        · rw [norm_smul, norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y k) l) (norm_nonneg _)
      have := hasSum_sum_range_mul_of_summable_norm hYn (hcs i l)
      rwa [hYl.tsum_eq, (hasSum_tcoeff hC hξ i l).tsum_eq] at this
    convert hasSum_sum (s := Finset.univ) fun l _ => hcomp l using 1
    · ext1 m
      simp only [Pi.smul_apply, Finset.sum_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have : ξ ^ m = ξ ^ k * ξ ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hkm]
      rw [this]; ring
    · simp only [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  exact hL.unique hR


/-- Non-resonance for an upper triangular leading matrix with spectrum in an interval of length
`< 1`. -/
theorem nonresonant_of_upperTriangular {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.BlockTriangular id)
    (hre : ∀ i j, |(M i i).re - (M j j).re| < 1) (i : Fin n) :
    ∀ k : ℕ, 0 < k → ((M i i + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det ≠ 0 := by
  intro k hk
  have hT : ((M i i + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - M).BlockTriangular id :=
    (blockTriangular_one.smul _).sub hM
  rw [det_of_isUpperTriangular hT, Finset.prod_ne_zero_iff]
  intro j _
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  intro h
  have hre' := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre'
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := hre i j
  rw [abs_lt] at this
  linarith

/-- The same for a lower triangular leading matrix (the chart at `∞`, where it is `−H_∞`). -/
theorem nonresonant_of_lowerTriangular {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsLowerTriangular)
    (hre : ∀ i j, |(M i i).re - (M j j).re| < 1) (i : Fin n) :
    ∀ k : ℕ, 0 < k → ((M i i + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det ≠ 0 := by
  intro k hk
  have hT : ((M i i + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - M).IsLowerTriangular :=
    (blockTriangular_one.smul _).sub hM
  rw [det_of_isLowerTriangular _ hT, Finset.prod_ne_zero_iff]
  intro j _
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  intro h
  have hre' := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre'
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := hre i j
  rw [abs_lt] at this
  linarith

/-- Regular case on a disc, full radius: `Y' = A Y`, `Y(z₀) = v`. -/
theorem exists_solution_ball {R : ℝ} (hR : 0 < R) {z₀ : ℂ} (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) (ball z₀ R)) (v : Fin n → ℂ) :
    ∃ Y : ℂ → Fin n → ℂ, DifferentiableOn ℂ Y (ball z₀ R) ∧ Y z₀ = v ∧
      ∀ z ∈ ball z₀ R, deriv Y z = A z *ᵥ Y z := by
  set C : ℂ → Matrix (Fin n) (Fin n) ℂ := fun ξ => ξ • A (z₀ + ξ)
  have hmaps : MapsTo (fun ξ : ℂ => z₀ + ξ) (ball 0 R) (ball z₀ R) := fun ξ hξ => by
    simpa [mem_ball_iff_norm] using hξ
  have hAt : ∀ i j, DifferentiableOn ℂ (fun ξ => A (z₀ + ξ) i j) (ball 0 R) := fun i j =>
    (hA i j).comp ((differentiable_const z₀).add differentiable_id).differentiableOn hmaps
  have hC : ∀ i j, DifferentiableOn ℂ (fun ξ => C ξ i j) (ball 0 R) := fun i j =>
    (differentiableOn_id.mul (hAt i j)).congr fun ξ _ => by simp [C]
  have hv : C 0 *ᵥ v = (0 : ℂ) • v := by simp [C]
  have hres : ∀ k : ℕ, 0 < k → (((0 : ℂ) + k) • (1 : Matrix (Fin n) (Fin n) ℂ) - C 0).det ≠ 0 := by
    intro k hk
    simp only [C, zero_smul, sub_zero, zero_add, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hk.ne')
  obtain ⟨Y₀, hY₀d, hY₀0, hY₀⟩ := exists_frobenius_solution hR C hC hv hres
  -- off `0`, the equation divides by `ξ`
  have heq : ∀ ξ ∈ ball (0 : ℂ) R, ξ ≠ 0 → deriv Y₀ ξ = A (z₀ + ξ) *ᵥ Y₀ ξ := by
    intro ξ hξ hne
    have := hY₀ ξ hξ
    rw [zero_smul, add_zero, smul_mulVec] at this
    exact smul_right_injective _ hne this
  -- at `0`, by continuity
  have hcont1 : ContinuousAt (deriv Y₀) 0 :=
    ((hY₀d.analyticOnNhd isOpen_ball).deriv 0 (mem_ball_self hR)).continuousAt
  have hcont2 : ContinuousAt (fun ξ => A (z₀ + ξ) *ᵥ Y₀ ξ) 0 := by
    refine continuousAt_pi.2 fun i => ?_
    simp only [mulVec, dotProduct]
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (((hAt i j).continuousOn.continuousAt (ball_mem_nhds 0 hR))).mul
      ((continuous_apply j).continuousAt.comp
        ((hY₀d.continuousOn.continuousAt (ball_mem_nhds 0 hR))))
  have heq0 : deriv Y₀ 0 = A (z₀ + 0) *ᵥ Y₀ 0 := by
    have h1 : Tendsto (deriv Y₀) (𝓝[≠] 0) (𝓝 (deriv Y₀ 0)) :=
      hcont1.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (deriv Y₀) (𝓝[≠] 0) (𝓝 (A (z₀ + 0) *ᵥ Y₀ 0)) := by
      refine (hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with ξ hξ hne
      exact (heq ξ hξ hne).symm
    exact tendsto_nhds_unique h1 h2
  refine ⟨fun z => Y₀ (z - z₀), ?_, by simpa using hY₀0, fun z hz => ?_⟩
  · refine hY₀d.comp (differentiable_id.sub_const z₀).differentiableOn fun z hz => ?_
    have : ‖z - z₀‖ < R := by rwa [mem_ball, dist_eq_norm] at hz
    simpa [mem_ball_iff_norm] using this
  · have hz' : z - z₀ ∈ ball (0 : ℂ) R := by
      have : ‖z - z₀‖ < R := by rwa [mem_ball, dist_eq_norm] at hz
      simpa [mem_ball_iff_norm] using this
    rw [deriv_comp_sub_const]
    by_cases hne : z - z₀ = 0
    · rw [hne, heq0, ← hne]; simp
    · rw [heq _ hz' hne]; simp


end Fuchs
