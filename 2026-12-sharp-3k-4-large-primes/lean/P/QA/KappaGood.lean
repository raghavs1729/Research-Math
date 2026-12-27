import P.QA.MaxRankPt
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# QA/KappaGood — good `z` near `1` and generic points avoiding countably many hypersurfaces (R2, R3 of `lem:w3-kappa`)

* `good_z_near_one`: for every `ε > 0` there is `z` with `Im z > 0`, `|z − 1| < ε` and a point of rank `twoR T`
  (the `z` without such a point are zeros of one nonzero polynomial in `z`).
* `exists_avoid`: a point of `ℂ^σ` where countably many nonzero polynomials do not vanish (Baire).
-/

open Matrix Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ}

theorem good_z_near_one (T : Trio m₁ m₂ m₃) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℂ, 0 < z.im ∧ ‖z - 1‖ < ε ∧ ∃ x : Idx m₁ m₂ m₃ → ℂ, (contract (T.tauZ z) x).rank = twoR T := by
  classical
  set D : ℤ := ∑ i, ∑ j, ∑ k, |T.K i j k|
  have hD : ∀ i j k, T.K i j k ≤ D := fun i j k =>
    (le_abs_self _).trans (by
      have := le_sum3_int (f := fun i j k => |T.K i j k|) (fun _ _ _ => abs_nonneg _) i j k
      exact this)
  set Z : MvPolynomial (ZX m₁ m₂ m₃) ℂ := MvPolynomial.X none
  set P : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (ZX m₁ m₂ m₃) ℂ) :=
    fun v w => ∑ u, MvPolynomial.X (some u) * altExtend' (fun i j k => Z ^ (D - T.K i j k).toNat) u v w
  set z : Kzx m₁ m₂ m₃ := genPt (none : ZX m₁ m₂ m₃)
  have hz : z ≠ 0 := by
    intro h0
    have : (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 :=
      IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (by
        rw [map_zero]; exact h0)
    exact MvPolynomial.X_ne_zero _ this
  have hgen : P.map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) =
      z ^ D • contract (T.tauZ z) (fun v => genPt (some v)) := by
    ext v w
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [P, map_sum, contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_altExtend', Trio.tauZ, mul_left_comm, mul_altExtend (z ^ D)]
    congr 1
    congr 1
    funext i j k
    rw [map_pow, zpow_mul_zpow_toNat hz (hD i j k)]
    rfl
  have hpt : ∀ x : ZX m₁ m₂ m₃ → ℂ, x none ≠ 0 →
      P.map (MvPolynomial.eval x) = x none ^ D • contract (T.tauZ (x none)) (fun v => x (some v)) := by
    intro x hx
    ext v w
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [P, map_sum, contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_altExtend', Trio.tauZ, mul_left_comm, mul_altExtend (x none ^ D)]
    congr 1
    · simp
    congr 1
    funext i j k
    rw [map_pow, zpow_mul_zpow_toNat hx (hD i j k)]
    simp [Z]
  have hrk : (P.map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))).rank = twoR T := by
    rw [hgen, rank_smul_ne_zero (zpow_ne_zero _ hz)]; rfl
  obtain ⟨q, hq, hqx⟩ := exists_eval_rank_ge P hrk.ge
  -- the segment `1 + i r`, `0 < r < ε`, is infinite
  set S : Set ℂ := {w | 0 < w.im ∧ ‖w - 1‖ < ε}
  have hS : S.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 1 + ((ε / (n + 2) : ℝ) : ℂ) * Complex.I) ?_ ?_
    · intro a b h
      have := congrArg Complex.im h
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, zero_add, add_zero] at this
      have h2 : ((a : ℝ) + 2) = (b : ℝ) + 2 := by
        field_simp at this; nlinarith [this]
      exact_mod_cast (by linarith : (a : ℝ) = b)
    · intro n
      refine ⟨?_, ?_⟩
      · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, zero_add, add_zero]
        positivity
      · rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  by_contra hall
  push Not at hall
  refine hq (MvPolynomial.funext_set (fun o => Option.elim o S fun _ => Set.univ) (fun o => ?_) fun x hx => ?_)
  · rcases o with _ | i
    · exact hS
    · exact Set.infinite_univ
  · rw [map_zero]
    by_contra hne
    have hxS : x none ∈ S := hx none (Set.mem_univ _)
    have hx0 : x none ≠ 0 := fun h0 => by simp [h0, S] at hxS
    have h1 := hqx x hne
    rw [hpt x hx0, rank_smul_ne_zero (zpow_ne_zero _ hx0)] at h1
    exact hall (x none) hxS.1 hxS.2 (fun v => x (some v))
      (le_antisymm (rank_contract_le_twoR T hx0 _) h1)

/-- **a point off countably many hypersurfaces** -/
theorem exists_avoid {σ : Type*} [Fintype σ] (f : ℕ → MvPolynomial σ ℂ) (hf : ∀ n, f n ≠ 0) :
    ∃ a : σ → ℂ, ∀ n, MvPolynomial.eval a (f n) ≠ 0 := by
  have hopen : ∀ n, IsOpen {a : σ → ℂ | MvPolynomial.eval a (f n) ≠ 0} := fun n =>
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hdense : ∀ n, Dense {a : σ → ℂ | MvPolynomial.eval a (f n) ≠ 0} := by
    intro n
    rw [Metric.dense_iff]
    intro a r hr
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    refine hf n (MvPolynomial.funext_set (fun i => Metric.ball (a i) r) (fun i => ?_) fun b hb => ?_)
    · exact infinite_of_mem_nhds (a i) (Metric.ball_mem_nhds (a i) hr)
    · rw [map_zero]
      by_contra hne
      have hb' : b ∈ Metric.ball a r := by
        rw [ball_pi _ hr]; exact fun i _ => hb i (Set.mem_univ i)
      have : b ∈ Metric.ball a r ∩ {a : σ → ℂ | MvPolynomial.eval a (f n) ≠ 0} := ⟨hb', hne⟩
      rw [hcon] at this; exact this
  obtain ⟨a, ha⟩ := (dense_iInter_of_isOpen_nat hopen hdense).nonempty
  exact ⟨a, fun n => Set.mem_iInter.mp ha n⟩

end Fuchs
