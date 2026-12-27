import P.Fuchs.Specialize

/-!
# QA/MaxRankPt — a point of maximal rank in the upper half-plane

`twoR T` is the rank of `ι_x τ_z` over the function field `ℂ(z, x)`. Here: there are `z` with `Im z > 0` and `x` with
`rank ι_x τ_z = twoR T`, and `rank ι_{x'} τ_z ≤ twoR T` for every `x'` (`exists_maxRank_point`). The generic rank is
witnessed by a nonzero minor (`Fuchs.exists_eval_rank_ge`), and a nonzero polynomial does not vanish on the box
`{Im z > 0} × ℂ^D` (`MvPolynomial.funext_set`); specializations never raise the rank (`Fuchs.rank_eval_le_genRank`).
This supplies the base input of `Fuchs.pcov_ne_zero_of_ranks` (input 2 of `QA.QuarterPInput`), with `r₀ = twoR T`.
-/

open Matrix Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ}

theorem upper_infinite : {z : ℂ | 0 < z.im}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) ?_ ?_
  · intro a b h
    have := congrArg Complex.im h
    simp at this
    exact_mod_cast this
  · intro n
    simp only [Set.mem_setOf_eq, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity

/-- a nonzero polynomial does not vanish somewhere with `Im (x none) > 0` -/
theorem exists_eval_ne_zero_upper {σ : Type*} {q : MvPolynomial (Option σ) ℂ} (hq : q ≠ 0) :
    ∃ x : Option σ → ℂ, 0 < (x none).im ∧ MvPolynomial.eval x q ≠ 0 := by
  by_contra h
  push_neg at h
  refine hq (MvPolynomial.funext_set (fun o => Option.elim o {z : ℂ | 0 < z.im} fun _ => Set.univ)
    (fun o => ?_) fun x hx => ?_)
  · rcases o with _ | i
    · exact upper_infinite
    · exact Set.infinite_univ
  · rw [map_zero]
    exact h x (hx none (Set.mem_univ _))

/-- **a point of maximal rank with `Im z > 0`** -/
theorem exists_maxRank_point (T : Trio m₁ m₂ m₃) :
    ∃ z : ℂ, 0 < z.im ∧ ∃ x : Idx m₁ m₂ m₃ → ℂ, (contract (T.tauZ z) x).rank = twoR T ∧
      ∀ x' : Idx m₁ m₂ m₃ → ℂ, (contract (T.tauZ z) x').rank ≤ twoR T := by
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
  obtain ⟨x, hxi, hx⟩ := exists_eval_ne_zero_upper hq
  have hx0 : x none ≠ 0 := fun h0 => by simp [h0] at hxi
  refine ⟨x none, hxi, fun v => x (some v), le_antisymm ?_ ?_, fun x' => ?_⟩
  · have := rank_eval_le_genRank P x
    rwa [hpt x hx0, rank_smul_ne_zero (zpow_ne_zero _ hx0), hrk] at this
  · have := hqx x hx
    rwa [hpt x hx0, rank_smul_ne_zero (zpow_ne_zero _ hx0)] at this
  · have := rank_eval_le_genRank P (Option.elim' (x none) x')
    rw [hpt _ (by simpa using hx0), rank_smul_ne_zero (zpow_ne_zero _ (by simpa using hx0)), hrk] at this
    simpa using this

/-- **ranks at points never exceed `twoR`** -/
theorem rank_contract_le_twoR (T : Trio m₁ m₂ m₃) {z₀ : ℂ} (hz0 : z₀ ≠ 0) (x' : Idx m₁ m₂ m₃ → ℂ) :
    (contract (T.tauZ z₀) x').rank ≤ twoR T := by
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
  have := rank_eval_le_genRank P (Option.elim' z₀ x')
  rw [hpt _ (by simpa using hz0), rank_smul_ne_zero (zpow_ne_zero _ (by simpa using hz0)), hrk] at this
  simpa using this

end Fuchs
