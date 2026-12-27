import P.QE2.CoreT
import P.QE2.Cyl
import P.QE2.NormDesc
import P.QE2.RootAvoidQ
import P.QE2.Start

/-!
# QE2/UnmarkedAux — tools for Block (C): scaling of the shifted windows, homogeneity, the cover relation at points
-/

open MvPolynomial Finset

noncomputable section

namespace Circle.QE2

open Circle Circle.S5 Circle.S5c Circle.QB Circle.QE Circle.S45

variable {m₁ m₂ m₃ : ℕ}

/-- the shifted windows at any `t ≠ 0`: `X(t) = t^{-N} Y(t)` -/
theorem evalArr_shift' (T : Trio m₁ m₂ m₃) (Q : ℕ) (N : ℤ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ)
    (ht : t ≠ 0) (hlo : ∀ a, 0 ≤ loW T Q a + N) :
    evalArr T Q (fun a u => ξ0 a (u + N)) t =
      (t ^ N)⁻¹ • evalFamily (digitFamily (fun a => loW T Q a + N) (fun a => hiW T Q a + N) ξ0) t := by
  funext a
  simp only [evalArr, evalFamily, digitFamily, fullDigits, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.map_add_right_Icc, Finset.sum_map]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [addRightEmbedding_apply]
  have h0 : 0 ≤ u + N := le_trans (hlo a) (by
    have := (Finset.mem_Icc.mp hu).1; show loW T Q a + N ≤ u + N; exact add_le_add_left this N)
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_add₀ ht]
  field_simp

theorem homogX_weighted {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : HomogX g) :
    ∃ d, g.IsWeightedHomogeneous wX d := by
  obtain ⟨d, hd⟩ := hg
  refine ⟨d, fun c hc => ?_⟩
  rw [weight_wX]; exact hd c (mem_support_iff.mpr hc)

theorem evalZX_smul_zero_iff {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : HomogX g) (z : ℂ) {c : ℂ}
    (hc : c ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ) : evalZX (z, c • x) g = 0 ↔ evalZX (z, x) g = 0 := by
  obtain ⟨d, hd⟩ := homogX_weighted hg
  rw [evalZX_smul_of_homog g d hd, mul_eq_zero, or_iff_right (pow_ne_zero _ hc)]

theorem rank_omegaAt_smul (T : Trio m₁ m₂ m₃) (z : ℂ) {c : ℂ} (hc : c ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ) :
    (omegaAt T z (c • x)).rank = (omegaAt T z x).rank := by
  rw [omegaAt_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)

theorem evalZX_coverSubst (d : ℕ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (w : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    evalZX (w, x) (coverSubst d g) = evalZX (w ^ d, x) g := by
  rw [evalZX, coverSubst, eval_aeval', evalZX]
  refine congrArg (fun p => eval p g) (funext fun o => ?_)
  rcases o with _ | a <;> simp

theorem evalZX_rot (ζ : ℂ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (w : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    evalZX (w, x) (rot ζ F) = evalZX (ζ * w, x) F := by
  rw [evalZX, rot, eval_aeval', evalZX]
  refine congrArg (fun p => eval p F) (funext fun o => ?_)
  rcases o with _ | a <;> simp

/-- the cover relation at a point -/
theorem cover_eval {d : ℕ} {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (h7 : CoverRel d f F) :
    ∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧ ∀ (w : ℂ) (x : Idx m₁ m₂ m₃ → ℂ),
      w ^ r₁ * evalZX (w ^ d, x) f = c * w ^ r₂ * ∏ k : Fin d, evalZX (zetaD d k * w, x) F := by
  obtain ⟨c, r₁, r₂, hc, h⟩ := h7
  refine ⟨c, r₁, r₂, hc, fun w x => ?_⟩
  have h' := congrArg (evalZX (w, x)) h
  simp only [evalZX, map_mul, map_pow, eval_X, Option.elim_none, eval_C, map_prod] at h'
  rw [← evalZX_coverSubst, ← Finset.prod_congr rfl fun k _ => evalZX_rot (zetaD d k) F w x]
  exact h'

theorem onlyList_coverSubst {d : ℕ} (hd : 0 < d) {l : Fin 3} {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hg : OnlyList l g) : OnlyList l (coverSubst d g) := by
  intro c hc a ha
  obtain ⟨s0, hs0, rfl⟩ := (coverSubst_support hd g c).mp hc
  exact hg s0 hs0 a (by simpa [expandExp] using ha)

theorem homogX_coverSubst {d : ℕ} (hd : 0 < d) {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : HomogX g) :
    HomogX (coverSubst d g) := by
  obtain ⟨n, hn⟩ := hg
  refine ⟨n, fun c hc => ?_⟩
  obtain ⟨s0, hs0, rfl⟩ := (coverSubst_support hd g c).mp hc
  rw [← hn s0 hs0]
  simp [expandExp]

end Circle.QE2
