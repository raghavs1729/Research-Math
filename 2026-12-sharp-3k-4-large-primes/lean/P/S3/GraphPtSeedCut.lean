import P.S3.GraphPtContB
import P.S3.GraphPtSeedEval
import P.S3.RankBound

/-!
# S3/GraphPtSeedCut — the seed `RootSeedB`: the kernel identity at a point, and the cut of the two open pieces

* `polyKernel_eval` (proved): a polynomial kernel field has values in `ker ω(p)` at every point with `z(p) ≠ 0`.
* `polyKernel_Lt` (proved): hence `L_t(h) (Z_{−t} Y(p)) = 0` at `p = (e^t, Z_t h)`.
* `BallRoot` : (R), root `betaF`, for one kernel field `Y` and one set `O` of eigenforms, on a ball of the bundle.
* `SeedSel` (**piece (i)**, NOT proved): B1 on the bundle + domain + density: around every bundle point with `w₀`
  small, on some ball, every `Y` has an orbit that carries the root.
* `SeedPolar` (**piece (ii)**, NOT proved): B2: at some bundle point with `w₀` arbitrarily small, an orbit that
  carries the root on a ball can be replaced by the orbit of `sℓ` (polar valuation, `Y + c Y*`).
* `rootSeedB_of_sel_polar` (proved): `SeedSel → SeedPolar → RootSeedB`.
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- a polynomial kernel field has values in the kernel of `ω(p)` -/
theorem polyKernel_eval {T : Trio m₁ m₂ m₃} (Y : Idx m₁ m₂ m₃ → R) (hY : PolyKernelField T Y)
    (p : ZX m₁ m₂ m₃ → ℂ) (hp : p none ≠ 0) :
    Matrix.mulVec (contract (T.tauZ (p none)) (fun c => p (some c))) (fun a => MvPolynomial.eval p (Y a)) = 0 := by
  have hzK : algebraMap R K (MvPolynomial.X none) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R K)]
    exact MvPolynomial.X_ne_zero _
  have hz : (MvPolynomial.eval p) (MvPolynomial.X none : R) ≠ 0 := by simpa using hp
  funext a
  have h0 : (∑ b, ∑ u, MvPolynomial.X (some u) * tauP T u a b * Y b : R) = 0 := by
    apply IsFractionRing.injective R K
    have hk := congrFun (LinearMap.mem_ker.mp hY) a
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, omegaGen, contract, Pi.zero_apply] at hk
    rw [map_zero, map_sum]
    have : ∀ b, algebraMap R K (∑ u, MvPolynomial.X (some u) * tauP T u a b * Y b) =
        algebraMap R K (MvPolynomial.X none) ^ expBound T *
          ((∑ u, genPt (some u) * T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K) u a b) * algebraMap R K (Y b)) := by
      intro b
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul, map_mul, tauP_map T (algebraMap R K) hzK]
      simp only [genPt]
      ring
    simp only [this]
    rw [← Finset.mul_sum, hk, mul_zero]
  have h1 := congrArg (MvPolynomial.eval p) h0
  rw [map_zero, map_sum] at h1
  have : ∀ b, MvPolynomial.eval p (∑ u, MvPolynomial.X (some u) * tauP T u a b * Y b) =
      p none ^ expBound T * ((∑ u, p (some u) * T.tauZ (p none) u a b) * MvPolynomial.eval p (Y b)) := by
    intro b
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_mul, tauP_map T (MvPolynomial.eval p) hz]
    simp only [MvPolynomial.eval_X]
    ring
  simp only [this] at h1
  rw [← Finset.mul_sum] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hp)
  simpa only [Matrix.mulVec, dotProduct, contract, Pi.zero_apply] using h2

/-- the kernel identity in exponential coordinates: `L_t(h) (Z_{−t} Y(p)) = 0` at `p = (e^t, Z_t h)` -/
theorem polyKernel_Lt {T : Trio m₁ m₂ m₃} (Y : Idx m₁ m₂ m₃ → R) (hY : PolyKernelField T Y)
    (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) :
    Matrix.mulVec (T.Lt t h) (Zt T (-t) fun a => MvPolynomial.eval (ptOf T t h) (Y a)) = 0 := by
  have hk := polyKernel_eval Y hY (ptOf T t h) (Complex.exp_ne_zero t)
  have hd : Matrix.mulVec (Matrix.diagonal (shift T t))
      (Zt T (-t) fun a => MvPolynomial.eval (ptOf T t h) (Y a)) =
        fun a => MvPolynomial.eval (ptOf T t h) (Y a) := by
    funext a
    rw [Matrix.mulVec_diagonal]
    simp only [shift, Zt]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  rw [Lt_eq_conj, ← Matrix.mulVec_mulVec, hd, ← Matrix.mulVec_mulVec]
  have hk' : Matrix.mulVec (contract (T.tauZ (Complex.exp t)) fun a => shift T t a * h a)
      (fun a => MvPolynomial.eval (ptOf T t h) (Y a)) = 0 := hk
  rw [hk', Matrix.mulVec_zero]

/-- (R) with root `betaF` for one kernel field `Y` and one set `O` of eigenforms, on a ball of the bundle -/
def BallRoot (T : Trio m₁ m₂ m₃) (ED : EigenData T) (O : Finset (Fin ED.n)) (G : FocalChart m₁ m₂ m₃)
    (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ) (Y : Idx m₁ m₂ m₃ → R) : Prop :=
  ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), ‖t - t₀‖ < r → ‖v - v₀‖ < r → ‖w - w₀‖ < r → G.Pt t v →
    w ∈ G.Kker T t v → (∀ i, G.nu t v w i ≠ 0) → ∀ i,
      ∀ (Q : Polynomial K) (D : R) (N : Polynomial R),
        Q.map (algebraMap K Kb) = ∏ u ∈ O,
          (Polynomial.X - Polynomial.C (ED.lam u (toBar fun a => algebraMap _ K (Y a)))) →
        N.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q →
        (N.map (MvPolynomial.eval (ptOf T t (G.y t v + w)))).eval
          (betaF T G t v w i fun a => MvPolynomial.eval (ptOf T t (G.y t v + w)) (Y a)) = 0

/-- **piece (i)** (B1 on the bundle, domain property, density; NOT proved): around every bundle point with `w₀`
small, on some ball, every polynomial kernel field has an orbit that carries the root -/
def SeedSel (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ), G.Pt t₀ v₀ → w₀ ∈ G.Kker MM.T t₀ v₀ →
      (∀ i, G.nu t₀ v₀ w₀ i ≠ 0) → ‖w₀‖ < δ →
      ∃ r : ℝ, 0 < r ∧ ∀ Y : Idx m₁ m₂ m₃ → R, PolyKernelField MM.T Y →
        ∃ u : Fin ED.n, BallRoot MM.T ED (orbitFinset ED u) G t₀ v₀ w₀ r Y

/-- **piece (ii)** (B2: polar valuation, `Y + c Y*`; NOT proved): at some bundle point with `w₀` as small as
wanted, an orbit that carries the root on a ball can be replaced by the orbit of `sℓ` -/
def SeedPolar (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G → ∀ δ : ℝ, 0 < δ →
    ∃ (t₀ : ℂ) (v₀ w₀ : Idx m₁ m₂ m₃ → ℂ), G.Pt t₀ v₀ ∧ w₀ ∈ G.Kker MM.T t₀ v₀ ∧
      (∀ i, G.nu t₀ v₀ w₀ i ≠ 0) ∧ ‖w₀‖ < δ ∧
      ∀ (r : ℝ), 0 < r → ∀ Y : Idx m₁ m₂ m₃ → R, PolyKernelField MM.T Y → ∀ u : Fin ED.n,
        BallRoot MM.T ED (orbitFinset ED u) G t₀ v₀ w₀ r Y →
          BallRoot MM.T ED (orbitFinset ED sℓ) G t₀ v₀ w₀ r Y

/-- the seed from the two pieces -/
theorem rootSeedB_of_sel_polar (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (sℓ : Fin ED.n) (h1 : SeedSel MM S3 ED) (h2 : SeedPolar MM S3 ED sℓ) : RootSeedB MM S3 ED sℓ := by
  intro G hG hsep
  obtain ⟨δ, hδ, hsel⟩ := h1 G hG hsep
  obtain ⟨t₀, v₀, w₀, hPt, hw, hν, hsmall, hpol⟩ := h2 G hG hsep δ hδ
  obtain ⟨r, hr, hY⟩ := hsel t₀ v₀ w₀ hPt hw hν hsmall
  refine ⟨t₀, v₀, w₀, r, hr, hPt, hw, hν, ?_⟩
  intro t v w ht hv hw' hPt' hK hν' i Y hYk Q D N hQ hN
  obtain ⟨u, hu⟩ := hY Y hYk
  exact hpol r hr Y hYk u hu t v w ht hv hw' hPt' hK hν' i Q D N hQ hN

end S3.GPt
