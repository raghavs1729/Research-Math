import P.S3.GraphPtSpec
import P.S3.Jacobian

/-!
# S3/GraphPtFactor — the factor identity of the joint eigenforms at a point

`branchVal_factor_eval`: for a polynomial kernel field `Y`, a set `J` of size `rank ω`, and values `Lam` of the
eigenform coefficients at `p` (`BranchVal`): the `J`-minor of the contraction of the polynomial tensor `tauP` by
`Y`, at `p`, is the `J`-minor of `omegaP` at `p` times `∏_s (Σ_a Lam_s,a Y_a(p))^{2 d_s}` (`EigenData.factor`,
specialised as in `branchVal_orbit_eval`).
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16 Fuchs

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "A" ED => MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin (EigenData.n ED) × Idx m₁ m₂ m₃)) ℂ

/-- entrywise form of `map_omegaP`: `tauP = z^D τ(z)` over `ℂ(z,x)` -/
theorem algebraMap_tauP (T : Trio m₁ m₂ m₃) (u v w : Idx m₁ m₂ m₃) :
    algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (tauP T u v w) =
      (genPt (none : ZX m₁ m₂ m₃) : K) ^ Dexp T * T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u v w := by
  rw [tauP, map_altExtend', Trio.tauZ, mul_altExtend ((genPt (none : ZX m₁ m₂ m₃) : K) ^ Dexp T)]
  congr 1
  funext i j k
  rw [map_pow, zpow_mul_zpow_toNat genPt_none_ne_zero (K_le_Dexp T i j k)]
  rfl

theorem algebraMap_omegaP (T : Trio m₁ m₂ m₃) (v w : Idx m₁ m₂ m₃) :
    algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (omegaP T v w) =
      (genPt (none : ZX m₁ m₂ m₃) : K) ^ Dexp T * omegaGen T v w := by
  have := congrFun (congrFun (map_omegaP T) v) w
  rwa [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this

theorem branchVal_factor_eval {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : PolyKernelField T Y)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (p : ZX m₁ m₂ m₃ → ℂ) (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (hLam : BranchVal ED p Lam) :
    (Matrix.of fun a b : J => MvPolynomial.eval p (∑ u, Y u * tauP T u a.1 b.1)).det =
      (Matrix.of fun a b : J => MvPolynomial.eval p (omegaP T a.1 b.1)).det *
        ∏ s, (∑ a, Lam s a * MvPolynomial.eval p (Y a)) ^ (2 * ED.d s) := by
  classical
  set ι : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* (A ED) := (MvPolynomial.rename Sum.inl).toRingHom with hι
  set ev : (A ED) →+* Kb := (MvPolynomial.aeval (eigVals ED)).toRingHom with hev
  set sp : (A ED) →+* ℂ := MvPolynomial.eval (Sum.elim p (fun sa => Lam sa.1 sa.2)) with hsp
  have hevι : ∀ q, ev (ι q) = algebraMap K Kb (algebraMap _ K q) := fun q => aeval_eigVals_inl ED q
  have hspι : ∀ q, sp (ι q) = MvPolynomial.eval p q := fun q => by
    simp only [hsp, hι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_rename]
    rfl
  set L : Fin ED.n → (A ED) := fun u => ∑ a, MvPolynomial.X (Sum.inr (u, a)) * ι (Y a) with hL
  have hevL : ∀ u, ev (L u) = ED.lam u (toBar fun a => algebraMap _ K (Y a)) := fun u => by
    rw [lam_toBar_eq_sum, hL, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hevι]
    congr 1
    simp only [hev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    rfl
  have hspL : ∀ u, sp (L u) = ∑ a, Lam u a * MvPolynomial.eval p (Y a) := fun u => by
    rw [hL, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, hspι, hsp, MvPolynomial.eval_X]; rfl
  set N1 : Matrix J J (A ED) := Matrix.of fun a b : J => ι (∑ u, Y u * tauP T u a.1 b.1) with hN1
  set N2 : Matrix J J (A ED) := Matrix.of fun a b : J => ι (omegaP T a.1 b.1) with hN2
  set W : A ED := N1.det - N2.det * ∏ s, L s ^ (2 * ED.d s) with hW
  set h : Idx m₁ m₂ m₃ → K := fun a => algebraMap _ K (Y a) with hh
  set c : Kb := algebraMap K Kb ((genPt (none : ZX m₁ m₂ m₃) : K) ^ Dexp T) with hc
  have hK1 : ∀ a b : Idx m₁ m₂ m₃, algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (∑ u, Y u * tauP T u a b) =
      (genPt (none : ZX m₁ m₂ m₃) : K) ^ Dexp T * contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a b := by
    intro a b
    simp only [contract, map_sum, map_mul, algebraMap_tauP, Finset.mul_sum, hh]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hE1 : ev N1.det = c ^ J.card * (Matrix.of fun a b : J =>
      algebraMap K Kb (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1)).det := by
    rw [RingHom.map_det]
    have : ev.mapMatrix N1 = c • (Matrix.of fun a b : J =>
        algebraMap K Kb (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1)) := by
      ext a b
      simp only [hN1, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, hevι, hK1, map_mul, hc]
    rw [this, Matrix.det_smul, Fintype.card_coe]
  have hE2 : ev N2.det = c ^ J.card * (Matrix.of fun a b : J =>
      algebraMap K Kb (omegaGen T a.1 b.1)).det := by
    rw [RingHom.map_det]
    have : ev.mapMatrix N2 = c • (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)) := by
      ext a b
      simp only [hN2, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, hevι, algebraMap_omegaP, map_mul, hc]
    rw [this, Matrix.det_smul, Fintype.card_coe]
  have hWev : ev W = 0 := by
    rw [hW, map_sub, map_mul, map_prod, hE1, hE2, ED.factor J hJ h hY]
    simp only [map_pow, hevL]
    ring
  have hWsp : sp W = 0 := hLam W hWev
  rw [hW, map_sub, map_mul, map_prod, sub_eq_zero, RingHom.map_det, RingHom.map_det] at hWsp
  simp only [map_pow, hspL] at hWsp
  convert hWsp using 2
  · ext a b
    simp only [hN1, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hspι]
  · congr 1
    ext a b
    simp only [hN2, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hspι]

end S3.GPt
