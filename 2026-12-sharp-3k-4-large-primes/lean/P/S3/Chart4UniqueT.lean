import P.S3.GraphPtUniqueNd

/-!
# S3/Chart4UniqueT — the uniqueness clause of B3.16 at points, for a general trio

the graph uniqueness (P/S3/GraphPtUnique*.lean, copied unchanged here) proves `GraphPtUnique MM S3 ED`
and `GraphPtUniqueNd MM S3 ED`; the proofs use `MM` only through `MM.T` and `nonempty3_of_MM`. Here the same with a
general trio `T` (script substitution `MM.T ↦ T`, `nonempty3_of_MM MM ↦ hn`):
`GraphPtUniqueT T S3 ED`, `GraphPtUniqueNdT T S3 ED` (bodies verbatim with `MM.T ↦ T`;
`GraphPtUnique MM S3 ED ↔ GraphPtUniqueT MM.T S3 ED` and the same for `Nd` by `Iff.rfl`).
-/

open Matrix Circle Fuchs

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- `GraphPtUnique` with `MM.T ↦ T` -/
def GraphPtUniqueT (T : Trio m₁ m₂ m₃) (S3 : S3Data T) (ED : EigenData T) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart T S3.Rsp G → ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker T t v →
      PencilNondeg T t (G.y t v) w →
      MvPolynomial.eval (ptOf T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptOf T t (G.y t v + w)) Lam →
        ∀ s s', 1 ≤ ED.d s → 1 ≤ ED.d s' →
          ∑ a, Lam s a * Zt T t (G.y t v) a = 0 → ∑ a, Lam s' a * Zt T t (G.y t v) a = 0 → s = s'

theorem graphPtUnique_iff (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) :
    GraphPtUnique MM S3 ED ↔ GraphPtUniqueT MM.T S3 ED := Iff.rfl

theorem graphPtUniqueT_of_factor {T : Trio m₁ m₂ m₃} (S3 : S3Data T) {ED : EigenData T}
    (hF : FactorAt ED) : GraphPtUniqueT T S3 ED := by
  classical
  intro G hG hsep
  -- the generic block
  set PK : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kzx m₁ m₂ m₃) :=
    (omegaP T).map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) with hPK
  have hPKeq : PK = (genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp T • omegaGen T := map_omegaP T
  have hs0 : ((genPt (none : ZX m₁ m₂ m₃) : Kzx m₁ m₂ m₃) ^ Dexp T) ≠ 0 :=
    zpow_ne_zero _ genPt_none_ne_zero
  have hkerK : ∀ x : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃, PK *ᵥ x = 0 → omegaGen T *ᵥ x = 0 := by
    intro x hx
    rw [hPKeq, Matrix.smul_mulVec] at hx
    exact (smul_eq_zero.mp hx).resolve_left hs0
  obtain ⟨e, f, hef⟩ := exists_block_det_ne_zero PK
  set δ : MvPolynomial (ZX m₁ m₂ m₃) ℂ := ((omegaP T).submatrix e f).det with hδ
  have hδK : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) δ = (PK.submatrix e f).det := by
    rw [hδ, RingHom.map_det]; rfl
  have hδ0 : δ ≠ 0 := fun h0 => hef (by rw [← hδK, h0, map_zero])
  -- the Cramer kernel fields
  set Yc : (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
    fun c => kapR (omegaP T) e f (fun a => MvPolynomial.C (c a)) with hYc
  have hYK : ∀ c, PolyKernelField T (Yc c) := by
    intro c
    have e1 : (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (Yc c a)) =
        kap PK e f (fun b => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
          (MvPolynomial.C (c b))) :=
      funext fun a => kapR_map _ _ e f _ a
    have e2 := mulVec_kap PK e f (by rw [Fintype.card_fin]) hef
      (fun b => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (MvPolynomial.C (c b)))
    show _ ∈ Hgen T
    rw [Hgen, LinearMap.mem_ker, Matrix.mulVecLin_apply, e1]
    exact hkerK _ e2
  have hYp : ∀ (p : ZX m₁ m₂ m₃ → ℂ) c, (fun a => MvPolynomial.eval p (Yc c a)) =
      kap ((omegaP T).map (MvPolynomial.eval p)) e f c := by
    intro p c
    funext a
    have := kapR_map (MvPolynomial.eval p) (omegaP T) e f (fun a => MvPolynomial.C (c a)) a
    simpa only [MvPolynomial.eval_C] using this
  refine ⟨δ, hδ0, ?_⟩
  intro t v w hP hw hnd hc Lam hLam s s' hds hds' hs hs'
  by_contra hne
  obtain ⟨J, hJ, hX4⟩ := hnd
  apply hX4
  set y := G.y t v with hy
  set p := ptOf T t (y + w) with hp
  set Pp : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := (omegaP T).map (MvPolynomial.eval p) with hPp
  have hδp' : (Pp.submatrix e f).det = MvPolynomial.eval p δ := by
    rw [hδ, RingHom.map_det]; rfl
  have hpn : p none = Complex.exp t := rfl
  have hsh : ∀ a, shift T t a ≠ 0 := fun a => Complex.exp_ne_zero _
  set zD : ℂ := Complex.exp t ^ Dexp T with hzD
  have hzD0 : zD ≠ 0 := zpow_ne_zero _ (Complex.exp_ne_zero t)
  set r : J → ℂ := fun a => (shift T t a.1)⁻¹ with hr
  set A : Fin ED.n → ℂ := fun s₁ => ∑ a, Lam s₁ a * Zt T t y a with hA
  set B : Fin ED.n → ℂ := fun s₁ => ∑ a, Lam s₁ a * Zt T t w a with hB
  set cJ : ℂ := (Matrix.of fun a b : J => MvPolynomial.eval p (omegaP T a.1 b.1)).det with hcJ
  have hU : zD ^ Fintype.card J * (∏ a, r a) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hzD0)
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun a _ => inv_ne_zero (hsh a.1)))
  refine X4_dvd_of_eval (pencilDet T t y w J) _ cJ hU A B ED.d hne hds hds' hs hs' ?_
  intro β
  set g := Zt T t (y + β • w) with hg
  have hkg : Pp *ᵥ g = 0 := omegaP_eval_mulVec (Lt_pencil_ker T t hw β)
  have hkc : Pp *ᵥ ((MvPolynomial.eval p δ)⁻¹ • g) = 0 := by rw [Matrix.mulVec_smul, hkg, smul_zero]
  have hY : (fun a => MvPolynomial.eval p (Yc ((MvPolynomial.eval p δ)⁻¹ • g) a)) = g := by
    rw [hYp, kap_of_ker Pp e f hkc, hδp', smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hYa : ∀ a, MvPolynomial.eval p (Yc ((MvPolynomial.eval p δ)⁻¹ • g) a) = g a := congrFun hY
  have hF' := hF (Yc ((MvPolynomial.eval p δ)⁻¹ • g)) (hYK _) J hJ p Lam hLam
  set N : Matrix J J ℂ := Matrix.of fun a b : J => T.Lt t y a.1 b.1 + β * T.Lt t w a.1 b.1 with hN
  have hNdet : (pencilDet T t y w J).eval β = N.det := by
    unfold pencilDet
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    simp [hN]
    exact mul_comm _ _
  have hent : ∀ a b : Idx m₁ m₂ m₃, ∑ u, g u * (zD * T.tauZ (Complex.exp t) u a b) =
      zD * (shift T t a)⁻¹ * (shift T t b)⁻¹ * (T.Lt t y a b + β * T.Lt t w a b) := by
    intro a b
    have hC : ∑ u, g u * (zD * T.tauZ (Complex.exp t) u a b) =
        zD * contract (T.tauZ (Complex.exp t)) g a b := by
      simp only [contract, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    have h1 := congrFun (congrFun (Lt_eq_conj T t (y + β • w)) a) b
    rw [Lt_add, Lt_smul] at h1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal] at h1
    have h1' : T.Lt t y a b + β * T.Lt t w a b =
        shift T t a * contract (T.tauZ (Complex.exp t)) g a b * shift T t b := h1
    rw [hC, h1']
    have e1 : (shift T t a)⁻¹ * shift T t a = 1 := inv_mul_cancel₀ (hsh a)
    have e2 : (shift T t b)⁻¹ * shift T t b = 1 := inv_mul_cancel₀ (hsh b)
    generalize contract (T.tauZ (Complex.exp t)) g a b = X at *
    linear_combination (-(zD * X)) * e1 - (zD * X * (shift T t a)⁻¹ * shift T t a) * e2
  have hL : (Matrix.of fun a b : J =>
      MvPolynomial.eval p (∑ u, Yc ((MvPolynomial.eval p δ)⁻¹ • g) u * tauP T u a.1 b.1)) =
      Matrix.of fun a b : J => zD * r a * r b * N a b := by
    ext a b
    simp only [Matrix.of_apply, map_sum, map_mul, hYa,
      eval_tauP T p (by rw [hpn]; exact Complex.exp_ne_zero t), hpn]
    exact hent a.1 b.1
  have hsum : ∀ s₁, ∑ a, Lam s₁ a * MvPolynomial.eval p (Yc ((MvPolynomial.eval p δ)⁻¹ • g) a) =
      A s₁ + β * B s₁ := by
    intro s₁
    simp only [hYa]
    simp only [hA, hB]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hg, Zt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hL, det_scaled] at hF'
  simp only [hsum] at hF'
  rw [hNdet]
  exact hF'


theorem graphPtUniqueT_proof {T : Trio m₁ m₂ m₃} (S3 : S3Data T) (ED : EigenData T) : GraphPtUniqueT T S3 ED :=
  graphPtUniqueT_of_factor S3 (factorAt ED)

/-- `GraphPtUniqueNd` with `MM.T ↦ T` -/
def GraphPtUniqueNdT (T : Trio m₁ m₂ m₃) (S3 : S3Data T) (ED : EigenData T) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart T S3.Rsp G → ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → NondegPt T G t v → w ∈ G.Kker T t v →
      G.nu t v w ≠ 0 →
      MvPolynomial.eval (ptOf T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptOf T t (G.y t v + w)) Lam →
        ∀ s s', 1 ≤ ED.d s → 1 ≤ ED.d s' →
          ∑ a, Lam s a * Zt T t (G.y t v) a = 0 → ∑ a, Lam s' a * Zt T t (G.y t v) a = 0 → s = s'

theorem graphPtUniqueNd_iff (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) :
    GraphPtUniqueNd MM S3 ED ↔ GraphPtUniqueNdT MM.T S3 ED := Iff.rfl

/-- **the uniqueness clause of B3.16 at nondegenerate chart points, for a general trio** -/
theorem graphPtUniqueNdT_proof {T : Trio m₁ m₂ m₃} (hn : Nonempty3 m₁ m₂ m₃) (S3 : S3Data T) (ED : EigenData T)
    (hc1 : twoR T = twoK T + 2) : GraphPtUniqueNdT T S3 ED := by
  intro G hG hsep
  obtain ⟨cZ, hcZ, H⟩ := graphPtUniqueT_proof S3 ED G hG hsep
  exact ⟨cZ, hcZ, fun t v w hpt hnd hw hν =>
    H t v w hpt hw (pencilNondeg_of_nu hn hG hsep hpt hnd hc1 hν)⟩

end S3.GPt
