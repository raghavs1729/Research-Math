import P.S45.CIPtOrb
import P.S45.CIPtMult
import P.S45.OrbTransChar
import P.S45.OrbTransFrame
import P.S45.CIActPt
import P.S45.OrbScalarAlg
import P.S45.PIntJac
import P.S45.Pt2Cover
import P.S45.CIActIdent

/-!
# S45/CIPtScalar — the scalar clause of `PlanePtTrio`

At a point `q = chartPt a` of a specialization `Sp` with `ActPtData`, with `GoodPt`, `d = 1` on the orbit of `sℓ`,
for every system of values `Lam` at `q` and every member `s` of the orbit: on the joint space of a pair `(μ, ψ)`
whose form is `Lam s`, `A_a` is the scalar `μ` (`scalar_clause`; `w2-a7.tex` l.253–258).

* Part A (at a point `p`, `z ≠ 0`): `polyField_of_ker` (every kernel vector is, up to `δ = det ω_J(p) ≠ 0`, the value
  of a polynomial kernel field: the cofactor fields), `ident_pt` (two systems of values agree, on the whole
  kernel at `p`, up to a permutation of the orbit: `PtOrb.orbit_match` and a vector avoiding finitely many
  hyperplanes).
* Part B: `principal_at` (a principal block `J` of size the generic rank, invertible at `p` and generically).
* Part C: `scalar_clause`: the specialization `Lam0` of `Sp` at `q` (`Spec.branchVal`) labels the pointwise joint
  spaces (`ptJoint_facts_of_spec_P`); `Lam s = Lam0 t` on the kernel with `t` in the orbit (`ident_pt`); the
  joint space of the pair lies in `ptJoint (Lam0 t) ⊕ K'` modulo `K'` (`jointSp_ident`), of dimension
  `≤ rt t − r₀ ≤ 2 d_t = 2` (`PtMul.finrank_joint_le`); `TriData.scalar_of_finrank_le_two`.
-/

open Module Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace PtSc

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "K" => Kzx m₁ m₂ m₃

/-! ## Part A: at a point -/

/-- the contraction at a point is skew -/
theorem contract_skew (T : Trio m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) (a b : Idx m₁ m₂ m₃) :
    contract (T.tauZ z) x b a = -contract (T.tauZ z) x a b := by
  simp only [contract, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [Trio.tauZ, altExtend_swap23', mul_neg]

theorem pt_eta (p : ZX m₁ m₂ m₃ → ℂ) : p = fun o => Option.elim o (p none) (fun a => p (some a)) := by
  funext o; cases o <;> rfl

/-- `det (z^D ω)_{JJ}` at a point -/
theorem eval_omegaP_det (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (p : ZX m₁ m₂ m₃ → ℂ)
    (hz : p none ≠ 0) :
    MvPolynomial.eval p (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det =
      (p none ^ S3.Dexp T) ^ J.card *
        (Matrix.of fun a b : J => contract (T.tauZ (p none)) (fun a => p (some a)) a.1 b.1).det := by
  rw [RingHom.map_det]
  have e : (MvPolynomial.eval p).mapMatrix (Matrix.of fun a b : J => S3.omegaP T a.1 b.1) =
      (p none ^ S3.Dexp T) •
        (Matrix.of fun a b : J => contract (T.tauZ (p none)) (fun a => p (some a)) a.1 b.1) := by
    refine Matrix.ext fun a b => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      ← Iso3.LP_x]
    conv_lhs => rw [pt_eta p]
    rw [Iso3.eval_LP T _ hz]
    simp only [MvPolynomial.eval_X, Option.elim]
  rw [e, Matrix.det_smul, Fintype.card_coe]

/-- the array `z^N τ_z` at a point -/
theorem ctr_eval (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0) :
    OrbTrans.ctr (fun u v w => MvPolynomial.eval p (OrbTrans.tauP T u v w)) (fun a => p (some a)) =
      (p none ^ T.Nbig.toNat) • contract (T.tauZ (p none)) (fun a => p (some a)) := by
  rw [OrbTrans.ctr_tauP_eval, PInt.Mpoly_map_hom T (MvPolynomial.eval p) (by rw [MvPolynomial.eval_X]; exact hz)]
  simp only [MvPolynomial.eval_X]

theorem blk_det (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0) :
    (OrbTrans.blk (fun u v w => MvPolynomial.eval p (OrbTrans.tauP T u v w)) (fun a => p (some a)) J).det =
      (p none ^ T.Nbig.toNat) ^ J.card *
        (Matrix.of fun a b : J => contract (T.tauZ (p none)) (fun a => p (some a)) a.1 b.1).det := by
  have e : OrbTrans.blk (fun u v w => MvPolynomial.eval p (OrbTrans.tauP T u v w)) (fun a => p (some a)) J =
      (p none ^ T.Nbig.toNat) •
        (Matrix.of fun a b : J => contract (T.tauZ (p none)) (fun a => p (some a)) a.1 b.1) := by
    refine Matrix.ext fun a b => ?_
    show OrbTrans.ctr _ _ a.1 b.1 = _
    rw [ctr_eval T p hz]; rfl
  rw [e, Matrix.det_smul, Fintype.card_coe]

theorem ker_iff (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0) (g : Idx m₁ m₂ m₃ → ℂ) :
    OrbTrans.ctr (fun u v w => MvPolynomial.eval p (OrbTrans.tauP T u v w)) (fun a => p (some a)) *ᵥ g = 0 ↔
      g ∈ ptKer T (p none) (fun a => p (some a)) := by
  rw [ctr_eval T p hz, Matrix.smul_mulVec, ptKer, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact smul_eq_zero_iff_right (pow_ne_zero _ hz)

/-- **every kernel vector at a point is, up to `δ`, the value of a polynomial kernel field** (the cofactor field
of `OrbTrans.pt_char`) -/
theorem polyField_of_ker {T : Trio m₁ m₂ m₃} (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (p : ZX m₁ m₂ m₃ → ℂ) (g : Idx m₁ m₂ m₃ → ℂ)
    (hker : OrbTrans.ctr (fun u v w => MvPolynomial.eval p (OrbTrans.tauP T u v w)) (fun a => p (some a)) *ᵥ g = 0) :
    ∃ W : Idx m₁ m₂ m₃ → Rp, PolyKernelField T W ∧ ∀ a, MvPolynomial.eval p (W a) =
      (OrbTrans.blk (fun u v w => MvPolynomial.eval p (OrbTrans.tauP T u v w)) (fun a => p (some a)) J).det *
        g a := by
  classical
  set τ' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
    fun u v w => MvPolynomial.eval p (OrbTrans.tauP T u v w) with hτ'
  set X' : Idx m₁ m₂ m₃ → ℂ := fun a => p (some a) with hX'
  set z : K := genPt (none : ZX m₁ m₂ m₃) with hz
  have hz0 : z ≠ 0 := OrbTrans.genZ_ne_zero
  set xP : Idx m₁ m₂ m₃ → Rp := fun a => MvPolynomial.X (some a) with hxP
  set Yg : Idx m₁ m₂ m₃ → Rp := OrbTrans.cofV (OrbTrans.tauP T) xP J (fun a => MvPolynomial.C (g a)) with hYg
  refine ⟨Yg, ?_, fun a => ?_⟩
  · have hM : ∀ a k, algebraMap Rp K (OrbTrans.ctr (OrbTrans.tauP T) xP a k) = z ^ T.Nbig.toNat * omegaGen T a k := by
      intro a k
      have h := congrFun (congrFun T.Mpoly_map a) k
      rw [OrbTrans.Mpoly_eq_ctr] at h
      exact h
    show (omegaGen T).mulVecLin _ = 0
    rw [Matrix.mulVecLin_apply]
    refine OrbTrans.mulVec_zero_of_rows (omegaGen T) J hJ hdet _ fun a ha => ?_
    have h := congrArg (algebraMap Rp K) (OrbTrans.cofV_rows (OrbTrans.tauP T) xP J (fun a => MvPolynomial.C (g a)) a ha)
    rw [map_zero] at h
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hM, mul_assoc, ← Finset.mul_sum] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero _ hz0)
    · exact h
  · have h := OrbTrans.cofV_map (MvPolynomial.eval p : Rp →+* ℂ) (OrbTrans.tauP T) xP J
      (fun a => MvPolynomial.C (g a)) a
    simp only [hxP, MvPolynomial.eval_X, MvPolynomial.eval_C] at h
    rw [hYg, hxP, h]
    exact OrbTrans.cofV_ker τ' X' J g hker a

/-- **two systems of values agree on the kernel at a point up to a permutation of the orbit** -/
theorem ident_pt {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n)
    (hd1 : ∀ u ∈ S3.O15.orbitSet ED sℓ, 1 ≤ ED.d u) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0)
    (hM : (Matrix.of fun a b : J => contract (T.tauZ (p none)) (fun a => p (some a)) a.1 b.1).det ≠ 0)
    {Lam Lam' : Fin ED.n → Idx m₁ m₂ m₃ → ℂ} (h1 : S3.G16.BranchVal ED p Lam)
    (h2 : S3.G16.BranchVal ED p Lam') {s : Fin ED.n} (hs : s ∈ S3.O15.orbitSet ED sℓ) :
    ∃ t ∈ S3.O15.orbitSet ED sℓ, ∀ g ∈ ptKer T (p none) (fun a => p (some a)),
      OrbTrans.dotF (Lam s) g = OrbTrans.dotF (Lam' t) g := by
  classical
  by_contra H
  simp only [not_exists, not_and, not_forall, exists_prop] at H
  obtain ⟨g, hg, hall⟩ := S3.O15.exists_forall_ne_zero (ptKer T (p none) (fun a => p (some a)))
    (fun t => OrbTrans.dotL (Lam s) - OrbTrans.dotL (Lam' t)) (S3.O15.orbitFinset ED sℓ) (fun t ht => by
      have ht' : t ∈ S3.O15.orbitSet ED sℓ := by rw [← S3.O15.coe_orbitFinset]; exact ht
      obtain ⟨g, hg, hne⟩ := H t ht'
      refine ⟨g, hg, ?_⟩
      rw [LinearMap.sub_apply]
      exact sub_ne_zero.2 hne)
  obtain ⟨W, hW, hWe⟩ := polyField_of_ker J hJ hdet p g ((ker_iff T p hz g).2 hg)
  set δ := (OrbTrans.blk (fun u v w => MvPolynomial.eval p (OrbTrans.tauP T u v w)) (fun a => p (some a)) J).det
    with hδdef
  have hδ : δ ≠ 0 := by
    rw [hδdef, blk_det T J p hz]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) hM
  have hp1 : MvPolynomial.eval p (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det ≠ 0 := by
    rw [eval_omegaP_det T J p hz]; exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ hz)) hM
  have hfield : ∀ L : Idx m₁ m₂ m₃ → ℂ, Iso3.fieldAt L p W = δ * OrbTrans.dotF L g := by
    intro L
    simp only [Iso3.fieldAt, OrbTrans.dotF, hWe, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨t, ht, heq⟩ := PtOrb.orbit_match ED J hJ hdet sℓ hd1 hW hp1 h1 h2 hs
  rw [hfield, hfield] at heq
  have ht' : t ∈ S3.O15.orbitFinset ED sℓ := by
    have : t ∈ (↑(S3.O15.orbitFinset ED sℓ) : Set (Fin ED.n)) := by rw [S3.O15.coe_orbitFinset]; exact ht
    exact this
  apply hall t ht'
  rw [LinearMap.sub_apply]
  show OrbTrans.dotF (Lam s) g - OrbTrans.dotF (Lam' t) g = 0
  rw [mul_left_cancel₀ hδ heq, sub_self]

/-! ## Part B: a principal block at a point -/

/-- **a principal block of size the generic rank, invertible at the point and generically** -/
theorem principal_at (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0)
    (hr : (contract (T.tauZ (p none)) (fun a => p (some a))).rank = (omegaGen T).rank) :
    ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
      (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 ∧
      (Matrix.of fun a b : J => contract (T.tauZ (p none)) (fun a => p (some a)) a.1 b.1).det ≠ 0 := by
  classical
  obtain ⟨J, hJ, hd⟩ := S3.exists_principal_det_ne_zero _ (contract_skew T (p none) (fun a => p (some a)))
  have hd' : (Matrix.of fun a b : J => contract (T.tauZ (p none)) (fun a => p (some a)) a.1 b.1).det ≠ 0 := hd
  refine ⟨J, hJ.trans hr, fun h0 => ?_, hd'⟩
  have hmap : algebraMap Rp K (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det =
      ((genPt (none : ZX m₁ m₂ m₃) : K) ^ S3.Dexp T) ^ J.card *
        (Matrix.of fun a b : J => omegaGen T a.1 b.1).det := by
    have e : (algebraMap Rp K).mapMatrix (Matrix.of fun a b : J => S3.omegaP T a.1 b.1) =
        (genPt (none : ZX m₁ m₂ m₃) : K) ^ S3.Dexp T • (Matrix.of fun a b : J => omegaGen T a.1 b.1) := by
      ext a b
      have := congrFun (congrFun (S3.map_omegaP T) a.1) b.1
      simpa using this
    rw [RingHom.map_det, e, Matrix.det_smul, Fintype.card_coe]
  rw [h0, mul_zero] at hmap
  have h1 : (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det = 0 :=
    IsFractionRing.injective Rp K (by rw [hmap, map_zero])
  have e := eval_omegaP_det T J p hz
  rw [h1, map_zero] at e
  exact hd' ((mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ (zpow_ne_zero _ hz)))

/-! ## Part C: the scalar clause -/

/-- `ker` of the contraction at a point lies in every pointwise joint space -/
theorem ptKer_le_ptJoint (T : Trio m₁ m₂ m₃) (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    (hmax : ∀ y, finrank ℂ (LinearMap.range (T3pt T z y)) ≤ finrank ℂ (LinearMap.range (T3pt T z x)))
    (μ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ) : ptKer T z x ≤ ptJoint T z x μ := by
  intro d hd
  rw [mem_ptJoint]
  intro h hh A hA
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3pt T z x))
  have hh' : h ∈ LinearMap.ker (T3pt T z x) := by rw [← ptKer_eq]; exact hh
  have q := (CommutingOps.quotient_pow (T3pt_isAlt3 T z) hmax hC ⟨h, hh'⟩ A ((ptRep_iff T z x h A).1 hA)
    (μ h) (Fintype.card (Idx m₁ m₂ m₃))).1 d (by rw [← ptKer_eq]; exact hd)
  have e : (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) = LinearMap.id := rfl
  rw [ptKer_eq, e]
  exact q

/-- the form of a pair is affine in `β` -/
theorem formAt_add_smul (T : Trio m₁ m₂ m₃) (t : ℂ) (L h w : Idx m₁ m₂ m₃ → ℂ) (β : ℂ) :
    Iso3.formAt T t L (h + β • w) = Iso3.formAt T t L h + β * Iso3.formAt T t L w := by
  simp only [Iso3.formAt, S3.G16.Zt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

set_option maxHeartbeats 3200000 in
/-- **the scalar clause of `PlanePtTrio`** (`w2-a7.tex` l.253–258) -/
theorem scalar_clause {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n)
    (hd1 : ∀ s ∈ S3.O15.orbitSet ED sℓ, ED.d s = 1)
    {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) (D : ActPtData ED f)
    {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ} {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
    {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (PF : PtFacts G T t v ρ)
    (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) (hGP : Iso3.GoodPt G T t v (Iso3.wOf vs a))
    (hq : Iso3.chartPt G T t v vs a ∈ Sp.V) :
    ∀ Lam, S3.G16.BranchVal ED (Iso3.chartPt G T t v vs a) Lam →
      ∀ s ∈ S3.O15.orbitSet ED sℓ, ∀ μ ψ, Iso3.PairForm F a μ ψ (Lam s) →
        ∀ u ∈ F.chartTri.JointSp a μ ψ, F.chartTri.Aa a u = μ • u := by
  classical
  intro Lam hLam s hs μ ps hPF
  refine TriData.scalar_of_finrank_le_two F.chartTri a μ ps ?_
  by_cases hne : F.chartTri.JointSp a μ ps = ⊥
  · rw [hne, finrank_bot]; omega
  set q := Iso3.chartPt G T t v vs a with hq_def
  set w := Iso3.wOf vs a with hw_def
  obtain ⟨-, hwa, hνa', hker⟩ := hGP
  have hνa : G.nu t v w ≠ 0 := fun h => hνa' 0 (by rw [h]; rfl)
  obtain ⟨hmaxq, hrtq, hr0q, -, hμinj, hKpt, hsumq⟩ := ptJoint_facts_of_spec_P Sp D.hzi D.hlam D.rt D.b D.hb
    D.hbK D.hbsp D.hbm D.hk D.hkm D.hkK D.hksp D.hkmin D.A D.hA D.hArep D.hω D.hdist D.htop q hq
  set μ0 : Fin ED.n → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ := fun s => Sp.lamPt hq (ED.lam s) (D.hlam s) with hμ0
  set Lam0 : Fin ED.n → Idx m₁ m₂ m₃ → ℂ := fun s a => Sp.val hq _ (D.hlam s a) with hLam0
  have hLam0b : S3.G16.BranchVal ED q Lam0 := Spec.branchVal Sp D.hlam hq
  have hμ0L : ∀ s g, μ0 s g = OrbTrans.dotF (Lam0 s) g := fun s g => by
    show ∑ i, g i * Sp.val hq _ (D.hlam s i) = ∑ i, Sp.val hq _ (D.hlam s i) * g i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- generic dimensions from the data
  have hkli : LinearIndependent (Kbar m₁ m₂ m₃) D.hk := by
    obtain ⟨e, h1, _⟩ := D.hkmin; exact li_of_minor D.hk e h1
  have hr₀ : finrank (Kbar m₁ m₂ m₃) (kerF (Kbar m₁ m₂ m₃) T) = D.r₀ := by
    have hkspan : Submodule.span (Kbar m₁ m₂ m₃) (Set.range D.hk) = kerF (Kbar m₁ m₂ m₃) T :=
      le_antisymm (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact D.hkK j)) D.hksp
    rw [← hkspan, finrank_span_eq_card hkli, Fintype.card_fin]
  have hrt : ∀ t, finrank (Kbar m₁ m₂ m₃) (jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t)) = D.rt t := fun t => by
    obtain ⟨e, h1, _⟩ := D.hbm t
    have hsp : Submodule.span (Kbar m₁ m₂ m₃) (Set.range (D.b t)) = jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) :=
      le_antisymm (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact D.hbK t j)) (D.hbsp t)
    rw [← hsp, finrank_span_eq_card (li_of_minor (D.b t) e h1), Fintype.card_fin]
  have hrt2 : ∀ t, D.rt t ≤ D.r₀ + 2 * ED.d t := fun t => by
    rw [← hrt t, ← hr₀]; exact PtMul.finrank_joint_le ED t
  -- the rank at `q` and a principal block
  have hz : q none ≠ 0 := Complex.exp_ne_zero t
  have hrk : (contract (T.tauZ (q none)) (fun a => q (some a))).rank = (omegaGen T).rank := by
    have h1 := finrank_ker_add_rank (contract (T.tauZ (q none)) (fun a => q (some a)))
    have h2 := finrank_ker_add_rank (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T))
    have h3 : (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank = (omegaGen T).rank := by
      rw [omega_eq_map, rank_map_field]
    have h4 : finrank ℂ (LinearMap.ker (contract (T.tauZ (q none)) (fun a => q (some a))).mulVecLin) = D.r₀ :=
      hr0q
    have h5 : finrank (Kbar m₁ m₂ m₃)
        (LinearMap.ker (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).mulVecLin) = D.r₀ := hr₀
    omega
  obtain ⟨J, hJ, hdetJ, hMJ⟩ := principal_at T q hz hrk
  -- `Lam s = Lam0 t0` on the kernel at `q`, with `t0` in the orbit
  have hd1' : ∀ u ∈ S3.O15.orbitSet ED sℓ, 1 ≤ ED.d u := fun u hu => (hd1 u hu).ge
  obtain ⟨t0, ht0, hid⟩ := ident_pt ED sℓ hd1' J hJ hdetJ q hz hMJ hLam hLam0b hs
  -- the hypotheses of `jointSp_ident`
  have hfin : ∀ x, finrank ℂ (ptKer T (Complex.exp t) (scl T t x)) =
      finrank ℂ (LinearMap.ker (T.Lt t x).mulVecLin) := fun x => by
    rw [ptKer_sclE]; exact LinearEquiv.finrank_map_eq _ _
  have heq := ker_eq_sup hker
  have hlt : finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + w))) <
      finrank ℂ ((Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) := by
    rw [hfin, heq, finrank_sup_span hνa, LinearEquiv.finrank_map_eq, finrank_K PF]
    exact Nat.add_lt_add_left (by norm_num : 1 < 3) _
  have hsum : ∑ s, finrank ℂ (ptJoint T (Complex.exp t) (scl T t (G.y t v + w)) (μ0 s)) +
      finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + w))) =
      finrank ℂ (Idx m₁ m₂ m₃ → ℂ) + Fintype.card (Fin ED.n) *
        finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + w))) := by
    have h1 : ∀ s, finrank ℂ (ptJoint T (Complex.exp t) (scl T t (G.y t v + w)) (μ0 s)) = D.rt s := fun s => by
      rw [← hrtq s, hKpt s]; rfl
    have h2 : finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + w))) = D.r₀ := hr0q
    rw [Finset.sum_congr rfl fun s _ => h1 s, h2, finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hsumq
  have hinvA := hinv_of_kerA PF F hwa (Iso3.represents_wOf F a) hker
  obtain ⟨h₀, A₀, β, hh, hA, hform, hJS⟩ := jointSp_ident PF F a hνa hinvA μ0 hμinj hlt hsum
  obtain ⟨s', hs'form, hle⟩ := hJS μ ps hne
  -- `1 + μ ≠ 0`
  set i0 : PtIdx T (Complex.exp t) (scl T t (G.y t v + w)) :=
    ⟨((0 : Idx m₁ m₂ m₃ → ℂ), (0 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))), Submodule.zero_mem _,
      fun u p => by simp [tauPt]⟩ with hi0
  have h1μ : 1 + μ ≠ 0 := by
    intro h0
    have e0 := hPF (h₀ i0) (hh i0) (A₀ i0) (hA i0) 0
    have e1 := hPF (h₀ i0) (hh i0) (A₀ i0) (hA i0) 1
    rw [h0, zero_mul, zero_mul, add_zero] at e0
    rw [h0, zero_mul, one_mul, ← e0, zero_add] at e1
    have hμ0 : μ = 0 := e1.symm
    rw [hμ0, add_zero] at h0
    exact one_ne_zero h0
  -- `s' = t0`
  have hst : s' = t0 := by
    refine hμinj s' t0 fun i => ?_
    have hP := hPF (h₀ i) (hh i) (A₀ i) (hA i) (β i)
    have e1 : μ0 s' i.1.1 = Iso3.formAt T t (Lam s) (h₀ i + β i • w) := by
      rw [hs'form i, ← hP, mul_div_cancel_left₀ _ h1μ]
    have e2 : Iso3.formAt T t (Lam s) (h₀ i + β i • w) = OrbTrans.dotF (Lam s) i.1.1 := by
      have e3 : h₀ i + β i • w = scl T (-t) i.1.1 := (hform i).symm
      rw [e3]
      show ∑ j, Lam s j * S3.G16.Zt T t (scl T (-t) i.1.1) j = _
      have e4 : S3.G16.Zt T t (scl T (-t) i.1.1) = i.1.1 := scl_scl_neg T t i.1.1
      rw [e4]; rfl
    rw [e1, e2, hid i.1.1 i.2.1, ← hμ0L]
  subst hst
  -- the dimension count
  set V' := F.chartTri.JointSp a μ ps with hV'
  set P := V'.comap (Ksub G T t v).mkQ with hP
  set Q := ptJoint T (Complex.exp t) (scl T t (G.y t v + w)) (μ0 s') with hQ
  set K' := (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) with hK'
  set H := ptKer T (Complex.exp t) (scl T t (G.y t v + w)) with hH
  have hP1 : finrank ℂ V' + finrank ℂ (Ksub G T t v) = finrank ℂ P := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ((Ksub G T t v).mkQ.domRestrict P)
    have h2 : LinearMap.range ((Ksub G T t v).mkQ.domRestrict P) = V' := by
      rw [LinearMap.range_domRestrict, hP, Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]
    have h3 : LinearMap.ker ((Ksub G T t v).mkQ.domRestrict P) = (Ksub G T t v).comap P.subtype := by
      rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ]
    have h4 : finrank ℂ ((Ksub G T t v).comap P.subtype) = finrank ℂ (Ksub G T t v) := by
      have hle : (Ksub G T t v) ≤ P := fun x hx => by
        show (Ksub G T t v).mkQ x ∈ V'
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (Ksub G T t v)).2 hx]; exact Submodule.zero_mem _
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.2 hle]
    rw [h2, h3, h4] at h1
    exact h1
  have hP2 : finrank ℂ (P.map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) = finrank ℂ P :=
    LinearEquiv.finrank_map_eq _ _
  have hK'2 : finrank ℂ K' = finrank ℂ (Ksub G T t v) := LinearEquiv.finrank_map_eq _ _
  have hle' : finrank ℂ (P.map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) ≤
      finrank ℂ ↥(Q ⊔ K') := Submodule.finrank_mono hle
  have hsupinf := Submodule.finrank_sup_add_finrank_inf_eq Q K'
  have hHQ : H ≤ Q ⊓ K' := by
    refine le_inf (ptKer_le_ptJoint T _ _ hmaxq (μ0 s')) ?_
    rw [hH, ptKer_sclE, heq]
    refine Submodule.map_mono (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 ?_))
    exact hwa
  have hH2 := Submodule.finrank_mono hHQ
  have hQ1 : finrank ℂ Q = D.rt s' := by rw [hQ, ← hrtq s', hKpt s']; rfl
  have hH1 : finrank ℂ H = D.r₀ := hr0q
  have h2d := hrt2 s'
  rw [hd1 s' ht0] at h2d
  show finrank ℂ V' ≤ 2
  omega

end PtSc

end S45

end Circle
