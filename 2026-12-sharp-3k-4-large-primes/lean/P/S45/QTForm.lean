import P.S45.QOnePoleGlue
import P.S45.OnePoleDesc

/-!
# S45/QTForm — the T-form infrastructure for the quarter section (closed pattern, `fieldXRange`)

Copies (renamed with suffix `C`) of the clA-specific pieces of PoleT, PIntT, PoleTU, OnePoleDesc and
OnePoleAssembleT, with `clA ↦ clC`, `CompatT ↦ CompatTcl … clC`, `T.fieldX Q clA c ↦ fieldXRange T Q lo hi c`
(the quarter section's field, powers in `[lo, hi]`), `secF ↦ secFR` (its substituted vector). The proofs are the
originals. Main outputs: `lamT_eqC` (`ψb(λ_s(κ ∘ Y)) = lamL ED ψb s (ι ∘ h)`), `ker_secFC` (the kernel equation of `h`),
`exists_compatTC`, `compat_of_compatTC`, `exists_coeff_familyTC`, `det_Gmat_neC`.
-/

open MvPolynomial Finset
open scoped Matrix

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "KT" => Trio.KT m₁ m₂ m₃

theorem substT_substTQC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    substT T Q clC (substTQ Q f) = substA T Q clC f := by
  have : (substT T Q clC).comp (aeval (R := ℂ) fun o : ZX m₁ m₂ m₃ =>
      Option.elim o (X none ^ Q) (fun a => X (some a)) : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] _).toRingHom =
      substA T Q clC := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
    · simp [substT, substA]
    · rcases o with _ | a <;> simp [substT, substA]
  exact congrArg (fun F : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* FTA m₁ m₂ m₃ => F f) this


theorem compat_of_compatTC {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {κ : Trio.KT m₁ m₂ m₃ →+* 𝕂}
    (hκ : IsRootEmb Q κ) {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : 𝕂 →+* Ω}
    (h : CompatTcl T Q clC κ ι ψb) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : ψb (polyBar f) = ι (substA T Q clC f) := by
  rw [← substT_substTQC, ← h, polyBar, ← hκ, S3.IK.psiQ_algebraMap]


/-- the substituted field of a section: `h_a = Σ_u c_{a,u}(p) T^u` over the digits of `a` -/
def secFR (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (a : Idx m₁ m₂ m₃) : FTA m₁ m₂ m₃ :=
  ∑ u ∈ Finset.Icc (lo a) (hi a), cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * TF ^ u

section rho

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃} {Ω : Type} [Field Ω]
  {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kbar m₁ m₂ m₃ →+* Ω}

theorem compatT_CC (h : CompatTcl T Q clC κ ι ψb) (z : ℂ) :
    ψb (κ (algebraMap ℂ (Trio.KT m₁ m₂ m₃) z)) = ι (cC z) := by
  have := h (MvPolynomial.C z)
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at this
  rw [this, substT, MvPolynomial.algebraMap_eq, eval₂Hom_C]

theorem compatT_TC (h : CompatTcl T Q clC κ ι ψb) : ψb (κ Trio.varT) = ι TF := by
  have := h (X none)
  rw [substT, eval₂Hom_X'] at this
  exact this

theorem compatT_XC (h : CompatTcl T Q clC κ ι ψb) (a : Idx m₁ m₂ m₃) :
    ψb (κ (Trio.varX a)) = ι (xA T Q clC a) := by
  have := h (X (some a))
  rw [substT, eval₂Hom_X'] at this
  exact this

/-- `ρ(G(T)) = ι(G(T))` entrywise -/
theorem compatT_GmatC (h : CompatTcl T Q clC κ ι ψb) (a' a : Idx m₁ m₂ m₃) :
    ψb (κ (T.Gmat Q clC a' a)) = ι (GA T Q clC a' a) := by
  unfold Trio.Gmat GA gridL
  simp only [Matrix.of_apply]
  split_ifs
  · rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_mul, map_mul, map_zpow₀, map_zpow₀, compatT_CC h, compatT_TC h, ← PInt.TF_zpow, map_mul ι, map_zpow₀ ι]
    rfl
  · simp

/-- `ρ(p(T,x)) = ι(p)` when `det G ≠ 0` -/
theorem compatT_pOfXC (h : CompatTcl T Q clC κ ι ψb) (hdet : (GA T Q clC).det ≠ 0) (b : Idx m₁ m₂ m₃) :
    ψb (κ (T.pOfX Q clC b)) = ι (pF b) := by
  classical
  set ρ := ψb.comp κ with hρ
  have hG : (T.Gmat Q clC).transpose.map ρ = (GA T Q clC).transpose.map ι := by
    ext i j; exact compatT_GmatC h j i
  have hx : (fun a => ρ (Trio.varX a)) = (GA T Q clC).transpose.map ι *ᵥ (fun a => ι (pF a)) := by
    funext a
    rw [RingHom.comp_apply, compatT_XC h, xA, map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, map_mul]
    exact Finset.sum_congr rfl fun a' _ => mul_comm _ _
  have hdet' : ((GA T Q clC).transpose.map ι).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
    exact (map_ne_zero ι).2 hdet
  have e : ρ (T.pOfX Q clC b) = ((T.Gmat Q clC).transpose⁻¹.map ρ *ᵥ fun a => ρ (Trio.varX a)) b := by
    rw [Trio.pOfX]; exact RingHom.map_mulVec ρ _ _ b
  show ρ (T.pOfX Q clC b) = _
  rw [e, map_inv_matrix, hG, hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet'),
    Matrix.one_mulVec]

/-- **the section's field maps to the substituted section**: `ρ(fieldX c) = ι(h)` -/
theorem rho_fieldXC (h : CompatTcl T Q clC κ ι ψb) (hdet : (GA T Q clC).det ≠ 0)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃) :
    ψb (κ (fieldXRange T Q lo hi c a)) = ι (secFR T Q lo hi c a) := by
  rw [fieldXRange, secFR, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, map_mul, map_zpow₀, map_zpow₀, compatT_TC h, map_zpow₀, iota_cF_poly]
  congr 1
  rw [MvPolynomial.aeval_def]
  change (ψb.comp κ) (eval₂ _ _ _) = _
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · ext z; exact compatT_CC h z
  · funext b; exact compatT_pOfXC h hdet b

/-- **`λ_s` of the section's field**: `ψb(λ_s(κ ∘ fieldX c)) = lamL ED ψb s (ι ∘ h)` -/
theorem lamT_eqC (h : CompatTcl T Q clC κ ι ψb) (hdet : (GA T Q clC).det ≠ 0) (ED : EigenData T) (s : Fin ED.n)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    ψb (lamT ED s κ (fieldXRange T Q lo hi c)) = PInt.lamL ED ψb s (fun a => ι (secFR T Q lo hi c a)) := by
  rw [lamT, lam_map]
  congr 1
  funext a
  exact rho_fieldXC h hdet lo hi c a

/-- **the kernel equation after substitution** -/
theorem ker_secFC (h : CompatTcl T Q clC κ ι ψb) (hdet : (GA T Q clC).det ≠ 0)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hK : KernelT T Q (fieldXRange T Q lo hi c)) :
    (contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA T Q clC)).mulVec (secFR T Q lo hi c) = 0 := by
  set ρ := ψb.comp κ with hρ
  funext v
  apply ι.injective
  rw [Pi.zero_apply, map_zero, RingHom.map_mulVec]
  have h0 := congrFun hK v
  have h1 := congrArg ρ h0
  rw [RingHom.map_mulVec, Pi.zero_apply, map_zero] at h1
  rw [← h1]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, contract, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [hρ, RingHom.comp_apply, RingHom.comp_apply, compatT_XC h, PInt.tauZ_map, PInt.tauZ_map, PInt.tauZ_map,
      map_pow, map_pow, map_pow, compatT_TC h]
  · exact (rho_fieldXC h hdet lo hi c b).symm

end rho
section emb

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]


/-- `substT` is injective when `substA` is (cyclic norm) -/
theorem substT_injectiveC (hinj : Function.Injective (substA T Q clC)) :
    Function.Injective (substT T Q clC) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have hNf : (∏ j ∈ range Q, S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j f) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ h => hf0 (S3.Orb.rotN_injective Q j (by rw [h, map_zero]))
  obtain ⟨g, hg⟩ := S3.Orb.fixedPoly Q (S3.Orb.rotN_prod_range Q f)
  have h0 : substT T Q clC (∏ j ∈ range Q, S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j f) = 0 := by
    rw [map_prod]
    exact prod_eq_zero (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne Q))) (by rw [S3.Orb.rotN_zero]; exact hf)
  rw [← hg, substT_substTQC] at h0
  have hg0 : g = 0 := hinj (by rw [h0, map_zero])
  rw [hg0, S3.Orb.substTQ_zero] at hg
  exact hNf hg.symm

/-- **every old-compatible datum is compatible with some root embedding** -/
theorem exists_compatTC (hinj : Function.Injective (substA T Q clC)) {Ω : Type} [Field Ω]
    (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clC f)) :
    ∃ κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsRootEmb Q κ ∧ CompatTcl T Q clC κ ι ψb := by
  classical
  set zb : Kbar m₁ m₂ m₃ := polyBar (X none) with hzb
  set P : Polynomial (Kbar m₁ m₂ m₃) := Polynomial.X ^ Q - Polynomial.C zb with hP
  have hPm : P.Monic := Polynomial.monic_X_pow_sub_C zb (NeZero.ne Q)
  -- `ι T` is a root of `P` mapped by `ψb`
  have hroot : ι TF ∈ (P.map ψb).roots := by
    rw [Polynomial.mem_roots (hPm.map ψb).ne_zero, Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, hzb, hc, substA, eval₂Hom_X', Option.elim, map_pow, sub_self]
  rw [← hPm.roots_map_of_card_eq_natDegree ψb IsAlgClosed.card_roots_eq_natDegree] at hroot
  obtain ⟨t, htP, htι⟩ := Multiset.mem_map.1 hroot
  have htQ : t ^ Q = zb := by
    have := (Polynomial.mem_roots hPm.ne_zero).1 htP
    rw [Polynomial.IsRoot, hP, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at this
    exact this
  -- the evaluation `T ↦ t`, `x ↦ x`
  let ev : Rx →+* Kbar m₁ m₂ m₃ :=
    eval₂Hom (algebraMap ℂ (Kbar m₁ m₂ m₃)) fun o => Option.elim o t fun a => polyBar (X (some a))
  have hev : ψb.comp ev = ι.comp (substT T Q clC) := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
    · have h1 := hc (MvPolynomial.C z)
      simp only [RingHom.comp_apply, ev, eval₂Hom_C, substT]
      rw [substA, eval₂Hom_C] at h1
      rw [← h1]
      congr 1
    · rcases o with _ | a
      · simp only [RingHom.comp_apply, ev, eval₂Hom_X', Option.elim, substT, htι]
      · simp only [RingHom.comp_apply, ev, eval₂Hom_X', Option.elim, substT]
        rw [hc, substA, eval₂Hom_X']
        rfl
  have hevi : Function.Injective ev := by
    intro f g h
    have := congrArg ψb h
    change (ψb.comp ev) f = (ψb.comp ev) g at this
    rw [hev, RingHom.comp_apply, RingHom.comp_apply] at this
    exact substT_injectiveC T Q hinj (ι.injective this)
  let κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃ := IsFractionRing.lift hevi
  have hκalg : ∀ f : Rx, κ (algebraMap Rx (Trio.KT m₁ m₂ m₃) f) = ev f := fun f =>
    IsFractionRing.lift_algebraMap _ _
  refine ⟨κ, fun y => ?_, fun f => ?_⟩
  · have : κ.comp (S3.IK.psiQ Q) = algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) := by
      refine IsFractionRing.ringHom_ext (A := Rx) fun f => ?_
      simp only [RingHom.comp_apply, S3.IK.psiQ_algebraMap, hκalg]
      have e : ev.comp (aeval (R := ℂ) fun o : ZX m₁ m₂ m₃ =>
          Option.elim o (X none ^ Q) (fun a => X (some a)) : Rx →ₐ[ℂ] Rx).toRingHom =
          (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).comp (algebraMap Rx (Kzx m₁ m₂ m₃)) := by
        refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, ev,
            MvPolynomial.algebraMap_eq, eval₂Hom_C]
          rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
            ← IsScalarTower.algebraMap_apply]
        · rcases o with _ | a
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Option.elim,
              map_pow, ev, eval₂Hom_X', htQ, hzb, polyBar]
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Option.elim, ev,
              eval₂Hom_X', polyBar]
      exact congrArg (fun F : Rx →+* Kbar m₁ m₂ m₃ => F f) e
    exact congrArg (fun F : Kzx m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃ => F y) this
  · rw [hκalg]
    exact congrArg (fun F : Rx →+* Ω => F f) hev

end emb
theorem exists_shiftC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] :
    ∃ M : ℕ, ∀ a, ∀ u ∈ T.digitsOfArc Q clC a, 0 ≤ (M : ℤ) + u := by
  refine ⟨univ.sup fun a => (T.digitsOfArc Q clC a).sup fun u => u.natAbs, fun a u hu => ?_⟩
  have h1 : u.natAbs ≤ (T.digitsOfArc Q clC a).sup fun u => u.natAbs :=
    Finset.le_sup (f := fun u : ℤ => u.natAbs) hu
  have h2 : ((T.digitsOfArc Q clC a).sup fun u => u.natAbs) ≤
      univ.sup fun a => (T.digitsOfArc Q clC a).sup fun u => u.natAbs :=
    Finset.le_sup (f := fun a => (T.digitsOfArc Q clC a).sup fun u : ℤ => u.natAbs) (mem_univ a)
  have h3 : -((u.natAbs : ℕ) : ℤ) ≤ u := by rw [Int.natCast_natAbs]; exact neg_abs_le u
  have h4 : ((u.natAbs : ℕ) : ℤ) ≤ ((univ.sup fun a => (T.digitsOfArc Q clC a).sup fun u => u.natAbs : ℕ) : ℤ) := by
    exact_mod_cast h1.trans h2
  linarith

/-- `T^M G(T)` with polynomial entries -/
def GpolyC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (M : ℕ) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Polynomial ℂ) := fun a' a =>
  if listOf a' = listOf a then
    ∑ u ∈ T.digitsOfArc Q clC a,
      Polynomial.C (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q clC (listOf a) u) *
        Polynomial.X ^ ((M : ℤ) + u).toNat
  else 0

theorem Gpoly_mapC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] {M : ℕ}
    (hM : ∀ a, ∀ u ∈ T.digitsOfArc Q clC a, 0 ≤ (M : ℤ) + u) (a' a : Idx m₁ m₂ m₃) :
    evT (GpolyC T Q M a' a) = (Trio.varT : KT) ^ M * T.Gmat Q clC a' a := by
  unfold GpolyC Trio.Gmat
  split_ifs
  · rw [map_sum, Finset.mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [map_mul, map_pow, evT_C, evT_X, ← zpow_natCast (Trio.varT : KT) ((M : ℤ) + u).toNat,
      Int.toNat_of_nonneg (hM a u hu), zpow_add₀ varT_ne, zpow_natCast]
    ring
  · simp

/-- `D(T) p(T,x)` is polynomial, `D = det(T^M G(T))ᵀ` -/
theorem pOfX_polyC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hdet : (T.Gmat Q clC).det ≠ 0) :
    ∃ (D : Polynomial ℂ) (P : Idx m₁ m₂ m₃ → Rx), D ≠ 0 ∧
      ∀ b, evT D * T.pOfX Q clC b = algebraMap Rx KT (P b) := by
  classical
  obtain ⟨M, hM⟩ := exists_shiftC T Q
  set G' := GpolyC T Q M with hG'
  set A' : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) KT := (G'.transpose).map evT with hA'def
  have hA' : A' = ((Trio.varT : KT) ^ M) • (T.Gmat Q clC).transpose := by
    ext i j
    simp only [hA'def, Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact Gpoly_mapC T Q hM j i
  have hGp : (T.Gmat Q clC).transpose *ᵥ T.pOfX Q clC = Trio.varX := by
    rw [Trio.pOfX, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (by rwa [Matrix.det_transpose])), Matrix.one_mulVec]
  have hA'p : A' *ᵥ T.pOfX Q clC = ((Trio.varT : KT) ^ M) • Trio.varX := by
    rw [hA', Matrix.smul_mulVec, hGp]
  have hadj := congrArg (fun v => A'.adjugate *ᵥ v) hA'p
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hadj
  have hdetA : A'.det = evT (G'.transpose.det) := by
    rw [hA'def, RingHom.map_det]; rfl
  have hadjA : A'.adjugate = (G'.transpose.adjugate).map evT := by
    rw [hA'def]; exact (RingHom.map_adjugate evT _).symm
  refine ⟨G'.transpose.det, fun b => ∑ a, Polynomial.aeval (X none : Rx) ((G'.transpose).adjugate b a) *
    X none ^ M * X (some a), ?_, fun b => ?_⟩
  · intro h0
    have h1 : A'.det = 0 := by rw [hdetA, h0, map_zero]
    rw [hA', Matrix.det_smul, Matrix.det_transpose] at h1
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ varT_ne)) hdet h1
  · have hb : A'.det * T.pOfX Q clC b = (Trio.varT : KT) ^ M * (A'.adjugate *ᵥ Trio.varX) b := by
      have := congrFun hadj b
      simpa only [Pi.smul_apply, smul_eq_mul] using this
    rw [← hdetA, hb, hadjA]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_pow, Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [evT_eq]
    show (algebraMap Rx KT (X none)) ^ M * (algebraMap Rx KT _ * algebraMap Rx KT (X (some a))) = _
    ring

/-- **the section's field has a polynomial denominator in `T`** -/
theorem fieldX_denC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hdet : (T.Gmat Q clC).det ≠ 0)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    ∃ (p : Polynomial ℂ) (V : Idx m₁ m₂ m₃ → Rx), p ≠ 0 ∧
      ∀ a, evT p * fieldXRange T Q lo hi c a = algebraMap Rx KT (V a) := by
  classical
  obtain ⟨D, P, hD, hP⟩ := pOfX_polyC T Q hdet
  obtain ⟨Dt, hDt⟩ : ∃ Dt : Polynomial ℂ, Dt = Polynomial.X * D := ⟨_, rfl⟩
  have hDt0 : Dt ≠ 0 := by rw [hDt]; exact mul_ne_zero Polynomial.X_ne_zero hD
  have hTinv : (Trio.varT : KT)⁻¹ ∈ Sden Dt :=
    ⟨1, Polynomial.aeval (X none : Rx) D, by
      rw [pow_one, hDt, map_mul, evT_X, ← evT_eq, mul_comm (Trio.varT : KT), mul_assoc,
        mul_inv_cancel₀ varT_ne, mul_one]⟩
  have hT : (Trio.varT : KT) ∈ Sden Dt := mem_Sden_alg Dt (X none)
  have hp : ∀ b, T.pOfX Q clC b ∈ Sden Dt := fun b =>
    ⟨1, X none * P b, by
      rw [pow_one, hDt, map_mul, evT_X, mul_assoc, hP b, map_mul]; rfl⟩
  have hzpow : ∀ u : ℤ, (Trio.varT : KT) ^ u ∈ Sden Dt := by
    intro u
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg u
    · rw [zpow_natCast]; exact pow_mem hT n
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hTinv n
  have haeval : ∀ q : MvPolynomial (Idx m₁ m₂ m₃) ℂ, aeval (T.pOfX Q clC) q ∈ Sden Dt := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C z => rw [aeval_C]; exact (Sden Dt).algebraMap_mem z
    | add p q hp' hq' => rw [map_add]; exact add_mem hp' hq'
    | mul_X p b hp' => rw [map_mul, aeval_X]; exact mul_mem hp' (hp b)
  have hmem : ∀ a, fieldXRange T Q lo hi c a ∈ Sden Dt := fun a =>
    sum_mem fun u _ => mul_mem (haeval _) (hzpow u)
  choose e V hV using hmem
  refine ⟨Dt ^ (∑ a, e a), fun a => Polynomial.aeval (X none : Rx) Dt ^ (∑ b, e b - e a) * V a,
    pow_ne_zero _ hDt0, fun a => ?_⟩
  have hle : e a ≤ ∑ b, e b := Finset.single_le_sum (fun b _ => Nat.zero_le (e b)) (mem_univ a)
  show evT (Dt ^ (∑ b, e b)) * _ = algebraMap Rx KT (Polynomial.aeval (X none : Rx) Dt ^ (∑ b, e b - e a) * V a)
  rw [map_mul (algebraMap Rx KT), map_pow (algebraMap Rx KT), ← evT_eq, ← hV a, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle, map_pow]

/-- **descent of the section's field** -/
theorem fieldX_descentC (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hdet : (T.Gmat Q clC).det ≠ 0)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hK : KernelT T Q (fieldXRange T Q lo hi c)) :
    ∃ (B : Polynomial ℂ) (R : ℕ → Idx m₁ m₂ m₃ → Rx), B ≠ 0 ∧ (∀ i, PolyKernelField T (R i)) ∧
      ∀ a, fieldXRange T Q lo hi c a = ∑ i ∈ range Q, (Q : KT)⁻¹ * Trio.varT ^ (-(i : ℤ)) *
        S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (R i a) /
          algebraMap Rx (Kzx m₁ m₂ m₃) (Polynomial.aeval (X none : Rx) B)) := by
  classical
  obtain ⟨p, V, hp, hV⟩ := fieldX_denC T Q hdet lo hi c
  obtain ⟨B, r, hB, hBr⟩ := exists_expand_mul p hp Q
  set Bz : Rx := Polynomial.aeval (X none : Rx) B with hBz
  have hH : evT (Polynomial.expand ℂ Q B) = algebraMap Rx KT (substTQ Q Bz) := by
    rw [evT_eq, Polynomial.expand_aeval]
    congr 1
    rw [hBz, substTQ, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
  have hBz0 : Bz ≠ 0 := by
    intro h0
    apply hB
    apply Polynomial.toMvPolynomial_injective (R := ℂ) (none : ZX m₁ m₂ m₃)
    rw [map_zero]; exact h0
  have hH0 : algebraMap Rx KT (substTQ Q Bz) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Rx KT)).2 fun h =>
      hBz0 (S3.IK.substTQ_injective Q (by rw [h, S3.Orb.substTQ_zero]))
  set W : Idx m₁ m₂ m₃ → Rx := fun a => Polynomial.aeval (X none : Rx) r * V a with hWdef
  have hW : ∀ a, algebraMap Rx KT (substTQ Q Bz) * fieldXRange T Q lo hi c a = algebraMap Rx KT (W a) := by
    intro a
    rw [← hH, hBr, map_mul, mul_comm (evT p), mul_assoc, hV a, hWdef, map_mul, ← evT_eq]
  have hfix : ∀ (i : ℕ) a, S3.Orb.rotN Q 1 (∑ j ∈ range Q, S3.Orb.rotN Q j (X none ^ i * W a)) =
      ∑ j ∈ range Q, S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j (X none ^ i * W a) := by
    intro i a
    rw [map_sum]
    simp only [S3.Orb.rotN_comp]
    rw [← S3.Orb.sum_shift Q (fun j => S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j (X none ^ i * W a))
      (by simp only [S3.Orb.rotN_Q, S3.Orb.rotN_zero])]
    exact sum_congr rfl fun j _ => by rw [add_comm]
  choose R hR using fun (i : ℕ) a => S3.Orb.fixedPoly Q (hfix i a)
  have hσ : ∀ (j i : ℕ) a, S3.Orb.σn Q j ((Trio.varT : KT) ^ i * fieldXRange T Q lo hi c a) *
      algebraMap Rx KT (substTQ Q Bz) = algebraMap Rx KT (S3.Orb.rotN Q j (X none ^ i * W a)) := by
    intro j i a
    rw [← σn_psiQ_alg Q j Bz, ← map_mul, ← S3.Orb.σn_alg]
    congr 1
    rw [mul_assoc, mul_comm (fieldXRange T Q lo hi c a), hW a]
    show (algebraMap Rx KT (X none)) ^ i * algebraMap Rx KT (W a) = _
    rw [← map_pow, ← map_mul]
  have hpsi : ∀ (i : ℕ) a, S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (R i a)) =
      ∑ j ∈ range Q, S3.Orb.σn Q j ((Trio.varT : KT) ^ i * fieldXRange T Q lo hi c a) *
        algebraMap Rx KT (substTQ Q Bz) := by
    intro i a
    rw [S3.IK.psiQ_algebraMap, hR i a, map_sum]
    exact sum_congr rfl fun j _ => (hσ j i a).symm
  have hBpsi : S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) Bz) = algebraMap Rx KT (substTQ Q Bz) :=
    S3.IK.psiQ_algebraMap Q Bz
  refine ⟨B, R, hB, fun i => ?_, fun a => ?_⟩
  · -- the kernel equation
    show (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (R i a)) ∈ Hgen T
    rw [Hgen, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext w
    apply (S3.IK.psiQ Q).injective
    rw [Pi.zero_apply, map_zero, RingHom.map_mulVec]
    have hom : (omegaGen T).map (S3.IK.psiQ Q) = contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX := by
      ext v u
      simp only [Matrix.map_apply, omegaGen, contract, map_sum, map_mul, PInt.tauZ_map, S3.IK.psiQ_z,
        S3.IK.psiQ_x]
    have hvec : (fun a => S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (R i a))) =
        algebraMap Rx KT (substTQ Q Bz) •
          ∑ j ∈ range Q, fun a => S3.Orb.σn Q j ((Trio.varT : KT) ^ i * fieldXRange T Q lo hi c a) := by
      funext a
      rw [hpsi, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      exact sum_congr rfl fun j _ => mul_comm _ _
    have hcomp : (Function.comp (S3.IK.psiQ Q) fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (R i a)) =
        fun a => S3.IK.psiQ Q (algebraMap Rx (Kzx m₁ m₂ m₃) (R i a)) := rfl
    rw [hcomp, hvec, hom, Matrix.mulVec_smul, Matrix.mulVec_sum]
    have hj : ∀ j, contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX *ᵥ
        (fun a => S3.Orb.σn Q j ((Trio.varT : KT) ^ i * fieldXRange T Q lo hi c a)) = 0 := by
      intro j
      funext v
      have h1 := RingHom.map_mulVec (S3.Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j)
        (contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX) (fun a => (Trio.varT : KT) ^ i * fieldXRange T Q lo hi c a) v
      have hmap : (contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX).map (S3.Orb.σn (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j) =
          contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX := by
        ext v' u'; exact σn_omega Q T j v' u'
      have h0 : (contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX *ᵥ
          fun a => (Trio.varT : KT) ^ i * fieldXRange T Q lo hi c a) = 0 := by
        have : (fun a => (Trio.varT : KT) ^ i * fieldXRange T Q lo hi c a) = (Trio.varT : KT) ^ i • fieldXRange T Q lo hi c := rfl
        rw [this, Matrix.mulVec_smul]
        have hK' : contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX *ᵥ fieldXRange T Q lo hi c = 0 := hK
        rw [hK', smul_zero]
      rw [h0, Pi.zero_apply, map_zero, hmap] at h1
      rw [Pi.zero_apply]
      exact h1.symm
    simp only [hj, Finset.sum_const_zero, smul_zero, Pi.zero_apply]
  · conv_lhs => rw [S3.Orb.avg_expand Q (fieldXRange T Q lo hi c a)]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    rw [map_div₀, hBpsi, eq_div_iff hH0, hpsi, Finset.sum_mul]


/-- **coefficient family for the section's field** -/
theorem exists_coeff_familyTC {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (Q : ℕ) [NeZero Q]
    (hii : ∀ Y, PolyKernelField T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃)
    (hinj : Function.Injective (substA T Q clC)) (hdet : (GA T Q clC).det ≠ 0)
    (hdetG : (T.Gmat Q clC).det ≠ 0) (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hK : KernelT T Q (fieldXRange T Q lo hi c)) :
    ∃ g : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))),
      ∀ (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf)
        (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : Lf →+* Ω),
        (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clC f)) →
        (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) →
        ι TF = j (φ (AdjoinRoot.root _)) →
        PInt.lamL ED ψb s₀ (fun a => ι (secFR T Q lo hi c a)) = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) g := by
  classical
  obtain ⟨B, R, hB, hRk, hexp⟩ := fieldX_descentC T Q hdetG lo hi c hK
  set Bz : MvPolynomial (ZX m₁ m₂ m₃) ℂ := Polynomial.aeval (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) B with hBz
  set pb : Kbar m₁ m₂ m₃ := polyBar Bz with hpb
  have hz := zL_transcendental ED s₀
  have hpbz : pb = Polynomial.aeval (zBar m₁ m₂ m₃) B := polyBar_aeval_none B
  have hBz0 : Bz ≠ 0 := fun h0 =>
    hB (Polynomial.toMvPolynomial_injective (R := ℂ) (none : ZX m₁ m₂ m₃) (by rw [map_zero]; exact h0))
  have hpb0 : pb ≠ 0 := by
    intro h0
    apply hBz0
    apply IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
    apply (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective
    rw [map_zero, map_zero]; exact h0
  have hpbin : pb⁻¹ ∈ CzbarX m₁ m₂ m₃ := by
    refine Algebra.subset_adjoin (Or.inl ?_)
    have hmem : pb ∈ Algebra.adjoin ℂ {zBar m₁ m₂ m₃} := by
      rw [hpbz]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _
    have : IsAlgebraic (Algebra.adjoin ℂ {zBar m₁ m₂ m₃}) pb :=
      isAlgebraic_algebraMap (R := Algebra.adjoin ℂ {zBar m₁ m₂ m₃}) (A := Kbar m₁ m₂ m₃) ⟨pb, hmem⟩
    exact this.inv
  set Λ : ℕ → Kbar m₁ m₂ m₃ := fun i => pb⁻¹ * lamHat ED s₀ (R i) with hΛ
  have hΛ1 : ∀ i, Λ i ∈ CzbarX m₁ m₂ m₃ := fun i => mul_mem hpbin (hii (R i) (hRk i))
  have hΛ2 : ∀ i, Λ i ∈ eigenField ED s₀ := fun i =>
    mul_mem (inv_mem (IntermediateField.algebraMap_mem _ (algebraMap _ (Kzx m₁ m₂ m₃) Bz)))
      (lamHat_mem s₀ (hRk i))
  choose g hg using fun i => exists_coeff_family ED s₀ Q clC (Λ i) (hΛ1 i) (hΛ2 i)
  have hz0 : zL ED s₀ ≠ 0 := fun h0 => hz (h0 ▸ isAlgebraic_zero)
  obtain ⟨rU, hrU⟩ := exists_root_unit (zL ED s₀) hz0 Q
  refine ⟨∑ i ∈ Finset.range Q, MvPolynomial.C (AdjoinRoot.of _ (algebraMap ℂ (LField ED s₀) ((Q : ℂ)⁻¹)) *
    ((rU⁻¹ ^ i : (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))ˣ) :
      AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))) * g i, ?_⟩
  intro Lf _ φ Ω _ ι ψb j hψ hL hT
  obtain ⟨κ, hκ, hTκ⟩ := exists_compatTC T Q hinj ι ψb hψ
  have hC : ∀ q : ℂ, (j.comp φ) (AdjoinRoot.of _ (algebraMap ℂ (LField ED s₀) q)) = ι (cC q) := by
    intro q
    rw [RingHom.comp_apply, ← hL]
    have h1 := hψ (MvPolynomial.C q)
    rw [polyBar_C', substA, eval₂Hom_C] at h1
    exact h1
  have hroot : (j.comp φ) (((rU⁻¹ : (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))ˣ)) :
      AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) = (ι TF)⁻¹ := by
    have h1 : (j.comp φ) ((rU⁻¹ : (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))ˣ) :
        AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) *
        (j.comp φ) (rU : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    simp only [RingHom.comp_apply] at h1
    rw [hrU, ← hT] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hvec : (fun a => κ (fieldXRange T Q lo hi c a)) = ∑ i ∈ Finset.range Q,
      κ ((Q : Trio.KT m₁ m₂ m₃)⁻¹ * Trio.varT ^ (-(i : ℤ))) •
        (pb⁻¹ • toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (R i a)) := by
    funext a
    rw [hexp a, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul κ, hκ, map_div₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, toBar, div_eq_inv_mul]
    rfl
  have hLHS : PInt.lamL ED ψb s₀ (fun a => ι (secFR T Q lo hi c a)) = ∑ i ∈ Finset.range Q,
      ψb (κ ((Q : Trio.KT m₁ m₂ m₃)⁻¹ * Trio.varT ^ (-(i : ℤ)))) * ψb (Λ i) := by
    rw [← lamT_eqC hTκ hdet, lamT, hvec, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, map_mul]
    rfl
  have hci : ∀ i : ℕ, ψb (κ ((Q : Trio.KT m₁ m₂ m₃)⁻¹ * Trio.varT ^ (-(i : ℤ)))) =
      (j.comp φ) (AdjoinRoot.of _ (algebraMap ℂ (LField ED s₀) ((Q : ℂ)⁻¹)) *
        ((rU⁻¹ ^ i : (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))ˣ) :
          AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))) := by
    intro i
    have hQ : ((Q : Trio.KT m₁ m₂ m₃)) = algebraMap ℂ (Trio.KT m₁ m₂ m₃) (Q : ℂ) := (map_natCast _ Q).symm
    rw [map_mul κ, map_mul ψb, map_inv₀ κ, map_inv₀ ψb, hQ, compatT_CC hTκ, map_zpow₀ κ, map_zpow₀ ψb,
      compatT_TC hTκ, map_mul (j.comp φ), hC, Units.val_pow_eq_pow_val, map_pow, hroot, map_inv₀ cC, map_inv₀ ι,
      zpow_neg, zpow_natCast, inv_pow]
  rw [hLHS, show (MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) :
      MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) → Ω) =
      MvPolynomial.eval₂Hom (j.comp φ) (fun a => ι (pF a)) from rfl, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hci, map_mul (MvPolynomial.eval₂Hom (j.comp φ) fun a => ι (pF a)), MvPolynomial.eval₂Hom_C,
    MvPolynomial.coe_eval₂Hom, ← hg i Lf φ Ω ι ψb j hψ hL hT]

/-- `det G(T) ≠ 0` over `ℂ(T,x)` from a compatible datum -/
theorem det_Gmat_neC {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃}
    {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kbar m₁ m₂ m₃ →+* Ω} (h : CompatTcl T Q clC κ ι ψb)
    (hdet : (GA T Q clC).det ≠ 0) : (T.Gmat Q clC).det ≠ 0 := by
  intro h0
  apply hdet
  apply ι.injective
  rw [map_zero, RingHom.map_det]
  have e : ι.mapMatrix (GA T Q clC) = (ψb.comp κ).mapMatrix (T.Gmat Q clC) := by
    ext a b; exact (compatT_GmatC h a b).symm
  rw [e, ← RingHom.map_det, h0, map_zero]


end Sep

end S45

end Circle
