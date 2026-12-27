import P.S45.PoleT
import P.S45.PIntFrame
import P.S3.OrbitDescent

/-!
# S45/PoleTU — block P in the T-form: `PolarPairVal0TU → PoleAtS0T`

**Statement finding (exact difference to `PolarPairVal0T`, PoleT.lean).** Clause (b) of `PolarPairVal0T` is about
the section's field over `ℂ(T,x)` at each datum centred at a point `T_n`; that field is a different element at
different `n` (it contains `T`). Block P (`PoleAtS0T`, (P1)) needs ONE place `P_*` of `𝕃` for all `n ∈ 𝒮`;
the comparison (`goodVal`, `good_compare`, PoleAtS.lean) links two data only through one fixed element
`λ_{s₀}(Y)` of the eigenfield over `ℂ(z,x)` (same restriction to `ℂ(z,x)` by `ChartCoincideAt0`). With the
section's field over `ℂ(T,x)` no such element is given, and (b) at the separate points says nothing about which
point of `C` over `z = 1` carries the pole. The source gets the link from w2-a7.tex l.657–659 ("the same for all
`s ∈ 𝒮` (the local lattices coincide)") and `lem:w2-polar`(b) holding for EVERY regular field of the lattice: the
polar branch is a property of the lattice, so a field `Y₀` over `ℂ(z,x)` in the lattice and the section's field have
their pole on the same conjugate ("uniqueness of the polar form", the circle analogue of the quarter integral's
`lem:w3-polar`(c)). Not a gap in the paper (it follows from (b) by linearity: `Y + c Y₀`), but it is not in
`PolarPairVal0T`.

`PolarPairVal0TU` (new name) = `PolarPairVal0T` without clause (a) (unused) plus a polynomial kernel field `Y₀`
whose polar index equals that of the section's field at every datum:
* clause (b) for `Y₀` and for `fieldX c` with the SAME `s ∈ Δ`.

Proved here: `exists_compatT` (every datum compatible in the old sense, at an order where `substA` is injective, is
`κ`-compatible for some root embedding `κ`; cyclic norm as in `S3.PII.evΩ_injective`), `conj_apply_vec`, and
**`poleAtS0T_of : GridNondeg → PolarPairVal0TU → PoleAtS0T`** (the proof of `poleAtS0_of`, with the
pole of the section's field read off from the common index).
-/

open MvPolynomial Finset

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

/-- **named input of block P, T-form with the polar link** (see the statement finding in the header) -/
def PolarPairVal0TU : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
    ∃ L dF q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ChartCoincideAt0 MM.T Q L ∧
    ∃ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k ∧ BandVanish MM.T Q clA L c ∧
      KernelT MM.T Q (MM.T.fieldX Q clA c) ∧
      ∃ Y₀ : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField MM.T Y₀ ∧
      ∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃), IsRootEmb Q κ →
      ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), CompatT MM.T Q κ ι ψb →
        ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
        (∃ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
        ∃ s ∈ Δ, w (ψb (lamHat ED s Y₀)) * w (ι (TF ^ Q - 1)) = 1 ∧
          (∀ s' ∈ Δ, s' ≠ s → w (ψb (lamHat ED s' Y₀)) ≤ 1) ∧
          w (ψb (lamT ED s κ (MM.T.fieldX Q clA c))) * w (ι (TF ^ Q - 1)) = 1 ∧
          ∀ s' ∈ Δ, s' ≠ s → w (ψb (lamT ED s' κ (MM.T.fieldX Q clA c))) ≤ 1

/-! ## a compatible root embedding for every datum -/

section emb

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `substT` is injective when `substA` is (cyclic norm) -/
theorem substT_injective (hinj : Function.Injective (substA T Q clA)) :
    Function.Injective (substT T Q clA) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have hNf : (∏ j ∈ range Q, S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j f) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ h => hf0 (S3.Orb.rotN_injective Q j (by rw [h, map_zero]))
  obtain ⟨g, hg⟩ := S3.Orb.fixedPoly Q (S3.Orb.rotN_prod_range Q f)
  have h0 : substT T Q clA (∏ j ∈ range Q, S3.Orb.rotN (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q j f) = 0 := by
    rw [map_prod]
    exact prod_eq_zero (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne Q))) (by rw [S3.Orb.rotN_zero]; exact hf)
  rw [← hg, substT_substTQ] at h0
  have hg0 : g = 0 := hinj (by rw [h0, map_zero])
  rw [hg0, S3.Orb.substTQ_zero] at hg
  exact hNf hg.symm

/-- **every old-compatible datum is compatible with some root embedding** -/
theorem exists_compatT (hinj : Function.Injective (substA T Q clA)) {Ω : Type} [Field Ω]
    (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f)) :
    ∃ κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃, IsRootEmb Q κ ∧ CompatT T Q κ ι ψb := by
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
  have hev : ψb.comp ev = ι.comp (substT T Q clA) := by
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
    exact substT_injective T Q hinj (ι.injective this)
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

/-! ## conjugating the eigenforms on vectors over `K̄` -/

/-- `σ (λ_s (σ⁻¹ v)) = λ_t v` for kernel vectors -/
theorem conj_apply_vec {T : Trio m₁ m₂ m₃} {ED : EigenData T} {σ : Gal m₁ m₂ m₃} {s t : Fin ED.n}
    (h : Conj ED σ s t) {v : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} (hv : v ∈ kerF (Kbar m₁ m₂ m₃) T) :
    σ (ED.lam s (fun a => σ.symm (v a))) = ED.lam t v :=
  h v hv

/-- the section's field read through `κ` is a kernel vector -/
theorem kerF_kappa {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃}
    (hκ : IsRootEmb Q κ) {Y : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃} (hY : KernelT T Q Y) :
    (fun a => κ (Y a)) ∈ kerF (Kbar m₁ m₂ m₃) T := by
  rw [kerF, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hz : zF (Kbar m₁ m₂ m₃) T = κ (Trio.varT ^ Q) := by
    rw [zF, ← hκ, S3.IK.psiQ_z]
  have hx : ∀ a, xF (Kbar m₁ m₂ m₃) T a = κ (Trio.varX a) := fun a => by
    rw [xF, ← hκ, S3.IK.psiQ_x]
  funext v
  have h0 := congrArg κ (congrFun hY v)
  rw [RingHom.map_mulVec, Pi.zero_apply, map_zero] at h0
  rw [Pi.zero_apply, ← h0]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, contract, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hx, hz, PInt.tauZ_map]

/-! ## block P, T-form -/

/-- **Block P in the T-form**, from the polar pair with the polar link and the nondegenerate grid -/
theorem poleAtS0T_of (hG : GridNondeg) (hP : PolarPairVal0TU) : PoleAtS0T := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ s₀ hs₀ _
  obtain ⟨L, dF, q₁, Q₁, hq₁, hP'⟩ := hP MM S3 ED Δ hΔ
  obtain ⟨q₂, Q₂, hq₂, hG'⟩ := hG MM
  obtain ⟨dF', L', q₃, Q₃, η, hη, hq₃, horb, hd1, hact⟩ := hΔ
  have hcl : GalClosed ED Δ := by
    have hQpos : 0 < q₃ * (Q₃ + 1) := Nat.mul_pos hq₃ (Nat.succ_pos _)
    have : NeZero (q₃ * (Q₃ + 1)) := ⟨hQpos.ne'⟩
    obtain ⟨k, -, h⟩ := hact (q₃ * (Q₃ + 1))
      (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hq₃)) ⟨hQpos, dvd_mul_right _ _⟩
    exact galClosed_active h.2.2.1 h.2.2.2.1
  have hdall : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  have hd : ED.d s₀ ≠ 0 := hdall s₀ hs₀
  refine ⟨L, dF, q₁ * q₂, max Q₁ Q₂, Nat.mul_pos hq₁ hq₂, fun Q _ hQ hadm => ?_⟩
  have hadm1 : Admissible q₁ Q := ⟨hadm.1, (dvd_mul_right _ _).trans hadm.2⟩
  have hadm2 : Admissible q₂ Q := ⟨hadm.1, (dvd_mul_left _ _).trans hadm.2⟩
  obtain ⟨hCC, k, c, hc1, hc2, hK, Y, hY, hb⟩ := hP' Q (le_of_max_le_left hQ) hadm1
  obtain ⟨-, hinj⟩ := hG' Q (le_of_max_le_right hQ) hadm2
  have h1S : 0 ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L) := Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le _⟩
  obtain ⟨Ω₀, _, ι₀, ψ₀, Γ₀, _, w₀, hc₀, ht₀, hn₀⟩ := exists_datum MM.T Q hinj 0
  obtain ⟨κ₀, hκ₀, hT₀⟩ := exists_compatT MM.T Q hinj ι₀ ψ₀ hc₀
  obtain ⟨s, hsΔ, hpole, hoth, -, -⟩ := hb κ₀ hκ₀ Ω₀ ι₀ ψ₀ hT₀ Γ₀ w₀ ht₀ ⟨0, h1S, hn₀⟩
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ hsΔ
  -- compose with `σ`: now `s₀` is the polar index
  let ψ₁ : Kbar m₁ m₂ m₃ →+* Ω₀ := ψ₀.comp (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃)
  have hc₁ : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψ₁ (polyBar f) = ι₀ (substA MM.T Q clA f) := fun f => by
    rw [← hc₀]
    show ψ₀ (σ (algebraMap (Kzx m₁ m₂ m₃) _ (algebraMap _ _ f))) = _
    rw [σ.commutes]; rfl
  let κ₁ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃ := (σ.symm : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃).comp κ₀
  have hκ₁ : IsRootEmb Q κ₁ := fun y => by
    show σ.symm (κ₀ _) = _
    rw [hκ₀]; exact σ.symm.commutes y
  have hT₁ : CompatT MM.T Q κ₁ ι₀ ψ₁ := fun f => by
    show ψ₀ (σ (σ.symm (κ₀ _))) = _
    rw [AlgEquiv.apply_symm_apply]; exact hT₀ f
  have hlam : ∀ t t', Conj ED σ t t' → ψ₁ (lamHat ED t Y) = ψ₀ (lamHat ED t' Y) := fun t t' h =>
    congrArg ψ₀ (conj_apply_toBar h hY)
  have hpole₁ : w₀ (ψ₁ (lamHat ED s₀ Y)) * w₀ (ι₀ (TF ^ Q - 1)) = 1 := by rw [hlam _ _ hσ]; exact hpole
  have hoth₁ : ∀ s' ∈ Δ, s' ≠ s₀ → w₀ (ψ₁ (lamHat ED s' Y)) ≤ 1 := fun s' hs' hne => by
    obtain ⟨z, hz, hz0⟩ := exists_joint_vec ED s' (hdall s' hs')
    obtain ⟨t', ht'⟩ := exists_conj σ s' hz hz0
    rw [hlam _ _ ht']
    exact hoth t' (hcl σ s' t' hs' ht') fun h => hne (Conj.inj (h ▸ ht') hσ)
  have hg₀ := goodVal hcl hs₀ hd hY hc₁ ht₀ hn₀ hpole₁ hoth₁
  have hπ0lt : w₀ (ι₀ (TF ^ Q - 1)) < 1 := by rw [val_pi ht₀ hn₀]; exact hn₀
  -- a pole of `λ_{s'}` excludes integrality
  have hnot : ∀ {Ω : Type} [Field Ω] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
      (a b : Ω), w b < 1 → w a * w b = 1 → ¬ w a ≤ 1 := by
    intro Ω _ Γ _ w a b hb hab ha
    have := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha hb zero_le zero_lt_one
    rw [hab, one_mul] at this
    exact lt_irrefl _ this
  -- the section's field has its pole on `s₀` at `(κ₁, ψ₁)`
  obtain ⟨s₁, hs₁Δ, hpY, hoY, hpμ, -⟩ := hb κ₁ hκ₁ Ω₀ ι₀ ψ₁ hT₁ Γ₀ w₀ ht₀ ⟨0, h1S, hn₀⟩
  have hs₁ : s₁ = s₀ := by
    by_contra hne
    exact hnot w₀ _ _ hπ0lt hpole₁ (hoY s₀ hs₀ (Ne.symm hne))
  rw [hs₁] at hpμ
  -- the place
  let uL : Valuation (LField ED s₀) Γ₀ := (w₀.comap ψ₁).comap (algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃))
  have hπe : algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃) (zL ED s₀ - 1) =
      algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt none - 1) := by
    rw [map_sub, map_sub, map_one, map_one]; rfl
  have huπ : uL (zL ED s₀ - 1) = (w₀.comap ψ₁) (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt none - 1)) :=
    congrArg (w₀.comap ψ₁) hπe
  have hπlt : uL (zL ED s₀ - 1) < 1 := huπ ▸ hg₀.pi_lt
  have hπne : uL (zL ED s₀ - 1) ≠ 0 := huπ ▸ hg₀.pi_ne
  have hπ0 : zL ED s₀ - 1 ≠ 0 := fun h => hπne (by rw [h, map_zero])
  obtain ⟨v, hvs, hvO, hvπ⟩ := exists_int_valuation uL (zL ED s₀ - 1) hπ0 hπlt fun x hx0 => by
    obtain ⟨m, hm⟩ := good_value hg₀ x.2 (fun h => hx0 (Subtype.ext h))
    exact ⟨m, by rw [huπ]; exact hm⟩
  let Ps : CirclePlan.Curve.Place (LField ED s₀) := ⟨uL.valuationSubring, fun c =>
      (Valuation.mem_valuationSubring_iff _ _).2
        (val_Rz_le hc₁ ht₀ hn₀ _ (Subalgebra.algebraMap_mem (Rz m₁ m₂ m₃) c)),
    fun h => by
      have : (zL ED s₀ - 1)⁻¹ ∈ uL.valuationSubring := h ▸ ValuationSubring.mem_top _
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 hπne)] at this
      exact absurd hπlt (not_lt.2 this)⟩
  have hord : Ps.ord (zL ED s₀ - 1) = 1 := by
    rw [CirclePlan.Curve.Place.ord_eq Ps hvs hvO, hvπ, WithZero.log_exp]; norm_num
  have hpol : 1 < w₀ (ψ₁ (lamT ED s₀ κ₁ (MM.T.fieldX Q clA c))) :=
    not_le.1 (hnot w₀ _ _ hπ0lt hpμ)
  refine ⟨Ps, hord, k, c, hc1, hc2, hK, ?_, κ₁, hκ₁, Ω₀, inferInstance, ι₀, ψ₁, Γ₀, inferInstance, w₀, hT₁,
    ht₀, fun x hx => (Valuation.mem_valuationSubring_iff _ _).1 hx, hpol⟩
  intro κ hκ Ω _ ι ψb hT Γ _ w ht hnex hxex
  obtain ⟨n, hnS, hn⟩ := hnex
  obtain ⟨x, hxP, hx1⟩ := hxex
  by_contra hcon
  obtain ⟨s', hs'Δ, hpY', hoY', hpμ', hoμ'⟩ := hb κ hκ Ω ι ψb hT Γ w ht ⟨n, hnS, hn⟩
  have hs' : s' = s₀ := by
    by_contra hne
    exact hcon (hoμ' s₀ hs₀ (Ne.symm hne))
  rw [hs'] at hpY' hoY'
  have hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f) :=
    compat_of_compatT hκ hT
  have hg := goodVal hcl hs₀ hd hY hc ht hn hpY' hoY'
  have hK' : ∀ y : Kzx m₁ m₂ m₃, (w₀.comap ψ₁) (algebraMap _ (Kbar m₁ m₂ m₃) y) ≤ 1 ↔
      (w.comap ψb) (algebraMap _ (Kbar m₁ m₂ m₃) y) ≤ 1 := fun y =>
    hCC Ω₀ ι₀ ψ₁ hc₁ Γ₀ w₀ ht₀ ⟨0, h1S, hn₀⟩ Ω ι ψb hc Γ w ht ⟨n, hnS, hn⟩ y
  have hx2 : (w.comap ψb) (x : Kbar m₁ m₂ m₃) ≤ 1 :=
    (good_compare hg₀ hg hK' x.2).1 ((Valuation.mem_valuationSubring_iff _ _).1 hxP)
  exact absurd hx1 (not_lt.2 hx2)

end Sep

end S45

end Circle
