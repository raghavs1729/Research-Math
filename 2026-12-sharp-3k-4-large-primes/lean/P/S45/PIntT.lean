import P.S45.PIntH
import P.S45.PoleT
import P.S45.OnePoleGrid0

/-!
# S45/PIntT — blocks I and S0 in the paper's form (the section's field over `ℂ(T,x)`)

Source: w2-a7.tex `prop:w2-cover` l.649–655 ("evaluate `λ(Y)` at `z = T^Q`, `x = Gᵀp` as a function on `C_Q` …
regular wherever the parameter-frame Jacobian is regular"); the field `Y` is the section's field over `ℂ(T,x)`
(w2-a6.tex `lem:w2-posfields`), frozen as `fieldX c` with the embeddings `κ` of `PoleT.lean`.

For a datum `(Ω, ι, ψb)` compatible with a root embedding `κ` (`CompatT`) the map `ρ = ψb ∘ κ : ℂ(T,x) → Ω` sends
`T ↦ ι(T)`, `x ↦ ι(Gᵀp)`, hence (when `det G ≠ 0`) `p(T,x) = (Gᵀ)⁻¹x ↦ ι(p)` and
`fieldX c ↦ ι(h)`, `h_a = Σ_u c_{a,u}(p) T^u` (`rho_fieldX`); the kernel equation `KernelT` maps to
`ω(T^Q, Gᵀp) h = 0` over `F` (`ker_secF`); `ψb(λ_s(κ ∘ fieldX c)) = lamL ED ψb s (ι ∘ h)` (`lamT_eq`). So the
vector forms `integralOffS0H`, `simplePoleS0H` (`PIntH.lean`) give
* **`integralOffS0T : IntegralOffS0T`** (block I, T-form),
* **`simplePoleS0T : SimplePoleS0T`** (block S0, T-form).
-/

open MvPolynomial
open scoped Matrix

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

/-- the substituted field of a section: `h_a = Σ_u c_{a,u}(p) T^u` over the digits of `a` -/
def secF (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (a : Idx m₁ m₂ m₃) : FTA m₁ m₂ m₃ :=
  ∑ u ∈ T.digitsOfArc Q clA a, cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * TF ^ u

/-- an eigenform under a field map: `ψb (λ_s v) = Σ_a ψb(v_a) ψb(λ_s e_a)` -/
theorem lam_map {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) {Ω : Type} [Field Ω] (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (v : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) : ψb (ED.lam s v) = PInt.lamL ED ψb s (fun a => ψb (v a)) := by
  classical
  have e : v = ∑ a, v a • (fun b => if a = b then (1 : Kbar m₁ m₂ m₃) else 0) := by
    funext b
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  conv_lhs => rw [e]
  rw [map_sum, map_sum, PInt.lamL]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]

section rho

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃} {Ω : Type} [Field Ω]
  {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kbar m₁ m₂ m₃ →+* Ω}

theorem compatT_C (h : CompatT T Q κ ι ψb) (z : ℂ) :
    ψb (κ (algebraMap ℂ (Trio.KT m₁ m₂ m₃) z)) = ι (cC z) := by
  have := h (MvPolynomial.C z)
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at this
  rw [this, substT, MvPolynomial.algebraMap_eq, eval₂Hom_C]

theorem compatT_T (h : CompatT T Q κ ι ψb) : ψb (κ Trio.varT) = ι TF := by
  have := h (X none)
  rw [substT, eval₂Hom_X'] at this
  exact this

theorem compatT_X (h : CompatT T Q κ ι ψb) (a : Idx m₁ m₂ m₃) :
    ψb (κ (Trio.varX a)) = ι (xA T Q clA a) := by
  have := h (X (some a))
  rw [substT, eval₂Hom_X'] at this
  exact this

/-- `ρ(G(T)) = ι(G(T))` entrywise -/
theorem compatT_Gmat (h : CompatT T Q κ ι ψb) (a' a : Idx m₁ m₂ m₃) :
    ψb (κ (T.Gmat Q clA a' a)) = ι (GA T Q clA a' a) := by
  unfold Trio.Gmat GA gridL
  simp only [Matrix.of_apply]
  split_ifs
  · rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_mul, map_mul, map_zpow₀, map_zpow₀, compatT_C h, compatT_T h, ← PInt.TF_zpow, map_mul ι, map_zpow₀ ι]
    rfl
  · simp

/-- matrix inverse under a field map -/
theorem map_inv_matrix {K L : Type*} [Field K] [Field L] (f : K →+* L) {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) : M⁻¹.map f = (M.map f)⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Matrix.map_smul' _ _ _ (map_mul f)]
  have h1 : (M.map f).adjugate = M.adjugate.map f := (RingHom.map_adjugate f M).symm
  have h2 : (M.map f).det = f M.det := (RingHom.map_det f M).symm
  rw [h1, h2, Ring.inverse_eq_inv', Ring.inverse_eq_inv', map_inv₀]

/-- `ρ(p(T,x)) = ι(p)` when `det G ≠ 0` -/
theorem compatT_pOfX (h : CompatT T Q κ ι ψb) (hdet : (GA T Q clA).det ≠ 0) (b : Idx m₁ m₂ m₃) :
    ψb (κ (T.pOfX Q clA b)) = ι (pF b) := by
  classical
  set ρ := ψb.comp κ with hρ
  have hG : (T.Gmat Q clA).transpose.map ρ = (GA T Q clA).transpose.map ι := by
    ext i j; exact compatT_Gmat h j i
  have hx : (fun a => ρ (Trio.varX a)) = (GA T Q clA).transpose.map ι *ᵥ (fun a => ι (pF a)) := by
    funext a
    rw [RingHom.comp_apply, compatT_X h, xA, map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, map_mul]
    exact Finset.sum_congr rfl fun a' _ => mul_comm _ _
  have hdet' : ((GA T Q clA).transpose.map ι).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
    exact (map_ne_zero ι).2 hdet
  have e : ρ (T.pOfX Q clA b) = ((T.Gmat Q clA).transpose⁻¹.map ρ *ᵥ fun a => ρ (Trio.varX a)) b := by
    rw [Trio.pOfX]; exact RingHom.map_mulVec ρ _ _ b
  show ρ (T.pOfX Q clA b) = _
  rw [e, map_inv_matrix, hG, hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet'),
    Matrix.one_mulVec]

/-- polynomials in `p` under `ι ∘ cF` -/
theorem iota_cF_poly (f : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    ι (cF (algebraMap _ (Fp m₁ m₂ m₃) f)) = MvPolynomial.eval₂ (ι.comp cC) (fun b => ι (pF b)) f := by
  have : (ι.comp (cF.comp (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃)))) =
      MvPolynomial.eval₂Hom (ι.comp cC) (fun b => ι (pF b)) := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun b => ?_)
    · simp only [RingHom.comp_apply, eval₂Hom_C, cC, MvPolynomial.algebraMap_eq]
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    · simp only [RingHom.comp_apply, eval₂Hom_X', pF]
  exact congrArg (fun F : MvPolynomial (Idx m₁ m₂ m₃) ℂ →+* Ω => F f) this

/-- **the section's field maps to the substituted section**: `ρ(fieldX c) = ι(h)` -/
theorem rho_fieldX (h : CompatT T Q κ ι ψb) (hdet : (GA T Q clA).det ≠ 0)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃) :
    ψb (κ (T.fieldX Q clA c a)) = ι (secF T Q c a) := by
  rw [Trio.fieldX, secF, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, map_mul, map_zpow₀, map_zpow₀, compatT_T h, map_zpow₀, iota_cF_poly]
  congr 1
  rw [MvPolynomial.aeval_def]
  change (ψb.comp κ) (eval₂ _ _ _) = _
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · ext z; exact compatT_C h z
  · funext b; exact compatT_pOfX h hdet b

/-- **`λ_s` of the section's field**: `ψb(λ_s(κ ∘ fieldX c)) = lamL ED ψb s (ι ∘ h)` -/
theorem lamT_eq (h : CompatT T Q κ ι ψb) (hdet : (GA T Q clA).det ≠ 0) (ED : EigenData T) (s : Fin ED.n)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    ψb (lamT ED s κ (T.fieldX Q clA c)) = PInt.lamL ED ψb s (fun a => ι (secF T Q c a)) := by
  rw [lamT, lam_map]
  congr 1
  funext a
  exact rho_fieldX h hdet c a

/-- **the kernel equation after substitution** -/
theorem ker_secF (h : CompatT T Q κ ι ψb) (hdet : (GA T Q clA).det ≠ 0)
    (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hK : KernelT T Q (T.fieldX Q clA c)) :
    (contract (T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA T Q clA)).mulVec (secF T Q c) = 0 := by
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
    rw [hρ, RingHom.comp_apply, RingHom.comp_apply, compatT_X h, PInt.tauZ_map, PInt.tauZ_map, PInt.tauZ_map,
      map_pow, map_pow, map_pow, compatT_T h]
  · exact (rho_fieldX h hdet c b).symm

end rho

/-- **block I, T-form** (`IntegralOffS0` for the section's field over `ℂ(T,x)`, read through a root embedding
`κ`; the data are compatible with `κ`). -/
def IntegralOffS0T : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (L dF : ℕ),
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∀ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k → BandVanish MM.T Q clA L c → KernelT MM.T Q (MM.T.fieldX Q clA c) →
    ∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃), IsRootEmb Q κ →
    ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), CompatT MM.T Q κ ι ψb →
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      (w (ι TF) ≠ 1 ∨ ∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) = 1) →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (ψb (lamT ED s κ (MM.T.fieldX Q clA c))) ≤ 1

/-- **block S0, T-form** -/
def SimplePoleS0T : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (L dF : ℕ),
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∀ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k → BandVanish MM.T Q clA L c → KernelT MM.T Q (MM.T.fieldX Q clA c) →
    ∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃), IsRootEmb Q κ →
    ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), CompatT MM.T Q κ ι ψb →
    ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1 →
      ∀ s : Fin ED.n, ED.d s ≠ 0 → w (ι (TF - cC (zeta Q ^ n)) * ψb (lamT ED s κ (MM.T.fieldX Q clA c))) ≤ 1

/-- three thresholds at once -/
theorem adm_combine {q₁ q₂ : ℕ} (_h₁ : 0 < q₁) (_h₂ : 0 < q₂) {Q : ℕ} (h : Admissible (q₁ * q₂) Q) :
    Admissible q₁ Q ∧ Admissible q₂ Q :=
  ⟨⟨h.1, dvd_trans (dvd_mul_right _ _) h.2⟩, ⟨h.1, dvd_trans (dvd_mul_left _ _) h.2⟩⟩

/-- **block I, T-form: proved** -/
theorem integralOffS0T : IntegralOffS0T := by
  intro m₁ m₂ m₃ MM S3 ED L dF
  obtain ⟨q₁, Q₁, hq₁, HI⟩ := PInt.integralOffS0H MM S3 ED L dF
  obtain ⟨q₂, Q₂, hq₂, HG⟩ := gridNondeg MM
  refine ⟨q₁ * q₂, max Q₁ Q₂, Nat.mul_pos hq₁ hq₂, fun Q _ hQ hadm k c hc hband hK κ hκ Ω _ ι ψb h Γ _ w hw hcase
    s hs => ?_⟩
  obtain ⟨ha₁, ha₂⟩ := adm_combine hq₁ hq₂ hadm
  have hdet := (HG Q (le_of_max_le_right hQ) ha₂).1
  rw [lamT_eq h hdet]
  exact HI Q (le_of_max_le_left hQ) ha₁ k c (secF MM.T Q c) hc hband (ker_secF h hdet c hK) (fun a => rfl)
    Ω ι ψb (compat_of_compatT hκ h) Γ w hw hcase s hs

/-- **block S0, T-form: proved** -/
theorem simplePoleS0T : SimplePoleS0T := by
  intro m₁ m₂ m₃ MM S3 ED L dF
  obtain ⟨q₁, Q₁, hq₁, HS⟩ := PInt.simplePoleS0H MM S3 ED L dF
  obtain ⟨q₂, Q₂, hq₂, HG⟩ := gridNondeg MM
  refine ⟨q₁ * q₂, max Q₁ Q₂, Nat.mul_pos hq₁ hq₂, fun Q _ hQ hadm k c hc hband hK κ hκ Ω _ ι ψb h Γ _ w hw n hn
    hlt s hs => ?_⟩
  obtain ⟨ha₁, ha₂⟩ := adm_combine hq₁ hq₂ hadm
  have hdet := (HG Q (le_of_max_le_right hQ) ha₂).1
  rw [lamT_eq h hdet]
  exact HS Q (le_of_max_le_left hQ) ha₁ k c (secF MM.T Q c) hc hband (ker_secF h hdet c hK) (fun a => rfl)
    Ω ι ψb (compat_of_compatT hκ h) Γ w hw n hn hlt s hs

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.integralOffS0T
#print axioms Circle.S45.Sep.simplePoleS0T
