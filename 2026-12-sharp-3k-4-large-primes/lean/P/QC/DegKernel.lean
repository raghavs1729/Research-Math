import P.QC.LWin
import P.Claim4.SpecRank

/-!
# QC/DegKernel — Q24, first half: `deg ℋ_Q ≥ 0` (kernel fields), from two named library facts

Source: `w3-orbit.tex`, Lemma `lem:w3-detH` (with `lem:w2-window`, `κ = 1 − 3a = 1/4`).

**Named hypotheses (library mathematics not in the Lean library):**
* `SatBasisHyp` — every subspace `W` of `K(T)^ι` (`K` a field) has a basis by Laurent-polynomial vectors whose
  Plücker coordinates generate the unit ideal of `K[T, T⁻¹]`. (`K[T, T⁻¹]` is a principal ideal domain, being a
  localization of `K[T]` [Bourbaki, Commutative Algebra, II §2 no. 1, and VII §1 no. 2]; `W ∩ K[T,T⁻¹]^ι` is a
  saturated submodule of a free module of finite rank over a principal ideal domain, hence a direct summand
  [Bourbaki, Algebra, VII §4 no. 2; Lang, Algebra, III §7]; a basis of it extends to a basis of
  `K[T,T⁻¹]^ι`, whose determinant is a unit; Laplace expansion along the first rows gives the Bezout
  identity.)
* `PfPluckerHyp` — for an alternating matrix `A` of rank `2r` on `p + 2r` indices and any basis `w` of its
  kernel, the Plücker coordinates of `w` are, up to one common nonzero factor and signs, the complementary
  principal Pfaffians `Pf(A_{Iᶜ})`. (The form `ω = Σ A_ij e_i* ∧ e_j* / 2` has radical `ker A`; `ω^r / r!
  = Σ_J Pf(A_J) e_J*` is a nonzero decomposable `2r`-form whose kernel is `ker A`, and the Plücker
  coordinates of a subspace and of its annihilator correspond under complement, up to sign
  [Bourbaki, Algebra, III §11 no. 13 (Plücker relations and duality) and IX §5 no. 2 (Pfaffians);
  Hodge–Pedoe, Methods of Algebraic Geometry I, VII §2].)

**Proved here from them** (`quarter_degrees_kernel`): for a quarter model with `2r = 2k + 2` (Q11), on every
admissible grid, the saturation of the span of the substituted polynomial kernel fields has degree `≥ 0`
in sense (`DegNonneg`, `Circle/Q24Statements.lean`). This is the first half of
`quarter_degrees` (Q24a); it does not use the orbit hypothesis `hΔ`.

Proof (the source's): the Plücker vector of the saturated basis `w` is `± f⁻¹ σ(G_I)`, where
`Pf(ω̃_{Iᶜ}) = (z − 1)^{r−1} G_I` (`pfG_window`) and `σ` is the substitution (`QC/SubstInj`); the Bezout
identity makes `f` a Laurent polynomial; `σ(G_I)` vanishes at the `Q/4` points `q^k` (`QC/Zeros`), hence so
does `f`, so `hi f − lo f ≥ Q/4`; the window of `σ(G_I)` (`QC/LWin`) then gives the inequality.
-/

open MvPolynomial LaurentPolynomial Finset Matrix Module

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

/-- Plücker coordinate of a family of `r` vectors (`plucker`, any commutative ring) -/
def plk {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {r : ℕ} (w : Fin r → ι → R)
    (I : {I : Finset ι // I.card = r}) : R :=
  (Matrix.of fun j k : Fin r => w j (I.1.equivFin.symm (k.cast I.2.symm))).det

theorem plk_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {ι : Type*} [Fintype ι] {r : ℕ}
    (w : Fin r → ι → R) (I : {I : Finset ι // I.card = r}) :
    φ (plk w I) = plk (fun j a => φ (w j a)) I := by
  rw [plk, plk, RingHom.map_det]; rfl

/-- the complementary indices, in order -/
def cEmb {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (I : Finset ι) (hI : Iᶜ.card = 2 * r) :
    Fin (2 * r) → ι := fun k => (Iᶜ.equivFin.symm (k.cast hI.symm) : ι)

/-- **named library fact**: saturated bases over `K[T, T⁻¹]` (see the file header) -/
def SatBasisHyp : Prop :=
  ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (W : Submodule (FractionRing K[T;T⁻¹]) (ι → FractionRing K[T;T⁻¹])),
    ∃ (r : ℕ) (w : Fin r → ι → K[T;T⁻¹]),
      Submodule.span (FractionRing K[T;T⁻¹])
          (Set.range fun j a => algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (w j a)) = W ∧
      LinearIndependent (FractionRing K[T;T⁻¹])
          (fun j a => algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (w j a)) ∧
      ∃ lam : {I : Finset ι // I.card = r} → K[T;T⁻¹], ∑ I, lam I * plk w I = 1

/-- **named library fact**: the kernel of an alternating matrix has the complementary Pfaffians as
Plücker coordinates (see the file header) -/
def PfPluckerHyp : Prop :=
  ∀ (F : Type) [Field F] (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) (r p : ℕ),
    A.IsAltMat → A.rank = 2 * r → p + 2 * r = Fintype.card ι →
    ∀ w : Fin p → ι → F, LinearIndependent F w → (∀ j, A *ᵥ w j = 0) →
    ∃ c : F, c ≠ 0 ∧ ∀ (I : {I : Finset ι // I.card = p}) (hI : I.1ᶜ.card = 2 * r),
      plk w I = c * pf (A.submatrix (cEmb I.1 hI) (cEmb I.1 hI)) ∨
      plk w I = -(c * pf (A.submatrix (cEmb I.1 hI) (cEmb I.1 hI)))

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `σ` followed by `L → FT` -/
def psiH (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : SZ →+* FT m₁ m₂ m₃ :=
  (algebraMap Lp (FT m₁ m₂ m₃)).comp (sigmaH T Q)

theorem psiH_injective (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    Function.Injective (psiH QM.T Q) :=
  (IsFractionRing.injective Lp (FT m₁ m₂ m₃)).comp (substLaurent_injective QM Q hG)

theorem rank_omegaPoly_alg (T : Trio m₁ m₂ m₃) :
    ((S5.omegaPoly T).map (algebraMap SZ (FractionRing SZ))).rank = twoR T := by
  rw [show (algebraMap SZ (FractionRing SZ)) = algebraMap SZ (Kzx m₁ m₂ m₃) from rfl, S5.omegaPoly_map, twoR]
  apply rank_smul_of_mem_nonZeroDivisors
  apply mem_nonZeroDivisors_of_ne_zero
  exact pow_ne_zero _ S5.genPt_none_ne_zero

/-- the substituted `ω̃` has rank `2r` -/
theorem rank_subst (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    ((S5.omegaPoly QM.T).map (psiH QM.T Q)).rank = twoR QM.T := by
  refine le_antisymm ((Claim4.rank_map_le_rank_fraction _ _).trans (rank_omegaPoly_alg QM.T).le) ?_
  obtain ⟨r, c, h⟩ := Claim4.exists_det_ne_zero_of_rank_fraction (S5.omegaPoly QM.T)
  have := Claim4.le_rank_map_of_det (F := FT m₁ m₂ m₃) (psiH QM.T Q) _ r c
    ((map_ne_zero_iff _ (psiH_injective QM Q hG)).2 h)
  rwa [rank_omegaPoly_alg] at this

/-- polynomial kernel fields are killed by `ω̃` -/
theorem omegaPoly_mulVec_eq_zero (T : Trio m₁ m₂ m₃) {Y : Idx m₁ m₂ m₃ → SZ} (hY : PolyKernelField T Y) :
    S5.omegaPoly T *ᵥ Y = 0 := by
  have hinj : Function.Injective (algebraMap SZ (Kzx m₁ m₂ m₃)) := IsFractionRing.injective _ _
  funext a
  apply hinj
  have h1 : (S5.omegaPoly T).map (algebraMap SZ (Kzx m₁ m₂ m₃)) *ᵥ (fun b => algebraMap SZ _ (Y b)) = 0 := by
    rw [S5.omegaPoly_map, Matrix.smul_mulVec]
    have : omegaGen T *ᵥ (fun b => algebraMap SZ (Kzx m₁ m₂ m₃) (Y b)) = 0 := hY
    rw [this, smul_zero]
  have h2 : ((S5.omegaPoly T).map (algebraMap SZ (Kzx m₁ m₂ m₃)) *ᵥ
      (⇑(algebraMap SZ (Kzx m₁ m₂ m₃)) ∘ Y)) a = 0 := congrFun h1 a
  rw [← RingHom.map_mulVec] at h2
  rw [h2, Pi.zero_apply, map_zero]

theorem finrank_ker_eq {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F) :
    finrank F (LinearMap.ker A.mulVecLin) = Fintype.card ι - A.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at h
  omega

theorem rows_indep_of_rank {F : Type*} [Field F] {ι : Type*} [Fintype ι] {p : ℕ} (N : Matrix (Fin p) ι F)
    (h : p ≤ N.rank) : LinearIndependent F (fun j => N j) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  have h1 := Matrix.finrank_span_range_row N
  have h2 : N.rank ≤ p := (Matrix.rank_le_card_height N).trans (by simp)
  change p = finrank F (Submodule.span F (Set.range N.row))
  omega

theorem rank_of_rows_indep {F : Type*} [Field F] {ι : Type*} [Fintype ι] {p : ℕ} (N : Matrix (Fin p) ι F)
    (h : LinearIndependent F (fun j => N j)) : N.rank = p := by
  rw [← Matrix.finrank_span_range_row]
  exact (finrank_span_eq_card (b := N.row) h).trans (Fintype.card_fin p)

/-- **`card − 2r` polynomial kernel fields whose substitutions are independent** -/
theorem exists_indep_kernel_fields (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l) :
    ∃ Y : Fin (Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T) → Idx m₁ m₂ m₃ → SZ,
      (∀ j, PolyKernelField QM.T (Y j)) ∧
      LinearIndependent (FT m₁ m₂ m₃) (fun j a => psiH QM.T Q (Y j a)) := by
  classical
  set p := Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T
  have hfr : finrank (Kzx m₁ m₂ m₃) (Hgen QM.T) = p := finrank_ker_eq (omegaGen QM.T)
  let b : Basis (Fin p) (Kzx m₁ m₂ m₃) (Hgen QM.T) := (Module.finBasis _ _).reindex (finCongr hfr)
  have hint : ∀ j, ∃ d : nonZeroDivisors SZ, ∀ a ∈ (Finset.univ : Finset (Idx m₁ m₂ m₃)),
      IsLocalization.IsInteger SZ ((d : SZ) • ((b j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) a)) := fun j =>
    IsLocalization.exist_integer_multiples (nonZeroDivisors SZ) Finset.univ _
  choose d hd using hint
  choose Y hY using fun j a => hd j a (Finset.mem_univ a)
  have hYv : ∀ j, (fun a => algebraMap SZ (Kzx m₁ m₂ m₃) (Y j a)) =
      (algebraMap SZ (Kzx m₁ m₂ m₃) (d j : SZ)) • (b j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) := by
    intro j; funext a; rw [hY j a, Pi.smul_apply, Algebra.smul_def]; rfl
  have hdne : ∀ j, algebraMap SZ (Kzx m₁ m₂ m₃) (d j : SZ) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.coe_ne_zero _)
  refine ⟨Y, fun j => ?_, ?_⟩
  · show (fun a => algebraMap SZ (Kzx m₁ m₂ m₃) (Y j a)) ∈ Hgen QM.T
    rw [hYv]
    exact Submodule.smul_mem _ _ (b j).2
  · -- independence over `ℂ(z, x)`
    have hind : LinearIndependent (Kzx m₁ m₂ m₃) (fun j a => algebraMap SZ (Kzx m₁ m₂ m₃) (Y j a)) := by
      have h0 : LinearIndependent (Kzx m₁ m₂ m₃) (fun j => (b j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) :=
        b.linearIndependent.map' (Hgen QM.T).subtype (Submodule.ker_subtype _)
      have h1 := h0.units_smul (fun j => (Ne.isUnit (hdne j)).unit)
      convert h1 using 1
      funext j
      rw [hYv]; rfl
    set N : Matrix (Fin p) (Idx m₁ m₂ m₃) SZ := fun j a => Y j a
    have hrk : (N.map (algebraMap SZ (FractionRing SZ))).rank = p := rank_of_rows_indep _ hind
    obtain ⟨r, c, h⟩ := Claim4.exists_det_ne_zero_of_rank_fraction N
    have hle := Claim4.le_rank_map_of_det (F := FT m₁ m₂ m₃) (psiH QM.T Q) N r c
      ((map_ne_zero_iff _ (psiH_injective QM Q hG)).2 h)
    rw [hrk] at hle
    exact rows_indep_of_rank (N.map (psiH QM.T Q)) hle

/-- on an admissible grid the endpoints times `Q` are integers -/
theorem exists_q0_exact (QM : QuarterModel m₁ m₂ m₃) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → ∀ v : Idx m₁ m₂ m₃,
      ((⌈(Q : ℝ) * QM.T.startOf v⌉ : ℤ) : ℝ) = Q * QM.T.startOf v ∧
      ((⌊(Q : ℝ) * QM.T.endOf v⌋ : ℤ) : ℝ) = Q * QM.T.endOf v := by
  classical
  choose rb hrb using fun a => (endpoints_rat QM.T QM.rational a).1
  choose re hre using fun a => (endpoints_rat QM.T QM.rational a).2
  refine ⟨∏ a, ((rb a).den * (re a).den), Finset.prod_pos fun a _ => Nat.mul_pos (rb a).den_pos (re a).den_pos,
    fun Q _ hadm v => ?_⟩
  have hprod : (rb v).den * (re v).den ∣ ∏ a, ((rb a).den * (re a).den) :=
    Finset.dvd_prod_of_mem (fun a => (rb a).den * (re a).den) (Finset.mem_univ v)
  obtain ⟨zb, hzb⟩ := int_of_den_dvd (rb v) ((dvd_mul_right _ _).trans (hprod.trans hadm.2))
  obtain ⟨ze, hze⟩ := int_of_den_dvd (re v) ((dvd_mul_left _ _).trans (hprod.trans hadm.2))
  rw [hrb v, hre v, hzb, hze, Int.ceil_intCast, Int.floor_intCast]
  exact ⟨rfl, rfl⟩

theorem lo_C_mul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    lo (LaurentPolynomial.C c * f) = lo f := by
  have hC : (LaurentPolynomial.C c : K[T;T⁻¹]) ≠ 0 := by
    intro h; apply hc; simpa using congrArg (fun g : K[T;T⁻¹] => g.coeff 0) h
  rw [lo_mul hC hf]
  have : lo (LaurentPolynomial.C c : K[T;T⁻¹]) = 0 := by
    have := lo_mul_T hC 0
    rw [T_zero, mul_one, add_zero] at this
    have h2 := lo_toLaurent (p := Polynomial.C c) (by simpa using hc)
    rw [Polynomial.toLaurent_C, Polynomial.natTrailingDegree_C] at h2
    exact_mod_cast h2
  rw [this, zero_add]

theorem hi_C_mul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    hi (LaurentPolynomial.C c * f) = hi f := by
  have hC : (LaurentPolynomial.C c : K[T;T⁻¹]) ≠ 0 := by
    intro h; apply hc; simpa using congrArg (fun g : K[T;T⁻¹] => g.coeff 0) h
  rw [hi_mul hC hf]
  have : hi (LaurentPolynomial.C c : K[T;T⁻¹]) = 0 := by
    have h2 := hi_toLaurent (p := Polynomial.C c) (by simpa using hc)
    rw [Polynomial.toLaurent_C, Polynomial.natDegree_C] at h2
    exact_mod_cast h2
  rw [this, zero_add]

/-- **Q24, first half (`deg ℋ_Q ≥ 0`)**, from the two named library facts and Q11's `2r = 2k + 2` -/
theorem quarter_degrees_kernel (hSat : SatBasisHyp) (hPf : PfPluckerHyp) (QM : QuarterModel m₁ m₂ m₃)
    (h11 : twoR QM.T = twoK QM.T + 2) :
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      DegNonneg QM.T Q {Y | PolyKernelField QM.T Y} := by
  classical
  obtain ⟨q₁, hq₁, HG⟩ := exists_listGrid QM
  obtain ⟨q₂, hq₂, HE⟩ := exists_q0_exact QM
  refine ⟨4 * q₁ * q₂, 1, by positivity, fun Q _ hadm _ => ?_⟩
  have hQ : 0 < Q := hadm.1
  have hG : ∀ l, ListGrid QM Q l := HG Q ⟨hQ, (Dvd.intro (4 * q₂) (by ring)).trans hadm.2⟩
  have hE := HE Q ⟨hQ, (Dvd.intro_left (4 * q₁) rfl).trans hadm.2⟩
  have h4 : 4 ∣ Q := (Dvd.intro (q₁ * q₂) (by ring)).trans hadm.2
  have hq := isPrimitiveRoot_zeta Q
  -- ranks
  set r := twoR QM.T / 2
  have h2r : twoR QM.T = 2 * r := S5.twoR_eq_two_mul _
  have hr1 : 1 ≤ r := by omega
  set p := Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T
  have hrc : twoR QM.T ≤ Fintype.card (Idx m₁ m₂ m₃) := by
    rw [← rank_subst QM Q hG]; exact Matrix.rank_le_card_width _
  have hp2r : p + 2 * r = Fintype.card (Idx m₁ m₂ m₃) := by omega
  -- the subspace and its saturated basis
  set toFT := algebraMap Lp (FT m₁ m₂ m₃)
  set S : Set (Idx m₁ m₂ m₃ → SZ) := {Y | PolyKernelField QM.T Y}
  set W := Submodule.span (FT m₁ m₂ m₃) ((fun Y a => toFT (substLaurent QM.T Q (Y a))) '' S)
  obtain ⟨r', w, hspan, hind, lam, hlam⟩ := hSat (Fp m₁ m₂ m₃) (Idx m₁ m₂ m₃) W
  set A' := (S5.omegaPoly QM.T).map (psiH QM.T Q)
  have hWker : W ≤ LinearMap.ker A'.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨Y, hY, rfl⟩
    show A' *ᵥ (⇑(psiH QM.T Q) ∘ Y) = 0
    funext a
    rw [← RingHom.map_mulVec, omegaPoly_mulVec_eq_zero QM.T hY, Pi.zero_apply, map_zero, Pi.zero_apply]
  have hwker : ∀ j, A' *ᵥ (fun a => toFT (w j a)) = 0 := fun j =>
    hWker (hspan ▸ Submodule.subset_span ⟨j, rfl⟩)
  -- `r' = p`
  have hfW : finrank (FT m₁ m₂ m₃) W = r' := by
    rw [← hspan, finrank_span_eq_card hind, Fintype.card_fin]
  have hfker : finrank (FT m₁ m₂ m₃) (LinearMap.ker A'.mulVecLin) = p := by
    rw [finrank_ker_eq, rank_subst QM Q hG]
  have hle1 : r' ≤ p := hfW ▸ hfker ▸ Submodule.finrank_mono hWker
  have hle2 : p ≤ r' := by
    obtain ⟨Y, hY, hYind⟩ := exists_indep_kernel_fields QM Q hG
    have hsub : Submodule.span (FT m₁ m₂ m₃) (Set.range fun j a => psiH QM.T Q (Y j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨Y j, hY j, rfl⟩
    have := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hYind, Fintype.card_fin, hfW] at this
    exact this
  have hrp : r' = p := le_antisymm hle1 hle2
  subst hrp
  -- the Plücker relation
  have hAlt : A'.IsAltMat := (S5.omegaPoly_isAlt QM.T).map (psiH QM.T Q)
  have hArk : A'.rank = 2 * r := by rw [rank_subst QM Q hG, h2r]
  obtain ⟨c, hc, hplk⟩ := hPf (FT m₁ m₂ m₃) (Idx m₁ m₂ m₃) A' r p hAlt hArk hp2r
    (fun j a => toFT (w j a)) hind hwker
  have hIc : ∀ I : {I : Finset (Idx m₁ m₂ m₃) // I.card = p}, I.1ᶜ.card = 2 * r := fun I => by
    rw [Finset.card_compl, I.2]; omega
  choose G hPG hwin using fun I : {I : Finset (Idx m₁ m₂ m₃) // I.card = p} =>
    S5.pfG_window QM.T QM.liftAvoid I.1 (hIc I)
  set D : Lp := (LaurentPolynomial.T (Q : ℤ) - 1) ^ (r - 1)
  have hD : D ≠ 0 := pow_ne_zero _ (by
    intro h
    have h1 : (LaurentPolynomial.T (Q : ℤ) : Lp) = LaurentPolynomial.T 0 := by
      rw [T_zero]; exact sub_eq_zero.1 h
    have := congrArg (fun g : Lp => g.coeff (Q : ℤ)) h1
    simp only [LaurentPolynomial.T_apply] at this
    rw [if_pos trivial, if_neg (by exact_mod_cast hQ.ne')] at this
    exact one_ne_zero this)
  have hsX : sigmaH QM.T Q (MvPolynomial.X none) = LaurentPolynomial.T (Q : ℤ) := by
    rw [sigmaH_apply, substLaurent, aeval_X]; rfl
  have hpfI : ∀ I, pf (A'.submatrix (cEmb I.1 (hIc I)) (cEmb I.1 (hIc I))) =
      toFT (D * substLaurent QM.T Q (G I)) := by
    intro I
    rw [show A'.submatrix (cEmb I.1 (hIc I)) (cEmb I.1 (hIc I)) =
      ((S5.omegaPoly QM.T).submatrix (cEmb I.1 (hIc I)) (cEmb I.1 (hIc I))).map (psiH QM.T Q) from rfl,
      pf_map, show cEmb I.1 (hIc I) = fun k => (I.1ᶜ.equivFin.symm (k.cast (hIc I).symm) : Idx m₁ m₂ m₃)
        from rfl, hPG I]
    show toFT (sigmaH QM.T Q ((MvPolynomial.X none - 1) ^ (r - 1) * G I)) = _
    rw [map_mul, map_pow, map_sub, map_one, hsX, sigmaH_apply]
  -- signs
  have hsgn : ∀ I, ∃ s : Lp, (s = 1 ∨ s = -1) ∧
      toFT (plk w I) = toFT s * (c * toFT (D * substLaurent QM.T Q (G I))) := by
    intro I
    rcases hplk I (hIc I) with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [plk_map, h, hpfI, map_one, one_mul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [plk_map, h, hpfI, map_neg, map_one, neg_one_mul]
  choose sg hsg1 hsg2 using hsgn
  have hsq : ∀ I, toFT (sg I) * toFT (sg I) = 1 := fun I => by
    rcases hsg1 I with h | h <;> rw [h] <;> simp
  set F₀ : FT m₁ m₂ m₃ := (c * toFT D)⁻¹
  have hcD : c * toFT D ≠ 0 := mul_ne_zero hc ((map_ne_zero_iff _ (IsFractionRing.injective Lp _)).2 hD)
  have hGI : ∀ I, toFT (substLaurent QM.T Q (G I)) = toFT (sg I) * F₀ * toFT (plk w I) := by
    intro I
    have hF : F₀ * (c * toFT D) = 1 := inv_mul_cancel₀ hcD
    rw [hsg2 I, map_mul]
    linear_combination (-(F₀ * (c * toFT D) * toFT (substLaurent QM.T Q (G I)))) * hsq I +
      (-(toFT (substLaurent QM.T Q (G I)))) * hF
  -- the Laurent factor `f`
  set f : Lp := ∑ I, lam I * (sg I * substLaurent QM.T Q (G I))
  have hfF : toFT f = F₀ := by
    simp only [f, map_sum, map_mul, hGI]
    have : ∀ I, toFT (lam I) * (toFT (sg I) * (toFT (sg I) * F₀ * toFT (plk w I))) =
        F₀ * toFT (lam I * plk w I) := fun I => by
      rw [map_mul]
      linear_combination (toFT (lam I) * F₀ * toFT (plk w I)) * hsq I
    rw [Finset.sum_congr rfl fun I _ => this I, ← Finset.mul_sum, ← map_sum, hlam, map_one, mul_one]
  have hf0 : f ≠ 0 := by
    intro h; rw [h, map_zero] at hfF
    exact inv_ne_zero hcD hfF.symm
  have hrel : ∀ I, substLaurent QM.T Q (G I) = (sg I * f) * plk w I := by
    intro I
    apply IsFractionRing.injective Lp (FT m₁ m₂ m₃)
    rw [hGI, map_mul, map_mul, hfF]
  -- zeros of `f` at the `Q/4` closed-grid points
  set ξ : ℕ → ℂˣ := fun k => Units.mk0 (zeta Q ^ k) (pow_ne_zero _ (hq.ne_zero (NeZero.ne Q)))
  have hzero : ∀ k < Q / 4, evL (uF (ξ k)) f = 0 := by
    intro k hk
    simp only [f, map_sum, map_mul]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [evL_subst_G QM Q hG hk hr1 _ (G I) (hPG I), mul_zero, mul_zero]
  set Sξ : Finset (Fp m₁ m₂ m₃)ˣ := (Finset.range (Q / 4)).image fun k => uF (ξ k)
  have hcard : Sξ.card = Q / 4 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' h
    have h1 := congrArg (fun u : (Fp m₁ m₂ m₃)ˣ => (u : Fp m₁ m₂ m₃)) h
    simp only [uF_val, ξ, Units.val_mk0] at h1
    have h2 := (algebraMap ℂ (Fp m₁ m₂ m₃)).injective h1
    have hkQ : k < Q := by simp at hk; omega
    have hkQ' : k' < Q := by simp at hk'; omega
    exact hq.pow_inj hkQ hkQ' h2
  have hspread : ((Q / 4 : ℕ) : ℤ) ≤ hi f - lo f := by
    rw [← hcard]
    refine card_le_hi_sub_lo hf0 Sξ fun u hu => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
    exact hzero k (Finset.mem_range.1 hk)
  -- the windows of `σ(G_I)`
  set Bc : Idx m₁ m₂ m₃ → ℤ := fun v => ⌈(Q : ℝ) * QM.T.startOf v⌉
  set Ef : Idx m₁ m₂ m₃ → ℤ := fun v => ⌊(Q : ℝ) * QM.T.endOf v⌋
  set N : ℕ := (S5.kMax QM.T).toNat * r
  have ha3 : ∑ v, (QM.T.endOf v - QM.T.startOf v) = 3 / 4 := by
    simp only [Fintype.sum_sum_type, Trio.endOf, Trio.startOf]
    have hA := QM.massA; have hB := QM.massB; have hC := QM.massC
    simp only [ArcList.mass] at hA hB hC
    linarith
  set R4 : ℕ := Q / 4
  have hQ4 : (R4 : ℝ) = Q / 4 := by
    simp only [R4]; rw [Nat.cast_div h4 (by norm_num)]; norm_num
  have hwinI : ∀ I, LWin ((Q : ℤ) * N + ∑ v ∈ I.1, Bc v - ∑ v, Bc v)
      ((Q : ℤ) * N + ∑ v ∈ I.1, Ef v - ∑ v, Bc v + R4) (substLaurent QM.T Q (G I)) := by
    intro I
    refine window_subst QM.T Q (G I) _ _ fun c hc => ?_
    obtain ⟨hl, hu⟩ := hwin I c hc
    have hQr : (0 : ℝ) ≤ Q := by positivity
    have hb : ∀ v, (Bc v : ℝ) = Q * QM.T.startOf v := fun v => (hE v).1
    have he : ∀ v, (Ef v : ℝ) = Q * QM.T.endOf v := fun v => (hE v).2
    simp only [S5.nuW] at hl hu
    have hN : (N : ℝ) = ((S5.kMax QM.T).toNat : ℝ) * r := by simp only [N]; push_cast; ring
    constructor
    · have eL : (((Q : ℤ) * N + ∑ v ∈ I.1, Bc v - ∑ v, Bc v : ℤ) : ℝ) =
          Q * ((N : ℝ) + ∑ v ∈ I.1, QM.T.startOf v - ∑ v, QM.T.startOf v) := by
        push_cast; simp only [hb]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      have eR : ((Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * Bc v : ℤ) : ℝ) =
          Q * ((c none : ℝ) + ∑ a, (c (some a) : ℝ) * QM.T.startOf a) := by
        push_cast; simp only [hb]; rw [mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun a _ => by ring
      have key : (((Q : ℤ) * N + ∑ v ∈ I.1, Bc v - ∑ v, Bc v : ℤ) : ℝ) ≤
          ((Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * Bc v : ℤ) : ℝ) := by
        rw [eL, eR, hN]; exact mul_le_mul_of_nonneg_left hl hQr
      exact_mod_cast key
    · have eL : ((Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * Ef v : ℤ) : ℝ) =
          Q * ((c none : ℝ) + ∑ a, (c (some a) : ℝ) * QM.T.endOf a) := by
        push_cast; simp only [he]; rw [mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun a _ => by ring
      have eR : (((Q : ℤ) * N + ∑ v ∈ I.1, Ef v - ∑ v, Bc v + R4 : ℤ) : ℝ) =
          Q * ((N : ℝ) + ∑ v ∈ I.1, QM.T.endOf v - ∑ v, QM.T.startOf v + (1 - 3 / 4)) := by
        push_cast; rw [hQ4]; simp only [hb, he]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      have key : ((Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * Ef v : ℤ) : ℝ) ≤
          (((Q : ℤ) * N + ∑ v ∈ I.1, Ef v - ∑ v, Bc v + R4 : ℤ) : ℝ) := by
        rw [eL, eR, hN, ← ha3]; exact mul_le_mul_of_nonneg_left hu hQr
      exact_mod_cast key
  -- the inequality
  refine ⟨p, w, hspan, hind, fun q hq' => isUnit_of_dvd_one ?_, fun I I' hI hI' => ?_⟩
  · rw [← hlam]
    exact Finset.dvd_sum fun I _ => dvd_mul_of_dvd_right (hq' I) _
  · have hI0 : plk w I ≠ 0 := hI
    have hI0' : plk w I' ≠ 0 := hI'
    have hs : ∀ I, sg I ≠ 0 := fun I => by
      rcases hsg1 I with h | h <;> rw [h] <;> simp
    have hsf : ∀ I, lo (sg I * f) = lo f ∧ hi (sg I * f) = hi f := fun I => by
      rcases hsg1 I with h | h <;> rw [h]
      · rw [one_mul]; exact ⟨rfl, rfl⟩
      · rw [show (-1 : Lp) = LaurentPolynomial.C (-1) by simp]
        exact ⟨lo_C_mul (by norm_num) hf0, hi_C_mul (by norm_num) hf0⟩
    have hGne : ∀ I, plk w I ≠ 0 → substLaurent QM.T Q (G I) ≠ 0 := fun I h => by
      rw [hrel I]; exact mul_ne_zero (mul_ne_zero (hs I) hf0) h
    have hloI : lo (substLaurent QM.T Q (G I)) = lo f + lo (plk w I) := by
      rw [hrel I, lo_mul (mul_ne_zero (hs I) hf0) hI0, (hsf I).1]
    have hhiI : hi (substLaurent QM.T Q (G I')) = hi f + hi (plk w I') := by
      rw [hrel I', hi_mul (mul_ne_zero (hs I') hf0) hI0', (hsf I').2]
    have h1 := lo_ge_of_LWin (hGne I hI0) (hwinI I)
    have h2 := hi_le_of_LWin (hGne I' hI0') (hwinI I')
    show 0 ≤ (lo (plk w I) - ∑ v ∈ I.1, Bc v) + (∑ v ∈ I'.1, Ef v - hi (plk w I'))
    linarith

end Circle.QC
