import P.QB.Q37Split
import P.Circle.Q35Statements
import P.Fuchs.GenRank

/-!
# QB/Q35Align — `Q35Generic` from `quarter_JX_injective`

`Q35Plan` is the statement of `Circle.quarter_JX_injective` (injectivity of `J_X` over the field
`Kc = ℂ(c)` of the generic coefficients). A family of Laurent polynomials over `ℂ[c]` whose images are
`Kc`-independent is independent after specializing `c ↦ ξ` for generic `ξ` (`generically_inj_of_field`: a
nonzero maximal minor of the coefficient matrix), and a Laurent polynomial over `ℂ` vanishing on `ℂ^×` is zero;
so `Q35Plan → Q35Generic` (`q35Generic_of_plan`).
-/

open MvPolynomial LaurentPolynomial Matrix

noncomputable section

namespace Circle.QB

section General

variable {σ ι : Type*} [Fintype ι] [DecidableEq ι]

lemma coeff_sum_C_mul {R : Type*} [CommSemiring R] (y : ι → R) (F : ι → R[T;T⁻¹]) (n : ℤ) :
    (∑ i, LaurentPolynomial.C (y i) * F i).coeff n = ∑ i, y i * (F i).coeff n := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LaurentPolynomial.smul_eq_C_mul]
  simp

/-- **specialization of independence**: `Kc`-independent images give independence at generic points -/
theorem generically_inj_of_field (col : ι → (MvPolynomial σ ℂ)[T;T⁻¹])
    (h : ∀ y : ι → FractionRing (MvPolynomial σ ℂ),
      ∑ i, LaurentPolynomial.C (y i) *
        AddMonoidAlgebra.mapRingHom ℤ (algebraMap _ (FractionRing (MvPolynomial σ ℂ))) (col i) = 0 →
        y = 0) :
    Generically (σ := σ) (K := ℂ) fun ξ => ∀ y : ι → ℂ,
      ∑ i, LaurentPolynomial.C (y i) * AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval ξ) (col i) = 0 →
        y = 0 := by
  classical
  set N : Finset ℤ := Finset.univ.biUnion fun i => (col i).coeff.support
  set MA : Matrix N ι (MvPolynomial σ ℂ) := Matrix.of fun n i => (col i).coeff n
  have key : ∀ {R : Type} [CommRing R] (g : MvPolynomial σ ℂ →+* R) (y : ι → R),
      (∑ i, LaurentPolynomial.C (y i) * AddMonoidAlgebra.mapRingHom ℤ g (col i) = 0) →
        (MA.map g) *ᵥ y = 0 := by
    intro R _ g y hy
    funext n
    have := congrArg (fun F => F.coeff (n : ℤ)) hy
    simp only [coeff_sum_C_mul, AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [mulVec, dotProduct, Matrix.map_apply, MA, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have key' : ∀ (y : ι → FractionRing (MvPolynomial σ ℂ)),
      (MA.map (algebraMap _ (FractionRing (MvPolynomial σ ℂ)))) *ᵥ y = 0 →
      ∑ i, LaurentPolynomial.C (y i) *
        AddMonoidAlgebra.mapRingHom ℤ (algebraMap _ (FractionRing (MvPolynomial σ ℂ))) (col i) = 0 := by
    intro y hy
    ext n
    rw [coeff_sum_C_mul]
    simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply]
    by_cases hn : n ∈ N
    · have := congrFun hy ⟨n, hn⟩
      simp only [mulVec, dotProduct, Matrix.map_apply, MA, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · refine Finset.sum_eq_zero fun i _ => ?_
      have : (col i).coeff n = 0 := by
        by_contra h0
        exact hn (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h0⟩)
      rw [this, map_zero, mul_zero]
  set φ := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
  have hinj : Function.Injective (MA.map φ).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact h y (key' y hy)
  have hrank : (MA.map φ).rank = Fintype.card ι := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero (MA.map φ) (Fintype.card ι) hrank.ge
  refine ⟨(MA.submatrix r c).det, fun h0 => hrc ?_, fun ξ hξ y hy => ?_⟩
  · rw [show (MA.map φ).submatrix r c = (MA.submatrix r c).map φ from rfl, Fuchs.det_map_ringHom, h0,
      map_zero]
  · have hdet : ((MA.map (MvPolynomial.eval ξ)).submatrix r c).det ≠ 0 := by
      rw [show (MA.map (MvPolynomial.eval ξ)).submatrix r c = (MA.submatrix r c).map
        (MvPolynomial.eval ξ) from rfl, Fuchs.det_map_ringHom]
      exact hξ
    have hle := Fuchs.le_rank_of_det_submatrix_ne_zero _ r c hdet
    have hv := key (MvPolynomial.eval ξ) y hy
    have h3 := LinearMap.finrank_range_add_finrank_ker (MA.map (MvPolynomial.eval ξ)).mulVecLin
    have h4 : Module.finrank ℂ (LinearMap.range (MA.map (MvPolynomial.eval ξ)).mulVecLin) =
      (MA.map (MvPolynomial.eval ξ)).rank := Matrix.finrank_range_mulVecLin _
    rw [Module.finrank_fintype_fun_eq_card] at h3
    have h5 : Module.finrank ℂ (LinearMap.ker (MA.map (MvPolynomial.eval ξ)).mulVecLin) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at h5
    have : y ∈ LinearMap.ker (MA.map (MvPolynomial.eval ξ)).mulVecLin := hv
    rw [h5] at this
    exact (Submodule.mem_bot ℂ).1 this

end General

section Q35

variable {m₁ m₂ m₃ : ℕ}

lemma onlyList_pderiv {l : Fin 3} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    (i : ZX m₁ m₂ m₃) : OnlyList l (pderiv i f) := by
  intro c hc a ha
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hc
  have h1 : c + Finsupp.single i 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, zero_mul] at hc; exact hc rfl
  exact hf _ h1 a (by rw [Finsupp.add_apply]; omega)

lemma eval_onlyList {l : Fin 3} {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : OnlyList l g)
    (w₁ w₂ : ZX m₁ m₂ m₃ → ℂ) (h0 : w₁ none = w₂ none) (h1 : ∀ a, listOf a = l → w₁ (some a) = w₂ (some a)) :
    MvPolynomial.eval w₁ g = MvPolynomial.eval w₂ g := by
  change MvPolynomial.eval₂ (RingHom.id ℂ) w₁ g = MvPolynomial.eval₂ (RingHom.id ℂ) w₂ g
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  rcases i with _ | a
  · exact h0
  · exact h1 a (hg c (MvPolynomial.mem_support_iff.2 hc) a (Finsupp.mem_support_iff.1 hi))

/-- a Laurent polynomial over `ℂ` vanishing on `ℂ^×` is zero -/
lemma laurent_eq_zero_of_eval (F : ℂ[T;T⁻¹])
    (h : ∀ (t : ℂ) (ht : t ≠ 0), LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 t ht) F = 0) : F = 0 := by
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow F
  have hz : f' = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot f' ?_
    refine Set.Infinite.mono (s := ({0}ᶜ : Set ℂ)) (fun t ht => ?_) (Set.finite_singleton 0).infinite_compl
    have ht0 : t ≠ 0 := ht
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 t ht0)) hf'
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, h t ht0, zero_mul] at this
    show f'.eval t = 0
    rw [Polynomial.eval]
    simpa only [Units.val_mk0] using this
  rw [hz, map_zero] at hf'
  have hu : IsUnit (T (n : ℤ) : ℂ[T;T⁻¹]) := isUnit_T _
  exact (hu.mul_left_eq_zero).1 hf'.symm

lemma mapRingHom_C {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (r : R) :
    AddMonoidAlgebra.mapRingHom ℤ φ (LaurentPolynomial.C r) = LaurentPolynomial.C (φ r) := by
  rw [← single_eq_C, ← single_eq_C, AddMonoidAlgebra.mapRingHom_single]

lemma mapRingHom_T {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ φ (T n : R[T;T⁻¹]) = T n := by
  rw [T, T, AddMonoidAlgebra.mapRingHom_single, map_one]

lemma coeff_T {R : Type*} [Semiring R] (n m : ℤ) : (T n : R[T;T⁻¹]).coeff m = if n = m then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- the generic input over `ℂ[c]` -/
def genInputA (T' : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (v : Idx m₁ m₂ m₃) :
    (MvPolynomial (CI m₁ m₂ m₃) ℂ)[T;T⁻¹] :=
  if listOf v = l then
    ∑ u ∈ fullDigits T' Q v, LaurentPolynomial.C (MvPolynomial.X (v, u)) * T u
  else 0

/-- `g(T^Q, X(T))` over `ℂ[c]` -/
def evalGenA (T' : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (MvPolynomial (CI m₁ m₂ m₃) ℂ)[T;T⁻¹] :=
  aeval (fun o => Option.elim o (T (Q : ℤ)) (genInputA T' Q l)) g

lemma map_evalGenA (T' : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    AddMonoidAlgebra.mapRingHom ℤ (algebraMap (MvPolynomial (CI m₁ m₂ m₃) ℂ) (Kc m₁ m₂ m₃))
      (evalGenA T' Q l g) = evalGen T' Q l g := by
  rw [evalGenA, evalGen, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, LaurentPolynomial.algebraMap_apply, mapRingHom_C]
    rw [← IsScalarTower.algebraMap_apply]
  · funext o
    rcases o with _ | v
    · simp [mapRingHom_T]
    · simp only [Option.elim, genInputA, genInput, fullDigits]
      split_ifs
      · simp [map_sum, mapRingHom_C, mapRingHom_T]
      · simp

lemma eval_evalGenA (T' : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (ξ : CI m₁ m₂ m₃ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 t ht)
      (AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval ξ) (evalGenA T' Q l g)) =
    MvPolynomial.eval (fun o => Option.elim o (t ^ Q) (fun v => if listOf v = l then
      evalArr T' Q (fun a u => ξ (a, u)) t v else 0)) g := by
  set E := (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 t ht)).comp
    (AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval ξ))
  change E (evalGenA T' Q l g) = _
  rw [evalGenA, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  change _ = MvPolynomial.eval₂ (RingHom.id ℂ) _ g
  congr 1
  · refine RingHom.ext fun c => ?_
    simp [E, mapRingHom_C]
  · funext o
    rcases o with _ | v
    · simp [E, mapRingHom_T]
    · simp only [Option.elim, genInputA, evalArr]
      split_ifs
      · simp [E, map_sum, mapRingHom_C, mapRingHom_T]
      · simp [E]

/-- **Q35** as a proposition: verbatim the statement of `Circle.quarter_JX_injective`
(`P/Circle/Q35Statements.lean`), with `hQU` moved in front -/
def Q35Plan : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3),
    1 / 2 < width QM.T 1 (S3.f l) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∀ Y : Idx m₁ m₂ m₃ → LaurentPolynomial (Kc m₁ m₂ m₃),
        (∀ v, listOf v ≠ l → Y v = 0) →
        (∀ v u, (Y v).coeff u ≠ 0 →
          u ∈ Finset.Icc ⌈(Q : ℝ) * QM.T.startOf v⌉ ⌊(Q : ℝ) * QM.T.endOf v⌋) →
        ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
          evalGen QM.T Q l (pderiv (some v) (S3.f l)) * Y v = 0 →
        Y = 0

/-- **`Q35Generic` from `Q35`** -/
theorem q35Generic_of_plan (h : Q35Plan) : Q35Generic := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F _
  classical
  obtain ⟨q₀, Q₀, hq₀, hP⟩ := h hQU QM S3 l hW
  refine ⟨q₀, Q₀, hq₀, fun Q hQ _ hQ0 => ?_⟩
  haveI : NeZero Q := ⟨hQ.1.ne'⟩
  set f := S3.f l
  have hf : OnlyList l f := (S3.hf l).1.1
  let ι := Σ v : {v : Idx m₁ m₂ m₃ // listOf v = l}, ↥(fullDigits QM.T Q v.1)
  let colA : ι → (MvPolynomial (CI m₁ m₂ m₃) ℂ)[T;T⁻¹] := fun p =>
    evalGenA QM.T Q l (pderiv (some p.1.1) f) * T p.2.1
  have hsub : ∀ {R : Type} [AddCommMonoid R] (g : Idx m₁ m₂ m₃ → R),
      ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), g v =
        ∑ v : {v : Idx m₁ m₂ m₃ // listOf v = l}, g v.1 := by
    intro R _ g
    exact Finset.sum_subtype _ (fun v => by simp) g
  have hgen := generically_inj_of_field (σ := CI m₁ m₂ m₃) (ι := ι) colA (by
    intro yK hyK
    set Y : Idx m₁ m₂ m₃ → LaurentPolynomial (Kc m₁ m₂ m₃) := fun v =>
      if hv : listOf v = l then
        ∑ u : ↥(fullDigits QM.T Q v), LaurentPolynomial.C (yK ⟨⟨v, hv⟩, u⟩) * T u.1
      else 0 with hYdef
    have hYc : ∀ v (hv : listOf v = l) (u : ℤ), (Y v).coeff u =
        ∑ u' : ↥(fullDigits QM.T Q v), yK ⟨⟨v, hv⟩, u'⟩ * (if u'.1 = u then 1 else 0) := by
      intro v hv u
      simp only [hYdef, dif_pos hv]
      rw [coeff_sum_C_mul]
      simp only [coeff_T]
    have hY := hP Q hQ hQ0 Y (fun v hv => by simp [hYdef, hv]) (fun v u hu => by
        by_cases hv : listOf v = l
        · rw [hYc v hv u] at hu
          by_contra hn
          apply hu
          refine Finset.sum_eq_zero fun u' _ => ?_
          rw [if_neg, mul_zero]
          intro he; exact hn (he ▸ u'.2)
        · simp [hYdef, hv] at hu) (by
        rw [hsub]
        rw [← hyK, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [hYdef, dif_pos v.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [colA, map_mul, map_evalGenA, mapRingHom_T]
        ring)
    funext p
    obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := p
    have := congrArg (fun F => (F v).coeff u) hY
    simp only [Pi.zero_apply, AddMonoidAlgebra.coeff_zero] at this
    rw [hYc v hv u, Fintype.sum_eq_single ⟨u, hu⟩ (fun u' hu' => by
      rw [if_neg, mul_zero]; intro he; exact hu' (Subtype.ext he))] at this
    simpa using this)
  refine hgen.mono fun ξ hξ y hy v hv u hu => ?_
  set y' : ι → ℂ := fun p => y p.1.1 p.2.1
  have hz : ∑ p, LaurentPolynomial.C (y' p) *
      AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval ξ) (colA p) = 0 := by
    refine laurent_eq_zero_of_eval _ fun t ht => ?_
    have h1 := hy t ht
    rw [hsub] at h1
    rw [map_sum, Fintype.sum_sigma, ← h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [evalArr, Finset.mul_sum]
    rw [← Finset.sum_coe_sort (fullDigits QM.T Q v.1)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [colA, map_mul, mapRingHom_C, mapRingHom_T, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, eval_evalGenA, RingHom.id_apply, y']
    rw [eval_onlyList (onlyList_pderiv hf _) _
      (fun o => Option.elim o (t ^ Q) (evalArr QM.T Q (fun a u => ξ (a, u)) t)) rfl
      (fun a ha => by simp [ha])]
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
    simp only [evalAt]
    ring
  have := congrFun (hξ y' hz) ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
  simpa [y'] using this

end Q35

end Circle.QB
