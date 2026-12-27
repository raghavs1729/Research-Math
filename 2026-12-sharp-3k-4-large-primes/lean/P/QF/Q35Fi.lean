import P.QF.Q35Point

/-!
# QF/Q35Fi — `Q35Fi` (corrected `lem:w3-inj`) from the spanning claim

* `generically_inj_of_point`: a family of Laurent polynomials over `ℂ[ξ]` independent after specializing at
  one point is independent at generic points (nonzero maximal minor);
* `generic_of_point`: injectivity of `J_X` at one complex point gives `P35` generically;
* `exists_lgrid`: the closed grid of every list on admissible grids (from `exists_listGrid2`, same proof);
* **`q35Fi_of_span : SpanInputQ35 → Q35Fi`**.
-/

open MvPolynomial LaurentPolynomial Matrix Circle.QC

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QF

open Circle.QB

theorem generically_inj_of_point {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (col : ι → (MvPolynomial σ ℂ)[T;T⁻¹]) (ξ₀ : σ → ℂ)
    (h : ∀ y : ι → ℂ, ∑ i, LaurentPolynomial.C (y i) *
      AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval ξ₀) (col i) = 0 → y = 0) :
    Generically (σ := σ) (K := ℂ) fun ξ => ∀ y : ι → ℂ,
      ∑ i, LaurentPolynomial.C (y i) * AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval ξ) (col i) = 0 →
        y = 0 := by
  classical
  set N : Finset ℤ := Finset.univ.biUnion fun i => (col i).coeff.support
  set MA : Matrix N ι (MvPolynomial σ ℂ) := Matrix.of fun n i => (col i).coeff n
  have key : ∀ (ξ : σ → ℂ) (y : ι → ℂ),
      (∑ i, LaurentPolynomial.C (y i) * AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval ξ) (col i) = 0) ↔
        (MA.map (MvPolynomial.eval ξ)) *ᵥ y = 0 := by
    intro ξ y
    constructor
    · intro hy
      funext n
      have := congrArg (fun F => F.coeff (n : ℤ)) hy
      simp only [coeff_sum_C_mul, AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply] at this
      simp only [mulVec, dotProduct, Matrix.map_apply, MA, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · intro hy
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
  have hinj : Function.Injective (MA.map (MvPolynomial.eval ξ₀)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact h y ((key ξ₀ y).2 hy)
  have hrank : (MA.map (MvPolynomial.eval ξ₀)).rank = Fintype.card ι := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card]
  obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero (MA.map (MvPolynomial.eval ξ₀))
    (Fintype.card ι) hrank.ge
  have hev : ∀ ξ : σ → ℂ, ((MA.map (MvPolynomial.eval ξ)).submatrix r c).det =
      MvPolynomial.eval ξ (MA.submatrix r c).det := fun ξ => by
    rw [show (MA.map (MvPolynomial.eval ξ)).submatrix r c = (MA.submatrix r c).map
      (MvPolynomial.eval ξ) from rfl, Fuchs.det_map_ringHom]
  refine ⟨(MA.submatrix r c).det, fun h0 => hrc (by rw [hev, h0, map_zero]), fun ξ hξ y hy => ?_⟩
  have hdet : ((MA.map (MvPolynomial.eval ξ)).submatrix r c).det ≠ 0 := by rw [hev]; exact hξ
  have hle := Fuchs.le_rank_of_det_submatrix_ne_zero _ r c hdet
  have hv := (key ξ y).1 hy
  have h3 := LinearMap.finrank_range_add_finrank_ker (MA.map (MvPolynomial.eval ξ)).mulVecLin
  have h4 : Module.finrank ℂ (LinearMap.range (MA.map (MvPolynomial.eval ξ)).mulVecLin) =
    (MA.map (MvPolynomial.eval ξ)).rank := Matrix.finrank_range_mulVecLin _
  rw [Module.finrank_fintype_fun_eq_card] at h3
  have h5 : Module.finrank ℂ (LinearMap.ker (MA.map (MvPolynomial.eval ξ)).mulVecLin) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h5
  have : y ∈ LinearMap.ker (MA.map (MvPolynomial.eval ξ)).mulVecLin := hv
  rw [h5] at this
  exact (Submodule.mem_bot ℂ).1 this

variable {m₁ m₂ m₃ : ℕ}

/-- injectivity at one point gives injectivity at generic points -/
theorem generic_of_point (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (l : Fin 3) (Q : ℕ)
    (x₀ : Idx m₁ m₂ m₃ → ℤ → ℂ) (h0 : P35 QM S3 l Q x₀) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ => P35 QM S3 l Q fun a u => ξ (a, u) := by
  classical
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
  -- the Laurent sum evaluated at `t`
  have heval : ∀ (ξ : CI m₁ m₂ m₃ → ℂ) (y' : ι → ℂ) (t : ℂ) (ht : t ≠ 0),
      LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 t ht)
        (∑ p, LaurentPolynomial.C (y' p) * AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval ξ) (colA p)) =
      ∑ v ∈ Finset.univ.filter (fun v => listOf v = l),
        evalAt QM.T Q (fun a u => ξ (a, u)) t (pderiv (some v) f) *
          ∑ u : ↥(fullDigits QM.T Q v), (if hv : listOf v = l then y' ⟨⟨v, hv⟩, u⟩ else 0) * t ^ u.1 := by
    intro ξ y' t ht
    rw [hsub, map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [dif_pos v.2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [colA, map_mul, mapRingHom_C, mapRingHom_T, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, eval_evalGenA, RingHom.id_apply]
    rw [eval_onlyList (onlyList_pderiv hf _) _
      (fun o => Option.elim o (t ^ Q) (evalArr QM.T Q (fun a u => ξ (a, u)) t)) rfl
      (fun a ha => by simp [ha])]
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
    simp only [evalAt]
    ring
  set ξ₀ : CI m₁ m₂ m₃ → ℂ := fun p => x₀ p.1 p.2
  have hgen := generically_inj_of_point (σ := CI m₁ m₂ m₃) (ι := ι) colA ξ₀ (by
    intro y' hy'
    set y : Idx m₁ m₂ m₃ → ℤ → ℂ := fun v u => if hv : listOf v = l then
      (if hu : u ∈ fullDigits QM.T Q v then y' ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ else 0) else 0
    have hJ : ∀ t : ℂ, t ≠ 0 → ∑ v ∈ Finset.univ.filter (fun v => listOf v = l),
        evalAt QM.T Q x₀ t (pderiv (some v) f) * evalArr QM.T Q y t v = 0 := by
      intro t ht
      have h1 := heval ξ₀ y' t ht
      rw [hy', map_zero] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun v hv => ?_
      congr 1
      rw [evalArr, ← Finset.sum_coe_sort (fullDigits QM.T Q v)]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [y, dif_pos (Finset.mem_filter.1 hv).2, dif_pos u.2]
    funext p
    obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := p
    have := h0 y hJ v hv u hu
    simpa [y, hv, hu] using this)
  refine hgen.mono fun ξ hξ y hy v hv u hu => ?_
  set y' : ι → ℂ := fun p => y p.1.1 p.2.1
  have hz : ∑ p, LaurentPolynomial.C (y' p) *
      AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.eval ξ) (colA p) = 0 := by
    refine laurent_eq_zero_of_eval _ fun t ht => ?_
    rw [heval ξ y' t ht, ← hy t ht]
    refine Finset.sum_congr rfl fun w hw => ?_
    congr 1
    rw [evalArr, ← Finset.sum_coe_sort (fullDigits QM.T Q w)]
    refine Finset.sum_congr rfl fun u' _ => ?_
    simp only [y', dif_pos (Finset.mem_filter.1 hw).2]
  have := congrFun (hξ y' hz) ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
  simpa [y'] using this

lemma three_le_card_list (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) :
    3 ≤ Fintype.card (ListIdx m₁ m₂ m₃ l) := by
  obtain ⟨h1, h2, h3⟩ := QM.counts
  fin_cases l
  · show 3 ≤ Fintype.card (ListIdx m₁ m₂ m₃ 0)
    rw [Fintype.card_congr listEquiv0, Fintype.card_fin]; exact h1
  · show 3 ≤ Fintype.card (ListIdx m₁ m₂ m₃ 1)
    rw [Fintype.card_congr listEquiv1, Fintype.card_fin]; exact h2
  · show 3 ≤ Fintype.card (ListIdx m₁ m₂ m₃ 2)
    rw [Fintype.card_congr listEquiv2, Fintype.card_fin]; exact h3

/-- the closed grid of every list on admissible grids (the proof of `exists_listGrid2`) -/
theorem exists_lgrid (QM : QuarterModel m₁ m₂ m₃) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → ∀ l : Fin 3, Nonempty (LGrid QM.T Q l) := by
  classical
  choose rb hrb using fun a => (endpoints_rat QM.T QM.rational a).1
  choose re hre using fun a => (endpoints_rat QM.T QM.rational a).2
  set q₀ := ∏ a, ((rb a).den * (re a).den)
  have hq₀ : 0 < q₀ := Finset.prod_pos fun a _ => Nat.mul_pos (rb a).den_pos (re a).den_pos
  refine ⟨q₀, hq₀, fun Q hadm l => ?_⟩
  have hQ : 0 < Q := hadm.1
  have hprod : ∀ a, (rb a).den * (re a).den ∣ q₀ := fun a =>
    Finset.dvd_prod_of_mem (fun a => (rb a).den * (re a).den) (Finset.mem_univ a)
  have hdvd : ∀ a, (rb a).den ∣ Q ∧ (re a).den ∣ Q := fun a =>
    ⟨(dvd_mul_right _ _).trans ((hprod a).trans hadm.2), (dvd_mul_left _ _).trans ((hprod a).trans hadm.2)⟩
  choose zb hzb using fun a => int_of_den_dvd (rb a) (hdvd a).1
  choose ze hze using fun a => int_of_den_dvd (re a) (hdvd a).2
  have hB : ∀ a, (Q : ℝ) * QM.T.startOf a = zb a := fun a => by rw [hrb a, hzb a]
  have hE : ∀ a, (Q : ℝ) * QM.T.endOf a = ze a := fun a => by rw [hre a, hze a]
  obtain ⟨m, e, _, hord, hwrap, hpos, _⟩ := list_data QM.T l
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine ⟨LGrid.mk m e (fun a => zb a.1) (fun a => ze a.1) ?_ ?_ ?_ ?_ ?_⟩
  · intro a
    have := hpos a
    have h1 : (zb a.1 : ℝ) ≤ ze a.1 := by rw [← hB, ← hE]; nlinarith
    exact_mod_cast h1
  · intro a a' h
    have := hord a a' h
    have h1 : (ze a.1 : ℝ) < zb a'.1 := by rw [← hB, ← hE]; nlinarith
    exact_mod_cast h1
  · intro a a'
    have := hwrap a a'
    have h1 : (ze a'.1 : ℝ) < zb a.1 + Q := by rw [← hB, ← hE]; nlinarith
    exact_mod_cast h1
  · intro a
    simp only [fullDigits]
    rw [hB, hE, Int.ceil_intCast, Int.floor_intCast]
  · have := three_le_card_list QM l
    rw [Fintype.card_congr e, Fintype.card_fin] at this
    exact this

/-- **`Q35Fi` from the spanning claim** -/
theorem q35Fi_of_span (hS : SpanInputQ35) : Q35Fi := by
  intro hQU m₁ m₂ m₃ QM S3 l hW hfi d F _
  obtain ⟨q₁, Q₁, hq₁, hspan⟩ := hS hQU QM S3 l hW hfi
  obtain ⟨q₀, hq₀, hgrid⟩ := exists_lgrid QM
  refine ⟨q₀ * q₁, Q₁ + 1, Nat.mul_pos hq₀ hq₁, fun Q hQ _ hQ1 => ?_⟩
  have hQ0 : 0 < Q := hQ.1
  have hadm0 : Admissible q₀ Q := ⟨hQ0, (Dvd.intro _ rfl).trans hQ.2⟩
  have hadm1 : Admissible q₁ Q := ⟨hQ0, (Dvd.intro_left _ rfl).trans hQ.2⟩
  obtain ⟨G⟩ := hgrid Q hadm0 l
  obtain ⟨x₀, hx₀⟩ := point_inj QM S3 l hQ0 G hfi (hspan Q hadm1 (by omega) G)
  exact generic_of_point QM S3 l Q x₀ hx₀

end Circle.QF
