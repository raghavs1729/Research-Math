import P.Curve.MonoRoots
import P.Circle.Generic

/-!
# `MonodromyTransfer` from the full Galois group (B5.5)

the named hypothesis `MonodromyTransfer` (P/S5/RootsIndep.lean) is, in the source,
"the monodromy of the roots is the full symmetric group" plus a specialization argument (focalroots.md
l.106–167). This file proves the specialization argument in general: if `P = X^k P₀` over `A = ℂ[ξ]`, `P₀(0) ≠ 0`,
`P₀` separable over `K = ℂ(ξ)` with Galois group acting `n`-transitively on its roots for every `n`
(`FullGalois`), then for every finite family `E`: generically no relation at all nonzero roots ⇒ generically no
relation at any `#ι` of them (`monodromyTransfer_of_fullGalois`). Proof: at the generic point either every maximal
minor `det (E_i(y_{g j}))` is nonzero (then their product, a symmetric function of the roots, specializes:
`exists_spec`), or one vanishes, hence all (Galois), and then the coefficients of `∏_g (Z − det_g)` specialize
to those of `Z^m`, giving a relation at all roots for generic `ξ`, against the hypothesis.
-/

open Polynomial

namespace CirclePlan.Curve

variable {τ : Type}

/-- nonzero roots (`nzRoots`, P/Circle/S5Defs.lean) -/
noncomputable def nzRoots' (P : ℂ[X]) : Finset ℂ := by
  classical exact P.roots.toFinset.filter (· ≠ 0)

/-- the Galois group of `p` acts `n`-transitively on the roots of `p` for every `n` (for separable `p`:
the Galois group is the full symmetric group of the roots) -/
def FullGalois {K : Type} [Field K] (p : K[X]) : Prop :=
  ∀ (n : ℕ) (u v : Fin n → p.SplittingField), Function.Injective u → Function.Injective v →
    (∀ j, u j ∈ p.rootSet p.SplittingField) → (∀ j, v j ∈ p.rootSet p.SplittingField) →
    ∃ σ : p.SplittingField ≃ₐ[K] p.SplittingField, ∀ j, σ (u j) = v j

theorem exists_enum' {L : Type*} [Field L] (q : L[X]) (hsep : q.Separable) (hsplit : q.Splits) (N : ℕ)
    (hN : q.natDegree = N) :
    ∃ y : Fin N → L, Function.Injective y ∧ Finset.univ.val.map y = q.roots := by
  subst hN; exact exists_enum q hsep hsplit

/-- the roots at a generic specialization -/
theorem generic_roots (P P₀ : (MvPolynomial τ ℂ)[X]) (k : ℕ) (hP : P = X ^ k * P₀)
    (h0 : P₀.coeff 0 ≠ 0) (hsep : (P₀.map (algebraMap _ (FractionRing (MvPolynomial τ ℂ)))).Separable) :
    ∃ g₀ : MvPolynomial τ ℂ, g₀ ≠ 0 ∧ ∀ ξ, MvPolynomial.eval ξ g₀ ≠ 0 →
      MvPolynomial.eval ξ P₀.leadingCoeff ≠ 0 ∧ ∃ z : Fin P₀.natDegree → ℂ, Function.Injective z ∧
        Finset.univ.val.map z = (P₀.map (MvPolynomial.eval ξ)).roots ∧
        nzRoots' (P.map (MvPolynomial.eval ξ)) = Finset.univ.image z := by
  classical
  have hP₀ : P₀ ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  obtain ⟨a, b, r, hr, hab⟩ := exists_sep_cert P₀ hsep
  refine ⟨P₀.leadingCoeff * P₀.coeff 0 * r,
    mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hP₀) h0) hr, fun ξ hξ => ?_⟩
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hξ
  obtain ⟨⟨hlc, hc0⟩, hrξ⟩ := hξ
  set φ := MvPolynomial.eval ξ
  refine ⟨hlc, ?_⟩
  set q := P₀.map φ
  have hqN : q.natDegree = P₀.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc
  have hq0 : q ≠ 0 := fun h => by
    have := congrArg leadingCoeff h
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc, leadingCoeff_zero] at this
    exact hlc this
  obtain ⟨z, hz, hzr⟩ := exists_enum' q (separable_map_of_cert φ hab hrξ) (IsAlgClosed.splits q) _ hqN
  refine ⟨z, hz, hzr, ?_⟩
  have h0q : (0 : ℂ) ∉ q.roots := by
    rw [mem_roots hq0, IsRoot, ← coeff_zero_eq_eval_zero, coeff_map]; exact hc0
  have hPξ : P.map φ = X ^ k * q := by rw [hP, Polynomial.map_mul, Polynomial.map_pow, map_X]
  rw [nzRoots', hPξ, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hq0), roots_X_pow]
  ext t
  simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h | h, ht⟩
    · exact absurd (Multiset.eq_of_mem_replicate (by simpa [Multiset.nsmul_singleton] using h)) ht
    · rw [← hzr] at h
      simpa using h
  · rintro ⟨j, rfl⟩
    have hm : z j ∈ q.roots := by rw [← hzr]; simp
    exact ⟨Or.inr hm, fun h => h0q (h ▸ hm)⟩

theorem exists_eval_ne_zero {p : MvPolynomial τ ℂ} (hp : p ≠ 0) : ∃ ξ, MvPolynomial.eval ξ p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun ξ => by rw [h ξ, map_zero])

/-- **`MonodromyTransfer` from the full Galois group** -/
theorem monodromyTransfer_of_fullGalois (P P₀ : (MvPolynomial τ ℂ)[X]) (k : ℕ) (hP : P = X ^ k * P₀)
    (h0 : P₀.coeff 0 ≠ 0)
    (hsep : (P₀.map (algebraMap _ (FractionRing (MvPolynomial τ ℂ)))).Separable)
    (hgal : FullGalois (P₀.map (algebraMap _ (FractionRing (MvPolynomial τ ℂ)))))
    (ι : Type) [Fintype ι] (E : ι → (MvPolynomial τ ℂ)[X])
    (H1 : Circle.Generically (σ := τ) (K := ℂ) fun ξ => ∀ c : ι → ℂ,
      (∀ t ∈ nzRoots' (P.map (MvPolynomial.eval ξ)),
        ∑ i, c i * ((E i).map (MvPolynomial.eval ξ)).eval t = 0) → c = 0) :
    Circle.Generically (σ := τ) (K := ℂ) fun ξ =>
      ∀ R ⊆ nzRoots' (P.map (MvPolynomial.eval ξ)), R.card = Fintype.card ι → ∀ c : ι → ℂ,
        (∀ t ∈ R, ∑ i, c i * ((E i).map (MvPolynomial.eval ξ)).eval t = 0) → c = 0 := by
  classical
  set K := FractionRing (MvPolynomial τ ℂ)
  set p := P₀.map (algebraMap _ K)
  have hP₀ : P₀ ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  have hlc : P₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP₀
  set e := Fintype.equivFin ι
  set n := Fintype.card ι
  let E' : Fin n → (MvPolynomial τ ℂ)[X] := fun i => E (e.symm i)
  -- the generic point
  let φΩ : MvPolynomial τ ℂ →+* p.SplittingField :=
    (algebraMap K p.SplittingField).comp (algebraMap _ K)
  have hφΩ : Function.Injective φΩ :=
    (algebraMap K p.SplittingField).injective.comp (IsFractionRing.injective _ K)
  have hmap : P₀.map φΩ = p.map (algebraMap K p.SplittingField) := by
    rw [Polynomial.map_map]
  have hpN : (p.map (algebraMap K p.SplittingField)).natDegree = P₀.natDegree := by
    rw [← hmap]; exact natDegree_map_eq_of_injective hφΩ _
  obtain ⟨y, hy, hyr⟩ := exists_enum' _ (hsep.map) (SplittingField.splits p) _ hpN
  have hp0 : p.map (algebraMap K p.SplittingField) ≠ 0 := by
    rw [← hmap]; exact (Polynomial.map_ne_zero_iff hφΩ).mpr hP₀
  have hyroot : ∀ j, y j ∈ p.rootSet p.SplittingField := fun j => by
    have hm : y j ∈ (p.map (algebraMap K p.SplittingField)).roots := by rw [← hyr]; simp
    rw [mem_roots hp0, IsRoot, eval_map, ← aeval_def] at hm
    exact mem_rootSet'.mpr ⟨hp0, hm⟩
  have hφΩlc : φΩ P₀.leadingCoeff ≠ 0 := (map_ne_zero_iff φΩ hφΩ).mpr hlc
  have hyr' : Finset.univ.val.map y = (P₀.map φΩ).roots := by rw [hmap]; exact hyr
  -- the minors at the generic point
  let det' : ∀ {L : Type} [Field L] (φ : MvPolynomial τ ℂ →+* L) (w : Fin P₀.natDegree → L)
      (g : Fin n ↪ Fin P₀.natDegree), L :=
    fun φ w g => (Matrix.of fun j i => (E' i).eval₂ φ (w (g j))).det
  -- Galois: all minors at the generic point are conjugate
  have hconj : ∀ g g' : Fin n ↪ Fin P₀.natDegree, ∃ σ : p.SplittingField ≃ₐ[K] p.SplittingField,
      σ (det' φΩ y g) = det' φΩ y g' := by
    intro g g'
    obtain ⟨σ, hσ⟩ := hgal n (y ∘ g) (y ∘ g') (hy.comp g.injective) (hy.comp g'.injective)
      (fun j => hyroot _) (fun j => hyroot _)
    refine ⟨σ, ?_⟩
    have hcomm : (σ : p.SplittingField →+* p.SplittingField).comp φΩ = φΩ :=
      RingHom.ext fun a => σ.commutes _
    simp only [det']
    show (σ : p.SplittingField →+* p.SplittingField) _ = _
    rw [RingHom.map_det]
    congr 1
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [Polynomial.hom_eval₂, hcomm]
    congr 1
    exact hσ j
  obtain ⟨g₀, hg₀, hgen⟩ := generic_roots P P₀ k hP h0 hsep
  by_cases hall : ∀ g, det' φΩ y g ≠ 0
  · -- case A: the product of the minors specializes
    obtain ⟨D, T, hT⟩ := exists_spec P₀ (prodMinor_isSymmetric (A := MvPolynomial τ ℂ) E')
    have hTΩ := hT p.SplittingField φΩ hφΩlc y hyr'
    rw [eval₂_prodMinor] at hTΩ
    have hT0 : T ≠ 0 := by
      intro h
      rw [h, map_zero] at hTΩ
      exact (mul_ne_zero (pow_ne_zero _ hφΩlc) (Finset.prod_ne_zero_iff.mpr fun g _ => hall g))
        hTΩ.symm
    refine ⟨g₀ * T, mul_ne_zero hg₀ hT0, fun ξ hξ => ?_⟩
    rw [map_mul] at hξ
    obtain ⟨hlcξ, z, hz, hzr, hnz⟩ := hgen ξ (left_ne_zero_of_mul hξ)
    have hTξ := hT ℂ (MvPolynomial.eval ξ) hlcξ z hzr
    rw [eval₂_prodMinor] at hTξ
    have hprod : ∏ g : Fin n ↪ Fin P₀.natDegree, det' (MvPolynomial.eval ξ) z g ≠ 0 := by
      intro h
      apply right_ne_zero_of_mul hξ
      rw [hTξ]
      exact mul_eq_zero_of_right _ h
    intro R hR hcard c hc
    -- the rows of `R`
    set S := Finset.univ.filter fun j => z j ∈ R
    have hSR : S.image z = R := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro ht
        have := hR ht
        rw [hnz, Finset.mem_image] at this
        obtain ⟨j, -, rfl⟩ := this
        exact ⟨j, ht, rfl⟩
    have hScard : S.card = n := by
      rw [← hcard, ← hSR, Finset.card_image_of_injective _ hz]
    let g : Fin n ↪ Fin P₀.natDegree := (S.orderEmbOfFin hScard).toEmbedding
    have hgdet : det' (MvPolynomial.eval ξ) z g ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hprod) g (Finset.mem_univ _)
    have hv : Matrix.mulVec (Matrix.of fun j i => (E' i).eval₂ (MvPolynomial.eval ξ) (z (g j)))
        (fun i => c (e.symm i)) = 0 := by
      funext j
      have hmem : z (g j) ∈ R := by
        have : g j ∈ S := S.orderEmbOfFin_mem hScard j
        simpa [S] using this
      have := hc _ hmem
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [E', Equiv.symm_apply_apply, eval_map]
      ring
    have h0c := Matrix.eq_zero_of_mulVec_eq_zero hgdet hv
    funext i
    simpa using congrFun h0c (e i)
  · -- case B: impossible
    exfalso
    push Not at hall
    obtain ⟨g₁, hg₁⟩ := hall
    have hall0 : ∀ g, det' φΩ y g = 0 := fun g => by
      obtain ⟨σ, hσ⟩ := hconj g₁ g
      rw [← hσ, hg₁, map_zero]
    obtain ⟨h₁, hh₁, hH1⟩ := H1
    obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero (mul_ne_zero hh₁ hg₀)
    rw [map_mul] at hξ
    obtain ⟨hlcξ, z, hz, hzr, hnz⟩ := hgen ξ (right_ne_zero_of_mul hξ)
    set m := Fintype.card (Fin n ↪ Fin P₀.natDegree)
    -- the coefficients of `∏ (Z − det_g)` specialize to those of `Z^m`
    have hcoef : ∀ k' : ℕ, ((∏ g : Fin n ↪ Fin P₀.natDegree,
        (Polynomial.X - Polynomial.C (det' (MvPolynomial.eval ξ) z g))).coeff k') =
        if k' = m then 1 else 0 := by
      intro k'
      have hsym := (charMinor_coeff_isSymmetric (A := MvPolynomial τ ℂ) (N := P₀.natDegree) E' k').sub
        (MvPolynomial.IsSymmetric.C (if k' = m then (1 : MvPolynomial τ ℂ) else 0))
      obtain ⟨D, T, hT⟩ := exists_spec P₀ hsym
      have hΩ := hT p.SplittingField φΩ hφΩlc y hyr'
      have hval : ∀ {L : Type} [Field L] (φ : MvPolynomial τ ℂ →+* L) (w : Fin P₀.natDegree → L),
          MvPolynomial.eval₂ φ w ((charMinor (N := P₀.natDegree) E').coeff k') =
            (∏ g : Fin n ↪ Fin P₀.natDegree, (Polynomial.X - Polynomial.C (det' φ w g))).coeff k' := by
        intro L _ φ w
        rw [← map_charMinor, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom]
      have hΩ0 : MvPolynomial.eval₂ φΩ y ((charMinor (N := P₀.natDegree) E').coeff k' -
          MvPolynomial.C (if k' = m then (1 : MvPolynomial τ ℂ) else 0)) = 0 := by
        rw [MvPolynomial.eval₂_sub, hval, MvPolynomial.eval₂_C]
        simp only [hall0, map_zero, sub_zero, Finset.prod_const, Finset.card_univ]
        rw [Polynomial.coeff_X_pow]
        split_ifs <;> simp
      rw [hΩ0, mul_zero] at hΩ
      have hT0 : T = 0 := hφΩ (by rw [hΩ, map_zero])
      have hξT := hT ℂ (MvPolynomial.eval ξ) hlcξ z hzr
      rw [hT0, map_zero, MvPolynomial.eval₂_sub, hval, MvPolynomial.eval₂_C] at hξT
      have := (mul_eq_zero.mp hξT.symm).resolve_left (pow_ne_zero _ hlcξ)
      rw [sub_eq_zero] at this
      rw [this]
      split_ifs <;> simp
    have hpoly : (∏ g : Fin n ↪ Fin P₀.natDegree,
        (Polynomial.X - Polynomial.C (det' (MvPolynomial.eval ξ) z g))) = Polynomial.X ^ m := by
      ext k'
      rw [hcoef, Polynomial.coeff_X_pow]
    have hdet0 : ∀ g, det' (MvPolynomial.eval ξ) z g = 0 := fun g => by
      have := congrArg (Polynomial.eval (det' (MvPolynomial.eval ξ) z g)) hpoly
      rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ g) (by simp), eval_pow,
        eval_X] at this
      exact eq_zero_of_pow_eq_zero this.symm
    obtain ⟨c', hc'0, hc'⟩ := exists_mulVec_eq_zero_of_minors
      (Matrix.of fun j i => (E' i).eval₂ (MvPolynomial.eval ξ) (z j)) (fun g => hdet0 g)
    apply hc'0
    have hzero := hH1 ξ (left_ne_zero_of_mul hξ) (fun i => c' (e i)) (fun t ht => by
      rw [hnz, Finset.mem_image] at ht
      obtain ⟨j, -, rfl⟩ := ht
      have := congrFun hc' j
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [E', Equiv.symm_apply_apply, eval_map]
      ring)
    funext i
    simpa using congrFun hzero (e.symm i)

end CirclePlan.Curve
