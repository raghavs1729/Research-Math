import Mathlib

/-!
# QC/SatBasisProof — the named library fact `SatBasisHyp` (`lean/P/QC/DegKernel.lean`), proved

Statement (`Circle.QC.SatBasisHyp`, /): every subspace `W` of `K(T)^ι` (`K` a
field, `ι` finite) has a basis of Laurent-polynomial vectors `w` whose Plücker coordinates generate the unit ideal
of `K[T, T⁻¹]`.

Proof (Mathlib only):
* `K[T, T⁻¹]` is a principal ideal domain (`laurent_isPrincipalIdealRing`): it is the localization of `K[X]` away
  from `X`, and every ideal `J` of a localization is the image of its preimage.
* For a PID `R` with fraction field `F` (`satBasis_pid`): `M = W ∩ R^ι` is free (`Submodule.basisOfPid`); its
  basis `w` spans `W` over `F` (clearing denominators) and is independent over `F`. `M` is saturated, so modulo every
  maximal ideal `(π)` the vectors `w̄_j` stay independent over `R/(π)`. Hence some Plücker coordinate is nonzero
  modulo `(π)` (`exists_plk_ne_zero`, over a field). So the ideal of the Plücker coordinates lies in no maximal ideal:
  it is the unit ideal (Bezout).

`satBasis` is the body of `SatBasisHyp` with `plk` written out (`plk'` below is `Circle.QC.plk` verbatim). The bridge
in the `lean/` tree is `theorem satBasisHyp : Circle.QC.SatBasisHyp := fun K _ ι _ _ W => SatBasisProof.satBasis K ι W`.
-/

open LaurentPolynomial Polynomial

noncomputable section

namespace SatBasisProof

/-- the Plücker coordinate (`Circle.QC.plk`, verbatim) -/
def plk' {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {r : ℕ} (w : Fin r → ι → R)
    (I : {I : Finset ι // I.card = r}) : R :=
  (Matrix.of fun j k : Fin r => w j (I.1.equivFin.symm (k.cast I.2.symm))).det

theorem plk'_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {ι : Type*} [Fintype ι] {r : ℕ}
    (w : Fin r → ι → R) (I : {I : Finset ι // I.card = r}) :
    φ (plk' w I) = plk' (fun j a => φ (w j a)) I := by
  rw [plk', plk', RingHom.map_det]; rfl

/-! ### Over a field: independent vectors have a nonzero Plücker coordinate -/

theorem exists_plk_ne_zero {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (v : Fin r → ι → k) (hv : LinearIndependent k v) : ∃ I, plk' v I ≠ 0 := by
  classical
  set B : Matrix (Fin r) ι k := Matrix.of v
  obtain ⟨lam, c, hc, hspc, hlic⟩ := exists_linearIndependent' k B.col
  have : Finite lam := Finite.of_injective c hc
  have : Fintype lam := Fintype.ofFinite lam
  set C : Matrix (Fin r) lam k := B.submatrix id c
  have hCcol : C.col = B.col ∘ c := rfl
  have hcard : Fintype.card lam = r := by
    have h1 : C.transpose.rank = Fintype.card lam := by
      apply LinearIndependent.rank_matrix
      rw [Matrix.row_transpose]; exact hlic
    have h2 : B.rank = Fintype.card (Fin r) := LinearIndependent.rank_matrix (M := B) hv
    rw [Fintype.card_fin] at h2
    have h3 : C.transpose.rank = B.rank := by
      rw [Matrix.rank_transpose, ← C.finrank_span_range_col, hCcol, hspc, B.finrank_span_range_col]
    omega
  set I : Finset ι := Finset.univ.image c
  have hI : I.card = r := by
    rw [Finset.card_image_of_injective _ hc, Finset.card_univ, hcard]
  set x : Fin r → ι := fun k => (I.equivFin.symm (k.cast hI.symm) : ι)
  have hx : Function.Injective x := by
    intro a b h
    have := Subtype.ext h
    have h2 := I.equivFin.symm.injective this
    exact Fin.cast_injective _ h2
  have hmem : ∀ k, ∃ l : lam, c l = x k := by
    intro k
    have : x k ∈ I := (I.equivFin.symm (k.cast hI.symm)).2
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 this
    exact ⟨l, hl⟩
  choose g hg using hmem
  have hginj : Function.Injective g := by
    intro a b h
    apply hx
    rw [← hg a, ← hg b, h]
  refine ⟨⟨I, hI⟩, ?_⟩
  set A : Matrix (Fin r) (Fin r) k := Matrix.of fun j k => v j (x k)
  have hAcol : A.col = (B.col ∘ c) ∘ g := by
    funext k j
    simp only [Function.comp, hg]
    rfl
  have hli : LinearIndependent k A.col := by
    rw [hAcol]; exact hlic.comp g hginj
  have hu := (Matrix.linearIndependent_col_iff_isUnit).mp hli
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-! ### `K[T, T⁻¹]` is a principal ideal domain -/

theorem laurent_isPrincipalIdealRing (K : Type*) [Field K] : IsPrincipalIdealRing K[T;T⁻¹] := by
  constructor
  intro J
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal (J.comap (algebraMap K[X] K[T;T⁻¹]))).principal
  refine ⟨⟨algebraMap K[X] K[T;T⁻¹] p, ?_⟩⟩
  have hJ : J = Ideal.map (algebraMap K[X] K[T;T⁻¹]) (J.comap (algebraMap K[X] K[T;T⁻¹])) := by
    refine le_antisymm (fun y hy => ?_) Ideal.map_comap_le
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (X : K[X])) y
    have ha : a ∈ J.comap (algebraMap K[X] K[T;T⁻¹]) := by
      rw [Ideal.mem_comap, ← hs]; exact J.mul_mem_right _ hy
    have hy' : y = IsLocalization.mk' K[T;T⁻¹] a s := by
      rw [IsLocalization.eq_mk'_iff_mul_eq]; exact hs
    rw [hy']
    exact (IsLocalization.mk'_mem_iff).2 (Ideal.mem_map_of_mem _ ha)
  rw [hJ]
  show Ideal.map _ _ = Ideal.span _
  rw [show J.comap (algebraMap K[X] K[T;T⁻¹]) = Ideal.span {p} from hp, Ideal.map_span, Set.image_singleton]

/-! ### Saturated bases over a principal ideal domain -/

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- clearing denominators of a finite family -/
theorem clear_denoms {ι : Type*} [Fintype ι] (v : ι → F) :
    ∃ (b : R) (u : ι → R), b ≠ 0 ∧ ∀ a, algebraMap R F (u a) = algebraMap R F b * v a := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) (Finset.univ : Finset ι) v
  choose u hu using fun a => hb a (Finset.mem_univ a)
  refine ⟨b, u, nonZeroDivisors.ne_zero b.2, fun a => ?_⟩
  rw [hu a, Algebra.smul_def]

theorem satBasis_pid (ι : Type*) [Fintype ι] [DecidableEq ι] (W : Submodule F (ι → F)) :
    ∃ (r : ℕ) (w : Fin r → ι → R),
      Submodule.span F (Set.range fun j a => algebraMap R F (w j a)) = W ∧
      LinearIndependent F (fun j a => algebraMap R F (w j a)) ∧
      ∃ lam : {I : Finset ι // I.card = r} → R, ∑ I, lam I * plk' w I = 1 := by
  classical
  have hinjR : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set φ : (ι → R) →ₗ[R] (ι → F) := LinearMap.pi fun a => (Algebra.linearMap R F).comp (LinearMap.proj a)
  have hφ : ∀ u a, φ u a = algebraMap R F (u a) := fun _ _ => rfl
  have hφinj : Function.Injective φ := fun u u' h => funext fun a => hinjR (congrFun h a)
  set M : Submodule R (ι → R) := (W.restrictScalars R).comap φ
  have hmemM : ∀ u, u ∈ M ↔ φ u ∈ W := fun _ => Iff.rfl
  obtain ⟨n, bM⟩ := Submodule.basisOfPid (Pi.basisFun R ι) M
  set w : Fin n → ι → R := fun j => (bM j : ι → R)
  have hwM : ∀ j, w j ∈ M := fun j => (bM j).2
  have hliR : LinearIndependent R w := bM.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
  have hrepr : ∀ u ∈ M, ∃ c : Fin n → R, u = ∑ j, c j • w j := by
    intro u hu
    refine ⟨bM.repr ⟨u, hu⟩, ?_⟩
    have := congrArg Subtype.val (bM.sum_repr ⟨u, hu⟩)
    rw [Submodule.coe_sum] at this
    simpa [w] using this.symm
  have hφw : ∀ j, (fun a => algebraMap R F (w j a)) = φ (w j) := fun j => rfl
  have hφsmul : ∀ (e : R) (u : ι → R), φ (e • u) = algebraMap R F e • φ u := by
    intro e u; rw [map_smul, algebraMap_smul]
  refine ⟨n, w, ?_, ?_, ?_⟩
  -- the span is `W`
  · refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨j, rfl⟩; exact (hmemM _).1 (hwM j)
    obtain ⟨b, u, hb, hu⟩ := clear_denoms (R := R) v
    have hφu : φ u = algebraMap R F b • v := funext fun a => by rw [hφ, hu]; rfl
    have huM : u ∈ M := by
      rw [hmemM, hφu]; exact W.smul_mem _ hv
    obtain ⟨c, hc⟩ := hrepr u huM
    have hb' : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ hinjR).2 hb
    have hv' : v = (algebraMap R F b)⁻¹ • φ u := by
      rw [hφu, smul_smul, inv_mul_cancel₀ hb', one_smul]
    rw [hv', hc, map_sum]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
    rw [hφsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hφw j⟩)
  -- independent over `F`
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    obtain ⟨b, e, hb, he⟩ := clear_denoms (R := R) g
    have h0 : φ (∑ j, e j • w j) = 0 := by
      rw [map_sum]
      have : ∑ j, φ (e j • w j) = algebraMap R F b • ∑ j, g j • (fun a => algebraMap R F (w j a)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hφsmul, he, smul_smul, hφw]
      rw [this, hg, smul_zero]
    have h1 : ∑ j, e j • w j = 0 := hφinj (by rw [h0, map_zero])
    have h2 := (Fintype.linearIndependent_iff.1 hliR) e h1 j
    have hb' : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ hinjR).2 hb
    have := he j
    rw [h2, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hb'
  -- Bezout
  · set J : Ideal R := Ideal.span (Set.range (plk' w))
    suffices hJ : J = ⊤ by
      have h1 : (1 : R) ∈ J := hJ ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
      exact ⟨c, hc⟩
    by_contra hJ
    obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal J hJ
    let _ := Ideal.Quotient.field 𝔪
    set q := Ideal.Quotient.mk 𝔪
    obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal 𝔪).principal
    have hπ' : 𝔪 = Ideal.span {π} := hπ
    -- the reduced vectors are independent
    have hli : LinearIndependent (R ⧸ 𝔪) (fun j a => q (w j a)) := by
      rw [Fintype.linearIndependent_iff]
      intro gb hgb j
      choose g hg using fun j => Ideal.Quotient.mk_surjective (gb j)
      have hin : ∀ a, ∑ j, g j * w j a ∈ 𝔪 := by
        intro a
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
        have := congrFun hgb a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, hg]
      choose u hu using fun a => (Ideal.mem_span_singleton'.1 (hπ' ▸ hin a))
      -- `Σ g_j w_j = π u`
      have hsum : ∑ j, g j • w j = π • u := by
        funext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [← hu a, mul_comm]
      have hgm : ∀ j, g j ∈ 𝔪 := by
        by_cases hπ0 : π = 0
        · rw [hπ0, zero_smul] at hsum
          intro j
          rw [(Fintype.linearIndependent_iff.1 hliR) g hsum j]; exact 𝔪.zero_mem
        · have huM : u ∈ M := by
            have h1 : π • u ∈ M := by
              rw [← hsum]; exact Submodule.sum_mem _ fun j _ => M.smul_mem _ (hwM j)
            rw [hmemM] at h1 ⊢
            rw [hφsmul] at h1
            have hπF : algebraMap R F π ≠ 0 := (map_ne_zero_iff _ hinjR).2 hπ0
            have := W.smul_mem (algebraMap R F π)⁻¹ h1
            rwa [smul_smul, inv_mul_cancel₀ hπF, one_smul] at this
          obtain ⟨c, hc⟩ := hrepr u huM
          have h2 : ∑ j, (g j - π * c j) • w j = 0 := by
            simp only [sub_smul, Finset.sum_sub_distrib, hsum, hc, Finset.smul_sum, mul_smul, sub_self]
          intro j
          have := (Fintype.linearIndependent_iff.1 hliR) _ h2 j
          rw [sub_eq_zero] at this
          rw [this, hπ']
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)
      rw [← hg j]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hgm j)
    obtain ⟨I, hI⟩ := exists_plk_ne_zero _ hli
    apply hI
    rw [← plk'_map]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ𝔪 (Ideal.subset_span ⟨I, rfl⟩))

/-! ### The statement `SatBasisHyp` (with `plk` written out) -/

/-- **`SatBasisHyp`**, body (`Circle.QC.SatBasisHyp`, `lean/P/QC/DegKernel.lean`) -/
theorem satBasis (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (W : Submodule (FractionRing K[T;T⁻¹]) (ι → FractionRing K[T;T⁻¹])) :
    ∃ (r : ℕ) (w : Fin r → ι → K[T;T⁻¹]),
      Submodule.span (FractionRing K[T;T⁻¹])
          (Set.range fun j a => algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (w j a)) = W ∧
      LinearIndependent (FractionRing K[T;T⁻¹])
          (fun j a => algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹]) (w j a)) ∧
      ∃ lam : {I : Finset ι // I.card = r} → K[T;T⁻¹], ∑ I, lam I * plk' w I = 1 := by
  have := laurent_isPrincipalIdealRing K
  exact satBasis_pid ι W

end SatBasisProof
