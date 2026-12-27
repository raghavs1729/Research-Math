import P.QE.MonoBlocks

/-!
# QE/MonoBlocks2 — the pattern dichotomy and **`phase_transfer`**

See `QE/MonoBlocks.lean` for the statement and the plan.
-/

open Polynomial Matrix

noncomputable section

namespace Circle.QE

open CirclePlan.Curve
open scoped Classical

variable {τ : Type} {d : ℕ}

/-- `ℂ(ξ)` -/
abbrev KK (τ : Type) := FractionRing (MvPolynomial τ ℂ)

/-- the product of the phases, over `ℂ(ξ)` -/
def pK (P₀ : Fin d → (MvPolynomial τ ℂ)[X]) : (KK τ)[X] := (∏ j, P₀ j).map (algebraMap _ (KK τ))

/-- **the Galois group contains the product of the symmetric groups of the phases**: any injective tuple of roots
can be moved to any other injective tuple of roots with the same phases -/
def BlockGalois (P₀ : Fin d → (MvPolynomial τ ℂ)[X]) : Prop :=
  ∀ (n : ℕ) (u v : Fin n → (pK P₀).SplittingField), Function.Injective u → Function.Injective v →
    (∀ k, ∃ j, aeval (u k) ((P₀ j).map (algebraMap _ (KK τ))) = 0 ∧
      aeval (v k) ((P₀ j).map (algebraMap _ (KK τ))) = 0) →
    ∃ σ : (pK P₀).SplittingField ≃ₐ[KK τ] (pK P₀).SplittingField, ∀ k, σ (u k) = v k

theorem generically_forall_fintype {σ ι : Type*} [Fintype ι] {P : ι → (σ → ℂ) → Prop}
    (h : ∀ i, Circle.Generically (σ := σ) (K := ℂ) (P i)) :
    Circle.Generically (σ := σ) (K := ℂ) fun ξ => ∀ i, P i ξ := by
  choose p hp hP using h
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.2 fun i _ => hp i, fun ξ hξ i => hP i ξ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hξ
  exact hξ i (Finset.mem_univ i)

/-- the generic enumeration of the roots of a polynomial separable over `ℂ(ξ)` -/
theorem generic_enum (p₀ : (MvPolynomial τ ℂ)[X])
    (hsep : (p₀.map (algebraMap _ (KK τ))).Separable) :
    Circle.Generically (σ := τ) (K := ℂ) fun ξ => MvPolynomial.eval ξ p₀.leadingCoeff ≠ 0 ∧
      ∃ z : Fin p₀.natDegree → ℂ, Function.Injective z ∧
        Finset.univ.val.map z = (p₀.map (MvPolynomial.eval ξ)).roots := by
  have hp₀ : p₀ ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hsep; exact not_separable_zero hsep
  obtain ⟨a, b, r, hr, hab⟩ := exists_sep_cert p₀ hsep
  refine ⟨p₀.leadingCoeff * r, mul_ne_zero (leadingCoeff_ne_zero.mpr hp₀) hr, fun ξ hξ => ?_⟩
  rw [map_mul] at hξ
  have hlc := left_ne_zero_of_mul hξ
  refine ⟨hlc, ?_⟩
  obtain ⟨z, hz, hzr⟩ := exists_enum' _ (separable_map_of_cert _ hab (right_ne_zero_of_mul hξ))
    (IsAlgClosed.splits _) _ (natDegree_map_of_leadingCoeff_ne_zero _ hlc)
  exact ⟨z, hz, hzr⟩

section Pattern

variable (P₀ : Fin d → (MvPolynomial τ ℂ)[X]) {ι : Type} [Fintype ι] (E : ι → (MvPolynomial τ ℂ)[X])

/-- the weight of a tuple of roots for a pattern of phases -/
def wPoly {N n : ℕ} (ph : Fin n → Fin d) (g : Fin n ↪ Fin N) : MvPolynomial (Fin N) (MvPolynomial τ ℂ) :=
  ∏ k, ∏ i ∈ Finset.univ.erase (ph k), aeval (MvPolynomial.X (g k) : MvPolynomial (Fin N) _) (P₀ i)

/-- an `n`-minor of the rows at a tuple of roots -/
def dPoly {N n : ℕ} (g : Fin n ↪ Fin N) (c : Fin n → ι) : MvPolynomial (Fin N) (MvPolynomial τ ℂ) :=
  (Matrix.of fun k l => aeval (MvPolynomial.X (g k) : MvPolynomial (Fin N) _) (E (c l))).det

/-- the minors combined with weights `u₀^{code c}` -/
def hPoly {N n : ℕ} (u0 : ℂ) (g : Fin n ↪ Fin N) : MvPolynomial (Fin N) (MvPolynomial τ ℂ) :=
  ∑ c : Fin n → ι, MvPolynomial.C (algebraMap ℂ (MvPolynomial τ ℂ) (u0 ^ (Fintype.equivFin _ c : ℕ))) *
    dPoly E g c

variable {P₀ E}

theorem eval₂_wPoly {F : Type*} [Field F] {N n : ℕ} (φ : MvPolynomial τ ℂ →+* F) (w : Fin N → F)
    (ph : Fin n → Fin d) (g : Fin n ↪ Fin N) :
    MvPolynomial.eval₂ φ w (wPoly P₀ ph g) =
      ∏ k, ∏ i ∈ Finset.univ.erase (ph k), ((P₀ i).map φ).eval (w (g k)) := by
  simp only [wPoly, ← MvPolynomial.coe_eval₂Hom, map_prod]
  simp only [MvPolynomial.coe_eval₂Hom, eval₂_aeval_X, eval_map]

theorem eval₂_dPoly {F : Type*} [Field F] {N n : ℕ} (φ : MvPolynomial τ ℂ →+* F) (w : Fin N → F)
    (g : Fin n ↪ Fin N) (c : Fin n → ι) :
    MvPolynomial.eval₂ φ w (dPoly E g c) =
      (Matrix.of fun k l => ((E (c l)).map φ).eval (w (g k))).det := by
  rw [dPoly, ← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
  congr 1
  ext k l
  simp [eval₂_aeval_X, eval_map]

theorem eval₂_hPoly {F : Type*} [Field F] {N n : ℕ} (φ : MvPolynomial τ ℂ →+* F) (w : Fin N → F)
    (u0 : ℂ) (g : Fin n ↪ Fin N) :
    MvPolynomial.eval₂ φ w (hPoly E u0 g) =
      ∑ c : Fin n → ι, (φ.comp (algebraMap ℂ (MvPolynomial τ ℂ)) u0) ^ (Fintype.equivFin _ c : ℕ) *
        (Matrix.of fun k l => ((E (c l)).map φ).eval (w (g k))).det := by
  simp only [hPoly, ← MvPolynomial.coe_eval₂Hom, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, eval₂_dPoly]
  simp

theorem rename_wPoly {N n : ℕ} (π : Equiv.Perm (Fin N)) (ph : Fin n → Fin d) (g : Fin n ↪ Fin N) :
    MvPolynomial.rename π (wPoly P₀ ph g) = wPoly P₀ ph (embPerm π g) := by
  simp only [wPoly, map_prod, rename_aeval_X, embPerm_apply]
  rfl

theorem rename_dPoly {N n : ℕ} (π : Equiv.Perm (Fin N)) (g : Fin n ↪ Fin N) (c : Fin n → ι) :
    MvPolynomial.rename π (dPoly E g c) = dPoly E (embPerm π g) c := by
  rw [dPoly, dPoly, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext k l
  simp [rename_aeval_X, embPerm_apply]

theorem rename_hPoly {N n : ℕ} (π : Equiv.Perm (Fin N)) (u0 : ℂ) (g : Fin n ↪ Fin N) :
    MvPolynomial.rename π (hPoly E u0 g) = hPoly E u0 (embPerm π g) := by
  simp only [hPoly, map_sum, map_mul, MvPolynomial.rename_C, rename_dPoly]

/-- roots under `φΩ` and under `aeval` -/
theorem isRoot_map_iff {L : Type*} [Field L] [Algebra (KK τ) L] (P : (MvPolynomial τ ℂ)[X]) (x : L) :
    (P.map ((algebraMap (KK τ) L).comp (algebraMap _ (KK τ)))).IsRoot x ↔
      aeval x (P.map (algebraMap _ (KK τ))) = 0 := by
  rw [IsRoot, eval_map, aeval_def, eval₂_map]

/-- the weight is nonzero exactly at tuples with the pattern -/
theorem wPoly_ne_zero_iff {F : Type*} [Field F] (φ : MvPolynomial τ ℂ →+* F)
    (hlc : φ (∏ j, P₀ j).leadingCoeff ≠ 0) (w : Fin (∏ j, P₀ j).natDegree → F) (hw : Function.Injective w)
    (hwr : Finset.univ.val.map w = ((∏ j, P₀ j).map φ).roots) {n : ℕ} (ph : Fin n → Fin d)
    (g : Fin n ↪ Fin (∏ j, P₀ j).natDegree) :
    MvPolynomial.eval₂ φ w (wPoly P₀ ph g) ≠ 0 ↔ ∀ k, ((P₀ (ph k)).map φ).IsRoot (w (g k)) := by
  rw [eval₂_wPoly, Finset.prod_ne_zero_iff]
  constructor
  · intro h k
    obtain ⟨j, hj⟩ := enum_mem_phase P₀ φ hlc w hwr (g k)
    by_cases hjk : j = ph k
    · rwa [← hjk]
    · exfalso
      have := Finset.prod_ne_zero_iff.1 (h k (Finset.mem_univ _)) j (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ _⟩)
      exact this hj
  · intro h k _
    refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
    exact phases_disjoint P₀ φ hlc w hw hwr (Finset.mem_erase.1 hi).1.symm (h k)

/-- **the pattern dichotomy** at generic `ξ` -/
theorem pattern_dichotomy (hsep : (pK P₀).Separable) (hgal : BlockGalois P₀) (n : ℕ) (ph : Fin n → Fin d) :
    Circle.Generically (σ := τ) (K := ℂ) fun ξ =>
      MvPolynomial.eval ξ (∏ j, P₀ j).leadingCoeff ≠ 0 → ∀ z : Fin (∏ j, P₀ j).natDegree → ℂ,
        Function.Injective z → Finset.univ.val.map z = ((∏ j, P₀ j).map (MvPolynomial.eval ξ)).roots →
        (∀ g : Fin n ↪ Fin (∏ j, P₀ j).natDegree,
            (∀ k, ((P₀ (ph k)).map (MvPolynomial.eval ξ)).IsRoot (z (g k))) →
            ∃ c : Fin n → ι, (Matrix.of fun k l => ((E (c l)).map (MvPolynomial.eval ξ)).eval (z (g k))).det ≠ 0) ∨
        (∀ g : Fin n ↪ Fin (∏ j, P₀ j).natDegree,
            (∀ k, ((P₀ (ph k)).map (MvPolynomial.eval ξ)).IsRoot (z (g k))) →
            ∀ c : Fin n → ι, (Matrix.of fun k l => ((E (c l)).map (MvPolynomial.eval ξ)).eval (z (g k))).det = 0) := by
  set p₀ := ∏ j, P₀ j with hp₀def
  set N := p₀.natDegree
  set K := KK τ
  set L := (pK P₀).SplittingField
  set φΩ : MvPolynomial τ ℂ →+* L := (algebraMap K L).comp (algebraMap _ K) with hφΩdef
  have hφΩ : Function.Injective φΩ :=
    (algebraMap K L).injective.comp (IsFractionRing.injective _ K)
  have hp₀ : p₀ ≠ 0 := fun h => by
    have : pK P₀ = 0 := by
      show p₀.map (algebraMap _ (KK τ)) = 0
      rw [h, Polynomial.map_zero]
    rw [this] at hsep; exact not_separable_zero hsep
  have hmap : p₀.map φΩ = (pK P₀).map (algebraMap K L) := by
    show p₀.map φΩ = (p₀.map (algebraMap _ K)).map (algebraMap K L)
    rw [Polynomial.map_map]
  have hpN : ((pK P₀).map (algebraMap K L)).natDegree = N := by
    rw [← hmap]; exact natDegree_map_eq_of_injective hφΩ _
  obtain ⟨y, hy, hyr⟩ := exists_enum' _ hsep.map (SplittingField.splits (pK P₀)) _ hpN
  have hyr' : Finset.univ.val.map y = (p₀.map φΩ).roots := by rw [hmap]; exact hyr
  have hlcΩ : φΩ p₀.leadingCoeff ≠ 0 := (map_ne_zero_iff φΩ hφΩ).mpr (leadingCoeff_ne_zero.mpr hp₀)
  -- the Galois conjugation of minors
  have hconj : ∀ g g' : Fin n ↪ Fin N, (∀ k, ((P₀ (ph k)).map φΩ).IsRoot (y (g k))) →
      (∀ k, ((P₀ (ph k)).map φΩ).IsRoot (y (g' k))) → ∀ c : Fin n → ι,
      MvPolynomial.eval₂ φΩ y (dPoly E g c) = 0 → MvPolynomial.eval₂ φΩ y (dPoly E g' c) = 0 := by
    intro g g' hg hg' c h0
    obtain ⟨σ, hσ⟩ := hgal n (y ∘ g) (y ∘ g') (hy.comp g.injective) (hy.comp g'.injective)
      (fun k => ⟨ph k, (isRoot_map_iff _ _).1 (hg k), (isRoot_map_iff _ _).1 (hg' k)⟩)
    have hcomm : (σ : L →+* L).comp φΩ = φΩ := RingHom.ext fun a => σ.commutes _
    rw [eval₂_dPoly] at h0 ⊢
    have h1 : (σ : L →+* L) (Matrix.of fun k l => ((E (c l)).map φΩ).eval (y (g k))).det =
        (Matrix.of fun k l => ((E (c l)).map φΩ).eval (y (g' k))).det := by
      rw [RingHom.map_det]
      congr 1
      ext k l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_map]
      rw [Polynomial.hom_eval₂, hcomm]
      congr 1
      exact hσ k
    rw [← h1, h0, map_zero]
  by_cases hall : ∀ g : Fin n ↪ Fin N, (∀ k, ((P₀ (ph k)).map φΩ).IsRoot (y (g k))) →
      ∃ c : Fin n → ι, MvPolynomial.eval₂ φΩ y (dPoly E g c) ≠ 0
  · -- case A: every tuple with the pattern has independent rows
    set ι₀ : ℂ →+* L := φΩ.comp (algebraMap ℂ (MvPolynomial τ ℂ))
    have hι₀ : Function.Injective ι₀ := ι₀.injective
    set Gs := Finset.univ.filter fun g : Fin n ↪ Fin N => ∀ k, ((P₀ (ph k)).map φΩ).IsRoot (y (g k))
    set Pg : (Fin n ↪ Fin N) → L[X] := fun g => ∑ c : Fin n → ι,
      C (MvPolynomial.eval₂ φΩ y (dPoly E g c)) * X ^ (Fintype.equivFin _ c : ℕ)
    have hPg : ∀ g ∈ Gs, Pg g ≠ 0 := by
      intro g hg
      obtain ⟨c₀, hc₀⟩ := hall g (Finset.mem_filter.1 hg).2
      intro h0
      have := congrArg (fun p : L[X] => p.coeff (Fintype.equivFin _ c₀ : ℕ)) h0
      simp only [Pg, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single c₀ (fun c _ hc => by
        rw [if_neg]; intro h; exact hc ((Fintype.equivFin _).injective (Fin.ext h).symm))
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at this
      exact hc₀ this
    set Pall := ∏ g ∈ Gs, Pg g
    have hPall : Pall ≠ 0 := Finset.prod_ne_zero_iff.2 hPg
    obtain ⟨u0, hu0⟩ := Infinite.exists_notMem_finset (Pall.roots.toFinset.preimage ι₀ hι₀.injOn)
    have hu0' : Pall.eval (ι₀ u0) ≠ 0 := by
      intro h0
      apply hu0
      rw [Finset.mem_preimage, Multiset.mem_toFinset, mem_roots hPall]
      exact h0
    have hh : ∀ g ∈ Gs, MvPolynomial.eval₂ φΩ y (hPoly E u0 g) ≠ 0 := by
      intro g hg
      have h1 : MvPolynomial.eval₂ φΩ y (hPoly E u0 g) = (Pg g).eval (ι₀ u0) := by
        rw [eval₂_hPoly]
        simp only [Pg, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval₂_dPoly]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      rw [h1]
      intro h0
      apply hu0'
      rw [eval_prod]
      exact Finset.prod_eq_zero hg h0
    obtain ⟨g₁, hg₁, hc₁⟩ := count_spec p₀ φΩ hφΩ hlcΩ y hyr'
      (fun g : Fin n ↪ Fin N => wPoly P₀ ph g * hPoly E u0 g) (fun π => embPerm π)
      (fun π g => by rw [map_mul, rename_wPoly, rename_hPoly])
    obtain ⟨g₂, hg₂, hc₂⟩ := count_spec p₀ φΩ hφΩ hlcΩ y hyr'
      (fun g : Fin n ↪ Fin N => wPoly P₀ ph g) (fun π => embPerm π)
      (fun π g => by rw [rename_wPoly])
    have hgen : (Finset.univ.filter fun g : Fin n ↪ Fin N =>
        MvPolynomial.eval₂ φΩ y (wPoly P₀ ph g * hPoly E u0 g) = 0) =
        Finset.univ.filter fun g : Fin n ↪ Fin N => MvPolynomial.eval₂ φΩ y (wPoly P₀ ph g) = 0 := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MvPolynomial.eval₂_mul, mul_eq_zero]
      constructor
      · rintro (h | h)
        · exact h
        · by_contra hw
          exact hh g (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (wPoly_ne_zero_iff φΩ hlcΩ y hy hyr' ph g).1 hw⟩) h
      · exact Or.inl
    refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun ξ hξ hlcξ z hz hzr => Or.inl fun g hg => ?_⟩
    rw [map_mul] at hξ
    have e1 := hc₁ ξ (left_ne_zero_of_mul hξ) hlcξ z hzr
    have e2 := hc₂ ξ (right_ne_zero_of_mul hξ) hlcξ z hzr
    rw [hgen, ← e2] at e1
    have hsub : (Finset.univ.filter fun g : Fin n ↪ Fin N =>
        MvPolynomial.eval₂ (MvPolynomial.eval ξ) z (wPoly P₀ ph g) = 0) ⊆
        Finset.univ.filter fun g : Fin n ↪ Fin N =>
          MvPolynomial.eval₂ (MvPolynomial.eval ξ) z (wPoly P₀ ph g * hPoly E u0 g) = 0 := by
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MvPolynomial.eval₂_mul] at hg ⊢
      rw [hg, zero_mul]
    have heq := Finset.eq_of_subset_of_card_le hsub e1.le
    have hw : MvPolynomial.eval₂ (MvPolynomial.eval ξ) z (wPoly P₀ ph g) ≠ 0 :=
      (wPoly_ne_zero_iff _ hlcξ z hz hzr ph g).2 hg
    have hnot : g ∉ Finset.univ.filter fun g : Fin n ↪ Fin N =>
        MvPolynomial.eval₂ (MvPolynomial.eval ξ) z (wPoly P₀ ph g * hPoly E u0 g) = 0 := by
      rw [← heq]; simpa using hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MvPolynomial.eval₂_mul, mul_eq_zero,
      not_or] at hnot
    by_contra hc
    push Not at hc
    apply hnot.2
    rw [eval₂_hPoly]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hc c, mul_zero]
  · -- case B: no tuple with the pattern has independent rows
    push Not at hall
    obtain ⟨g₀, hg₀, hd₀⟩ := hall
    have hzero : ∀ g : Fin n ↪ Fin N, ∀ c : Fin n → ι,
        MvPolynomial.eval₂ φΩ y (wPoly P₀ ph g * dPoly E g c) = 0 := by
      intro g c
      rw [MvPolynomial.eval₂_mul]
      by_cases hw : MvPolynomial.eval₂ φΩ y (wPoly P₀ ph g) = 0
      · rw [hw, zero_mul]
      · rw [hconj g₀ g hg₀ ((wPoly_ne_zero_iff φΩ hlcΩ y hy hyr' ph g).1 hw) c (hd₀ c), mul_zero]
    obtain ⟨g₃, hg₃, hc₃⟩ := count_spec p₀ φΩ hφΩ hlcΩ y hyr'
      (fun gc : (Fin n ↪ Fin N) × (Fin n → ι) => wPoly P₀ ph gc.1 * dPoly E gc.1 gc.2)
      (fun π => Equiv.prodCongr (embPerm π) (Equiv.refl _))
      (fun π gc => by rw [map_mul, rename_wPoly, rename_dPoly]; rfl)
    refine ⟨g₃, hg₃, fun ξ hξ hlcξ z hz hzr => Or.inr fun g hg c => ?_⟩
    have e3 := hc₃ ξ hξ hlcξ z hzr
    have hall' : (Finset.univ.filter fun gc : (Fin n ↪ Fin N) × (Fin n → ι) =>
        MvPolynomial.eval₂ φΩ y (wPoly P₀ ph gc.1 * dPoly E gc.1 gc.2) = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun gc _ => hzero gc.1 gc.2
    rw [hall'] at e3
    have hmem : (g, c) ∈ Finset.univ.filter fun gc : (Fin n ↪ Fin N) × (Fin n → ι) =>
        MvPolynomial.eval₂ (MvPolynomial.eval ξ) z (wPoly P₀ ph gc.1 * dPoly E gc.1 gc.2) = 0 := by
      rw [Finset.eq_univ_of_card _ e3]; exact Finset.mem_univ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MvPolynomial.eval₂_mul] at hmem
    have hw : MvPolynomial.eval₂ (MvPolynomial.eval ξ) z (wPoly P₀ ph g) ≠ 0 :=
      (wPoly_ne_zero_iff _ hlcξ z hz hzr ph g).2 hg
    rw [← eval₂_dPoly]
    exact (mul_eq_zero.1 hmem).resolve_left hw

end Pattern

end Circle.QE
