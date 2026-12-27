import P.S5.MonoS1
import P.S5.MonoContent
import P.S5.RootsIndep

/-!
# S5/MonoS2 — (S): a symmetric Galois group of `𝒫̃` gives `MonodromyTransfer`

`monodromyTransfer_of_galoisSymmetric`. Notation: `N = deg 𝒫̃`, `θ : Fin N → L` the roots of `𝒫̃` in its
splitting field over `ℂ(ξ)`, `ρ` the roots of the specialization at `ξ`, `δ_s(y) = det(E_i(y_{s j}))`.
1. Some `δ_{s₀}(θ) ≠ 0`: else `∏_s (X − δ_s(θ))` is a power of `X`; its coefficients are symmetric in `θ`,
   so (`sym_transfer`) they are polynomials in `ξ` over powers of the leading coefficient, and vanish at
   every good `ξ`; then all `δ_s(ρ) = 0`, against the no-relation hypothesis at all roots.
2. All `δ_s(θ) ≠ 0`: the Galois group moves `s₀` to `s`.
3. So `∏_s δ_s(θ) ≠ 0`, and by `sym_transfer` `∏_s δ_s(ρ) ≠ 0` at generic `ξ`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

/-- enumeration of the roots of a split separable polynomial -/
theorem exists_enum_roots {F : Type*} [Field F] (p : F[X]) (hsep : p.Separable) {N : ℕ}
    (hN : Multiset.card p.roots = N) :
    ∃ ρ : Fin N → F, Function.Injective ρ ∧ Multiset.map ρ Finset.univ.val = p.roots := by
  obtain ⟨l, hl⟩ := Quot.exists_rep p.roots
  have hl' : p.roots = (l : Multiset F) := hl.symm
  rw [hl', Multiset.coe_card] at hN
  subst hN
  have hnd := nodup_roots hsep
  rw [hl', Multiset.coe_nodup] at hnd
  refine ⟨l.get, List.nodup_iff_injective_get.mp hnd, ?_⟩
  rw [hl', Fin.univ_val_map, List.ofFn_get]

variable {m₁ m₂ m₃ : ℕ}

/-- the good specializations of `𝒫̃`: its `N` simple nonzero roots are the nonzero roots of `f(T^Q, X_ξ)` -/
theorem spec_roots (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P)
    (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) (h0 : MvPolynomial.eval ξ (P.coeff 0) ≠ 0)
    (hlc : MvPolynomial.eval ξ P.leadingCoeff ≠ 0)
    (hres : MvPolynomial.eval ξ (resultant P (derivative P)) ≠ 0) :
    ∃ ρ : Fin P.natDegree → ℂ, Function.Injective ρ ∧
      Multiset.map ρ Finset.univ.val = (P.map (MvPolynomial.eval ξ)).roots ∧
      nzRoots (rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))) = Finset.univ.image ρ := by
  classical
  set e : Rξ m₁ m₂ m₃ →+* ℂ := MvPolynomial.eval ξ
  set Pt := P.map e with hPtdef
  have hspec : rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u))) = X ^ L * Pt := by
    rw [← genSpec_genRoot, hP, map_mul, map_pow, genSpec_apply, genSpec_apply, Polynomial.map_X]
  have hdegPt : Pt.natDegree = P.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hlc
  have hPt0 : Pt.coeff 0 ≠ 0 := by rw [coeff_map]; exact h0
  have hPtne : Pt ≠ 0 := fun h => hPt0 (by rw [h, coeff_zero])
  have hd1 : (derivative P).natDegree = (derivative Pt).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hdegPt]
  have hresPt : resultant Pt (derivative Pt) = e (resultant P (derivative P)) := by
    have h1 := resultant_map_map P (derivative P) P.natDegree (derivative P).natDegree e
    rw [← derivative_map] at h1
    calc resultant Pt (derivative Pt)
        = resultant Pt (derivative Pt) P.natDegree (derivative P).natDegree := by
          rw [hdegPt, ← hd1]
      _ = _ := h1
  have hsep : Pt.Separable := by
    rw [separable_def]
    by_contra hc
    have : resultant Pt (derivative Pt) = 0 := resultant_eq_zero_iff.mpr ⟨Or.inl hPtne, hc⟩
    rw [hresPt] at this
    exact hres this
  obtain ⟨ρ, hρi, hρ⟩ := exists_enum_roots Pt hsep (N := P.natDegree)
    (by rw [IsAlgClosed.card_roots_eq_natDegree, hdegPt])
  refine ⟨ρ, hρi, hρ, ?_⟩
  rw [hspec, nzRoots_X_pow_mul L Pt hPt0, ← hρ]
  rfl

/-- separability over `ℂ(ξ)` from the resultant -/
theorem redK_separable (P : (Rξ m₁ m₂ m₃)[X]) (hP0 : P.coeff 0 ≠ 0)
    (hsep : resultant P (derivative P) ≠ 0) : (redK P).Separable := by
  set φ := algebraMap (Rξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃)
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hne : redK P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr fun h => hP0 (by rw [h, coeff_zero])
  rw [separable_def]
  by_contra hc
  have h0 : resultant (redK P) (derivative (redK P)) = 0 := resultant_eq_zero_iff.mpr ⟨Or.inl hne, hc⟩
  have h1 := resultant_map_map P (derivative P) P.natDegree (derivative P).natDegree φ
  rw [← natDegree_map_eq_of_injective hinj P,
    ← natDegree_map_eq_of_injective hinj (derivative P), ← derivative_map] at h1
  have h2 : φ (resultant P (derivative P)) = 0 := by
    rw [← natDegree_map_eq_of_injective hinj P,
      ← natDegree_map_eq_of_injective hinj (derivative P), ← derivative_map] at *
    exact h1.symm.trans h0
  exact hsep ((map_eq_zero_iff _ hinj).mp h2)

/-- the splitting field of `𝒫̃` over `ℂ(ξ)` -/
abbrev Lξ (P : (Rξ m₁ m₂ m₃)[X]) := (redK P).SplittingField

/-- `ℂ[ξ] → L` -/
def psiL (P : (Rξ m₁ m₂ m₃)[X]) : Rξ m₁ m₂ m₃ →+* Lξ P :=
  (algebraMap (Kξ m₁ m₂ m₃) (Lξ P)).comp (algebraMap (Rξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃))

theorem psiL_injective (P : (Rξ m₁ m₂ m₃)[X]) : Function.Injective (psiL P) := by
  intro x y h
  simp only [psiL, RingHom.comp_apply] at h
  exact IsFractionRing.injective (Rξ m₁ m₂ m₃) (Kξ m₁ m₂ m₃) (RingHom.injective _ h)

/-- the generic roots, enumerated -/
theorem exists_theta (P : (Rξ m₁ m₂ m₃)[X]) (hs : (redK P).Separable) :
    ∃ θ : Fin P.natDegree → Lξ P, Function.Injective θ ∧
      Multiset.map θ Finset.univ.val = (P.map (psiL P)).roots ∧
      ∀ i, θ i ∈ (redK P).rootSet (Lξ P) := by
  classical
  have hmap : P.map (psiL P) = (redK P).map (algebraMap (Kξ m₁ m₂ m₃) (Lξ P)) := by
    rw [Polynomial.map_map]; rfl
  have hdeg : ((redK P).map (algebraMap (Kξ m₁ m₂ m₃) (Lξ P))).natDegree = P.natDegree := by
    rw [natDegree_map, natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
  have hsp := SplittingField.splits (redK P)
  obtain ⟨θ, hθi, hθ⟩ := exists_enum_roots ((redK P).map (algebraMap (Kξ m₁ m₂ m₃) (Lξ P)))
    hs.map (N := P.natDegree) (by rw [← hsp.natDegree_eq_card_roots, hdeg])
  refine ⟨θ, hθi, by rw [hθ, hmap], fun i => ?_⟩
  rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots, ← hθ]
  exact Multiset.mem_map_of_mem θ (Finset.mem_univ i)

/-- (G) in terms of the enumerated roots -/
theorem exists_aut (P : (Rξ m₁ m₂ m₃)[X]) (hG : GaloisSymmetric P)
    (θ : Fin P.natDegree → Lξ P) (hθi : Function.Injective θ)
    (hθ : Multiset.map θ Finset.univ.val = (P.map (psiL P)).roots)
    (hθr : ∀ i, θ i ∈ (redK P).rootSet (Lξ P)) (π : Equiv.Perm (Fin P.natDegree)) :
    ∃ σ : Lξ P ≃ₐ[Kξ m₁ m₂ m₃] Lξ P, ∀ i, σ (θ i) = θ (π i) := by
  classical
  have hmap : P.map (psiL P) = (redK P).map (algebraMap (Kξ m₁ m₂ m₃) (Lξ P)) := by
    rw [Polynomial.map_map]; rfl
  have hbij : Function.Bijective (fun i => (⟨θ i, hθr i⟩ : (redK P).rootSet (Lξ P))) := by
    refine ⟨fun i j h => hθi (congrArg Subtype.val h), fun ⟨x, hx⟩ => ?_⟩
    have hx0 := hx
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots, ← hmap, ← hθ, Multiset.mem_map] at hx
    obtain ⟨i, -, hi⟩ := hx
    exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective _ hbij
  obtain ⟨g, hg⟩ := hG ((e.symm.trans π).trans e)
  obtain ⟨σ, hσ⟩ := Gal.restrict_surjective (redK P) (Lξ P) g
  refine ⟨σ, fun i => ?_⟩
  have h1 := Gal.galActionHom_restrict (redK P) (Lξ P) σ (e i)
  rw [hσ, hg] at h1
  have h2 : ((e i : (redK P).rootSet (Lξ P)) : Lξ P) = θ i := rfl
  rw [h2] at h1
  rw [← h1]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- a permutation carrying one injection to another -/
theorem exists_perm_trans {ι : Type*} [Fintype ι] {N : ℕ} (s t : ι ↪ Fin N) :
    ∃ π : Equiv.Perm (Fin N), ∀ j, π (s j) = t j := by
  classical
  let e : Set.range s ≃ Set.range t :=
    (Equiv.ofInjective s s.injective).symm.trans (Equiv.ofInjective t t.injective)
  refine ⟨e.extendSubtype, fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (s j) ⟨j, rfl⟩]
  simp only [e, Equiv.trans_apply]
  have : (Equiv.ofInjective s s.injective).symm ⟨s j, ⟨j, rfl⟩⟩ = j := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [this]
  rfl

/-- **(S)** a symmetric Galois group of `𝒫̃` gives `MonodromyTransfer` -/
theorem monodromyTransfer_of_galoisSymmetric (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0)
    (hsep : resultant P (derivative P) ≠ 0) (hG : GaloisSymmetric P) :
    MonodromyTransfer Q f lo hi := by
  classical
  intro ι _ E hall
  have hlc0 : P.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr fun h => hP0 (by rw [h, coeff_zero])
  have hGood : Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) (fun ξ =>
      MvPolynomial.eval ξ (P.coeff 0) ≠ 0 ∧ MvPolynomial.eval ξ P.leadingCoeff ≠ 0 ∧
      MvPolynomial.eval ξ (resultant P (derivative P)) ≠ 0) :=
    ⟨P.coeff 0 * P.leadingCoeff * resultant P (derivative P),
      mul_ne_zero (mul_ne_zero hP0 hlc0) hsep, fun ξ hξ => by
        simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hξ
        exact ⟨hξ.1.1, hξ.1.2, hξ.2⟩⟩
  obtain ⟨θ, hθi, hθ, hθr⟩ := exists_theta P (redK_separable P hP0 hsep)
  have hlcL : psiL P P.leadingCoeff ≠ 0 := fun h => hlc0 ((map_eq_zero_iff _ (psiL_injective P)).mp h)
  -- step 1
  have h1 : ∃ s₀ : ι ↪ Fin P.natDegree,
      MvPolynomial.eval θ ((deltaP E s₀).map (psiL P)) ≠ 0 := by
    by_contra hno
    push Not at hno
    -- the coefficients of `∏ (X − δ_s)`
    set M := Fintype.card (ι ↪ Fin P.natDegree)
    choose g D hg using fun j : ℕ => sym_transfer ((fP (N := P.natDegree) E).coeff j)
      (fP_coeff_symm E j) P rfl
    have hgen : (fP (N := P.natDegree) E).map
        ((MvPolynomial.eval θ).comp (MvPolynomial.map (psiL P))) = X ^ M := by
      rw [eval_fP]
      simp only [hno, C_0, sub_zero, Finset.prod_const, Finset.card_univ]
      rfl
    have hg0 : ∀ j, j ≠ M → g j = 0 := by
      intro j hj
      have h := hg j (Lξ P) (psiL P) θ hlcL hθ
      have h' : MvPolynomial.eval θ (((fP (N := P.natDegree) E).coeff j).map (psiL P)) = 0 := by
        have := congrArg (fun p => p.coeff j) hgen
        simp only [coeff_map, RingHom.comp_apply, coeff_X_pow, ite_eq_right hj] at this
        exact this
      rw [h', zero_mul] at h
      exact (map_eq_zero_iff _ (psiL_injective P)).mp h.symm
    obtain ⟨p, hp, hpx⟩ := hall.and hGood
    obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ p ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hp (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
    obtain ⟨hrel, hc0, hlc, hr⟩ := hpx ξ hξ
    obtain ⟨ρ, hρi, hρ, hnz⟩ := spec_roots Q lo hi f L P hP ξ hc0 hlc hr
    have hprod : ∏ s : ι ↪ Fin P.natDegree,
        (X - C (MvPolynomial.eval ρ ((deltaP E s).map (MvPolynomial.eval ξ)))) = X ^ M := by
      rw [← eval_fP]
      have hmonic : ((fP (N := P.natDegree) E).map
          ((MvPolynomial.eval ρ).comp (MvPolynomial.map (MvPolynomial.eval ξ)))).Monic ∧
          ((fP (N := P.natDegree) E).map
          ((MvPolynomial.eval ρ).comp (MvPolynomial.map (MvPolynomial.eval ξ)))).natDegree = M := by
        rw [eval_fP]
        refine ⟨monic_prod_X_sub_C _ _, ?_⟩
        rw [natDegree_prod_of_monic _ _ (fun s _ => monic_X_sub_C _)]
        simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
        rfl
      ext j
      by_cases hj : j = M
      · rw [hj, coeff_X_pow, ite_eq_left rfl]
        have := hmonic.1.coeff_natDegree
        rwa [hmonic.2] at this
      · rw [coeff_X_pow, ite_eq_right hj, coeff_map]
        have h := hg j ℂ (MvPolynomial.eval ξ) ρ hlc hρ
        rw [hg0 j hj, map_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hlc)
    have hd0 : ∀ s : ι ↪ Fin P.natDegree,
        MvPolynomial.eval ρ ((deltaP E s).map (MvPolynomial.eval ξ)) = 0 := by
      intro s
      have := congrArg (fun p => p.eval (MvPolynomial.eval ρ ((deltaP E s).map (MvPolynomial.eval ξ)))) hprod
      simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow] at this
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (sub_self _)] at this
      exact (pow_eq_zero_iff (Fintype.card_pos_iff.mpr ⟨s⟩).ne').mp this.symm
    obtain ⟨s, hs⟩ := exists_minor_of_rows_indep
      (Matrix.of fun (i : ι) (k : Fin P.natDegree) => ((E i).map (MvPolynomial.eval ξ)).eval (ρ k))
      (fun c hc => hrel c fun t ht => by
        rw [hnz, Finset.mem_image] at ht
        obtain ⟨k, -, rfl⟩ := ht
        have := congrFun hc k
        simpa [Matrix.vecMul, dotProduct, genSpec_apply] using this)
    apply hs
    have := hd0 s
    rw [eval_deltaP] at this
    exact this
  obtain ⟨s₀, hs₀⟩ := h1
  -- step 2
  have h2 : ∀ s : ι ↪ Fin P.natDegree, MvPolynomial.eval θ ((deltaP E s).map (psiL P)) ≠ 0 := by
    intro s
    obtain ⟨π, hπ⟩ := exists_perm_trans s₀ s
    obtain ⟨σ, hσ⟩ := exists_aut P hG θ hθi hθ hθr π
    have key : σ (MvPolynomial.eval θ ((deltaP E s₀).map (psiL P))) =
        MvPolynomial.eval θ ((deltaP E s).map (psiL P)) := by
      rw [eval_deltaP, eval_deltaP]
      have := RingHom.map_det (σ : Lξ P →+* Lξ P)
        (Matrix.of fun i j : ι => ((E i).map (psiL P)).eval (θ (s₀ j)))
      refine this.trans ?_
      congr 1
      refine Matrix.ext fun i j => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [← Polynomial.eval_map_apply, Polynomial.map_map]
      have e1 : ((σ : Lξ P →+* Lξ P).comp (psiL P)) = psiL P := by
        refine RingHom.ext fun r => ?_
        simp only [psiL, RingHom.comp_apply]
        exact σ.commutes _
      rw [e1]
      congr 1
      rw [← hπ j, ← hσ]
      rfl
    rw [← key]
    exact fun h => hs₀ ((map_eq_zero_iff _ σ.injective).mp h)
  -- step 3
  obtain ⟨g, D, hg⟩ := sym_transfer (piP (N := P.natDegree) E) (piP_symm E) P rfl
  have hg0 : g ≠ 0 := by
    intro h0
    have h := hg (Lξ P) (psiL P) θ hlcL hθ
    rw [h0, map_zero, eval_piP] at h
    rcases mul_eq_zero.mp h with h | h
    · obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.mp h
      exact h2 s hs
    · exact pow_ne_zero _ hlcL h
  have hGen : Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) (fun ξ => MvPolynomial.eval ξ g ≠ 0) :=
    ⟨g, hg0, fun ξ hξ => hξ⟩
  refine (hGen.and hGood).mono fun ξ hξ => ?_
  obtain ⟨hgξ, hc0, hlc, hr⟩ := hξ
  obtain ⟨ρ, hρi, hρ, hnz⟩ := spec_roots Q lo hi f L P hP ξ hc0 hlc hr
  intro R hR hRc c hc
  have h := hg ℂ (MvPolynomial.eval ξ) ρ hlc hρ
  have hpi : MvPolynomial.eval ρ ((piP (N := P.natDegree) E).map (MvPolynomial.eval ξ)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact hgξ h.symm
  rw [eval_piP] at hpi
  -- the enumeration of `R`
  let eR : ι ≃ R := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hRc])
  have hpre : ∀ j : ι, ∃ k, ρ k = (eR j : ℂ) := fun j => by
    have := hR (eR j).2
    rw [hnz, Finset.mem_image] at this
    obtain ⟨k, -, hk⟩ := this
    exact ⟨k, hk⟩
  choose s hs using hpre
  have hsi : Function.Injective s := fun i j hij => by
    apply eR.injective
    apply Subtype.ext
    rw [← hs i, ← hs j, hij]
  have hds := Finset.prod_ne_zero_iff.mp hpi ⟨s, hsi⟩ (Finset.mem_univ _)
  rw [eval_deltaP] at hds
  by_contra hcne
  apply hds
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, hcne, ?_⟩
  funext j
  have := hc (eR j) (eR j).2
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Function.Embedding.coeFn_mk, Pi.zero_apply]
  rw [hs j]
  simpa [genSpec_apply] using this

end Circle.S5c
