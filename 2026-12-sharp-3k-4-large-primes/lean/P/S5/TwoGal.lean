import P.S5.TwoIrr

/-!
# S5/TwoGal — double transitivity of the Galois group of `𝒫̃` (`GaloisTwoTransInput`)

* `two_transitive_of_irreducible` (with `algEquiv_mem_rootSet`, `aeval_divByMonic_eq_zero`): copied unchanged
  from P/Curve/GaloisFull.lean (namespace changed): `p` irreducible and
  `p/(X − c)` irreducible over `K(c)` for every root `c` ⇒ the Galois group is doubly transitive.
* `galoisTwoTransitive_of`: the form `GaloisTwoTransitive` of MonoContent.
* `galoisTwoTransInput_of`: for a projected equation, all large primes `Q` and windows near the digit windows,
  `GaloisTwoTransInput Q lo hi f`, from the library fact **(L.tensor)** (`LTensor`, S5/TwoPrime.lean).
-/

open Polynomial Finset IntermediateField

noncomputable section

namespace Circle.S5c.GalCopy

variable {K : Type} [Field K] (p : K[X])

theorem algEquiv_mem_rootSet (σ : p.SplittingField ≃ₐ[K] p.SplittingField) {x : p.SplittingField}
    (hx : x ∈ p.rootSet p.SplittingField) : σ x ∈ p.rootSet p.SplittingField := by
  rw [mem_rootSet'] at hx ⊢
  refine ⟨hx.1, ?_⟩
  rw [show σ x = σ.toAlgHom x from rfl, aeval_algHom_apply, hx.2, map_zero]



/-- a root `x ≠ c` of `p` is a root of `p / (X − c)` over `K(c)` -/
theorem aeval_divByMonic_eq_zero {c x : p.SplittingField} (hc : c ∈ p.rootSet p.SplittingField)
    (hx : x ∈ p.rootSet p.SplittingField) (hxc : x ≠ c) :
    aeval x ((p.map (algebraMap K K⟮c⟯)) /ₘ (X - C (AdjoinSimple.gen K c))) = 0 := by
  have hc' := (mem_rootSet'.mp hc).2
  have hroot : IsRoot (p.map (algebraMap K K⟮c⟯)) (AdjoinSimple.gen K c) := by
    rw [IsRoot, eval_map, ← aeval_def]
    apply (algebraMap K⟮c⟯ p.SplittingField).injective
    rw [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hc']
  have hfac := mul_divByMonic_eq_iff_isRoot.mpr hroot
  have h := congrArg (aeval x) hfac
  rw [map_mul, aeval_map_algebraMap, (mem_rootSet'.mp hx).2, map_sub, aeval_X, aeval_C,
    AdjoinSimple.algebraMap_gen] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxc)

/-- **double transitivity** from `p` irreducible and `p/(X − c)` irreducible over `K(c)` for each root `c` -/
theorem two_transitive_of_irreducible (hirr : Irreducible p)
    (hirr2 : ∀ c ∈ p.rootSet p.SplittingField,
      Irreducible ((p.map (algebraMap K K⟮c⟯)) /ₘ (X - C (AdjoinSimple.gen K c)))) :
    ∀ u v : Fin 2 ↪ p.rootSet p.SplittingField, ∃ σ : p.SplittingField ≃ₐ[K] p.SplittingField,
      ∀ j, σ (u j) = v j := by
  intro u v
  set a := (u 0 : p.SplittingField); set b := (u 1 : p.SplittingField)
  set c := (v 0 : p.SplittingField); set d := (v 1 : p.SplittingField)
  have hab : a ≠ b := fun h => by
    have := u.injective (Subtype.ext h); exact absurd this (by decide)
  have hcd : c ≠ d := fun h => by
    have := v.injective (Subtype.ext h); exact absurd this (by decide)
  have hmin : ∀ x ∈ p.rootSet p.SplittingField, minpoly K x = p * C p.leadingCoeff⁻¹ := fun x hx =>
    (minpoly.eq_of_irreducible hirr (mem_rootSet'.mp hx).2).symm
  obtain ⟨σ₁, hσ₁⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField (F := K)).mp
    ((hmin c (v 0).2).trans (hmin a (u 0).2).symm)
  change σ₁ a = c at hσ₁
  set b' := σ₁ b
  have hb' : b' ∈ p.rootSet p.SplittingField := algEquiv_mem_rootSet p σ₁ (u 1).2
  have hb'c : b' ≠ c := fun h => hab (σ₁.injective (hσ₁.trans h.symm))
  have : Normal K⟮c⟯ p.SplittingField := Normal.tower_top_of_normal K K⟮c⟯ p.SplittingField
  have hq := hirr2 c (v 0).2
  have hminc : ∀ x ∈ p.rootSet p.SplittingField, x ≠ c →
      minpoly K⟮c⟯ x = ((p.map (algebraMap K K⟮c⟯)) /ₘ (X - C (AdjoinSimple.gen K c))) *
        C ((p.map (algebraMap K K⟮c⟯)) /ₘ (X - C (AdjoinSimple.gen K c))).leadingCoeff⁻¹ :=
    fun x hx hxc => (minpoly.eq_of_irreducible hq (aeval_divByMonic_eq_zero p (v 0).2 hx hxc)).symm
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField (F := K⟮c⟯)).mp
    ((hminc d (v 1).2 hcd.symm).trans (hminc b' hb' hb'c).symm)
  change τ b' = d at hτ
  have hτc : τ c = c := by
    have := τ.commutes (AdjoinSimple.gen K c)
    rwa [AdjoinSimple.algebraMap_gen] at this
  refine ⟨σ₁.trans (τ.restrictScalars K), fun j => ?_⟩
  fin_cases j
  · show τ (σ₁ a) = c
    rw [hσ₁, hτc]
  · show τ (σ₁ b) = d
    exact hτ


end Circle.S5c.GalCopy

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- double transitivity in the form of MonoContent -/
theorem galoisTwoTransitive_of (P : (Rξ m₁ m₂ m₃)[X])
    (h2 : ∀ u v : Fin 2 ↪ (redK P).rootSet (Lξ P), ∃ σ : Lξ P ≃ₐ[Kξ m₁ m₂ m₃] Lξ P,
      ∀ j, σ (u j) = v j) : GaloisTwoTransitive P := by
  rw [GaloisTwoTransitive, MulAction.isMultiplyPretransitive_iff]
  intro u v
  obtain ⟨σ, hσ⟩ := h2 u v
  refine ⟨⟨Gal.galActionHom (redK P) (Lξ P) (Gal.restrict (redK P) (Lξ P) σ), ⟨_, rfl⟩⟩, ?_⟩
  ext j
  rw [Function.Embedding.smul_apply, Subgroup.smul_def]
  change ((Gal.galActionHom (redK P) (Lξ P) (Gal.restrict (redK P) (Lξ P) σ)) (u j) : Lξ P) = v j
  rw [Gal.galActionHom_restrict, hσ]

theorem eval_aeval_big (v : W2 m₁ m₂ m₃ → ℂ) (g : ZX m₁ m₂ m₃ → Big m₁ m₂ m₃)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval g f) = MvPolynomial.eval (fun o => MvPolynomial.eval v (g o)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

theorem eval_rootPoly (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) (r : ℂ) :
    (rootPoly Q f Xf).eval r = MvPolynomial.eval (fun o => Option.elim o (r ^ Q) (fun a => (Xf a).eval r)) f := by
  unfold rootPoly
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

/-- a point of `F₁ = F₂ = 0` with `t₁ t₂ (t₂ − t₁) ≠ 0`: two distinct nonzero roots at a good `ξ` -/
theorem exists_eval_point (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0)
    (hsep : resultant P (derivative P) ≠ 0) (hdeg : 2 ≤ P.natDegree) :
    ∃ v : W2 m₁ m₂ m₃ → ℂ, MvPolynomial.eval v (F₁B lo Q f) = 0 ∧
      MvPolynomial.eval v (F₂B lo Q f) = 0 ∧ MvPolynomial.eval v sB ≠ 0 := by
  classical
  have hlc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h => hP0 (by rw [h, coeff_zero])
  obtain ⟨ξ, hξ⟩ : ∃ ξ, MvPolynomial.eval ξ (P.coeff 0 * P.leadingCoeff * resultant P (derivative P)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero (mul_ne_zero hP0 hlc0) hsep (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hξ
  obtain ⟨⟨h0, hlc⟩, hres⟩ := hξ
  obtain ⟨ρ, hρi, -, hnz⟩ := spec_roots Q lo hi f L P hP ξ h0 hlc hres
  set Xf := digitFamily lo hi (fun a u => ξ (a, u))
  have hmem : ∀ k, ρ k ≠ 0 ∧ (rootPoly Q f Xf).eval (ρ k) = 0 := by
    intro k
    have hk : ρ k ∈ nzRoots (rootPoly Q f Xf) := by rw [hnz]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, ((mem_roots'.mp (Multiset.mem_toFinset.mp h1)).2)⟩
  set r₁ := ρ ⟨0, by omega⟩
  set r₂ := ρ ⟨1, by omega⟩
  have h12 : r₁ ≠ r₂ := fun h => absurd (hρi h) (by simp [Fin.ext_iff])
  let v : W2 m₁ m₂ m₃ → ℂ := fun w => match w with
    | none => r₁
    | some none => r₂
    | some (some (a, u)) => if u = lo a then (Xf a).eval r₁ else if u = lo a + 1 then (Xf a).eval r₂ else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · have e1 := (hmem ⟨0, by omega⟩).2
    rw [eval_rootPoly] at e1
    rw [F₁B, eval_aeval_big]
    refine Eq.trans ?_ e1
    congr 2; funext o; cases o <;> simp [v, t₁B, ξB, r₁]
  · have e1 := (hmem ⟨1, by omega⟩).2
    rw [eval_rootPoly] at e1
    rw [F₂B, eval_aeval_big]
    refine Eq.trans ?_ e1
    congr 2; funext o; cases o <;> simp [v, t₂B, ξB, r₂]
  · simp only [sB, t₁B, t₂B, map_mul, map_sub, MvPolynomial.eval_X, v]
    exact mul_ne_zero (mul_ne_zero (hmem _).1 (hmem _).1) (sub_ne_zero.mpr h12.symm)

/-- **double transitivity** for the reduced generic polynomial of a projected equation (two digits per
window of list `i`, `Q > deg f`), from **(L.tensor)** -/
theorem galoisTwoTransitive_of_LT (hL : LTensor) (T : Trio m₁ m₂ m₃) (i : Fin 3)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hf : RootHyp T i f) (Q : ℕ) [hQ : Fact Q.Prime]
    (hQf : f.totalDegree < Q) (lo hi : Idx m₁ m₂ m₃ → ℤ) (h2d : TwoDigits i lo hi)
    (L : ℕ) (P : (Rξ m₁ m₂ m₃)[X]) (hP : genRoot Q lo hi f = X ^ L * P) (hP0 : P.coeff 0 ≠ 0) :
    GaloisTwoTransitive P := by
  classical
  obtain ⟨hOL, hLP, hirrf, hhom, -, -⟩ := id hf
  have hirr : Irreducible (substTQ Q f) := roots_count_irreducible hf hQf
  have hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a := fun c hc a ha => by
    have := h2d a (hOL c hc a ha); omega
  have hsep := resultant_reduced_ne_zero lo hi f hirr hLP.1 hhom hw L P hP hP0
  by_cases hN : P.natDegree < 2
  · refine galoisTwoTransitive_of P fun u v => ?_
    exfalso
    have hne : (u 0 : Lξ P) ≠ u 1 := fun h => by
      have := u.injective (Subtype.ext h); exact absurd this (by decide)
    have hm : ∀ j, (u j : Lξ P) ∈ ((redK P).aroots (Lξ P)).toFinset := fun j =>
      Multiset.mem_toFinset.mpr (mem_aroots'.mpr (mem_rootSet'.mp (u j).2))
    have h1 := Finset.one_lt_card.mpr ⟨_, hm 0, _, hm 1, hne⟩
    have h2 : ((redK P).aroots (Lξ P)).toFinset.card ≤ ((redK P).map (algebraMap _ (Lξ P))).natDegree :=
      (Multiset.toFinset_card_le ((redK P).aroots (Lξ P))).trans (card_roots' _)
    rw [natDegree_map, natDegree_map_eq_of_injective (IsFractionRing.injective _ _)] at h2
    omega
  push Not at hN
  have hirrP := irreducible_reduced lo hi f hirr hLP.1 hhom hw L P hP hP0 (by omega)
  have hprim : P.IsPrimitive := hirrP.isPrimitive (by omega)
  have hirrK : Irreducible (redK P) := (hprim.irreducible_iff_irreducible_map_fraction_map).mp hirrP
  have hJ := J'_prime hL Q f hOL hirr.prime L P hP h2d (exists_eval_point Q lo hi f L P hP hP0 hsep hN)
  exact galoisTwoTransitive_of P (GalCopy.two_transitive_of_irreducible (redK P) hirrK
    fun c hc => Gc_irreducible P hP0 hsep hirrP hN hJ c hc)

/-- **`GaloisTwoTransInput`** for the section 3 data, all large primes, from **(L.tensor)** -/
theorem galoisTwoTransInput_large (hL : LTensor) (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (h5 : ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B) (i : Fin 3) :
    ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      GaloisTwoTransInput Q lo hi (S3.f i) := by
  set Q₅ := ⌈∑ v, 3 / (MM.T.endOf v - MM.T.startOf v)⌉₊
  refine ⟨Q₅ + (S3.f i).totalDegree + 1, fun Q hQp hQ lo hi hW L P hP hP0 => ?_⟩
  have : Fact Q.Prime := ⟨hQp⟩
  have hne : ∃ a : Idx m₁ m₂ m₃, listOf a = i := by
    obtain ⟨hc₁, hc₂, hc₃⟩ := MM.counts
    fin_cases i
    · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
  have hf := rootHyp_of MM S3 i hne (h5 i)
  have hQ3 : ∀ v, 3 ≤ (Q : ℝ) * (MM.T.endOf v - MM.T.startOf v) := by
    intro v
    have hev := sub_pos.mpr (startOf_lt_endOf MM.T v)
    have h1' : 3 / (MM.T.endOf v - MM.T.startOf v) ≤ ∑ v, 3 / (MM.T.endOf v - MM.T.startOf v) :=
      Finset.single_le_sum (f := fun v => 3 / (MM.T.endOf v - MM.T.startOf v))
        (fun v _ => div_nonneg (by norm_num) (sub_pos.mpr (startOf_lt_endOf MM.T v)).le)
        (Finset.mem_univ v)
    have h2 := Nat.le_ceil (∑ v, 3 / (MM.T.endOf v - MM.T.startOf v))
    have h3 : (Q₅ : ℝ) ≤ Q := by exact_mod_cast (show Q₅ ≤ Q by omega)
    rw [← div_le_iff₀ hev]
    linarith
  have h2d : TwoDigits i lo hi := by
    intro a ha
    obtain ⟨h0, -, h1, h2⟩ := hW a ha
    refine ⟨h0, ?_⟩
    have := hQ3 a
    rw [abs_le] at h1 h2
    have : ((lo a : ℤ) : ℝ) + 1 ≤ ((hi a : ℤ) : ℝ) := by nlinarith
    exact_mod_cast this
  exact galoisTwoTransitive_of_LT hL MM.T i (S3.f i) hf Q (by omega) lo hi h2d L P hP hP0

end Circle.S5c
