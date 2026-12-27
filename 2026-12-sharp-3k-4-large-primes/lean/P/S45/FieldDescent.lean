import P.S45.DualPotential
import P.S45.Separate

/-!
# S45/FieldDescent — B4.12 (i): constants of the partial derivatives (mixednorm.md l.229–238)

* `algebraic_of_pd_zero` — an element of `K̄` killed by `∂/∂x_b` for all `b` outside list `i` is algebraic over
  `ℂ[z, x_i]`: the coefficients of its minimal polynomial have the same vanishing derivatives, and a rational
  function killed by `∂/∂x_b` does not involve `x_b`.
* `alpha_algebraic_of` — if all mixed derivatives `∂_u ∂_v log S` across lists vanish (the output of B4.11), the
  entries of `α_i` are algebraic over `ℂ[z, x_i]`. This is the first part of `eigenform_field`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- `ℂ[z, x_b : P b]` inside `K̄` -/
abbrev algP (P : Idx m₁ m₂ m₃ → Prop) : Subalgebra ℂ (Kbar m₁ m₂ m₃) :=
  Algebra.adjoin ℂ (insert (zBar m₁ m₂ m₃) (xBar '' {b | P b}))

/-- `ℂ[z, x_i]` inside `K̄` -/
abbrev listAlg (m₁ m₂ m₃ : ℕ) (i : Fin 3) : Subalgebra ℂ (Kbar m₁ m₂ m₃) :=
  algP (fun b : Idx m₁ m₂ m₃ => listOf b = i)

/-- polynomials in `K̄` -/
def polyK : Pwx m₁ m₂ m₃ →ₐ[ℂ] Kbar m₁ m₂ m₃ :=
  (IsScalarTower.toAlgHom ℂ (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).comp
    (IsScalarTower.toAlgHom ℂ (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃))

theorem polyK_apply (f : Pwx m₁ m₂ m₃) :
    polyK f = algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap _ _ f) := rfl

theorem polyK_injective : Function.Injective (polyK : Pwx m₁ m₂ m₃ → 𝕂) :=
  (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective.comp (IsFractionRing.injective _ _)

/-- a polynomial without the variables of the other lists lies in `ℂ[z, x_i]` -/
theorem polyK_mem {P : Idx m₁ m₂ m₃ → Prop} {f : Pwx m₁ m₂ m₃}
    (h : ∀ b : Idx m₁ m₂ m₃, ¬ P b → some b ∉ f.vars) : polyK f ∈ algP P := by
  let s : Set (ZX m₁ m₂ m₃) := {o | ∀ b, o = some b → P b}
  have h1 : f ∈ supported ℂ s := by
    rw [mem_supported]
    intro o ho b hb
    by_contra hne
    subst hb
    exact h b hne ho
  rw [supported_eq_adjoin_X] at h1
  have h2 : polyK f ∈ (Algebra.adjoin ℂ ((X : ZX m₁ m₂ m₃ → Pwx m₁ m₂ m₃) '' s)).map polyK :=
    ⟨f, h1, rfl⟩
  rw [AlgHom.map_adjoin] at h2
  refine Algebra.adjoin_mono ?_ h2
  rintro _ ⟨_, ⟨o, ho, rfl⟩, rfl⟩
  rcases o with _ | b
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨b, ho b rfl, rfl⟩

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem pd_poly (hDx : PdExt Dx) (b : Idx m₁ m₂ m₃) (f : Pwx m₁ m₂ m₃) :
    Dx b (polyK f) = polyK (pderiv (some b) f) := hDx b f

/-- `ℂ(z, x)` is stable under `∂/∂x_b` -/
theorem pd_rational (hDx : PdExt Dx) (b : Idx m₁ m₂ m₃) (r : Kzx m₁ m₂ m₃) :
    ∃ r' : Kzx m₁ m₂ m₃, Dx b (algebraMap _ 𝕂 r) = algebraMap _ 𝕂 r' := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := Pwx m₁ m₂ m₃) r
  have hg0 : polyK g ≠ 0 := fun h => nonZeroDivisors.ne_zero hg (polyK_injective (by rw [h, map_zero]))
  refine ⟨(algebraMap _ _ (pderiv (some b) f) * algebraMap _ _ g -
    algebraMap _ _ f * algebraMap _ _ (pderiv (some b) g)) / algebraMap _ _ g ^ 2, ?_⟩
  rw [map_div₀ (algebraMap (Kzx m₁ m₂ m₃) 𝕂), map_div₀ (algebraMap (Kzx m₁ m₂ m₃) 𝕂), map_sub, map_mul,
    map_mul, map_pow]
  simp only [← polyK_apply]
  have h1 : Dx b (polyK f / polyK g * polyK g) = Dx b (polyK f) := by rw [div_mul_cancel₀ _ hg0]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pd_poly hDx, pd_poly hDx] at h1
  field_simp
  field_simp at h1
  linear_combination h1

/-- a rational function killed by the `∂/∂x_b`, `¬ P b`, is algebraic over `ℂ[z, x_b : P b]` -/
theorem rational_const (hDx : PdExt Dx) {P : Idx m₁ m₂ m₃ → Prop} (r : Kzx m₁ m₂ m₃)
    (h : ∀ b, ¬ P b → Dx b (algebraMap _ 𝕂 r) = 0) :
    IsAlgebraic (algP P) (algebraMap _ 𝕂 r) := by
  set f := IsFractionRing.num (Pwx m₁ m₂ m₃) r
  set g : Pwx m₁ m₂ m₃ := (IsFractionRing.den (Pwx m₁ m₂ m₃) r : Pwx m₁ m₂ m₃)
  have hg : g ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den (Pwx m₁ m₂ m₃) r).2
  have hgK : polyK g ≠ 0 := fun h => hg (polyK_injective (by rw [h, map_zero]))
  have hrel : IsRelPrime f g := IsFractionRing.num_den_reduced (Pwx m₁ m₂ m₃) r
  have hr : algebraMap _ 𝕂 r * polyK g = polyK f := by
    have h1 : r = algebraMap _ _ f / algebraMap _ _ g := (IsFractionRing.mk'_num_den' _ r).symm
    rw [h1, map_div₀, ← polyK_apply, ← polyK_apply, div_mul_cancel₀ _ hgK]
  have hvars : ∀ (p : Pwx m₁ m₂ m₃) (b : Idx m₁ m₂ m₃), p ∣ pderiv (some b) p → some b ∉ p.vars := by
    intro p b hp hb
    obtain ⟨s, hs, hsb⟩ := (mem_vars_iff_mem_support _).1 hb
    exact not_dvd_pderiv ⟨s, hs, Finsupp.mem_support_iff.1 hsb⟩ hp
  have key : ∀ b, ¬ P b → some b ∉ g.vars ∧ some b ∉ f.vars := by
    intro b hb
    have h1 := congrArg (Dx b) hr
    rw [Derivation.leibniz, h b hb, smul_zero, add_zero, smul_eq_mul, pd_poly hDx, pd_poly hDx] at h1
    have h2 : f * pderiv (some b) g = pderiv (some b) f * g := by
      apply polyK_injective
      rw [map_mul, map_mul, ← hr, ← h1]; ring
    have h3 : g ∣ pderiv (some b) g :=
      hrel.symm.dvd_of_dvd_mul_left (h2 ▸ dvd_mul_left _ _)
    have h4 := hvars g b h3
    refine ⟨h4, hvars f b ?_⟩
    rw [pderiv_eq_zero_of_notMem_vars h4, mul_zero] at h2
    rw [(mul_eq_zero.1 h2.symm).resolve_right hg]
    exact dvd_zero _
  have hf := polyK_mem fun b hb => (key b hb).2
  have hg' := polyK_mem fun b hb => (key b hb).1
  refine ⟨Polynomial.C ⟨_, hg'⟩ * Polynomial.X - Polynomial.C ⟨_, hf⟩, fun h0 => ?_, ?_⟩
  · have h1 := congrArg (fun q : Polynomial (algP P) => q.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at h1
    exact hgK (congrArg Subtype.val h1)
  · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
    show polyK g * _ - polyK f = 0
    rw [← hr]; ring

/-- an element of `K̄` killed by the `∂/∂x_b`, `¬ P b`, is algebraic over `ℂ[z, x_b : P b]` -/
theorem algebraic_of_pd_zero' (hDx : PdExt Dx) {P : Idx m₁ m₂ m₃ → Prop} (c : 𝕂)
    (h : ∀ b, ¬ P b → Dx b c = 0) : IsAlgebraic (algP P) c := by
  classical
  have hint : IsIntegral (Kzx m₁ m₂ m₃) c := Algebra.IsIntegral.isIntegral c
  set p := minpoly (Kzx m₁ m₂ m₃) c
  have hmon : p.Monic := minpoly.monic hint
  have hcoef : ∀ b, ¬ P b → ∀ k, Dx b (algebraMap _ 𝕂 (p.coeff k)) = 0 := by
    intro b hb
    choose δ hδ using pd_rational hDx b
    have hδ0 : δ 0 = 0 := (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective (by rw [← hδ]; simp)
    let q : Polynomial (Kzx m₁ m₂ m₃) :=
      ∑ k ∈ Finset.range p.natDegree, Polynomial.monomial k (δ (p.coeff k))
    have hq : Polynomial.aeval c q = 0 := by
      have h1 : Dx b (Polynomial.aeval c p) = 0 := by rw [minpoly.aeval, map_zero]
      rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_range_succ] at h1
      have h2 : ∀ k, Dx b (p.coeff k • c ^ k) = algebraMap _ 𝕂 (δ (p.coeff k)) * c ^ k := by
        intro k
        rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, h b hb, hδ]
        simp [mul_comm]
      have h3 : δ (p.coeff p.natDegree) = 0 := by
        apply (algebraMap (Kzx m₁ m₂ m₃) 𝕂).injective
        rw [← hδ, hmon.coeff_natDegree, map_one, map_zero, Derivation.map_one_eq_zero]
      rw [h2, h3, map_zero, zero_mul, add_zero, Finset.sum_congr rfl fun k _ => h2 k] at h1
      simpa [q, map_sum, Polynomial.aeval_monomial] using h1
    have hq0 : q = 0 := by
      by_contra hne
      have h1 := minpoly.degree_le_of_ne_zero (Kzx m₁ m₂ m₃) c hne hq
      have h2 : q.degree < p.degree := by
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro k hk
        exact (Polynomial.degree_monomial_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hk)
      exact absurd h1 (not_le.2 h2)
    intro k
    rw [hδ]
    by_cases hk : k < p.natDegree
    · have h1 := congrArg (fun q : Polynomial (Kzx m₁ m₂ m₃) => q.coeff k) hq0
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h1
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj])
        (fun hn => absurd (Finset.mem_range.2 hk) hn)] at h1
      rw [Finsupp.single_eq_same] at h1
      rw [h1, map_zero]
    · rcases Nat.lt_or_ge p.natDegree k with hlt | hge
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, hδ0, map_zero]
      · have : k = p.natDegree := le_antisymm hge (not_lt.1 hk)
        rw [this, ← hδ, hmon.coeff_natDegree, map_one, Derivation.map_one_eq_zero]
  -- pass to the algebraic closure of `ℂ[z, x_i]` in `K̄`
  let B := Subalgebra.algebraicClosure (algP P) 𝕂
  have hB : ∀ k, algebraMap _ 𝕂 (p.coeff k) ∈ B := fun k =>
    rational_const hDx _ fun b hb => hcoef b hb k
  have hc : IsAlgebraic B c := by
    refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k ⟨_, hB k⟩, fun h0 => ?_, ?_⟩
    · have h1 := congrArg (fun q : Polynomial B => q.coeff p.natDegree) h0
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h1
      rw [Finset.sum_eq_single p.natDegree (fun j _ hj => by simp [hj]) (by simp)] at h1
      rw [Finsupp.single_eq_same] at h1
      have h2 := congrArg Subtype.val h1
      simp only [hmon.coeff_natDegree, map_one, ZeroMemClass.coe_zero] at h2
      exact one_ne_zero h2
    · have h1 := minpoly.aeval (Kzx m₁ m₂ m₃) c
      rw [Polynomial.aeval_eq_sum_range] at h1
      rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.aeval_monomial, Algebra.smul_def]; rfl
  exact hc.restrictScalars (algP P)

/-- an element of `K̄` killed by the `∂/∂x_b`, `b` outside list `i`, is algebraic over `ℂ[z, x_i]` -/
theorem algebraic_of_pd_zero (hDx : PdExt Dx) {i : Fin 3} (c : 𝕂)
    (h : ∀ b, listOf b ≠ i → Dx b c = 0) : IsAlgebraic (listAlg m₁ m₂ m₃ i) c :=
  algebraic_of_pd_zero' hDx c h

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s : Fin ED.n}

/-- **B4.12 (i)** from the vanishing of the mixed derivatives -/
theorem alpha_algebraic_of (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s)
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hmix : ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      Dx u (Dx v (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv) = 0) (i : Fin 3) (a : Idx m₁ m₂ m₃) :
    IsAlgebraic (listAlg m₁ m₂ m₃ i) (alphaLog 𝕂 T AF.nv i a) := by
  apply algebraic_of_pd_zero hDx
  intro b hb
  by_cases ha : listOf a = i
  · rw [← hmix b a (by rw [ha]; exact hb), ← hlog i a ha, mul_div_cancel_right₀ _ hS]
  · rw [alphaLog, nv_off AF i a ha, zero_div, map_zero]

end S45

end Circle
