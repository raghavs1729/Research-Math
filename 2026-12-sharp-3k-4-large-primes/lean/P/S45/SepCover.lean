import P.S45.SepScalar
import P.S45.Canon

/-!
# S45/SepCover — `SepSource` from the power cover and the stabilizer of `ℓ`

Source: w2-a7.tex l.632–640 (end of the proof of `prop:w2-mixed`): "The field `𝕃` generated over `ℂ(z)` by the
coefficients of these polynomials has the same stabilizer as `λ` …, so `[𝕃 : ℂ(z)] = |Δ| = d`"; `prop:w2-cover`
(l.645–647): "`C ≅ ℙ¹_w` with `z = w^d`"; l.746–747: "By Propositions mixed and cover the distinguished scalar `S_*` is
rational in `(w,x)` (its plane and simple form are fixed by every automorphism fixing `ℓ`)".

`SepCoverIn` replaces the fields `e`, `τ`, `τw`, `τc` (Galois action on `w`), `Num`, `Den`, `rat`, `cop`
(rationality of `S_*`) and `pol` (`ℓ(Y) ∈ ℂ[w,x]`) of `SepSource` by:
* `w`, `d`, `hw : w^d = z`, `hcard : |Δ| = d` (`prop:w2-cover`: `𝕃 = ℂ(w)`, `z = w^d`, `d = |Δ|`);
* `hstab : σ w = w ↔ σ fixes ℓ` (the stabilizer of `𝕃 = ℂ(w)` is that of `ℓ`);
* `hU : ConormalUnique ED s₀` (B4.3 uniqueness of the conormals; the distinguished form `conormalUnique_of_chart`), which makes `S_*`
  fixed by every automorphism fixing `ℓ` ("its plane and simple form are fixed").

`sepSource_of` derives `SepSource` (same `F`, `sepA`, log equations): the bijection `Δ ≃ μ_d` and the `τ_j` from
`hstab` and `|Δ| = d`; `S_*`, `ℓ(Y) ∈ ℂ(z,x)(w)` by infinite Galois theory (`InfiniteGalois.fixedField_fixingSubgroup`);
denominators cleared (`IsLocalization.integerNormalization`); lowest terms (injectivity of `f ↦ f(w,x)`, `evw_ne_zero`);
`ℓ(Y)` a polynomial since it is integral over `ℂ[z,x]` (`hint_of`) and `ℂ[w,x]` is integrally closed.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ### `f ↦ f(w,x)` is injective -/

theorem evw_ne_zero {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) {f : Pwx m₁ m₂ m₃}
    (hf : f ≠ 0) : evw w f ≠ 0 := by
  intro h0
  have hN : normDown d f ≠ 0 := (isNormOf_normDown hd f).ne_zero hd hf
  have h1 : evw w (coverSubst d (normDown d f)) = 0 := by
    rw [coverSubst_normDown hd, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) ?_
    rw [evw_rot]
    have : zetaPow d ((⟨0, hd⟩ : Fin d) : ℕ) = 1 := by simp [zetaPow]
    rw [this, map_one, one_mul, h0]
  rw [evw_coverSubst hw] at h1
  exact hN (polyBar_injective (by rw [h1, polyBar_zero']))

/-- lowest terms -/
theorem exists_coprime {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) (S : 𝕂) :
    ∀ Den : Pwx m₁ m₂ m₃, Den ≠ 0 → ∀ Num, S * evw w Den = evw w Num →
      ∃ Num' Den' : Pwx m₁ m₂ m₃, Den' ≠ 0 ∧ S * evw w Den' = evw w Num' ∧
        ∀ p, Irreducible p → p ∣ Num' → ¬ p ∣ Den' := by
  intro Den
  refine WellFounded.induction (C := fun Den : Pwx m₁ m₂ m₃ => Den ≠ 0 → ∀ Num, S * evw w Den = evw w Num →
      ∃ Num' Den' : Pwx m₁ m₂ m₃, Den' ≠ 0 ∧ S * evw w Den' = evw w Num' ∧
        ∀ p, Irreducible p → p ∣ Num' → ¬ p ∣ Den') wellFounded_dvdNotUnit Den ?_
  intro Den ih
  · intro hDen Num hrat
    by_cases hc : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den
    · exact ⟨Num, Den, hDen, hrat, hc⟩
    push_neg at hc
    obtain ⟨p, hp, ⟨N₁, rfl⟩, ⟨D₁, rfl⟩⟩ := hc
    have hD₁ : D₁ ≠ 0 := right_ne_zero_of_mul hDen
    have hpw : evw w p ≠ 0 := evw_ne_zero hd hw hp.ne_zero
    refine ih D₁ ⟨hD₁, p, hp.not_isUnit, mul_comm p D₁⟩ hD₁ N₁ ?_
    rw [map_mul, map_mul] at hrat
    exact mul_left_cancel₀ hpw (by rw [← hrat]; ring)

/-! ### Clearing denominators -/

theorem clear_denom {w : 𝕂} {d : ℕ} (hw : w ^ d = polyBar (X none)) (p : Polynomial (Kzx m₁ m₂ m₃)) :
    ∃ (b : Pwx m₁ m₂ m₃) (P : Pwx m₁ m₂ m₃), b ≠ 0 ∧
      polyBar b * Polynomial.aeval w p = evw w P := by
  classical
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (Pwx m₁ m₂ m₃)) p
  set q := IsLocalization.integerNormalization (nonZeroDivisors (Pwx m₁ m₂ m₃)) p
  refine ⟨b, q.eval₂ (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom (X none),
    nonZeroDivisors.ne_zero hbM, ?_⟩
  have h1 : evw w (q.eval₂ (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom (X none)) =
      q.eval₂ ((algebraMap (Kzx m₁ m₂ m₃) 𝕂).comp (algebraMap (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃))) w := by
    have := Polynomial.hom_eval₂ q (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom
      (evw w : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂).toRingHom (X none)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
    rw [this, evw_X_none]
    congr 1
    ext f
    · simp [coverHom]
      rw [← polyBar_C']; rfl
    · rcases f with _ | a
      · simp [coverHom, hw]; rfl
      · simp [coverHom]; rfl
  rw [h1, ← Polynomial.eval₂_map, hb, ← IsScalarTower.algebraMap_smul (Kzx m₁ m₂ m₃) b p,
    Polynomial.eval₂_smul, Polynomial.aeval_def]
  rfl

/-! ### Integral closedness: an integral element of `ℂ(w,x)` is a polynomial -/

theorem poly_of_integral {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) {γ : 𝕂}
    {P Q : Pwx m₁ m₂ m₃} (hQ : Q ≠ 0) (hγ : γ * evw w Q = evw w P)
    (hint : ∃ p : Polynomial (Pwx m₁ m₂ m₃), p.Monic ∧ p.eval₂ polyBarHom γ = 0) :
    ∃ R : Pwx m₁ m₂ m₃, γ = evw w R := by
  have hinj : Function.Injective ((evw w : Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂) : Pwx m₁ m₂ m₃ →+* 𝕂) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra h
    exact evw_ne_zero hd hw h hf
  set φ : FractionRing (Pwx m₁ m₂ m₃) →+* 𝕂 := IsFractionRing.lift hinj
  have hφ : ∀ f : Pwx m₁ m₂ m₃, φ (algebraMap _ _ f) = evw w f := fun f => IsFractionRing.lift_algebraMap hinj f
  set x : FractionRing (Pwx m₁ m₂ m₃) := algebraMap _ _ P / algebraMap _ _ Q
  have hQ' : evw w Q ≠ 0 := evw_ne_zero hd hw hQ
  have hφx : φ x = γ := by
    simp only [x, map_div₀, hφ]
    rw [← hγ, mul_div_assoc, div_self hQ', mul_one]
  obtain ⟨p, hpm, hp⟩ := hint
  have hpoly : ∀ f : Pwx m₁ m₂ m₃, polyBarHom f = evw w (coverHom d f) := fun f => by
    rw [polyBarHom_apply, coverHom_apply, evw_coverSubst hw]
  have hint' : IsIntegral (Pwx m₁ m₂ m₃) x := by
    refine ⟨p.map (coverHom d : Pwx m₁ m₂ m₃ →ₐ[ℂ] Pwx m₁ m₂ m₃).toRingHom, hpm.map _, ?_⟩
    apply φ.injective
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero, hφx, ← hp]
    congr 1
    refine RingHom.ext fun f => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, hφ, hpoly]
    rfl
  obtain ⟨R, hR⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  exact ⟨R, by rw [← hφx, ← hR, hφ]⟩

/-! ### Conjugation -/

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T}

theorem conj_comp {σ σ' : Gal m₁ m₂ m₃} {s t u : Fin ED.n} (h : Conj ED σ s t) (h' : Conj ED σ' t u) :
    Conj ED (σ.trans σ') s u := by
  intro v hv
  have h1 := h' v hv
  have h2 := h (act σ'.symm v) (act_ker σ'.symm hv)
  show (σ.trans σ') (ED.lam s (act (σ.trans σ').symm v)) = ED.lam u v
  have e : act (σ.trans σ').symm v = act σ.symm (act σ'.symm v) := by funext a; rfl
  rw [e, AlgEquiv.trans_apply]
  have h3 : σ (ED.lam s (act σ.symm (act σ'.symm v))) = ED.lam t (act σ'.symm v) := h2
  rw [h3]; exact h1

/-- `σ(w) = ζ^i w` -/
theorem gal_w_root {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) (σ : Gal m₁ m₂ m₃) :
    ∃ i < d, σ w = algebraMap ℂ 𝕂 (zetaPow d i) * w := by
  have hw0 := w_ne_zero hd hw
  have h1 : (σ w / w) ^ d = 1 := by
    rw [div_pow, ← map_pow, hw]
    have : σ (polyBar (X none)) = polyBar (X none) := σ.commutes _
    rw [this, div_self polyBar_z_ne]
  haveI : NeZero d := ⟨hd.ne'⟩
  have hprim : IsPrimitiveRoot (algebraMap ℂ 𝕂 (zetaPow d 1)) d :=
    (zetaPow_primitive hd).map_of_injective (algebraMap ℂ 𝕂).injective
  obtain ⟨i, hi, hζ⟩ := hprim.eq_pow_of_pow_eq_one h1
  refine ⟨i, hi, ?_⟩
  rw [zetaPow_eq, map_pow, hζ, div_mul_cancel₀ _ hw0]

/-! ### The input -/

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **the source statements, with the power cover in the paper's form** (see the module doc) -/
structure SepCoverIn (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) where
  s₀ : Fin ED.n
  hs₀ : s₀ ∈ Δ
  AF : ActiveForm ED Δ Dx s₀
  hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0
  hi : ∀ i a, listOf a = i →
    alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv)
  hii : ∀ i v, ∀ g ∈ Gsp ED Δ,
    ∑ a, dDir Dx v (alphaLog 𝕂 MM.T AF.nv i a) * g a +
      (∑ a, alphaLog 𝕂 MM.T AF.nv i a * v a) * (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) = 0
  hiii : ∀ i, ∀ g ∈ kerF 𝕂 MM.T, ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a = ED.lam s₀ g
  /-- B4.3: the conormals of `ℓ` are unique up to scalars -/
  hU : ConormalUnique ED s₀
  /-- `prop:w2-cover`: `z = w^d`, `d = |Δ|` -/
  d : ℕ
  hd : 0 < d
  w : 𝕂
  hw : w ^ d = polyBar (X none)
  hcard : Δ.card = d
  /-- every automorphism fixing `w` fixes `ℓ` (`𝕃 ⊆ ℂ(w)`: "`𝕃` has the same stabilizer as `λ`") -/
  hstab : ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀
  /-- `prop:w2-sep` (a) -/
  F : Fin 3 → Pwx m₁ m₂ m₃
  sepA : ∀ i, ∀ g ∈ Gsp ED Δ, ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a ≠ 0 →
    aeval (subPt w i g (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a)) (F i) = 0

/-- the bijection `Fin d ≃ Δ` and the automorphisms `τ_j` with `τ_j w = ζ^j w` -/
theorem exists_e_tau (hΔ : IsPositiveActive MM S3 ED Δ) (inp : SepCoverIn MM S3 ED Δ Dx) :
    ∃ (e : Fin inp.d ≃ Δ) (τ : Fin inp.d → Gal m₁ m₂ m₃),
      (∀ j, τ j inp.w = algebraMap ℂ 𝕂 (zetaPow inp.d j) * inp.w) ∧ ∀ j, Conj ED (τ j) inp.s₀ (e j) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, horb, -, -⟩ := hΔ
  choose σ hσ using fun t : Δ => conj_of_orbit horb inp.hs₀ t.2
  choose k hk hkσ using fun t : Δ => gal_w_root inp.hd inp.hw (σ t)
  set kf : Δ → Fin inp.d := fun t => ⟨k t, hk t⟩
  have hinj : Function.Injective kf := by
    intro t t' htt
    have hkk : k t = k t' := congrArg Fin.val htt
    have hww : σ t inp.w = σ t' inp.w := by rw [hkσ, hkσ, hkk]
    set ρ := (σ t).trans (σ t').symm
    have hρ : ρ inp.w = inp.w := by
      show (σ t').symm (σ t inp.w) = inp.w
      rw [hww, AlgEquiv.symm_apply_apply]
    have h1 := conj_comp (inp.hstab ρ hρ) (hσ t')
    have e : ρ.trans (σ t') = σ t := by
      ext x; show (σ t') ((σ t').symm (σ t x)) = σ t x; rw [AlgEquiv.apply_symm_apply]
    rw [e] at h1
    exact Subtype.ext (Conj.unique (hσ t) h1)
  have hbij : Function.Bijective kf :=
    (Fintype.bijective_iff_injective_and_card kf).2 ⟨hinj, by simp [inp.hcard]⟩
  set e := (Equiv.ofBijective kf hbij).symm
  refine ⟨e, fun j => σ (e j), fun j => ?_, fun j => hσ (e j)⟩
  have hkj : k (e j) = j := by
    have := (Equiv.ofBijective kf hbij).apply_symm_apply j
    exact congrArg Fin.val this
  rw [hkσ, hkj]

/-- **`S_*` and `ℓ(Y)` lie in `ℂ(z,x)(w)`**: elements fixed by every automorphism fixing `ℓ` -/
theorem mem_adjoin_w (inp : SepCoverIn MM S3 ED Δ Dx) {y : 𝕂}
    (hy : ∀ σ : Gal m₁ m₂ m₃, Conj ED σ inp.s₀ inp.s₀ → σ y = y) :
    ∃ r s : Polynomial (Kzx m₁ m₂ m₃), y = Polynomial.aeval inp.w r / Polynomial.aeval inp.w s := by
  have h : y ∈ IntermediateField.adjoin (Kzx m₁ m₂ m₃) {inp.w} := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin (Kzx m₁ m₂ m₃) {inp.w}),
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    refine hy σ (inp.hstab σ ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _
      (IntermediateField.mem_adjoin_simple_self _ _)
  exact (IntermediateField.mem_adjoin_simple_iff (F := Kzx m₁ m₂ m₃) (α := inp.w) y).1 h

/-- a quotient `r(w)/s(w)` as a quotient of polynomials in `(w, x)` -/
theorem rat_of_adjoin (inp : SepCoverIn MM S3 ED Δ Dx) {y : 𝕂} {r s : Polynomial (Kzx m₁ m₂ m₃)}
    (hy : y = Polynomial.aeval inp.w r / Polynomial.aeval inp.w s) (hs : Polynomial.aeval inp.w s ≠ 0) :
    ∃ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 ∧ y * evw inp.w Den = evw inp.w Num := by
  obtain ⟨br, Pr, hbr, hPr⟩ := clear_denom inp.hw r
  obtain ⟨bs, Ps, hbs, hPs⟩ := clear_denom inp.hw s
  have hbr' : polyBar br ≠ 0 := fun h => hbr (polyBar_injective (by rw [h, polyBar_zero']))
  have hbs' : polyBar bs ≠ 0 := fun h => hbs (polyBar_injective (by rw [h, polyBar_zero']))
  refine ⟨Pr * coverSubst inp.d bs, Ps * coverSubst inp.d br, ?_, ?_⟩
  · intro h0
    have := congrArg (evw inp.w) h0
    rw [map_mul, map_zero, evw_coverSubst inp.hw, ← hPs] at this
    exact mul_ne_zero (mul_ne_zero hbs' hs) hbr' this
  · rw [map_mul, map_mul, evw_coverSubst inp.hw, evw_coverSubst inp.hw, ← hPr, ← hPs, hy]
    field_simp

/-- `S_*` is fixed by every automorphism fixing `ℓ` (B4.3 uniqueness) -/
theorem sval_fixed (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (inp : SepCoverIn MM S3 ED Δ Dx)
    (σ : Gal m₁ m₂ m₃) (hσ : Conj ED σ inp.s₀ inp.s₀) :
    σ (Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv) = Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv := by
  have hcl := galClosed_of_positive hΔ
  have hd1 : ED.d inp.s₀ ≠ 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, hd, -⟩ := hΔ; rw [hd _ inp.hs₀]; exact one_ne_zero
  have hσS : σ (Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv) =
      Sval 𝕂 MM.T (inp.AF.conj hDx hcl σ hσ).ρ (inp.AF.conj hDx hcl σ hσ).nv := by
    simp only [Sval, map_mul, map_prod, map_sum, ActiveForm.conj, act, xF, AlgEquiv.commutes]
  rw [hσS]
  exact sval_unique inp.hU (tau_nondeg hd1) _ _

/-- **`ℓ(Y) ∈ ℂ[w,x]`** for positive fields -/
theorem pol_of (hΔ : IsPositiveActive MM S3 ED Δ) (inp : SepCoverIn MM S3 ED Δ Dx) :
    ∀ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 → ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 →
      ∃ P : Pwx m₁ m₂ m₃, ED.lam inp.s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = evw inp.w P := by
  intro 𝒰 h𝒰 Y hY
  obtain ⟨dF, L, q₀, Q, k, η, _, -, -, -, -, h⟩ := h𝒰
  obtain ⟨-, -, -, hle, -⟩ := h
  have hYH := hle hY
  have hker := toBar_mem_kerF hYH
  obtain ⟨r, s, hrs⟩ := mem_adjoin_w inp
    (y := ED.lam inp.s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) fun σ hσ => conj_toBar hσ hker
  by_cases hs : Polynomial.aeval inp.w s = 0
  · exact ⟨0, by rw [map_zero, hrs, hs, div_zero]⟩
  obtain ⟨Num, Den, hDen, hrat⟩ := rat_of_adjoin inp hrs hs
  have hd1 : ∀ s ∈ Δ, ED.d s = 1 := by obtain ⟨-, -, -, -, -, -, -, -, hd, -⟩ := hΔ; exact hd
  exact poly_of_integral inp.hd inp.hw hDen hrat (hint_of ED hd1 hYH ⟨inp.s₀, inp.hs₀⟩)

/-- **`S_*` is rational in `(w,x)`**, in lowest terms -/
theorem exists_rep_sval (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx) (inp : SepCoverIn MM S3 ED Δ Dx) :
    ∃ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 ∧ Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num ∧
      ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den := by
  obtain ⟨r, s, hrs⟩ := mem_adjoin_w inp (sval_fixed hΔ hDx inp)
  have hs : Polynomial.aeval inp.w s ≠ 0 := fun h => inp.hS (by rw [hrs, h, div_zero])
  obtain ⟨Num, Den, hDen, hrat⟩ := rat_of_adjoin inp hrs hs
  exact exists_coprime inp.hd inp.hw _ Den hDen Num hrat

/-- **the remaining source statements, for the lowest-terms representation of `S_*`** (as `SepExtra`, but
stated for every representation `S_* = Num(w,x)/Den(w,x)` in lowest terms; these are unique up to a constant) -/
structure SepExtraIn (inp : SepCoverIn MM S3 ED Δ Dx) where
  F_irr : ∀ l, Irreducible (inp.F l)
  F_dvd : ∀ l, inp.F l ∣ coverSubst inp.d (S3.f l)
  F_conj : ∀ l, ∀ i < inp.d, ∀ j < inp.d, i ≠ j →
    ¬ Associated (rot (zetaPow inp.d i) (inp.F l)) (rot (zetaPow inp.d j) (inp.F l))
  F_graph : ∀ l, uPoly l ∣ atOne (inp.F l)
  low : ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 →
    Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    (∃ Num₁, Num = (∏ l, inp.F l) * Num₁ ∧ ∀ l, ¬ inp.F l ∣ Num₁) ∧ HomogX Num ∧ HomogX Den ∧
      atOne Den ≠ 0 ∧ atOne Num ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ atOne Num = C c * (∏ l, uPoly l) * atOne Den

/-- **the hypothesis of `cover_field_grid`** at one active orbit, from the power cover in the paper's form -/
theorem cover_hyp_of_cover (hΔ : IsPositiveActive MM S3 ED Δ) (hDx : PdExt Dx)
    (inp : SepCoverIn MM S3 ED Δ Dx) (ex : SepExtraIn inp) :
    ∃ ss : ScalarSource' MM.T S3.f, Nonempty (SepBQ MM S3 ED Δ ss.d ss.A' ss.B) := by
  obtain ⟨e, τ, hτw, hτc⟩ := exists_e_tau hΔ inp
  obtain ⟨Num, Den, hDen, hrat, hcop⟩ := exists_rep_sval hΔ hDx inp
  let src : SepSource MM S3 ED Δ Dx := ⟨inp.s₀, inp.hs₀, inp.AF, inp.hS, inp.hi, inp.hii, inp.hiii,
    inp.d, inp.hd, inp.w, inp.hw, e, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, pol_of hΔ inp, inp.F,
    inp.sepA⟩
  obtain ⟨⟨Num₁, hmult, hmult1⟩, hhN, hhD, hcD, hcN, hch⟩ := ex.low Num Den hDen hrat hcop
  exact cover_hyp_of hΔ hDx src ⟨ex.F_irr, Num₁, hmult, hmult1, ex.F_dvd, ex.F_conj, ex.F_graph,
    hhN, hhD, hcD, hcN, hch⟩

/-- **the field `cover`** from `NormGridHyp`, the two graph inputs, `PolarE`, and at every active orbit the
source statements with the power cover in the paper's form (`SepCoverIn`, `SepExtraIn`) -/
theorem cover_field_cover (hG : NormGridHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (hC : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃), PdExt Dx ∧
        ∃ inp : SepCoverIn MM S3 ED Δ Dx, Nonempty (SepExtraIn inp)) :
    CoverFieldStmt :=
  cover_field_grid hG hA hL hP fun MM S3 ED Δ hΔ => by
    obtain ⟨Dx, hDx, inp, ⟨ex⟩⟩ := hC MM S3 ED Δ hΔ
    exact cover_hyp_of_cover hΔ hDx inp ex

end Sep

end S45

end Circle
