import P.S45.CoverAssemble

/-!
# S45/CoverNorm — two fields of the source statements derived: `F_prim`, and the norm `Λ` of `𝒟`

* `coverSubst_prim`: `f(w^d, x)` is Laurent-primitive if `f` is. Hence an irreducible factor `F_l` of `f_l(w^d, x)`
  is Laurent-primitive (`ScalarSource'`, `ScalarSource'.toSource`: `ScalarSource` without the field `F_prim`).
* `normDown d 𝒟`: the norm `Λ` with `Λ(w^d, x) = ∏_{j<d} 𝒟(ζ^j w, x)` (source: `prop:w2-sep` (b),
  "`Λ(z,x) = ∏_{s=0}^{d-1} 𝒟(ζ^s w, x)`"), `isNormOf_normDown`.
* `SepB`: `prop:w2-sep` (b) with `Λ` this norm (as in the source); `SepB.toSepWidth`.
* `cover_field_final'`: the field `cover` from `NormCountHyp`, `TangentGraphInput`, `ActiveGraphInput`, `PolarE`,
  `ScalarSource'` and `SepB`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-! ### `F_prim` -/

/-- `f ↦ f(c, x)` -/
def atVal (c : ℂ) : Pwx m₁ m₂ m₃ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  aeval (fun o => Option.elim o (C c) X)

@[simp] theorem atVal_X_none (c : ℂ) : atVal c (X none : Pwx m₁ m₂ m₃) = C c := by simp [atVal]

@[simp] theorem atVal_X_some (c : ℂ) (v : Idx m₁ m₂ m₃) : atVal c (X (some v) : Pwx m₁ m₂ m₃) = X v := by
  simp [atVal]

theorem sub_atVal_dvd (c : ℂ) (f : Pwx m₁ m₂ m₃) :
    (X none - C c : Pwx m₁ m₂ m₃) ∣ f - rename Option.some (atVal c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [atVal]
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p o hp =>
    rw [map_mul, map_mul]
    rcases o with _ | v
    · have e : p * X none - rename Option.some (atVal c p) * rename Option.some (atVal c (X none : Pwx m₁ m₂ m₃)) =
          (p - rename Option.some (atVal c p)) * X none +
          rename Option.some (atVal c p) * (X none - C c) := by
        rw [atVal_X_none, rename_C]; ring
      rw [e]
      exact dvd_add (hp.mul_right _) (dvd_mul_left _ _)
    · rw [atVal_X_some, rename_X, ← sub_mul]
      exact hp.mul_right _

theorem atVal_eq_zero_of_dvd {c : ℂ} {g : Pwx m₁ m₂ m₃} (h : (X none - C c : Pwx m₁ m₂ m₃) ∣ g) :
    atVal c g = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [atVal]

theorem atVal_coverSubst (c : ℂ) (d : ℕ) (f : Pwx m₁ m₂ m₃) : atVal c (coverSubst d f) = atVal (c ^ d) f := by
  unfold coverSubst
  rw [aeval_hom', alg_apply_eq_aeval (atVal (c ^ d)) f]
  refine congrArg (fun g => aeval g f) (funext fun o => ?_)
  rcases o with _ | a
  · simp [C_pow]
  · simp

theorem coverSubst_prim {d : ℕ} (hd : 0 < d) {f : Pwx m₁ m₂ m₃} (hf : LaurentPrimitive f) :
    LaurentPrimitive (coverSubst d f) := by
  constructor
  · intro h
    have h0 := atVal_eq_zero_of_dvd (c := 0) (by simpa using h)
    rw [atVal_coverSubst, zero_pow hd.ne'] at h0
    have := sub_atVal_dvd 0 f
    rw [h0, map_zero, sub_zero] at this
    exact hf.1 (by simpa using this)
  · intro c hc h
    have h0 := atVal_eq_zero_of_dvd h
    rw [atVal_coverSubst] at h0
    have := sub_atVal_dvd (c ^ d) f
    rw [h0, map_zero, sub_zero] at this
    exact hf.2 _ (pow_ne_zero _ hc) this

/-- an irreducible factor of `f(w^d, x)`, `f` Laurent-primitive, is Laurent-primitive -/
theorem prim_of_dvd_cover {d : ℕ} (hd : 0 < d) {f F : Pwx m₁ m₂ m₃} (hf : LaurentPrimitive f)
    (hF : Irreducible F) (hdvd : F ∣ coverSubst d f) : LaurentPrimitive F :=
  laurentPrimitive_of_irreducible hF (involvesX_of_dvd_prim hF (coverSubst_prim hd hf) hdvd)

/-- `ScalarSource` without `F_prim` (derived) -/
structure ScalarSource' (T : Trio m₁ m₂ m₃) (f : Fin 3 → Pwx m₁ m₂ m₃) where
  d : ℕ
  hd : 0 < d
  F : Fin 3 → Pwx m₁ m₂ m₃
  F_irr : ∀ l, Irreducible (F l)
  F_dvd : ∀ l, F l ∣ coverSubst d (f l)
  F_conj : ∀ l, ∀ i < d, ∀ j < d, i ≠ j →
    ¬ Associated (rot (zetaPow d i) (F l)) (rot (zetaPow d j) (F l))
  F_graph : ∀ l, uPoly l ∣ atOne (F l)
  A' : Pwx m₁ m₂ m₃
  B : Pwx m₁ m₂ m₃
  A'_ne : A' ≠ 0
  B_ne : B ≠ 0
  A'_hom : HomogX A'
  B_hom : HomogX B
  fac_x : ∀ p, Irreducible p → p ∣ A' * B → InvolvesX p
  B_one : atOne B ≠ 0
  at_one : ∃ c : ℂ, c ≠ 0 ∧ atOne ((∏ l, F l) * A') = C c * (∏ l, uPoly l) * atOne B

/-- `ScalarSource` from `ScalarSource'`, given Laurent-primitive `f_l` -/
def ScalarSource'.toSource {T : Trio m₁ m₂ m₃} {f : Fin 3 → Pwx m₁ m₂ m₃} (ss : ScalarSource' T f)
    (hf : ∀ l, LaurentPrimitive (f l)) : ScalarSource T f :=
  { ss with F_prim := fun l => prim_of_dvd_cover ss.hd (hf l) (ss.F_irr l) (ss.F_dvd l) }

/-! ### The norm of `𝒟` -/

/-- the norm `Λ` of `𝒟`: `Λ(w^d, x) = ∏_{j<d} 𝒟(ζ^j w, x)` -/
def normDown (d : ℕ) (𝒟 : Pwx m₁ m₂ m₃) : Pwx m₁ m₂ m₃ :=
  toPoly.symm (Polynomial.contract d
    (CirclePlan.Poly.CyclicNorm.norm d (C (zetaPow d 1)) (toPoly 𝒟)))

theorem coverSubst_normDown {d : ℕ} (hd : 0 < d) (𝒟 : Pwx m₁ m₂ m₃) :
    coverSubst d (normDown d 𝒟) = ∏ j : Fin d, rot (zetaPow d j) 𝒟 := by
  have hζ : IsPrimitiveRoot (C (zetaPow d 1) : MvPolynomial (Idx m₁ m₂ m₃) ℂ) d :=
    (zetaPow_primitive hd).map_of_injective (C_injective _ _)
  apply toPoly.injective
  rw [toPoly_coverSubst, normDown, AlgEquiv.apply_symm_apply,
    CirclePlan.Poly.CyclicNorm.expand_contract_of_rot_eq hζ hd
      (CirclePlan.Poly.CyclicNorm.rot_norm hζ.pow_eq_one _),
    CirclePlan.Poly.CyclicNorm.norm, map_prod,
    ← Finset.prod_range (fun j => toPoly (rot (zetaPow d j) 𝒟))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [toPoly_rot, zetaPow_eq d j, map_pow]

theorem isNormOf_normDown {d : ℕ} (hd : 0 < d) (𝒟 : Pwx m₁ m₂ m₃) : IsNormOf d 𝒟 (normDown d 𝒟) :=
  ⟨1, 0, 0, one_ne_zero, by simp [coverSubst_normDown hd]⟩

/-- **`prop:w2-sep` (b), source statement, with `Λ` the norm of `𝒟`** (open, this block): `𝒟` the reduced
product of the irreducible factors of `A'·B` (any nonzero multiple of each), `Λ = normDown d 𝒟` primitive over
`ℂ[z^{±1}]`, each irreducible factor of `Λ` tangent, and `Λ ∣ N(Y)` for a spanning family of a positive plane. -/
structure SepB (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (d : ℕ) (A' B : Pwx m₁ m₂ m₃) where
  𝒟 : Pwx m₁ m₂ m₃
  𝒟_ne : 𝒟 ≠ 0
  𝒟_fac : ∀ p, Irreducible p → p ∣ A' * B → p ∣ 𝒟
  prim : LaurentPrimitive (normDown d 𝒟)
  tangent : ∀ p, Irreducible p → p ∣ normDown d 𝒟 → Tangent ED Δ p
  𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
  h𝒰 : PosPlaneAt MM S3 ED Δ 𝒰
  r : ℕ
  Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ
  hY : SpansWith 𝒰 Y
  div : DividesPow ED Δ Y (normDown d 𝒟) 1

def SepB.toSepWidth {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} {d : ℕ} (hd : 0 < d) {A' B : Pwx m₁ m₂ m₃} (sb : SepB MM S3 ED Δ d A' B) :
    SepWidth MM S3 ED Δ d A' B :=
  { sb with Λ := normDown d sb.𝒟, norm := isNormOf_normDown hd sb.𝒟 }

/-- **the field `cover`**, with `F_prim` and the norm derived -/
theorem cover_field_final' (hN : NormCountHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (h : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ ss : ScalarSource' MM.T S3.f, Nonempty (SepB MM S3 ED Δ ss.d ss.A' ss.B)) :
    CoverFieldStmt :=
  cover_field_final hN hA hL hP fun MM S3 ED Δ hΔ => by
    obtain ⟨ss, ⟨sb⟩⟩ := h MM S3 ED Δ hΔ
    exact ⟨ss.toSource fun l => (S3.hf l).2.2.1, ⟨sb.toSepWidth ss.hd⟩⟩

end S45

end Circle
