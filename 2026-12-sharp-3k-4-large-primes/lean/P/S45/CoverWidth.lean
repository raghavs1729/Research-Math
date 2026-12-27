import P.S45.CoverField
import P.S45.TangentAssembly
import P.Circle.NormStatements

/-!
# S45/CoverWidth — the bound `𝒲(𝒟) < a` of `prop:w2-sep` (b) from B4.8 (`k = 1`) and B4.7 (d)

Source (w2-a7.tex, `prop:w2-sep` (b)): every factor of `𝒟` (the reduced product of the other factors of `S_*`) is
tangent and divides `ℓ(Y)`; `Λ(z,x) = ∏_{s<d} 𝒟(ζ^s w, x)` divides `N = ∏_{λ∈Δ} λ(Y)`; its distinct irreducible
factors over `ℂ(z)` are tangent; "weighted extrema add, so `w(Λ) = d w(𝒟)`"; `lem:w2-norm` with `n = 1` gives
`w(Λ) < a`. The norm count needs `Λ(1,·) ≢ 0` on `E` (`normCount`, hypothesis `hLE`), which is
B4.7 (d) for each factor (`lem:w2-tangdiv` (c)).

Here:
* `IsNormOf d 𝒟 Λ` — `w^{r₁} Λ(w^d, x) = c w^{r₂} ∏_{j<d} 𝒟(ζ^j w, x)`, `c ≠ 0`.
* `width_of_isNormOf` — `𝒲(𝒟) = w(Λ)` (additivity of widths, `width_coverSubst`, `width_rot`).
* `involvesX_of_dvd_prim` — an irreducible factor of a Laurent-primitive polynomial involves `x`.
* `aeval_genE_atOne_ne` — `Λ(1,·) ≢ 0` on `E` if this holds for every irreducible factor.
* `NormCountHyp` — B4.8 (`normCount`, `P/Circle/NormStatements.lean`), word for word, as a
  named hypothesis (not owned by this block).
* `SepWidth` — the data of `prop:w2-sep` (b) (source statement, open: the valuation argument "every factor of
  `𝒟` is tangent and divides `ℓ(Y)`, hence `Λ ∣ N`").
* `widthBy_of_sepWidth` — `ScalarData.WidthBy (· < a)` from `SepWidth`, `NormCountHyp`, `TangentEInput`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-! ### Widths of norms -/

/-- `Λ` is the norm of `𝒟` along the cover: `w^{r₁} Λ(w^d,x) = c w^{r₂} ∏_{j<d} 𝒟(ζ^j w, x)` -/
def IsNormOf (d : ℕ) (𝒟 Λ : Pwx m₁ m₂ m₃) : Prop :=
  ∃ (c : ℂ) (r₁ r₂ : ℕ), c ≠ 0 ∧
    X none ^ r₁ * coverSubst d Λ = C c * X none ^ r₂ * ∏ j : Fin d, rot (zetaPow d j) 𝒟

theorem width_Xnone_pow (T : Trio m₁ m₂ m₃) (d r : ℕ) :
    width T d (X none ^ r : Pwx m₁ m₂ m₃) = 0 := by
  classical
  have hX : (X none ^ r : Pwx m₁ m₂ m₃) = monomial (Finsupp.single none r) 1 := by
    rw [X_pow_eq_monomial]
  have hs : (X none ^ r : Pwx m₁ m₂ m₃).support = {Finsupp.single none r} := by
    rw [hX, support_monomial, if_neg one_ne_zero]
  have hne : (X none ^ r : Pwx m₁ m₂ m₃).support.Nonempty := by rw [hs]; exact Finset.singleton_nonempty _
  unfold width
  rw [dif_pos hne]
  simp only [hs, Finset.sup'_singleton, Finset.inf'_singleton, monoWeight]
  simp

theorem rot_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) {f : Pwx m₁ m₂ m₃} (hf : f ≠ 0) : rot ζ f ≠ 0 :=
  ne_zero_of_support (rot_support hζ f) hf

theorem zetaPow_ne (d j : ℕ) : zetaPow d j ≠ 0 := Complex.exp_ne_zero _

theorem prod_rot_ne {d : ℕ} {𝒟 : Pwx m₁ m₂ m₃} (h𝒟 : 𝒟 ≠ 0) :
    ∏ j : Fin d, rot (zetaPow d j) 𝒟 ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => rot_ne_zero (zetaPow_ne d j) h𝒟

theorem IsNormOf.ne_zero {d : ℕ} (hd : 0 < d) {𝒟 Λ : Pwx m₁ m₂ m₃} (h𝒟 : 𝒟 ≠ 0)
    (h : IsNormOf d 𝒟 Λ) : Λ ≠ 0 := by
  rintro rfl
  obtain ⟨c, r₁, r₂, hc, he⟩ := h
  have h0 : coverSubst d (0 : Pwx m₁ m₂ m₃) = 0 := by simp [coverSubst]
  rw [h0, mul_zero] at he
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.2 hc) (pow_ne_zero _ (X_ne_zero _))) (prod_rot_ne h𝒟) he.symm

/-- **"weighted extrema add, so `w(Λ) = d w(𝒟)`"** (in the scaled convention: `𝒲(𝒟) = w(Λ)`) -/
theorem width_of_isNormOf (T : Trio m₁ m₂ m₃) {d : ℕ} (hd : 0 < d) {𝒟 Λ : Pwx m₁ m₂ m₃}
    (h𝒟 : 𝒟 ≠ 0) (h : IsNormOf d 𝒟 Λ) : width T d 𝒟 = width T 1 Λ := by
  have hΛ := h.ne_zero hd h𝒟
  obtain ⟨c, r₁, r₂, hc, he⟩ := h
  have hX : ∀ r, (X none ^ r : Pwx m₁ m₂ m₃) ≠ 0 := fun r => pow_ne_zero _ (X_ne_zero _)
  have hcs : coverSubst d Λ ≠ 0 := coverSubst_ne_zero hd hΛ
  have h1 := congrArg (width T d) he
  rw [width_mul' T d (hX r₁) hcs, width_Xnone_pow, zero_add, width_coverSubst T hd hΛ,
    width_mul' T d (mul_ne_zero (C_ne_zero.2 hc) (hX r₂)) (prod_rot_ne h𝒟),
    width_mul' T d (C_ne_zero.2 hc) (hX r₂), width_C T d hc, width_Xnone_pow, zero_add, zero_add,
    width_prod T d _ _ fun (j : Fin d) _ => rot_ne_zero (zetaPow_ne d j) h𝒟,
    Finset.sum_congr rfl fun (j : Fin d) _ => width_rot T (zetaPow_ne d j) d h𝒟,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 hd.ne') h1).symm

/-! ### Factors of Laurent-primitive polynomials -/

/-- an irreducible factor of a Laurent-primitive polynomial involves `x` -/
theorem involvesX_of_dvd_prim {p Λ : Pwx m₁ m₂ m₃} (hp : Irreducible p) (hΛ : LaurentPrimitive Λ)
    (hdvd : p ∣ Λ) : InvolvesX p := by
  by_contra hx
  have hv : (p.vars : Set (ZX m₁ m₂ m₃)) ⊆ Set.range (fun _ : Unit => (none : ZX m₁ m₂ m₃)) := by
    intro o ho
    rcases o with _ | a
    · exact ⟨(), rfl⟩
    · exact absurd ⟨a, ho⟩ hx
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p _
    (fun _ _ _ => Subsingleton.elim _ _) hv
  set P : Polynomial ℂ := MvPolynomial.aeval (fun _ : Unit => Polynomial.X) q with hP
  have hcomp : (Polynomial.aeval (X none : Pwx m₁ m₂ m₃)).comp
      (MvPolynomial.aeval fun _ : Unit => (Polynomial.X : Polynomial ℂ)) =
      rename fun _ : Unit => (none : ZX m₁ m₂ m₃) :=
    MvPolynomial.algHom_ext fun i => by simp
  -- `p = P(z)`
  have hpP : p = Polynomial.aeval (X none : Pwx m₁ m₂ m₃) P := by
    rw [← hq, hP, ← AlgHom.comp_apply, hcomp]
  have hn : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hpP
    by_cases hc : P.coeff 0 = 0
    · rw [hc, map_zero] at hpP; exact hp.ne_zero hpP
    · exact hp.not_isUnit (by rw [hpP]; exact (isUnit_iff_ne_zero.2 hc).map _)
  have hdeg' : P.degree ≠ 0 := fun h => hn (Polynomial.natDegree_eq_of_degree_eq_some h)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P hdeg'
  have hfac : (Polynomial.X - Polynomial.C c) ∣ P := Polynomial.dvd_iff_isRoot.2 hc
  have hdz : (X none - C c : Pwx m₁ m₂ m₃) ∣ Λ := by
    refine dvd_trans ?_ hdvd
    rw [hpP]
    obtain ⟨g, hg⟩ := hfac
    exact ⟨Polynomial.aeval (X none) g, by rw [hg, map_mul]; simp [Polynomial.aeval_X, Polynomial.aeval_C]⟩
  by_cases h0 : c = 0
  · exact hΛ.1 (by simpa [h0] using hdz)
  · exact hΛ.2 c h0 hdz

/-- an irreducible factor of a Laurent-primitive polynomial is Laurent-primitive -/
theorem prim_of_dvd_prim {p Λ : Pwx m₁ m₂ m₃} (hΛ : LaurentPrimitive Λ) (hdvd : p ∣ Λ) :
    LaurentPrimitive p :=
  ⟨fun h => hΛ.1 (dvd_trans h hdvd), fun c hc h => hΛ.2 c hc (dvd_trans h hdvd)⟩

/-! ### Nonvanishing on `E` -/

theorem atOne_mulE (p q : Pwx m₁ m₂ m₃) : atOne (p * q) = atOne p * atOne q := by
  simp [atOne]

/-- `Λ(1,·) ≢ 0` on `E` if this holds for each irreducible factor -/
theorem aeval_genE_atOne_ne {L : Pwx m₁ m₂ m₃} (hL : L ≠ 0)
    (h : ∀ p, Irreducible p → p ∣ L → aeval genE (atOne p) ≠ 0) : aeval genE (atOne L) ≠ 0 := by
  induction L using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hL
  | h₂ u hu =>
    obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hu
    have : atOne (C c : Pwx m₁ m₂ m₃) = C c := by simp [atOne]
    rw [this, aeval_C]
    exact (map_ne_zero (algebraMap ℂ (Kx m₁ m₂ m₃))).2 hc.ne_zero
  | h₃ a p ha hp ih =>
    rw [atOne_mulE, map_mul]
    have ha0 : a ≠ 0 := right_ne_zero_of_mul hL
    exact mul_ne_zero (h p hp.irreducible (dvd_mul_right _ _))
      (ih ha0 fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa _))

/-! ### The norm count and the source statement -/

/-- **B4.8, `normCount`, word for word** (named hypothesis; not owned by this block).
**WARNING : `normCount` is believed INCONSISTENT** (quarter cover argument,
, `QD.quarter_normEstimate_planner_false` for the analogous Q30: with `Y_j = f·Z_j` the hypothesis
`DividesPow` for SOME spanning family allows `L = f^{|Δ|}` of any width). Results whose hypothesis is
`NormCountHyp` (`width_lt_of_sepWidth`, `widthBy_of_sepWidth`, `cover_field_of_sep`, and downstream
`cover_field_final`, `cover_field_final'`) are then vacuous. Use `cover_field_grid` (`S45/CoverGrid.lean`: corrected
B4.8, divisibility for EVERY positive field at every large order). -/
def NormCountHyp : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (_ : IsPositiveActive MM S3 ED Δ)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (_ : PosPlaneAt MM S3 ED Δ 𝒰)
    {r : ℕ} (Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (_ : SpansWith 𝒰 Y)
    (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (_ : LaurentPrimitive L) (_ : aeval genE (atOne L) ≠ 0)
    (k : ℕ) (_ : k = 1 ∨ k = 2) (_ : DividesPow ED Δ Y L k),
    width MM.T 1 L < k * MM.T.A.mass

/-- **`prop:w2-sep` (b), source statement** (open, this block): for the factors `A'`, `B` of `S_*` over the
power cover of degree `d`, the reduced product `𝒟` of their irreducible factors (any multiple of each) has
a norm `Λ` (`Λ(w^d,x) = ∏_s 𝒟(ζ^s w, x)` up to monomials), Laurent-primitive, all of whose irreducible
factors are tangent, and `Λ ∣ N(Y)` for a spanning family `Y` of a positive plane. -/
structure SepWidth (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (d : ℕ) (A' B : Pwx m₁ m₂ m₃) where
  𝒟 : Pwx m₁ m₂ m₃
  𝒟_ne : 𝒟 ≠ 0
  𝒟_fac : ∀ p, Irreducible p → p ∣ A' * B → p ∣ 𝒟
  Λ : Pwx m₁ m₂ m₃
  norm : IsNormOf d 𝒟 Λ
  prim : LaurentPrimitive Λ
  tangent : ∀ p, Irreducible p → p ∣ Λ → Tangent ED Δ p
  𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
  h𝒰 : PosPlaneAt MM S3 ED Δ 𝒰
  r : ℕ
  Y : Fin r → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ
  hY : SpansWith 𝒰 Y
  div : DividesPow ED Δ Y Λ 1

/-- **`𝒲(𝒟) < a`** (`prop:w2-sep` (b), last sentence) from the source statement, B4.8 and B4.7 (d) -/
theorem width_lt_of_sepWidth (hN : NormCountHyp) {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3 ED Δ)
    (hE : TangentEInput MM S3 ED Δ) {d : ℕ} (hd : 0 < d) {A' B : Pwx m₁ m₂ m₃}
    (sw : SepWidth MM S3 ED Δ d A' B) : width MM.T d sw.𝒟 < MM.T.A.mass := by
  have hΛ := sw.norm.ne_zero hd sw.𝒟_ne
  have hLE : aeval genE (atOne sw.Λ) ≠ 0 := aeval_genE_atOne_ne hΛ fun p hp hpd =>
    hE p hp (prim_of_dvd_prim sw.prim hpd) (involvesX_of_dvd_prim hp sw.prim hpd) (sw.tangent p hp hpd)
  have h := hN MM S3 ED Δ hΔ sw.𝒰 sw.h𝒰 sw.Y sw.hY sw.Λ sw.prim hLE 1 (Or.inl rfl) sw.div
  rw [width_of_isNormOf MM.T hd sw.𝒟_ne sw.norm]
  simpa using h

/-- `ScalarData.WidthBy (· < a)` from `SepWidth` -/
theorem widthBy_of_sepWidth (hN : NormCountHyp) {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3 ED Δ)
    (hE : TangentEInput MM S3 ED Δ) (sd : ScalarData MM.T S3.f)
    (sw : SepWidth MM S3 ED Δ sd.d sd.A' sd.B) : sd.WidthBy (· < MM.T.A.mass) :=
  ⟨sw.𝒟, sw.𝒟_ne, sw.𝒟_fac, width_lt_of_sepWidth hN hΔ hE sd.hd sw⟩

/-- **the field `cover`** from the scalar data, the separation statement `SepWidth`, B4.8 and B4.7 (d) -/
theorem cover_field_of_sep (hN : NormCountHyp)
    (hE : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentEInput MM S3 ED Δ)
    (h : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ ss : ScalarSource MM.T S3.f, Nonempty (SepWidth MM S3 ED Δ ss.d ss.A' ss.B)) :
    CoverFieldStmt :=
  cover_field fun MM S3 ED Δ hΔ => by
    obtain ⟨ss, ⟨sw⟩⟩ := h MM S3 ED Δ hΔ
    exact ⟨ss, widthBy_of_sepWidth hN hΔ (hE MM S3 ED Δ hΔ) (ss.toScalarData (s3_hf S3)) sw⟩

end S45

end Circle
