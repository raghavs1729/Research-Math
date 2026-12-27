import P.S45.GraphChartY1
import P.S45.SepA

/-!
# S45/GraphChartCover — (Y1) in the form of `GraphPointAt` (block A2b)

`aeval_cover_of`: for a root `w` of `z` (`w ^ d = z`) and `F` in `z` and list `i`,
`aeval (ptY w i y) (coverSubst d F) = F(z, y)` vanishes as soon as `F(z, y') = 0` for a vector `y'` agreeing with
`y` on list `i`. `exists_graphY1_cover`: `exists_graphY1` in that form, for every root `w` ((Y1) does not depend on
the root).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

open S3 Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- a polynomial in `z` and list `i` sees only those coordinates (values in an algebra) -/
theorem aeval_congr_onlyList {A : Type*} [CommRing A] [Algebra ℂ A] {i : Fin 3}
    {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hF : OnlyList i F)
    {p p' : ZX m₁ m₂ m₃ → A} (h0 : p none = p' none) (h1 : ∀ a, listOf a = i → p (some a) = p' (some a)) :
    MvPolynomial.aeval p F = MvPolynomial.aeval p' F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun o ho => ?_
  rcases o with _ | a
  · rw [h0]
  · rw [h1 a (hF d hd a (Finsupp.mem_support_iff.1 ho))]

/-- **(Y1) in the cover form** -/
theorem aeval_cover_of {T : Trio m₁ m₂ m₃} {w : 𝕂} {d : ℕ} (hw : w ^ d = polyBar (X none)) {i : Fin 3}
    {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hF : OnlyList i F) {y y' : Idx m₁ m₂ m₃ → 𝕂}
    (hy : ∀ a, listOf a = i → y a = y' a)
    (h : MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o (zF 𝕂 T) y') F = 0) :
    MvPolynomial.aeval (ptY w i y) (coverSubst d F) = 0 := by
  have e : MvPolynomial.aeval (ptY w i y) (coverSubst d F) =
      MvPolynomial.aeval (fun o => MvPolynomial.aeval (ptY w i y)
        (Option.elim o (X none ^ d) (fun a => X (some a)) : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) F :=
    MvPolynomial.aeval_bind₁ _ _ _
  rw [e, ← h]
  refine aeval_congr_onlyList hF ?_ fun a ha => ?_
  · show MvPolynomial.aeval (ptY w i y) (X none ^ d : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = zF 𝕂 T
    rw [map_pow, MvPolynomial.aeval_X]
    exact hw
  · show MvPolynomial.aeval (ptY w i y) (X (some a) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = y' a
    rw [MvPolynomial.aeval_X, ← hy a ha]
    show (if listOf a = i then y a else _) = y a
    rw [if_pos ha]

/-- **(Y1) of `GraphPointAt` at every root, from the Gauss fibre input** -/
theorem exists_graphY1_cover (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hFl : OnlyList i F)
    (hGF : OnGenSub G (GaussFibreAt MM.T G F i)) :
    ∃ g ∈ jointSpace 𝕂 MM.T (ED.lam s₀), nvec N.ν g i ≠ 0 ∧
      (∀ a, listOf a ≠ i → graphVec MM.T N.ν i g a = 0) ∧
      ∀ (w : 𝕂) (d : ℕ), w ^ d = polyBar (X none) →
        MvPolynomial.aeval (ptY w i (graphVec MM.T N.ν i g)) (coverSubst d F) = 0 := by
  obtain ⟨g, hg, hne, h⟩ := exists_graphY1 hU hstrip MM S3d G hG hsep hR2 hGP hs₀ N i F hFl hGF
  exact ⟨g, hg, hne, fun a ha => by unfold graphVec; rw [if_neg ha],
    fun w d hw => aeval_cover_of hw hFl (fun _ _ => rfl) h⟩

/-- **(Y1) of `GraphPointAt` for every `g ∈ K_{s₀}` with `ν_i(g) ≠ 0` and every root** -/
theorem graphY1_cover_of_gauss (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T S3d.Rsp G) (hsep : S3.G16.ChartSep G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hFl : OnlyList i F)
    (hGF : OnGenSub G (GaussFibreAt MM.T G F i))
    {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ jointSpace 𝕂 MM.T (ED.lam s₀)) (hne : nvec N.ν g i ≠ 0)
    {w : 𝕂} {d : ℕ} (hw : w ^ d = polyBar (X none)) :
    MvPolynomial.aeval (ptY w i (graphVec MM.T N.ν i g)) (coverSubst d F) = 0 :=
  aeval_cover_of hw hFl (fun _ _ => rfl)
    (graphY1_of_gauss hU hstrip MM S3d G hG hsep hR2 hGP hs₀ N i F hFl hGF g hg hne)

/-- joiner: `K_{s₀} ⊆ Gsp ED Δ` for `s₀ ∈ Δ` -/
theorem jointSpace_le_Gsp {T : Trio m₁ m₂ m₃} (ED : EigenData T) {Δ : Finset (Fin ED.n)} {s₀ : Fin ED.n}
    (hs₀ : s₀ ∈ Δ) : jointSpace 𝕂 T (ED.lam s₀) ≤ Gsp ED Δ :=
  le_iSup₂ (f := fun s (_ : s ∈ Δ) => jointSpace 𝕂 T (ED.lam s)) s₀ hs₀

end S45

end Circle
