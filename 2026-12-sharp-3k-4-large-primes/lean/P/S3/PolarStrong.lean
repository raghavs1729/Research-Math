import P.S3.PolarCorrected
import P.S3.OrbitReduce

/-!
# S3/PolarStrong — B3.14 in the form used downstream: `PolarAt`, `PolarGap`, `PolarPairV`

**Statement finding 2 (B3.14, conclusion (iii)).** encoding of "the other eigenvalues have
nonnegative valuation" (and so `PolarPairE`, which copies it) is: `s^{|J|−i} χ_i / det ω_J` is regular with
reduction the coefficient of `μ^{|J|−2}(μ − g)²`. For the roots `λ` of `χ / det ω_J` this says that the
roots of `s^{|J|} χ(μ/s)/det ω_J`, i.e. the `sλ`, reduce to `g, g, 0, …, 0`: it gives `v(λ) = −1` for two
roots and only `v(λ) > −1` for the others (`λ = s^{−1/2}` is allowed). The source (w2-a6.tex,
Lemma `lem:w2-polar`(b)) says `v(λ) ≥ 0` for the others, and the proof of Proposition `w2-planes`(c) needs
exactly that (the factors `λ(Y) + c`, `λ ≠ ℓ`, must be units). Added conjunct: `s² χ_i / det ω_J` is regular
for every `i ≤ |J|` (equivalent, given the rest, to the source's statement: by the Newton polygon, at most two
roots of valuation `−1` and the rest `≥ 0` gives `v(e_k) ≥ −2` for every elementary symmetric function `e_k`,
and conversely, see `S3.PV.roots_integral`).

**The frame.** The source's lemma is about `𝒰`, the span of the positive bundle, for every large `Q`; in the
tree that is `posPlane` at a twist `k` with a gap of length `⌈ηQ⌉` (the frame of `OrbitHyp`).
`PolarGap` states the lemma there, for every band `L ≥ 2m₃+1` (the source's `L > 3s`), every `dF`, `q₀`,
`η > 0`, every large admissible `Q` with all endpoints in `Q⁻¹ℤ` (`IK.QInt`; without it `𝒰 ⊆ H` is not
available) and every gap twist `k ≥ ηQ` with `𝒰 ≠ ⊥`. This is the form the field
`specialization` needs (the positive plane of the orbit input must be the same `𝒰`); `PolarPairV` is the
existential frame with the corrected conclusion, and implies `PolarPairE` (`polarPairE_of_V`).
-/

open MvPolynomial Matrix Circle

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- the substituted polynomial fields of `𝒰` -/
def polarFields (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) :
    Set (Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) :=
  {Y' | ∃ Y, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 ∧ Y' = subVecE Y}

/-- regular sections: in the `ℂ(s,v,t)`-span of the substituted fields, with regular entries -/
def RegSecE (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) : Prop :=
  Y' ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields 𝒰) ∧ ∀ a, ∃ g, RegRed (Y' a) g

/-- list sums -/
def usumE (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (l : Fin 3) : Kst m₁ m₂ m₃ :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), Y' a

/-- `z`, `x`, `s` in the projected chart -/
def zsE : Kst m₁ m₂ m₃ := algebraMap _ _ (polarSubE (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ))
def xsE : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃ := subVecE fun a => (X (some a) : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
def svE : Kst m₁ m₂ m₃ := algebraMap _ _ (X none : MvPolynomial (SV m₁ m₂ m₃) ℂ)

/-- `χ(μ) = det(μ ω_J − τ(Y')_J)` -/
def chiE (T : Trio m₁ m₂ m₃) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) :
    Polynomial (Kst m₁ m₂ m₃) :=
  (Matrix.of fun a b : J => Polynomial.C (contract (T.tauZ zsE) xsE a.1 b.1) * Polynomial.X -
    Polynomial.C (contract (T.tauZ zsE) Y' a.1 b.1)).det

/-- `ω_J` -/
def omJ (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) : Matrix J J (Kst m₁ m₂ m₃) :=
  fun a b => contract (T.tauZ zsE) xsE a.1 b.1

/-- **the polar pair at one subspace `𝒰`** (corrected: `v` projected to `E`, and the conjunct `hint`) -/
def PolarAt (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) : Prop :=
  -- (i)
  (∀ Y', RegSecE 𝒰 Y' → ∃ g : Kvt m₁ m₂ m₃, ∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) ∧
  -- (ii), (iii)
  ∃ Y', RegSecE 𝒰 Y' ∧ ∃ g : Kvt m₁ m₂ m₃, g ≠ 0 ∧ (∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) ∧
    ∃ J : Finset (Idx m₁ m₂ m₃),
      J.card = (contract (T.tauZ zsE) xsE).rank ∧ (omJ T J).det ≠ 0 ∧ 2 ≤ J.card ∧
      (∀ i ≤ J.card, RegRed (svE ^ (J.card - i) * (chiE T Y' J).coeff i / (omJ T J).det)
        ((Polynomial.X ^ (J.card - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
          Polynomial (Kvt m₁ m₂ m₃)).coeff i)) ∧
      -- the added conjunct (Statement finding 2)
      (∀ i ≤ J.card, ∃ g' : Kvt m₁ m₂ m₃, RegRed (svE ^ 2 * (chiE T Y' J).coeff i / (omJ T J).det) g')

/-- **B3.14, the common form** (section 3, orbit B3.15, cover section 4): the polar pair `PolarAt` at every gap twist
of the positive plane with GIVEN parameters `dF`, `L`, `q₀` (the frame of the `S3.Orb.PolarPairAt`),
for `Q` with all endpoints in `Q⁻¹ℤ` -/
def PolarAtGap (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (dF L q₀ : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
    ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt MM.T Q → ∀ k : ℕ, η * Q ≤ k →
      MM.T.GammaSpan Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
        MM.T.GammaSpan Rsp Q ![true, true, false] L dF k →
      MM.T.posPlane Rsp Q ![true, true, false] L dF k ≠ ⊥ →
      PolarAt MM.T Rsp (MM.T.posPlane Rsp Q ![true, true, false] L dF k)

/-- **B3.14 at every gap twist**, for every band `L ≥ 2m₃+1` (the source's frame) -/
def PolarGap (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → PolarAtGap MM Rsp dF L q₀

/-- for `q₀` divisible by a common denominator of the endpoints the premise `QInt` is automatic: the form of
`S3.Orb.PolarPairAt` (lean-s3orbit) with the conclusion `PolarAt` -/
theorem polarAtGap_noQInt {MM : MatchedMinimum m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {dF L q₀ : ℕ}
    (h : PolarAtGap MM Rsp dF L q₀) (hq : ∀ Q, Admissible q₀ Q → IK.QInt MM.T Q) :
    ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
      ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → ∀ k : ℕ, η * Q ≤ k →
        MM.T.GammaSpan Rsp Q ![true, true, false] L dF (k - ⌈η * Q⌉₊) =
          MM.T.GammaSpan Rsp Q ![true, true, false] L dF k →
        MM.T.posPlane Rsp Q ![true, true, false] L dF k ≠ ⊥ →
        PolarAt MM.T Rsp (MM.T.posPlane Rsp Q ![true, true, false] L dF k) := by
  intro η hη
  obtain ⟨Q₁, hQ⟩ := h η hη
  exact ⟨Q₁, fun Q _ h1 hA k hk hg hn => hQ Q h1 hA (hq Q hA) k hk hg hn⟩

/-- the multiples of a common denominator satisfy `QInt` -/
theorem qint_of_denom (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ D : ℕ, 0 < D ∧ ∀ q₀ Q : ℕ, D ∣ q₀ → Admissible q₀ Q → IK.QInt MM.T Q := by
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  exact ⟨D, hD, fun q₀ Q hq hA => hDQ Q (dvd_trans hq hA.2)⟩

/-- **B3.14, corrected, in existential frame** -/
def PolarPairV (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  ∃ (dF L q₀ Q₀ : ℕ) (η : ℝ), 0 < η ∧ 0 < q₀ ∧
    ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q → ∃ k : ℕ, η * Q ≤ k ∧
      PolarAt MM.T Rsp (MM.T.posPlane Rsp Q ![true, true, false] L dF k)

/-- `PolarPairV` implies `PolarPairE` -/
theorem polarPairE_of_V {MM : MatchedMinimum m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    (h : PolarPairV MM Rsp) : PolarPairE MM Rsp := by
  obtain ⟨dF, L, q₀, Q₀, η, hη, hq, H⟩ := h
  refine ⟨dF, L, q₀, Q₀, η, hη, hq, fun Q _ hQ hA => ?_⟩
  obtain ⟨k, hk, h1, Y', hY', g, hg, hs, J, hJ, hdet, h2, hc, -⟩ := H Q hQ hA
  exact ⟨k, hk, h1, Y', hY', g, hg, hs, J, hJ, hdet, h2, hc⟩

/-- `PolarGap` and a positive plane with a gap (the orbit input `PosActiveCore`) give `PolarPairV` -/
theorem polarPairV_of_gap {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hP : PolarGap MM S3.Rsp) (hc : PosActiveCore MM S3 ED Δ) :
    PolarPairV MM S3.Rsp := by
  obtain ⟨dF, L, q₀, Q₀, η, hη, hq, hL, -, -, H⟩ := hc
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  obtain ⟨Q₁, hQ₁⟩ := hP dF L q₀ hq hL η hη
  refine ⟨dF, L, q₀ * D, max Q₀ Q₁, η, hη, Nat.mul_pos hq hD, fun Q _ hQ hA => ?_⟩
  have hA' : Admissible q₀ Q := ⟨hA.1, dvd_trans (dvd_mul_right _ _) hA.2⟩
  obtain ⟨k, hk, hgap, hne, -⟩ := H Q (le_trans (le_max_left _ _) hQ) hA'
  exact ⟨k, hk, hQ₁ Q (le_trans (le_max_right _ _) hQ) hA' (hDQ Q (dvd_trans (dvd_mul_left _ _) hA.2)) k hk
    hgap hne⟩

end S3
