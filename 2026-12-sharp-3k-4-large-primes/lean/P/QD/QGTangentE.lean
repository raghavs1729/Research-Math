import P.QD.NormBridge
import P.S45.TangentE

/-!
# QD/QGTangentE — `QuarterTangentEInput` (B4.7 (d) at the quarter) from three quarter inputs

Port of section 4's `S45.tangentE_of` (`P/S45/TangentE.lean`, copied unchanged from the section 4 cover block) to
the quarter (Theorem B', `N = 4`).

Source: w2-a7.tex l.533–560 (`lem:w2-tangdiv` (a), (b), (c) with proofs), transferred to the quarter by w3-norm.tex
l.21–41 (`lem:w3-Zprops`, last sentence: in (b) only (c) of `lem:w3-Zprops` and (a) of `lem:w2-tangdiv` are used; in
(c) "a regular local kernel field with values in `𝒰` whose sums reduce to `gr`, `g ≠ 0`"), that field being
w3-orbit.tex l.265–286 (`lem:w3-response`, = `prop:w3-orbit` (iii)), with `r` of l.120–123 (`lem:w3-polar` (a)).

Proved here: `quarterTangentE_of : QuarterTangentGraphInput → QuarterActiveGraphInput → QuarterPolarEInput →
QuarterTangentEInput`. The three inputs are section 4's `TangentGraphInput`, `ActiveGraphInput`, `PolarE` with
`MM.T` replaced by `QM.T`, `IsPositiveActive` by `IsQuarterActive`, and the positive plane by `𝒰 = quarterU ED Δ`
(which is fixed by `ED`, `Δ`: no existential over planes).

The deduction is section 4's word for word: the product formula on `H` (`tangent_b_core`, which needs only `Δ ≠ ∅`,
true for an orbit), exponents zero on `Δ` (the two graph inputs), invariance under `x ↦ x + Σ c_j Y_j` for the
polynomial fields of `𝒰` (`evalAt_add_eq`, `aeval_gvec`, which need only `𝒰 ≤ H` and `active 𝒰 = Δ`), extension to
the `ℂ(s,y,t)`-span, reduction at `s = 0`, and the lowest-order argument (`polar_alg`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45 S45.PA

variable {m₁ m₂ m₃ : ℕ}

/-- **quarter B4.7 (a)** (w2-a7.tex l.541–550, proof of `lem:w2-tangdiv` (a), via w3-norm.tex l.21–41): a tangent
irreducible primitive `D` involving `x` does not vanish identically on the focal graph. Section 4's
`TangentGraphInput` with `QM.T` for `MM.T`. -/
def QTangentGraph (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, Irreducible D → LaurentPrimitive D → (∃ a, some a ∈ D.vars) →
    Tangent ED Δ D → ∃ pt ∈ S3.G.graphPoints QM.T, evalZX pt D ≠ 0

/-- **quarter graph step of B4.7 (b)** (w2-a7.tex l.550–553: "If `Δ` occurred, then `Π(z,y) = 0` at generic graph
points, as `ℓ(y) = 0`"; at the quarter `ℓ ∈ Δ` by `prop:w3-orbit` (iv), w3-norm.tex l.47–52). Section 4's
`ActiveGraphInput` with `QM.T` for `MM.T`. -/
def QActiveGraph (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∀ (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : Fin ED.n → ℕ),
    (∀ h ∈ Hgen QM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) =
      polyBar D * ∏ s, ED.lam s (toBar h) ^ n s) →
    (∃ s ∈ Δ, n s ≠ 0) → ∀ pt ∈ S3.G.graphPoints QM.T, evalZX pt D = 0

/-- **the quarter polar field on `E`** (w3-orbit.tex l.265–286, `lem:w3-response` = `prop:w3-orbit` (iii): a kernel
field with values in `𝒰`, regular at `s = 0`, whose sums reduce to `g r`, `g ≠ 0`; `r_l = t_l + α_l(v)` by
`lem:w3-polar` (a), l.120–123). Section 4's `PolarE` with `𝒰 = quarterU ED Δ` in place of a positive plane; same
cleared form: `W` polynomial in `(s, y, t)` in the `ℂ(s,y,t)`-span of the substituted polynomial fields `Y_j` of
`𝒰` (`polarSubE`: `z = 1 + s`, `x_a = (E y)_a + s t_l e_l(a)`), with list sums at `s = 0` equal to
`(t_l + γ_l/δ) · G`, `G ≠ 0`, `γ_l/δ` free of `t`. -/
def QPolarE {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (k : ℕ) (Yj : Fin k → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    (∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yj j a)) ∈ quarterU ED Δ) ∧
    ∃ (φ : Fin k → Kst m₁ m₂ m₃) (W : Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ),
      (∀ a, algebraMap _ (Kst m₁ m₂ m₃) (W a) =
        ∑ j, φ j * algebraMap _ (Kst m₁ m₂ m₃) (polarSubE (Yj j a))) ∧
      ∃ (G : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (δ : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
        (γ : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ), G ≠ 0 ∧ δ ≠ 0 ∧
        ∀ l, rename Sum.inl δ *
            ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), red0 (W a) =
          (rename Sum.inl δ * X (Sum.inr l) + rename Sum.inl (γ l)) * G

/-- named input: `QTangentGraph` at every active quarter orbit -/
def QuarterTangentGraphInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → QTangentGraph QM S3 ED Δ

/-- named input: `QActiveGraph` at every active quarter orbit -/
def QuarterActiveGraphInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → QActiveGraph QM S3 ED Δ

/-- named input: `QPolarE` at every active quarter orbit -/
def QuarterPolarEInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → QPolarE ED Δ

/-- quarter B4.7 (b): product formula on `H` with exponents zero on `Δ` -/
theorem quarter_tangent_b (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (hA : QTangentGraph QM S3 ED Δ) (hL : QActiveGraph QM S3 ED Δ)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hD : Irreducible D) (hDp : LaurentPrimitive D)
    (hDx : ∃ a, some a ∈ D.vars) (htan : Tangent ED Δ D) :
    ∃ n : Fin ED.n → ℕ, (∀ s ∈ Δ, n s = 0) ∧ ∀ h ∈ Hgen QM.T,
      algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) = polyBar D * ∏ s, ED.lam s (toBar h) ^ n s := by
  obtain ⟨v, hv⟩ := exists_padicExt_D hD hDx
  have hne : Δ.Nonempty := by
    obtain ⟨s, hs⟩ := hΔ.1.1
    exact ⟨s, hs⟩
  have hdvd := dvd_of_tangent ED Δ hne hD hv (htan v hv)
  have hhom : ∃ δ : ℕ, ∀ c ∈ D.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = δ := by
    refine homogX_of_dvd_euler hD.ne_zero ?_
    have := hdvd (fun a => X (some a)) (x_mem_Hgen' QM.T)
    simpa only [eulerX, mul_comm] using this
  obtain ⟨n, hn⟩ := tangent_b_core ED D hdvd hD.ne_zero hhom
  refine ⟨n, ?_, hn⟩
  by_contra hc
  push Not at hc
  obtain ⟨pt, hpt, hne⟩ := hA D hD hDp hDx htan
  exact hne (hL D n hn hc pt hpt)

/-- **`QuarterTangentEInput` (B4.7 (d) at the quarter) from the three quarter inputs**, per orbit -/
theorem quarter_tangentE_at (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (hA : QTangentGraph QM S3 ED Δ) (hL : QActiveGraph QM S3 ED Δ) (hP : QPolarE ED Δ)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hD : Irreducible D) (hDp : LaurentPrimitive D)
    (hDx : ∃ a, some a ∈ D.vars) (htan : Tangent ED Δ D) : aeval genE (atOne D) ≠ 0 := by
  intro h0
  obtain ⟨n, hnΔ, hn⟩ := quarter_tangent_b QM S3 ED Δ hΔ hA hL D hD hDp hDx htan
  obtain ⟨k, Yj, hYj, φ, W, hW, G, δ, γ, hG, hδ, hsum⟩ := hP
  have hS1 := evalAt_add_eq ED Δ (quarterU ED Δ) (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1 (x_mem_Hgen QM.T) D n hn
    hnΔ
  have hPI := aeval_gvec Yj (quarterU ED Δ) hYj D hS1
  have hRR := RRpoly_eq_zero Yj φ W hW D hPI
  have hE := aeval_Eop_yv_of_genE h0
  exact polar_alg (atOne D) (atOne_ne_zero hDp) hE (fun a => red0 (W a)) G hG δ hδ γ hsum
    (reduce_RR W D hRR hE)

/-- **`QuarterTangentEInput`, exactly the form `QD.cover_final` consumes**, from the three quarter inputs -/
theorem quarterTangentE_of (hA : QuarterTangentGraphInput) (hL : QuarterActiveGraphInput)
    (hP : QuarterPolarEInput) : QuarterTangentEInput := by
  intro m₁ m₂ m₃ QM S3 ED Δ hΔ D hD hDp hDx htan
  exact quarter_tangentE_at QM S3 ED Δ hΔ (hA QM S3 ED Δ hΔ) (hL QM S3 ED Δ hΔ) (hP QM S3 ED Δ hΔ) D hD hDp hDx htan

end Circle.QD
