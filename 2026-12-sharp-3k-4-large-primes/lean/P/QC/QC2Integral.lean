import P.QC.QC2Resp

/-!
# QC/QC2Integral — the statement of `lem:w3-integral` (frozen for the quarter reduction; NOT proved here yet)

Source: `w3-orbit.tex` Lemma `lem:w3-integral` (l.188–205): for every place of a finite Galois extension `𝖫` of
`𝗄(T)` (`𝗄 = ℂ(P)`) containing the eigenforms, over a point of `ℙ¹_𝗄`, every local section `h` of `ℋ_Q` at that
point and every inactive `λ`, `λ(h)` is integral at that place.

Encoding (`QuarterIntegral`):
* `𝗄(T)` is `FT = Frac ℂ(P)[T, T⁻¹]`; the substitution `z = T^Q`, `x = G(T)ᵗP` is `psiK QM Q hG : ℂ(z,x) → FT`
  (`QC2Resp`); `𝖫` is replaced by the algebraic closure `FT̄` and the eigenforms are carried by ANY embedding
  `ψb : K̄ → FT̄` extending `psiK` (the inactive set is Galois stable, so the choice does not matter);
* a place over a point of `ℙ¹_𝗄` is any valuation `v` of `FT̄` trivial on the constants `𝗄` (`v(c) ≤ 1`, `c ∈ ℂ(P)`);
* a local section of `ℋ_Q` at that place is a vector `h` of the substituted span of `H` whose coordinates are integral
  in the frame of `𝒟`: `v(h_α) ≤ max(v(T)^{B_α}, v(T)^{E_α})`, `B_α = ⌈Q b_α⌉`, `E_α = ⌊Q e_α⌋` (order `≥ B_α` at
  `0`, `≥ −E_α` at `∞`, regular elsewhere; `ℋ_Q` is saturated, so its local sections are exactly these);
* inactive: `s ∉ galOrbit ED i₀` for the polar eigenform `i₀` (`d = 1`, `IsPolarOn`), all `d ≥ 1`;
* for all large admissible `Q`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QC2

/-- **`lem:w3-integral`** (statement) -/
def QuarterIntegral : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → IsPolarOn ED (Hgen QM.T) i₀ →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q → ∀ hG : (∀ l, QC.ListGrid QM Q l),
      ∀ ψb : Kbar m₁ m₂ m₃ →+* AlgebraicClosure (FT m₁ m₂ m₃),
      (∀ y : Kzx m₁ m₂ m₃, ψb (algebraMap _ (Kbar m₁ m₂ m₃) y) =
        algebraMap (FT m₁ m₂ m₃) _ (psiK QM Q hG y)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ),
      (∀ c : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _
        (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.C c))) ≤ 1) →
      ∀ h ∈ substSpan (psiK QM Q hG) (Hgen QM.T),
      (∀ a : Idx m₁ m₂ m₃,
        v (algebraMap (FT m₁ m₂ m₃) _ (h a)) ≤
          max (v (algebraMap (FT m₁ m₂ m₃) _ (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
                (LaurentPolynomial.T 1))) ^ (⌈(Q : ℝ) * QM.T.startOf a⌉ : ℤ))
              (v (algebraMap (FT m₁ m₂ m₃) _ (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
                (LaurentPolynomial.T 1))) ^ (⌊(Q : ℝ) * QM.T.endOf a⌋ : ℤ))) →
      ∀ s : Fin ED.n, s ∉ galOrbit ED i₀ →
        v (∑ a, algebraMap (FT m₁ m₂ m₃) _ (h a) *
          ψb (ED.lam s (fun b => if a = b then 1 else 0))) ≤ 1

end Circle.QC2
