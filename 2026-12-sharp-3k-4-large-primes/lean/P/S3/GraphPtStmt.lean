import P.S3.Graph16Stmt

/-!
# S3/GraphPtStmt — B3.16 at points: the canonical universal form

Source: w2-a6.tex l.983–1007 (proof of `prop:w2-planes`, "An eigenform in the graph chart") and w2-a7.tex
l.198–206 ("The kernel and the joint operators at `x`": for `g' = g₀ + β w`, the joint operator is `β` on `K/H_x`).

**`GraphPt MM S3 ED sℓ`** (universal in the decomposition): for every focal chart `G` there is a nonzero polynomial
`cZ` in `(z, x)` such that for EVERY graph point `y = y(t, v)` (`G.Pt t v`) and EVERY `w ∈ K_y` with all
`ν(w)_i ≠ 0` and `ker L_t(y + w) = H₀ ⊕ ℂ w` (maximal rank at `x`), at the point `p = (e^t, Z_t (y + w))`, if
`cZ(p) ≠ 0`, then for every system `Lam` of values at `p` of the coefficients of the eigenforms compatible with
all polynomial relations over `K̄` (`S3.G16.BranchVal`), ONE index `s₀` of the Galois orbit of `sℓ` has
`Lam_{s₀}(Z_t (h₀ + β w)) = β` for all `h₀ ∈ H₀`, `β ∈ ℂ`.

No decomposition is chosen: at a fixed `x` the statement holds for the whole family of decompositions
`x = Z_t (y + w)`. It implies the eigenform clause of `S3.G16.GraphChart` (for its own `vc`, `wc`):
`graphChart_clause_of_graphPt`.

**`GraphPtInput`**: `GraphPt` for every `MM`, `S3`, `ED` with all `d ≥ 1` and every `sℓ` with
`GraphPolar MM.T S3.Rsp ED sℓ` (the graph eigenform of Form 1). The hypothesis "all `d ≥ 1`" is needed in this
phrasing: an index with `d = 0` is not constrained by `EigenData.factor` and can satisfy `GraphPolar` without being
an eigenform (`λ_{sℓ} + λ_a − λ_b` with `λ_a`, `λ_b` not polar).
-/

open MvPolynomial Matrix Circle S3 S3.PV

noncomputable section

namespace S3.GPt

variable {m₁ m₂ m₃ : ℕ}

/-- the point `(z, x) = (e^t, Z_t h)` of `ℂ^{ZX}` -/
def ptOf (T : Trio m₁ m₂ m₃) (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → ℂ :=
  fun o => Option.elim o (Complex.exp t) (G16.Zt T t h)

/-- **B3.16 at points, canonical universal form**: see the module docstring -/
def GraphPt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → G16.ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker MM.T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, MM.T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 MM.T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, G16.BranchVal ED (ptOf MM.T t (G.y t v + w)) Lam →
        ∃ s₀ ∈ O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
          ∑ a, Lam s₀ a * G16.Zt MM.T t (h₀ + β • w) a = β

/-- **B3.16 at points, for every trio with section 3 data and the graph eigenform of Form 1** -/
def GraphPtInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, O15.GraphPolar MM.T S3.Rsp ED sℓ → GraphPt MM S3 ED sℓ

/-- the eigenform clause of `S3.G16.GraphChart` at a point `q` of its chart, for its decomposition `vc q`, `wc q`,
from the universal form -/
theorem graphChart_clause_of_graphPt {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {sℓ : Fin ED.n} (h : GraphPt MM S3 ED sℓ) (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChart MM.T S3.Rsp G)
    (hsep : G16.ChartSep G) :
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∀ (q : SV m₁ m₂ m₃ → ℂ) (vc wc : Idx m₁ m₂ m₃ → ℂ),
        Complex.exp (Complex.log (1 + q none)) = G16.polarPt q none →
        G.Pt (Complex.log (1 + q none)) vc → wc ∈ G.Kker MM.T (Complex.log (1 + q none)) vc →
        (∀ a, G16.polarPt q (some a) =
          G16.Zt MM.T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) vc + wc) a) →
        (∀ i, G.nu (Complex.log (1 + q none)) vc wc i ≠ 0) →
        (∀ h, MM.T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) vc + wc) *ᵥ h = 0 ↔
          ∃ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) vc, ∃ c : ℂ, h = h₀ + c • wc) →
        MvPolynomial.eval (G16.polarPt q) cZ ≠ 0 → ∀ Lam, G16.BranchVal ED (G16.polarPt q) Lam →
          ∃ s₀ ∈ O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) vc, ∀ c : ℂ,
            ∑ a, Lam s₀ a * G16.Zt MM.T (Complex.log (1 + q none)) (h₀ + c • wc) a = c := by
  obtain ⟨cZ, hcZ, hpt⟩ := h G hG hsep
  refine ⟨cZ, hcZ, fun q vc wc hz hP hw hx hnu hker hc Lam hLam => ?_⟩
  have hp : ptOf MM.T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) vc + wc) = G16.polarPt q := by
    funext o
    rcases o with _ | a
    · exact hz
    · exact (hx a).symm
  exact hpt _ vc wc hP hw hnu hker (by rw [hp]; exact hc) Lam (by rw [hp]; exact hLam)

end S3.GPt
