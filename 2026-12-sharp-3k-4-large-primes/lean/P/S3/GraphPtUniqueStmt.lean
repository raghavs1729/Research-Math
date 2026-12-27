import P.S3.GraphPtStmt

/-!
# S3/GraphPtUniqueStmt — B3.16 at points, the uniqueness clause of `prop:w2-tri` (iii) (statement)

Source: w2-a7.tex l.196–206 (the joint operators at `x = Z_t(y + w)`), with the factor identity of U18/B3.10
(`EigenData.factor`). Consumer: `Circle.S45.TG.GraphEigenAll` (TanGraphChartStmt.lean): "`s₀` is
the only `s` with `d_s ≥ 1` and `Lam_s(Z_t y) = 0`".

**Statement finding**. The uniqueness is NOT true at every decomposition point: it is
equivalent to a first-order nondegeneracy of the pencil `β ↦ L_t(y + β w) = L_t(y) + β L_t(w)` at `β = 0`.
Reason: `y` and `w` lie in the kernel at `x` for every `w ∈ K_y` (alternation), so `g_β = Z_t(y + β w)` is a
kernel vector at `p` and `Lam_s(g_β) = a_s + β b_s`, `a_s = Lam_s(Z_t y)`. The factor identity at `p` reads, for
every `J` with `|J| = 2r`: `det_J L_t(y + β w) = (unit) · det ω_J(p) · ∏_s (a_s + β b_s)^{2 d_s}`. Two distinct
indices with `d ≥ 1` and `a_s = 0` make every principal `2r`-minor of the pencil divisible by `β⁴`. So the
hypothesis `PencilNondeg` (some principal `2r`-minor of the pencil is not divisible by `β⁴`) is exactly what the
uniqueness needs; it holds when `τ(t)(w, u₁, u₂) ≠ 0` for some `u₁, u₂ ∈ K_y` (B3.5: `τ = ρ det(ν, ν, ν)` on `K_y`,
`ρ ≠ 0`, `ν(w) ≠ 0`), a condition on the graph point `(t, v)` and the direction `w`, not implied by `cZ(x) ≠ 0`.
The statement does not mention `sℓ`, `GraphPolar` or the rank at `x`.
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- the principal `J`-minor of the pencil `L_t(y) + β L_t(w)`, a polynomial in `β` -/
def pencilDet (T : Trio m₁ m₂ m₃) (t : ℂ) (y w : Idx m₁ m₂ m₃ → ℂ) (J : Finset (Idx m₁ m₂ m₃)) :
    Polynomial ℂ :=
  (Matrix.of fun a b : J =>
    Polynomial.C (T.Lt t y a.1 b.1) + Polynomial.X * Polynomial.C (T.Lt t w a.1 b.1)).det

/-- first-order nondegeneracy of the pencil at `β = 0` -/
def PencilNondeg (T : Trio m₁ m₂ m₃) (t : ℂ) (y w : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∃ J : Finset (Idx m₁ m₂ m₃), J.card = twoR T ∧ ¬ (Polynomial.X ^ 4 ∣ pencilDet T t y w J)

/-- **the uniqueness clause of B3.16 at points**: at most one index with `d ≥ 1` vanishes at `Z_t y` -/
def GraphPtUnique (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker MM.T t v →
      PencilNondeg MM.T t (G.y t v) w →
      MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptOf MM.T t (G.y t v + w)) Lam →
        ∀ s s', 1 ≤ ED.d s → 1 ≤ ED.d s' →
          ∑ a, Lam s a * Zt MM.T t (G.y t v) a = 0 → ∑ a, Lam s' a * Zt MM.T t (G.y t v) a = 0 → s = s'

end S3.GPt
