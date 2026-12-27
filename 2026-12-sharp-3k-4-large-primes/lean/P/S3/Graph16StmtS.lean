import P.S3.Graph16Stmt

/-!
# S3/Graph16StmtS — the right inverse keeping the list sums of the `v`-part

the statement finding (Pt3GraphR.lean): its proof of the open-set chart needs the right
inverse to keep the list sums of the `v`-part of `q` (`RightInvAtS`). `ChartNearZeroRS`, `GraphChartCRS`,
`GraphInput2CRS`: `ChartNearZeroR`, `GraphChartCR`, `GraphInput2CR` with `RightInvAtS` in place of `RightInvAt`.
-/

open MvPolynomial Matrix Circle S3 S3.PV Filter Topology

noncomputable section

namespace S3.G16

variable {m₁ m₂ m₃ : ℕ}

/-- holomorphic right inverse of `vc` at fixed `s` keeping the list sums of the `v`-part (the statement
finding: the form its proof of the open-set chart uses) -/
def RightInvAtS (N : Set (SV m₁ m₂ m₃ → ℂ)) (vc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ q ∈ N, q none ≠ 0 → ∃ ε > 0, ∃ q' : (Idx m₁ m₂ m₃ → ℂ) → SV m₁ m₂ m₃ → ℂ,
    DifferentiableOn ℂ q' (Metric.ball (vc q) ε) ∧ q' (vc q) = q ∧
    ∀ v' ∈ Metric.ball (vc q) ε, (∀ l, listSum l v' = 0) → q' v' ∈ N ∧ q' v' none = q none ∧ vc (q' v') = v' ∧
      ∀ l, listSum l (fun b => q' v' (some (Sum.inl b))) = listSum l (fun b => q (some (Sum.inl b)))

theorem RightInvAtS.toRightInvAt {N : Set (SV m₁ m₂ m₃ → ℂ)} {vc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (h : RightInvAtS N vc) : RightInvAt N vc := by
  intro q hq hs
  obtain ⟨ε, hε, q', h1, h2, h3⟩ := h q hq hs
  exact ⟨ε, hε, q', h1, h2, fun v' hv' hz => ⟨(h3 v' hv' hz).1, (h3 v' hv' hz).2.1, (h3 v' hv' hz).2.2.1⟩⟩

/-- **`ChartNearZero` with the right inverse at fixed `s`** -/
def ChartNearZeroRS (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ, ∃ βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧ ContinuousOn βc N ∧
        vc (baseQ vt) = wOf vt ∧ wc (baseQ vt) = 0 ∧ βc (baseQ vt) = pOf T vt + (fun l => Rsp.F l (wOf vt)) ∧
        RightInvAtS N vc ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, polarPt q (some a) =
            Zt T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          ∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i = q none * βc q i

theorem ChartNearZeroRS.toChartNearZeroR {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (h : ChartNearZeroRS T Rsp G) : ChartNearZeroR T Rsp G := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun vt hvt hρ => ?_⟩
  obtain ⟨N, hN, vc, wc, βc, h1, h2, h3, h4, h5, h6, hR, h7⟩ := h vt hvt hρ
  exact ⟨N, hN, vc, wc, βc, h1, h2, h3, h4, h5, h6, hR.toRightInvAt, h7⟩

/-- **B3.16, chart form, corrected, with the right inverse at fixed `s`** -/
def GraphChartCRS (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) :
    Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, MvPolynomial.eval vt c ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
      ∃ N ∈ 𝓝 (baseQ vt), ∃ vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ,
        DifferentiableOn ℂ vc N ∧ DifferentiableOn ℂ wc N ∧
        vc (baseQ vt) = wOf vt ∧ wc (baseQ vt) = 0 ∧ RightInvAtS N vc ∧
        ∀ q ∈ N, q none ≠ 0 →
          G.Pt (Complex.log (1 + q none)) (vc q) ∧
          wc q ∈ G.Kker MM.T (Complex.log (1 + q none)) (vc q) ∧
          (∀ a, polarPt q (some a) =
            Zt MM.T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) a) ∧
          (∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i ≠ 0) ∧
          (MvPolynomial.eval (polarPt q) cZ ≠ 0 →
            (∀ h, MM.T.Lt (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) *ᵥ h = 0 ↔
              ∃ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) (vc q), ∃ c : ℂ, h = h₀ + c • wc q) ∧
            ∀ Lam, BranchVal ED (polarPt q) Lam →
              ∃ s₀ ∈ O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 MM.T (Complex.log (1 + q none)) (vc q), ∀ c : ℂ,
                ∑ a, Lam s₀ a * Zt MM.T (Complex.log (1 + q none)) (h₀ + c • wc q) a = c)

theorem GraphChartCRS.toGraphChartCR {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {sℓ : Fin ED.n} (h : GraphChartCRS MM S3 ED sℓ) : GraphChartCR MM S3 ED sℓ := by
  intro G hG hS
  obtain ⟨cZ, hcZ, c, hc, h⟩ := h G hG hS
  refine ⟨cZ, hcZ, c, hc, fun vt hvt hρ => ?_⟩
  obtain ⟨N, hN, vc, wc, h1, h2, h3, h4, hR, h5⟩ := h vt hvt hρ
  exact ⟨N, hN, vc, wc, h1, h2, h3, h4, hR.toRightInvAt, h5⟩

/-- **B3.16, both forms with the same index, with the list-sum-keeping right inverse** -/
def GraphInput2CRS : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∃ sℓ, O15.GraphPolar MM.T S3.Rsp ED sℓ ∧ GraphChartCRS MM S3 ED sℓ

end S3.G16
