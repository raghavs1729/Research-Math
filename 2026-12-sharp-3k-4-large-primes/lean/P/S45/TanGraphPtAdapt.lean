import P.S45.TanGraphPad

/-!
# S45/TanGraphPtAdapt — `GraphEigenAll` from the universal B3.16 at points and `GraphPtUnique`

`S3.GPt.GraphPt MM S3 ED sℓ` (`P/S3/GraphPtStmt.lean`) is copied here as `GraphPtAt MM S3 ED Δ`, word for word except:
`O15.orbitSet ED sℓ` is replaced by a set `Δ`; `G16.Zt`, `G16.BranchVal`, `G16.ChartSep` by the verbatim copies
`zt` (TanGraphChartStmt), `BranchVal` (TanGraphChartStmt), `ChartSepC` (here); `ptOf T t h` by
`ptZX (exp t, zt T t h)` (definitionally the same function). So `GraphPt MM S3 ED sℓ` is `GraphPtAt MM S3 ED
(orbitSet ED sℓ)`, and `GraphPtAt` is monotone in `Δ`. Wiring from `GraphPtInput` (needs all `d ≥ 1`, given by
`GraphEigenInputD`, and `GraphPolar sℓ`): a graph eigenform `sℓ` of Form 1 with `orbitSet ED sℓ ⊆ Δ` at the
positive active orbit (B3.17 / `prop:w2-orbit`, `ℓ ∈ Δ`).

* `GraphPtUnique MM S3 ED` (**named, new**): prop:w2-tri (iii), w2-a7.tex l.190–193 ("every other joint eigenform
  has `λ(y) = 1/(1 + μ) ≠ 0`"; "`λ ≠ ℓ` as `λ(y) ≠ 0 = ℓ(y)`"): at the points of `GraphPt` (same hypotheses, off a
  nonzero polynomial `cU`), at most one index `s` with `d_s ≥ 1` has `Lam_s(Z_t y) = 0`.
* `MaxRankGen MM S3` (**named side fact**): off a nonzero polynomial, the kernel at `x = Z_t (y + w)` is
  `H₀ ⊕ ℂ w` (w2-a7.tex l.198–206, "The kernel and the joint operators at `x`"). It is a hypothesis of `GraphPt`.
* `ChartSepC S3.G` (side fact): B3.3–B3.4 product structure, `S3.G.p t v l` depends only on list `l` of `v`
  (a hypothesis of `GraphPt`).
* `graphEigenAll_of`: `GraphPtAt MM S3 ED Δ`, `GraphPtUnique`, `ChartSepC S3.G`, `MaxRankGen`, `Δ ⊆ {d ≥ 1}` ⇒
  `GraphEigenAll MM S3 ED Δ`. Existence: `Lam_{s₀}(Z w) = 1` (`h₀ = 0`, `β = 1`) and `Lam_{s₀}(Z (y + w)) = 1`
  (`at_x`, through `BranchVal`).
* `graphEigenInputD_of`, `tangentGraphInput_all_pt`: the input forms and the consumers' `TangentGraphInput` from
  `ChartBaseInput` and these.
-/

open MvPolynomial Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- verbatim copy of `S3.G16.ChartSep` (P/S3/Graph16Stmt.lean) -/
def ChartSepC (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
    v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
    (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l

/-- `S3.GPt.GraphPt MM S3 ED sℓ` with `Δ` in place of `O15.orbitSet ED sℓ` (see the module docstring) -/
def GraphPtAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (Δ : Set (Fin ED.n)) :
    Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSepC G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker MM.T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, MM.T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 MM.T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (ptZX (Complex.exp t, zt MM.T t (G.y t v + w))) cZ ≠ 0 →
      ∀ Lam, BranchVal ED (ptZX (Complex.exp t, zt MM.T t (G.y t v + w))) Lam →
        ∃ s₀ ∈ Δ, ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
          ∑ a, Lam s₀ a * zt MM.T t (h₀ + β • w) a = β

/-- **named input (prop:w2-tri (iii), w2-a7.tex l.190–193)**: at the points of `GraphPt`, at most one index with
`d ≥ 1` vanishes at the graph point `Z_t y` -/
def GraphPtUnique (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSepC G →
  ∃ cU : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cU ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker MM.T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, MM.T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 MM.T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (ptZX (Complex.exp t, zt MM.T t (G.y t v + w))) cU ≠ 0 →
      ∀ Lam, BranchVal ED (ptZX (Complex.exp t, zt MM.T t (G.y t v + w))) Lam →
        ∀ s s', 1 ≤ ED.d s → 1 ≤ ED.d s' →
          ∑ a, Lam s a * zt MM.T t (G.y t v) a = 0 → ∑ a, Lam s' a * zt MM.T t (G.y t v) a = 0 → s = s'

/-- **named side fact (w2-a7.tex l.198–206)**: off a nonzero polynomial, the kernel at `Z_t (y + w)` is
`H₀ ⊕ ℂ w` -/
def MaxRankGen (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∃ cR : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cR ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), S3.G.Pt t v → w ∈ S3.G.Kker MM.T t v → (∀ i, S3.G.nu t v w i ≠ 0) →
      MvPolynomial.eval (ptZX (Complex.exp t, zt MM.T t (S3.G.y t v + w))) cR ≠ 0 →
      ∀ h, MM.T.Lt t (S3.G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ S3.G.H0 MM.T t v, ∃ c : ℂ, h = h₀ + c • w

/-- `λ_s(x) = 1` at a point, through `BranchVal` -/
theorem branchVal_at_x {T : Trio m₁ m₂ m₃} (ED : EigenData T) {p : ZX m₁ m₂ m₃ → ℂ}
    {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ} (hL : BranchVal ED p Lam) (s : Fin ED.n) :
    ∑ a, Lam s a * p (some a) = 1 := by
  classical
  set Q : MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ :=
    ∑ a, X (Sum.inr (s, a)) * X (Sum.inl (some a)) - 1
  have hQ : aeval (eigVals ED) Q = 0 := by
    simp only [Q, map_sub, map_sum, map_mul, aeval_X, map_one, eigVals, Sum.elim_inr, Sum.elim_inl]
    rw [sub_eq_zero]
    have h1 := ED.at_x s
    rw [lam_expand (ED.lam s)] at h1
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h1
    rw [mul_comm]
    rfl
  have := hL Q hQ
  simp only [Q, map_sub, map_sum, map_mul, eval_X, map_one, Sum.elim_inr, Sum.elim_inl, sub_eq_zero] at this
  exact this

/-- **the adapter** -/
theorem graphEigenAll_of {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hP : GraphPtAt MM S3 ED ↑Δ) (hU : GraphPtUnique MM S3 ED)
    (hsep : ChartSepC S3.G) (hR : MaxRankGen MM S3) (hΔd : ∀ s ∈ Δ, 1 ≤ ED.d s) :
    GraphEigenAll MM S3 ED Δ := by
  classical
  obtain ⟨cZ, hcZ, HP⟩ := hP S3.G S3.hG hsep
  obtain ⟨cU, hcU, HU⟩ := hU S3.G S3.hG hsep
  obtain ⟨cR, hcR, HR⟩ := hR
  have hpt0 : S3.G.Pt (S3.G.ε / 2 : ℝ) S3.G.v₀ := by
    have hε := S3.hG.2.1
    refine ⟨?_, ?_, S3.hG.1, by rw [sub_self, norm_zero]; exact S3.hG.2.2.1⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  refine ⟨Set.univ, isOpen_univ, ⟨(((S3.G.ε / 2 : ℝ) : ℂ), S3.G.v₀), Set.mem_univ _, hpt0⟩, 1, one_pos, cZ * cU * cR,
    mul_ne_zero (mul_ne_zero hcZ hcU) hcR, ?_⟩
  intro t v _ hPt w hw _ hν hc Lam hL
  rw [map_mul, map_mul] at hc
  have hcZ' := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcU' := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcR' := right_ne_zero_of_mul hc
  have hmax := HR t v w hPt hw hν hcR'
  obtain ⟨s₀, hs₀, hval⟩ := HP t v w hPt hw hν hmax hcZ' Lam hL
  have h0 : (0 : Idx m₁ m₂ m₃ → ℂ) ∈ S3.G.H0 MM.T t v := by
    refine ⟨?_, ?_⟩
    · show MM.T.Lt t (S3.G.y t v) *ᵥ 0 = 0
      exact mulVec_zero _
    · show S3.G.nu t v 0 = 0
      have := nu_smul S3.G t v 0 0
      simpa using this
  have hw1 := hval 0 h0 1
  rw [zero_add, one_smul] at hw1
  have hx1 := branchVal_at_x ED hL s₀
  have hy : ∑ a, Lam s₀ a * zt MM.T t (S3.G.y t v) a = 0 := by
    have e : ∀ a, (ptZX (Complex.exp t, zt MM.T t (S3.G.y t v + w))) (some a) =
        zt MM.T t (S3.G.y t v) a + zt MM.T t w a := fun a => by
      show zt MM.T t (S3.G.y t v + w) a = _
      rw [zt_add]; rfl
    simp only [e, mul_add, Finset.sum_add_distrib] at hx1
    linear_combination hx1 - hw1
  refine ⟨s₀, hs₀, hy, fun s hs hsy => ?_⟩
  exact HU t v w hPt hw hν hmax hcU' Lam hL s s₀ hs (hΔd s₀ hs₀) hsy hy

/-- the input `GraphEigenInputD` from the input forms of `GraphPtAt` (wired from `GraphPtInput`), `GraphPtUnique` and
the side facts -/
theorem graphEigenInputD_of
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsPositiveActive MM S3 ED Δ → GraphPtAt MM S3 ED ↑Δ)
    (hU : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → GraphPtUnique MM S3 ED)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartSepC S3.G)
    (hR : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), MaxRankGen MM S3) :
    GraphEigenInputD := by
  intro _ _ m₁ m₂ m₃ MM S3 ED Δ _ hd hΔ
  exact graphEigenAll_of (hP MM S3 ED Δ hd hΔ) (hU MM S3 ED hd) (hsep MM S3) (hR MM S3) fun s _ => hd s

/-- **the consumers' `TangentGraphInput`** from `ChartBaseInput`, the input forms of `GraphPtAt`, `GraphPtUnique`
and the side facts -/
theorem tangentGraphInput_all_pt (hUR : UnitaryRankBound) (hstrip : StripTheorem) (hB : ChartBaseInput)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), (∀ s, 1 ≤ ED.d s) → IsPositiveActive MM S3 ED Δ → GraphPtAt MM S3 ED ↑Δ)
    (hU : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → GraphPtUnique MM S3 ED)
    (hsep : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartSepC S3.G)
    (hR : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), MaxRankGen MM S3)
    (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ :=
  tangentGraphInput_all_D hUR hstrip hB (graphEigenInputD_of hP hU hsep hR) hb4

end TG

end S45

end Circle
