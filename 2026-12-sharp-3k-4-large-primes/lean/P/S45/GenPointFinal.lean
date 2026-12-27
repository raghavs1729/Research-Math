import P.S45.GenPointGlue
import P.S45.GraphChartAF

/-!
# S45/GenPointFinal — B6: `∃ y, GraphPointAt S3 AF w i y`

`exists_graphPoint_frame` (the common frame): one `y` with the four root-free clauses of `GraphPointAt`
(= the quarter's `QGraphPointAt`: list `i`, (Y2), (Y3a), (Y3b)) AND (Y1) `coverSubst d (S3.f i)(w, y) = 0` for every
`d` and every root `w` of `z`. `exists_graphPointAt`: Theorem A's instance.
The point: `y = listPart i u`, `u ∈ K_{s₀}` generic with `ν_i(u) = 0` (`exists_generic_u`), i.e. `y = x_i − g_i/γ_i`
for `g = x − u`, `γ_i = 1`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

open S3 GenPoint

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- an active form is proportional to the chart normal, listwise (inside `graphVec_AF`) -/
theorem nv_AF_smul {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    (MM : MatchedMinimum m₁ m₂ m₃) (ED : EigenData MM.T) {Δ : Finset (Fin ED.n)}
    (horb : ED.IsOrbit ↑Δ) (hDx : PdExt Dx) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀)
    (hC : DistConst ED Dx s₀) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) :
    ∃ c : 𝕂, c ≠ 0 ∧ AF.nv i = c • N.ν i := by
  have hJ := jointDecomp_proof MM ED
  have hU : ConormalUnique' ED s₀ := N.conormalUnique hJ
  have hnd : ∃ h ∈ jointSpace 𝕂 MM.T (ED.lam s₀), ∃ l ∈ jointSpace 𝕂 MM.T (ED.lam s₀), ∃ p,
      tauF 𝕂 MM.T h l p ≠ 0 := by
    obtain ⟨h0, -, hν0⟩ := N.onto 0
    obtain ⟨h1, hh1, hν1⟩ := N.onto 1
    obtain ⟨h2, hh2, hν2⟩ := N.onto 2
    refine ⟨h1, hh1, h2, hh2, h0, ?_⟩
    rw [← T3_eq_tauF, N.sf hh1 hh2, hν0, hν1, hν2, (single_cross_dot _).2.1]
    simpa using N.ρ_ne
  let AF₀ : ActiveForm ED Δ Dx s₀ := N.toAF hDx hJ horb hs₀ hC
  obtain ⟨c, hc, -⟩ := forms_relate hU hnd AF₀ AF
  refine ⟨c i, ?_, hc i⟩
  intro h0
  have := AF.normed i
  rw [hc i, h0, zero_smul] at this
  simp at this

set_option maxHeartbeats 2000000 in
/-- **B6, the common frame**: one graph point for Theorem A (`GraphPointAt`) and Theorem B' (`QGraphPointAt` and
(Y1) at the same `y`, every root) -/
theorem exists_graphPoint_frame (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (hb4 : bDs MM.T = bEs MM.T) (S3d : S3Data MM.T)
    (hsep : S3.G16.ChartSep S3d.G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hsΔ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) (hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv))
    (hsub : Submersive AF) (i : Fin 3) :
    ∃ y : Idx m₁ m₂ m₃ → 𝕂, y = listPart i y ∧ (∑ a, AF.nv i a * y a = 0) ∧
      (∀ b, ∑ a, AF.nv i a * Dx b (y a) = 0) ∧
      (∀ u : Idx m₁ m₂ m₃ → 𝕂, u = listPart i u → ∑ a, AF.nv i a * u a = 0 →
        ∃ v : Idx m₁ m₂ m₃ → 𝕂, ∀ a, dDir Dx v (y a) = u a) ∧
      ∀ (w : 𝕂) (d : ℕ), w ^ d = polyBar (X none) →
        MvPolynomial.aeval (Circle.S45.Sep.ptY w i y) (Circle.coverSubst d (S3d.f i)) = 0 := by
  classical
  obtain ⟨u, huK, huν, a₀, ha₀, vv, hvv⟩ := exists_generic_u hU hstrip MM S3d hsep hR2 hGP hs₀ N i hDx
  obtain ⟨c, hc0, hc⟩ := nv_AF_smul MM ED horb hDx hsΔ N hC AF i
  set g : Idx m₁ m₂ m₃ → 𝕂 := fun a => xBar a - u a with hg
  have hgK : g ∈ jointSpace 𝕂 MM.T (ED.lam s₀) := Submodule.sub_mem _ (x_mem_K s₀) huK
  have hξ : nvec N.ν (xF 𝕂 MM.T) i ≠ 0 := N.at_x i
  have hνg : nvec N.ν g i = nvec N.ν (xF 𝕂 MM.T) i := by
    have h := huν
    simp only [nvec] at h ⊢
    simp only [hg, mul_sub, Finset.sum_sub_distrib, h, sub_zero]
    rfl
  -- `γ_i = 1`
  set Nn := ∑ a, AF.nv i a * xBar a with hNn
  have hsm : ∀ p : Idx m₁ m₂ m₃ → 𝕂, ∑ a, AF.nv i a * p a = c * nvec N.ν p i := by
    intro p
    simp only [hc, Pi.smul_apply, smul_eq_mul, nvec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hNn0 : Nn ≠ 0 := by
    rw [hNn, hsm]; exact mul_ne_zero hc0 hξ
  have hng : ∑ a, AF.nv i a * g a = Nn := by
    rw [hsm, hνg, hNn, hsm]; rfl
  have hγ1 : ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a = 1 := by
    have hal : ∀ a, alphaLog 𝕂 MM.T AF.nv i a = AF.nv i a / Nn := fun a => by
      rw [alphaLog, sum_filter_nv]
    simp only [hal, div_mul_eq_mul_div]
    rw [← Finset.sum_div, hng, div_self hNn0]
  obtain ⟨h1, h2, h3⟩ := Circle.S45.Sep.graphPoint_alg hDx AF hS hlog hsub i (jointSpace_le_Gsp ED hsΔ hgK)
    (by rw [hγ1]; exact one_ne_zero)
  set y := Circle.S45.Sep.graphPt i g (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) with hy
  have hyu : ∀ a, listOf a = i → y a = u a := by
    intro a ha
    have e : y a = xBar a - (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a)⁻¹ * g a := by
      simp only [hy, Circle.S45.Sep.graphPt, listPart, ha, if_true]
    rw [e, hγ1, inv_one, one_mul]
    simp only [hg]
    ring
  refine ⟨y, h1, h2, h3, ?_, fun w d hw => ?_⟩
  · exact submersion_of_leftInverse i (AF.nv i) y (AF.e i) (AF.e_list i) (AF.normed i) h1 h3 a₀ ha₀ vv
      (fun l l' => by rw [hyu l'.1 l'.2.1]; exact hvv l l')
  · have hY1 := graphY1_cover_S3 hU hstrip MM hb4 S3d hsep hR2 hGP hs₀ N i hgK (by rw [hνg]; exact hξ) hw
    have hpt : Circle.S45.Sep.ptY w i y = Circle.S45.Sep.ptY w i (graphVec MM.T N.ν i g) := by
      funext o
      rcases o with _ | a
      · rfl
      · simp only [Circle.S45.Sep.ptY, Option.elim]
        split_ifs with h
        · rw [hyu a h]
          have e : graphVec MM.T N.ν i g a =
              xF 𝕂 MM.T a - nvec N.ν (xF 𝕂 MM.T) i * (nvec N.ν g i)⁻¹ * g a := by
            simp only [graphVec, h, if_true]
          rw [e, hνg, mul_inv_cancel₀ hξ, one_mul]
          show u a = xBar a - (xBar a - u a)
          ring
        · rfl
    rw [hpt]
    exact hY1

/-- **B6 for Theorem A**: the graph point of `GraphPointAt` -/
theorem exists_graphPointAt (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (hb4 : bDs MM.T = bEs MM.T) (S3d : S3Data MM.T)
    (hsep : S3.G16.ChartSep S3d.G) (hR2 : twoR MM.T = twoK MM.T + 2)
    {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hsΔ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (AF : ActiveForm ED Δ Dx s₀) (hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv))
    (hsub : Submersive AF) (i : Fin 3) {w : 𝕂} (hw : w ^ Δ.card = polyBar (X none)) :
    ∃ y, Circle.S45.Sep.GraphPointAt S3d AF w i y := by
  obtain ⟨y, h1, h2, h3, h4, h5⟩ := exists_graphPoint_frame hU hstrip MM hb4 S3d hsep hR2 hGP hs₀ N hDx horb hsΔ
    hC AF hS hlog hsub i
  exact ⟨y, h1, h5 w _ hw, h2, h3, h4⟩

end S45

end Circle
