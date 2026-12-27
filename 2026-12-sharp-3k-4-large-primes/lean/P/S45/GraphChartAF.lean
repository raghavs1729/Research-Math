import P.S45.GraphChartCover

/-!
# S45/GraphChartAF — the candidate graph point does not depend on the normal (block A2b)

`graphVec_smul`: rescaling `ν_i` by a nonzero factor does not change `graphVec`. `graphVec_AF`: for every active form
`AF` of `s₀`, `graphVec MM.T AF.nv i g = graphVec MM.T N.ν i g` (`forms_relate`, as in `sval_chart`). So the vector of
`exists_graphY1` is `listPart i (x − γ⁻¹ g)` with `γ = n_i(g)/n_i(x)`, `n = AF.nv`, the form of the A2a.
-/

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem graphVec_smul (T : Trio m₁ m₂ m₃) {ν ν' : Fin 3 → Idx m₁ m₂ m₃ → 𝕂} (i : Fin 3) {c : 𝕂} (hc : c ≠ 0)
    (h : ν' i = c • ν i) (g : Idx m₁ m₂ m₃ → 𝕂) : graphVec T ν' i g = graphVec T ν i g := by
  have key : ∀ q, nvec ν' q i = c * nvec ν q i := by
    intro q
    simp only [nvec, h, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  funext a
  unfold graphVec
  rw [key, key, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]

theorem graphVec_AF {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    (MM : MatchedMinimum m₁ m₂ m₃) (ED : EigenData MM.T) {Δ : Finset (Fin ED.n)}
    (horb : ED.IsOrbit ↑Δ) (hDx : PdExt Dx) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀)
    (hC : DistConst ED Dx s₀) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) (g : Idx m₁ m₂ m₃ → 𝕂) :
    graphVec MM.T AF.nv i g = graphVec MM.T N.ν i g := by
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
  have hci : c i ≠ 0 := by
    intro h0
    have := AF.normed i
    rw [hc i, h0, zero_smul] at this
    simp at this
  exact graphVec_smul MM.T i hci (hc i) g

end S45

end Circle
