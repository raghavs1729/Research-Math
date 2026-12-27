import P.S45.PtCInv
import P.S45.IsoChart

/-!
# S45/PtCAct — `hfn`, `hTri`, and `HC` from `ChartCover`, `ChartActive`, `PtJointData`

* `Spec.differentiableOn_fn`: the branch of every element of the subalgebra of a specialization is holomorphic on
  `Sp.V` (a polynomial in the coordinates and the branches `Sp.F i`); this is `hfn`, with no further input.
* `rho_unique`: the scalar `ρ` of `PtFacts` and of `ChartTriFacts` at one chart point coincide.
* `HC_of_cover_active`: hypothesis `HC` of `chartInputs_of_spec` from (J⁺), a chart cover with `w ∈ K` and
  `ker L_t(y + w) = H₀ ⊕ ℂw`, and `ChartTriFacts` with `ChartActive` at the base points (`triNilpAt_of_active`).
-/

open Matrix Module MvPolynomial

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ}

/-- **the branches of the elements of the subalgebra are holomorphic** (`hfn`) -/
theorem Spec.differentiableOn_fn {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) (r : Kbar m₁ m₂ m₃)
    (hr : r ∈ specAlg f) : DifferentiableOn ℂ (Sp.fn r hr) Sp.V := by
  have hpoly : ∀ P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin k) ℂ,
      DifferentiableOn ℂ (fun q => MvPolynomial.eval (Sum.elim q fun i => Sp.F i q) P) Sp.V := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp only [eval_C]; exact differentiableOn_const _
    | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
    | mul_X P o hP =>
      simp only [map_mul, eval_X]
      refine hP.mul ?_
      rcases o with o | i
      · simp only [Sum.elim_inl]
        exact (differentiable_apply o).differentiableOn
      · simp only [Sum.elim_inr]
        exact Sp.diff i
  obtain ⟨P, rfl⟩ := hr
  refine (hpoly P).congr fun q hq => ?_
  simp only [Spec.fn, hq, dif_pos]
  exact Sp.val_evK hq P _

variable {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ ρ' : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- the scalar of the normal form at a chart point is unique -/
theorem rho_unique (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ' vs A) : ρ' = ρ := by
  obtain ⟨p, -, hp⟩ := F.onto (Pi.single 0 1)
  obtain ⟨h, hh, hνh⟩ := F.onto (Pi.single 1 1)
  obtain ⟨l, hl, hνl⟩ := F.onto (Pi.single 2 1)
  have h1 := CF.hθ h hh l hl p
  rw [S3.theta_eq, F.tri_KK hh hl p, hp, hνh, hνl] at h1
  have hd : det3 (Pi.single 0 1 : Fin 3 → ℂ) (Pi.single 1 1) (Pi.single 2 1) = 1 := by
    simp [det3]
  have hd' : det3 (Pi.single 1 1 : Fin 3 → ℂ) (Pi.single 2 1) (Pi.single 0 1) = 1 := by
    simp [det3]
  rw [hd, hd', mul_one, mul_one] at h1
  have ht := F.ht
  have h2 : ρ - ρ' = 0 := by
    rcases div_eq_zero_iff.1 h1 with h | h
    · exact h
    · exact absurd h ht
  linear_combination -h2

/-- **`HC` of `chartInputs_of_spec` from `ChartCover`, `ChartActive` and (J⁺)** -/
theorem HC_of_cover_active {e : Fin 3 → Idx m₁ m₂ m₃} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {n : ℕ}
    (rt : Fin n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ t j a, b t j a ∈ specAlg f)
    (s₀ : Fin n) (J : PtJointData T Sp.V fun t => Sp.KptF (b t) (hb t))
    (C : ChartCover G T e Sp.V (Sp.KptF (b s₀) (hb s₀)))
    (hwK : ∀ p ∈ Sp.V, C.ww p ∈ G.Kker T (C.tt p) (C.vv p))
    (hker : ∀ p ∈ Sp.V, ∀ h, T.Lt (C.tt p) (G.y (C.tt p) (C.vv p) + C.ww p) *ᵥ h = 0 ↔
      ∃ h₀ ∈ G.H0 T (C.tt p) (C.vv p), ∃ c : ℂ, h = h₀ + c • C.ww p)
    (hAct : ∀ p ∈ Sp.V, ∃ (ρ' : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
      (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))
      (CF : ChartTriFacts G T (C.tt p) (C.vv p) ρ' vs A), ChartActive CF) :
    ∀ t, PtConst Sp.V (Sp.KptF (b s₀) (hb s₀)) (Sp.KptF (b t) (hb t)) := by
  refine HC_of_cover_ker Sp rt b hb (fun t j a => Sp.differentiableOn_fn _ _) s₀ J C hwK hker fun p hp => ?_
  obtain ⟨ρ', vs, A, CF, hA⟩ := hAct p hp
  have hρ := rho_unique (C.facts p hp) CF
  subst hρ
  exact ⟨vs, A, CF, triNilpAt_of_active CF hA⟩

end S45

end Circle
