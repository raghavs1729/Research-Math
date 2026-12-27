import P.S45.Pt3Cover

/-!
# S45/Pt3Main — item 1 assembled: `ChartCover` for one fixed branch on an open subset of a specialization

`exists_cover_of_spec`: `ptJoint_facts_of_spec` (the pointwise joint spaces, `Pt3Joint`) fed into
`exists_cover_of_joint` (`Pt3Cover`).
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- **`ChartCover` (with `hK`) for one fixed `s₀ ∈ Δ` on an open subset of a specialization inside the chart** -/
theorem exists_cover_of_spec {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G) {e : Fin 3 → Idx m₁ m₂ m₃} {ED : EigenData T}
    {Δ : Set (Fin ED.n)} {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ)
    (hΦ : ∀ t v, Φ t v → ∃ ρ, PtFacts G T t v ρ)
    {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) (hV : Sp.V ⊆ C.U)
    (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f)
    (hlam : ∀ t a, ED.lam t (fun b => if a = b then 1 else 0) ∈ specAlg f)
    (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hb : ∀ t j a, b t j a ∈ specAlg f) (hbK : ∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t))
    (hbsp : ∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t)))
    (hbm : ∀ t, ∃ e : Fin (rt t) → Idx m₁ m₂ m₃, (Matrix.of fun i j => b t i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => b t i (e j)).det⁻¹ ∈ specAlg f)
    {r₀ : ℕ} (hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hkm : ∀ j a, hk j a ∈ specAlg f)
    (hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) T)
    (hksp : kerF (Kbar m₁ m₂ m₃) T ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range hk))
    (hkmin : ∃ e : Fin r₀ → Idx m₁ m₂ m₃, (Matrix.of fun i j => hk i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => hk i (e j)).det⁻¹ ∈ specAlg f)
    (A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hA : ∀ j i l, A j i l ∈ specAlg f)
    (hArep : ∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (hk j) (Matrix.toLin' (A j)))
    (hω : ∃ e₁ e₂ : Fin (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank → Idx m₁ m₂ m₃,
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det ≠ 0 ∧
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det⁻¹ ∈ specAlg f)
    (hdist : ∀ s s', s ≠ s' → ∃ j, ED.lam s (hk j) ≠ ED.lam s' (hk j) ∧
      (ED.lam s (hk j) - ED.lam s' (hk j))⁻¹ ∈ specAlg f)
    (htop : ⨆ s, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s) = ⊤) :
    ∃ s₀ ∈ Δ, ∃ W : Set (ZX m₁ m₂ m₃ → ℂ), ∃ hW : IsOpen W, ∃ hne : W.Nonempty, ∃ hWV : W ⊆ Sp.V,
      Nonempty (ChartCover G T e (Sp.restrict hW hne hWV).V ((Sp.restrict hW hne hWV).KptF (b s₀) (hb s₀))) := by
  have facts := ptJoint_facts_of_spec Sp hzi hlam rt b hb hbK hbsp hbm hk hkm hkK hksp hkmin A hA hArep hω hdist htop
  exact exists_cover_of_joint hG C hΦ Sp hV hlam rt b hb (fun q hq => (facts q hq).1)
    (fun q hq t => (facts q hq).2.1 t) (fun q hq t => (facts q hq).2.2.2.2.1 t)

end S45

end Circle
