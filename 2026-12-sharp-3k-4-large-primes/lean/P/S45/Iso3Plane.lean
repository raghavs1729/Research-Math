import P.S45.Iso3Pre

/-!
# S45/Iso3Plane — the `plane` clause of `CanonActive` for `Iso3.Act` (block (III), item 2)

Source: `w2-a7.tex` l.253–260 (with `prop:w2-orbit` (`d = 1`) and `prop:w2-planes` (a) at the points `p(a)`).

On an active pair `(μ, ψ)` at a good `a`: `A_a` is the scalar `μ` on the joint space, and for each list the
component in the joint space of every `p ∈ L_i` lies on a line. If the joint space is zero this is trivial;
otherwise it is `OrbitScalar` and `OrbitLines` at `p(a)`.

* `plane_at`: from the two pointwise conclusions;
* `plane_of`: from `OrbitScalar ED sℓ G` and `OrbitLines ED sℓ G`, with one polynomial `cZ`.
-/

open Module MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

namespace Iso3

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- the `plane` clause of `TriData.CanonActive` for one pair `(μ, ψ)` at `a` -/
def PlaneAt (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ) (μ : ℂ)
    (ψ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ) : Prop :=
  (∀ u ∈ F.chartTri.JointSp a μ ψ, F.chartTri.Aa a u = μ • u) ∧
    ∀ i, ∃ e : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v, ∀ p ∈ F.chartTri.L i, ∀ x ∈ F.chartTri.JointSp a μ ψ,
      (∀ w ∈ F.chartTri.JointSp a μ ψ, F.chartTri.ω (p - x) w = 0) → ∃ c : ℂ, x = c • e

/-- **the `plane` clause at `a`** from the pointwise conclusions of `OrbitScalar` and `OrbitLines` at `p(a)` -/
theorem plane_at {ED : EigenData T} {sℓ : Fin ED.n} (F : ChartTriFacts G T t v ρ vs A) (a : Fin 3 → ℂ)
    (hScal : ∀ Lam, S3.G16.BranchVal ED (chartPt G T t v vs a) Lam →
      ∀ s ∈ S3.O15.orbitSet ED sℓ, ∀ μ ψ, PairForm F a μ ψ (Lam s) →
        ∀ u ∈ F.chartTri.JointSp a μ ψ, F.chartTri.Aa a u = μ • u)
    (hLine : ∀ Lam, S3.G16.BranchVal ED (chartPt G T t v vs a) Lam →
      ∀ s ∈ S3.O15.orbitSet ED sℓ, ∀ μ ψ, PairForm F a μ ψ (Lam s) →
        ∀ i, ∃ e : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v, ∀ p ∈ F.chartTri.L i,
          ∀ x ∈ F.chartTri.JointSp a μ ψ,
            (∀ w ∈ F.chartTri.JointSp a μ ψ, F.chartTri.ω (p - x) w = 0) → ∃ c : ℂ, x = c • e)
    (μ : ℂ) (ψ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) → ℂ) (hAct : Act ED sℓ F a μ ψ) :
    PlaneAt F a μ ψ := by
  rcases hAct with h0 | ⟨Lam, hLam, s, hs, hP⟩
  · refine ⟨fun u hu => ?_, fun i => ⟨0, fun p _ x hx _ => ⟨0, ?_⟩⟩⟩
    · rw [h0, Submodule.mem_bot] at hu
      rw [hu, map_zero, smul_zero]
    · rw [h0, Submodule.mem_bot] at hx
      rw [hx, smul_zero]
  · exact ⟨hScal Lam hLam s hs μ ψ hP, hLine Lam hLam s hs μ ψ hP⟩

/-- **the `plane` clause of `CanonActive` for `Act`** at every good `a`, from `OrbitScalar` and `OrbitLines`
(`w2-a7.tex` l.253–260) -/
theorem plane_of {ED : EigenData T} {sℓ : Fin ED.n} (hS : OrbitScalar ED sℓ G) (hL : OrbitLines ED sℓ G) :
    ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
      ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
        (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (F : ChartTriFacts G T t v ρ vs A),
        PtFacts G T t v ρ → G.Pt t v → ∀ a : Fin 3 → ℂ, GoodA F cZ a →
        ∀ μ ψ, Act ED sℓ F a μ ψ → PlaneAt F a μ ψ := by
  obtain ⟨cS, hcS, hS⟩ := hS
  obtain ⟨cL, hcL, hL⟩ := hL
  refine ⟨cS * cL, mul_ne_zero hcS hcL, fun t v ρ vs A F PF hPt a hA μ ψ hAct => ?_⟩
  have hGP := goodPt_of_goodA F PF hPt hA
  exact plane_at F a (hS t v ρ vs A F PF a hGP hA.mul_left.2.1) (hL t v ρ vs A F PF a hGP hA.mul_right.2.1)
    μ ψ hAct

end Iso3

end S45

end Circle
