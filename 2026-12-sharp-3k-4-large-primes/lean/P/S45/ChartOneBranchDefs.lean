import P.S45.ChartOneDefs
import P.S3.GraphPtStmt
import P.S3.GraphPtSpec

/-!
# S45/ChartOneBranchDefs — the inputs of `ChartCurveBranch` besides `GraphPt` and `PathBranch`

`ChartCurveBranch` (`ChartOneDefs`) is derived (`ChartOneBranch`, `chartCurveBranch_of`) from
* `S3.GPt.GraphPt MM S3 ED sℓ` (B3.16 at points, canonical universal form) and `PathBranch`;
* `HomExists` (**library**): branch homomorphisms of `specAlg f` exist at every point off a proper algebraic set
  (`Model.exists_hom`: a root of the specialized minimal polynomial of the primitive element);
* `CurveKerMax T G` (**chart**, (A)): along chart curves with generic end point, for small `s > 0`,
  `ker L_s(y + k(s)) = H₀ ⊕ ℂ k(s)` (maximal rank at `x`; the hypothesis of `GraphPt` at the curve points);
* `PtJointSpan T G ED s₀ f hlam b hb` (**chart**, (B)): at a point `x = y + w` of maximal rank, for a branch
  homomorphism under which `λ_{s₀}` is the chart eigenform on the values of polynomial kernel fields
  (`λ_{s₀}(Y(p)) = β` when `Y(p) = Z_t(h₀ + β w)`), the values of `b` span a space containing `Z_t K_y` (block
  computation `prop:w2-tri` (iii) / "Nearby points of `K_y`" and rank transfer; the local chart's "translation of `hK`").

`lamC ED s a = λ_s(e_a)` (the coefficients of `S3.G16.eigVals`).
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the coefficient `λ_s(e_a)` -/
def lamC {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (a : Idx m₁ m₂ m₃) : Kbar m₁ m₂ m₃ :=
  ED.lam s (fun b => if a = b then 1 else 0)

/-- **library**: branch homomorphisms exist off a proper algebraic set -/
def HomExists (m₁ m₂ m₃ : ℕ) : Prop :=
  ∀ {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃), ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
    ∀ q : ZX m₁ m₂ m₃ → ℂ, MvPolynomial.eval q c ≠ 0 →
      ∃ φ : specAlg f →ₐ[ℂ] ℂ, ∀ o, φ ⟨gco o, gco_mem f o⟩ = q o

/-- **(A) chart**: maximal rank at the points of chart curves with generic end point -/
def CurveKerMax (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ cA : MvPolynomial (Idx m₁ m₂ m₃) ℂ, cA ≠ 0 ∧
    ∀ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε₀ : ℝ), 0 < ε₀ →
      ContinuousOn kc (Set.Ico 0 ε₀) →
      (∀ s ∈ Set.Ioo 0 ε₀, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) →
      MvPolynomial.eval (v + kc 0) cA ≠ 0 →
      ∃ ε > 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∀ h, T.Lt s (G.y s v + kc s) *ᵥ h = 0 ↔
        ∃ h₀ ∈ G.H0 T s v, ∃ c : ℂ, h = h₀ + c • kc s

/-- **(B) chart**: the values of `b ⊆ K_{s₀}` span `Z_t K_y` at a point where `λ_{s₀}` is the chart eigenform -/
def PtJointSpan (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (ED : EigenData T) (s₀ : Fin ED.n) {k : ℕ}
    (f : Fin k → Kbar m₁ m₂ m₃) (hlam : ∀ s a, lamC ED s a ∈ specAlg f) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ j a, b j a ∈ specAlg f) : Prop :=
  ∃ cB : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cB ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (S3.GPt.ptOf T t (G.y t v + w)) cB ≠ 0 →
      ∀ φ : specAlg f →ₐ[ℂ] ℂ, (∀ o, φ ⟨gco o, gco_mem f o⟩ = S3.GPt.ptOf T t (G.y t v + w) o) →
      (∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField T Y →
        ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
          (∀ a, MvPolynomial.eval (S3.GPt.ptOf T t (G.y t v + w)) (Y a) = S3.G16.Zt T t (h₀ + β • w) a) →
          ∑ a, φ ⟨lamC ED s₀ a, hlam s₀ a⟩ * MvPolynomial.eval (S3.GPt.ptOf T t (G.y t v + w)) (Y a) = β) →
      ∀ h ∈ G.Kker T t v, shiftV T t h ∈
        Submodule.span ℂ (Set.range fun j => fun a => φ ⟨b j a, hb j a⟩)

/-- **(A) chart**, for curves whose points satisfy `Φ` -/
def CurveKerMaxG (Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop) (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  ∃ cA : MvPolynomial (Idx m₁ m₂ m₃) ℂ, cA ≠ 0 ∧
    ∀ (v : Idx m₁ m₂ m₃ → ℂ) (kc : ℝ → Idx m₁ m₂ m₃ → ℂ) (ε₀ : ℝ), 0 < ε₀ →
      ContinuousOn kc (Set.Ico 0 ε₀) →
      (∀ s ∈ Set.Ioo 0 ε₀, G.Pt (s : ℂ) v ∧ kc s ∈ G.Kker T s v) →
      (∀ s ∈ Set.Ioo (0 : ℝ) ε₀, Φ (s : ℂ) v) →
      MvPolynomial.eval (v + kc 0) cA ≠ 0 →
      ∃ ε > 0, ∀ s ∈ Set.Ioo (0 : ℝ) ε, ∀ h, T.Lt s (G.y s v + kc s) *ᵥ h = 0 ↔
        ∃ h₀ ∈ G.H0 T s v, ∃ c : ℂ, h = h₀ + c • kc s

/-- **(B) chart**, at points satisfying `Φ`: the values of `b ⊆ K_{s₀}` span `Z_t K_y` at a point where `λ_{s₀}` is the chart eigenform -/
def PtJointSpanG (Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop) (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (ED : EigenData T) (s₀ : Fin ED.n) {k : ℕ}
    (f : Fin k → Kbar m₁ m₂ m₃) (hlam : ∀ s a, lamC ED s a ∈ specAlg f) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ j a, b j a ∈ specAlg f) : Prop :=
  ∃ cB : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cB ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → Φ t v → w ∈ G.Kker T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (S3.GPt.ptOf T t (G.y t v + w)) cB ≠ 0 →
      ∀ φ : specAlg f →ₐ[ℂ] ℂ, (∀ o, φ ⟨gco o, gco_mem f o⟩ = S3.GPt.ptOf T t (G.y t v + w) o) →
      (∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField T Y →
        ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
          (∀ a, MvPolynomial.eval (S3.GPt.ptOf T t (G.y t v + w)) (Y a) = S3.G16.Zt T t (h₀ + β • w) a) →
          ∑ a, φ ⟨lamC ED s₀ a, hlam s₀ a⟩ * MvPolynomial.eval (S3.GPt.ptOf T t (G.y t v + w)) (Y a) = β) →
      ∀ h ∈ G.Kker T t v, shiftV T t h ∈
        Submodule.span ℂ (Set.range fun j => fun a => φ ⟨b j a, hb j a⟩)

end S45

end Circle
