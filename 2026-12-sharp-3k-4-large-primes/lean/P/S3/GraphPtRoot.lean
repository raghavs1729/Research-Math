import P.S3.GraphPtStmt
import P.S3.ChartNormal

/-!
# S3/GraphPtRoot — the product ("root") form of B3.16 at points, equivalent to `GraphPt`

`OrbitRoot MM S3 ED sℓ`: as `S3.GPt.GraphPt`, with the conclusion replaced by
`∏_{u ∈ orbit(sℓ)} (Lam_u(Z_t (h₀ + β w)) − β) = 0` for all `h₀ ∈ H₀`, `β ∈ ℂ`.

This is the form in which the analytic argument produces the statement: for a polynomial kernel field `Y` the
product `∏_{u ∈ orbit}(X − λ_u(Y))` has coefficients in `𝕂` (Galois), so the product is the value at `p` of one
rational function of `(z, x)` and the root; it vanishes identically along the chart once it vanishes near the
polar region.

`graphPt_of_orbitRoot`: the product form gives ONE index (a complex vector space is not a finite union of proper
subspaces, `S3.O15.exists_forall_ne_zero`). `orbitRoot_of_graphPt`: the converse. No analysis.
-/

open MvPolynomial Matrix Circle S3 S3.PV

noncomputable section

namespace S3.GPt

variable {m₁ m₂ m₃ : ℕ}

/-- **B3.16 at points, product form** -/
def OrbitRoot (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → G16.ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker MM.T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, MM.T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 MM.T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, G16.BranchVal ED (ptOf MM.T t (G.y t v + w)) Lam →
        ∀ h₀ ∈ G.H0 MM.T t v, ∀ β : ℂ,
          ∏ u ∈ O15.orbitFinset ED sℓ, (∑ a, Lam u a * G16.Zt MM.T t (h₀ + β • w) a - β) = 0

/-- `H₀` as a submodule -/
def H0sub (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) :
    Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) :=
  LinearMap.ker (T.Lt t (G.y t v)).mulVecLin ⊓ LinearMap.ker (nuL G t v)

theorem mem_H0sub {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v h : Idx m₁ m₂ m₃ → ℂ} :
    h ∈ H0sub T G t v ↔ h ∈ G.H0 T t v := by
  simp only [H0sub, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply, nuL_apply]
  exact Iff.rfl

/-- the linear form `(h, β) ↦ Σ_a c_a Z_t (h + β w)_a − β` -/
def formOf (T : Trio m₁ m₂ m₃) (t : ℂ) (w c : Idx m₁ m₂ m₃ → ℂ) :
    ((Idx m₁ m₂ m₃ → ℂ) × ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ a, c a * G16.Zt T t (x.1 + x.2 • w) a - x.2
  map_add' x y := by
    simp only [G16.Zt, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sub_add_sub_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  map_smul' r x := by
    simp only [G16.Zt, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring

theorem formOf_apply (T : Trio m₁ m₂ m₃) (t : ℂ) (w c : Idx m₁ m₂ m₃ → ℂ) (h : Idx m₁ m₂ m₃ → ℂ) (β : ℂ) :
    formOf T t w c (h, β) = ∑ a, c a * G16.Zt T t (h + β • w) a - β := rfl

/-- **one index from the product form** -/
theorem graphPt_of_orbitRoot {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {sℓ : Fin ED.n} (h : OrbitRoot MM S3 ED sℓ) : GraphPt MM S3 ED sℓ := by
  classical
  intro G hG hsep
  obtain ⟨cZ, hcZ, hpt⟩ := h G hG hsep
  refine ⟨cZ, hcZ, fun t v w hP hw hnu hker hc Lam hLam => ?_⟩
  have hprod := hpt t v w hP hw hnu hker hc Lam hLam
  by_contra hne
  push Not at hne
  -- every index of the orbit fails somewhere on `H₀ × ℂ`
  have hφ : ∀ u ∈ O15.orbitFinset ED sℓ,
      ∃ x ∈ (H0sub MM.T G t v).prod (⊤ : Submodule ℂ ℂ), formOf MM.T t w (Lam u) x ≠ 0 := by
    intro u hu
    have hu' : u ∈ O15.orbitSet ED sℓ := by
      rw [← O15.coe_orbitFinset]; exact hu
    obtain ⟨h₀, hh₀, β, hβ⟩ := hne u hu'
    exact ⟨(h₀, β), ⟨mem_H0sub.2 hh₀, Submodule.mem_top⟩, by
      rw [formOf_apply]; exact fun h0 => hβ (sub_eq_zero.1 h0)⟩
  obtain ⟨x, hx, hall⟩ := O15.exists_forall_ne_zero ((H0sub MM.T G t v).prod (⊤ : Submodule ℂ ℂ))
    (fun u => formOf MM.T t w (Lam u)) (O15.orbitFinset ED sℓ) hφ
  have h0 := hprod x.1 (mem_H0sub.1 hx.1) x.2
  rw [Finset.prod_eq_zero_iff] at h0
  obtain ⟨u, hu, hz⟩ := h0
  exact hall u hu hz

/-- the converse -/
theorem orbitRoot_of_graphPt {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {sℓ : Fin ED.n} (h : GraphPt MM S3 ED sℓ) : OrbitRoot MM S3 ED sℓ := by
  classical
  intro G hG hsep
  obtain ⟨cZ, hcZ, hpt⟩ := h G hG hsep
  refine ⟨cZ, hcZ, fun t v w hP hw hnu hker hc Lam hLam h₀ hh₀ β => ?_⟩
  obtain ⟨s₀, hs₀, hs⟩ := hpt t v w hP hw hnu hker hc Lam hLam
  have hs₀' : s₀ ∈ O15.orbitFinset ED sℓ := by
    have : s₀ ∈ (↑(O15.orbitFinset ED sℓ) : Set (Fin ED.n)) := by rw [O15.coe_orbitFinset]; exact hs₀
    exact this
  exact Finset.prod_eq_zero hs₀' (sub_eq_zero.2 (hs h₀ hh₀ β))

theorem graphPt_iff_orbitRoot {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {sℓ : Fin ED.n} : GraphPt MM S3 ED sℓ ↔ OrbitRoot MM S3 ED sℓ :=
  ⟨orbitRoot_of_graphPt, graphPt_of_orbitRoot⟩

end S3.GPt
