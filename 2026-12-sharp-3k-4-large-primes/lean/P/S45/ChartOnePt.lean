import P.S45.ChartOneVal
import P.S3.BdTransfer

/-!
# S45/ChartOnePt — the value of `S/U` at one point of a branch homomorphism equals the chart value

`sval_pv_eq`: let `φ` be a branch homomorphism of `specAlg f` at a point `p = (z, X)`, `b ⊆ K_{s₀}` with values
spanning a space containing `σ(Kc)` for a subspace `Kc` and a list-preserving linear map `σ` (in the application
`σ = e^{tb}`, `Kc = ker L_t(y)`), and `(ρc, νc)` a normal form for `τ_z(σ ·, σ ·, σ ·)` on `Kc` with `νc(Kc) = ℂ³`.
Then the value of `S = ρ ∏ ν_i(x_i)` of any `DistNormal` is `ρc ∏ νc_i(x)` where `σ x = X`.
(From `pt_normal_of_hom` and `sval_unique_c1`.)

`tri_eq_tauPt`, `tri_shift`: `τ(t)(x, u, w) = τ_{e^t}(e^{tb}x, e^{tb}u, e^{tb}w)`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem tri_eq_tauPt (T : Trio m₁ m₂ m₃) (z : ℂ) (x u w : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauZ z) x u w = tauPt T z x u w := by
  rw [tri_apply', tauPt]
  have h : ∀ a : Idx m₁ m₂ m₃, (∑ b, ∑ c, x c * u a * w b * T.tauZ z c a b) =
      ∑ c, ∑ b, x c * u a * w b * T.tauZ z c a b := fun a => Finset.sum_comm
  simp only [h]
  rw [Finset.sum_comm]


theorem tri_shift (T : Trio m₁ m₂ m₃) (t : ℂ) (x u w : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) x u w = tauPt T (Complex.exp t) (shiftV T t x) (shiftV T t u) (shiftV T t w) := by
  rw [S3.tri_tauExp_eq, tri_eq_tauPt]; rfl

/-- `e^{tb}` as a linear map -/
def shiftL (T : Trio m₁ m₂ m₃) (t : ℂ) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) where
  toFun := shiftV T t
  map_add' x y := by funext a; simp [shiftV, mul_add]
  map_smul' c x := by funext a; simp [shiftV]; ring

theorem shiftL_apply (t : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) : shiftL T t x = shiftV T t x := rfl

/-- `ν'(·)` over `ℂ` as a linear map -/
def nvecCL (ν : Fin 3 → Idx m₁ m₂ m₃ → ℂ) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := nvecC ν
  map_add' x y := nvecG_add ν x y
  map_smul' c x := nvecG_smul ν c x

theorem sval_mem {k : ℕ} {f : Fin k → 𝕂} {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀)
    (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f) : Sval 𝕂 T N.ρ N.ν ∈ specAlg f :=
  mul_mem hρ (Subalgebra.prod_mem _ fun i _ => Subalgebra.sum_mem _ fun a _ =>
    mul_mem (hν i a) (xF_mem (T := T) a))

section Main

variable {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃}
  (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ} (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o)
  (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)

include hφ in
theorem pv_sval :
    pv φ (Sval 𝕂 T N.ρ N.ν) (sval_mem N hρ hν) =
      pv φ N.ρ hρ * ∏ i, nvecC (nuV N φ hν) (fun a => p (some a)) i := by
  unfold Sval
  rw [pv_mul φ _ _ hρ (Subalgebra.prod_mem _ fun i _ => Subalgebra.sum_mem _ fun a _ =>
    mul_mem (hν i a) (xF_mem (T := T) a))]
  congr 1
  rw [pv_prod φ _ _ (fun i => Subalgebra.sum_mem _ fun a _ => mul_mem (hν i a) (xF_mem (T := T) a))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pv_sum φ _ _ (fun a => mul_mem (hν i a) (xF_mem (T := T) a))]
  unfold nvecC
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Idx m₁ m₂ m₃ => listOf a = i)]
  have h0 : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => ¬ listOf a = i),
      nuV N φ hν i a * p (some a) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have hl : listOf a ≠ i := (Finset.mem_filter.1 ha).2
    have : nuV N φ hν i a = 0 := by
      show pv φ (N.ν i a) (hν i a) = 0
      rw [pv_congr φ (N.list i a hl) _ (zero_mem _), pv_zero]
    rw [this, zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pv_mul φ _ _ (hν i a) (xF_mem (T := T) a)]
  congr 1
  exact hφ (some a)

include hφ in
/-- **the value of `S` at a point is the chart value** -/
theorem sval_pv_eq (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 T (ED.lam s₀))
    (Kc : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (σ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))
    (hσl : ∀ (i : Fin 3) q, (∀ a, listOf a = i → q a = 0) → ∀ a, listOf a = i → σ q a = 0)
    (hσ : ∀ h ∈ Kc, σ h ∈ Submodule.span ℂ (Set.range fun j => pvV φ (b j) (hb j)))
    (νc : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) {ρc : ℂ} (hρc : ρc ≠ 0)
    (hνc : ∀ i q, (∀ a, listOf a = i → q a = 0) → νc q i = 0)
    (honto : ∀ j, ∃ h ∈ Kc, νc h = Pi.single j 1)
    (hτ : ∀ h ∈ Kc, ∀ l ∈ Kc, ∀ q, tauPt T (p none) (σ h) (σ l) (σ q) = ρc * trip (νc h) (νc l) (νc q))
    (x : Idx m₁ m₂ m₃ → ℂ) (hx : σ x = fun a => p (some a)) :
    pv φ (Sval 𝕂 T N.ρ N.ν) (sval_mem N hρ hν) = ρc * ∏ i, νc x i := by
  set μ := nvecCL (nuV N φ hν) ∘ₗ σ
  have hμ : ∀ i q, (∀ a, listOf a = i → q a = 0) → μ q i = 0 := by
    intro i q hq
    show nvecC (nuV N φ hν) (σ q) i = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : listOf a = i
    · rw [hσl i q hq a ha, mul_zero]
    · have : nuV N φ hν i a = 0 := by
        show pv φ (N.ν i a) (hν i a) = 0
        rw [pv_congr φ (N.list i a ha) _ (zero_mem _), pv_zero]
      rw [this, zero_mul]
  have hid : ∀ h ∈ Kc, ∀ l ∈ Kc, ∀ q, pv φ N.ρ hρ * trip (μ h) (μ l) (μ q) = ρc * trip (νc h) (νc l) (νc q) := by
    intro h hh l hl q
    rw [← hτ h hh l hl q]
    exact (pt_normal_of_hom N φ hφ hρ hν hzi b hb hbK (hσ h hh) (hσ l hl) (σ q)).symm
  have := sval_unique_c1 listOf μ νc Kc hρc hμ hνc honto hid x
  rw [pv_sval N φ hφ hρ hν, ← this]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  show _ = nvecC (nuV N φ hν) (σ x) i
  rw [hx]

end Main

end S45

end Circle
