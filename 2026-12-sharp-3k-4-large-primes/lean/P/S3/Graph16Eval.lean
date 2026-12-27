import P.S3.Graph16OrbVal

/-!
# S3/Graph16Eval — values of elements of `ℂ(s,v,t)` at points, continuity at `s = 0`

`SpecAt eSV q f v` (generators `s, v, t`; every point is compatible, `compat_SV`) is the value of `f ∈ ℂ(s,v,t)` at
`q ∈ ℂ^{SV}`. Values of `ι c` (`c ∈ ℂ(z,x)`) are values of `c` at `polarPt q` (`spec_ι`). A regular element
(`RegRed f g`) has, near `baseQ vt` for `vt` off a hypersurface, a value function continuous at `baseQ vt` with value
the value of `g` at `vt` (`regRed_near`).
-/

open Matrix MvPolynomial Circle Filter Topology

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

local notation "RZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- the generators `s, v, t` of `ℂ(s,v,t)` -/
def eSV : SV m₁ m₂ m₃ → Kst m₁ m₂ m₃ := fun o => algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) (X o)

theorem aeval_eSV (P : Rst m₁ m₂ m₃) : aeval (eSV (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) P = algebraMap _ _ P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply ℂ (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃)]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f o hf => rw [map_mul, hf, aeval_X, map_mul]; rfl

theorem compat_SV (q : SV m₁ m₂ m₃ → ℂ) : Compat (eSV (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) q := by
  intro P hP
  rw [aeval_eSV, IsFractionRing.to_map_eq_zero_iff] at hP
  rw [hP, map_zero]

theorem spec_SV_frac (N D : Rst m₁ m₂ m₃) (q : SV m₁ m₂ m₃ → ℂ) (hD : eval q D ≠ 0) :
    SpecAt eSV q (algebraMap _ (Kst m₁ m₂ m₃) N / algebraMap _ _ D) (eval q N / eval q D) := by
  have hD0 : algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) D ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; rintro rfl; exact hD (map_zero _)
  refine ⟨N, D, hD, ?_, ?_⟩
  · rw [aeval_eSV, aeval_eSV, div_mul_cancel₀ _ hD0]
  · exact (div_mul_cancel₀ _ hD).symm

theorem eval_polarSubE (q : SV m₁ m₂ m₃ → ℂ) (P : RZ) : eval q (polarSubE P) = eval (polarPt q) P := by
  have : ((aeval q).comp polarSubE : RZ →ₐ[ℂ] ℂ) = aeval (polarPt q) := by
    apply MvPolynomial.algHom_ext; intro o
    simp [polarPt]
  have h := congrArg (fun F : RZ →ₐ[ℂ] ℂ => F P) this
  simpa using h

/-- **values of `ι c`** -/
theorem spec_ι (N D : RZ) (q : SV m₁ m₂ m₃ → ℂ) (hD : eval (polarPt q) D ≠ 0) :
    SpecAt eSV q (ι (algebraMap RZ (Kzx m₁ m₂ m₃) N / algebraMap RZ _ D))
      (eval (polarPt q) N / eval (polarPt q) D) := by
  rw [map_div₀, ι_alg, ι_alg, ← eval_polarSubE, ← eval_polarSubE]
  exact spec_SV_frac _ _ q (by rwa [eval_polarSubE])

theorem eval_baseQ (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (P : Rst m₁ m₂ m₃) : eval (baseQ vt) P = eval vt (red0 P) := by
  have : ((aeval (baseQ vt)) : Rst m₁ m₂ m₃ →ₐ[ℂ] ℂ) = (aeval vt).comp red0 := by
    apply MvPolynomial.algHom_ext; intro o
    rcases o with _ | a <;> simp [red0, baseQ]
  have h := congrArg (fun F : Rst m₁ m₂ m₃ →ₐ[ℂ] ℂ => F P) this
  simpa using h

/-- **regular elements near `s = 0`** -/
theorem regRed_near {f : Kst m₁ m₂ m₃} {g : Kvt m₁ m₂ m₃} (h : RegRed f g) :
    ∃ (N Dn : Rst m₁ m₂ m₃), red0 Dn ≠ 0 ∧ g * algebraMap _ _ (red0 Dn) = algebraMap _ _ (red0 N) ∧
      ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, eval vt (red0 Dn) ≠ 0 →
        ContinuousAt (fun q => eval q N / eval q Dn) (baseQ vt) ∧
        (fun q => eval q N / eval q Dn) (baseQ vt) = eval vt (red0 N) / eval vt (red0 Dn) ∧
        ∀ᶠ q in 𝓝 (baseQ vt), SpecAt eSV q f (eval q N / eval q Dn) := by
  obtain ⟨N, Dn, hD, h1, h2⟩ := h
  refine ⟨N, Dn, hD, h2, fun vt hvt => ?_⟩
  have hb : eval (baseQ vt) Dn ≠ 0 := by rw [eval_baseQ]; exact hvt
  have hcD : Continuous fun q : SV m₁ m₂ m₃ → ℂ => eval q Dn := MvPolynomial.continuous_eval Dn
  have hcN : Continuous fun q : SV m₁ m₂ m₃ → ℂ => eval q N := MvPolynomial.continuous_eval N
  refine ⟨hcN.continuousAt.div hcD.continuousAt hb, by simp only [eval_baseQ], ?_⟩
  filter_upwards [hcD.continuousAt.eventually_ne hb] with q hq
  have hD0 : algebraMap (Rst m₁ m₂ m₃) (Kst m₁ m₂ m₃) Dn ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; rintro rfl; exact hD (map_zero _)
  have hf : f = algebraMap _ _ N / algebraMap _ _ Dn := by rw [eq_div_iff hD0, h1]
  rw [hf]; exact spec_SV_frac N Dn q hq

end S3.G16
