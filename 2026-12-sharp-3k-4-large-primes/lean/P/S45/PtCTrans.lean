import P.S45.PtCChart
import P.S45.PtCPoint

/-!
# S45/PtCTrans — the block structure at the point `(e^t, e^{tb}(y + k))` (rescaled)

`sclE`: the rescaling `e^{tb}` as a linear automorphism. `ptKer_sclE`: `ker ω(e^t, e^{tb} x') = e^{tb} ker L_t(x')`.
`scaled_blockData`: the `BlockData` of `chart_blockData` transported to the point `(e^t, e^{tb}(y + k))`, with the
pointwise kernel `ptKer`, all pairs of `PtIdx`, `K = e^{tb} K_y` and the blocks `e^{tb} W χ`.
-/

open Matrix Module

set_option linter.deprecated false

noncomputable section

namespace Circle

namespace S45

open S3

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- the rescaling as a linear automorphism -/
def sclE (T : Trio m₁ m₂ m₃) (t : ℂ) : (Idx m₁ m₂ m₃ → ℂ) ≃ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
  LinearEquiv.ofLinear (scl T t) (scl T (-t)) (LinearMap.ext fun a => scl_scl_neg T t a)
    (LinearMap.ext fun a => scl_neg_scl T t a)

theorem sclE_coe (T : Trio m₁ m₂ m₃) (t : ℂ) : ((sclE T t : (Idx m₁ m₂ m₃ → ℂ) ≃ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) :
    (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) = scl T t := rfl

theorem sclE_apply (T : Trio m₁ m₂ m₃) (t : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) : sclE T t a = scl T t a := rfl

/-- the kernel at the rescaled point -/
theorem mem_ptKer_sclE (T : Trio m₁ m₂ m₃) (t : ℂ) (x d : Idx m₁ m₂ m₃ → ℂ) :
    d ∈ ptKer T (Complex.exp t) (scl T t x) ↔ scl T (-t) d ∈ LinearMap.ker (T.Lt t x).mulVecLin := by
  have key : ∀ a, (T.Lt t x *ᵥ scl T (-t) d) a =
      Complex.exp (t * (T.startOf a : ℂ)) * (contract (T.tauZ (Complex.exp t)) (scl T t x) *ᵥ d) a := by
    intro a
    simp only [Trio.Lt, mulVec, dotProduct, contract, scl_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
    rw [tauExp_entry]
    have h1 : Complex.exp (-t * (T.startOf w : ℂ)) * Complex.exp (t * (T.startOf w : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (x u * Complex.exp (t * (T.startOf u : ℂ)) * Complex.exp (t * (T.startOf a : ℂ)) *
      T.tauZ (Complex.exp t) u a w * d w) * h1
  rw [ptKer, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  constructor
  · intro h; funext a; rw [key a, h]; simp
  · intro h; funext a
    have := congrFun h a
    rw [key a] at this
    simpa [Complex.exp_ne_zero] using this

theorem ptKer_sclE (T : Trio m₁ m₂ m₃) (t : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    ptKer T (Complex.exp t) (scl T t x) =
      (LinearMap.ker (T.Lt t x).mulVecLin).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) := by
  ext d
  rw [mem_ptKer_sclE, Submodule.mem_map]
  constructor
  · intro h; exact ⟨_, h, scl_scl_neg T t d⟩
  · rintro ⟨d', hd', rfl⟩
    rw [LinearEquiv.coe_coe, sclE_apply, scl_neg_scl]; exact hd'

/-- a pair of `PtIdx` at the rescaled point gives a pair of `ChIdx` -/
def ptToCh (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v k : Idx m₁ m₂ m₃ → ℂ)
    (i : PtIdx T (Complex.exp t) (scl T t (G.y t v + k))) : ChIdx G T t v k :=
  ⟨(scl T (-t) i.1.1, scl T (-t) ∘ₗ i.1.2 ∘ₗ scl T t), (mem_ptKer_sclE T t _ _).1 i.2.1, fun u p => by
    rw [← tau3_eq_tri, ← tau3_eq_tri, tau3_scl, tau3_scl]
    simp only [LinearMap.comp_apply, scl_scl_neg]
    exact i.2.2 (scl T t u) (scl T t p)⟩

/-- **the block structure at the rescaled point** -/
theorem scaled_blockData (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A)
    [hnil : LieRing.IsNilpotent (lieGen (triOps G T t v ρ))]
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (hνk : G.nu t v k ≠ 0)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v) :
    ∃ (β : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) → ℂ)
      (lam : LieModule.Weight ℂ (lieGen (triOps G T t v ρ)) ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) →
        PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) → ℂ),
      BlockData (ptKer T (Complex.exp t) (scl T t (G.y t v + k)))
        ((Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)))
        (fun i : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) => i.1.2) β
        (fun χ : LieModule.Weight ℂ (lieGen (triOps G T t v ρ)) ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) =>
          ((LieModule.genWeightSpace ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) χ :
            Submodule ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)).comap (Ksub G T t v).mkQ).map
              (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) lam := by
  obtain ⟨β, lam, BD⟩ := chart_blockData F CF hk hνk hAk hinv
  have BD' := BD.transport (sclE T t) (ptToCh G T t v k)
    (fun i : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) => i.1.2) (fun i d => by
      show i.1.2 (scl T t d) = scl T t (scl T (-t) (i.1.2 (scl T t d)))
      rw [scl_scl_neg])
  rw [← ptKer_sclE] at BD'
  exact ⟨_, _, BD'⟩

end S45

end Circle
