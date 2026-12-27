import P.S45.ChartOneGal
import P.S45.ChartOneVal

/-!
# S45/ChartOneField — polynomial kernel fields at a branch homomorphism; distinct eigenforms; branch values

* `pv_polyBar`: the value of a polynomial in the coordinates is its evaluation at the point.
* `kernel_of_field`: for a polynomial kernel field `Y` and a branch homomorphism at `p` (with `z⁻¹` in the
  subalgebra), `ω(p) Y(p) = 0`, i.e. `contract τ_{p_z} p_x *ᵥ Y(p) = 0`.
* `exists_field_ne`: two different eigenforms differ on some polynomial kernel field.
* `branchVal_of_hom`: the values of the coefficients `λ_s(e_a)` under a branch homomorphism are `BranchVal`.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃

/-- a polynomial in the coordinates, in `K̄` -/
abbrev polyBar' (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : 𝕂 :=
  algebraMap Kz 𝕂 (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) Kz q)

theorem polyBar'_eq_aeval (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    polyBar' q = MvPolynomial.aeval (fun o => gco o) q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, polyBar', ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [polyBar', map_add, map_add, ← polyBar', ← polyBar', hp, hq, map_add]
  | mul_X p o hp =>
    rw [polyBar', map_mul, map_mul, ← polyBar', hp, map_mul, MvPolynomial.aeval_X]
    rfl

theorem polyBar'_mem {k : ℕ} (f : Fin k → 𝕂) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : polyBar' q ∈ specAlg f := by
  rw [polyBar'_eq_aeval]; exact aeval_mem_sub _ (fun o => gco_mem f o) q

theorem aevalG_mem {k : ℕ} (f : Fin k → 𝕂) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    MvPolynomial.aeval (fun o => gco o) q ∈ specAlg f := aeval_mem_sub _ (fun o => gco_mem f o) q

theorem pv_polyBar {k : ℕ} {f : Fin k → 𝕂} (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ}
    (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o) (q : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    pv φ (polyBar' q) (polyBar'_mem f q) = MvPolynomial.eval p q := by
  rw [pv_congr φ (polyBar'_eq_aeval q) _ (aevalG_mem f q)]
  induction q using MvPolynomial.induction_on with
  | C a => rw [pv_congr φ (MvPolynomial.aeval_C _ a) _ (Subalgebra.algebraMap_mem _ a), pv_algebraMap, eval_C]
  | add p q hp hq =>
    rw [pv_congr φ (map_add _ p q) _ (add_mem (aevalG_mem f p) (aevalG_mem f q)),
      pv_add φ _ _ (aevalG_mem f p) (aevalG_mem f q), hp, hq, map_add]
  | mul_X p o hp =>
    rw [pv_congr φ (by rw [map_mul, MvPolynomial.aeval_X]) _ (mul_mem (aevalG_mem f p) (gco_mem f o)),
      pv_mul φ _ _ (aevalG_mem f p) (gco_mem f o), hp, pv_gco φ hφ, eval_mul, eval_X]

/-- **a polynomial kernel field is a kernel vector at the point of a branch homomorphism** -/
theorem kernel_of_field {k : ℕ} {f : Fin k → 𝕂} (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ}
    (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o) (hzi : (zF 𝕂 T)⁻¹ ∈ specAlg f)
    {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hY : PolyKernelField T Y) :
    contract (T.tauZ (p none)) (fun a => p (some a)) *ᵥ (fun a => MvPolynomial.eval p (Y a)) = 0 := by
  have h0 := toBar_mem (T := T) hY
  rw [kerF, LinearMap.mem_ker, mulVecLin_apply] at h0
  funext v
  have hv0 := congrFun h0 v
  simp only [mulVec, dotProduct, contract, Pi.zero_apply] at hv0 ⊢
  have hv : ∑ w, (∑ u, xF 𝕂 T u * T.tauZ (zF 𝕂 T) u v w) * polyBar' (Y w) = 0 := hv0
  have hm : ∀ w, (∑ u, xF 𝕂 T u * T.tauZ (zF 𝕂 T) u v w) * polyBar' (Y w) ∈
      specAlg f := fun w =>
    mul_mem (Subalgebra.sum_mem _ fun u _ => mul_mem (xF_mem (T := T) u) (tauZ_mem hzi u v w))
      (polyBar'_mem f (Y w))
  have h1 := pv_congr φ hv (Subalgebra.sum_mem _ fun w _ => hm w) (zero_mem _)
  rw [pv_zero, pv_sum φ _ _ hm] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pv_mul φ _ _ (Subalgebra.sum_mem _ fun u _ => mul_mem (xF_mem (T := T) u) (tauZ_mem hzi u v w))
    (polyBar'_mem f (Y w)), pv_sum φ _ _ (fun u => mul_mem (xF_mem (T := T) u) (tauZ_mem hzi u v w))]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [pv_mul φ _ _ (xF_mem (T := T) u) (tauZ_mem hzi u v w), pv_tauZ φ hφ hzi]
    congr 1
    exact (hφ (some u)).symm
  · exact (pv_polyBar φ hφ (Y w)).symm

/-- **two different eigenforms differ on a polynomial kernel field** -/
theorem exists_field_ne (ED : EigenData T) {u u' : Fin ED.n} (huu : u ≠ u') :
    ∃ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField T Y ∧
      ED.lam u (toBar fun a => algebraMap _ Kz (Y a)) ≠ ED.lam u' (toBar fun a => algebraMap _ Kz (Y a)) := by
  classical
  obtain ⟨h, hh, hne⟩ := ED.distinct u u' huu
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (Finset.univ.image h)
  have hb' : ∀ a, ∃ q : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      algebraMap _ Kz q = (b : MvPolynomial (ZX m₁ m₂ m₃) ℂ) • h a := fun a => by
    obtain ⟨q, hq⟩ := hb (h a) (Finset.mem_image_of_mem h (Finset.mem_univ a))
    exact ⟨q, hq⟩
  choose Y hY using hb'
  have hYh : (fun a => algebraMap _ Kz (Y a)) = (algebraMap _ Kz (b : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) • h := by
    funext a; rw [hY a, Pi.smul_apply, Algebra.smul_def]; rfl
  refine ⟨Y, ?_, ?_⟩
  · show (fun a => algebraMap _ Kz (Y a)) ∈ Hgen T
    rw [hYh]; exact Submodule.smul_mem _ _ hh
  · have htb : toBar (fun a => algebraMap _ Kz (Y a)) =
        (algebraMap Kz 𝕂 (algebraMap _ Kz (b : MvPolynomial (ZX m₁ m₂ m₃) ℂ))) • toBar h := by
      rw [hYh]; funext a; simp [toBar, Algebra.smul_def]
    rw [htb, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hb0 : algebraMap Kz 𝕂 (algebraMap _ Kz (b : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Kz 𝕂).injective,
        map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact nonZeroDivisors.coe_ne_zero b
    exact fun h' => hne (mul_left_cancel₀ hb0 h')

/-- the values of the eigenform coefficients under a branch homomorphism -/
def lamV {k : ℕ} {f : Fin k → 𝕂} (ED : EigenData T) (hlam : ∀ s a, lamC ED s a ∈ specAlg f)
    (φ : specAlg f →ₐ[ℂ] ℂ) : Fin ED.n → Idx m₁ m₂ m₃ → ℂ := fun s a => φ ⟨lamC ED s a, hlam s a⟩

/-- **the values of the coefficients are branch values** -/
theorem branchVal_of_hom {k : ℕ} {f : Fin k → 𝕂} (ED : EigenData T) (hlam : ∀ s a, lamC ED s a ∈ specAlg f)
    (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ} (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o) :
    S3.G16.BranchVal ED p (lamV ED hlam φ) := by
  intro P hP
  have hmem : ∀ i, Sum.elim (fun o => gco o) (fun sa : Fin ED.n × Idx m₁ m₂ m₃ => lamC ED sa.1 sa.2) i ∈
      specAlg f := by
    intro i; rcases i with o | sa
    · exact gco_mem f o
    · exact hlam sa.1 sa.2
  have he : MvPolynomial.aeval (S3.G16.eigVals ED) P =
      MvPolynomial.aeval (Sum.elim (fun o => gco o) (fun sa => lamC ED sa.1 sa.2)) P := by
    congr 1
  rw [he] at hP
  -- lift the evaluation into the subalgebra
  set g : ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃) → specAlg f := fun i => ⟨_, hmem i⟩
  have hlift : ((MvPolynomial.aeval g P : specAlg f) : 𝕂) =
      MvPolynomial.aeval (Sum.elim (fun o => gco o) (fun sa => lamC ED sa.1 sa.2)) P := by
    rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  have h0 : MvPolynomial.aeval g P = 0 := Subtype.ext (by rw [hlift, hP]; rfl)
  have h1 := congrArg φ h0
  rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h1
  have h2 : (fun i => φ (g i)) = Sum.elim p (fun sa => lamV ED hlam φ sa.1 sa.2) := by
    funext i; rcases i with o | sa
    · exact hφ o
    · rfl
  rw [← h1, MvPolynomial.aeval_eq_eval, ← h2]

end S45

end Circle
