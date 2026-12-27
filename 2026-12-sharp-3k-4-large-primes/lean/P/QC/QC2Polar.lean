import P.S3.PolarI4
import P.QC.QC2Galois

/-!
# QC/QC2Polar — the polar eigenform from the polar pair (`lem:w3-polar` (c))

Source: `w3-orbit.tex` Lemma `lem:w3-polar` (l.120–147), (c): "exactly one joint eigenform `ℓ` takes a value of
negative valuation on some vector of `ℋ_𝒪`; `d_ℓ = 1`", from (b) (two polar eigenvalues `g/s + O(1)` counted with
multiplicity, the others of nonnegative valuation) by `Σ 2d_λ = 2`.

The polar pair is used in the frame of the Theorem A statement: `S3.PolarII T Rsp 𝒰` (conclusions (ii),
(iii) of `S3.PolarAt`, corrected B3.14, `P/S3/PolarI4.lean`, `P/S3/PolarStrong.lean`), for any trio and any
`𝒰 ⊆ H`, in the valued field `Ω ⊇ ℂ(s,v,t)` (`P/S3/OrdField.lean`: fixed extension `V` of the valuation of
`s = z − 1`; "fix an extension of the valuation to a splitting field", `lem:w3-polar`(c)).

`polar_index`: from `PolarII T Rsp 𝒰`, `𝒰 ⊆ H` and all `d ≥ 1`: an index `i₀` with `d_{i₀} = 1`, polar on a
regular section of `𝒰` (`IsPolarOn`), nonzero on some vector of `𝒰`, and a principal index set `J` with
`det ω_J ≠ 0` (for `QC2Galois.d_eq_of_conj`). Steps 1–3 of `S3.PV.ordOne_core` (`P/S3/OrdOneProof.lean`),
which use the trio only.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace Circle.QC2

variable {m₁ m₂ m₃ : ℕ}

/-- `λ_i` takes a value of negative valuation on a regular section of `𝒰` -/
def IsPolarOn {T : Trio m₁ m₂ m₃} (ED : EigenData T) (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (i : Fin ED.n) : Prop :=
  ∃ Y', RegSecE 𝒰 Y' ∧ ¬ val (lamΩ ED i (fun a => φ (Y' a))) ≤ 1

theorem det_omega_ne {T : Trio m₁ m₂ m₃} {J : Finset (Idx m₁ m₂ m₃)} (h : (omJ T J).det ≠ 0) :
    (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := by
  intro h0
  apply h
  have : omJ T J = (Matrix.of fun a b : J => omegaGen T a.1 b.1).map ι := by
    ext a b; simp only [omJ, Matrix.map_apply, Matrix.of_apply, iota_omega]
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

/-- **the polar eigenform of a polar pair** -/
theorem polar_index (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (ED : EigenData T)
    (hd : ∀ s, 1 ≤ ED.d s) (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (hU : 𝒰 ≤ Hgen T)
    (hpol : PolarII T Rsp 𝒰) :
    ∃ i₀ : Fin ED.n, ED.d i₀ = 1 ∧ IsPolarOn ED 𝒰 i₀ ∧ (∃ U ∈ 𝒰, ED.lam i₀ (toBar U) ≠ 0) ∧
      ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
        (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := by
  classical
  obtain ⟨Y', ⟨hspan, hreg⟩, g, hg0, -, J, hJ, hdet, hJ2, hcoef, hint⟩ := hpol
  have hJr : J.card = (omegaGen T).rank := by rw [hJ, rank_chart]
  set N := J.card with hNdef
  have hN : N = ∑ s, 2 * ED.d s := by rw [hJr, ED.sum_d]
  set yh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (Y' a) with hyh
  set xh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (xsE a) with hxh
  obtain ⟨hyW, hylam⟩ := span_facts ED 𝒰 hU Y' hspan
  have hxW : xh ∈ Wsp T := x_mem_Wsp T
  set a : Fin ED.n → Ω m₁ m₂ m₃ := fun s => lamΩ ED s yh with ha
  set δ : Ω m₁ m₂ m₃ := φ (omJ T J).det with hδ
  have hδ' : δ = (Matrix.of fun a b : J => κz (omegaGen T a.1 b.1)).det := by
    rw [hδ, RingHom.map_det]; congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, omJ, κz_apply, iota_omega]
  set P : Polynomial (Ω m₁ m₂ m₃) := ∏ s, (Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s) with hP
  -- step 1: `χ = δ · P`
  have hchi : (chiE T Y' J).map φ = Polynomial.C δ * P := by
    apply Polynomial.funext
    intro μ
    have hw : (fun c => μ * xh c + (-1) * yh c) ∈ Wsp T := by
      have : (fun c => μ * xh c + (-1) * yh c) = μ • xh + (-1 : Ω m₁ m₂ m₃) • yh := rfl
      rw [this]; exact (Wsp T).add_mem ((Wsp T).smul_mem _ hxW) ((Wsp T).smul_mem _ hyW)
    have hf := factorΩ T ED J hJr _ hw
    rw [← hδ'] at hf
    have hlam : ∀ s, lamΩ ED s (fun c => μ * xh c + (-1) * yh c) = μ - a s := by
      intro s; rw [lamΩ_lin, lamΩ_x]; simp [a]; ring
    simp only [hlam] at hf
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP, Polynomial.eval_prod]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hf, chiE, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [contract, map_sum, map_mul, tauZ_map, ← zΩ_eq]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [xh, yh]; ring
  -- step 2: the roots
  have hcoefP : ∀ k, φ ((chiE T Y' J).coeff k) = δ * P.coeff k := fun k => by
    rw [← Polynomial.coeff_map, hchi, Polynomial.coeff_C_mul]
  have hrefmap : ∀ k, ψ ((Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
      Polynomial (Kvt m₁ m₂ m₃)).coeff k) = (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C (ψ g)) ^ 2 :
      Polynomial (Ω m₁ m₂ m₃)).coeff k := fun k => by
    rw [← Polynomial.coeff_map]; simp [Polynomial.map_mul, Polynomial.map_pow]
  have hsv : φ (svE : Kst m₁ m₂ m₃) = sΩ := rfl
  have hφexpr : ∀ e k, φ (svE ^ e * (chiE T Y' J).coeff k / (omJ T J).det) = sΩ ^ e * P.coeff k := by
    intro e k
    have hδ0 : δ ≠ 0 := (map_ne_zero _).2 hdet
    rw [map_div₀, map_mul, map_pow, hcoefP, hsv, ← hδ]
    field_simp
  have h1 : ∀ k ≤ N, val (sΩ ^ (N - k) * P.coeff k - (Polynomial.X ^ (N - 2) *
      (Polynomial.X - Polynomial.C (ψ g)) ^ 2 : Polynomial (Ω m₁ m₂ m₃)).coeff k) < 1 := by
    intro k hk
    have := (regRed_val (hcoef k hk)).2
    rwa [hφexpr, hrefmap] at this
  have h2 : ∀ k ≤ N, val (sΩ ^ 2 * P.coeff k) ≤ 1 := by
    intro k hk
    obtain ⟨g', hg'⟩ := hint k hk
    have := (regRed_val hg').1
    rwa [hφexpr] at this
  rw [hN] at h1 h2 hJ2
  obtain ⟨i₀, hdi, hsi, -⟩ := roots_polar V a ED.d hd val_s_lt (val_ψ_unit hg0) hJ2 h1 h2
  -- step 3: valuations
  have hgu : val (ψ g) = 1 := val_ψ_unit hg0
  have hsa : val (sΩ * a i₀) = 1 := by
    rw [← hgu]; exact Valuation.map_eq_of_sub_lt _ (by rw [hgu]; exact hsi)
  have ha0 : a i₀ ≠ 0 := by intro h; rw [h, mul_zero, map_zero] at hsa; exact zero_ne_one hsa
  have hva : ¬ val (a i₀) ≤ 1 := by
    intro h
    have : val (sΩ * a i₀) < 1 := by
      rw [map_mul]
      calc val (sΩ : Ω m₁ m₂ m₃) * val (a i₀) ≤ val (sΩ : Ω m₁ m₂ m₃) * 1 := mul_le_mul' le_rfl h
        _ < 1 := by rw [mul_one]; exact val_s_lt
    rw [hsa] at this; exact lt_irrefl _ this
  refine ⟨i₀, hdi, ⟨Y', ⟨hspan, hreg⟩, hva⟩, ?_, J, hJr, det_omega_ne hdet⟩
  by_contra hall
  push Not at hall
  exact ha0 (hylam i₀ hall)

end Circle.QC2
