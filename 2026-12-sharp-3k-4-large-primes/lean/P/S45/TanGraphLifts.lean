import P.S45.TanGraphChartBaseStmt
import P.S3.ChartNormalGen
import P.S45.AlgBranchHol

/-!
# S45/TanGraphLifts — `ChartLifts` (sub-statement 1 of `ChartBase`)

Near a generic base point `(0, v₁)` (`S3.generic_block`, `‖v₁ − v₀‖ < ρ`) the Cramer kernel vectors
`uz_l(z)` (`l = 0, 1, 2`) are holomorphic in `z = (t, v)`, lie in `K` at chart points (`S3.local_nondeg`), and the
matrix `M(z) = (ν_z(uz_l(z)))_{l,i}` is holomorphic (`S3.differentiableAt_nu`, needs `HolFDeriv`, proved as
`AlgBranch.holFDeriv`) with `det M = S3.denF ≠ 0` near `(0, v₁)` (`S3.denF_zero`). The lifts are
`h_j = det(M)⁻¹ Σ_l cof(M)_{l j} uz_l` (cofactors as cross products of the rows).
-/

open Matrix Module Circle Fuchs Filter Topology S3

noncomputable section

namespace Circle

namespace S45

namespace TG

variable {m₁ m₂ m₃ : ℕ}

/-- cross product in `ℂ³` -/
def crs (a b : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- cofactor identity: `Σ_l cof_{l j} M_{l i} = δ_{ij} det M` -/
theorem crs_id (a b c : Fin 3 → ℂ) (j i : Fin 3) :
    crs b c j * a i + crs c a j * b i + crs a b j * c i = if i = j then S3.det3 a b c else 0 := by
  fin_cases i <;> fin_cases j <;> simp [crs, S3.det3] <;> ring

theorem differentiableAt_crs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b : E → Fin 3 → ℂ} {z : E}
    (ha : ∀ i, DifferentiableAt ℂ (fun z => a z i) z) (hb : ∀ i, DifferentiableAt ℂ (fun z => b z i) z)
    (j : Fin 3) : DifferentiableAt ℂ (fun z => crs (a z) (b z) j) z := by
  fin_cases j
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  · exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

/-- `ν` of the kernel vectors -/
def nuU (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (l : Fin 3) : Fin 3 → ℂ :=
  G.nu z.1 z.2 (uz T hn J (pu G) z l)

/-- the lifts -/
def hLift (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (j : Fin 3) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : Idx m₁ m₂ m₃ → ℂ :=
  (denF T hn J G z)⁻¹ • (crs (nuU T hn J G z 1) (nuU T hn J G z 2) j • uz T hn J (pu G) z 0 +
    crs (nuU T hn J G z 2) (nuU T hn J G z 0) j • uz T hn J (pu G) z 1 +
    crs (nuU T hn J G z 0) (nuU T hn J G z 1) j • uz T hn J (pu G) z 2)

theorem denF_eq (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (G : FocalChart m₁ m₂ m₃)
    (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) :
    denF T hn J G z = S3.det3 (nuU T hn J G z 0) (nuU T hn J G z 1) (nuU T hn J G z 2) := rfl

theorem nu_hLift (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    (G : FocalChart m₁ m₂ m₃) (j : Fin 3) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (hd : denF T hn J G z ≠ 0) :
    G.nu z.1 z.2 (hLift T hn J G j z) = Pi.single j 1 := by
  funext i
  have e : G.nu z.1 z.2 (hLift T hn J G j z) i = (denF T hn J G z)⁻¹ *
      (crs (nuU T hn J G z 1) (nuU T hn J G z 2) j * nuU T hn J G z 0 i +
        crs (nuU T hn J G z 2) (nuU T hn J G z 0) j * nuU T hn J G z 1 i +
        crs (nuU T hn J G z 0) (nuU T hn J G z 1) j * nuU T hn J G z 2 i) := by
    rw [← nuL_apply, hLift, map_smul, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [nuL_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rfl
  rw [e, crs_id, ← denF_eq, Pi.single_apply]
  split_ifs
  · exact inv_mul_cancel₀ hd
  · exact mul_zero _

theorem hLift_mem (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    (G : FocalChart m₁ m₂ m₃) (j : Fin 3) (z : ℂ × (Idx m₁ m₂ m₃ → ℂ))
    (hu : ∀ l, uz T hn J (pu G) z l ∈ G.Kker T z.1 z.2) : hLift T hn J G j z ∈ G.Kker T z.1 z.2 := by
  simp only [FocalChart.Kker, Set.mem_setOf_eq] at hu ⊢
  rw [hLift, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hu 0, hu 1, hu 2]
  simp only [smul_zero, add_zero]

theorem differentiableAt_hLift (hHol : HolFDeriv) {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hn : Nonempty3 m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hG : IsFocalChart T Rsp G)
    {z : ℂ × (Idx m₁ m₂ m₃ → ℂ)} (hz : z ∈ box G) (hd : denF T hn J G z ≠ 0) (j : Fin 3) :
    DifferentiableAt ℂ (hLift T hn J G j) z := by
  have hU := fun l => differentiableAt_uz hn J hG hz l
  have hN : ∀ l i, DifferentiableAt ℂ (fun z => nuU T hn J G z l i) z := fun l i =>
    differentiableAt_nu hHol hG hz (hU l) i
  have hD := (differentiableAt_denF hHol hn J hG hz).inv hd
  have hc := fun l l' => differentiableAt_crs (a := fun z => nuU T hn J G z l) (b := fun z => nuU T hn J G z l')
    (hN l) (hN l') j
  have h1 := (hc 1 2).smul (hU 0)
  have h2 := (hc 2 0).smul (hU 1)
  have h3 := (hc 0 1).smul (hU 2)
  have h4 := hD.smul ((h1.add h2).add h3)
  exact h4

/-- `ChartLifts` from the library fact `HolFDeriv` -/
theorem chartLifts_aux (hHol : HolFDeriv) (MM : MatchedMinimum m₁ m₂ m₃) (D : S3Data MM.T) : ChartLifts MM D := by
  classical
  have hn := nonempty3_of_MM MM
  have hG := D.hG
  obtain ⟨J, c, hJ, hcard, hc, hcA⟩ := generic_block MM.T hn
  obtain ⟨x, hx, hxv⟩ : ∃ x, MvPolynomial.eval x c ≠ 0 ∧ ‖projE' x - D.G.v₀‖ < D.G.ρ := by
    have hd := dense_eval_ne_zero hc
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - D.G.v₀‖ < D.G.ρ} :=
      isOpen_lt (continuous_projE'.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨D.G.v₀, by
      show ‖projE' D.G.v₀ - D.G.v₀‖ < D.G.ρ
      rw [projE'_of_mem hG.1, sub_self, norm_zero]; exact hG.2.2.1⟩
    exact ⟨x, hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  have hA₁ := hcA x hx
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := ((0 : ℂ), v₁) with hz₀def
  have hz₀ : z₀ ∈ box D.G := (mem_box_iff D.G z₀).2 ⟨by show ‖(0 : ℂ)‖ < D.G.ε; simpa using hG.2.1, hxv⟩
  have hΔ0 : blkF MM.T hn J D.G z₀ ≠ 0 := by
    show ((Mt MM.T hn z₀ (pu D.G z₀)).submatrix (jv J) (jv J)).det ≠ 0
    rw [Mt_zero_sub MM.T hn hJ]; exact hA₁
  have cden : ContinuousAt (denF MM.T hn J D.G) z₀ := (differentiableAt_denF hHol hn J hG hz₀).continuousAt
  have hden₀ : denF MM.T hn J D.G z₀ ≠ 0 := by
    rw [hz₀def, denF_zero hn hJ]; exact pow_ne_zero _ hΔ0
  have hboxev : ∀ᶠ z in 𝓝 z₀, z ∈ box D.G := (isOpen_box D.G).mem_nhds hz₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((local_nondeg hn hG hJ hcard hxv hA₁).and (hboxev.and (cden.eventually_ne hden₀)))
  have ht₁ : dist (((δ / 2 : ℝ) : ℂ), v₁) z₀ < δ := by
    rw [hz₀def, Prod.dist_eq, dist_self, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    rw [max_lt_iff]; constructor <;> linarith
  have ht₁0 : (((δ / 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  refine ⟨((δ / 2 : ℝ) : ℂ), v₁, ((hball ht₁).1 ht₁0 hv₁).1, Metric.ball z₀ δ, Metric.isOpen_ball,
    Metric.mem_ball.2 ht₁, hLift MM.T hn J D.G, ?_, ?_⟩
  · intro j z hz
    have hz' := hball (Metric.mem_ball.1 hz)
    exact (differentiableAt_hLift hHol hn J hG hz'.2.1 hz'.2.2 j).differentiableWithinAt
  · intro tv htv hpt j
    have hz' := hball (Metric.mem_ball.1 htv)
    obtain ⟨-, -, hK, -⟩ := hz'.1 (norm_pos_iff.1 hpt.1) hpt.2.2.1
    exact ⟨hLift_mem MM.T hn J D.G j tv fun l => (mem_Kker_iff _ _ _ _ _).2 (hK l),
      nu_hLift MM.T hn J D.G j tv hz'.2.2⟩

/-- **sub-statement 1** (`ChartLifts`) -/
theorem chartLifts_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (_hsep : ChartSepC S3.G) :
    ChartLifts MM S3 :=
  chartLifts_aux (fun n f U hU hf => AlgBranch.holFDeriv n f U hU hf) MM S3

end TG

end S45

end Circle
