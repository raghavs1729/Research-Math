import P.S3.GraphPtGlueDefs
import P.S3.Graph16Gen
import P.S3.OrdField
import P.Poly.GenericTransfer

/-!
# S3/GraphPtGlueChart — the glue of the seed: what is used of the chart near `s = 0`

* `RGeneric T Rsp`: generically in `(v, t)`, all three components of `r = p + F(πv)` are nonzero (named input; it
  is what makes `ν_i(wc) = s β_i ≠ 0` near the base point, w2-a6 l.988–992 "generic `(v, t)`").
* `chart_good`: from `ChartNearZero` and `RGeneric`, a generic base point and chart data on an OPEN `N` on which
  (for `s ≠ 0`) all `ν_i(wc) ≠ 0` and the bundle point is the polar point.
* `chart_dom`: the bundle map is not contained in a hypersurface (`polarSubE` is injective).
-/

open MvPolynomial Circle Filter Topology

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}

local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- generically in `(v, t)`, `r_l = p_l + F_l(πv) ≠ 0` for every list `l` -/
def RGeneric (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ, c ≠ 0 ∧
    ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, eval vt c ≠ 0 → ∀ l, pOf T vt l + Rsp.F l (wOf vt) ≠ 0

theorem eval_polarPt (q : SV m₁ m₂ m₃ → ℂ) (P : R) : eval (polarPt q) P = eval q (polarSubE P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algHom_C]
  | add p q' hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => simp only [map_mul, hp, eval_X]; rfl

theorem chart_good (hG : IsFocalChart T Rsp G) (hch : ChartNearZero T Rsp G) (hr : RGeneric T Rsp)
    (c₀ : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (hc₀ : c₀ ≠ 0) :
    ∃ (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (N : Set (SV m₁ m₂ m₃ → ℂ))
      (vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) (βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ),
      IsOpen N ∧ baseQ vt ∈ N ∧ eval vt c₀ ≠ 0 ∧ ‖wOf vt - G.v₀‖ < G.ρ ∧ ChartData T Rsp G vt N vc wc βc ∧
      ∀ q ∈ N, q none ≠ 0 →
        (∀ i, G.nu (Complex.log (1 + q none)) (vc q) (wc q) i ≠ 0) ∧
        ptOf T (Complex.log (1 + q none)) (G.y (Complex.log (1 + q none)) (vc q) + wc q) = polarPt q := by
  obtain ⟨c₁, hc₁, hch⟩ := hch
  obtain ⟨c₂, hc₂, hr⟩ := hr
  have hwc : Continuous (wOf : (Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) → Idx m₁ m₂ m₃ → ℂ) :=
    continuous_pi fun a => MvPolynomial.continuous_eval _
  have hUo : IsOpen {vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ | ‖wOf vt - G.v₀‖ < G.ρ} :=
    isOpen_lt (hwc.sub continuous_const).norm continuous_const
  have hUne : {vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ | ‖wOf vt - G.v₀‖ < G.ρ}.Nonempty := by
    refine ⟨Sum.elim G.v₀ 0, ?_⟩
    show ‖wOf (Sum.elim G.v₀ 0) - G.v₀‖ < G.ρ
    have hz : ∀ l, listSum l G.v₀ = 0 := by
      have := hG.1
      simpa only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] using this
    rw [wOf_of_mem hz, sub_self, norm_zero]
    exact hG.2.2.1
  obtain ⟨vt, hvtU, hvt⟩ : ∃ vt ∈ {vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ | ‖wOf vt - G.v₀‖ < G.ρ},
      eval vt (c₀ * c₁ * c₂) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact (mul_ne_zero (mul_ne_zero hc₀ hc₁) hc₂)
      (CirclePlan.Poly.eq_zero_of_eval_eq_zero_on_open _ hUo hUne hcon)
  simp only [map_mul] at hvt
  have hv0 : eval vt c₀ ≠ 0 := fun h => hvt (by rw [h]; ring)
  have hv1 : eval vt c₁ ≠ 0 := fun h => hvt (by rw [h]; ring)
  have hv2 : eval vt c₂ ≠ 0 := fun h => hvt (by rw [h]; ring)
  obtain ⟨N₀, hN₀, vc, wc, βc, h1, h2, h3, h4, h5, h6, h7⟩ := hch vt hv1 hvtU
  have hB : IsOpen {b : Fin 3 → ℂ | ∀ i, b i ≠ 0} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const
  have hN1 : IsOpen (interior N₀ ∩ βc ⁻¹' {b : Fin 3 → ℂ | ∀ i, b i ≠ 0}) :=
    (h3.mono interior_subset).isOpen_inter_preimage isOpen_interior hB
  have hN2 : IsOpen {q : SV m₁ m₂ m₃ → ℂ | ‖q none‖ < 1} :=
    isOpen_lt (continuous_apply none).norm continuous_const
  refine ⟨vt, (interior N₀ ∩ βc ⁻¹' {b : Fin 3 → ℂ | ∀ i, b i ≠ 0}) ∩ {q | ‖q none‖ < 1}, vc, wc, βc,
    hN1.inter hN2, ?_, hv0, hvtU, ?_, ?_⟩
  · refine ⟨⟨mem_interior_iff_mem_nhds.2 hN₀, fun i => ?_⟩, ?_⟩
    · rw [h6]; exact hr vt hv2 i
    · show ‖baseQ vt none‖ < 1
      simp [baseQ]
  · have hsub : (interior N₀ ∩ βc ⁻¹' {b : Fin 3 → ℂ | ∀ i, b i ≠ 0}) ∩ {q | ‖q none‖ < 1} ⊆ N₀ :=
      fun q hq => interior_subset hq.1.1
    have hbase : baseQ vt ∈ (interior N₀ ∩ βc ⁻¹' {b : Fin 3 → ℂ | ∀ i, b i ≠ 0}) ∩ {q | ‖q none‖ < 1} := by
      refine ⟨⟨mem_interior_iff_mem_nhds.2 hN₀, fun i => ?_⟩, ?_⟩
      · rw [h6]; exact hr vt hv2 i
      · show ‖baseQ vt none‖ < 1
        simp [baseQ]
    exact ⟨(hN1.inter hN2).mem_nhds hbase, h1.mono hsub, h2.mono hsub, h3.mono hsub, h4, h5, h6,
      fun q hq hs => h7 q (hsub hq) hs⟩
  · intro q hq hs
    obtain ⟨-, -, hpp, hνq⟩ := h7 q (interior_subset hq.1.1) hs
    refine ⟨fun i => by rw [hνq i]; exact mul_ne_zero hs (hq.1.2 i), ?_⟩
    have h1ne : 1 + q none ≠ 0 := by
      intro h
      have e : q none = -1 := by linear_combination h
      have hlt : ‖q none‖ < 1 := hq.2
      rw [e] at hlt
      simp at hlt
    funext o
    rcases o with _ | a
    · show Complex.exp (Complex.log (1 + q none)) = polarPt q none
      rw [Complex.exp_log h1ne]
      simp [polarPt, polarSubE]
    · exact (hpp a).symm

/-- the bundle map is not contained in a hypersurface -/
theorem chart_dom (hG : IsFocalChart T Rsp G) (hch : ChartNearZero T Rsp G) (hr : RGeneric T Rsp)
    (P : R) (hP : P ≠ 0) :
    ∃ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v ∧ w ∈ G.Kker T t v ∧
      eval (ptOf T t (G.y t v + w)) P ≠ 0 := by
  obtain ⟨vt, N, vc, wc, βc, hNo, hbase, -, -, hcd, hgood⟩ := chart_good hG hch hr 1 one_ne_zero
  have hne : polarSubE P * X none ≠ 0 :=
    mul_ne_zero (fun h => hP (S3.PV.polarSubE_injective (by rw [h, map_zero]))) (X_ne_zero _)
  obtain ⟨q, hq, hqe⟩ : ∃ q ∈ N, eval q (polarSubE P * X none) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (CirclePlan.Poly.eq_zero_of_eval_eq_zero_on_open _ hNo ⟨_, hbase⟩ hcon)
  rw [map_mul, eval_X] at hqe
  have hs : q none ≠ 0 := fun h => hqe (by rw [h, mul_zero])
  have hPq : eval q (polarSubE P) ≠ 0 := fun h => hqe (by rw [h, zero_mul])
  obtain ⟨hPt, hK, -, -⟩ := hcd.2.2.2.2.2.2.2 q hq hs
  refine ⟨_, _, _, hPt, hK, ?_⟩
  rw [(hgood q hq hs).2, eval_polarPt]
  exact hPq

end S3.GPt

#print axioms S3.GPt.chart_good
#print axioms S3.GPt.chart_dom
