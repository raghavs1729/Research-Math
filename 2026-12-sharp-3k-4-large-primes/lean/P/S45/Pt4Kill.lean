import P.S3.ChartHessGen
import P.S45.Chart4Hol

/-!
# S45/Pt4Kill — `d_v ν_i` kills `K_y ∩ ker ν_i` (block the local chart, item 2, algebraic half)

Paper: `w2-a7.tex` l.436–441 (proof of `lem:w2-log`): `d_v ν_i` is a multiple of `Θ_i(v_y, ·)`, which kills
`K_y ∩ ker ν_i = H₀ ⊕ ℂ h_j ⊕ ℂ h_l` (`lem:w2-central` (c), (d)). Here: at a chart point with the pointwise
conclusion of `S3.generic_package` (`HessPt`), `d²G_i(w, π_i k) = 0` for `w ∈ E`, `k ∈ K`, `ν_i(k) = 0`
(`d2G_kill`), from `S3.GoodPt.theta_kill`, `S3.d2G_sep`, `S3.d2G_symm`.
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the pointwise conclusion of `S3.generic_package`: a good point with identity (2) and lifts with identity (1) -/
def HessPt (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∃ Q : S3.GoodPt G T t v, S3.Hess2 G T t v Q.ρ₀ ∧ ∃ vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ,
    (∀ j, vs j ∈ G.Kker T t v) ∧ (∀ j, G.nu t v (vs j) = Pi.single j 1) ∧ S3.Ident1 G T t v Q.ρ₀ vs

/-- **`d_v ν_i` kills `K ∩ ker ν_i`**: `d²G_i(w, π_i k) = 0` for `w ∈ E` -/
theorem d2G_kill {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hn : S3.Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : S3.Sep G) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}
    (hpt : G.Pt t v) (H : HessPt G T t v) (i : Fin 3) {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v)
    (hki : G.nu t v k i = 0) {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    G.d2G t v i w (FocalChart.projL i k) = 0 := by
  obtain ⟨Q, H2, vs, hvs, hνvs, h1⟩ := H
  have hvsl : v ∈ S3.slice G t := S3.pt_mem_box G hpt
  have hΘ := Q.theta_kill hn hG hsep hpt H2 hvs hνvs h1 i hk hki w
  rw [FocalChart.Theta] at hΘ
  have h0 := (mul_eq_zero.1 hΘ).resolve_left Q.hρ0
  rw [S3.d2G_sep holFDeriv_S3 hG hsep hvsl hpt.2.2.1 i hw (S3.projL_mem_E hn i k),
    S3.d2G_symm holFDeriv_S3 hG hvsl, ← S3.projL_of_mem_E hw i]
  exact h0

/-- `HessPt` at every point of a sub-chart at a generic base point (`S3.generic_package`) -/
theorem hessPt_generic (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃)
    (hG : IsFocalChart MM.T Rsp G) (hsep : S3.Sep G) (hb4 : bDs MM.T = bEs MM.T) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
      ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v →
        G.Pt t v ∧ HessPt G MM.T t v := by
  obtain ⟨c, hc, H⟩ := S3.generic_package holFDeriv_S3 hU hstrip MM Rsp G hG hsep hb4
  refine ⟨c, hc, fun x hx hxρ => ?_⟩
  obtain ⟨δ, hδ, Hδ⟩ := H x hx hxρ
  exact ⟨δ, hδ, fun t v hpt => Hδ t v hpt⟩

end S45

end Circle
