import P.QD.MixedCore
import P.QD.Mixed
import P.QD.NormBridge
import P.S45.DistOne
import P.S45.DistCanon
import P.S45.DistNormBridge
import P.S45.SepPolar

/-!
# S45/GapMix — `prop:w2-mixed` at the distinguished active form (the skeleton's `gap_mix`)

Source: w2-a7.tex `prop:w2-mixed` (steps "Width", "Vanishing at one", "Consequences"). Port of the quarter's
`QD.quarter_mixed_zero_dist` (`P/QD/Mixed.lean`) to the circle:

* `M = ∏_{s∈Δ} ∂_u∂_v log S_s = 0` by the quarter's `QD.mixed_zero_tangent` (stated over any trio), with
  the family of active forms of `section4_of_chart` (chart inputs (N), (C), (L), (Sub));
* the norm count only for `L` with tangent prime factors involving `x`: the circle's `hnorm_of_grid` (B4.8, `b = 2`,
  `2a < 1`), where `L` is primitive (`QD.laurentPrimitive_of_fac`) and `L(1,·) ≢ 0` on `E`
  (`QD.aeval_genE_ne_zero_of_fac` with B4.7 (d), `TangentEInput`);
* the vanishing at `z = 1` from `DistOne` (`hone_of_chart`);
* every factor vanishes (`QD.mixed_each_zero`), and any active form of `s₀` has the same `S` (`sval_unique`).

`mix_of_chart` is the skeleton's `gap_mix` for any active form `AF` of `s₀` (in the skeleton `D.AF`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **`prop:w2-mixed` at an active form of the distinguished eigenform** (the skeleton's `gap_mix`) -/
theorem mix_of_chart (hΔ : IsPositiveActive MM S3 ED Δ) (ha : MM.T.A.mass < 1 / 2)
    (hgrid : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L 2 ε κ Q)
    (hE : TangentEInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ) (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) (hC : DistConst ED Dx s₀)
    (hL : DistLog N Dx) (hSub : DistSub N Dx) (O : DistOne N Dx) (AF₀ : ActiveForm ED Δ Dx s₀) :
    ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      Dx u (Dx v (Sval 𝕂 MM.T AF₀.ρ AF₀.nv) / Sval 𝕂 MM.T AF₀.ρ AF₀.nv) = 0 := by
  classical
  obtain ⟨AF, h4, -⟩ := section4_of_chart MM S3 ED Δ hΔ Dx hDx hs₀ N hC hL hSub
  have hU := conormalUnique_hU MM S3 ED Δ hΔ hs₀ N
  have horb : ED.IsOrbit ↑Δ := hΔ.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hcl := galClosed_of_positive hΔ
  have hd1 := positive_d hΔ
  have hd : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  have hne := positive_nonempty hΔ
  have hst : GStable ED Δ := fun σ _ hg => act_Gsp hcl σ hg
  have hcan := hcan_of_unique hDx hcl hd hU AF
  have hS : ∀ s : Δ, Sval 𝕂 MM.T (AF s).ρ (AF s).nv ≠ 0 := fun s => (h4 s).1.1
  have hi := fun s : Δ => (h4 s).1.2.1
  have hii := fun s : Δ => (h4 s).1.2.2.1
  have hiii := fun s : Δ => (h4 s).1.2.2.2
  have hex : ∃ Y, PosField MM S3 ED Δ Y := by
    obtain ⟨𝒰, h𝒰, -⟩ := polarE_iff.1 hP
    refine ⟨0, 𝒰, h𝒰, ?_⟩
    have h0 : (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
        ((0 : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) a)) = 0 := by funext a; simp
    rw [h0]; exact Submodule.zero_mem _
  have hnorm : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, L ≠ 0 →
      (∀ p, Irreducible p → p ∣ L → (∃ a, some a ∈ p.vars) ∧ Tangent ED Δ p) →
      (∀ Y, PosField MM S3 ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ 2) → width MM.T 1 L < 1 := by
    intro L hL0 hfac hdiv
    have hLp : LaurentPrimitive L := QD.laurentPrimitive_of_fac fun p hp hpL => (hfac p hp hpL).1
    have hLE : aeval genE (atOne L) ≠ 0 := QD.aeval_genE_ne_zero_of_fac hL0 fun p hp hpL =>
      hE p hp (QD.laurentPrimitive_of_fac fun q hq hqp => (hfac q hq (hqp.trans hpL)).1)
        (hfac p hp hpL).1 (hfac p hp hpL).2
    exact hnorm_of_grid MM S3 ED Δ hΔ ha hgrid L hL0 hLp hLE hdiv
  have hM : ∀ u w : Idx m₁ m₂ m₃, listOf u ≠ listOf w → mixedMΔ AF u w = 0 := by
    intro u w huw
    exact QD.mixed_zero_tangent hDx hst AF (canonical_of hcl hd AF hcan) hS hi hii hiii u w huw
      (mixed_rat_of hDx hcl hd AF hcan u w (xF_mem_kerF (T := MM.T))).1 (PosField MM S3 ED Δ) hex
      (fun Y hY => kerF_le_Gsp hne (toBar_mem_kerF (posField_props hΔ hY).1))
      (fun Y hY => toBar_mem_kerF (posField_props hΔ hY).1)
      (fun Y hY => (mixed_rat_of hDx hcl hd AF hcan u w (toBar_mem_kerF (posField_props hΔ hY).1)).2)
      (fun Y hY D hD s v' hv' => le_one_of_integral hD hv' (hint_of ED hd1 (posField_props hΔ hY).1 s))
      (fun Y hY D hD => hnil_of hst hDx hD Y
        (hJN_of ED hDx hne (posField_props hΔ hY).1 (posField_props hΔ hY).2))
      hnorm
      (hone_of_chart MM S3 ED Δ hΔ Dx hDx hs₀ N hC O AF u w huw)
  intro u v huv
  have hSeq : Sval 𝕂 MM.T AF₀.ρ AF₀.nv = Sval 𝕂 MM.T (AF ⟨s₀, hs₀⟩).ρ (AF ⟨s₀, hs₀⟩).nv :=
    sval_unique (hU s₀ hs₀) (tau_nondeg (hd s₀ hs₀)) AF₀ (AF ⟨s₀, hs₀⟩)
  rw [hSeq]
  exact QD.mixed_each_zero hDx horb AF hcan u v (hM u v huv) ⟨s₀, hs₀⟩

end Sep

end S45

end Circle
