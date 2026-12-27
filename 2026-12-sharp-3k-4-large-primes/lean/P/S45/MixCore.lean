import P.S45.GapMix
import P.S45.DistOneCT
import P.QD.QSepPinned

/-!
# S45/MixCore — `prop:w2-mixed` / `prop:w3-mixed` at the distinguished form over any trio (the quarter's `qgap_mix`)

Source: w2-a7.tex `prop:w2-mixed`; at the quarter w3-norm.tex `prop:w3-mixed` ("the proof of `prop:w2-mixed` applies
… `lem:w3-norm` with `b = 2` gives `w(Λ) ≤ 2a = 1/2 < 1`").

* `hone_ct`: the vanishing at `z = 1` from `DistOne` (`hone_of_chart` over a trio with nonempty lists).
* **`mix_core`**: for a family of active forms with the section-4 equations, unique conormals, a class of positive
  fields with the norm count for tangent `L`, and the vanishing at one, every active form of `s₀ ∈ Δ` has
  `∂_u∂_v log S = 0` across lists (`QD.mixed_zero_tangent`, `QD.mixed_each_zero`, `sval_unique`). Any trio.
* **`q_mix_of`**: the quarter's `qgap_mix`: `mix_core` with the family of `section4_of` from the distinguished form,
  the quarter fields `QField`, the norm count at `b = 2` (hypothesis `hW2`, the skeleton's `normEstimateCP_A … 2`),
  B4.7 (d) at the quarter (`QTangentEAt`), and `DistOne` from `distOne_ct` (`hO`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **the vanishing at `z = 1`** from `DistOne` over a trio -/
theorem hone_ct (hn3 : S3.Nonempty3 m₁ m₂ m₃) (horb : ED.IsOrbit ↑Δ) (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) (hC : DistConst ED Dx s₀) (O : DistOne N Dx)
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1) (u w' : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w') :
    ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 →
      polyBar B * mixedMΔ AF u w' = polyBar A → atOne A = 0 := by
  classical
  have hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ := ⟨hn3.h₁, hn3.h₂, hn3.h₃⟩
  refine hone_of_small O.padic (prod_small _ ⟨s₀, hs₀⟩ ?_ fun s => mixed_reg O.v O.logreg u w' _)
  show O.v (Dx u (Dx w' (Sval 𝕂 T (AF ⟨s₀, hs₀⟩).ρ (AF ⟨s₀, hs₀⟩).nv) /
    Sval 𝕂 T (AF ⟨s₀, hs₀⟩).ρ (AF ⟨s₀, hs₀⟩).nv)) < 1
  rw [sval_chart_ct hn3 ED horb hDx hs₀ N hC (AF ⟨s₀, hs₀⟩)]
  exact mixed_small hpos hDx N O huw

/-- **`prop:w2-mixed` at an active form of `s₀`, over any trio** -/
theorem mix_core (hDx : PdExt Dx) (horb : ED.IsOrbit ↑Δ) (hcl : GalClosed ED Δ) (hd1 : ∀ s ∈ Δ, ED.d s = 1)
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) (h4 : ∀ s, Section4 (AF s)) (hU : ∀ t ∈ Δ, ConormalUnique ED t)
    (PosF : (Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) → Prop) (hex : ∃ Y, PosF Y)
    (hPF : ∀ Y, PosF Y → PolyKernelField T Y ∧
      ∀ t ∉ Δ, ED.lam t (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = 0)
    (hnorm : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, L ≠ 0 →
      (∀ p, Irreducible p → p ∣ L → (∃ a, some a ∈ p.vars) ∧ Tangent ED Δ p) →
      (∀ Y, PosF Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ 2) → width T 1 L < 1)
    (hone : ∀ u w' : Idx m₁ m₂ m₃, listOf u ≠ listOf w' → ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 →
      polyBar B * mixedMΔ AF u w' = polyBar A → atOne A = 0)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (AF₀ : ActiveForm ED Δ Dx s₀) :
    ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      Dx u (Dx v (Sval 𝕂 T AF₀.ρ AF₀.nv) / Sval 𝕂 T AF₀.ρ AF₀.nv) = 0 := by
  classical
  have hd : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  have hne : Δ.Nonempty := ⟨s₀, hs₀⟩
  have hst : GStable ED Δ := fun σ _ hg => act_Gsp hcl σ hg
  have hcan := hcan_of_unique hDx hcl hd hU AF
  have hS : ∀ s : Δ, Sval 𝕂 T (AF s).ρ (AF s).nv ≠ 0 := fun s => (h4 s).1.1
  have hi := fun s : Δ => (h4 s).1.2.1
  have hii := fun s : Δ => (h4 s).1.2.2.1
  have hiii := fun s : Δ => (h4 s).1.2.2.2
  have hM : ∀ u w : Idx m₁ m₂ m₃, listOf u ≠ listOf w → mixedMΔ AF u w = 0 := by
    intro u w huw
    exact QD.mixed_zero_tangent hDx hst AF (canonical_of hcl hd AF hcan) hS hi hii hiii u w huw
      (mixed_rat_of hDx hcl hd AF hcan u w (xF_mem_kerF (T := T))).1 PosF hex
      (fun Y hY => kerF_le_Gsp hne (toBar_mem_kerF (hPF Y hY).1))
      (fun Y hY => toBar_mem_kerF (hPF Y hY).1)
      (fun Y hY => (mixed_rat_of hDx hcl hd AF hcan u w (toBar_mem_kerF (hPF Y hY).1)).2)
      (fun Y hY D hD s v' hv' => le_one_of_integral hD hv' (hint_of ED hd1 (hPF Y hY).1 s))
      (fun Y hY D hD => hnil_of hst hDx hD Y (hJN_of ED hDx hne (hPF Y hY).1 (hPF Y hY).2))
      hnorm (hone u w huw)
  intro u v huv
  have hSeq : Sval 𝕂 T AF₀.ρ AF₀.nv = Sval 𝕂 T (AF ⟨s₀, hs₀⟩).ρ (AF ⟨s₀, hs₀⟩).nv :=
    sval_unique (hU s₀ hs₀) (tau_nondeg (hd s₀ hs₀)) AF₀ (AF ⟨s₀, hs₀⟩)
  rw [hSeq]
  exact QD.mixed_each_zero hDx horb AF hcan u v (hM u v huv) ⟨s₀, hs₀⟩

end Sep

end S45

namespace QD

open S45 S45.Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **the quarter's `qgap_mix`** -/
theorem q_mix_of {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) (hC : DistConst ED Dx s₀)
    (D₀ : Distinguished ED Δ Dx s₀) (hU : ∀ t ∈ Δ, ConormalUnique ED t) (O : DistOne N Dx)
    (hE : QTangentEAt ED Δ)
    (hW2 : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, LaurentPrimitive L → aeval genE (atOne L) ≠ 0 →
      (∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P ^ 2) →
      width QM.T 1 L ≤ (2 : ℕ) * QM.T.A.mass) :
    ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      Dx u (Dx v (Sval 𝕂 QM.T D₀.AF.ρ D₀.AF.nv) / Sval 𝕂 QM.T D₀.AF.ρ D₀.AF.nv) = 0 := by
  classical
  have horb := hΔ.1
  have hd1 := hΔ.2.1
  have hact := hΔ.2.2.2.1
  have hcl : GalClosed ED Δ := galClosed_active (quarterU_le_Hgen ED Δ) hact
  obtain ⟨AF, h4, -⟩ := section4_of (quarter_pos QM) hDx hcl horb
    (fun s hs => by rw [hd1 s hs]; exact one_ne_zero) hs₀ D₀
  have h0 : (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
      ((0 : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) a)) = 0 := by funext a; simp
  have hex : ∃ Y, QField QM ED Δ Y :=
    ⟨0, by rw [PolyKernelField, h0]; exact Submodule.zero_mem _, by rw [h0]; exact Submodule.zero_mem _⟩
  have hnorm : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, L ≠ 0 →
      (∀ p, Irreducible p → p ∣ L → (∃ a, some a ∈ p.vars) ∧ Tangent ED Δ p) →
      (∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ 2) → width QM.T 1 L < 1 := by
    intro L hL0 hfac hdiv
    have hLp : LaurentPrimitive L := laurentPrimitive_of_fac fun p hp hpL => (hfac p hp hpL).1
    have hLE : aeval genE (atOne L) ≠ 0 := aeval_genE_ne_zero_of_fac hL0 fun p hp hpL =>
      hE p hp (laurentPrimitive_of_fac fun q hq hqp => (hfac q hq (hqp.trans hpL)).1)
        (hfac p hp hpL).1 (hfac p hp hpL).2
    have hw := hW2 L hLp hLE hdiv
    rw [QM.massA] at hw
    norm_num at hw
    linarith
  exact mix_core hDx horb hcl hd1 AF h4 hU (QField QM ED Δ) hex
    (fun Y hY => ⟨hY.1, fun t ht => lam_eq_zero_of_active ED hact hY.2 t ht⟩) hnorm
    (fun u w huw => hone_ct (quarter_nonempty3 QM) horb hDx hs₀ N hC O AF u w huw) hs₀ D₀.AF

end QD

end Circle
