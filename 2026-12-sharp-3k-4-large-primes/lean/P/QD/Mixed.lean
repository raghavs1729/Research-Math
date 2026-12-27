import P.QD.MixedCore
import P.QD.Section4
import P.S45.FieldDescent

/-!
# QD/Mixed — Q31, `quarter_mixed_zero`, verbatim, from named inputs

Source: `w3-norm.tex` `prop:w3-mixed` ("the proof of `prop:w2-mixed` applies with `Z` in place of the positive
field (`lem:w3-Zprops`), except for the step Width: … `lem:w3-norm` with `b = 2` gives `w(Λ) ≤ 2a = 1/2 < 1`").

The quarter's "positive fields" are the polynomial kernel fields with values in `𝒰` (`QField`). Their properties
used by section 4 (`lem:w3-Zprops` (a)–(c)) are proved from `IsQuarterActive` with section 4's lemmas:
integrality of `λ(Y)` (`hint_of`), `Y ∈ G` (`kerF_le_Gsp`), nilpotence modulo `G` (`hJN_of`, `hnil_of`), inactive forms
vanish on `Y` (`lam_eq_zero_of_active`, from `ED.active 𝒰 = Δ`).

Named inputs (none is library mathematics; all are statements of section 4 read at the quarter):

* `QuarterDistinguished` (`QD/Section4`): a distinguished active form (`prop:w2-tri`, `lem:w2-leaves`, `lem:w2-log`).
* `QuarterConormalUnique`: conormals of members of `Δ` are unique up to scalars (B4.3, `lem:w2-leaves`;
  section 4's `ConormalUnique`).
* `QuarterOneInput`: `M` vanishes at `z = 1` (`prop:w2-mixed`, "Vanishing at one": the distinguished chart).
* `QuarterNormCount2`: the norm count with `b = 2` for tangent `L` (`lem:w3-norm` as used in `prop:w3-mixed`), in
  the form of section 4's `hnorm` (for every single field) but only for `L` with tangent prime factors involving `x`;
  `normCount2_of` (`QD/NormBridge`) derives it from Q30 and the quarter form of B4.7 (d).

Proved here:

* `mixed_each_zero` — `M = ∏_{s∈Δ} m_s = 0` forces every `m_s = ∂_u ∂_v log S_s = 0` (Galois conjugation;
  the derivations commute with the Galois group, `pd_galois`; `S` is canonical).
* `quarter_mixed_zero_dist` — both conclusions of Q31 for the distinguished family of active forms.
* `quarter_mixed_zero_proof : quarter_mixed_zeroStatement` — Q31, **verbatim** (for every family
  `AF`: with unique conormals `S_s` and `α_i` do not depend on the active form, `sval_unique`, `alphaLog_unique`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **the quarter's positive fields**: polynomial kernel fields with values in `𝒰` -/
def QField (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n))
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Prop :=
  PolyKernelField QM.T Y ∧ (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ quarterU ED Δ

/-- **named input** (B4.3 at the quarter): conormals of the members of `Δ` are unique up to scalars -/
def QuarterConormalUnique : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ → ∀ t ∈ Δ, ConormalUnique ED t

/-- **named input** (`prop:w2-mixed`, "Vanishing at one", at the quarter): `B·M = A` with `B ≠ 0` forces
`A(1, x) = 0` -/
def QuarterOneInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)), PdExt Dx →
    ∀ (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) (u w : Idx m₁ m₂ m₃), listOf u ≠ listOf w →
    ∀ A B : MvPolynomial (ZX m₁ m₂ m₃) ℂ, B ≠ 0 → polyBar B * mixedMΔ AF u w = polyBar A → atOne A = 0

/-- **named input** (`lem:w3-norm` with `b = 2`, as used in `prop:w3-mixed`): a nonzero `L` whose prime factors
involve `x` and are tangent, dividing `N(Y)²` for every quarter field `Y`, has `w(L) < 1` -/
def QuarterNormCount2 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, L ≠ 0 →
      (∀ p, Irreducible p → p ∣ L → (∃ a, some a ∈ p.vars) ∧ Tangent ED Δ p) →
      (∀ Y, QField QM ED Δ Y → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ 2) → width QM.T 1 L < 1

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **every factor of `M` vanishes** once the product does (Galois conjugation) -/
theorem mixed_each_zero (hDx : PdExt Dx) (horb : ED.IsOrbit ↑Δ) (AF : ∀ s : Δ, ActiveForm ED Δ Dx s)
    (hcan : ∀ (σ : Gal m₁ m₂ m₃) (s t : Δ), Conj ED σ s t →
      σ (Sval 𝕂 T (AF s).ρ (AF s).nv) = Sval 𝕂 T (AF t).ρ (AF t).nv)
    (u w : Idx m₁ m₂ m₃) (h : mixedMΔ AF u w = 0) (t : Δ) :
    Dx u (Dx w (Sval 𝕂 T (AF t).ρ (AF t).nv) / Sval 𝕂 T (AF t).ρ (AF t).nv) = 0 := by
  obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 h
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb s.2 t.2
  rw [← hcan σ s t hσ, pd_galois hDx σ w, ← map_div₀, pd_galois hDx σ u, hs, map_zero]

/-- `α_i` does not change when the conormal is multiplied by a nonzero scalar -/
theorem alphaLog_smul (n : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (c : Fin 3 → 𝕂) (hc : ∀ i, c i ≠ 0) :
    alphaLog 𝕂 T (fun i => c i • n i) = alphaLog 𝕂 T n := by
  funext i a
  simp only [alphaLog, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (hc i)

/-- with unique conormals, `α` does not depend on the active form -/
theorem alphaLog_unique {t : Fin ED.n} (hU : ConormalUnique ED t) (AF1 AF2 : ActiveForm ED Δ Dx t) :
    alphaLog 𝕂 T AF2.nv = alphaLog 𝕂 T AF1.nv := by
  choose c hc using fun i => hU i _ _ (AF1.conormal i) (AF2.conormal i)
  have hc0 : ∀ i, c i ≠ 0 := fun i h0 => (AF2.conormal i).1 (by rw [hc i, h0, zero_smul])
  have e : AF2.nv = fun i => c i • AF1.nv i := funext hc
  rw [e, alphaLog_smul _ _ hc0]

theorem quarter_nonempty {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsQuarterActive QM S3 ED Δ) : Δ.Nonempty := by
  obtain ⟨s, hs⟩ := hΔ.1.1
  exact ⟨s, hs⟩

/-- **Q31 for the distinguished family**: active forms for all of `Δ` with the log equations, the vanishing of
every mixed derivative and the algebraicity of `α_i` over `ℂ[z, x_i]` -/
theorem quarter_mixed_zero_dist (hD : QuarterDistinguished) (hU : QuarterConormalUnique)
    (hone : QuarterOneInput) (hnorm : QuarterNormCount2)
    (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T) (Δ : Finset (Fin ED.n))
    (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx) :
    ∃ AF : ∀ s : Δ, ActiveForm ED Δ Dx s, (∀ s, Section4 (AF s)) ∧
      (∀ s : Δ, ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
        Dx u (Dx v (Sval 𝕂 QM.T (AF s).ρ (AF s).nv) / Sval 𝕂 QM.T (AF s).ρ (AF s).nv) = 0) ∧
      ∀ s : Δ, ∀ i a, IsAlgebraic (listAlg m₁ m₂ m₃ i) (alphaLog 𝕂 QM.T (AF s).nv i a) := by
  obtain ⟨AF, h4, -⟩ := quarter_section4 hD QM S3 ED Δ hΔ Dx hDx
  have hU' := hU QM S3 ED Δ hΔ
  have horb := hΔ.1
  have hd1 := hΔ.2.1
  have hact := hΔ.2.2.2.1
  have hd : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  have hcl : GalClosed ED Δ := galClosed_active (quarterU_le_Hgen ED Δ) hact
  have hne := quarter_nonempty hΔ
  have hst : GStable ED Δ := fun σ _ hg => act_Gsp hcl σ hg
  have hcan := hcan_of_unique hDx hcl hd hU' AF
  have hS : ∀ s : Δ, Sval 𝕂 QM.T (AF s).ρ (AF s).nv ≠ 0 := fun s => (h4 s).1.1
  have hi := fun s : Δ => (h4 s).1.2.1
  have hii := fun s : Δ => (h4 s).1.2.2.1
  have hiii := fun s : Δ => (h4 s).1.2.2.2
  have hin : ∀ Y, QField QM ED Δ Y → ∀ t ∉ Δ,
      ED.lam t (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = 0 :=
    fun Y hY t ht => lam_eq_zero_of_active ED hact hY.2 t ht
  have h0 : (fun a => algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
      ((0 : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) a)) = 0 := by funext a; simp
  have hex : ∃ Y, QField QM ED Δ Y :=
    ⟨0, by rw [PolyKernelField, h0]; exact Submodule.zero_mem _, by rw [h0]; exact Submodule.zero_mem _⟩
  have hM : ∀ u w : Idx m₁ m₂ m₃, listOf u ≠ listOf w → mixedMΔ AF u w = 0 := by
    intro u w huw
    exact mixed_zero_tangent hDx hst AF (canonical_of hcl hd AF hcan) hS hi hii hiii u w huw
      (mixed_rat_of hDx hcl hd AF hcan u w (xF_mem_kerF (T := QM.T))).1 (QField QM ED Δ)
      hex
      (fun Y hY => kerF_le_Gsp hne (toBar_mem_kerF hY.1))
      (fun Y hY => toBar_mem_kerF hY.1)
      (fun Y hY => (mixed_rat_of hDx hcl hd AF hcan u w (toBar_mem_kerF hY.1)).2)
      (fun Y hY D hD s v' hv' => le_one_of_integral hD hv' (hint_of ED hd1 hY.1 s))
      (fun Y hY D hD => hnil_of hst hDx hD Y (hJN_of ED hDx hne hY.1 (hin Y hY)))
      (hnorm QM S3 ED Δ hΔ)
      (hone QM S3 ED Δ hΔ Dx hDx AF u w huw)
  have hmix : ∀ s : Δ, ∀ u v : Idx m₁ m₂ m₃, listOf u ≠ listOf v →
      Dx u (Dx v (Sval 𝕂 QM.T (AF s).ρ (AF s).nv) / Sval 𝕂 QM.T (AF s).ρ (AF s).nv) = 0 :=
    fun s u v huv => mixed_each_zero hDx horb AF hcan u v (hM u v huv) s
  exact ⟨AF, h4, hmix, fun s i a => alpha_algebraic_of hDx (AF s) (hS s) (hi s) (hmix s) i a⟩

/-- **Q31**, `quarter_mixed_zero`, **verbatim**, from the named inputs -/
theorem quarter_mixed_zero_proof (hD : QuarterDistinguished) (hU : QuarterConormalUnique)
    (hone : QuarterOneInput) (hnorm : QuarterNormCount2) : quarter_mixed_zeroStatement := by
  intro m₁ m₂ m₃ _hQU QM S3 ED Δ hΔ Dx hDx AF
  obtain ⟨AF', -, hmix, halg⟩ := quarter_mixed_zero_dist hD hU hone hnorm QM S3 ED Δ hΔ Dx hDx
  have hU' := hU QM S3 ED Δ hΔ
  have hd : ∀ s : Δ, ED.d s.1 ≠ 0 := fun s => by rw [hΔ.2.1 s s.2]; exact one_ne_zero
  have hSeq : ∀ s : Δ, Sval (Kbar m₁ m₂ m₃) QM.T (AF s).ρ (AF s).nv = Sval (Kbar m₁ m₂ m₃) QM.T (AF' s).ρ (AF' s).nv :=
    fun s => sval_unique (hU' s s.2) (tau_nondeg (hd s)) (AF s) (AF' s)
  have hαeq : ∀ s : Δ, alphaLog (Kbar m₁ m₂ m₃) QM.T (AF s).nv = alphaLog (Kbar m₁ m₂ m₃) QM.T (AF' s).nv :=
    fun s => alphaLog_unique (hU' s s.2) (AF' s) (AF s)
  refine ⟨fun u v huv => ?_, fun s i a => ?_⟩
  · obtain ⟨s, hs⟩ := quarter_nonempty hΔ
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨s, hs⟩) ?_
    simp only
    rw [hSeq]
    exact hmix ⟨s, hs⟩ u v huv
  · rw [hαeq s]
    exact halg s i a

end Circle.QD
