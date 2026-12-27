import P.S45.PCoverGrid
import P.Curve.OnePoleKCover

/-!
# S45/PCoverGridK — the power root from the one-pole grid with shift (the quarter's `qgap_onePoleK`)

w3-norm.tex `prop:w3-cover` (l.169–199): at the quarter the one-pole function has pole order `≤ k_Q ≤ εQ + C` over
`T = ∞`, so the circle's `OnePoleGrid` (integral over `T = ∞`, `Curve.OnePoleAt`) does not hold there (the assembly,
Step 0 (3)). The quarter theorem instead uses `OnePoleAtK`
 and the power root is taken from the proved `powerCover_of_onePoleK`.

* **`OnePoleGridK ED s₀`**: `0 < ε`, `8 · deg(z) · ε < 1` (`deg z` = the degree of the divisor of poles of `z` on
  the curve of `𝕃`), and for arbitrarily large `Q` a place `P_*` with `ord_{P_*}(z − 1) = 1`, `k_Q ≤ εQ + C` and
  `OnePoleAtK z P_* (1/4) Q k_Q`.
* **`exists_pinnedRoot_K`**: `exists_pinnedRoot` with `OnePoleGridK` in place of `OnePoleGrid` (same conclusion shape;
  `IsPinnedRootK` records the shifted grid).
-/

open MvPolynomial Module

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T}

/-- `deg z` on the curve of `𝕃` (the total order of the poles of `z`) -/
def degZ (ED : EigenData T) (s₀ : Fin ED.n) : ℕ := by
  classical
  haveI := LField_finite ED s₀
  exact ((CirclePlan.Curve.curveFunctionField (zL_transcendental ED s₀)).divisor (zL ED s₀)).sum
    fun _ n => n.toNat

/-- **the one-pole grid with shift** (w3-norm.tex l.176–184), the quarter skeleton's `qgap_onePoleK` -/
def OnePoleGridK (ED : EigenData T) (s₀ : Fin ED.n) : Prop :=
  ∃ (ε : ℝ) (C : ℕ), 0 < ε ∧ 8 * (degZ ED s₀ : ℝ) * ε < 1 ∧
    ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ ∃ kQ : ℕ, (kQ : ℝ) ≤ ε * Q + C ∧
      ∃ Ps : CirclePlan.Curve.Place (LField ED s₀), Ps.ord (zL ED s₀ - 1) = 1 ∧
        CirclePlan.Curve.OnePoleAtK (zL ED s₀) Ps (1 / 4) Q kQ

/-- the root pinned by the shifted grid -/
def IsPinnedRootK (ED : EigenData T) (Δ : Finset (Fin ED.n)) (s₀ : Fin ED.n) (w : 𝕂) : Prop :=
  ∃ (hw : w ∈ LField ED s₀) (Ps : CirclePlan.Curve.Place (LField ED s₀)),
    Ps.ord (zL ED s₀ - 1) = 1 ∧ w ^ Δ.card = polyBar (X none) ∧ 0 < Ps.ord ((⟨w, hw⟩ : LField ED s₀) - 1)

/-- **the power root from the shifted grid**: `ℂ(w) = 𝕃`, `z = w^n`, `n > 0`, `w(P_*) = 1` -/
theorem powerRoot_normalizedK {s₀ : Fin ED.n} (hG : OnePoleGridK ED s₀) :
    ∃ (Ps : CirclePlan.Curve.Place (LField ED s₀)) (w : LField ED s₀) (n : ℕ),
      Ps.ord (zL ED s₀ - 1) = 1 ∧
      IntermediateField.adjoin ℂ {w} = ⊤ ∧ 0 < n ∧ zL ED s₀ = w ^ n ∧ 0 < Ps.ord (w - 1) := by
  classical
  obtain ⟨ε, C, hε, h8, hG⟩ := hG
  have hz := zL_transcendental ED s₀
  haveI := LField_finite ED s₀
  set z := zL ED s₀ with hzdef
  have hz1t : Transcendental ℂ (z - 1) := fun h => hz (by
    have := h.add (isAlgebraic_one (R := ℂ) (A := LField ED s₀))
    rwa [sub_add_cancel] at this)
  have hz1 : z - 1 ≠ 0 := fun h0 => hz1t (h0 ▸ isAlgebraic_zero)
  have hfin := CirclePlan.Curve.finite_zeros hz (z - 1) hz1t
  let G : CirclePlan.Curve.Place (LField ED s₀) → ℕ → Prop := fun Ps Q =>
    ∃ kQ : ℕ, (kQ : ℝ) ≤ ε * Q + C ∧ CirclePlan.Curve.OnePoleAtK z Ps (1 / 4) Q kQ
  -- pigeonhole on the finitely many places over `z = 1`
  have hex : ∃ Ps : CirclePlan.Curve.Place (LField ED s₀), Ps.ord (z - 1) = 1 ∧
      ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ G Ps Q := by
    by_contra hcon
    have hB : ∀ Ps : CirclePlan.Curve.Place (LField ED s₀), ∃ Q₀ : ℕ, Ps.ord (z - 1) = 1 →
        ∀ Q : ℕ, Q₀ ≤ Q → 0 < Q → ¬ G Ps Q := by
      intro Ps
      by_cases h1 : Ps.ord (z - 1) = 1
      · by_contra h2
        apply hcon
        refine ⟨Ps, h1, fun Q₀ => ?_⟩
        by_contra h3
        exact h2 ⟨Q₀, fun _ Q hQ hQ0 hP => h3 ⟨Q, hQ, hQ0, hP⟩⟩
      · exact ⟨0, fun h => absurd h h1⟩
    choose B hB using hB
    obtain ⟨Q, hQ, hQ0, kQ, hkQ, Ps, hPs, hP⟩ := hG (hfin.toFinset.sup B)
    have hmem : Ps ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]; show 0 < Ps.ord (z - 1); omega
    exact hB Ps hPs Q (le_trans (Finset.le_sup hmem) hQ) hQ0 ⟨kQ, hkQ, hP⟩
  obtain ⟨Ps, hPs, hfam⟩ := hex
  have h8' : 8 * (((CirclePlan.Curve.curveFunctionField hz).divisor z).sum fun _ n => n.toNat : ℕ) * ε < 1 := by
    have e : degZ ED s₀ = ((CirclePlan.Curve.curveFunctionField hz).divisor z).sum fun _ n => n.toNat := by
      unfold degZ; congr
    rw [← e]; exact h8
  obtain ⟨w, hwtop, hzw, hnorm⟩ := CirclePlan.Curve.powerCover_of_onePoleK hz Ps hPs ε C hε h8' fun Q₀ => by
    obtain ⟨Q, hQ, hQ0, kQ, hkQ, hP⟩ := hfam Q₀
    exact ⟨Q, hQ, hQ0, kQ, hkQ, hP⟩
  have hw1 : w - 1 ≠ 0 := fun h0 => by
    have h00 : (CirclePlan.Curve.curveFunctionField hz).divisor 0 = 0 := by
      show (CirclePlan.Curve.functionFieldPlaces hz).divisor 0 = 0
      simp [CirclePlan.Curve.FunctionFieldPlaces.divisor]
    rw [h0, h00] at hnorm
    simp at hnorm
  refine ⟨Ps, w, _, hPs, hwtop, ?_, hzw, ?_⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [h0, pow_zero] at hzw
    exact hz (hzw ▸ isAlgebraic_one)
  · rwa [CirclePlan.Curve.curveFunctionField_divisor hz hw1] at hnorm

/-- **the pinned root from the shifted grid** (`exists_pinnedRoot` with `OnePoleGridK`) -/
theorem exists_pinnedRoot_K {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hcl : GalClosed ED Δ)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (hd1 : ED.d s₀ ≠ 0)
    (hii : ∀ Y, PolyKernelField T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃)
    (hG : OnePoleGridK ED s₀) :
    ∃ w : 𝕂, w ∈ eigenField ED s₀ ∧ w ^ Δ.card = polyBar (X none) ∧ IsPinnedRootK ED Δ s₀ w := by
  obtain ⟨Ps, w, n, hPs, hwtop, hn, hzw, hnorm⟩ := powerRoot_normalizedK hG
  have hwE : (w : 𝕂) ∈ eigenField ED s₀ := (mem_LField.1 w.2).1
  have hw : (w : 𝕂) ^ n = polyBar (X none) := by
    have := congrArg (Subtype.val : LField ED s₀ → 𝕂) hzw
    exact this.symm
  have hle : IntermediateField.adjoin (Kzx m₁ m₂ m₃) {(w : 𝕂)} ≤ eigenField ED s₀ :=
    (IntermediateField.adjoin_simple_le_iff).2 hwE
  have hL : ∀ c : LField ED s₀, (c : 𝕂) ∈ IntermediateField.adjoin (Kzx m₁ m₂ m₃) {(w : 𝕂)} := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℂ {w} := hwtop ▸ IntermediateField.mem_top
    refine IntermediateField.adjoin_induction (F := ℂ) (s := {w})
      (motive := fun y _ => (y : 𝕂) ∈ IntermediateField.adjoin (Kzx m₁ m₂ m₃) {(w : 𝕂)})
      (fun y hy => ?_) (fun c => ?_) (fun x y _ _ hx hy => add_mem hx hy)
      (fun x _ hx => inv_mem hx) (fun x y _ _ hx hy => mul_mem hx hy) hc
    · rw [Set.mem_singleton_iff.1 hy]; exact IntermediateField.mem_adjoin_simple_self _ _
    · show algebraMap ℂ 𝕂 c ∈ _
      rw [IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂]
      exact IntermediateField.algebraMap_mem _ _
  have hge : eigenField ED s₀ ≤ IntermediateField.adjoin (Kzx m₁ m₂ m₃) {(w : 𝕂)} := by
    obtain ⟨S, hS, hE⟩ := eigenField_generated s₀ hii
    rw [hE, IntermediateField.adjoin_le_iff]
    intro c hc
    have hcE : c ∈ eigenField ED s₀ := hE ▸ IntermediateField.subset_adjoin _ _ hc
    exact hL ⟨c, mem_LField.2 ⟨hcE, hS c hc⟩⟩
  have _ := eigenField_finiteDimensional ED s₀
  have hcard : n = Δ.card := by
    rw [← finrank_adjoin_root hn hw, le_antisymm hle hge, eigenform_finrank' horb hcl hs₀ hd1]
  subst hcard
  exact ⟨w, hwE, hw, w.2, Ps, hPs, hw, hnorm⟩

end Sep

end S45

end Circle
