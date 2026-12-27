import P.Bridge.Windows.AboveFinal

/-!
# Above four: Lemma equalspans, split into a finite and an analytic statement

w5 Lemma equalspans (tight spans `a = b = 2`, `E = 0`) uses one finite input, the identity (pc1)
`f + ℓ + r₁ = 1` on the span, obtained from Kneser's theorem on the projections of the retained sides
modulo their span ("Projection modulo the span", "Missing sums"). In full units (`ℓ = 1 - s`,
`r₁ = 1 - s(· + 2)`), its inequality half reads
`s(x) + s(x+2) ≥ 1 + f_B(x)` on `(0,2)` (the equality then follows from the masses), and the same with
`f_A` (exchange of the two sides). We name:
* `FoldStmt hG hα hPD`: the finite input (pc1), for the configurations of multipliers with tight
  spans `2, 2` and `E = 0` (`Pc1`);
* `EqualAbsStmt`: the analysis of w5 (Gaps, Signs, Monotonicity from shifts, Zero sets, Cases 1, 2)
  for any configuration with tight spans `2, 2`, `E = 0` and (pc1) for `A` and `B`.
`equalSpans_of`: `EqualSpansStmt` from the two. Also `pc1_eq`: the equality form of (pc1).
-/

open Set

namespace BridgePlan.Above

open Windows

/-- (pc1), inequality form, for one side `Ψ` (`= A` or `B`). -/
def Pc1 (C : Cfg) (Ψ : ℝ → ℝ) : Prop :=
  ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2 →
    (v - u) + (Ψ v - Ψ u) ≤ (C.S v - C.S u) + (C.S (v + 2) - C.S (u + 2))

/-- The finite input of Lemma equalspans. -/
def FoldStmt {F : FailSeq} (hG : GoodLimit F) (hα : hG.α < 1 / 4) (hPD : PairDiam F) : Prop :=
  ∀ (m : (n : ℕ) → ZMod (F.p n)) (hm : ∀ᶠ n in Uf, m n ≠ 0) (uA uB : ℝ),
    Spans ((gridCfg hG m hα hPD hm).translate uA uB) 2 2 →
    ((gridCfg hG m hα hPD hm).translate uA uB).S 4 - ((gridCfg hG m hα hPD hm).translate uA uB).S 0 = 3 →
    Pc1 ((gridCfg hG m hα hPD hm).translate uA uB) ((gridCfg hG m hα hPD hm).translate uA uB).A ∧
    Pc1 ((gridCfg hG m hα hPD hm).translate uA uB) ((gridCfg hG m hα hPD hm).translate uA uB).B

/-- The analytic part of Lemma equalspans. -/
def EqualAbsStmt : Prop :=
  ∀ C : Cfg, Spans C 2 2 → C.S 4 - C.S 0 = 3 → Pc1 C C.A → Pc1 C C.B → False

theorem equalSpans_of {F : FailSeq} (hG : GoodLimit F) (hα : hG.α < 1 / 4) (hPD : PairDiam F)
    (hF : FoldStmt hG hα hPD) (hE : EqualAbsStmt) : EqualSpansStmt hG hα hPD := by
  intro m hm uA uB hs h3
  obtain ⟨hA, hB⟩ := hF m hm uA uB hs h3
  exact hE _ hs h3 hA hB

/-- The equality form of (pc1) (integrate over `[0,2]`: both sides have total `3`). -/
theorem pc1_eq {C : Cfg} {Ψ : ℝ → ℝ} (hs : Ψ 2 - Ψ 0 = 1) (h3 : C.S 4 - C.S 0 = 3) (hp : Pc1 C Ψ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    (v - u) + (Ψ v - Ψ u) = (C.S v - C.S u) + (C.S (v + 2) - C.S (u + 2)) := by
  have h1 := hp 0 u le_rfl hu (by linarith)
  have h2 := hp u v hu huv hv
  have h3' := hp v 2 (by linarith) hv le_rfl
  norm_num at h1 h3'
  linarith

/-- **4.1 from the two parts of Lemma equalspans and `PairDiam F`.** -/
theorem no_windows_above_four_of' {F : FailSeq} (hG : GoodLimit F) (hα : hG.α < 1 / 4)
    (hPD : PairDiam F) (hF : FoldStmt hG hα hPD) (hE : EqualAbsStmt) (χ : Character hG.L.G) :
    ¬ (InWindow (χ.χ '' hG.Cr.core 0) (2 * hG.α) ∧ InWindow (χ.χ '' hG.Cr.core 1) (2 * hG.α)) :=
  no_windows_above_four_of hG hα hPD p0Stmt mainStmt (equalSpans_of hG hα hPD hF hE) χ

end BridgePlan.Above
