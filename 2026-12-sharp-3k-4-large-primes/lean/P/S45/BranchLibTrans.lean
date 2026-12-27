import P.S45.BranchLibPt

/-!
# S45/BranchLibTrans — `PtTransversal` at the points of a `ChartOpen`, from a named transversality input

`BranchLib.M17.PtTransversal`: copy of `S3.M17.PtTransversal` (
`P/S3/Mult17Cover.lean`).

`TransAt G T f l t v` (pointwise): for every `w ∈ K_y` with `ν_l(w) ≠ 0`, `d_x f(e^t, e^{tb} y(t, v)) · e^{tb} w ≠ 0`
(w2-a6.tex `prop:w2-planes` (b), l.1017–1019: "`f_i` has nonzero differential at the generic point of its graph
germ, proportional to `ν_i` in the list variables … the derivative along `w` is proportional to `ν_i(w) = b_i ≠ 0`").

**Named input** `ProjTransversal G T f l`: `TransAt` holds on generic sub-charts, in the shape of the hypothesis `hΦ`
of `exists_chartOpen` (Pt2Graph). Not proved here.

`ptTransversal_chart`: for `C : ChartOpen T G e ED Δ Φ` with `Φ t v → TransAt G T f l t v`, `PtTransversal f C.U'
C.ySp C.wSp`. `generic_and`: two properties in the generic-sub-chart shape give their conjunction in that shape
(so `Φ = (∃ ρ, PtFacts …) ∧ TransAt …` can be fed to `exists_chartOpen`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace BranchLib

variable {m₁ m₂ m₃ : ℕ}

namespace M17

/-- **(ii)(c)**, copy of `S3.M17.PtTransversal` -/
def PtTransversal (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (y w : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ p ∈ U, ∑ a, evalZX (p.1, y p) (pderiv (some a) f) * w p a ≠ 0

theorem PtTransversal.mono {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {U U' : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))}
    {y w : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (h : PtTransversal f U y w) (hU : U' ⊆ U) :
    PtTransversal f U' y w := fun p hp => h p (hU hp)

end M17

/-- **pointwise transversality** of the projected equation `f` (list `l`) at the graph point over `(t, v)` -/
def TransAt (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ w ∈ G.Kker T t v, G.nu t v w l ≠ 0 →
    ∑ a, evalZX (Complex.exp t, scl T t (G.y t v)) (pderiv (some a) f) * scl T t w a ≠ 0

/-- the generic-sub-chart shape of `exists_chartOpen` -/
def OnGenericSub (G : FocalChart m₁ m₂ m₃) (Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop) : Prop :=
  ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, MvPolynomial.eval x c ≠ 0 →
    ‖projE' x - G.v₀‖ < G.ρ → ∃ δ > 0, ∀ t v, (G.sub (projE' x) δ).Pt t v → Φ t v

/-- **named input (projected equations, transversality on generic sub-charts)** -/
def ProjTransversal (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (l : Fin 3) : Prop :=
  OnGenericSub G (TransAt G T f l)

theorem sub_Pt_mono {G : FocalChart m₁ m₂ m₃} {v₁ : Idx m₁ m₂ m₃ → ℂ} {δ δ' : ℝ} (h : δ ≤ δ') {t : ℂ}
    {v : Idx m₁ m₂ m₃ → ℂ} (hp : (G.sub v₁ δ).Pt t v) : (G.sub v₁ δ').Pt t v := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact ⟨h1, lt_of_lt_of_le h2 h, h3, lt_of_lt_of_le h4 h⟩

/-- **conjunction of two properties on generic sub-charts** -/
theorem generic_and {G : FocalChart m₁ m₂ m₃} {Φ Ψ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}
    (hΦ : OnGenericSub G Φ) (hΨ : OnGenericSub G Ψ) : OnGenericSub G fun t v => Φ t v ∧ Ψ t v := by
  obtain ⟨c₁, hc₁, H₁⟩ := hΦ
  obtain ⟨c₂, hc₂, H₂⟩ := hΨ
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, fun x hx hxρ => ?_⟩
  rw [map_mul] at hx
  obtain ⟨δ₁, hδ₁, K₁⟩ := H₁ x (left_ne_zero_of_mul hx) hxρ
  obtain ⟨δ₂, hδ₂, K₂⟩ := H₂ x (right_ne_zero_of_mul hx) hxρ
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t v hp =>
    ⟨K₁ t v (sub_Pt_mono (min_le_left _ _) hp), K₂ t v (sub_Pt_mono (min_le_right _ _) hp)⟩⟩

variable {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {e : Fin 3 → Idx m₁ m₂ m₃} {ED : EigenData T}
  {Δ : Set (Fin ED.n)} {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop}

/-- **`PtTransversal` at the points of a `ChartOpen`** -/
theorem ptTransversal_chart (C : ChartOpen T G e ED Δ Φ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (hT : ∀ t v, Φ t v → TransAt G T f l t v) : M17.PtTransversal f C.U' C.ySp C.wSp := by
  intro p hp
  have hq : ptOf p ∈ C.U := hp
  have hz : p.1 = Complex.exp (C.tt (ptOf p)) := C.hz _ hq
  have h := hT _ _ (C.hΦ _ hq) (C.ww (ptOf p)) (C.hwK _ hq) (C.hν _ hq l)
  rw [hz]
  exact h

end BranchLib

end S45

end Circle
