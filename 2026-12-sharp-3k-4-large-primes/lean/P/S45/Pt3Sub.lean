import P.S45.Pt3Split
import P.S45.Pt3Sep
import P.S45.Pt2Cover

/-!
# S45/Pt3Sub — `PtSub` (hypothesis `HSub`) on a chart with a right inverse

`ptSub_of_chart`: for a chart on an open set (`ChartOpen`) whose `tt` is a function of `z`, with zero-sum
parameters and a holomorphic right inverse of `vv` at fixed `z` (the three conclusions of `exists_chartOpenR`), the
separation hypothesis gives `ListSplit` (`listSplit_of_rightInv`, `nu_sep`) and hence `PtSub` (`ptSub_of_split`) on
every open `V ⊆ C.U` on which `Kp` is the rescaled `K_y`.
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- **`PtSub` from the chart with the right inverse at fixed `z`** -/
theorem ptSub_of_chart {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    (hG : IsFocalChart T Rsp G)
    (hsep : ∀ t v v' (l : Fin 3), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → (∀ a, listOf a = l → v a = v' a) → G.p t v l = G.p t v' l)
    (hε : ∀ l : Fin 3, listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1)
    {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) {ED : EigenData T} {Δ : Set (Fin ED.n)}
    {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ)
    (hΦ : ∀ t v, Φ t v → ∃ ρ, PtFacts G T t v ρ)
    (htz : ∀ p ∈ C.U, ∀ q ∈ C.U, p none = q none → C.tt p = C.tt q)
    (hinv : ∀ p ∈ C.U, ∃ ε > 0, ∃ P' : (Idx m₁ m₂ m₃ → ℂ) → (ZX m₁ m₂ m₃ → ℂ),
      DifferentiableOn ℂ P' (Metric.ball (C.vv p) ε) ∧ P' (C.vv p) = p ∧
      ∀ v' ∈ Metric.ball (C.vv p) ε, (∀ l, listSum l v' = 0) →
        P' v' ∈ C.U ∧ P' v' none = p none ∧ C.vv (P' v') = v')
    (hzs : ∀ p ∈ C.U, ∀ l, listSum l (C.vv p) = 0)
    {V : Set (ZX m₁ m₂ m₃ → ℂ)} (hVo : IsOpen V) (hV : V ⊆ C.U)
    {Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hK : ∀ p ∈ V, Kp p = (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl T (C.tt p))) :
    PtSub T e V Kp :=
  ptSub_of_split he hVo (C.toCover hΦ hV hK)
    (listSplit_of_rightInv C htz hinv hzs
      (fun t v v' i hP hP' hvv z => nu_sep hG hsep hε t v v' i hP hP' hvv z) hVo hV)

end S45

end Circle
