import P.S45.PtChart
import P.S45.Chart4Inputs

/-!
# S45/PtCover — the chart cover of an open set, and `HN` of `chartInputs_of_spec`

`PtNormal.nu_unique`: the conormals of a pointwise normal form are determined by `T, e, z, Kp`.

`ChartCover G T e V Kp`: every point `p` of `V` is a point `(e^t, e^{tb}(y(t, v) + w))` of the chart of the
distinguished eigenform, with the facts of B3.5 at `(t, v)` (`PtFacts`), `ν_i(w) ≠ 0`, `c_i ≠ 0`, and
`Kp p = e^{tb} K_{y(t,v)}`. This is what the chart map (a local biholomorphism at generic points) and B3.16 at
points (the branch of `K_{s₀}` is the joint space of the chart eigenform, `e^{tb} K_y`) provide.

`ChartCover.ptNormal`, `ChartCover.nu_eq`: `PtNormal` at every point of `V`, and every family of normal forms on `V`
has the chart conormals `nuPt`. `HN_of_cover`: hypothesis `HN` of `chartInputs_of_spec`.
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- the conormals of a pointwise normal form are unique -/
theorem PtNormal.nu_unique {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i) {z : ℂ}
    {x x' : Idx m₁ m₂ m₃ → ℂ} {Kp : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)} {ρ ρ' : ℂ} {ν ν' : Fin 3 → Idx m₁ m₂ m₃ → ℂ}
    (hN : PtNormal T e z x Kp ρ ν) (hN' : PtNormal T e z x' Kp ρ' ν') : ν = ν' := by
  funext i a
  by_cases ha : listOf a = i
  · obtain ⟨h, hh, l, hl, hne⟩ := hN.exists_tau_ne he i
    have hd : ∀ c, listOf c ≠ i → (Pi.single a 1 : Idx m₁ m₂ m₃ → ℂ) c = 0 := fun c hc => by
      rw [Pi.single_apply, if_neg]; rintro rfl; exact hc ha
    have h1 := hN.tau_onList he hh hl hd
    have h2 := hN'.tau_onList he hh hl hd
    have hs : ∀ μ : Fin 3 → Idx m₁ m₂ m₃ → ℂ, nvecC μ (Pi.single a 1) i = μ i a := fun μ => by
      simp [nvecC, Pi.single_apply]
    rw [hs] at h1 h2
    exact mul_right_cancel₀ hne (h1.symm.trans h2)
  · rw [hN.2.1 i a ha, hN'.2.1 i a ha]

/-- **the chart cover of `V`**: every point of `V` is a chart point `(e^t, e^{tb}(y + w))` with the pointwise
facts, and `Kp` is the rescaled kernel -/
structure ChartCover (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (e : Fin 3 → Idx m₁ m₂ m₃)
    (V : Set (ZX m₁ m₂ m₃ → ℂ)) (Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) where
  tt : (ZX m₁ m₂ m₃ → ℂ) → ℂ
  vv : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ
  ww : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ
  rho : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ
  facts : ∀ p ∈ V, PtFacts G T (tt p) (vv p) (rho (tt p) (vv p))
  hz : ∀ p ∈ V, p none = Complex.exp (tt p)
  hx : ∀ p ∈ V, (fun a => p (some a)) = scl T (tt p) (G.y (tt p) (vv p) + ww p)
  hν : ∀ p ∈ V, ∀ i, G.nu (tt p) (vv p) (ww p) i ≠ 0
  hc : ∀ p ∈ V, ∀ i, cnorm G T (tt p) (vv p) e i ≠ 0
  hK : ∀ p ∈ V, Kp p = (LinearMap.ker (T.Lt (tt p) (G.y (tt p) (vv p))).mulVecLin).map (scl T (tt p))

namespace ChartCover

variable {G : FocalChart m₁ m₂ m₃} {e : Fin 3 → Idx m₁ m₂ m₃} {V : Set (ZX m₁ m₂ m₃ → ℂ)}
  {Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)} (C : ChartCover G T e V Kp)

/-- **`PtNormal` at every point of a chart cover** -/
theorem ptNormal {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ V) :
    PtNormal T e (p none) (fun a => p (some a)) (Kp p)
      (C.rho (C.tt p) (C.vv p) * (cnorm G T (C.tt p) (C.vv p) e 0 * cnorm G T (C.tt p) (C.vv p) e 1 *
        cnorm G T (C.tt p) (C.vv p) e 2)) (nuPt G T (C.tt p) (C.vv p) e) := by
  rw [C.hz p hp, C.hx p hp, C.hK p hp]
  exact ptNormal_chart (C.facts p hp) e (C.hν p hp) (C.hc p hp)

/-- every family of normal forms on `V` has the chart conormals -/
theorem nu_eq (he : ∀ i, listOf (e i) = i) {νf : (ZX m₁ m₂ m₃ → ℂ) → Fin 3 → Idx m₁ m₂ m₃ → ℂ}
    (hνf : ∀ q ∈ V, ∃ ρ, PtNormal T e (q none) (fun a => q (some a)) (Kp q) ρ (νf q))
    {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ V) : νf p = nuPt G T (C.tt p) (C.vv p) e := by
  obtain ⟨ρ, hN⟩ := hνf p hp
  exact hN.nu_unique he (C.ptNormal hp)

end ChartCover

/-- **hypothesis `HN` of `chartInputs_of_spec`** from a chart cover of the open set of the specialization -/
theorem HN_of_cover {G : FocalChart m₁ m₂ m₃} {e : Fin 3 → Idx m₁ m₂ m₃} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃}
    (Sp : Spec f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ j a, b j a ∈ specAlg f)
    (C : ChartCover G T e Sp.V (Sp.KptF b hb)) :
    ∀ p (hp : p ∈ Sp.V), ∃ ρ ν, PtNormal T e (p none) (fun a => p (some a)) (Sp.Kpt b hb hp) ρ ν := by
  intro p hp
  have := C.ptNormal hp
  rw [Sp.KptF_eq b hb hp] at this
  exact ⟨_, _, this⟩

end S45

end Circle
