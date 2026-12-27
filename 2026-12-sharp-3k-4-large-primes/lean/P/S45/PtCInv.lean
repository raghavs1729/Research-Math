import P.S45.PtCFinal

/-!
# S45/PtCInv — `hinv` from the kernel at the chart point, and `HC` from the kernel form

`hinv_of_ker`: at a chart point with `PtFacts`, `w ∈ K` and `ker L_t(y + w) = H₀ ⊕ ℂw` (the field `hker` of
`ChartOpen`, verbatim): for every `A` representing `w`, `I + A` is injective modulo `K` (the converse of
`PtFacts.mem_ker_iff_block`). `HC_of_cover_ker`: `HC_of_cover` with `hker` in place of `hinv`.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}

/-- **`I + A_w` is injective modulo `K` when `ker L_t(y + w) = H₀ ⊕ ℂw`** -/
theorem hinv_of_ker (F : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v)
    (hker : ∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w)
    {A : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hA : G.Represents T t v ρ w A) :
    ∀ z, z + A z ∈ G.Kker T t v → z ∈ G.Kker T t v := by
  intro z hz
  obtain ⟨k₁, hk₁, hν⟩ := F.onto (G.nu t v z)
  set zT := z - k₁ with hzT
  have hzT0 : zT ∈ G.Ttan t v := by
    show S45.nuL G t v (z - k₁) = 0
    rw [map_sub, S45.nuL_apply, S45.nuL_apply, hν, sub_self]
  -- `A` maps `K` into `K`
  have hAk : A k₁ ∈ G.Kker T t v := (F.rad _).1 fun p => by
    rw [hA k₁ p, S3.theta_eq, F.tri_KK hw hk₁ p]
    have e : det3 (G.nu t v w) (G.nu t v k₁) (G.nu t v p) = det3 (G.nu t v p) (G.nu t v w) (G.nu t v k₁) := by
      simp only [det3]; ring
    rw [e, sub_self, zero_div]
  have hzTK : zT + A zT ∈ Ksub G T t v := by
    have e : zT + A zT = (z + A z) - (k₁ + A k₁) := by rw [hzT, map_sub]; abel
    rw [e]
    exact (Ksub G T t v).sub_mem hz ((Ksub G T t v).add_mem hk₁ hAk)
  have h1 : T.Lt t (G.y t v + w) *ᵥ zT = 0 := by
    have : zT ∈ LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin := by
      rw [mem_ker_iff]
      refine LinearMap.ext fun q => ?_
      rw [F.block_T hA hzT0 q, (F.rad _).2 hzTK q, mul_zero]; rfl
    simpa using this
  obtain ⟨h₀, h₀H, c, hc⟩ := (hker zT).1 h1
  have hzTk : zT ∈ Ksub G T t v := by
    rw [hc]; exact (Ksub G T t v).add_mem h₀H.1 ((Ksub G T t v).smul_mem c hw)
  have : z = zT + k₁ := by rw [hzT]; abel
  rw [this]
  exact (Ksub G T t v).add_mem hzTk hk₁

/-- **`HC` of `chartInputs_of_spec`** from a chart cover with `w ∈ K` and `ker L_t(y + w) = H₀ ⊕ ℂw` at the cover
points (fields `hwK`, `hker` of `ChartOpen`), `prop:w2-tri` and B4.2 at the base points, and (J⁺) -/
theorem HC_of_cover_ker {e : Fin 3 → Idx m₁ m₂ m₃} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {n : ℕ}
    (rt : Fin n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ t j a, b t j a ∈ specAlg f)
    (hfn : ∀ t j a, DifferentiableOn ℂ (Sp.fn (b t j a) (hb t j a)) Sp.V) (s₀ : Fin n)
    (J : PtJointData T Sp.V fun t => Sp.KptF (b t) (hb t))
    (C : ChartCover G T e Sp.V (Sp.KptF (b s₀) (hb s₀)))
    (hwK : ∀ p ∈ Sp.V, C.ww p ∈ G.Kker T (C.tt p) (C.vv p))
    (hker : ∀ p ∈ Sp.V, ∀ h, T.Lt (C.tt p) (G.y (C.tt p) (C.vv p) + C.ww p) *ᵥ h = 0 ↔
      ∃ h₀ ∈ G.H0 T (C.tt p) (C.vv p), ∃ c : ℂ, h = h₀ + c • C.ww p)
    (hTri : ∀ p ∈ Sp.V, ∃ (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
      ChartTriFacts G T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p)) vs A ∧
      TriNilpAt G T (C.tt p) (C.vv p) (C.rho (C.tt p) (C.vv p))) :
    ∀ t, PtConst Sp.V (Sp.KptF (b s₀) (hb s₀)) (Sp.KptF (b t) (hb t)) :=
  HC_of_cover Sp rt b hb hfn s₀ J C hwK hTri fun p hp _ hA =>
    hinv_of_ker (C.facts p hp) (hwK p hp) (hker p hp) hA

end S45

end Circle
