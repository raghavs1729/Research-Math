import P.S45.PtCover

/-!
# S45/PtSubCover — `PtSub` (hypothesis `HSub`) from a chart cover with the listwise product structure

`ListSplit V N` (the product structure of `lem:w2-dual`, "Submersion": `n = (n₁(y₁), n₂(y₂), n₃(y₃))` and the graph
variables of the three lists are independent local coordinates at fixed `z`): at every `p ∈ V` and for every list
`i` there is a map `σ`, differentiable at `p`, `σ p = p`, which near `p` on the slice `z = z(p)` stays in `V` and
in the slice, keeps the `i`-th conormal (`N (σ q) i = N q i`) and freezes the others (`N (σ q) j = N p j`, `j ≠ i`).
(On the chart: `σ(e^t, e^{tb}(y(t, v) + Σ a_m v_m*)) = (e^t, e^{tb}(y(t, v') + Σ a⁰_m v_m*(t, v')))` with
`v' = (v_i, v⁰_j, v⁰_l)`; the property of `N` is `hsep`.)

`ptSub_of_split`: `ChartCover`, `V` open, `ListSplit` ⟹ `PtSub T e V Kp`.
-/

open Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- the listwise product structure of a field of conormals on `V` -/
def ListSplit (V : Set (ZX m₁ m₂ m₃ → ℂ)) (N : (ZX m₁ m₂ m₃ → ℂ) → Fin 3 → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ p ∈ V, ∀ i : Fin 3, ∃ σ : (ZX m₁ m₂ m₃ → ℂ) → (ZX m₁ m₂ m₃ → ℂ), σ p = p ∧ DifferentiableAt ℂ σ p ∧
    ∀ᶠ q in 𝓝 p, q none = p none → σ q ∈ V ∧ (σ q) none = p none ∧ N (σ q) i = N q i ∧
      ∀ j, j ≠ i → N (σ q) j = N p j

/-- a derivative in a direction with zero `z`-component is a combination of the `x`-derivatives -/
theorem fderiv_xdir (L : (ZX m₁ m₂ m₃ → ℂ) →L[ℂ] ℂ) (δ : ZX m₁ m₂ m₃ → ℂ) (hδ : δ none = 0) :
    L δ = ∑ b : Idx m₁ m₂ m₃, δ (some b) * L (Pi.single (some b) 1) := by
  have h := LinearMap.pi_apply_eq_sum_univ (L : (ZX m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ) δ
  rw [ContinuousLinearMap.coe_coe] at h
  rw [h, Fintype.sum_option, hδ, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext o
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

set_option maxHeartbeats 800000 in
/-- **`PtSub` from a chart cover with the listwise product structure** -/
theorem ptSub_of_split {G : FocalChart m₁ m₂ m₃} {e : Fin 3 → Idx m₁ m₂ m₃} (he : ∀ i, listOf (e i) = i)
    {V : Set (ZX m₁ m₂ m₃ → ℂ)} (hV : IsOpen V)
    {Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)} (C : ChartCover G T e V Kp)
    (hS : ListSplit V (fun q => nuPt G T (C.tt q) (C.vv q) e)) : PtSub T e V Kp := by
  intro νf hdiff hνf p hp w hw i b
  have hνeq : ∀ q ∈ V, νf q = nuPt G T (C.tt q) (C.vv q) e := fun q hq => C.nu_eq he hνf hq
  have hVp : V ∈ 𝓝 p := hV.mem_nhds hp
  -- derivatives at `p`
  have hL : ∀ j a, HasFDerivAt (fun q => νf q j a) (fderiv ℂ (fun q => νf q j a) p) p := fun j a =>
    ((hdiff j a).differentiableAt hVp).hasFDerivAt
  obtain ⟨σ, hσp, hσd, hσ⟩ := hS p hp i
  set u : ZX m₁ m₂ m₃ → ℂ := Pi.single (some b) 1 with hu
  set γ : ℂ → (ZX m₁ m₂ m₃ → ℂ) := fun s => p + s • u with hγdef
  have hγ0 : γ 0 = p := by simp [hγdef]
  have hγ : HasDerivAt γ u 0 := by
    have h1 : HasDerivAt (fun s : ℂ => s • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const u
    exact h1.const_add p
  have hγnone : ∀ s, γ s none = p none := fun s => by simp [hγdef, hu]
  have hγc : Tendsto γ (𝓝 0) (𝓝 p) := by
    have := hγ.continuousAt.tendsto
    rwa [hγ0] at this
  have hσ' : HasFDerivAt σ (fderiv ℂ σ p) (γ 0) := by rw [hγ0]; exact hσd.hasFDerivAt
  set δ : ZX m₁ m₂ m₃ → ℂ := fderiv ℂ σ p u with hδdef
  have hc : HasDerivAt (σ ∘ γ) δ 0 := hσ'.comp_hasDerivAt 0 hγ
  have hev : ∀ᶠ s in 𝓝 (0 : ℂ), σ (γ s) ∈ V ∧ (σ (γ s)) none = p none ∧
      nuPt G T (C.tt (σ (γ s))) (C.vv (σ (γ s))) e i = nuPt G T (C.tt (γ s)) (C.vv (γ s)) e i ∧
      ∀ j, j ≠ i → nuPt G T (C.tt (σ (γ s))) (C.vv (σ (γ s))) e j = nuPt G T (C.tt p) (C.vv p) e j :=
    (hγc.eventually hσ).mono fun s hs => hs (hγnone s)
  have hevV : ∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ V := hγc.eventually hVp
  -- the direction `δ` has zero `z`-component
  have hδ0 : δ none = 0 := by
    have h1 : HasDerivAt (fun s => (σ ∘ γ) s none) (δ none) 0 := (hasDerivAt_pi.1 hc) none
    have h2 : HasDerivAt (fun _ : ℂ => p none) 0 0 := hasDerivAt_const _ _
    have h3 : (fun s => (σ ∘ γ) s none) =ᶠ[𝓝 0] fun _ => p none := hev.mono fun s hs => hs.2.1
    exact h1.unique (h2.congr_of_eventuallyEq h3)
  -- composites
  have hcomp : ∀ j a, HasDerivAt (fun s => νf (σ (γ s)) j a) (fderiv ℂ (fun q => νf q j a) p δ) 0 := by
    intro j a
    have hLa : HasFDerivAt (fun q => νf q j a) (fderiv ℂ (fun q => νf q j a) p) ((σ ∘ γ) 0) := by
      rw [Function.comp_apply, hγ0, hσp]; exact hL j a
    exact hLa.comp_hasDerivAt 0 hc
  have hother : ∀ j, j ≠ i → ∀ a, fderiv ℂ (fun q => νf q j a) p δ = 0 := by
    intro j hj a
    have h2 : HasDerivAt (fun _ : ℂ => nuPt G T (C.tt p) (C.vv p) e j a) 0 0 := hasDerivAt_const _ _
    have h3 : (fun s => νf (σ (γ s)) j a) =ᶠ[𝓝 0] fun _ => nuPt G T (C.tt p) (C.vv p) e j a :=
      hev.mono fun s hs => by
        show νf (σ (γ s)) j a = _
        rw [hνeq _ hs.1, hs.2.2.2 j hj]
    exact (hcomp j a).unique (h2.congr_of_eventuallyEq h3)
  have hsame : ∀ a, fderiv ℂ (fun q => νf q i a) p δ = pdx b (fun q => νf q i a) p := by
    intro a
    have hLa : HasFDerivAt (fun q => νf q i a) (fderiv ℂ (fun q => νf q i a) p) (γ 0) := by
      rw [hγ0]; exact hL i a
    have h2 : HasDerivAt (fun s => νf (γ s) i a) (fderiv ℂ (fun q => νf q i a) p u) 0 :=
      hLa.comp_hasDerivAt 0 hγ
    have h3 : (fun s => νf (σ (γ s)) i a) =ᶠ[𝓝 0] fun s => νf (γ s) i a :=
      (hev.and hevV).mono fun s hs => by
        show νf (σ (γ s)) i a = νf (γ s) i a
        rw [hνeq _ hs.1.1, hνeq _ hs.2, hs.1.2.2.1]
    exact (hcomp i a).unique (h2.congr_of_eventuallyEq h3)
  -- the hypothesis in the direction `δ`
  have hsum : ∑ j, ∑ a, fderiv ℂ (fun q => νf q j a) p δ * w j a = 0 := by
    have : ∀ j a, fderiv ℂ (fun q => νf q j a) p δ * w j a =
        ∑ b' : Idx m₁ m₂ m₃, δ (some b') * (pdx b' (fun q => νf q j a) p * w j a) := by
      intro j a
      rw [fderiv_xdir _ δ hδ0, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b' _ => by rw [pdx]; ring
    simp only [this]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun b' _ => ?_
    have h := hw b'
    simp only [← Finset.mul_sum]
    rw [h, mul_zero]
  rw [← hsum]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun a _ => by rw [hother j hj a, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h)]
  exact Finset.sum_congr rfl fun a _ => by rw [hsame a]

end S45

end Circle
