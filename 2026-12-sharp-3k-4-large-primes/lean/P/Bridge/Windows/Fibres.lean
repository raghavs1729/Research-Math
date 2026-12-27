import P.Bridge.Windows.ExtendChar

/-!
# Fibre densities and constancy of the lift (TIGHTFOUR constant-density case; NOTES §1 (a), (e))

* `fibre g P = {h ∈ H | g + h ∈ P}`: the slice of `P` over the coset `g + H`, translated into `H`;
  its Haar mass is the fibre density `ϑ_P` at the phase of `g` (w5 Step C4, "fibre density").
* `fibre_eventually_subset`, `fibre_measure_usc`: **upper semicontinuity** of fibre densities of a closed
  set (NOTES §1 (a)).
* `const_of_fibrewise_const`: **constancy of the lift** (NOTES §1 (e)) in abstract form: a continuous
  two-valued map, constant on every (nonempty) fibre of a continuous phase map over an interval, is
  constant on the whole preimage of the interval.
-/

open MeasureTheory Topology Set Filter

namespace BridgePlan.Windows

variable (H : AddSubgroup Amb)

/-- The slice of `P` over `g + H`, translated into `H`. -/
def fibre (g : Amb) (P : Set Amb) : Set H := {h | g + (h : Amb) ∈ P}

lemma isClosed_fibre (g : Amb) {P : Set Amb} (hP : IsClosed P) : IsClosed (fibre H g P) :=
  hP.preimage (continuous_const.add continuous_subtypeVal)

/-- Fibres of a closed set vary upper semicontinuously: a neighbourhood of a fibre contains the nearby
fibres. -/
theorem fibre_eventually_subset [CompactSpace H] {P : Set Amb} (hP : IsClosed P) (g : Amb)
    {U : Set H} (hU : IsOpen U) (hsub : fibre H g P ⊆ U) : ∀ᶠ y in 𝓝 g, fibre H y P ⊆ U := by
  have hK : IsCompact (Uᶜ) := hU.isClosed_compl.isCompact
  have := hK.eventually_forall_of_forall_eventually (x₀ := g)
    (P := fun (y : Amb) (h : H) => y + (h : Amb) ∉ P) (fun h hh => by
      have hgh : g + (h : Amb) ∉ P := fun hm => hh (hsub hm)
      have hc : Continuous fun z : Amb × H => z.1 + (z.2 : Amb) :=
        continuous_fst.add (continuous_subtypeVal.comp continuous_snd)
      exact hc.continuousAt.eventually (hP.isOpen_compl.mem_nhds hgh))
  filter_upwards [this] with y hy
  intro h hh
  by_contra hU'
  exact hy h hU' hh

/-- **Upper semicontinuity of fibre densities** (NOTES §1 (a)): for every `ε > 0`, fibres over points
near `g` have Haar mass less than that of the fibre over `g` plus `ε`. -/
theorem fibre_measure_usc [CompactSpace H] {P : Set Amb} (hP : IsClosed P) (g : Amb)
    {r : ENNReal} (hr : haarH H (fibre H g P) < r) : ∀ᶠ y in 𝓝 g, haarH H (fibre H y P) < r := by
  obtain ⟨U, hsub, hU, hUr⟩ := Set.exists_isOpen_lt_of_lt _ r hr
  filter_upwards [fibre_eventually_subset H hP g hU hsub] with y hy
  exact (measure_mono hy).trans_lt hUr

/-- **Constancy of the lift** (NOTES §1 (e)), abstract form: `X` compact, `ph : X → ℝ` a continuous
phase, `v : X → Y` continuous with values in `{a, b}` (`a ≠ b`, `Y` Hausdorff). If every phase in `[c, d]`
is attained and `v` is constant on each fibre over `[c, d]`, then `v` is constant on `ph ⁻¹' [c, d]`. -/
theorem const_of_fibrewise_const {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (ph : X → ℝ) (hph : Continuous ph) (v : X → Y) (hv : Continuous v)
    (a b : Y) (hne : a ≠ b) (hab : ∀ x, v x = a ∨ v x = b) (c d : ℝ)
    (hsurj : ∀ t ∈ Icc c d, ∃ x, ph x = t)
    (hconst : ∀ x y, ph x = ph y → ph x ∈ Icc c d → v x = v y) :
    ∀ x y, ph x ∈ Icc c d → ph y ∈ Icc c d → v x = v y := by
  -- the phases carrying the value `a`, resp. `b`
  set Sa := ph '' (v ⁻¹' {a} ∩ ph ⁻¹' Icc c d)
  set Sb := ph '' (v ⁻¹' {b} ∩ ph ⁻¹' Icc c d)
  have hcl : ∀ e : Y, IsClosed (ph '' (v ⁻¹' {e} ∩ ph ⁻¹' Icc c d)) := fun e =>
    (((isClosed_singleton.preimage hv).inter (isClosed_Icc.preimage hph)).isCompact.image hph).isClosed
  have hcover : Icc c d ⊆ Sa ∪ Sb := by
    intro t ht
    obtain ⟨x, rfl⟩ := hsurj t ht
    rcases hab x with h | h
    · exact Or.inl ⟨x, ⟨h, ht⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨h, ht⟩, rfl⟩
  have hdisj : Icc c d ∩ (Sa ∩ Sb) = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro - ⟨x, ⟨hx, hxt⟩, rfl⟩ ⟨y, ⟨hy, -⟩, hyx⟩
    have := hconst y x hyx (hyx ▸ hxt)
    simp only [mem_preimage, mem_singleton_iff] at hx hy
    rw [hy, hx] at this
    exact hne this.symm
  have hval : ∀ e : Y, Icc c d ⊆ ph '' (v ⁻¹' {e} ∩ ph ⁻¹' Icc c d) →
      ∀ x, ph x ∈ Icc c d → v x = e := by
    intro e he x hx
    obtain ⟨x', ⟨hx'e, -⟩, hx'⟩ := he hx
    simp only [mem_preimage, mem_singleton_iff] at hx'e
    rw [← hx'e]
    exact (hconst x' x hx' (hx' ▸ hx)).symm
  intro x y hx hy
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Icc Sa Sb (hcl a) (hcl b)
    hcover hdisj with h | h
  · rw [hval a h x hx, hval a h y hy]
  · rw [hval b h x hx, hval b h y hy]

end BridgePlan.Windows
