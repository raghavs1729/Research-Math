import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Basic

/-!
# S45/ChartOneConst — a locally exclusive finite cover of an interval is trivial

`index_const`: predicates `M u` (`u` in a finite type) cover `(a, b)`; if `M u s₁` holds at a point, then near `s₁`
no other `M u'` holds. Then one `M u` holds on all of `(a, b)`.
-/

open Filter Topology

namespace Circle

namespace S45

theorem index_const {ι : Type*} [Finite ι] {a b : ℝ} (hab : a < b) (M : ι → ℝ → Prop)
    (hcov : ∀ s ∈ Set.Ioo a b, ∃ u, M u s)
    (hexcl : ∀ s₁ ∈ Set.Ioo a b, ∀ u, M u s₁ → ∀ u', u' ≠ u → ∀ᶠ s in 𝓝 s₁, ¬ M u' s) :
    ∃ u, ∀ s ∈ Set.Ioo a b, M u s := by
  classical
  set I := Set.Ioo a b with hI
  let A : ι → Set ℝ := fun u => {s | ∀ᶠ s' in 𝓝 s, s' ∈ I → M u s'}
  have hAopen : ∀ u, IsOpen (A u) := fun u => isOpen_setOfPred_eventually_nhds
  have hAself : ∀ u, ∀ s ∈ I, s ∈ A u → M u s := fun u s hs h =>
    (Filter.Eventually.self_of_nhds h) hs
  have hkey : ∀ s ∈ I, ∀ u₀, M u₀ s → s ∈ A u₀ := by
    intro s hs u₀ h0
    have hall : ∀ᶠ s' in 𝓝 s, ∀ u', u' ≠ u₀ → ¬ M u' s' := by
      rw [Filter.eventually_all]
      intro u'
      by_cases hu : u' = u₀
      · exact Filter.Eventually.of_forall fun _ h => absurd hu h
      · filter_upwards [hexcl s hs u₀ h0 u' hu] with x hx _ using hx
    show ∀ᶠ s' in 𝓝 s, s' ∈ I → M u₀ s'
    filter_upwards [hall] with x hx hxI
    obtain ⟨u, hu⟩ := hcov x hxI
    by_cases h : u = u₀
    · exact h ▸ hu
    · exact absurd hu (hx u h)
  have hdisj : ∀ s ∈ I, ∀ u u', u' ≠ u → s ∈ A u → s ∈ A u' → False := by
    intro s hs u u' hne h1 h2
    have := hexcl s hs u (hAself u s hs h1) u' hne
    exact (Filter.Eventually.self_of_nhds this) (hAself u' s hs h2)
  obtain ⟨sst, hsst⟩ : I.Nonempty := Set.nonempty_Ioo.mpr hab
  obtain ⟨u, hu⟩ := hcov sst hsst
  refine ⟨u, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s₀, hs₀, hns₀⟩ := hcon
  let V : Set ℝ := ⋃ u' ∈ ({u}ᶜ : Set ι), A u'
  have hVopen : IsOpen V := isOpen_biUnion fun u' _ => hAopen u'
  have hcover : I ⊆ A u ∪ V := by
    intro s hs
    obtain ⟨u₀, h0⟩ := hcov s hs
    by_cases h : u₀ = u
    · exact Or.inl (h ▸ hkey s hs u₀ h0)
    · exact Or.inr (Set.mem_biUnion (x := u₀) h (hkey s hs u₀ h0))
  have hU : (I ∩ A u).Nonempty := ⟨sst, hsst, hkey sst hsst u hu⟩
  have hV : (I ∩ V).Nonempty := by
    obtain ⟨u₀, h0⟩ := hcov s₀ hs₀
    have hne : u₀ ≠ u := fun h => hns₀ (h ▸ h0)
    exact ⟨s₀, hs₀, Set.mem_biUnion (x := u₀) hne (hkey s₀ hs₀ u₀ h0)⟩
  obtain ⟨x, hxI, hxU, hxV⟩ :=
    (isPreconnected_Ioo (a := a) (b := b)) (A u) V (hAopen u) hVopen hcover hU hV
  obtain ⟨u', hu', hxu'⟩ := Set.mem_iUnion₂.mp hxV
  exact hdisj x hxI u u' hu' hxU hxu'

end S45

end Circle
