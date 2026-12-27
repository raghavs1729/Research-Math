import P.Bridge.Windows.ThreeTight27

/-!
# Generic: slices that are cosets of index-two subgroups form a `ψ`-band (w5 Steps 7–8)

`band_of_cosets`: if every slice of a closed `P ⊆ G` over a phase in `(α, β)` is one coset of its
stabilizer, of index two, and every such phase is attained, then there are `ψ` with `2ψ = χ` on `G` and
`v₀` with `x ∈ P ↔ ψ x = θx/2 + v₀` for `x ∈ G` over `(α, β)`. (The pattern of `psi_exists`,
`psi_slice`, `lower_shape`, with hypotheses instead of the interior data.)
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- **Coset slices form a `ψ`-band.** -/
theorem band_of_cosets (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) {P : Set Amb} (hP : IsClosed P)
    (hPG : P ⊆ hG.L.G) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1 / 2)
    (hph : ∀ w ∈ Ioo α β, ∃ x ∈ P, theta χ x = w)
    (hcos : ∀ g ∈ hG.L.G, theta χ g ∈ Ioo α β → ∃ h₀ ∈ fibre (kerIn hG.L.G χ) g P,
      (∀ h, h ∈ fibre (kerIn hG.L.G χ) g P ↔ h - h₀ ∈ CptGrp.stab (fibre (kerIn hG.L.G χ) g P)) ∧
      (CptGrp.stab (fibre (kerIn hG.L.G χ) g P)).index = 2) :
    ∃ ψ : ContinuousAddMonoidHom Amb 𝕋, (∀ g ∈ hG.L.G, 2 • ψ g = χ g) ∧ ∃ v₀ : 𝕋,
      ∀ x ∈ hG.L.G, theta χ x ∈ Ioo α β → (x ∈ P ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v₀) := by
  set H := kerIn hG.L.G χ
  -- the half character
  set m := (α + β) / 2 with hm
  obtain ⟨g₁, hg₁, hχg₁⟩ := hsurj ((m : ℝ) : 𝕋)
  have hθ₁ : theta χ g₁ = m := theta_eq_of_chi χ (by linarith) (by linarith) hχg₁
  have hθ₁' : theta χ g₁ ∈ Ioo α β := by rw [hθ₁]; constructor <;> linarith
  obtain ⟨_, _, _, h₁⟩ := hcos g₁ hg₁ hθ₁'
  obtain ⟨hcl₁, hle₁, hri₁⟩ := push_index_two (isClosed_stab_fibre (H := H) g₁ hP) h₁
  have hπ : ∃ g ∈ hG.L.G, χ g ≠ 0 := by
    obtain ⟨g, hg, hχg⟩ := hsurj ((1 / 2 : ℝ) : 𝕋)
    exact ⟨g, hg, by rw [hχg]; exact half_ne_zero⟩
  obtain ⟨ψ, hψ, hker⟩ := half_character_of_index_two hG.L.closed hG.L.connected χ hπ _ hcl₁ hle₁ hri₁
  have hψker : ∀ g ∈ hG.L.G, theta χ g ∈ Ioo α β → ∀ h : H,
      (h ∈ CptGrp.stab (fibre H g P) ↔ ψ h = 0) := by
    intro g hg hθ h
    obtain ⟨_, _, _, h2⟩ := hcos g hg hθ
    obtain ⟨hcl, hle, hri⟩ := push_index_two (isClosed_stab_fibre (H := H) g hP) h2
    have heq := index_two_unique hG.L.closed hG.L.connected χ hπ _ _ hcl hcl₁ hle hle₁ hri hri₁
    rw [hker h h.2, ← heq]
    exact (AddSubgroup.mem_map_iff_mem (f := (kerIn hG.L.G χ).subtype) Subtype.val_injective).symm
  -- slices and `ψ`
  have hslice : ∀ {x x' : Amb}, x ∈ P → x' ∈ hG.L.G → theta χ x' = theta χ x →
      theta χ x ∈ Ioo α β → (x' ∈ P ↔ ψ x' = ψ x) := by
    intro x x' hx hx' hθ hθx
    have hxG := hPG hx
    have hk := mem_kerIn_of_theta hx' hxG hθ
    set k : H := ⟨x' - x, hk⟩
    obtain ⟨h₀, hh₀, hcos', -⟩ := hcos x hxG hθx
    have h0F : (0 : H) ∈ fibre H x P := by simpa [fibre] using hx
    have hz := (hcos' 0).1 h0F
    have e1 : x' ∈ P ↔ k ∈ fibre H x P := by
      show x' ∈ P ↔ x + (x' - x) ∈ P
      rw [add_sub_cancel]
    rw [e1, hcos' k]
    have e2 : k - h₀ ∈ CptGrp.stab (fibre H x P) ↔ k ∈ CptGrp.stab (fibre H x P) := by
      constructor
      · intro h
        have := (CptGrp.stab (fibre H x P)).sub_mem h hz
        rwa [show k - h₀ - (0 - h₀) = k by abel] at this
      · intro h
        have := (CptGrp.stab (fibre H x P)).add_mem h hz
        rwa [show k + (0 - h₀) = k - h₀ by abel] at this
    rw [e2, hψker x hxG hθx k]
    show ψ (x' - x) = 0 ↔ ψ x' = ψ x
    rw [map_sub, sub_eq_zero]
  -- constancy of the lift
  set v : Amb → 𝕋 := fun x => ψ x - ((theta χ x / 2 : ℝ) : 𝕋) with hv
  have h2v : ∀ x ∈ hG.L.G, 2 • v x = 0 := by
    intro x hx
    simp only [hv, smul_sub, hψ x hx, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [chi_eq_theta χ x, show 2 * (theta χ x / 2) = theta χ x by ring, sub_self]
  obtain ⟨x₁, hx₁, hθx₁⟩ := hph m ⟨by linarith, by linarith⟩
  refine ⟨ψ, hψ, v x₁, ?_⟩
  have hconst : ∀ x ∈ P, theta χ x ∈ Ioo α β → v x = v x₁ := by
    intro x hx hθx
    set ε := min (theta χ x - α) (β - theta χ x) with hε
    have hε0 : 0 < ε := lt_min (by linarith [hθx.1]) (by linarith [hθx.2])
    have hεx : ε ≤ theta χ x - α := min_le_left _ _
    have hεx' : ε ≤ β - theta χ x := min_le_right _ _
    have hεm : ε ≤ (β - α) / 2 := by
      rcases le_total (theta χ x - α) (β - theta χ x) with h | h <;> linarith
    set S := {z | z ∈ P ∧ theta χ z ∈ Icc (α + ε) (β - ε)}
    have hScl : IsClosed S := isClosed_band hP (by linarith) (by linarith)
    haveI : CompactSpace S := isCompact_iff_compactSpace.1 hScl.isCompact
    set ph : S → ℝ := fun z => theta χ z.1
    have hph' : Continuous ph := by
      rw [continuous_def]
      intro U hU
      have hpre : ph ⁻¹' U = Subtype.val ⁻¹' (theta χ ⁻¹' (U ∩ Ioo 0 1)) := by
        ext z
        simp only [mem_preimage, mem_inter_iff, mem_Ioo, ph]
        have := z.2.2
        constructor
        · intro h; exact ⟨h, by linarith [this.1], by linarith [this.2]⟩
        · exact fun h => h.1
      rw [hpre]
      exact (isOpen_theta_preimage χ inter_subset_right (hU.inter isOpen_Ioo)).preimage
        continuous_subtypeVal
    set v' : S → 𝕋 := fun z => ψ z.1 - ((ph z / 2 : ℝ) : 𝕋)
    have hv' : Continuous v' :=
      (ψ.continuous.comp continuous_subtypeVal).sub
        ((AddCircle.continuous_mk' 1).comp (hph'.div_const 2))
    have key := const_of_fibrewise_const ph hph' v' hv' 0 half half_ne_zero.symm
      (fun z => two_torsion' (h2v z.1 (hPG z.2.1))) (α + ε) (β - ε)
      (fun s hs => by
        obtain ⟨y, hy, hyθ⟩ := hph s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨⟨y, hy, by rw [hyθ]; exact hs⟩, hyθ⟩)
      (fun z w hzw hz => by
        have hθz : theta χ z.1 ∈ Ioo α β := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have := (hslice z.2.1 (hPG w.2.1) hzw.symm hθz).1 w.2.1
        simp only [v', ph, this, hzw])
    exact key ⟨x, hx, ⟨by linarith, by linarith⟩⟩ ⟨x₁, hx₁, ⟨by rw [hθx₁]; linarith, by rw [hθx₁]; linarith⟩⟩
      ⟨by linarith, by linarith⟩ (by show theta χ x₁ ∈ Icc (α + ε) (β - ε); rw [hθx₁]; constructor <;> linarith)
  intro x hx hθx
  constructor
  · intro hxP
    have := hconst x hxP hθx
    simp only [hv] at this ⊢
    rw [← this]; abel
  · intro hψx
    obtain ⟨x', hx', hθx'⟩ := hph (theta χ x) hθx
    have hc' := hconst x' hx' (by rw [hθx']; exact hθx)
    simp only [hv, hθx'] at hc'
    refine (hslice hx' hx hθx'.symm (by rw [hθx']; exact hθx)).2 ?_
    rw [hψx, sub_eq_iff_eq_add.1 hc']
    simp only [hv]; abel

end BridgePlan.Windows
