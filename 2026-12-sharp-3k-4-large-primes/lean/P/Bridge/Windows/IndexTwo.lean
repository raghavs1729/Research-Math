import P.Bridge.Windows.HalfChar
import P.Bridge.Windows.ExtendChar

/-!
# At most one closed subgroup of index two in `G ∩ ker π`

`index_two_unique`: for a closed connected subgroup `G ≤ Amb` and a character `π` nontrivial on `G`, the
group `H = G ∩ ker π` has at most one closed subgroup of index two, and `half_character_of_index_two`
gives the half character `ψ` (`2ψ = π` on `G`) whose kernel on `H` is that subgroup. No hypotheses beyond
the stated ones (G10 is `extend_char`).
-/

open Topology Set

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

/-- `H = G ∩ ker π`. -/
def kerIn (G : AddSubgroup Amb) (π : ContinuousAddMonoidHom Amb 𝕋) : AddSubgroup Amb :=
  G ⊓ (π : Amb →+ 𝕋).ker

lemma isClosed_kerIn {G : AddSubgroup Amb} (hGc : IsClosed (G : Set Amb))
    (π : ContinuousAddMonoidHom Amb 𝕋) : IsClosed (kerIn G π : Set Amb) := by
  have : (kerIn G π : Set Amb) = (G : Set Amb) ∩ π ⁻¹' {0} := by
    ext x; simp [kerIn, AddMonoidHom.mem_ker]
  rw [this]
  exact hGc.inter (isClosed_singleton.preimage π.continuous)

/-- The point `1/2` of the circle. -/
noncomputable def half : 𝕋 := ((1 / 2 : ℝ) : 𝕋)

lemma half_add_half : half + half = 0 := by
  rw [half, ← AddCircle.coe_add]
  exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨1, by norm_num⟩

lemma half_ne_zero : half ≠ 0 := by
  intro h
  have := congrArg (fun y : 𝕋 => ‖y‖) h
  simp only [half, norm_zero] at this
  rw [AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero |>.2 (by norm_num)] at this
  norm_num at this

/-- The order-two character of an index-two closed subgroup `K` of a topological group `X`. -/
noncomputable def indChar {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (K : AddSubgroup X) (hK : IsClosed (K : Set X)) (h2 : K.index = 2) :
    ContinuousAddMonoidHom X 𝕋 where
  toFun x := by classical exact if x ∈ K then 0 else half
  map_zero' := by simp [K.zero_mem]
  map_add' := by
    intro x y
    classical
    have := AddSubgroup.add_mem_iff_of_index_two h2 (a := x) (b := y)
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp_all [half_add_half]
  continuous_toFun := by
    classical
    have : K.FiniteIndex := ⟨by rw [h2]; norm_num⟩
    have hO : IsOpen (K : Set X) := K.isOpen_of_isClosed_of_finiteIndex hK
    rw [continuous_def]
    intro U _
    by_cases h0 : (0 : 𝕋) ∈ U <;> by_cases hh : half ∈ U
    · convert isOpen_univ; ext x; by_cases hx : x ∈ K <;> simp [hx, h0, hh]
    · convert hO; ext x; by_cases hx : x ∈ K <;> simp [hx, h0, hh]
    · convert hK.isOpen_compl; ext x; by_cases hx : x ∈ K <;> simp [hx, h0, hh]
    · convert isOpen_empty; ext x; by_cases hx : x ∈ K <;> simp [hx, h0, hh]

lemma indChar_eq_zero_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (K : AddSubgroup X) (hK : IsClosed (K : Set X)) (h2 : K.index = 2) (x : X) :
    indChar K hK h2 x = 0 ↔ x ∈ K := by
  classical
  change (if x ∈ K then 0 else half) = 0 ↔ x ∈ K
  by_cases hx : x ∈ K <;> simp [hx, half_ne_zero]

lemma two_nsmul_indChar {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (K : AddSubgroup X) (hK : IsClosed (K : Set X)) (h2 : K.index = 2) (x : X) :
    2 • indChar K hK h2 x = 0 := by
  classical
  change 2 • (if x ∈ K then 0 else half) = 0
  by_cases hx : x ∈ K <;> simp [hx, two_nsmul, half_add_half]

/-- **Half character of an index-two subgroup.** Let `Γ ≤ H = G ∩ ker π` be closed of relative index
two. Then there is a character `ψ` of `Amb` with `2ψ = π` on `G` and `H ∩ ker ψ = Γ`. -/
theorem half_character_of_index_two {G : AddSubgroup Amb} (hGc : IsClosed (G : Set Amb))
    (hG : IsConnected (G : Set Amb)) (π : ContinuousAddMonoidHom Amb 𝕋) (hπ : ∃ g ∈ G, π g ≠ 0)
    (Γ : AddSubgroup Amb) (hΓc : IsClosed (Γ : Set Amb)) (_hΓH : Γ ≤ kerIn G π)
    (h2 : Γ.relIndex (kerIn G π) = 2) :
    ∃ ψ : ContinuousAddMonoidHom Amb 𝕋, (∀ g ∈ G, 2 • ψ g = π g) ∧
      ∀ h ∈ kerIn G π, (ψ h = 0 ↔ h ∈ Γ) := by
  set H := kerIn G π
  set K : AddSubgroup H := Γ.addSubgroupOf H
  have hKc : IsClosed (K : Set H) := hΓc.preimage continuous_subtypeVal
  have hK2 : K.index = 2 := h2
  obtain ⟨χ, hχ⟩ := extend_char H (isClosed_kerIn hGc π) (indChar K hKc hK2)
  have hmemH : ∀ h ∈ G, π h = 0 → h ∈ H := fun h hh hπh => ⟨hh, hπh⟩
  have h2χ : ∀ h ∈ G, π h = 0 → 2 • χ h = 0 := by
    intro h hh hπh
    have := hχ ⟨h, hmemH h hh hπh⟩
    rw [this]; exact two_nsmul_indChar _ _ _ _
  have hne : ∃ h ∈ G, π h = 0 ∧ χ h ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : K = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have := hcon x x.2.1 x.2.2
      rw [hχ x, indChar_eq_zero_iff] at this
      exact this
    rw [this, AddSubgroup.index_top] at hK2
    norm_num at hK2
  obtain ⟨ψ, hψ, hψχ⟩ := exists_half_character hGc hG π χ hπ h2χ hne
  refine ⟨ψ, hψ, fun h hh => ?_⟩
  rw [hψχ h hh.1 hh.2, hχ ⟨h, hh⟩, indChar_eq_zero_iff]
  exact AddSubgroup.mem_addSubgroupOf

/-- **`G ∩ ker π` has at most one closed subgroup of index two** ("there is at most one such
index-two subgroup in H"). -/
theorem index_two_unique {G : AddSubgroup Amb} (hGc : IsClosed (G : Set Amb))
    (hG : IsConnected (G : Set Amb)) (π : ContinuousAddMonoidHom Amb 𝕋) (hπ : ∃ g ∈ G, π g ≠ 0)
    (Γ₁ Γ₂ : AddSubgroup Amb) (hc₁ : IsClosed (Γ₁ : Set Amb)) (hc₂ : IsClosed (Γ₂ : Set Amb))
    (hle₁ : Γ₁ ≤ kerIn G π) (hle₂ : Γ₂ ≤ kerIn G π)
    (h₁ : Γ₁.relIndex (kerIn G π) = 2) (h₂ : Γ₂.relIndex (kerIn G π) = 2) : Γ₁ = Γ₂ := by
  obtain ⟨ψ₁, hψ₁, e₁⟩ := half_character_of_index_two hGc hG π hπ Γ₁ hc₁ hle₁ h₁
  obtain ⟨ψ₂, hψ₂, e₂⟩ := half_character_of_index_two hGc hG π hπ Γ₂ hc₂ hle₂ h₂
  have heq := half_unique hG π ψ₁ ψ₂ hψ₁ hψ₂
  ext x
  constructor
  · intro hx
    have hH := hle₁ hx
    rw [← e₂ x hH, ← heq x hH.1, e₁ x hH]; exact hx
  · intro hx
    have hH := hle₂ hx
    rw [← e₁ x hH, heq x hH.1, e₂ x hH]; exact hx

end BridgePlan.Windows
