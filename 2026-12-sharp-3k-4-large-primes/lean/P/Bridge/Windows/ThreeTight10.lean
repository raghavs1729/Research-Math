import P.Bridge.Windows.ThreeTight9

/-!
# Three tight cores: the half character and the shape of the lower part (w5 Steps 7–8)

`psi_exists`: a character `ψ` with `2ψ = χ` on `G` whose kernel on `H` is the stabilizer of every lower
slice (one index-two subgroup, by `index_two_unique`). `psi_const`, `psi_full`: `ψ` is constant on the
lower slices, and a slice contains every point of its coset with the same `ψ`. `lower_shape`: the
lift `ψ - θ/2 ∈ {0, 1/2}` is constant over `(0,t)` (`const_of_fibrewise_const`), so the lower part of
`X` is a full `ψ`-band: `x ∈ X ↔ ψ x = θx/2 + v₀` for `x ∈ G` over `(0,t)`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- The two-torsion of the circle. -/
lemma two_torsion' {y : 𝕋} (h : 2 • y = 0) : y = 0 ∨ y = ((1 / 2 : ℝ) : 𝕋) := by
  have hy : y = ((lift y : ℝ) : 𝕋) := (coe_lift y).symm
  rw [hy, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have h0 := lift_nonneg y
  have h1 := lift_lt_one y
  simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hn2 : (n : ℝ) < 2 := by linarith
  have : n = 0 ∨ n = 1 := by
    have a : 0 ≤ n := by exact_mod_cast hn0
    have b : n < 2 := by exact_mod_cast hn2
    omega
  rcases this with rfl | rfl
  · left; rw [hy, show lift y = 0 by push_cast at hn; linarith]; simp
  · right; rw [hy, show lift y = 1 / 2 by push_cast at hn; linarith]

/-- The set of points of `X` over `[a,b]` is closed. -/
lemma isClosed_band {P : Set Amb} (hP : IsClosed P) {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) :
    IsClosed {x | x ∈ P ∧ theta χ x ∈ Icc a b} := by
  have : {x | x ∈ P ∧ theta χ x ∈ Icc a b} = P ∩ χ ⁻¹' (((↑) : ℝ → 𝕋) '' Icc a b) := by
    ext x; constructor
    · rintro ⟨hx, hθ⟩; exact ⟨hx, ⟨theta χ x, hθ, (chi_eq_theta χ x).symm⟩⟩
    · rintro ⟨hx, s, hs, hsx⟩
      exact ⟨hx, by rw [theta_eq_of_chi χ (ha.trans hs.1) (hs.2.trans_lt hb) hsx.symm]; exact hs⟩
  rw [this]
  exact hP.inter ((isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.preimage χ.continuous)

lemma isClosed_stab_fibre {H : AddSubgroup Amb} [CompactSpace H] (g : Amb) {P : Set Amb} (hP : IsClosed P) :
    IsClosed (CptGrp.stab (fibre H g P) : Set H) :=
  CptGrp.isClosed_stab (isClosed_fibre H g hP)

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **The half character** of the lower slices. -/
theorem psi_exists (ht : theta χ q ≤ 1 / 2) (hLc : D.Lc) (htpos : 0 < theta χ q) :
    ∃ ψ : ContinuousAddMonoidHom Amb 𝕋, (∀ g ∈ hG.L.G, 2 • ψ g = χ g) ∧
      ∀ g ∈ hG.L.G, theta χ g ∈ Ioo 0 (theta χ q) → ∀ h : kerIn hG.L.G χ,
        (h ∈ CptGrp.stab (fibre (kerIn hG.L.G χ) g X) ↔ ψ h = 0) := by
  set H := kerIn hG.L.G χ
  set t := theta χ q with htdef
  obtain ⟨g₁, hg₁, hχg₁⟩ := D.surj ((t / 2 : ℝ) : 𝕋)
  have hθ₁ : theta χ g₁ = t / 2 := theta_eq_of_chi χ (by linarith) (by linarith) hχg₁
  have hθ₁' : theta χ g₁ ∈ Ioo 0 t := by rw [hθ₁]; constructor <;> linarith
  obtain ⟨_, _, _, h₁⟩ := D.slice_coset ht hLc htpos hg₁ hθ₁'
  have hc₁ := isClosed_stab_fibre (H := H) g₁ D.Xcl
  obtain ⟨hcl₁, hle₁, hri₁⟩ := push_index_two hc₁ h₁
  have hπ : ∃ g ∈ hG.L.G, χ g ≠ 0 := ⟨g₁, hg₁, by
    rw [chi_eq_theta χ g₁, hθ₁]; intro h
    rw [AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    simp only [zsmul_eq_mul, mul_one] at hn
    have a : (0:ℝ) < n := by linarith
    have b : (n:ℝ) < 1 := by linarith
    have a' : 0 < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    omega⟩
  obtain ⟨ψ, hψ, hker⟩ := half_character_of_index_two hG.L.closed hG.L.connected χ hπ _ hcl₁ hle₁ hri₁
  refine ⟨ψ, hψ, fun g hg hθ h => ?_⟩
  obtain ⟨_, _, _, h2⟩ := D.slice_coset ht hLc htpos hg hθ
  obtain ⟨hcl, hle, hri⟩ := push_index_two (isClosed_stab_fibre (H := H) g D.Xcl) h2
  have heq := index_two_unique hG.L.closed hG.L.connected χ hπ _ _ hcl hcl₁ hle hle₁ hri hri₁
  rw [hker h h.2, ← heq]
  exact (AddSubgroup.mem_map_iff_mem (f := (kerIn hG.L.G χ).subtype) Subtype.val_injective).symm

/-- **Slices and `ψ`**: a point of the coset of `x ∈ X` lies in `X` iff it has the same `ψ`. -/
lemma psi_slice (ht : theta χ q ≤ 1 / 2) (hLc : D.Lc) (htpos : 0 < theta χ q)
    {ψ : ContinuousAddMonoidHom Amb 𝕋}
    (hψker : ∀ g ∈ hG.L.G, theta χ g ∈ Ioo 0 (theta χ q) → ∀ h : kerIn hG.L.G χ,
      (h ∈ CptGrp.stab (fibre (kerIn hG.L.G χ) g X) ↔ ψ h = 0))
    {x x' : Amb} (hx : x ∈ X) (hx' : x' ∈ hG.L.G) (hθ : theta χ x' = theta χ x)
    (hθx : theta χ x ∈ Ioo 0 (theta χ q)) : x' ∈ X ↔ ψ x' = ψ x := by
  set H := kerIn hG.L.G χ
  have hxG := D.XG hx
  have hk := mem_kerIn_of_theta hx' hxG hθ
  set k : H := ⟨x' - x, hk⟩
  obtain ⟨h₀, hh₀, hcos, -⟩ := D.slice_coset ht hLc htpos hxG hθx
  have h0F : (0 : H) ∈ fibre H x X := by simpa [fibre] using hx
  have hz := (hcos 0).1 h0F
  have e1 : x' ∈ X ↔ k ∈ fibre H x X := by
    show x' ∈ X ↔ x + (x' - x) ∈ X
    rw [add_sub_cancel]
  rw [e1, hcos k]
  have e2 : k - h₀ ∈ CptGrp.stab (fibre H x X) ↔ k ∈ CptGrp.stab (fibre H x X) := by
    constructor
    · intro h
      have := (CptGrp.stab (fibre H x X)).sub_mem h hz
      rwa [show k - h₀ - (0 - h₀) = k by abel] at this
    · intro h
      have := (CptGrp.stab (fibre H x X)).add_mem h hz
      rwa [show k + (0 - h₀) = k - h₀ by abel] at this
  rw [e2, hψker x hxG hθx k]
  show ψ (x' - x) = 0 ↔ ψ x' = ψ x
  rw [map_sub, sub_eq_zero]

/-- **The lower part is a full `ψ`-band.** -/
theorem lower_shape (ht : theta χ q ≤ 1 / 2) (hLc : D.Lc) (htpos : 0 < theta χ q) :
    ∃ ψ : ContinuousAddMonoidHom Amb 𝕋, (∀ g ∈ hG.L.G, 2 • ψ g = χ g) ∧ ∃ v₀ : 𝕋,
      ∀ x ∈ hG.L.G, theta χ x ∈ Ioo 0 (theta χ q) →
        (x ∈ X ↔ ψ x = ((theta χ x / 2 : ℝ) : 𝕋) + v₀) := by
  set t := theta χ q with htdef
  obtain ⟨ψ, hψ, hψker⟩ := D.psi_exists ht hLc htpos
  set v : Amb → 𝕋 := fun x => ψ x - ((theta χ x / 2 : ℝ) : 𝕋) with hv
  have h2v : ∀ x ∈ hG.L.G, 2 • v x = 0 := by
    intro x hx
    simp only [hv, smul_sub, hψ x hx, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [chi_eq_theta χ x, show 2 * (theta χ x / 2) = theta χ x by ring, sub_self]
  obtain ⟨x₁, hx₁, hθx₁⟩ := D.phase_mem hLc (w := t / 2) ⟨by linarith, by linarith⟩
  refine ⟨ψ, hψ, v x₁, ?_⟩
  -- constancy of `v` on the lower part
  have hconst : ∀ x ∈ X, theta χ x ∈ Ioo 0 t → v x = v x₁ := by
    intro x hx hθx
    set ε := min (theta χ x) (t - theta χ x) with hε
    have hε0 : 0 < ε := lt_min hθx.1 (by linarith [hθx.2])
    have hεx : ε ≤ theta χ x := min_le_left _ _
    have hεx' : ε ≤ t - theta χ x := min_le_right _ _
    set S := {z | z ∈ X ∧ theta χ z ∈ Icc ε (t - ε)}
    have hScl : IsClosed S := isClosed_band D.Xcl hε0.le (by linarith [theta_lt_one χ q])
    haveI : CompactSpace S := isCompact_iff_compactSpace.1 hScl.isCompact
    set ph : S → ℝ := fun z => theta χ z.1
    have hph : Continuous ph := by
      rw [continuous_def]
      intro U hU
      have hpre : ph ⁻¹' U = Subtype.val ⁻¹' (theta χ ⁻¹' (U ∩ Ioo 0 1)) := by
        ext z
        simp only [mem_preimage, mem_inter_iff, mem_Ioo, ph]
        have := z.2.2
        constructor
        · intro h; exact ⟨h, by linarith [this.1], by linarith [this.2, theta_lt_one χ q]⟩
        · exact fun h => h.1
      rw [hpre]
      exact (isOpen_theta_preimage χ inter_subset_right (hU.inter isOpen_Ioo)).preimage
        continuous_subtypeVal
    set v' : S → 𝕋 := fun z => ψ z.1 - ((ph z / 2 : ℝ) : 𝕋)
    have hv' : Continuous v' :=
      (ψ.continuous.comp continuous_subtypeVal).sub
        ((AddCircle.continuous_mk' 1).comp (hph.div_const 2))
    have key := const_of_fibrewise_const ph hph v' hv' 0 half half_ne_zero.symm
      (fun z => two_torsion' (h2v z.1 (D.XG z.2.1))) ε (t - ε)
      (fun s hs => by
        obtain ⟨y, hy, hyθ⟩ := D.phase_mem hLc (w := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨⟨y, hy, by rw [hyθ]; exact hs⟩, hyθ⟩)
      (fun z w hzw hz => by
        have hθz : theta χ z.1 ∈ Ioo 0 t := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have := (D.psi_slice ht hLc htpos hψker z.2.1 (D.XG w.2.1) hzw.symm hθz).1 w.2.1
        simp only [v', ph, this, hzw])
    have := key ⟨x, hx, ⟨hεx, by linarith⟩⟩ ⟨x₁, hx₁, ⟨by rw [hθx₁]; linarith [min_le_left (theta χ x) (t - theta χ x), min_le_right (theta χ x) (t - theta χ x)], by rw [hθx₁]; linarith [min_le_left (theta χ x) (t - theta χ x), min_le_right (theta χ x) (t - theta χ x)]⟩⟩
      ⟨hεx, by linarith⟩ (by
        show theta χ x₁ ∈ Icc ε (t - ε)
        rw [hθx₁]
        constructor <;> linarith [min_le_left (theta χ x) (t - theta χ x),
          min_le_right (theta χ x) (t - theta χ x)])
    exact this
  intro x hx hθx
  constructor
  · intro hxX
    have := hconst x hxX hθx
    simp only [hv] at this ⊢
    rw [← this]; abel
  · intro hψx
    obtain ⟨x', hx', hθx'⟩ := D.phase_mem hLc (w := theta χ x) hθx
    have hc' := hconst x' hx' (by rw [hθx']; exact hθx)
    simp only [hv, hθx'] at hc'
    refine (D.psi_slice ht hLc htpos hψker hx' hx hθx'.symm (by rw [hθx']; exact hθx)).2 ?_
    rw [hψx, sub_eq_iff_eq_add.1 hc']
    simp only [hv]; abel

end T3Data

end BridgePlan.Windows
