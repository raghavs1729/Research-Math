import P.Bridge.Windows.ThreeTight14

/-!
# Three tight cores, case A: the common shape (4.7, continuous part)

With all three sides equal to `ψ`-bands `v₀ + (0,t/2)` (lower) and `v₀ + 1/2 + (t/2, 1/4)` (upper):
`lift_J`: for `z = q - κ` (`κ` a trace point), the lift of `ψ z` avoids the open sums, so it lies in
`{0, t} ∪ [1/2, 1/2 + t/2] ∪ [3/4 + t/2, 1)`; `window_of_lifts`: windows from lifts in `[1/2, 1]`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

lemma isOpen_arcO (v : 𝕋) (a b : ℝ) : IsOpen (arcO v a b) := by
  have : arcO v a b = (fun y => v + y) '' (((↑) : ℝ → 𝕋) '' Ioo a b) := by
    unfold arcO; rw [image_image]
  rw [this]
  exact (Homeomorph.addLeft v).isOpenMap _ (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)

/-- The open set of the two arcs. -/
noncomputable def arcs2 (v₀ : 𝕋) (t : ℝ) : Set 𝕋 :=
  arcO v₀ 0 (t / 2) ∪ arcO (v₀ + ((1 / 2 : ℝ) : 𝕋)) (t / 2) (1 / 4)

/-- **Lifts of avoided sums.** -/
theorem lift_J {P₁ P₂ : Set Amb} {ψ : ContinuousAddMonoidHom Amb 𝕋}
    (hψs : ∀ y : 𝕋, ∃ g ∈ hG.L.G, ψ g = y) {v₀ : 𝕋} (hv : 2 • v₀ = 0) {t : ℝ} (ht0 : 0 < t)
    (ht : t < 1 / 2) (h₁ : (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 v₀ t ⊆ P₁)
    (h₂ : (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 v₀ t ⊆ P₂) {z : Amb} (hz : z ∈ hG.L.G)
    (hnot : z ∉ gint hG.L.G P₁ + gint hG.L.G P₂) :
    lift (ψ z) = 0 ∨ lift (ψ z) = t ∨ lift (ψ z) ∈ Icc (1 / 2) (1 / 2 + t / 2) ∨
      3 / 4 + t / 2 ≤ lift (ψ z) := by
  set f := lift (ψ z) with hf
  have hf0 := lift_nonneg (ψ z)
  have hf1 := lift_lt_one (ψ z)
  have hO : IsOpen (arcs2 v₀ t) := (isOpen_arcO _ _ _).union (isOpen_arcO _ _ _)
  have hgint : ∀ {P : Set Amb}, (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 v₀ t ⊆ P →
      ∀ x ∈ hG.L.G, ψ x ∈ arcs2 v₀ t → x ∈ gint hG.L.G P := fun {P} hP x hx hxO =>
    ⟨hx, ψ ⁻¹' arcs2 v₀ t, hO.preimage ψ.continuous, hxO, fun y ⟨hyO, hyG⟩ => hP ⟨hyG, hyO⟩⟩
  have key : ∀ α β : 𝕋, α ∈ arcs2 v₀ t → β ∈ arcs2 v₀ t → α + β = ψ z → False := by
    intro α β hα hβ hαβ
    obtain ⟨x, hx, hψx⟩ := hψs α
    apply hnot
    refine ⟨x, hgint h₁ x hx (hψx ▸ hα), z - x, hgint h₂ (z - x) (hG.L.G.sub_mem hz hx) ?_, by abel⟩
    rw [map_sub, hψx, ← hαβ, add_sub_cancel_left]; exact hβ
  have hψz : ψ z = ((f : ℝ) : 𝕋) := (coe_lift _).symm
  have h2h : (2 : ℕ) • ((1 / 2 : ℝ) : 𝕋) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      AddCircle.coe_period]
  by_contra hcon
  push_neg at hcon
  obtain ⟨hn0, hnt, hnJ1, hnJ2⟩ := hcon
  rcases lt_or_ge f (1 / 2) with hlt | hge
  · rcases lt_or_gt_of_ne hnt with hft | hft
    · -- `f ∈ (0,t)`
      have hfpos : 0 < f := lt_of_le_of_ne hf0 (Ne.symm hn0)
      refine key (v₀ + ((f / 2 : ℝ) : 𝕋)) (v₀ + ((f / 2 : ℝ) : 𝕋))
        (Or.inl ⟨f / 2, ⟨by linarith, by linarith⟩, rfl⟩) (Or.inl ⟨f / 2, ⟨by linarith, by linarith⟩, rfl⟩) ?_
      rw [hψz, show v₀ + ((f / 2 : ℝ) : 𝕋) + (v₀ + ((f / 2 : ℝ) : 𝕋)) =
        2 • v₀ + ((f / 2 + f / 2 : ℝ) : 𝕋) by rw [AddCircle.coe_add, two_nsmul]; abel, hv, zero_add]
      ring_nf
    · -- `f ∈ (t, 1/2)`
      refine key (v₀ + ((1 / 2 : ℝ) : 𝕋) + ((f / 2 : ℝ) : 𝕋)) (v₀ + ((1 / 2 : ℝ) : 𝕋) + ((f / 2 : ℝ) : 𝕋))
        (Or.inr ⟨f / 2, ⟨by linarith, by linarith⟩, rfl⟩) (Or.inr ⟨f / 2, ⟨by linarith, by linarith⟩, rfl⟩) ?_
      rw [hψz, show v₀ + ((1 / 2 : ℝ) : 𝕋) + ((f / 2 : ℝ) : 𝕋) + (v₀ + ((1 / 2 : ℝ) : 𝕋) + ((f / 2 : ℝ) : 𝕋)) =
        2 • v₀ + (2 : ℕ) • ((1 / 2 : ℝ) : 𝕋) + ((f / 2 + f / 2 : ℝ) : 𝕋) by
          rw [AddCircle.coe_add, two_nsmul, two_nsmul]; abel, hv, h2h, zero_add, zero_add]
      ring_nf
  · -- `f ∈ (1/2 + t/2, 3/4 + t/2)`
    have hJ1 : 1 / 2 + t / 2 < f := by
      by_contra h; push_neg at h; exact hnJ1 ⟨hge, h⟩
    set e := f - 1 / 2 with he
    set r₁ := 2 * t * (e - t / 2) with hr₁
    set r₂ := e - r₁ with hr₂
    have hr₁0 : 0 < r₁ := by rw [hr₁]; apply mul_pos (by linarith); linarith
    have hr₁1 : r₁ < t / 2 := by rw [hr₁]; nlinarith
    have hr₂0 : t / 2 < r₂ := by rw [hr₂, hr₁]; nlinarith
    have hr₂1 : r₂ < 1 / 4 := by rw [hr₂, hr₁]; nlinarith
    refine key (v₀ + ((r₁ : ℝ) : 𝕋)) (v₀ + ((1 / 2 : ℝ) : 𝕋) + ((r₂ : ℝ) : 𝕋))
      (Or.inl ⟨r₁, ⟨hr₁0, hr₁1⟩, rfl⟩) (Or.inr ⟨r₂, ⟨hr₂0, hr₂1⟩, rfl⟩) ?_
    rw [hψz, show v₀ + ((r₁ : ℝ) : 𝕋) + (v₀ + ((1 / 2 : ℝ) : 𝕋) + ((r₂ : ℝ) : 𝕋)) =
      2 • v₀ + ((1 / 2 + r₁ + r₂ : ℝ) : 𝕋) by
        rw [AddCircle.coe_add, AddCircle.coe_add, two_nsmul]; abel, hv, zero_add]
    congr 1; rw [hr₂, he]; ring

/-- **Windows from lifts in `[1/2, 1]`.** -/
lemma window_of_lifts (ρ : ContinuousAddMonoidHom Amb 𝕋) {K : Set Amb} {q : Amb}
    (h : ∀ κ ∈ K, ∃ s ∈ Icc (1 / 2 : ℝ) 1, ρ (q - κ) = (s : 𝕋)) : InWindow (ρ '' K) (1 / 2) := by
  refine ⟨lift (ρ q) - 1, ?_⟩
  rintro _ ⟨κ, hκ, rfl⟩
  obtain ⟨s, hs, hse⟩ := h κ hκ
  refine ⟨lift (ρ q) - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  have : ρ κ = ρ q - ρ (q - κ) := by rw [map_sub]; abel
  rw [this, hse, AddCircle.coe_sub, coe_lift]

/-- The character `3ψ`. -/
def triple (ψ : ContinuousAddMonoidHom Amb 𝕋) : ContinuousAddMonoidHom Amb 𝕋 where
  toFun x := 3 • ψ x
  map_zero' := by simp
  map_add' x y := by simp [smul_add]
  continuous_toFun := (continuous_nsmul 3).comp ψ.continuous

/-- **Remaining case: remote points** (4.7, the grid part: w5 "It remains to exclude remote points"). -/
def RemoteStmt (F : FailSeq) : Prop :=
  ∀ (hG : GoodLimit F), hG.α = 1 / 4 → ∀ (χ : ContinuousAddMonoidHom Amb 𝕋) (X Y Z KX KY KZ : Set Amb)
    (uX uY uZ q : Amb) (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q), Link D →
    0 < theta χ q → theta χ q < 1 / 6 →
    ∀ ψ : ContinuousAddMonoidHom Amb 𝕋, (∀ g ∈ hG.L.G, 2 • ψ g = χ g) → ∀ v₀ : 𝕋, 2 • v₀ = 0 →
      (∀ P ∈ ({X, Y, Z} : Set (Set Amb)), LB (hG := hG) (χ := χ) P ψ v₀ (theta χ q) ∧
        UB (hG := hG) (χ := χ) P ψ (v₀ + ((1 / 2 : ℝ) : 𝕋)) (theta χ q)) →
      (∃ κ, (κ ∈ KX ∨ κ ∈ KY ∨ κ ∈ KZ) ∧ ψ (q - κ) = ((theta χ q : ℝ) : 𝕋)) → False

end BridgePlan.Windows
