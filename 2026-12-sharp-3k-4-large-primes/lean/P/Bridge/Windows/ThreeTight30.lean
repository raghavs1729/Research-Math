import P.Bridge.Windows.ThreeTight29

/-!
# Lifts of avoided sums with two offsets (case B2, 4.7 continuous part)

`lift_J2`: as `lift_J`, for sides containing the arcs of two offsets `v₁`, `v₂` (`2v = 0`): the lift of
`ψ z - (v₁ + v₂)` lies in `{0, t} ∪ [1/2, 1/2 + t/2] ∪ [3/4 + t/2, 1)`.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

/-- **Lifts of avoided sums, two offsets.** -/
theorem lift_J2 {P₁ P₂ : Set Amb} {ψ : ContinuousAddMonoidHom Amb 𝕋}
    (hψs : ∀ y : 𝕋, ∃ g ∈ hG.L.G, ψ g = y) {v₁ v₂ : 𝕋} (hv₁ : 2 • v₁ = 0) (hv₂ : 2 • v₂ = 0) {t : ℝ} (ht0 : 0 < t)
    (ht : t < 1 / 2) (h₁ : (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 v₁ t ⊆ P₁)
    (h₂ : (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 v₂ t ⊆ P₂) {z : Amb} (hz : z ∈ hG.L.G)
    (hnot : z ∉ gint hG.L.G P₁ + gint hG.L.G P₂) :
    lift (ψ z - (v₁ + v₂)) = 0 ∨ lift (ψ z - (v₁ + v₂)) = t ∨
      lift (ψ z - (v₁ + v₂)) ∈ Icc (1 / 2) (1 / 2 + t / 2) ∨ 3 / 4 + t / 2 ≤ lift (ψ z - (v₁ + v₂)) := by
  set f := lift (ψ z - (v₁ + v₂)) with hf
  have hf0 := lift_nonneg (ψ z - (v₁ + v₂))
  have hf1 := lift_lt_one (ψ z - (v₁ + v₂))
  have hO : ∀ v : 𝕋, IsOpen (arcs2 v t) := fun v => (isOpen_arcO _ _ _).union (isOpen_arcO _ _ _)
  have hgint : ∀ {P : Set Amb} {v : 𝕋}, (hG.L.G : Set Amb) ∩ ψ ⁻¹' arcs2 v t ⊆ P →
      ∀ x ∈ hG.L.G, ψ x ∈ arcs2 v t → x ∈ gint hG.L.G P := fun {P v} hP x hx hxO =>
    ⟨hx, ψ ⁻¹' arcs2 v t, (hO v).preimage ψ.continuous, hxO, fun y ⟨hyO, hyG⟩ => hP ⟨hyG, hyO⟩⟩
  -- arcs of `v₁` and `v₂` from arcs of `0` (as `v + v = 0`)
  have key0 : ∀ α β : 𝕋, α ∈ arcs2 v₁ t → β ∈ arcs2 v₂ t → α + β = ψ z → False := by
    intro α β hα hβ hαβ
    obtain ⟨x, hx, hψx⟩ := hψs α
    apply hnot
    refine ⟨x, hgint h₁ x hx (hψx ▸ hα), z - x, hgint h₂ (z - x) (hG.L.G.sub_mem hz hx) ?_, by abel⟩
    rw [map_sub, hψx, ← hαβ, add_sub_cancel_left]; exact hβ
  have hsh : ∀ {v : 𝕋} {α : 𝕋}, α ∈ arcs2 (0 : 𝕋) t → v + α ∈ arcs2 v t := by
    rintro v α (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact Or.inl ⟨r, hr, by simp only [zero_add]⟩
    · exact Or.inr ⟨r, hr, by simp only [zero_add]; abel⟩
  have key : ∀ α β : 𝕋, α ∈ arcs2 (0 : 𝕋) t → β ∈ arcs2 (0 : 𝕋) t →
      α + β = ψ z - (v₁ + v₂) → False := fun α β hα hβ hαβ =>
    key0 (v₁ + α) (v₂ + β) (hsh hα) (hsh hβ) (by
      rw [(show v₁ + α + (v₂ + β) = (v₁ + v₂) + (α + β) by abel), hαβ]; abel)
  have hv : 2 • (0 : 𝕋) = 0 := smul_zero 2
  have hψz : ψ z - (v₁ + v₂) = ((f : ℝ) : 𝕋) := (coe_lift _).symm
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
      refine key ((0 : 𝕋) + ((f / 2 : ℝ) : 𝕋)) ((0 : 𝕋) + ((f / 2 : ℝ) : 𝕋))
        (Or.inl ⟨f / 2, ⟨by linarith, by linarith⟩, rfl⟩) (Or.inl ⟨f / 2, ⟨by linarith, by linarith⟩, rfl⟩) ?_
      rw [hψz, show (0 : 𝕋) + ((f / 2 : ℝ) : 𝕋) + ((0 : 𝕋) + ((f / 2 : ℝ) : 𝕋)) =
        2 • (0 : 𝕋) + ((f / 2 + f / 2 : ℝ) : 𝕋) by rw [AddCircle.coe_add, two_nsmul]; abel, hv, zero_add]
      ring_nf
    · -- `f ∈ (t, 1/2)`
      refine key ((0 : 𝕋) + ((1 / 2 : ℝ) : 𝕋) + ((f / 2 : ℝ) : 𝕋)) ((0 : 𝕋) + ((1 / 2 : ℝ) : 𝕋) + ((f / 2 : ℝ) : 𝕋))
        (Or.inr ⟨f / 2, ⟨by linarith, by linarith⟩, rfl⟩) (Or.inr ⟨f / 2, ⟨by linarith, by linarith⟩, rfl⟩) ?_
      rw [hψz, show (0 : 𝕋) + ((1 / 2 : ℝ) : 𝕋) + ((f / 2 : ℝ) : 𝕋) + ((0 : 𝕋) + ((1 / 2 : ℝ) : 𝕋) + ((f / 2 : ℝ) : 𝕋)) =
        2 • (0 : 𝕋) + (2 : ℕ) • ((1 / 2 : ℝ) : 𝕋) + ((f / 2 + f / 2 : ℝ) : 𝕋) by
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
    refine key ((0 : 𝕋) + ((r₁ : ℝ) : 𝕋)) ((0 : 𝕋) + ((1 / 2 : ℝ) : 𝕋) + ((r₂ : ℝ) : 𝕋))
      (Or.inl ⟨r₁, ⟨hr₁0, hr₁1⟩, rfl⟩) (Or.inr ⟨r₂, ⟨hr₂0, hr₂1⟩, rfl⟩) ?_
    rw [hψz, show (0 : 𝕋) + ((r₁ : ℝ) : 𝕋) + ((0 : 𝕋) + ((1 / 2 : ℝ) : 𝕋) + ((r₂ : ℝ) : 𝕋)) =
      2 • (0 : 𝕋) + ((1 / 2 + r₁ + r₂ : ℝ) : 𝕋) by
        rw [AddCircle.coe_add, AddCircle.coe_add, two_nsmul]; abel, hv, zero_add]
    congr 1; rw [hr₂, he]; ring

end BridgePlan.Windows
