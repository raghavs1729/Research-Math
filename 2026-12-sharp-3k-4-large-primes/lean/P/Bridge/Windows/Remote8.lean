import P.Bridge.Windows.Remote7

/-!
# Remote points: from linked three-tight data to `master`

`Jset a = {0} ∪ [a/2, (1+a)/4] ∪ [(2+a)/4, (1+a)/2]` is w5's `J` (divided by `4`), and
`(1+a)/2 - Jset a ⊆ Esh a` (`sub_Jset`). `to_master`: for linked `T3Data`, a character `ψ` of `G`,
corrections `d_X, d_Y, d_Z` with `ψ(q - κ) - d_P ∈ Jset a` on every trace `K_P`, the consistency
`2 ψ q = d_X + d_Y + d_Z + (1 + a)` and a remote point `ψ(q - κ) = d_P`: contradiction (the offsets of
`master` are `c_P = (1+a)/2 - ψ q ∓ ψ g_P + d_P`, the character `±ψ`, by `q_of_link`).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq}

/-- w5's `J`, in units of the circle `ℝ/ℤ`. -/
noncomputable def Jset (a : ℝ) : Set 𝕋 :=
  ((↑) : ℝ → 𝕋) '' ({0} ∪ Icc (a / 2) ((1 + a) / 4) ∪ Icc ((2 + a) / 4) ((1 + a) / 2))

lemma sub_Jset {a : ℝ} {w : 𝕋} (hw : w ∈ Jset a) : (((1 + a) / 2 : ℝ) : 𝕋) - w ∈ Esh a := by
  obtain ⟨s, hs, rfl⟩ := hw
  refine ⟨(1 + a) / 2 - s, ?_, by rw [AddCircle.coe_sub]⟩
  rcases hs with (h | h) | h
  · rw [mem_singleton_iff] at h; subst h; exact Or.inr (by simp)
  · exact Or.inl (Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩)
  · exact Or.inl (Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩)

namespace T3Data

variable {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}
variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **Linked data with a remote point reduce to `master`.** -/
theorem to_master (hL : Link D) (ψ : ContinuousAddMonoidHom Amb 𝕋) (hψ : ∃ g ∈ hG.L.G, ψ g ≠ 0)
    {a : ℝ} (ha1 : 2 / 3 < a) (ha2 : a < 1) (dX dY dZ : 𝕋)
    (hJX : ∀ κ ∈ KX, ψ (q - κ) - dX ∈ Jset a) (hJY : ∀ κ ∈ KY, ψ (q - κ) - dY ∈ Jset a)
    (hJZ : ∀ κ ∈ KZ, ψ (q - κ) - dZ ∈ Jset a)
    (hcons : 2 • ψ q = dX + dY + dZ + (((1 + a : ℝ)) : 𝕋))
    (hrem : ∃ κ, (κ ∈ KX ∧ ψ (q - κ) = dX) ∨ (κ ∈ KY ∧ ψ (q - κ) = dY) ∨
      (κ ∈ KZ ∧ ψ (q - κ) = dZ)) : False := by
  obtain ⟨r, gX, gY, gZ, hgX, hgY, hgZ, hX, hY, hZ, hKX, hKY, hKZ⟩ := id hL
  have hq := D.q_of_link hgX hgY hgZ hX hY hZ hKX
  set Qa : 𝕋 := (((1 + a) / 2 : ℝ) : 𝕋) with hQa
  have h2Q : (2 : ℕ) • Qa = (((1 + a : ℝ)) : 𝕋) := by
    rw [hQa, ← AddCircle.coe_nsmul]; congr 1; push_cast; ring
  -- the character and the offsets
  set φ : Character hG.L.G := if r then ⟨-ψ, by
    obtain ⟨g, hg, hne⟩ := hψ; exact ⟨g, hg, fun h => hne (by simpa using h)⟩⟩ else ⟨ψ, hψ⟩ with hφ
  set sgn : Amb → Amb := fun g => if r then -g else g with hsgn
  set τ : Amb → Amb → Amb := fun g k => if r then g - k else k - g with hτ
  -- the identity for one side
  have ident : ∀ (g k : Amb) (d : 𝕋),
      φ.χ k + (Qa - ψ q - ψ (sgn g) + d) = Qa - (ψ (q - τ g k) - d) := by
    intro g k d
    cases r
    · simp only [hφ, hsgn, hτ, Bool.false_eq_true, ite_false, map_sub]
      show ψ k + _ = _
      abel
    · simp only [hφ, hsgn, hτ, ite_true, map_sub, map_neg]
      show -ψ k + _ = _
      abel
  have memK : ∀ {i : Fin 3} {g : Amb} {KP : Set Amb}, KP = σ r g ⁻¹' hG.Cr.K i →
      ∀ k ∈ hG.Cr.K i, τ g k ∈ KP := by
    intro i g KP hKP k hk
    rw [hKP]; cases r
    · simp [σ, hτ, hk]
    · simp [σ, hτ, hk]
  have backK : ∀ {i : Fin 3} {g : Amb} {KP : Set Amb}, KP = σ r g ⁻¹' hG.Cr.K i →
      ∀ κ ∈ KP, σ r g κ ∈ hG.Cr.K i ∧ τ g (σ r g κ) = κ := by
    intro i g KP hKP κ hκ
    rw [hKP] at hκ
    refine ⟨hκ, ?_⟩
    cases r
    · simp [σ, hτ]
    · simp [σ, hτ]
  set c : Fin 3 → 𝕋 := ![Qa - ψ q - ψ (sgn gX) + dX, Qa - ψ q - ψ (sgn gY) + dY,
    Qa - ψ q - ψ (sgn gZ) + dZ] with hc
  have hsum : sgn gX + sgn gY + sgn gZ = -q := by
    rw [hq]; cases r
    · simp [hsgn]
    · simp only [hsgn, ite_true]; abel
  refine master hG φ c ha1 ha2 ?_ ?_ ?_
  · intro i k hk
    fin_cases i
    · show φ.χ k + (Qa - ψ q - ψ (sgn gX) + dX) ∈ Esh a
      rw [ident]; exact sub_Jset (hJX _ (memK hKX k hk))
    · show φ.χ k + (Qa - ψ q - ψ (sgn gY) + dY) ∈ Esh a
      rw [ident]; exact sub_Jset (hJY _ (memK hKY k hk))
    · show φ.χ k + (Qa - ψ q - ψ (sgn gZ) + dZ) ∈ Esh a
      rw [ident]; exact sub_Jset (hJZ _ (memK hKZ k hk))
  · show (Qa - ψ q - ψ (sgn gX) + dX) + (Qa - ψ q - ψ (sgn gY) + dY) +
      (Qa - ψ q - ψ (sgn gZ) + dZ) = Qa
    have e : ψ (sgn gX) + ψ (sgn gY) + ψ (sgn gZ) = -ψ q := by
      rw [← map_add, ← map_add, hsum, map_neg]
    have e2 : (2 : ℕ) • ψ q = dX + dY + dZ + (2 : ℕ) • Qa := by rw [h2Q]; exact hcons
    rw [two_nsmul, two_nsmul] at e2
    calc (Qa - ψ q - ψ (sgn gX) + dX) + (Qa - ψ q - ψ (sgn gY) + dY) +
          (Qa - ψ q - ψ (sgn gZ) + dZ)
        = Qa + (dX + dY + dZ + (Qa + Qa)) - (ψ q + ψ q) - ψ q -
            (ψ (sgn gX) + ψ (sgn gY) + ψ (sgn gZ)) := by abel
      _ = Qa := by rw [e, ← e2]; abel
  · obtain ⟨κ, (⟨hκ, he⟩ | ⟨hκ, he⟩ | ⟨hκ, he⟩)⟩ := hrem
    · obtain ⟨hk, hτk⟩ := backK hKX κ hκ
      refine ⟨0, σ r gX κ, hk, ?_⟩
      show φ.χ _ + (Qa - ψ q - ψ (sgn gX) + dX) = Qa
      rw [ident, hτk, he, sub_self, sub_zero]
    · obtain ⟨hk, hτk⟩ := backK hKY κ hκ
      refine ⟨1, σ r gY κ, hk, ?_⟩
      show φ.χ _ + (Qa - ψ q - ψ (sgn gY) + dY) = Qa
      rw [ident, hτk, he, sub_self, sub_zero]
    · obtain ⟨hk, hτk⟩ := backK hKZ κ hκ
      refine ⟨2, σ r gZ κ, hk, ?_⟩
      show φ.χ _ + (Qa - ψ q - ψ (sgn gZ) + dZ) = Qa
      rw [ident, hτk, he, sub_self, sub_zero]

end T3Data

end BridgePlan.Windows
