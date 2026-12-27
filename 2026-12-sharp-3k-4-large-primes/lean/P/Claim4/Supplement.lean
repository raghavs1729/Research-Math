import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The one-dimensional supplement argument (secondsections.md l.62–66, l.230–232; quarter/rankcheck.md l.41–46)

"If a generic sum has a radical vector outside `H` then `g = b_E`, since that vector supplements `H` in `H'`."
"A radical vector outside `H` would give a basis of `H'` obtained by appending that vector to a basis of `H`.
The extra row and column would be zero, so the rank `g` would equal the rank on `H`."

Formal version: `B` a reflexive bilinear form, `H ≤ H'` with `dim H' = dim H + 1`. If the radical of `B` on
`H'` contains a vector outside `H`, then `rank_{H'} B ≤ rank_H B`. Contrapositive (`radical_le_of_rank_lt`): if
`rank_H B < rank_{H'} B` (the case `g > b_E`), every radical vector on `H'` lies in `H`.
-/

open Module LinearMap LinearMap.BilinForm Submodule

namespace Claim4

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- the radical of `B` on `W` -/
def rad (B : LinearMap.BilinForm K V) (W : Submodule K V) : Submodule K V := W ⊓ B.orthogonal W

/-- the rank of `B` on `W` -/
noncomputable def rankOn (B : LinearMap.BilinForm K V) (W : Submodule K V) : ℕ :=
  finrank K W - finrank K (rad B W)

theorem rankOn_le_of_rad_not_le (B : LinearMap.BilinForm K V) (hB : B.IsRefl)
    {H H' : Submodule K V} (hHH : H ≤ H') (hdim : finrank K H' = finrank K H + 1)
    {r : V} (hr : r ∈ rad B H') (hrH : r ∉ H) : rankOn B H' ≤ rankOn B H := by
  have hrH' : r ∈ H' := hr.1
  -- `H' = H ⊔ span {r}`
  have hsup : H ⊔ span K {r} = H' := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hHH ((span_singleton_le_iff_mem _ _).2 hrH'))
    have hdisj : H ⊓ span K {r} = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxH, hxr⟩
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hxr
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd ((H.smul_mem_iff hc).1 hxH) hrH
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq H (span K {r})
    have hr0 : r ≠ 0 := fun h => hrH (h ▸ H.zero_mem)
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hr0] at h1
    omega
  -- `rad_H ⊔ span {r} ≤ rad_{H'}`
  have hle : rad B H ⊔ span K {r} ≤ rad B H' := by
    apply sup_le
    · intro u ⟨huH, hu⟩
      refine ⟨hHH huH, ?_⟩
      rw [← hsup]
      intro w hw
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hb
      have h1 : B a u = 0 := hu a ha
      have h2 : B r u = 0 := hB _ _ (hr.2 u (hHH huH))
      show B (a + c • r) u = 0
      simp [h1, h2]
    · exact (span_singleton_le_iff_mem _ _).2 hr
  have hdisj : rad B H ⊓ span K {r} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxH, hxr⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hxr
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd ((H.smul_mem_iff hc).1 hxH.1) hrH
  have hr0 : r ≠ 0 := fun h => hrH (h ▸ H.zero_mem)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (rad B H) (span K {r})
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hr0] at h1
  have h2 := Submodule.finrank_mono hle
  have h3 : finrank K (rad B H) ≤ finrank K H := Submodule.finrank_mono inf_le_left
  unfold rankOn
  omega

/-- the case `g > b_E`: every radical vector on `H'` lies in `H` -/
theorem radical_le_of_rank_lt (B : LinearMap.BilinForm K V) (hB : B.IsRefl)
    {H H' : Submodule K V} (hHH : H ≤ H') (hdim : finrank K H' = finrank K H + 1)
    (hlt : rankOn B H < rankOn B H') : rad B H' ≤ H := by
  intro r hr
  by_contra hrH
  exact absurd (rankOn_le_of_rad_not_le B hB hHH hdim hr hrH) (not_le.2 hlt)

end Claim4
