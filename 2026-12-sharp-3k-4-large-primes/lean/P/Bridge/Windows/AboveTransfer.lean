import P.Bridge.Windows.AboveRestart3
import P.Bridge.Windows.Transfer
import Mathlib.Topology.UrysohnsLemma

/-!
# Above four: from character windows on the cores to masses on arcs (w5 Lemma transfer (b))

If a character `χ` puts the core `X_i` in a closed window of length `ℓ` of `𝕋`, then for the grid
frequency `k` realizing `χ` (4.0), all but `η α p` points of the side have a lift within `η`
of a fixed arc of length `ℓ/α` (paper units), for every `η > 0` (`window_bad`); hence the limit
primitive of the side has its full mass on an arc of length `ℓ/α` (`window_mass`).
-/

open Finset Filter Topology Set MeasureTheory
open scoped Pointwise

namespace BridgePlan.Above

open LowDensity Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} (hG : GoodLimit F)

open Classical in
/-- **Transfer of a core window to the grids.** -/
theorem window_bad (χ : ContinuousAddMonoidHom Amb 𝕋) (k : (n : ℕ) → ZMod (F.p n))
    (hreal : ∀ᶠ n in Uf, ∀ x : ZMod (F.p n),
      χ (hG.L.φ n x) = (letI := F.fact n; ZMod.toAddCircle (k n * x)))
    (i : Fin 3) (c ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hwin : χ '' hG.Cr.core i ⊆ ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n in Uf, (((F.X i n).filter (fun a => ¬ ∃ j : ℤ,
      Int.fract c / hG.α - η ≤ (ph k n a + j) / hG.α ∧
      (ph k n a + j) / hG.α ≤ Int.fract c / hG.α + ℓ / hG.α + η)).card : ℝ) ≤
        η * (hG.α * F.p n) := by
  have ha := alpha_pos hG
  set c' := Int.fract c
  set δ := hG.α * η
  have hδ : 0 < δ := by positivity
  set K : Set 𝕋 := ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ)
  set J : Set 𝕋 := ((↑) : ℝ → 𝕋) '' Ioo (c - δ) (c + ℓ + δ)
  have hK : IsClosed K := (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed
  have hJ : IsOpen J := QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)) _ isOpen_Ioo
  have hKJ : Disjoint K Jᶜ := by
    rw [Set.disjoint_compl_right_iff_subset]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed hK hJ.isClosed_compl hKJ
  set g : C(Amb, ℝ) := f.comp ⟨χ, χ.continuous⟩
  have hw := hG.Cr.weak i g
  have hint : ∫ x in hG.Cr.D i, g x ∂(hG.L.μ : Measure Amb) = 0 := by
    rw [setIntegral_congr_set (hG.aeD i)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    show f (χ x) = 0
    exact hf0 (hwin ⟨x, hx, rfl⟩)
  rw [hint] at hw
  have ev := hw.eventually (gt_mem_nhds (show (0 : ℝ) < η * hG.α by positivity))
  filter_upwards [ev, hreal] with n hn hrn
  letI := F.fact n
  have hp := p_pos' (F := F) n
  rw [gridAvg, inv_mul_lt_iff₀ hp] at hn
  have e : (F.p n : ℝ) * (η * hG.α) = η * (hG.α * F.p n) := by ring
  rw [e] at hn
  refine le_trans ?_ hn.le
  rw [card_eq_sum_ones, Nat.cast_sum]
  calc ∑ a ∈ (F.X i n).filter _, ((1 : ℕ) : ℝ) ≤ ∑ a ∈ (F.X i n).filter (fun a => ¬ ∃ j : ℤ,
        Int.fract c / hG.α - η ≤ (ph k n a + j) / hG.α ∧
        (ph k n a + j) / hG.α ≤ Int.fract c / hG.α + ℓ / hG.α + η), g (hG.L.φ n a) := by
        refine sum_le_sum fun a ha' => ?_
        rw [mem_filter] at ha'
        have : χ (hG.L.φ n a) ∈ Jᶜ := by
          rintro ⟨s, hs, hs'⟩
          apply ha'.2
          rw [hrn a, ZMod.toAddCircle_apply] at hs'
          have h0 : (((s - ((k n * a).val : ℝ) / F.p n) : ℝ) : 𝕋) = 0 := by
            rw [AddCircle.coe_sub, hs', sub_self]
          obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h0
          have hz' : (z : ℝ) = s - ((k n * a).val : ℝ) / F.p n := by simpa using hz
          have hc' : c' = c - ⌊c⌋ := rfl
          have hδdef : δ = hG.α * η := rfl
          refine ⟨z - ⌊c⌋, ?_, ?_⟩
          · rw [le_div_iff₀ ha, ph]
            have e : (c' / hG.α - η) * hG.α = c' - hG.α * η := by field_simp
            rw [e]; push_cast; linarith [hs.1]
          · rw [div_le_iff₀ ha, ph]
            have e : (c' / hG.α + ℓ / hG.α + η) * hG.α = c' + ℓ + hG.α * η := by field_simp
            rw [e]; push_cast; linarith [hs.2]
        have := hf1 this
        simp only [g, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [this]; simp
    _ ≤ ∑ a ∈ F.X i n, g (hG.L.φ n a) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => (hf01 _).1

/-- A core window of length `2α` gives full mass on an arc of length `2` (paper units). -/
theorem window_mass (χ : ContinuousAddMonoidHom Amb 𝕋) (k : (n : ℕ) → ZMod (F.p n))
    (hk : ∀ᶠ n in Uf, k n ≠ 0)
    (hreal : ∀ᶠ n in Uf, ∀ x : ZMod (F.p n),
      χ (hG.L.φ n x) = (letI := F.fact n; ZMod.toAddCircle (k n * x)))
    (hL4 : 4 < 1 / hG.α) (i : Fin 3) (hi : i ≠ 2)
    (hwin : InWindow (χ '' hG.Cr.core i) (2 * hG.α)) :
    ∃ c, Φ hG k (F.X i) (c + 2) - Φ hG k (F.X i) c = 1 := by
  have ha := alpha_pos hG
  obtain ⟨c, hc⟩ := hwin
  have hsize : Tendsto (fun n => ((F.X i n).card : ℝ) / F.p n) Uf (𝓝 (1 * hG.α)) := by
    rw [one_mul]
    fin_cases i
    · exact hG.sizeA
    · exact hG.sizeB
    · exact absurd rfl hi
  refine mass_arc hG k (F.X i) 1 (Φ_per hG k _ 1 hsize) (Φ_lip hG k _ hk) 2 (by norm_num)
    (by linarith) (fun _ => Int.fract c / hG.α)
    (fun _ => ⟨div_nonneg (Int.fract_nonneg c) ha.le, div_le_div_of_nonneg_right
      (Int.fract_lt_one c).le ha.le⟩) ?_
  intro η hη
  have := window_bad hG χ k hreal i c (2 * hG.α) (by positivity) hc η hη
  rwa [mul_div_cancel_right₀ _ ha.ne'] at this

end BridgePlan.Above
