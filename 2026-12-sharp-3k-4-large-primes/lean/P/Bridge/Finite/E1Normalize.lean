import P.Bridge.Finite.E1Step5
import P.Bridge.Finite.E1Step4End

/-!
# Lemma E1: normalization (Step 2) and the normalized conclusion

`E1P`: the data of Steps 1 and 3 before normalization (fixed point `u ∈ {α, β}` of the reflection in
the missing residue `q`, `2u ≡ q`). Swapping `A, B` and the reflection `z ↦ m − z` bring it to `E1N`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Lemma E1 after Steps 1 and 3, before the normalization of Step 2. -/
structure E1P (m α β q u : ℤ) (W : Finset ℤ) : Prop where
  hm : 3 ≤ m
  odd : m % 2 = 1
  sub : InIcc W m
  h0 : (0 : ℤ) ∈ W
  h1 : (1 : ℤ) ∈ W
  hm1 : m - 1 ∈ W
  hmm : m ∈ W
  α1 : 1 ≤ α
  α2 : α ≤ m - 1
  αW : α ∈ W
  β1 : 1 ≤ β
  β2 : β ≤ m - 1
  βW : β ∈ W
  αβ : α ≠ β
  q1 : 1 ≤ q
  q2 : q ≤ m - 1
  hu : u = α ∨ u = β
  fix : m ∣ 2 * u - q
  refl : ∀ s, s % m ≠ u → (inR W m s ↔ ¬ inR W m (q - s))
  hole1 : ∀ s, 1 ≤ s → s ≤ m - 1 → s ∉ W → s ≠ q →
    (s ∈ W.erase α + W.erase β ↔ s + m ∉ W.erase α + W.erase β)
  holeq : q ∉ W.erase α + W.erase β
  holeq' : q + m ∉ W.erase α + W.erase β

namespace E1P

variable {m α β q u : ℤ} {W : Finset ℤ}

theorem swap (h : E1P m α β q u W) : E1P m β α q u W := by
  have e : W.erase β + W.erase α = W.erase α + W.erase β := add_comm _ _
  exact { h with
    α1 := h.β1, α2 := h.β2, αW := h.βW, β1 := h.α1, β2 := h.α2, βW := h.αW,
    αβ := h.αβ.symm, hu := h.hu.symm, hole1 := (by rw [e]; exact h.hole1),
    holeq := (by rw [e]; exact h.holeq), holeq' := (by rw [e]; exact h.holeq') }

theorem toE1N (h : E1P m α β q u W) (hu : u = α) (h2 : 2 * α = q) : E1N m α β W := by
  subst hu
  exact {
    hm := h.hm, odd := h.odd, sub := h.sub, h0 := h.h0, h1 := h.h1, hm1 := h.hm1,
    hmm := h.hmm, x1 := h.α1, x2 := (by have := h.q2; omega), xW := h.αW, y1 := h.β1, y2 := h.β2,
    yW := h.βW, xy := h.αβ,
    refl := (by rw [h2]; exact h.refl), hole1 := (by rw [h2]; exact h.hole1),
    holeq := (by rw [h2]; exact h.holeq), holeq' := (by rw [h2]; exact h.holeq') }

theorem inR_rf (h : E1P m α β q u W) (s : ℤ) : inR (rf m W) m s ↔ inR W m (-s) := by
  have hm : 0 < m := by linarith [h.hm]
  unfold inR
  rw [mem_rf]
  have h0 := Int.emod_nonneg s hm.ne'; have h1 := Int.emod_lt_of_pos s hm
  have hd := dvd_sub_emod m s
  rcases lt_or_eq_of_le h0 with h0 | h0
  · have e : (-s) % m = m - s % m := by
      apply emod_eq_of_dvd (by omega) (by omega)
      have h2 : -s - (m - s % m) = -(s - s % m) - m := by ring
      rw [h2]; exact dvd_sub (dvd_neg.2 hd) (dvd_refl m)
    rw [e]
  · have e : (-s) % m = 0 := by
      apply emod_eq_of_dvd le_rfl hm
      rw [← h0, sub_zero] at hd; rw [sub_zero]; exact dvd_neg.2 hd
    rw [e, ← h0, sub_zero]
    exact ⟨fun _ => h.h0, fun _ => h.hmm⟩

theorem reflect (h : E1P m α β q u W) :
    E1P m (m - α) (m - β) (m - q) (m - u) (rf m W) := by
  have hm := h.hm
  have hT : ∀ z, z ∈ (rf m W).erase (m - α) + (rf m W).erase (m - β) ↔
      2 * m - z ∈ W.erase α + W.erase β := by
    intro z; rw [← rf_erase, ← rf_erase, mem_rf_add]
  refine {
    hm := h.hm, odd := h.odd, sub := ?_, h0 := ?_, h1 := ?_, hm1 := ?_, hmm := ?_,
    α1 := (by linarith [h.α2]), α2 := (by linarith [h.α1]), αW := ?_, β1 := (by linarith [h.β2]),
    β2 := (by linarith [h.β1]), βW := ?_, αβ := (fun e => h.αβ (by linarith)),
    q1 := (by linarith [h.q2]), q2 := (by linarith [h.q1]), hu := ?_, fix := ?_, refl := ?_,
    hole1 := ?_, holeq := ?_, holeq' := ?_ }
  · intro z hz; rw [mem_rf] at hz; have := h.sub _ hz; constructor <;> linarith [this.1, this.2]
  · rw [mem_rf, sub_zero]; exact h.hmm
  · rw [mem_rf]; exact h.hm1
  · rw [mem_rf, show m - (m - 1) = 1 by ring]; exact h.h1
  · rw [mem_rf, sub_self]; exact h.h0
  · rw [mem_rf, show m - (m - α) = α by ring]; exact h.αW
  · rw [mem_rf, show m - (m - β) = β by ring]; exact h.βW
  · rcases h.hu with e | e
    · left; rw [e]
    · right; rw [e]
  · have := dvd_sub (dvd_refl m) h.fix
    rwa [show m - (2 * u - q) = 2 * (m - u) - (m - q) by ring] at this
  · intro s hs
    have hs' : (-s) % m ≠ u := by
      intro e
      apply hs
      have hu1 : 1 ≤ u := by rcases h.hu with e | e <;> rw [e] <;> linarith [h.α1, h.β1]
      have hu2 : u ≤ m - 1 := by rcases h.hu with e | e <;> rw [e] <;> linarith [h.α2, h.β2]
      apply emod_eq_of_dvd (by omega) (by omega)
      have := dvd_sub_emod m (-s)
      rw [e] at this
      rw [show s - (m - u) = -(-s - u) - m by ring]
      exact dvd_sub (dvd_neg.2 this) (dvd_refl m)
    rw [h.inR_rf, h.inR_rf, h.refl (-s) hs']
    unfold inR
    rw [show -(m - q - s) = (q - -s) + (-1) * m by ring, Int.add_mul_emod_self_right]
  · intro s h1 h2 hs hq
    rw [mem_rf] at hs
    have := h.hole1 (m - s) (by omega) (by omega) hs (by omega)
    rw [hT, hT, show 2 * m - s = m - s + m by ring, show 2 * m - (s + m) = m - s by ring]
    tauto
  · rw [hT, show 2 * m - (m - q) = q + m by ring]; exact h.holeq'
  · rw [hT, show 2 * m - (m - q + m) = q by ring]; exact h.holeq

/-- From `E1P` to the conclusion of Lemma E1. -/
theorem fewRuns (h : E1P m α β q u W) : FewRuns (W.erase α) (W.erase β) m := by
  have hm := h.hm
  have hu1 : 1 ≤ u := by rcases h.hu with e | e <;> rw [e] <;> linarith [h.α1, h.β1]
  have hu2 : u ≤ m - 1 := by rcases h.hu with e | e <;> rw [e] <;> linarith [h.α2, h.β2]
  -- `2u = q` or `2u = q + m`
  obtain ⟨k, hk⟩ := h.fix
  have hq1 := h.q1; have hq2 := h.q2
  have hk' : k = 0 ∨ k = 1 := by
    have h1 : 0 < m * (k + 1) := by nlinarith
    have h2 : m * k < m * 2 := by nlinarith
    have : -1 < k := by
      by_contra hc; push Not at hc; nlinarith
    have : k < 2 := lt_of_mul_lt_mul_left h2 (by omega)
    omega
  have key : ∀ {α β q u : ℤ} {W : Finset ℤ}, E1P m α β q u W → u = α → 2 * u = q →
      FewRuns (W.erase α) (W.erase β) m := by
    intro α β q u W h hu h2
    have h' := h.toE1N hu (by rw [← hu]; exact h2)
    have h3 := h'
    by_cases hx : α = 1
    · exact h'.step5 hx
    · exact ⟨1, le_rfl, by omega, .inr (h3.step4 (by have := h.α1; omega))⟩
  have flip : ∀ {A B : Finset ℤ}, FewRuns B A m → FewRuns A B m := by
    rintro A B ⟨d, h1, h2, h3⟩; exact ⟨d, h1, h2, h3.symm⟩
  have back : FewRuns (rf m (W.erase α)) (rf m (W.erase β)) m → FewRuns (W.erase α) (W.erase β) m := by
    rintro ⟨d, h1, h2, h3⟩; exact ⟨d, h1, h2, by rwa [zruns_rf, zruns_rf] at h3⟩
  rcases hk' with rfl | rfl
  · rcases h.hu with e | e
    · exact key h e (by linarith)
    · exact flip (key h.swap e (by linarith))
  · apply back
    rw [rf_erase, rf_erase]
    have hr := h.reflect
    rcases h.hu with e | e
    · exact key hr (by rw [e]) (by linarith)
    · exact flip (key hr.swap (by rw [e]) (by linarith))

end E1P

end BridgePlan.Finite
