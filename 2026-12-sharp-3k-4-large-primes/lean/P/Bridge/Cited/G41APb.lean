import P.Bridge.Cited.G41Tools

/-!
# Grynkiewicz's Theorem 4.1: progressions (basic facts) and the complement of a critical sum

* `I_compl`: the complement of an interval of `ℤ/N` is an interval; `isAP_compl`;
* `compl_ns_of_crit`: the complement of an aperiodic critical sum, up to one point, is
  near-structured when it generates (Kemperman's theorem).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

theorem I_compl {N : ℕ} [NeZero N] {x : ZMod N} {L : ℕ} (hL : L ≤ N) : (I x L)ᶜ = I (x + (L : ZMod N)) (N - L) := by
  ext w
  rw [mem_compl, mem_I, mem_I]
  constructor
  · intro h
    have hv := ZMod.val_lt (w - x)
    by_cases hlt : (w - x).val < L
    · exact absurd ⟨_, hlt, by simp⟩ h
    · refine ⟨(w - x).val - L, by omega, ?_⟩
      rw [Nat.cast_sub (by omega)]; simp
  · rintro ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
    have : ((L + i : ℕ) : ZMod N) = (j : ℕ) := by push_cast; linear_combination -e
    have := natCast_inj_lt (by omega) (by omega) this
    omega

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem image_compl_bij {N : ℕ} [NeZero N] {φ : G →+ ZMod N} (hφ : Function.Bijective φ) (X : Finset G) :
    Xᶜ.image φ = (X.image φ)ᶜ := by
  ext z; simp only [mem_image, mem_compl]; constructor
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy, e⟩; exact hx (hφ.1 e ▸ hy)
  · intro h; obtain ⟨x, rfl⟩ := hφ.2 z; exact ⟨x, fun hx => h ⟨x, hx, rfl⟩, rfl⟩

theorem card_of_bij {N : ℕ} {φ : G →+ ZMod N} [NeZero N] (hφ : Function.Bijective φ) :
    Fintype.card G = N := by
  rw [Fintype.card_of_bijective hφ, ZMod.card]

theorem isAP_compl {T : Finset G} (h : IsAP T) : IsAP Tᶜ := by
  obtain ⟨N, i, φ, x, hφ, e⟩ := h
  have hn := card_of_bij hφ
  have hT : T.card ≤ N := hn ▸ card_le_univ T
  refine ⟨N, i, φ, x + (T.card : ZMod N), hφ, ?_⟩
  rw [image_compl_bij hφ, e, I_compl hT, card_compl, hn]

theorem isAP_of_image {T : Finset G} {N : ℕ} [NeZero N] {φ : G →+ ZMod N} (hφ : Function.Bijective φ)
    {x : ZMod N} {L : ℕ} (e : T.image φ = I x L) (hL : T.card = L) : IsAP T :=
  ⟨N, inferInstance, φ, x, hφ, by rw [e, hL]⟩

/-- The complement of an aperiodic critical sum, up to one point, is near-structured. -/
theorem compl_ns_of_crit {X Y Z : Finset G} {γ : G} (hT : (X + Y)ᶜ = insert γ Z) (hX2 : 2 ≤ X.card)
    (hY2 : 2 ≤ Y.card) (hcr : (X + Y).card + 1 = X.card + Y.card)
    (hG : (X + Y).card + 2 ≤ Fintype.card G) (hap : Ape (X + Y)) (hgZ : Gen Z) : NS Z := by
  rcases pair_structure hX2 hY2 hcr hG hap with ⟨H, hH0, hHt, ⟨x0, hx0⟩, ⟨y0, hy0⟩⟩ |
    ⟨N, i, φ, x, y, hφ, hIX, hIY⟩
  · have hfull : ∀ t ∈ X + Y, t - (x0 + y0) ∉ H → ∀ h ∈ H, t + h ∈ X + Y := by
      intro t ht htc h hh
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 ht
      by_cases hax : a - x0 ∈ H
      · have hby : b - y0 ∉ H := fun hby => htc (by
          have := H.add_mem hax hby; rwa [show a - x0 + (b - y0) = a + b - (x0 + y0) by abel] at this)
        rw [show a + b + h = a + (b + h) by abel]; exact add_mem_add ha (hy0 b hb hby h hh)
      · rw [show a + b + h = (a + h) + b by abel]; exact add_mem_add (hx0 a ha hax h hh) hb
    by_cases hex : ∃ w ∈ (X + Y)ᶜ, w - (x0 + y0) ∉ H
    · obtain ⟨w, hw, hwc⟩ := hex
      refine ⟨γ, Or.inl ⟨H, hH0, x0 + y0, fun z hz hzc h hh => ?_, w, by rw [← hT]; exact hw, hwc⟩⟩
      rw [← hT] at hz ⊢; rw [mem_compl] at hz ⊢
      intro hzh; apply hz
      have := hfull _ hzh (by
        intro h'; apply hzc; have := H.sub_mem h' hh
        rwa [show z + h - (x0 + y0) - h = z - (x0 + y0) by abel] at this) (-h) (H.neg_mem hh)
      rwa [add_neg_cancel_right] at this
    · push Not at hex
      exact absurd (top_of_gen hgZ (w := x0 + y0) fun z hz =>
        hex z (by rw [hT]; exact mem_insert_of_mem hz)) hHt
  · have himg : (X + Y).image φ = I (x + y) (X.card + Y.card - 1) := by
      rw [image_add φ, hIX, hIY, I_add (by omega) (by omega)]
    have hap' : IsAP (X + Y) := isAP_of_image hφ himg (by omega)
    exact ⟨γ, Or.inr (by rw [← hT]; exact isAP_compl hap')⟩

end BridgePlan.Cited.G41
