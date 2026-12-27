import P.Bridge.Finite.LPQ6

/-!
# WRAP core (unequal diameters), data and counting

`WD m l a b E A B`: integer sets `A ⊆ [0, l]`, `B ⊆ [0, m]` with `0, l ∈ A`, `0, m ∈ B`, `l < m`,
`|A + B| ≤ a + b + E`, `a ≥ E + 2`, `m ≥ b + E + 1`, the residues `P = A mod m`, `Q = B mod m`
generating `ℤ/m`, and no height on the reductions modulo any divisor of `m`. This is the common
situation of w4.tex `thm:wrap` (`E = r + 1`), `thm:split` with `l < m` (`E = r + 1`) and `thm:minimum`
with `d = 0` (`E = r + e`). Every class of `P` has the two representatives `x, x + m` in `T = A + B`, so
`|D| + β ≤ b + E` with `β` the excess outside `P` (`WD.count`); hence `|D| ≤ |P| + |Q| − 1`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The data of the WRAP core. -/
structure WD (m l a b E : ℤ) (A B : Finset ℤ) : Prop where
  hl0 : 0 < l
  hlm : l < m
  hA : InIcc A l
  hB : InIcc B m
  h0A : (0 : ℤ) ∈ A
  hlA : l ∈ A
  h0B : (0 : ℤ) ∈ B
  hmB : m ∈ B
  hcA : (A.card : ℤ) = a
  hcB : (B.card : ℤ) = b
  ha4 : 4 ≤ a
  hb4 : 4 ≤ b
  hT : ((A + B).card : ℤ) ≤ a + b + E
  haE : E + 2 ≤ a
  hmE : b + E + 1 ≤ m
  hgen : (insert m (resid A m ∪ resid B m)).gcd id = 1
  hnh : ∀ k : ℕ, (k : ℤ) ∣ m → ¬ HasHeightMod A B k

namespace WD

variable {m l a b E : ℤ} {A B : Finset ℤ} (h : WD m l a b E A B)
include h

theorem mpos : 0 < m := by have := h.hl0; have := h.hlm; omega

theorem A_emod {x : ℤ} (hx : x ∈ A) : x % m = x := by
  have := h.hA x hx; have := h.hlm
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem cardP : ((resid A m).card : ℤ) = a := by
  rw [← h.hcA]; unfold resid
  rw [card_image_of_injOn]
  intro x hx y hy e
  simp only at e
  rwa [h.A_emod hx, h.A_emod hy] at e

theorem resid_B : resid B m = (B.erase m).image (· % m) := by
  ext s; simp only [mem_resid, mem_image, mem_erase]
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hym : y = m
    · exact ⟨0, ⟨by have := h.mpos; omega, h.h0B⟩, by rw [hym]; simp⟩
    · exact ⟨y, ⟨hym, hy⟩, rfl⟩
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩

theorem cardQ : ((resid B m).card : ℤ) = b - 1 := by
  rw [h.resid_B, card_image_of_injOn, card_erase_of_mem h.hmB]
  · have := h.hcB
    have : 1 ≤ B.card := card_pos.2 ⟨0, h.h0B⟩
    push_cast [Nat.cast_sub this]; omega
  · intro x hx y hy e
    simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hx hy
    have bx := h.hB x hx.1; have by' := h.hB y hy.1
    simp only at e
    rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e

theorem P_bd : ∀ x ∈ resid A m, 0 ≤ x ∧ x < m := fun x hx => resid_bd h.mpos hx
theorem Q_bd : ∀ x ∈ resid B m, 0 ≤ x ∧ x < m := fun x hx => resid_bd h.mpos hx

theorem zeroP : (0 : ℤ) ∈ resid A m := mem_resid.2 ⟨0, h.h0A, by simp⟩
theorem zeroQ : (0 : ℤ) ∈ resid B m := mem_resid.2 ⟨0, h.h0B, by simp⟩

/-- The basic count: `|D| + |P| + β ≤ |T|`. -/
theorem count : ((resid (A + B) m).card : ℤ) + betaR (A + B) m (resid A m) ≤ b + E := by
  have hsub : resid A m ⊆ resid (A + B) m := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
    exact mem_resid.2 ⟨x + 0, add_mem_add hx h.h0B, by simp⟩
  have h2 : ∀ s ∈ resid A m, 2 ≤ (fib (A + B) m s).card := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
    have hsub2 : ({x, x + m} : Finset ℤ) ⊆ fib (A + B) m (x % m) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      unfold fib; rw [mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨by simpa using add_mem_add hx h.h0B, rfl⟩
      · exact ⟨add_mem_add hx h.hmB, by simp⟩
    have := card_le_card hsub2
    rwa [card_pair (by have := h.mpos; omega)] at this
  have := card_ge_fibers (A + B) m (resid A m) ∅ hsub h2 (empty_subset _) (by simp)
  simp only [card_empty, Nat.cast_zero, add_zero] at this
  have := h.cardP; have := h.hT
  omega

theorem D_le : ((resid (A + B) m).card : ℤ) ≤ (resid A m).card + (resid B m).card - 1 := by
  have := h.count; have := betaR_nonneg' (A + B) m (resid A m)
  have := h.cardP; have := h.cardQ; have := h.haE
  omega

theorem D_lt : ((resid (A + B) m).card : ℤ) ≤ m - 1 := by
  have := h.count; have := betaR_nonneg' (A + B) m (resid A m); have := h.hmE
  omega

/-- No residue height modulo a divisor. -/
theorem noRes {k : ℤ} (hk : 0 < k) (hkm : k ∣ m) : ¬ ResHeight k (resid A k) (resid B k) := by
  intro hR
  obtain ⟨k', hk'm, hH⟩ := res_goal (n := m) hk hkm hR
  exact h.hnh k' hk'm hH

/-- Sums with a singleton class: a height unless both images are points. -/
theorem quot_single {K : ℤ} (hK2 : 2 ≤ K) (hKm : K ∣ m) (hU1 : ∀ x ∈ resid A K, x = 0) : False := by
  have hK : 0 < K := by omega
  by_cases hV : ∃ y ∈ resid B K, ∃ y' ∈ resid B K, y ≠ y'
  · exact h.noRes hK hKm (single_res hU1 (fun y hy => resid_bd hK hy) hV)
  · push Not at hV
    have h0V : (0 : ℤ) ∈ resid B K := mem_resid.2 ⟨0, h.h0B, by simp⟩
    apply gen_sub h.hgen hK2 hKm
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨a', ha', rfl⟩ := mem_resid.1 hx
      rw [Int.emod_emod_of_dvd a' hKm]
      exact hU1 _ (mem_resid.2 ⟨a', ha', rfl⟩)
    · obtain ⟨b', hb', rfl⟩ := mem_resid.1 hx
      rw [Int.emod_emod_of_dvd b' hKm]
      exact hV _ (mem_resid.2 ⟨b', hb', rfl⟩) 0 h0V

end WD

end BridgePlan.Finite
