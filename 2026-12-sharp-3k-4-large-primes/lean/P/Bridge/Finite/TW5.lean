import P.Bridge.Finite.TW4

/-!
(Copy of `TC5` in namespace `W`, for the weaker bound `2a − 1 ≤ m`.)

# THRESHOLD's integer consequence: no period, the end (w4.tex `lem:thperiodic`, l.1358–1366)

`TP.h2i1`: `n ≥ 4` forces `h = 2`, `i = 1`, `β = 0`. `TP.big`: then the class `α` with the missing point
gives `α + (U ∖ {0}) = W ∖ U`, `2α` is represented only as `α + α`, and `D` meets the class of `2α`
in a single point: impossible for the `K`-periodic `D`. `TC.aper`: `D` is aperiodic.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite.W

set_option linter.unusedSectionVars false

namespace TP

variable {m a K : ℤ} {A : Finset ℤ} (h : TP m a K A)
include h

theorem h2i1 (hK : KneserRes) (hn4 : 4 ≤ (resid A K).card) :
    m / K = 2 ∧ (m / K) * (resid A K).card - (resid A m).card = 1 ∧
      betaR (A + A) m (resid A m) = 0 := by
  have hc := h.charge hK
  have hW := h.not2n hK; have hW' := h.kneser hK
  have hcnt := h.tc.count; have hD := h.hDcard; have hPc := h.tc.Pcard
  have hβ := betaR_nonneg' (A + A) m (resid A m)
  have hAU := h.AU; have hh2 := h.h2
  set n := ((resid A K).card : ℤ)
  set hh := m / K
  set i := hh * n - (resid A m).card
  have hWe : ((resid (A + A) K).card : ℤ) = 2 * n - 1 := by omega
  rw [hWe] at hD
  have hbud : betaR (A + A) m (resid A m) ≤ hh - 2 * i := by nlinarith
  have hn4' : (4 : ℤ) ≤ n := by simp only [n]; exact_mod_cast hn4
  have hhi : hh - i ≤ 1 := by
    by_contra hc'; push Not at hc'
    have : 2 * (n - 2) ≤ (n - 2) * (hh - i) := by nlinarith
    nlinarith
  have hi0 : 0 ≤ i := by omega
  refine ⟨by omega, by omega, by omega⟩

/-- `n ≥ 4` is impossible. -/
theorem big (hK : KneserRes) (hn4 : 4 ≤ (resid A K).card) : False := by
  classical
  obtain ⟨hh2, hi1, hβ0⟩ := h.h2i1 hK hn4
  have hK0 := h.Kpos; have hm0 := h.mpos
  have hW := h.not2n hK; have hW' := h.kneser hK
  set U := resid A K with hU
  set C := resid (A + A) K \ U with hC
  have hUW : U ⊆ resid (A + A) K := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := mem_resid.1 hx
    exact mem_resid.2 ⟨y + 0, add_mem_add hy h.tc.h0, by rw [add_zero]⟩
  have hCc : (C.card : ℤ) = U.card - 1 := by
    have e1 : C.card + U.card = (resid (A + A) K).card := card_sdiff_add_card_eq_card hUW
    have e2 : (C.card : ℤ) + U.card = (resid (A + A) K).card := by exact_mod_cast e1
    omega
  -- the deficient class
  have hdef : ∀ X ∈ U, (((resid A m).filter (fun x => x % K = X)).card : ℤ) ≤ 2 := fun X hX => by
    have := h.clA X (resid_bd hK0 hX).1 (resid_bd hK0 hX).2; omega
  obtain ⟨α, hαU, hα1⟩ : ∃ α ∈ U, (((resid A m).filter (fun x => x % K = α)).card : ℤ) ≤ 1 := by
    by_contra hno; push Not at hno
    have hsumP : ((resid A m).card : ℤ) =
        ∑ X ∈ U, (((resid A m).filter (fun x => x % K = X)).card : ℤ) := by
      have := card_eq_sum_card_fiberwise (s := resid A m) (t := U) (f := fun x => x % K)
        (fun x hx => by rw [hU, ← h.residAK]; exact mem_resid.2 ⟨x, hx, rfl⟩)
      exact_mod_cast this
    have : ∑ X ∈ U, (2 : ℤ) ≤ ∑ X ∈ U, (((resid A m).filter (fun x => x % K = X)).card : ℤ) :=
      sum_le_sum (fun X hX => by have := hno X hX; omega)
    rw [sum_const, nsmul_eq_mul] at this
    rw [hh2] at hi1; omega
  have hfull : ∀ X ∈ U, X ≠ α → (((resid A m).filter (fun x => x % K = X)).card : ℤ) = 2 := by
    intro X hX hne
    have := def_le2 (Xs := resid A m) hK0 h.hKd hm0 (fun x hx => resid_bd hm0 hx) (c := X) (c' := α)
      (by rw [h.residAK]; exact hX) (by rw [h.residAK]; exact hαU) hne
    rw [h.residAK, hh2, ← hU] at this; rw [hh2] at hi1
    have := hdef X hX; omega
  -- two full classes add into `U`
  have hVV : ∀ X ∈ U, X ≠ α → ∀ Y ∈ U, Y ≠ α → (X + Y) % K ∈ U := by
    intro X hX hXα Y hY hYα
    by_contra hc
    have b1 := betaOne (A := A) (B := A) hm0 hK0 h.hKd (Int.emod_nonneg (X + Y) hK0.ne')
      (Int.emod_lt_of_pos _ hK0) hc hc
    rw [union_self, hβ0, hh2] at b1
    have f1 := fibreT (A := A) (B := A) (n := m) h.hKd hX hY
    rw [hfull X hX hXα, hfull Y hY hYα] at f1
    omega
  -- every class of `C` is `α + y`, `y ∈ U ∖ {0}`
  have hCα : ∀ z ∈ C, ∃ y ∈ U, y ≠ 0 ∧ (α + y) % K = z := by
    intro z hz
    obtain ⟨hzW, hzU⟩ := mem_sdiff.1 hz
    obtain ⟨hp, hs⟩ := h.rp_spec hzW
    obtain ⟨hx, hy⟩ := mem_product.1 hp
    set x := (rp A K z).1; set y := (rp A K z).2
    by_cases hxα : x = α
    · refine ⟨y, hy, fun hy0 => hzU ?_, by rw [← hxα]; exact hs⟩
      rw [← hs, hy0, add_zero, Int.emod_eq_of_lt (resid_bd hK0 hx).1 (resid_bd hK0 hx).2]; exact hx
    · by_cases hyα : y = α
      · refine ⟨x, hx, fun hx0 => hzU ?_, by rw [← hyα, add_comm]; exact hs⟩
        rw [← hs, hx0, zero_add, Int.emod_eq_of_lt (resid_bd hK0 hy).1 (resid_bd hK0 hy).2]; exact hy
      · exact absurd (hs ▸ hVV x hx hxα y hy hyα) hzU
  have h0U := h.h0U
  have hCimg : C ⊆ (U.erase 0).image (fun y => (α + y) % K) := by
    intro z hz
    obtain ⟨y, hy, hy0, e⟩ := hCα z hz
    exact mem_image.2 ⟨y, mem_erase.2 ⟨hy0, hy⟩, e⟩
  have hCe : C = (U.erase 0).image (fun y => (α + y) % K) := by
    apply eq_of_subset_of_card_le hCimg
    have := card_image_le (s := U.erase 0) (f := fun y => (α + y) % K)
    rw [card_erase_of_mem h0U] at this
    have hU1 : 1 ≤ U.card := card_pos.2 ⟨0, h0U⟩
    have : ((((U.erase 0).image (fun y => (α + y) % K)).card : ℕ) : ℤ) ≤ (U.card : ℤ) - 1 := by
      have h' : (((U.erase 0).image (fun y => (α + y) % K)).card : ℤ) ≤ ((U.card - 1 : ℕ) : ℤ) := by
        exact_mod_cast this
      push_cast [Nat.cast_sub hU1] at h'; exact h'
    omega
  -- `α ≠ 0`
  have hα0 : α ≠ 0 := by
    intro hα
    have hCe' : C = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨y, hy, -, e⟩ := hCα z hz
      rw [hα, zero_add, Int.emod_eq_of_lt (resid_bd hK0 hy).1 (resid_bd hK0 hy).2] at e
      exact (mem_sdiff.1 hz).2 (e ▸ hy)
    rw [hCe', card_empty] at hCc; omega
  have h2α : (α + α) % K ∉ U := by
    have : (α + α) % K ∈ C := by rw [hCe]; exact mem_image.2 ⟨α, mem_erase.2 ⟨hα0, hαU⟩, rfl⟩
    exact (mem_sdiff.1 this).2
  -- `2α` is represented only as `α + α`
  have huniq : ∀ X ∈ U, ∀ Y ∈ U, (X + Y) % K = (α + α) % K → X = α ∧ Y = α := by
    intro X hX Y hY e
    by_cases hXα : X = α
    · refine ⟨hXα, ?_⟩
      rw [hXα] at e
      have : Y % K = α % K := Int.ModEq.add_left_cancel' α e
      rwa [Int.emod_eq_of_lt (resid_bd hK0 hY).1 (resid_bd hK0 hY).2,
        Int.emod_eq_of_lt (resid_bd hK0 hαU).1 (resid_bd hK0 hαU).2] at this
    · by_cases hYα : Y = α
      · rw [hYα] at e
        have : X % K = α % K := Int.ModEq.add_right_cancel' α e
        rw [Int.emod_eq_of_lt (resid_bd hK0 hX).1 (resid_bd hK0 hX).2,
          Int.emod_eq_of_lt (resid_bd hK0 hαU).1 (resid_bd hK0 hαU).2] at this
        exact absurd this hXα
      · exact absurd (e ▸ hVV X hX hXα Y hY hYα) h2α
  -- the fibre over `α` is one point
  obtain ⟨p, hp⟩ : ∃ p, (resid A m).filter (fun x => x % K = α) = {p} := by
    have hpos : 0 < ((resid A m).filter (fun x => x % K = α)).card := by
      have hαU' : α ∈ resid A K := hαU
      rw [← h.residAK] at hαU'
      obtain ⟨x, hx, e⟩ := mem_resid.1 hαU'
      exact card_pos.2 ⟨x, mem_filter.2 ⟨hx, e⟩⟩
    exact card_eq_one.1 (by omega)
  have hpP : p ∈ resid A m ∧ p % K = α := by
    have : p ∈ (resid A m).filter (fun x => x % K = α) := by rw [hp]; exact mem_singleton_self _
    exact mem_filter.1 this
  -- `D` over the class of `2α`
  have hcls : (Ico 0 m).filter (fun r => r % K = (α + α) % K) ⊆ {(p + p) % m} := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨h0', h1'⟩ := mem_Ico.1 hr1
    have hrW : r % K ∈ resid (A + A) K := by
      rw [hr2, h.W_eq]; exact mem_resid.2 ⟨α + α, add_mem_add hαU hαU, rfl⟩
    have hrD := h.hfullD r h0' h1' hrW
    rw [← h.tc.sumD] at hrD
    obtain ⟨t, ht, et⟩ := mem_resid.1 hrD
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    have hxU : x % K ∈ U := by rw [hU, ← h.residAK]; exact mem_resid.2 ⟨x, hx, rfl⟩
    have hyU : y % K ∈ U := by rw [hU, ← h.residAK]; exact mem_resid.2 ⟨y, hy, rfl⟩
    have e2 : (x % K + y % K) % K = (α + α) % K := by
      rw [← Int.add_emod, ← hr2, ← et, Int.emod_emod_of_dvd _ h.hKd]
    obtain ⟨hxα, hyα⟩ := huniq _ hxU _ hyU e2
    have hxp : x = p := by
      have : x ∈ (resid A m).filter (fun x => x % K = α) := mem_filter.2 ⟨hx, hxα⟩
      rw [hp] at this; exact mem_singleton.1 this
    have hyp : y = p := by
      have : y ∈ (resid A m).filter (fun x => x % K = α) := mem_filter.2 ⟨hy, hyα⟩
      rw [hp] at this; exact mem_singleton.1 this
    rw [mem_singleton, ← et, hxp, hyp]
  have := card_le_card hcls
  have hcl := card_class (l := m) hK0 h.hpos (by rw [mul_comm]; exact h.nK)
    (Int.emod_nonneg (α + α) hK0.ne') (Int.emod_lt_of_pos (α + α) hK0)
  rw [card_singleton] at this
  rw [hh2] at hcl
  omega

end TP

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

/-- **No period** (`lem:thperiodic`). -/
theorem aper (hK : KneserRes) : Aper m (resid (A + A) m) := by
  by_contra hap
  obtain ⟨K, hp⟩ := h.per hap
  by_cases hn : (resid A K).card ≤ 3
  · exact hp.small hK hn
  · exact hp.big hK (by omega)

end TC

end BridgePlan.Finite.W
