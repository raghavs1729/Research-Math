import P.Bridge.Finite.TW3

/-!
(Copy of `TC4` in namespace `W`, for the weaker bound `2a − 1 ≤ m`.)

# THRESHOLD's integer consequence: no period, `n ≥ 4` (w4.tex `lem:thperiodic`, l.1355–1366)

`TP.charge`: choosing one representation `z = x_z + y_z` for each of the `n − 1` classes of `W ∖ U`,
each `x ∈ U` occurs at most `n` times, so `(n − 1)(h − 1) − n·i ≤ β ≤ h − 2i`. With `n ≥ 4` this forces
`h = 2`, `i = 1`, `β = 0` (`TP.h2i1`); then the deficient class `α` gives `α + (U ∖ {0}) = W ∖ U`, `2α`
has the single representation `α + α`, and `D` meets the class of `2α` in one point, against its
periodicity (`TP.big`). `TC.aper`: `D` is aperiodic.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite.W

set_option linter.unusedSectionVars false

namespace TP

variable {m a K : ℤ} {A : Finset ℤ} (h : TP m a K A)
include h

/-- A chosen representation of a class of `W`. -/
noncomputable def rp (A : Finset ℤ) (K z : ℤ) : ℤ × ℤ := by
  classical
  exact if hz : ∃ p ∈ resid A K ×ˢ resid A K, (p.1 + p.2) % K = z then hz.choose else (0, 0)

theorem rp_spec {z : ℤ} (hz : z ∈ resid (A + A) K) :
    rp A K z ∈ resid A K ×ˢ resid A K ∧ ((rp A K z).1 + (rp A K z).2) % K = z := by
  classical
  have hex : ∃ p ∈ resid A K ×ˢ resid A K, (p.1 + p.2) % K = z := by
    rw [h.W_eq] at hz
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hz
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_add.1 ht
    exact ⟨(X, Y), mem_product.2 ⟨hX, hY⟩, rfl⟩
  unfold rp
  rw [dif_pos hex]
  exact hex.choose_spec

/-- The charge with multiplicities. -/
theorem charge (hK : KneserRes) :
    ((resid A K).card - 1 : ℤ) * (m / K - 1) -
      (resid A K).card * ((m / K) * (resid A K).card - (resid A m).card) ≤
      betaR (A + A) m (resid A m) := by
  classical
  have hK0 := h.Kpos; have hm0 := h.mpos
  have hW := h.not2n hK; have hW' := h.kneser hK
  set U := resid A K with hU
  set hh := m / K with hhh
  set C := resid (A + A) K \ U with hC
  have hUW : U ⊆ resid (A + A) K := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := mem_resid.1 hx
    exact mem_resid.2 ⟨y + 0, add_mem_add hy h.tc.h0, by rw [add_zero]⟩
  have hCc : (C.card : ℤ) = U.card - 1 := by
    have e1 : C.card + U.card = (resid (A + A) K).card := card_sdiff_add_card_eq_card hUW
    have e2 : (C.card : ℤ) + U.card = (resid (A + A) K).card := by exact_mod_cast e1
    omega
  set miss : ℤ → ℤ := fun X => hh - ((resid A m).filter (fun x => x % K = X)).card with hmiss
  have hmiss0 : ∀ X ∈ U, 0 ≤ miss X := fun X hX => by
    have := h.clA X (resid_bd hK0 hX).1 (resid_bd hK0 hX).2; simp only [miss]; omega
  -- the sum of the missing points is `i`
  have hsumP : ((resid A m).card : ℤ) = ∑ X ∈ U, (((resid A m).filter (fun x => x % K = X)).card : ℤ) := by
    have := card_eq_sum_card_fiberwise (s := resid A m) (t := U) (f := fun x => x % K)
      (fun x hx => by rw [hU, ← h.residAK]; exact mem_resid.2 ⟨x, hx, rfl⟩)
    exact_mod_cast this
  have hsummiss : ∑ X ∈ U, miss X = hh * U.card - (resid A m).card := by
    simp only [miss, sum_sub_distrib, sum_const, nsmul_eq_mul]; rw [← hsumP]; ring
  -- representations
  set xz : ℤ → ℤ := fun z => (rp A K z).1
  set yz : ℤ → ℤ := fun z => (rp A K z).2
  have hxz : ∀ z ∈ C, xz z ∈ U := fun z hz =>
    (mem_product.1 (h.rp_spec (mem_sdiff.1 hz).1).1).1
  have hyz : ∀ z ∈ C, yz z ∈ U := fun z hz =>
    (mem_product.1 (h.rp_spec (mem_sdiff.1 hz).1).1).2
  have hsz : ∀ z ∈ C, (xz z + yz z) % K = z := fun z hz => (h.rp_spec (mem_sdiff.1 hz).1).2
  -- the fibre bound summed over `C`
  have hb := beta_ge (A + A) (resid A m) C hm0 hK0 h.hKd
    (fun c hc => resid_bd hK0 (mem_sdiff.1 hc).1)
    (fun c hc s hs e => (mem_sdiff.1 hc).2 (by rw [← e, hU, ← h.residAK]; exact mem_resid.2 ⟨s, hs, rfl⟩))
  have hfib : ∀ z ∈ C, hh - 1 - (miss (xz z) + miss (yz z)) ≤
      (((A + A).filter (fun t => t % K = z)).card : ℤ) - hh := by
    intro z hz
    have := fibreT (A := A) (B := A) (n := m) h.hKd (hxz z hz) (hyz z hz)
    rw [hsz z hz] at this
    simp only [miss]; omega
  have hsum1 := sum_le_sum hfib
  -- multiplicities
  have hmult : ∀ X ∈ U, ((C.filter (fun z => xz z = X)).card : ℤ) +
      (C.filter (fun z => yz z = X)).card ≤ U.card := by
    intro X hX
    have e := card_union_add_card_inter (C.filter (fun z => xz z = X)) (C.filter (fun z => yz z = X))
    have h1 := card_le_card (show C.filter (fun z => xz z = X) ∪ C.filter (fun z => yz z = X) ⊆ C from
      union_subset (filter_subset _ _) (filter_subset _ _))
    have h2 := card_le_card (show C.filter (fun z => xz z = X) ∩ C.filter (fun z => yz z = X) ⊆
        {(X + X) % K} from by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
      obtain ⟨hzC, e1⟩ := mem_filter.1 hz1
      obtain ⟨-, e2⟩ := mem_filter.1 hz2
      rw [mem_singleton, ← hsz z hzC, e1, e2])
    rw [card_singleton] at h2
    push_cast at *; omega
  have hsx : ∑ z ∈ C, miss (xz z) = ∑ X ∈ U, ((C.filter (fun z => xz z = X)).card : ℤ) * miss X := by
    rw [← sum_fiberwise_of_maps_to (s := C) (t := U) (g := xz) hxz]
    apply sum_congr rfl; intro X _
    rw [sum_congr rfl (fun z hz => by rw [(mem_filter.1 hz).2]), sum_const, nsmul_eq_mul]
  have hsy : ∑ z ∈ C, miss (yz z) = ∑ X ∈ U, ((C.filter (fun z => yz z = X)).card : ℤ) * miss X := by
    rw [← sum_fiberwise_of_maps_to (s := C) (t := U) (g := yz) hyz]
    apply sum_congr rfl; intro X _
    rw [sum_congr rfl (fun z hz => by rw [(mem_filter.1 hz).2]), sum_const, nsmul_eq_mul]
  have hmul : ∑ z ∈ C, (miss (xz z) + miss (yz z)) ≤ U.card * (hh * U.card - (resid A m).card) := by
    rw [sum_add_distrib, hsx, hsy, ← sum_add_distrib, ← hsummiss, mul_sum]
    apply sum_le_sum; intro X hX
    have := hmult X hX; have := hmiss0 X hX
    nlinarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hb
  rw [hCc] at hsum1 hb
  nlinarith

end TP

end BridgePlan.Finite.W
