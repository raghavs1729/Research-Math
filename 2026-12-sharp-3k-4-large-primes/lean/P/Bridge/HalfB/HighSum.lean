import P.Bridge.HalfB.Seam7
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Block `HalfB`: high sums force low holes; SEAM (1)

SEAM l.15–16 (also HIGHINTERVAL l.11, TAILPRICE l.18, CONTAINED l.24, HALFTURN l.53, NOSHORT): a sum
`s = v + w` of high deficits `v ∈ H_Y`, `w ∈ H_Z` (`Y, Z = j3 i, k3 i`) is never `m_X`, and for `s > m_X`
the position `s − m_X` is a hole of `X` (the three points `L_Y − v`, `L_Z − w`, `s − m_X` sum to `p + q`).
With all such sums at most `n` and `m_X ≥ 0`:
`h_Y + h_Z − 1 ≤ |H_Y + H_Z| ≤ m_X + P_X` (SEAM (1)). Finite; uses only avoidance.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} (K : Config p)

theorem mem_H {n : ℤ} {i : Fin 3} {v : ℤ} : v ∈ K.H n i ↔ v ∈ K.dfc i ∧ v ≤ n := by
  simp only [H, mem_filter]

theorem m_eq (i : Fin 3) : K.m i = K.L (j3 i) + K.L (k3 i) - p - K.q := by
  simp [m, D]

/-- A high sum minus `m_X` is not a point of `X`. -/
theorem highsum_hole {n : ℤ} (i : Fin 3) {v w s : ℤ} (hv : v ∈ K.H n (j3 i))
    (hw : w ∈ K.H n (k3 i)) (hs : s ∈ K.S i) : s ≠ v + w - K.m i := by
  rintro rfl
  have hy := (K.mem_dfc.1 (K.mem_H.1 hv).1).1
  have hz := (K.mem_dfc.1 (K.mem_H.1 hw).1).1
  apply K.avoid_cyc i hs hy hz
  have := K.m_eq i
  exact ⟨1, by linarith⟩

/-- **SEAM (1)**. -/
theorem seam1 {n : ℤ} (i : Fin 3) (hm : 0 ≤ K.m i)
    (hsum : ∀ v ∈ K.H n (j3 i), ∀ w ∈ K.H n (k3 i), v + w ≤ n)
    (hY : (K.H n (j3 i)).Nonempty) (hZ : (K.H n (k3 i)).Nonempty) :
    K.h n (j3 i) + K.h n (k3 i) - 1 ≤ ((K.H n (j3 i) + K.H n (k3 i)).card : ℤ) ∧
    ((K.H n (j3 i) + K.H n (k3 i)).card : ℤ) ≤ K.m i + K.P n i := by
  classical
  constructor
  · have := _root_.cauchy_davenport_add_of_linearOrder_isCancelAdd hY hZ
    unfold h
    have h1 : 1 ≤ (K.H n (j3 i)).card := hY.card_pos
    omega
  · set F := K.H n (j3 i) + K.H n (k3 i)
    have hnn : ∀ s ∈ F, 0 ≤ s := by
      intro s hs
      obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.1 hs
      have := (K.mem_dfc.1 (K.mem_H.1 hv).1).2.1
      have := (K.mem_dfc.1 (K.mem_H.1 hw).1).2.1
      omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun s => s < K.m i)
    have hlow : (F.filter (fun s => s < K.m i)).card ≤ (Icc 0 (K.m i - 1)).card := by
      apply card_le_card
      intro s hs
      simp only [mem_filter] at hs
      simp only [mem_Icc]
      have := hnn s hs.1
      omega
    have hhigh : (F.filter (fun s => ¬ s < K.m i)).card ≤ ((Icc 0 (n - K.m i)) \ K.S i).card := by
      apply card_le_card_of_injOn (fun s => s - K.m i)
      · intro s hs
        simp only [coe_filter, Set.mem_setOf_eq, not_lt] at hs
        obtain ⟨hs, hge⟩ := hs
        obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.1 hs
        have hle := hsum v hv w hw
        simp only [coe_sdiff, Set.mem_diff, mem_coe, mem_Icc]
        exact ⟨⟨by omega, by omega⟩, fun hm' => K.highsum_hole i hv hw hm' rfl⟩
      · intro a _ b _ e; simpa using e
    rw [Int.card_Icc] at hlow
    have e : ((K.m i - 1 + 1 - 0).toNat : ℤ) = K.m i := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have hlow' : ((F.filter (fun s => s < K.m i)).card : ℤ) ≤ K.m i := by
      have := (Int.ofNat_le.2 hlow)
      rw [e] at this; exact this
    unfold P
    omega

end BridgePlan.HalfB.Config
