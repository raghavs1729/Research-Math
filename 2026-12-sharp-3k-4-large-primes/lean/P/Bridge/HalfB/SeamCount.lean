import P.Bridge.HalfB.Defs

/-!
# Block `HalfB`: SEAM's counting identities (SEAM l.15–29)

Exact, at a fixed prime, for any window `n` with `0 ≤ m i ≤ n` and `2n + 1 ≤ Qs`: the low window
`[0, n − m i]`, the interior deficits `J = [n+1, Qs−n−1]` and the high deficits `[0, n]` partition
`[0, L i]`, so

* `x_count`: `x_i = h_i + |V_i| + (n − m_i + 1 − P_i)` (SEAM l.18 with `η = 0`);
* `E_identity`: `E_i = 1 + q + h_j + h_k − P_j − P_k − d_i` (SEAM l.19);
* `m_identity`: `m_i = U + h_i − 1 + q − d_j − d_k − P − P_i − e_i` (SEAM (2) with `b = −1 − q`;
  TAILPRICE l.22, CONTAINED l.22 with `−1 − q = −Q`);
* `a_identity`: SEAM (4); `sum_identity`: SEAM (5).

These hold for either sign of `q` (the identities are definitional). No hypothesis beyond the
window conditions; in particular no avoidance is used.
-/

open Finset

namespace BridgePlan.HalfB.Config

variable {p : ℕ} (K : Config p)

/-- `L i − Qs = −m i`. -/
theorem L_sub_Qs (i : Fin 3) : K.L i - K.Qs = - K.m i := by
  fin_cases i <;> simp [Qs, m, D, j3, k3] <;> ring

theorem card_H (n : ℤ) (i : Fin 3) :
    (K.h n i) = ((K.S i).filter (fun s => K.L i - s ≤ n)).card := by
  unfold h H dfc
  rw [Finset.filter_image, Finset.card_image_of_injective _ (sub_right_injective)]

theorem card_V (n : ℤ) (i : Fin 3) :
    ((K.V n i).card : ℤ) = ((K.S i).filter (fun s => K.L i - s ∈ K.J n)).card := by
  unfold V dfc
  rw [Finset.filter_image, Finset.card_image_of_injective _ (sub_right_injective)]

theorem card_low (n : ℤ) (i : Fin 3) (hm : K.m i ≤ n) :
    (((K.S i).filter (fun s => s ≤ n - K.m i)).card : ℤ) = n - K.m i + 1 - K.P n i := by
  have h1 := Finset.card_sdiff_add_card_inter (Finset.Icc 0 (n - K.m i)) (K.S i)
  have h2 : Finset.Icc 0 (n - K.m i) ∩ K.S i = (K.S i).filter (fun s => s ≤ n - K.m i) := by
    ext s
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨⟨-, h⟩, hs⟩; exact ⟨hs, h⟩
    · rintro ⟨hs, h⟩
      have := K.sub i hs
      simp only [Finset.mem_Icc] at this
      exact ⟨⟨this.1, h⟩, hs⟩
  rw [h2, Int.card_Icc] at h1
  unfold P
  have : ((n - K.m i + 1 - 0).toNat : ℤ) = n - K.m i + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  omega

/-- SEAM l.18 (`η = 0`): the three windows partition `[0, L i]`. -/
theorem x_count (n : ℤ) (i : Fin 3) (hm : K.m i ≤ n) (hn : 2 * n + 1 ≤ K.Qs) :
    K.x i = K.h n i + (K.V n i).card + (n - K.m i + 1 - K.P n i) := by
  rw [← card_low K n i hm, card_V, card_H]
  have hLQ := K.L_sub_Qs i
  unfold x
  simp only [Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  push_cast
  apply Finset.sum_congr rfl
  intro s hs
  have := K.sub i hs
  simp only [Finset.mem_Icc] at this
  simp only [J, Finset.mem_Icc]
  split_ifs <;> omega

theorem card_J (n : ℤ) (hn : 2 * n + 1 ≤ K.Qs) : ((K.J n).card : ℤ) = K.Qs - 2 * n - 1 := by
  unfold J; rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring

/-- Window conditions for all three sides. -/
def Window (n : ℤ) : Prop := (∀ i, K.m i ≤ n) ∧ 2 * n + 1 ≤ K.Qs

def e (i : Fin 3) : ℤ := K.x i - K.r - 3
def U (n : ℤ) : ℤ := K.h n 0 + K.h n 1 + K.h n 2
def Ptot (n : ℤ) : ℤ := K.P n 0 + K.P n 1 + K.P n 2

theorem x_counts {n : ℤ} (hw : K.Window n) :
    K.x 0 = K.h n 0 + (K.V n 0).card + (n - K.m 0 + 1 - K.P n 0) ∧
    K.x 1 = K.h n 1 + (K.V n 1).card + (n - K.m 1 + 1 - K.P n 1) ∧
    K.x 2 = K.h n 2 + (K.V n 2).card + (n - K.m 2 + 1 - K.P n 2) :=
  ⟨x_count K n 0 (hw.1 0) hw.2, x_count K n 1 (hw.1 1) hw.2, x_count K n 2 (hw.1 2) hw.2⟩

/-- SEAM l.19. -/
theorem E_identity {n : ℤ} (hw : K.Window n) (i : Fin 3) :
    K.E i = 1 + K.q + K.h n (j3 i) + K.h n (k3 i) - K.P n (j3 i) - K.P n (k3 i) - K.d n i := by
  obtain ⟨h0, h1, h2⟩ := K.x_counts hw
  have hJ := K.card_J n hw.2
  fin_cases i <;>
    simp only [E, r, d, m, D, Qs, j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd] at * <;> linarith

/-- SEAM (2) with `b = −1 − q` and `η = 0`. -/
theorem m_identity {n : ℤ} (hw : K.Window n) (i : Fin 3) :
    K.m i = K.U n + K.h n i - 1 + K.q - K.d n (j3 i) - K.d n (k3 i) - K.Ptot n - K.P n i - K.e i := by
  obtain ⟨h0, h1, h2⟩ := K.x_counts hw
  have hJ := K.card_J n hw.2
  fin_cases i <;>
    simp only [e, U, Ptot, r, d, m, D, Qs, j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd] at * <;> linarith

/-- SEAM's signed quantities. -/
def aa (n : ℤ) (i : Fin 3) : ℤ := K.t n (j3 i) + K.t n (k3 i) + 1 - K.m i
def ss (n : ℤ) (i : Fin 3) : ℤ := K.d n i + K.t n i - 2 * K.h n i + 2
def cc (n : ℤ) (i : Fin 3) : ℤ := 2 * K.h n i - 2 - K.d n i

/-- SEAM (4), with `b = −1 − q`, `η = 0`. -/
theorem a_identity {n : ℤ} (hw : K.Window n) (i : Fin 3) :
    K.aa n i = K.U n - 3 * K.h n i + (-1 - K.q) - 1 + K.e i + K.Ptot n + K.P n i +
      K.ss n (j3 i) + K.ss n (k3 i) := by
  have := K.m_identity hw i
  fin_cases i <;>
    simp only [aa, ss, U, j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd] at * <;> linarith

/-- SEAM (5), with `b = −1 − q`, `η = 0`, `e = Σ e_i`. -/
theorem sum_identity {n : ℤ} (hw : K.Window n) :
    4 * K.Ptot n + (K.e 0 + K.e 1 + K.e 2) + 3 * (-1 - K.q) - 3 =
      (K.aa n 0 + K.aa n 1 + K.aa n 2) - 2 * (K.ss n 0 + K.ss n 1 + K.ss n 2) ∧
    (K.aa n 0 + K.aa n 1 + K.aa n 2) - 2 * (K.ss n 0 + K.ss n 1 + K.ss n 2) =
      2 * (K.cc n 0 + K.cc n 1 + K.cc n 2) + 3 - (K.m 0 + K.m 1 + K.m 2) := by
  have h0 := K.a_identity hw 0
  have h1 := K.a_identity hw 1
  have h2 := K.a_identity hw 2
  simp only [aa, ss, cc, U, Ptot, j3, k3, Fin.isValue, Fin.reduceAdd] at *
  constructor <;> linarith

end BridgePlan.HalfB.Config
