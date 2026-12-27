import P.Bridge.HalfB.Defs
import P.Bridge.HalfB.SeamPath

/-!
# Block `HalfB`: SEAM (7) for a configuration (SEAM l.37–42)

For the pair `(Y, Z) = (j3 i, k3 i)` opposite side `X = i`, window `n ≥ 0`, nonempty interiors
`V_Y, V_Z` with minima `B_Y, B_Z`, and the seam length `k = Qs − B_Y − B_Z`: position `w ∈ [0, k]` is
blue if `B_Z + w ∈ V_Z`, red if `Qs − B_Z − w ∈ V_Y`. Avoidance gives the rule (no red position exceeds
a blue one by an element of `H_X`), `0` is blue, `k` red, and the blanks inject into
`J ∖ (V_Z ∪ (Qs − V_Y))`, of size `d_X`. Hence, by `SeamPath.seam7`, for every `0 ≤ v < k`:
`c_X = 2h_X − 2 − d_X ≤ v + 2 |H_X ∩ (v, ∞)|` (SEAM (7)). Purely finite; uses only avoidance.
-/

open Finset

namespace BridgePlan.HalfB.Config

variable {p : ℕ} (K : Config p)

/-- Avoidance in cyclic order. -/
theorem avoid_cyc (i : Fin 3) {a b c : ℤ} (ha : a ∈ K.S i) (hb : b ∈ K.S (j3 i))
    (hc : c ∈ K.S (k3 i)) : ¬ ((p : ℤ) ∣ a + b + c - K.q) := by
  fin_cases i
  · exact K.avoid a ha b hb c hc
  · have := K.avoid c hc a ha b hb
    simp only [j3, k3] at *
    rwa [show c + a + b - K.q = a + b + c - K.q by ring] at this
  · have := K.avoid b hb c hc a ha
    simp only [j3, k3] at *
    rwa [show b + c + a - K.q = a + b + c - K.q by ring] at this

theorem mem_dfc {i : Fin 3} {v : ℤ} : v ∈ K.dfc i ↔ K.L i - v ∈ K.S i ∧ 0 ≤ v ∧ v ≤ K.L i := by
  simp only [dfc, mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have := K.sub i hs; simp only [mem_Icc] at this
    exact ⟨by simpa using hs, by omega, by omega⟩
  · rintro ⟨h, -, -⟩; exact ⟨_, h, by ring⟩

theorem sumL (i : Fin 3) : K.L i + K.L (j3 i) + K.L (k3 i) = K.Qs + p + K.q := by
  fin_cases i <;> simp [Qs, j3, k3] <;> ring

/-- **SEAM (7)** for a configuration. -/
theorem seam7_config (n : ℤ) (hn : 0 ≤ n) (i : Fin 3) (hVY : (K.V n (j3 i)).Nonempty)
    (hVZ : (K.V n (k3 i)).Nonempty) (v : ℕ)
    (hv : (v : ℤ) < K.Qs - (K.V n (j3 i)).min' hVY - (K.V n (k3 i)).min' hVZ) :
    2 * K.h n i - 2 - K.d n i ≤ v + 2 * (((K.H n i).filter (fun w => (v : ℤ) < w)).card : ℤ) := by
  classical
  set BY := (K.V n (j3 i)).min' hVY with hBY
  set BZ := (K.V n (k3 i)).min' hVZ with hBZ
  set kk := K.Qs - BY - BZ with hkk
  have hBYm : BY ∈ K.V n (j3 i) := min'_mem _ _
  have hBZm : BZ ∈ K.V n (k3 i) := min'_mem _ _
  have memV : ∀ {j : Fin 3} {w : ℤ}, w ∈ K.V n j ↔ w ∈ K.dfc j ∧ n + 1 ≤ w ∧ w ≤ K.Qs - n - 1 := by
    intro j w; simp only [V, J, mem_filter, mem_Icc]
  have hBYJ := (memV.1 hBYm).2; have hBZJ := (memV.1 hBZm).2
  set kN := kk.toNat with hkN
  have hkN' : (kN : ℤ) = kk := Int.toNat_of_nonneg (by omega)
  let blue : Finset ℕ := (range (kN + 1)).filter (fun w => BZ + w ∈ K.V n (k3 i))
  let red : Finset ℕ := (range (kN + 1)).filter (fun w => K.Qs - BZ - w ∈ K.V n (j3 i))
  let H' : Finset ℕ := (K.H n i).image Int.toNat
  have hHnn : ∀ w ∈ K.H n i, 0 ≤ w := by
    intro w hw
    simp only [H, mem_filter] at hw
    exact ((K.mem_dfc).1 hw.1).2.1
  have hinj : Set.InjOn Int.toNat (K.H n i : Set ℤ) := by
    intro a ha b hb e
    have := hHnn a ha; have := hHnn b hb
    omega
  have h0blue : 0 ∈ blue := by simp [blue, hBZm]
  have hkred : kN ∈ red := by
    simp only [red, mem_filter, mem_range, hkN']
    refine ⟨by omega, ?_⟩
    rw [show K.Qs - BZ - kk = BY by omega]; exact hBYm
  have h0H : 0 ∈ H' := by
    simp only [H', mem_image]
    refine ⟨0, ?_, rfl⟩
    simp only [H, mem_filter, mem_dfc]
    refine ⟨⟨by simpa using K.L_mem i, le_rfl, ?_⟩, hn⟩
    have := K.sub i (K.zero_mem i); simp only [mem_Icc] at this; omega
  have hrule : ∀ b ∈ blue, ∀ η ∈ H', b + η ∉ red := by
    intro b hb η hη hr
    simp only [blue, red, mem_filter, mem_range] at hb hr
    simp only [H', mem_image] at hη
    obtain ⟨w, hw, rfl⟩ := hη
    have hw0 := hHnn w hw
    have hwd : w ∈ K.dfc i := (mem_filter.1 hw).1
    have hz := (K.mem_dfc.1 (memV.1 hb.2).1).1
    have hy := (K.mem_dfc.1 (memV.1 hr.2).1).1
    have hx := (K.mem_dfc.1 hwd).1
    apply K.avoid_cyc i hx hy hz
    have hs := K.sumL i
    refine ⟨1, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg hw0]
    linarith
  have hblank : (((Ioo 0 kN).filter (fun w => w ∉ red ∧ w ∉ blue)).card : ℤ) ≤ K.d n i := by
    -- blanks inject into `J ∖ (V_Z ∪ (Qs − V_Y))`
    set T := (K.J n) \ (K.V n (k3 i) ∪ (K.V n (j3 i)).image (fun w => K.Qs - w))
    have hsub : (K.V n (k3 i) ∪ (K.V n (j3 i)).image (fun w => K.Qs - w)) ⊆ K.J n := by
      intro w hw
      rcases mem_union.1 hw with hw | hw
      · exact (mem_filter.1 hw).2
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
        have := (memV.1 hu).2
        simp only [J, mem_Icc]; omega
    have hdisj : Disjoint (K.V n (k3 i)) ((K.V n (j3 i)).image (fun w => K.Qs - w)) := by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hw'
      have hz := (K.mem_dfc.1 (memV.1 hw).1).1
      have hy := (K.mem_dfc.1 (memV.1 hu).1).1
      apply K.avoid_cyc i (by simpa using K.L_mem i) hy hz
      have hs := K.sumL i
      exact ⟨1, by linarith⟩
    have hT : (T.card : ℤ) = K.d n i := by
      have h1 : T.card + ((K.J n) ∩ (K.V n (k3 i) ∪ (K.V n (j3 i)).image (fun w => K.Qs - w))).card =
          (K.J n).card := card_sdiff_add_card_inter _ _
      rw [inter_eq_right.2 hsub, card_union_of_disjoint hdisj,
        card_image_of_injective _ (sub_right_injective)] at h1
      unfold d; omega
    rw [← hT]
    have : ((Ioo 0 kN).filter (fun w => w ∉ red ∧ w ∉ blue)).card ≤ T.card := by
      apply card_le_card_of_injOn (fun w : ℕ => BZ + w)
      · intro w hw
        simp only [coe_filter, Set.mem_setOf_eq, mem_Ioo] at hw
        obtain ⟨⟨hw1, hw2⟩, hwr, hwb⟩ := hw
        simp only [blue, red, mem_filter, mem_range, not_and] at hwr hwb
        have hwk : (w : ℤ) < kk := by omega
        simp only [T, coe_sdiff, Set.mem_diff, mem_coe, mem_union, mem_image, not_or, not_exists,
          not_and, J, mem_Icc]
        refine ⟨⟨by omega, by omega⟩, hwb (by omega), fun u hu he => hwr (by omega) ?_⟩
        rw [show K.Qs - BZ - (w : ℤ) = u by omega]; exact hu
      · intro a _ b _ e; simpa using e
    exact_mod_cast this
  have hvk : v < kN := by omega
  have main := SeamPath.seam7 kN H' blue red h0H h0blue hkred hrule (K.d n i) hblank v hvk
  have hc1 : (H'.card : ℤ) = K.h n i := by
    unfold h; rw [card_image_of_injOn hinj]
  have hc2 : ((H'.filter (v < ·)).card : ℤ) = ((K.H n i).filter (fun w => (v : ℤ) < w)).card := by
    have : H'.filter (v < ·) = ((K.H n i).filter (fun w => (v : ℤ) < w)).image Int.toNat := by
      ext a
      simp only [H', mem_filter, mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hlt⟩
        exact ⟨w, ⟨hw, by have := hHnn w hw; omega⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hlt⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by have := hHnn w hw; omega⟩
    rw [this, card_image_of_injOn (hinj.mono (by intro x hx; exact (mem_filter.1 hx).1))]
  rw [hc1, hc2] at main
  exact main

end BridgePlan.HalfB.Config
