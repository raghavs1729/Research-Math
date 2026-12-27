import P.Bridge.Finite.LCount
import P.Bridge.Finite.Cosets

/-!
# Residue tools: fibre bounds, a full sumset from a large image, endpoints, shifted heights
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- Each class modulo `N` has at most `hk` points in `[0, N·hk)`. -/
theorem card_le_hk_mul (P : Finset ℤ) (N hk l : ℤ) (hN : 0 < N) (hk0 : 0 < hk) (hl : l = N * hk)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x < l) : (P.card : ℤ) ≤ hk * (resid P N).card := by
  have := card_le_mul_card_image (f := fun x => x % N) P hk.toNat (fun c hc => by
    have hsub : P.filter (fun x => x % N = c) ⊆
        (range hk.toNat).image (fun j : ℕ => c + (j : ℤ) * N) := by
      intro x hx
      obtain ⟨hxP, hxc⟩ := mem_filter.1 hx
      have hx' := hP x hxP
      refine mem_image.2 ⟨(x / N).toNat, mem_range.2 ?_, ?_⟩
      · have h1 : x / N < hk := by
          rw [Int.ediv_lt_iff_lt_mul hN]; rw [hl] at hx'; linarith
        have h2 : 0 ≤ x / N := Int.ediv_nonneg hx'.1 hN.le
        omega
      · rw [Int.toNat_of_nonneg (Int.ediv_nonneg hx'.1 hN.le), ← hxc]
        have := Int.emod_add_ediv_mul x N
        linarith
    exact le_trans (card_le_card hsub) (le_trans card_image_le (by simp)))
  have e : ((hk.toNat : ℕ) : ℤ) = hk := Int.toNat_of_nonneg hk0.le
  have : (P.card : ℤ) ≤ (hk.toNat : ℤ) * ((P.image (fun x => x % N)).card : ℤ) := by
    exact_mod_cast this
  rw [e] at this
  exact this

/-- If the image of `P` modulo `N` has more than `N / 2` elements and the reduced sumset modulo
`l` (`N ∣ l`) is closed under `+ N`, it is everything. -/
theorem full_of_large (P : Finset ℤ) (N l : ℤ) (hN : 0 < N) (hl : 0 < l) (hNl : N ∣ l)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x < l) (h2 : N < 2 * ((resid P N).card : ℤ))
    (hcl : ∀ z ∈ resid (P + P) l, (z + N) % l ∈ resid (P + P) l) :
    ∀ t, 0 ≤ t → t < l → t ∈ resid (P + P) l := by
  intro t ht0 ht1
  set P'' := resid P N
  have hP''b : ∀ x ∈ P'', 0 ≤ x ∧ x < N := fun x hx => resid_bd hN hx
  set R := P''.image (fun x => (t - x) % N)
  have hRc : R.card = P''.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have hx' := hP''b x hx; have hy' := hP''b y hy
    simp only at e
    have : N ∣ (t - y) - (t - x) := Int.ModEq.dvd e
    rw [show t - y - (t - x) = x - y by ring] at this
    exact eq_of_dvd_of_bounds hy'.1 hy'.2 hx'.1 hx'.2 (by
      rw [show x - y = -(y - x) by ring, dvd_neg] at this; exact this) |>.symm
  have hne : (R ∩ P'').Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have hsub : R ∪ P'' ⊆ Ico 0 N := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨y, -, rfl⟩ := mem_image.1 hx
        exact mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hN⟩
      · exact mem_Ico.2 (hP''b x hx)
    have := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 hc), hRc, Int.card_Ico] at this
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hwR, hwP⟩ := mem_inter.1 hw
  obtain ⟨x0, hx0, hwx⟩ := mem_image.1 hwR
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hx0
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hwP
  -- `x + y ≡ t (mod N)`
  have hxyt : N ∣ t - (x + y) := by
    have h1 : N ∣ (t - x % N) - (t - x % N) % N := dvd_sub_emod N _
    rw [hwx] at h1
    have h2 := dvd_sub_emod N x
    have h3 := dvd_sub_emod N y
    have e : t - (x + y) = (t - x % N - y % N) - (x - x % N) - (y - y % N) := by ring
    rw [e]; exact dvd_sub (dvd_sub h1 h2) h3
  set d0 := (x + y) % l
  have hd0 : d0 ∈ resid (P + P) l := mem_resid.2 ⟨x + y, add_mem_add hx hy, rfl⟩
  have hd0b : 0 ≤ d0 ∧ d0 < l := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hl⟩
  have hNd : N ∣ (t - d0) % l := by
    have h1 : N ∣ t - d0 := by
      have := dvd_sub_emod l (x + y)
      have e : t - d0 = (t - (x + y)) + ((x + y) - (x + y) % l) := by ring
      rw [e]; exact dvd_add hxyt (dvd_trans hNl this)
    have h2 := dvd_sub_emod l (t - d0)
    have e : (t - d0) % l = (t - d0) - ((t - d0) - (t - d0) % l) := by ring
    rw [e]; exact dvd_sub h1 (dvd_trans hNl h2)
  obtain ⟨j, hj⟩ := hNd
  have hj0 : 0 ≤ j := by
    have := Int.emod_nonneg (t - d0) (show l ≠ 0 by omega)
    by_contra hc; push Not at hc; nlinarith
  have := closed_iter (L := resid (P + P) l) (m := l) (d := N)
    (fun v hv => resid_bd hl hv) hcl j.toNat d0 hd0
  rw [Int.toNat_of_nonneg hj0] at this
  have e : (d0 + j * N) % l = t := by
    rw [show d0 + j * N = d0 + (t - d0) % l by rw [hj]; ring, Int.add_emod_emod,
      show d0 + (t - d0) = t by ring, Int.emod_eq_of_lt ht0 ht1]
  rwa [e] at this

/-- Residues of a set containing both endpoints `0, n`. -/
theorem card_resid_erase (X : Finset ℤ) (n : ℤ) (hn : 0 < n) (h0 : 0 ∈ X) (hnX : n ∈ X)
    (hinj : Set.InjOn (· % n) (X.erase n : Set ℤ)) : ((resid X n).card : ℤ) = X.card - 1 := by
  have e : resid X n = (X.erase n).image (· % n) := by
    ext s; simp only [resid, mem_image, mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxn : x = n
      · exact ⟨0, ⟨by omega, h0⟩, by rw [hxn, Int.emod_self, Int.zero_emod]⟩
      · exact ⟨x, ⟨hxn, hx⟩, rfl⟩
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [e, card_image_of_injOn hinj, card_erase_of_mem hnX]
  have : 1 ≤ X.card := card_pos.2 ⟨n, hnX⟩
  omega

/-- Heights on `(A, B − 1)` give heights on `(A, B)`. -/
theorem hasHeightMod_shift {A B : Finset ℤ} {k : ℕ} (h : HasHeightMod A (B.image (· - 1)) k) :
    HasHeightMod A B k := by
  obtain ⟨f, g, hfg, hnc⟩ := h
  refine ⟨f, fun z => g (z - 1), ?_, ?_⟩
  · intro x hx x' hx' y hy y' hy' e
    have := hfg x hx x' hx' (y - 1) (mem_image_of_mem _ hy) (y' - 1) (mem_image_of_mem _ hy') (by
      push_cast at e ⊢; linear_combination e)
    push_cast at this; exact this
  · rcases hnc with hnc | ⟨y, hy, y', hy', hne⟩
    · exact Or.inl hnc
    · obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hy
      obtain ⟨y1, hy1, rfl⟩ := mem_image.1 hy'
      exact Or.inr ⟨y0, hy0, y1, hy1, by push_cast at hne ⊢; exact hne⟩

end BridgePlan.Finite
