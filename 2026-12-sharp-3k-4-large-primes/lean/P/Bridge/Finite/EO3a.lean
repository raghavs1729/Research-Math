import P.Bridge.Finite.EO2c

/-!
# Prop E0 (b), odd case, two missing residues: one end, the coprime step (w4b l.855–861)

`pos_height`: positions along a progression of a unit difference `d` give a height on subsets
`X, Y ⊆ Λ` when the indices are `< k` and `2k ≤ n + 1`. With `|2Λ| = m − 2` and `q ≠ q'` missing:
`q − Λ`, `q' − Λ ⊆ Λᶜ` share `a − 1` residues, so `Λ` has at most one `δ`-end (`δ = q' − q`), and
at least one (else `2Λ` is a union of classes modulo `gcd(δ, m)` and misses a whole class,
`m/gcd ≥ 3` residues). If `gcd(δ, m) = 1`, positions give a height on `(P, Q)`, against
`lemmaNoHeight` (`EO.coprime_false`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Positions give a height on subsets of a progression. -/
theorem pos_height {X Y Λ : Finset ℤ} {n d d' s k : ℤ} (hn : 0 < n) (hd' : d * d' ≡ 1 [ZMOD n])
    (hΛb : ∀ x ∈ Λ, 0 ≤ x ∧ x < n) (hidx : ∀ x ∈ Λ, ((s - x) * d') % n < k)
    (hk : 2 * k ≤ n + 1) (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hX2 : ∃ x ∈ X, ∃ x' ∈ X, x ≠ x') :
    ResHeight n X Y := by
  set i : ℤ → ℤ := fun x => ((s - x) * d') % n with hi
  have hib : ∀ x, 0 ≤ i x := fun x => Int.emod_nonneg _ hn.ne'
  refine ⟨fun x => ((i x : ℤ) : ℚ), fun y => ((i y : ℤ) : ℚ), ?_, ?_⟩
  · intro x hx x' hx' y hy y' hy' e
    have hc : i x + i y ≡ i x' + i y' [ZMOD n] := by
      have e' : x + y ≡ x' + y' [ZMOD n] := e
      calc i x + i y ≡ (s - x) * d' + (s - y) * d' [ZMOD n] :=
            (Int.mod_modEq _ n).add (Int.mod_modEq _ n)
        _ = (2 * s - (x + y)) * d' := by ring
        _ ≡ (2 * s - (x' + y')) * d' [ZMOD n] := (e'.sub_left (2 * s)).mul_right d'
        _ = (s - x') * d' + (s - y') * d' := by ring
        _ ≡ i x' + i y' [ZMOD n] := ((Int.mod_modEq _ n).add (Int.mod_modEq _ n)).symm
    have h1 : i x < k := hidx x (hX hx)
    have h2 : i y < k := hidx y (hY hy)
    have h3 : i x' < k := hidx x' (hX hx')
    have h4 : i y' < k := hidx y' (hY hy')
    have h5 := hib x; have h6 := hib y; have h7 := hib x'; have h8 := hib y'
    have hc' : (i x + i y) % n = (i x' + i y') % n := hc
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hc'
    simp only
    exact_mod_cast hc'
  · obtain ⟨x, hx, x', hx', hne⟩ := hX2
    refine Or.inl ⟨x, hx, x', hx', fun e => hne ?_⟩
    have e' : i x = i x' := by simp only at e; exact_mod_cast e
    have : (s - x) * d' ≡ (s - x') * d' [ZMOD n] := e'
    have := this.mul_right d
    have h1 : (s - x) * d' * d ≡ s - x [ZMOD n] := by
      calc (s - x) * d' * d = (s - x) * (d * d') := by ring
        _ ≡ (s - x) * 1 [ZMOD n] := hd'.mul_left _
        _ = s - x := by ring
    have h2 : (s - x') * d' * d ≡ s - x' [ZMOD n] := by
      calc (s - x') * d' * d = (s - x') * (d * d') := by ring
        _ ≡ (s - x') * 1 [ZMOD n] := hd'.mul_left _
        _ = s - x' := by ring
    have h3 : s - x ≡ s - x' [ZMOD n] := (h1.symm.trans this).trans h2
    have h4 := h3.sub_left s
    simp only [sub_sub_cancel] at h4
    have h5 : x % n = x' % n := h4
    have hxb := hΛb x (hX hx); have hx'b := hΛb x' (hX hx')
    rwa [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt hx'b.1 hx'b.2] at h5

namespace EO

variable {m a b : ℤ} {A B : Finset ℤ} (h : EO m a b A B)
include h

/-- A missing residue reflects `Λ` into its complement. -/
theorem refl_miss {q : ℤ} (hq : q ∉ resid ((A ∪ B) + (A ∪ B)) m) (hqb : 0 ≤ q ∧ q < m)
    {x : ℤ} (hx : x ∈ resid (A ∪ B) m) : (q - x) % m ∉ resid (A ∪ B) m := by
  intro hy
  apply hq
  rw [← h.sumΛ]
  refine mem_resid.2 ⟨x + (q - x) % m, add_mem_add hx hy, ?_⟩
  rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, add_sub_cancel,
    Int.emod_eq_of_lt hqb.1 hqb.2]

/-- The resid sets `P`, `Q` lie in `Λ`. -/
theorem PΛ : resid A m ⊆ resid (A ∪ B) m := image_subset_image subset_union_left

theorem QΛ : resid B m ⊆ resid (A ∪ B) m := image_subset_image subset_union_right

theorem Pcard : ((resid A m).card : ℤ) = a - 1 := by
  rw [resid_erase h.mpos h.hA h.h0A h.hmA, card_erase_of_mem h.hmA]
  have : 1 ≤ A.card := card_pos.2 ⟨0, h.h0A⟩
  have := h.hcA; push_cast; omega

/-- Heights modulo a divisor of `m` are excluded. -/
theorem noRes {n : ℤ} (hn : 0 < n) (hnm : n ∣ m) (hR : ResHeight n (resid A n) (resid B n)) :
    False := by
  have hn' : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.le
  exact lemmaNoHeight m A B n.toNat h.mpos h.h0A h.hmA (by rw [hn']; exact hnm) h.hR
    (hasHeightMod_of_res (k := n.toNat) (by omega) (by rw [hn']; exact hR))

variable (hD2 : ((resid ((A ∪ B) + (A ∪ B)) m).card : ℤ) = 2 * a - 1)
include hD2

/-- Two missing residues. -/
theorem two_missing : ∃ q q', 0 ≤ q ∧ q < m ∧ 0 ≤ q' ∧ q' < m ∧ q ≠ q' ∧
    q ∉ resid ((A ∪ B) + (A ∪ B)) m ∧ q' ∉ resid ((A ∪ B) + (A ∪ B)) m := by
  have hm0 := h.mpos; have hm := h.hm
  set S := resid ((A ∪ B) + (A ∪ B)) m
  have hSb : S ⊆ Ico 0 m := fun z hz => mem_Ico.2 (resid_bd hm0 hz)
  have e1 := card_sdiff_add_card_eq_card hSb
  rw [Int.card_Ico] at e1
  have e2 : (((Ico 0 m \ S).card : ℕ) : ℤ) + ((S.card : ℕ) : ℤ) = (((m - 0).toNat : ℕ) : ℤ) := by
    exact_mod_cast e1
  rw [Int.toNat_of_nonneg (by omega)] at e2
  obtain ⟨q, hq, q', hq', hne⟩ := one_lt_card.1 (show 1 < (Ico 0 m \ S).card by omega)
  obtain ⟨hq1, hq2⟩ := mem_sdiff.1 hq
  obtain ⟨hq'1, hq'2⟩ := mem_sdiff.1 hq'
  exact ⟨q, q', (mem_Ico.1 hq1).1, (mem_Ico.1 hq1).2, (mem_Ico.1 hq'1).1, (mem_Ico.1 hq'1).2, hne,
    hq2, hq'2⟩

/-- At most one end. -/
theorem ends_le {q q' : ℤ} (hqb : 0 ≤ q ∧ q < m) (hq'b : 0 ≤ q' ∧ q' < m)
    (hq : q ∉ resid ((A ∪ B) + (A ∪ B)) m) (hq' : q' ∉ resid ((A ∪ B) + (A ∪ B)) m) :
    (cends (resid (A ∪ B) m) m ((q' - q) % m)).card ≤ 1 := by
  have hm0 := h.mpos; have hm := h.hm
  have hΛc := h.Λcard
  set Λ := resid (A ∪ B) m with hΛ
  have hΛb : ∀ x ∈ Λ, 0 ≤ x ∧ x < m := fun x hx => resid_bd hm0 hx
  have hinj : ∀ c : ℤ, Set.InjOn (fun x => (c - x) % m) (Λ : Set ℤ) := by
    intro c x hx y hy e
    have hx' := hΛb x hx; have hy' := hΛb y hy
    have e' : c - x ≡ c - y [ZMOD m] := e
    have := (e'.sub_left c); simp only [sub_sub_cancel] at this
    have : x % m = y % m := this
    rwa [Int.emod_eq_of_lt hx'.1 hx'.2, Int.emod_eq_of_lt hy'.1 hy'.2] at this
  have hNc : ((Ico 0 m \ Λ).card : ℤ) = a + 1 := by
    have e1 := card_sdiff_add_card_eq_card (show Λ ⊆ Ico 0 m from fun x hx => mem_Ico.2 (hΛb x hx))
    rw [Int.card_Ico] at e1
    have e2 : (((Ico 0 m \ Λ).card : ℕ) : ℤ) + ((Λ.card : ℕ) : ℤ) = (((m - 0).toNat : ℕ) : ℤ) := by
      exact_mod_cast e1
    rw [Int.toNat_of_nonneg (by omega)] at e2
    omega
  set Q1 := Λ.image (fun x => (q - x) % m)
  set Q2 := Λ.image (fun x => (q' - x) % m)
  have hQ1c : (Q1.card : ℤ) = a := by rw [card_image_of_injOn (hinj q)]; exact hΛc
  have hQ2c : (Q2.card : ℤ) = a := by rw [card_image_of_injOn (hinj q')]; exact hΛc
  have hQ1N : Q1 ⊆ Ico 0 m \ Λ := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩,
      h.refl_miss hq hqb hx⟩
  have hQ2N : Q2 ⊆ Ico 0 m \ Λ := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩,
      h.refl_miss hq' hq'b hx⟩
  have hI : a - 1 ≤ ((Q1 ∩ Q2).card : ℤ) := by
    have e1 := card_union_add_card_inter Q1 Q2
    have e2 := card_le_card (union_subset hQ1N hQ2N)
    push_cast at *; omega
  set δ := (q' - q) % m
  have hP : a - 1 ≤ ((Λ.filter (fun x => (x + δ) % m ∈ Λ)).card : ℤ) := by
    have : ((Q1 ∩ Q2).image (fun y => (q - y) % m)) ⊆ Λ.filter (fun x => (x + δ) % m ∈ Λ) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
      obtain ⟨x1, hx1, rfl⟩ := mem_image.1 hy1
      obtain ⟨x2, hx2, e2⟩ := mem_image.1 hy2
      have hx1b := hΛb x1 hx1
      have hback : (q - (q - x1) % m) % m = x1 := by
        have : q - (q - x1) % m ≡ q - (q - x1) [ZMOD m] := (Int.mod_modEq _ m).sub_left q
        rw [show q - (q - x1) = x1 by ring] at this
        rw [this, Int.emod_eq_of_lt hx1b.1 hx1b.2]
      rw [hback]
      refine mem_filter.2 ⟨hx1, ?_⟩
      have hx2b := hΛb x2 hx2
      have : x1 + δ ≡ x2 [ZMOD m] := by
        have e2' : q' - x2 ≡ q - x1 [ZMOD m] := by
          show (q' - x2) % m = (q - x1) % m; exact e2
        calc x1 + δ ≡ x1 + (q' - q) [ZMOD m] := (Int.mod_modEq _ m).add_left x1
          _ = q' - (q - x1) := by ring
          _ ≡ q' - (q' - x2) [ZMOD m] := (e2'.symm).sub_left q'
          _ = x2 := by ring
      rw [show (x1 + δ) % m = x2 from by rw [this, Int.emod_eq_of_lt hx2b.1 hx2b.2]]
      exact hx2
    have hc := card_le_card this
    rw [card_image_of_injOn] at hc
    · push_cast at hc ⊢; omega
    · intro y hy y' hy' e
      have hyb := mem_Ico.1 (mem_sdiff.1 (hQ1N (mem_inter.1 hy).1)).1
      have hy'b := mem_Ico.1 (mem_sdiff.1 (hQ1N (mem_inter.1 hy').1)).1
      have e' : q - y ≡ q - y' [ZMOD m] := e
      have := e'.sub_left q; simp only [sub_sub_cancel] at this
      have : y % m = y' % m := this
      rwa [Int.emod_eq_of_lt hyb.1 hyb.2, Int.emod_eq_of_lt hy'b.1 hy'b.2] at this
  have hsplit := card_filter_add_card_filter_not (s := Λ) (fun x => (x + δ) % m ∈ Λ)
  unfold cends
  have : ((Λ.filter (fun x => (x + δ) % m ∈ Λ)).card : ℤ) +
      (Λ.filter (fun x => ¬ (x + δ) % m ∈ Λ)).card = Λ.card := by exact_mod_cast hsplit
  omega

end EO

end BridgePlan.Finite
