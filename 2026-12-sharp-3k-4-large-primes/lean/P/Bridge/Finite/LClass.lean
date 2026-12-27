import P.Bridge.Finite.LQuot

/-!
# Residue classes modulo a divisor `N` of `l`

`resid (resid X l) N = resid X N`; a set of residues modulo `l` closed under `+N` is the preimage of
its residues modulo `N`; each class has `l / N` residues; a set with `|X| = (l/N)·|X mod N|` is a
union of classes.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

theorem resid_resid (X : Finset ℤ) {N l : ℤ} (hNl : N ∣ l) : resid (resid X l) N = resid X N := by
  ext s; simp only [mem_resid]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (Int.emod_emod_of_dvd x hNl).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x % l, ⟨x, hx, rfl⟩, Int.emod_emod_of_dvd x hNl⟩

/-- A set of residues closed under `+N` contains every residue with the same class modulo `N`. -/
theorem closed_preimage {X : Finset ℤ} {N l : ℤ} (hN : 0 < N) (hl : 0 < l) (hNl : N ∣ l)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < l) (hcl : ∀ x ∈ X, (x + N) % l ∈ X) :
    ∀ r, 0 ≤ r → r < l → r % N ∈ resid X N → r ∈ X := by
  intro r hr0 hr1 hr
  obtain ⟨d0, hd0, e⟩ := mem_resid.1 hr
  have hd0b := hX d0 hd0
  have hNd : N ∣ (r - d0) % l := by
    have h1 : N ∣ r - d0 := Int.ModEq.dvd e
    have h2 := dvd_sub_emod l (r - d0)
    have e2 : (r - d0) % l = (r - d0) - ((r - d0) - (r - d0) % l) := by ring
    rw [e2]; exact dvd_sub h1 (dvd_trans hNl h2)
  obtain ⟨j, hj⟩ := hNd
  have hj0 : 0 ≤ j := by
    have := Int.emod_nonneg (r - d0) (show l ≠ 0 by omega)
    by_contra hc; push Not at hc; nlinarith
  have := closed_iter hX hcl j.toNat d0 hd0
  rw [Int.toNat_of_nonneg hj0] at this
  have e3 : (d0 + j * N) % l = r := by
    rw [show d0 + j * N = d0 + (r - d0) % l by rw [hj]; ring, Int.add_emod_emod,
      show d0 + (r - d0) = r by ring, Int.emod_eq_of_lt hr0 hr1]
  rwa [e3] at this

/-- Each class modulo `N` has `hk` residues modulo `l = N·hk`. -/
theorem card_class {N hk l c : ℤ} (hN : 0 < N) (hk0 : 0 < hk) (hl : l = N * hk) (hc0 : 0 ≤ c)
    (hc1 : c < N) : (((Ico 0 l).filter (fun r => r % N = c)).card : ℤ) = hk := by
  have e : (Ico 0 l).filter (fun r => r % N = c) = (range hk.toNat).image (fun j : ℕ => c + j * N) := by
    ext r
    simp only [mem_filter, mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h0, h1⟩, hrc⟩
      refine ⟨(r / N).toNat, ?_, ?_⟩
      · have h2 : r / N < hk := by rw [Int.ediv_lt_iff_lt_mul hN]; rw [hl] at h1; linarith
        have h3 := Int.ediv_nonneg h0 hN.le
        omega
      · rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 hN.le), ← hrc]
        have := Int.emod_add_ediv_mul r N; linarith
    · rintro ⟨j, hj, rfl⟩
      have hj' : (j : ℤ) < hk := by omega
      refine ⟨⟨by positivity, ?_⟩, ?_⟩
      · rw [hl]; nlinarith
      · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hc0 hc1]
  rw [e, card_image_of_injective _ (fun i j e' => by
    simp only [add_right_inj] at e'
    exact_mod_cast mul_right_cancel₀ hN.ne' e')]
  simp; omega

/-- Equality in the fibre bound: a union of classes. -/
theorem full_classes {X : Finset ℤ} {N hk l : ℤ} (hN : 0 < N) (hk0 : 0 < hk) (hl : l = N * hk)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < l) (hc : (X.card : ℤ) = hk * (resid X N).card) :
    ∀ r, 0 ≤ r → r < l → r % N ∈ resid X N → r ∈ X := by
  intro r hr0 hr1 hr
  have hsum : X.card = ∑ c ∈ resid X N, (X.filter (fun x => x % N = c)).card :=
    card_eq_sum_card_fiberwise (f := fun x => x % N) (fun x hx => mem_image_of_mem _ hx)
  have hle : ∀ c ∈ resid X N, (X.filter (fun x => x % N = c)).card ≤ hk.toNat := by
    intro c hc'
    have hcb := resid_bd hN hc'
    have := card_le_card (show X.filter (fun x => x % N = c) ⊆ (Ico 0 l).filter (fun r => r % N = c) from
      fun x hx => mem_filter.2 ⟨mem_Ico.2 (hX x (mem_filter.1 hx).1), (mem_filter.1 hx).2⟩)
    have h2 := card_class hN hk0 hl hcb.1 hcb.2
    omega
  have heq : ∀ c ∈ resid X N, (X.filter (fun x => x % N = c)).card = hk.toNat := by
    have hs2 : ∑ c ∈ resid X N, (X.filter (fun x => x % N = c)).card =
        ∑ c ∈ resid X N, hk.toNat := by
      apply le_antisymm (sum_le_sum hle)
      rw [sum_const, smul_eq_mul, ← hsum]
      have : ((resid X N).card * hk.toNat : ℕ) = (X.card : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hk0.le, hc]; ring
      omega
    exact (sum_eq_sum_iff_of_le hle).1 hs2
  have hcb := resid_bd hN hr
  have hfull : X.filter (fun x => x % N = r % N) = (Ico 0 l).filter (fun r' => r' % N = r % N) := by
    apply eq_of_subset_of_card_le
    · intro x hx; exact mem_filter.2 ⟨mem_Ico.2 (hX x (mem_filter.1 hx).1), (mem_filter.1 hx).2⟩
    · have h1 := heq _ hr; have h2 := card_class hN hk0 hl hcb.1 hcb.2; omega
  have : r ∈ (Ico 0 l).filter (fun r' => r' % N = r % N) := mem_filter.2 ⟨mem_Ico.2 ⟨hr0, hr1⟩, rfl⟩
  rw [← hfull] at this
  exact (mem_filter.1 this).1

end BridgePlan.Finite
