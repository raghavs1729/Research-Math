import P.Bridge.Cited.KemProof

/-!
# Vosper's theorem and Kneser's theorem in residue form

* `vosper`: the body of `Finite.VosperHyp` (block finite, `Finite/RigDefs.lean`), proved: in `ℤ/p`,
  `p` prime, a critical pair with `|U|, |V| ≥ 2` and `|U + V| ≤ p − 2` is a pair of progressions with a
  common nonzero difference. From `pair_structure` (no proper nonzero subgroups, sum aperiodic).
* `kneserRes`: the body of `Finite.KneserRes` (`Finite/E3Half.lean`), proved from `kneser_holes`.

The definitions of the finite block are restated verbatim (`VosperBody`, `KneserResBody`), so that
`Cited.vosper : Finite.VosperHyp p` and `Cited.kneserRes : Finite.KneserRes` hold by `rfl`-unfolding.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited

open Trio BridgePlan.Finite

variable (p : ℕ) [Fact p.Prime]

/-- Verbatim body of `Finite.VosperHyp p`. -/
def VosperBody : Prop :=
  ∀ U V : Finset (ZMod p), 2 ≤ U.card → 2 ≤ V.card → (U + V).card + 1 = U.card + V.card →
    (U + V).card + 2 ≤ p → ∃ e u v : ZMod p, e ≠ 0 ∧
      U = (range U.card).image (fun i : ℕ => u + (i : ZMod p) * e) ∧
      V = (range V.card).image (fun i : ℕ => v + (i : ZMod p) * e)

theorem sub_bot_or_top (H : AddSubgroup (ZMod p)) : H = ⊥ ∨ H = ⊤ := by
  have : Nat.card (ZMod p) = p := Nat.card_zmod p
  haveI : Fact (Nat.card (ZMod p)).Prime := by rw [this]; infer_instance
  exact AddSubgroup.eq_bot_or_eq_top_of_prime_card H

/-- **Vosper's theorem.** -/
theorem vosper : VosperBody p := by
  intro U V hU hV hcr hS
  have hp := (Fact.out : p.Prime).two_le
  have hUn : U.Nonempty := card_pos.1 (by omega)
  have hVn : V.Nonempty := card_pos.1 (by omega)
  have hS' : (U + V).Nonempty := hUn.add hVn
  have hap : ∀ g ∈ (U + V).addStab, g = 0 := by
    intro g hg
    rcases sub_bot_or_top p ((U + V).addStabSubgroup hS') with h | h
    · have : g ∈ (U + V).addStabSubgroup hS' := (mem_addStabSubgroup hS').2 hg
      rw [h, AddSubgroup.mem_bot] at this; exact this
    · exfalso
      obtain ⟨s, hs⟩ := hS'
      have hall : U + V = univ := by
        rw [eq_univ_iff_forall]; intro x
        have : x - s ∈ (U + V).addStabSubgroup ⟨s, hs⟩ := by rw [h]; trivial
        have := (mem_addStab' ⟨s, hs⟩).1 ((mem_addStabSubgroup _).1 this) s hs
        simpa using this
      rw [hall, card_univ, ZMod.card] at hS; omega
  rcases pair_structure hU hV hcr (by rw [ZMod.card]; exact hS) hap with
    ⟨H, h1, h2, -⟩ | ⟨N, i, φ, x, y, hφ, hUi, hVi⟩
  · rcases sub_bot_or_top p H with h | h
    · exact absurd h h1
    · exact absurd h h2
  · have hNp : N = p := by
      have := Fintype.card_of_bijective hφ
      rw [ZMod.card, ZMod.card] at this; exact this.symm
    subst hNp
    let e := AddEquiv.ofBijective φ hφ
    have he : ∀ z, e.symm (φ z) = z := fun z => e.symm_apply_apply z
    have hpre : ∀ (X : Finset (ZMod N)) (w : ZMod N), X.image φ = I w X.card →
        X = (range X.card).image (fun i : ℕ => e.symm w + (i : ZMod N) * e.symm 1) := by
      intro X w hX
      ext z
      have key : ∀ j : ℕ, e.symm w + (j : ZMod N) * e.symm 1 = e.symm (w + j) := by
        intro j
        rw [map_add, ← nsmul_eq_mul, ← map_nsmul, nsmul_one]
      simp only [mem_image, mem_range, key]
      constructor
      · intro hz
        have : φ z ∈ I w X.card := by rw [← hX]; exact mem_image_of_mem _ hz
        obtain ⟨j, hj, ej⟩ := mem_I.1 this
        exact ⟨j, hj, by rw [ej, he]⟩
      · rintro ⟨j, hj, rfl⟩
        have : w + (j : ZMod N) ∈ X.image φ := by rw [hX]; exact mem_I.2 ⟨j, hj, rfl⟩
        obtain ⟨z, hz, ez⟩ := mem_image.1 this
        rw [← ez]; change z ∈ X at hz; rwa [show e.symm (φ z) = z from he z]
    refine ⟨e.symm 1, e.symm x, e.symm y, ?_, hpre U x hUi, hpre V y hVi⟩
    intro h0
    have h10 : (1 : ZMod N) = 0 := by
      have := congrArg e h0; simpa using this
    haveI : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero h10

/-- Verbatim body of `Finite.KneserRes`. -/
def KneserResBody : Prop :=
  ∀ (n : ℤ) (s t : Finset ℤ), 0 < n → s.Nonempty → t.Nonempty →
    (∀ x ∈ s, 0 ≤ x ∧ x < n) → (∀ y ∈ t, 0 ≤ y ∧ y < n) →
    ∃ hk : ℤ, 0 < hk ∧ hk ∣ n ∧ hk ∣ ((s + t).image (· % n)).card ∧
      (∀ z ∈ (s + t).image (· % n), (z + n / hk) % n ∈ (s + t).image (· % n)) ∧
      (s.card : ℤ) + t.card ≤ ((s + t).image (· % n)).card + hk

theorem card_le_clsU {n k : ℤ} {X : Finset ℤ} (hk : 0 < k) (hkn : k ∣ n) (hn : 0 < n)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < n) : (X.card : ℤ) ≤ n / k * (resid X k).card := by
  rw [← card_clsU hk hkn hn]
  exact_mod_cast card_le_card fun x hx => by
    simp only [clsU, mem_filter, mem_Ico]
    exact ⟨hX x hx, BridgePlan.Finite.mem_resid.2 ⟨x, hx, rfl⟩⟩

/-- **Kneser's theorem, residue form** (`Finite.KneserRes`). -/
theorem kneserRes : KneserResBody := by
  intro n s t hn hs ht hsb htb
  obtain ⟨k, hk, hkn, hper, -, hkn'⟩ := kneser_holes hn hs ht hsb htb
  set S := resid (s + t) n with hSdef
  have hSb : ∀ z ∈ S, 0 ≤ z ∧ z < n := fun z hz => BridgePlan.Finite.resid_bd hn hz
  obtain ⟨c, hc⟩ := hkn
  have hc0 : 0 < c := by
    rcases lt_trichotomy c 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hc; omega
    · exact h
  have hnk : n / k = c := by rw [hc]; exact Int.mul_ediv_cancel_left _ hk.ne'
  have hnc : n / c = k := by rw [hc, mul_comm]; exact Int.mul_ediv_cancel_left _ hc0.ne'
  refine ⟨c, hc0, ⟨k, by rw [hc, mul_comm]⟩, ?_, ?_, ?_⟩
  · have e := eq_clsU_of_per hk ⟨c, hc⟩ hn hSb hper
    change c ∣ (S.card : ℤ)
    rw [e, card_clsU hk ⟨c, hc⟩ hn, hnk]
    exact dvd_mul_right _ _
  · intro z hz; rw [hnc]; exact hper z hz
  · have h1 := card_le_clsU hk ⟨c, hc⟩ hn hsb
    have h2 := card_le_clsU hk ⟨c, hc⟩ hn htb
    rw [hnk] at h1 h2 hkn'
    change (s.card : ℤ) + t.card ≤ (S.card : ℤ) + c
    linarith

end BridgePlan.Cited

#print axioms BridgePlan.Cited.vosper
#print axioms BridgePlan.Cited.kneserRes
