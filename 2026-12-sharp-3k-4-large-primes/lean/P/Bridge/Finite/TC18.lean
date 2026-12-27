import P.Bridge.Finite.TC17

/-!
# THRESHOLD, `lem:th2uend`: the case `|2K| = k`, first part (w4.tex l.1628–1640)

`k = 2|K| − 1`; `|A'| = (|K| − 1)h + |P_κ|` and `m ≥ 2|A'| + 1` give `h = 3`, `|P_κ| = 1`
(`TC.end_h3`). Then fibres of `P` off `κ` have `3` points except `2` over `ᾱ`, so two of them add into `K`
unless both are `ᾱ` (`TC.end_close`). If also `2ᾱ ∈ K`, the quotient lemma gives a height; if
`|K| ≤ 3`, `small_height` does (`TC.end_easy`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

set_option maxHeartbeats 1600000 in
/-- `h = 3`, the fibres. -/
theorem end_h3 {k κ α : ℤ} (hm3 : 2 * a + 1 ≤ m) (hk2 : 2 ≤ k) (hkd : k ∣ m)
    (h23 : m / k = 2 ∨ m / k = 3) (hκ : κ ∈ resid A k) (hαb : 0 ≤ α ∧ α < m)
    (hαP : α ∉ resid A m) (hαK : α % k ∈ resid A k) (hακ : α % k ≠ κ)
    (hfA : ∀ x ∈ insert α (resid A m), x % k ≠ κ → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k →
      x' ∈ insert α (resid A m))
    (hk : k = 2 * ((resid A k).card : ℤ) - 1) :
    m / k = 3 ∧ (((resid A m).filter (fun x => x % k = κ)).card : ℤ) = 1 ∧
    (((resid A m).filter (fun x => x % k = α % k)).card : ℤ) = 2 ∧
    ∀ X ∈ resid A k, X ≠ κ → X ≠ α % k → (((resid A m).filter (fun x => x % k = X)).card : ℤ) = 3 := by
  classical
  have hk0 : 0 < k := by omega
  have hm0 := h.mpos; have hPc := h.Pcard
  have hmk : m = (m / k) * k := (Int.ediv_mul_cancel hkd).symm
  have hκb := resid_bd hk0 hκ
  have hκk : κ % k = κ := Int.emod_eq_of_lt hκb.1 hκb.2
  set P := resid A m with hP
  set A' := insert α P with hA'
  have hA'b : ∀ x ∈ A', 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx; exact hαb; exact h.Pb x hx
  -- fibres of `A'`
  have hA'full : ∀ X ∈ resid A k, X ≠ κ → ((A'.filter (fun x => x % k = X)).card : ℤ) = m / k := by
    intro X hX hXκ
    have hX' := hX; rw [← resid_resid A hkd] at hX'
    obtain ⟨p, hp, ep⟩ := mem_resid.1 hX'
    have h1 := full_def hm0 hk0 hkd (x0 := κ) (P := A') (fun x hx hxκ => hfA x hx (by rwa [hκk] at hxκ))
      (X := X) (mem_resid.2 ⟨p, mem_insert_of_mem hp, ep⟩) (by rwa [hκk])
    have h2 := class_le hk0 hkd hm0 hA'b (Xs := A') (resid_bd hk0 hX).1 (resid_bd hk0 hX).2
    omega
  have hA'κ : A'.filter (fun x => x % k = κ) = P.filter (fun x => x % k = κ) := by
    ext x; simp only [hA', mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hx, e⟩
      · exact absurd e hακ
      · exact ⟨hx, e⟩
    · rintro ⟨hx, e⟩; exact ⟨Or.inr hx, e⟩
  have hresA' : resid A' k = resid A k := by
    rw [hA', resid, image_insert, ← resid, hP, resid_resid A hkd, insert_eq_of_mem hαK]
  have hsumA' : (A'.card : ℤ) = ∑ X ∈ resid A k, ((A'.filter (fun x => x % k = X)).card : ℤ) := by
    have := card_eq_sum_card_fiberwise (s := A') (t := resid A k) (f := fun x => x % k)
      (fun x hx => by rw [← hresA']; exact mem_resid.2 ⟨x, hx, rfl⟩)
    exact_mod_cast this
  rw [← sum_erase_add _ _ hκ, sum_congr rfl (fun X hX => hA'full X (mem_of_mem_erase hX)
    (ne_of_mem_erase hX)), sum_const, nsmul_eq_mul, card_erase_of_mem hκ, hA'κ] at hsumA'
  have hK1 : 1 ≤ (resid A k).card := card_pos.2 ⟨κ, hκ⟩
  push_cast [Nat.cast_sub hK1] at hsumA'
  have hA'c : (A'.card : ℤ) = a := by rw [hA', card_insert_of_notMem hαP]; push_cast; omega
  have hPκ1 : 1 ≤ ((P.filter (fun x => x % k = κ)).card : ℤ) := by
    have hκ' := hκ; rw [← resid_resid A hkd] at hκ'
    obtain ⟨p, hp, ep⟩ := mem_resid.1 hκ'
    have := card_pos.2 ⟨p, (by rw [mem_filter]; exact ⟨hp, ep⟩ : p ∈ P.filter (fun x => x % k = κ))⟩
    omega
  have hh3 : m / k = 3 := by
    rcases h23 with e | e
    · exfalso; rw [e] at hsumA' hmk; nlinarith
    · exact e
  rw [hh3] at hsumA' hmk
  have hPκ : ((P.filter (fun x => x % k = κ)).card : ℤ) = 1 := by nlinarith
  refine ⟨hh3, hPκ, ?_, ?_⟩
  · have := hA'full (α % k) hαK hακ
    have e : A'.filter (fun x => x % k = α % k) = insert α (P.filter (fun x => x % k = α % k)) := by
      ext x; simp only [hA', mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, e⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, e⟩
      · rintro (rfl | ⟨hx, e⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr hx, e⟩
    rw [e, card_insert_of_notMem (fun h' => hαP (mem_filter.1 h').1), hh3] at this
    push_cast at this; omega
  · intro X hX hXκ hXα
    have := hA'full X hX hXκ
    have e : A'.filter (fun x => x % k = X) = P.filter (fun x => x % k = X) := by
      ext x; simp only [hA', mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, e⟩
        · exact absurd e.symm hXα
        · exact ⟨hx, e⟩
      · rintro ⟨hx, e⟩; exact ⟨Or.inr hx, e⟩
    rw [e, hh3] at this; exact this

end TC

end BridgePlan.Finite
