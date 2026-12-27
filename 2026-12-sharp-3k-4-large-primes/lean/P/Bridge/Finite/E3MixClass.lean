import P.Bridge.Finite.E3MixBasic
import P.Bridge.Finite.Cosets

/-!
# Lemma E3, mixed case, `g = gcd(d, m) ≥ 2`: the class structure

Classes modulo `g` other than that of `α` are full or empty (closure under `−d` away from `α`), the
class of `α` is partial (`α − d ∉ Λ`). Counting: `a = f k + t` with `f` full classes, `1 ≤ t < k`, and
`m = g k = 2a`, so `g = 2f + 1` and `k = 2t`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The class of `c` modulo `g` inside `[0, m)`. -/
def cls (m g c : ℤ) : Finset ℤ := (Icc 0 (m - 1)).filter (fun v => v % g = c % g)

theorem card_cls {m g c : ℤ} (hg : 0 < g) (hgm : g ∣ m) (hm : 0 < m) :
    ((cls m g c).card : ℤ) = m / g := by
  have := card_closed (X := cls m g c) hg hgm hm
    (fun v hv => by rw [cls, mem_filter, mem_Icc] at hv; omega)
    (fun i v hv => by
      rw [cls, mem_filter] at hv ⊢
      refine ⟨mem_Icc.2 ⟨Int.emod_nonneg _ hm.ne', by have := Int.emod_lt_of_pos (v + i * g) hm; omega⟩, ?_⟩
      rw [Int.emod_emod_of_dvd _ hgm, Int.add_mul_emod_self_right, hv.2])
  rw [this]
  have : (cls m g c).filter (· < g) = {c % g} := by
    ext v; simp only [cls, mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨⟨h0, -⟩, hv⟩, hvg⟩; rw [← hv, Int.emod_eq_of_lt h0 hvg]
    · rintro rfl
      have h0 := Int.emod_nonneg c hg.ne'; have h1 := Int.emod_lt_of_pos c hg
      obtain ⟨k, hk⟩ := hgm
      have hk1 : 1 ≤ k := by by_contra hc; push Not at hc; nlinarith
      have : g ≤ m := by nlinarith
      refine ⟨⟨⟨h0, by omega⟩, Int.emod_emod_of_dvd _ (dvd_refl g)⟩, h1⟩
  rw [this, card_singleton]; ring

namespace E3P

variable {m α β q q' : ℤ} {W : Finset ℤ} (h : E3P m α β q q' W)
include h

theorem mixed_classes (d : ℤ) (hdm : ¬ m ∣ d)
    (hS1 : ∀ v ∈ W.erase m, v ≠ α → (v - d) % m ∈ W.erase m) (hS2 : (α - d) % m ∉ W.erase m)
    (hg2 : 2 ≤ (Int.gcd d m : ℤ)) :
    ∃ f t : ℤ, (Int.gcd d m : ℤ) = 2 * f + 1 ∧ m / (Int.gcd d m : ℤ) = 2 * t ∧ 1 ≤ t ∧ 1 ≤ f ∧
      (∀ v ∈ W.erase m, v % (Int.gcd d m : ℤ) ≠ α % (Int.gcd d m : ℤ) →
        ∀ i : ℤ, (v + i * (Int.gcd d m : ℤ)) % m ∈ W.erase m) ∧
      (((W.erase m).filter (fun v => v % (Int.gcd d m : ℤ) ≠ α % (Int.gcd d m : ℤ) ∧
        v < (Int.gcd d m : ℤ))).card : ℤ) = f ∧
      (((W.erase m).filter (fun v => v % (Int.gcd d m : ℤ) = α % (Int.gcd d m : ℤ))).card : ℤ) = t := by
  obtain ⟨hLb, hcL, hinR⟩ := h.L_data
  have hm := h.hm; have hm0 := h.mpos
  have hα1 := h.α1; have hα2 := h.α2
  set L := W.erase m with hL
  set g : ℤ := (Int.gcd d m : ℤ) with hg
  have hgm : g ∣ m := Int.gcd_dvd_right _ _
  have hgd : g ∣ d := Int.gcd_dvd_left _ _
  have hg0 : 0 < g := by omega
  set cα := α % g
  -- the other classes are closed under `+g`
  set L' := L.filter (fun v => v % g ≠ cα) with hL'
  have hL'b : ∀ v ∈ L', 0 ≤ v ∧ v < m := fun v hv => hLb v (mem_filter.1 hv).1
  have hmodg : ∀ v e : ℤ, g ∣ e → (v + e) % m % g = v % g := by
    intro v e he
    rw [Int.emod_emod_of_dvd _ hgm, Int.add_emod, Int.emod_eq_zero_of_dvd he, add_zero, Int.emod_emod]
  have hL'cl : ∀ v ∈ L', (v + -d) % m ∈ L' := by
    intro v hv
    obtain ⟨hvL, hvc⟩ := mem_filter.1 hv
    have hvα : v ≠ α := fun e => hvc (by rw [e])
    refine mem_filter.2 ⟨by rw [← sub_eq_add_neg]; exact hS1 v hvL hvα, ?_⟩
    rw [hmodg v (-d) (dvd_neg.2 hgd)]; exact hvc
  have hcl := closed_gcd hm0 hL'b hL'cl
  rw [Int.neg_gcd] at hcl
  have hcard' := card_closed hg0 hgm hm0 hL'b hcl
  -- the class of `α`
  set Lα := L.filter (fun v => v % g = cα) with hLα
  have hsplit : L.card = L'.card + Lα.card := by
    rw [hL', hLα, add_comm]; exact (card_filter_add_card_filter_not _).symm.trans (by rfl)
  have hαLα : α ∈ Lα := mem_filter.2 ⟨mem_erase.2 ⟨by omega, h.αW⟩, rfl⟩
  have hLαsub : Lα ⊆ (cls m g α).erase ((α - d) % m) := by
    intro v hv
    obtain ⟨hvL, hvc⟩ := mem_filter.1 hv
    refine mem_erase.2 ⟨fun e => hS2 (e ▸ hvL), ?_⟩
    have := hLb v hvL
    exact mem_filter.2 ⟨mem_Icc.2 ⟨this.1, by omega⟩, hvc⟩
  have hcls := card_cls (c := α) hg0 hgm hm0
  have hαd : (α - d) % m ∈ cls m g α := by
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Int.emod_nonneg _ hm0.ne', by have := Int.emod_lt_of_pos (α - d) hm0; omega⟩, ?_⟩
    rw [sub_eq_add_neg, hmodg α (-d) (dvd_neg.2 hgd)]
  have htle := card_le_card hLαsub
  rw [card_erase_of_mem hαd] at htle
  have ht1 : 1 ≤ Lα.card := card_pos.2 ⟨α, hαLα⟩
  obtain ⟨k, hk⟩ := hgm
  have hk0 : 0 < k := by nlinarith
  have hmk : m / g = k := by rw [hk]; exact Int.mul_ediv_cancel_left _ hg0.ne'
  rw [hmk] at hcard' hcls
  set f : ℤ := ((L'.filter (· < g)).card : ℤ) with hf
  set t : ℤ := (Lα.card : ℤ) with ht
  have hcls1 : 1 ≤ (cls m g α).card := by
    have := card_pos.2 ⟨_, hαd⟩; exact this
  have ht' : t ≤ k - 1 := by omega
  have hat : 2 * (k * f + t) = m := by
    rw [← hcL, hsplit]; push_cast; rw [hcard']
  -- `(g − 2f) k = 2t`
  have hkey : (g - 2 * f) * k = 2 * t := by nlinarith
  have hg2f : g - 2 * f = 1 := by
    rcases (show g - 2 * f ≤ 0 ∨ g - 2 * f = 1 ∨ 2 ≤ g - 2 * f by omega) with e | e | e
    · nlinarith
    · exact e
    · nlinarith
  refine ⟨f, t, by omega, by rw [hmk]; nlinarith, by omega, by omega, ?_, ?_, ?_⟩
  · intro v hv hvc i
    exact (mem_filter.1 (hcl i v (mem_filter.2 ⟨hv, hvc⟩))).1
  · rw [hf]; congr 2; ext v; simp only [mem_filter, hL', and_assoc]
  · rfl

end E3P

end BridgePlan.Finite
