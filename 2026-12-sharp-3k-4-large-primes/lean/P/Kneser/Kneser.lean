import P.Kneser.Core
import Mathlib.Data.Set.Card

/-!
# Kneser's addition theorem

For finite `s, t` in an additive commutative group with `H` the stabilizer of `s + t`:
`#(s + H) + #(t + H) ≤ #(s + t) + #H` (`Finset.add_kneser`), and, if this is strict, even
`#(s + H) + #(t + H) ≤ #(s + t)` (`Finset.add_kneser_strict`). The finite-group form with
mathlib's `AddAction.stabilizer` and `Set.ncard` is `Finset.add_kneser_stabilizer`.

Proof: M. DeVos, *A short proof of Kneser's addition theorem for abelian groups* (2013),
induction on `#(s + t) + #s` over all groups; the quotient by a nontrivial stabilizer and the
translation step are here, the main step is `Finset.kneser_core` (`P/Kneser/Core.lean`).
-/

open scoped Pointwise

namespace Finset

universe u

section Basic

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma add_vadd_finset_eq (g : G) (A B : Finset G) : A + (g +ᵥ B) = g +ᵥ (A + B) := by
  ext z
  simp only [mem_add, mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, g + y, ⟨y, hy, rfl⟩, by abel⟩

lemma vadd_finset_add_eq (g : G) (A B : Finset G) : (g +ᵥ A) + B = g +ᵥ (A + B) := by
  rw [add_comm, add_vadd_finset_eq, add_comm]

lemma kneserIneq_vadd_iff (g : G) (A B : Finset G) :
    KneserIneq A (g +ᵥ B) ↔ KneserIneq A B := by
  unfold KneserIneq
  rw [add_vadd_finset_eq, addStab_vadd, vadd_finset_add_eq, card_vadd_finset, card_vadd_finset]

lemma add_singleton_zero' (X : Finset G) : X + {0} = X := by
  ext z
  simp only [mem_add, mem_singleton]
  constructor
  · rintro ⟨x, hx, _, rfl, rfl⟩; simpa using hx
  · intro h; exact ⟨z, h, 0, rfl, add_zero z⟩

lemma kneserIneq_iff_of_addStab_eq {A B : Finset G} (h : (A + B).addStab = {0}) :
    KneserIneq A B ↔ #A + #B ≤ #(A + B) + 1 := by
  unfold KneserIneq
  rw [h, add_singleton_zero', add_singleton_zero', card_singleton]

lemma eq_zero_of_card_le_one {s : Finset G} (hs : s.Nonempty) (h : #s.addStab ≤ 1) :
    s.addStab = {0} :=
  eq_singleton_iff_unique_mem.2
    ⟨zero_mem_addStab hs, fun x hx => card_le_one.1 h x hx 0 (zero_mem_addStab hs)⟩

end Basic

/-- The induction of DeVos's proof, over all groups in a fixed universe. -/
theorem kneserIneq_aux (n : ℕ) :
    ∀ {G : Type u} [AddCommGroup G] [DecidableEq G] (A B : Finset G),
      #(A + B) + #A = n → KneserIneq A B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ A B hn
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [KneserIneq]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [KneserIneq]
  have hAB : (A + B).Nonempty := hA.add hB
  by_cases hK : #(A + B).addStab ≤ 1
  · -- trivial stabilizer
    have hK0 := eq_zero_of_card_le_one hAB hK
    rw [kneserIneq_iff_of_addStab_eq hK0]
    by_cases hA1 : #A ≤ 1
    · have := card_le_card_add_left (t := B) hA
      omega
    obtain ⟨a, ha, a', ha', hne⟩ := one_lt_card.1 (not_le.1 hA1)
    obtain ⟨b, hb, hbB⟩ : ∃ b ∈ B, b + (a' - a) ∉ B := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      have : a' - a ∈ (A + B).addStab := by
        rw [mem_addStab' hAB]
        intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
        have := hall y hy
        rw [show a' - a + (x + y) = x + (y + (a' - a)) by abel]
        exact add_mem_add hx this
      rw [hK0, mem_singleton, sub_eq_zero] at this
      exact hne this.symm
    set g := a - b
    have hcard : #(A + (g +ᵥ B)) = #(A + B) := by
      rw [add_vadd_finset_eq, card_vadd_finset]
    have hcore := kneser_core (A := A) (B := g +ᵥ B)
      (fun A' B' h => ih _ (by omega) A' B' rfl)
      (by rw [add_vadd_finset_eq, addStab_vadd, hK0])
      ⟨a, mem_inter.2 ⟨ha, mem_vadd_finset.2 ⟨b, hb, by simp [g]⟩⟩⟩
      (by
        intro heq
        have : a' ∈ A ∩ (g +ᵥ B) := by rw [heq]; exact ha'
        obtain ⟨y, hy, hya⟩ := mem_vadd_finset.1 (mem_inter.1 this).2
        apply hbB
        rw [show b + (a' - a) = y by rw [← hya]; simp only [g, vadd_eq_add]; abel]
        exact hy)
    rw [card_vadd_finset, hcard] at hcore
    exact hcore
  · -- nontrivial stabilizer: pass to the quotient
    classical
    have hK2 : 1 < #(A + B).addStab := not_le.1 hK
    let K := (A + B).addStabSubgroup hAB
    let φ := QuotientAddGroup.mk' K
    have hcardX : ∀ X : Finset G, #(X + (A + B).addStab) =
        #(A + B).addStab * #(X.image φ) :=
      fun X => card_add_eq_mul_card_image K rfl X
    have himg : (A + B).image φ = A.image φ + B.image φ := image_add φ
    have hAB' : #(A + B) = #(A + B).addStab * #(A.image φ + B.image φ) := by
      rw [← himg, ← hcardX, add_addStab]
    have hstab : (A.image φ + B.image φ).addStab = {0} := by
      rw [← himg]
      have hne : ((A + B).image φ).Nonempty := hAB.image φ
      refine eq_singleton_iff_unique_mem.2 ⟨zero_mem_addStab hne, fun q hq => ?_⟩
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K q
      have hg : g ∈ (A + B).addStab := by
        rw [mem_addStab' hAB]
        intro z hz
        have := (mem_addStab' hne).1 hq (φ z) (mem_image_of_mem φ hz)
        rw [← map_add] at this
        obtain ⟨w, hw, hwz⟩ := mem_image.1 this
        have hk : -w + (g + z) ∈ K := (QuotientAddGroup.eq (s := K)).1 hwz
        have : g + z ∈ (A + B) + (A + B).addStab :=
          mem_add.2 ⟨w, hw, -w + (g + z), hk, by abel⟩
        rwa [add_addStab] at this
      exact (QuotientAddGroup.eq_zero_iff g).2 hg
    have hpos : 0 < #(A.image φ + B.image φ) := card_pos.2 ((hA.image φ).add (hB.image φ))
    have hlt : #(A.image φ + B.image φ) < #(A + B) := by
      rw [hAB']
      calc #(A.image φ + B.image φ) = 1 * #(A.image φ + B.image φ) := (one_mul _).symm
        _ < #(A + B).addStab * #(A.image φ + B.image φ) :=
          Nat.mul_lt_mul_of_pos_right hK2 hpos
    have hAle : #(A.image φ) ≤ #A := card_image_le
    have hq := ih _ (by omega) (A.image φ) (B.image φ) rfl
    rw [kneserIneq_iff_of_addStab_eq hstab] at hq
    unfold KneserIneq
    rw [hcardX, hcardX, hAB']
    have := Nat.mul_le_mul_left #(A + B).addStab hq
    rw [mul_add, mul_add, mul_one] at this
    exact this

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Kneser's addition theorem.** -/
theorem add_kneser (s t : Finset G) :
    #(s + (s + t).addStab) + #(t + (s + t).addStab) ≤ #(s + t) + #(s + t).addStab :=
  kneserIneq_aux _ s t rfl

/-- Kneser's theorem when the sumset has trivial stabilizer. -/
theorem add_kneser_of_addStab_eq (s t : Finset G) (h : (s + t).addStab = {0}) :
    #s + #t ≤ #(s + t) + 1 :=
  (kneserIneq_iff_of_addStab_eq h).1 (add_kneser s t)

/-- The strict form: if Kneser's inequality is strict, it is strict by at least `#H`. -/
theorem add_kneser_strict (s t : Finset G)
    (h : #(s + (s + t).addStab) + #(t + (s + t).addStab) < #(s + t) + #(s + t).addStab) :
    #(s + (s + t).addStab) + #(t + (s + t).addStab) ≤ #(s + t) := by
  rcases (s + t).eq_empty_or_nonempty with hst | hst
  · rw [hst, addStab_empty]; simp
  have hu : #(s + t).addStab ∣ #(s + t) := by
    have := card_addStab_dvd hst (s + t)
    rwa [add_addStab] at this
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := card_addStab_dvd hst s
  obtain ⟨w, hw⟩ := card_addStab_dvd hst t
  rw [hu, hv, hw] at h ⊢
  rw [← mul_add, ← Nat.mul_succ] at h
  have := Nat.lt_of_mul_lt_mul_left h
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 this)

/-- Kneser's theorem with mathlib's stabilizer, for finite nonempty sets. -/
theorem add_kneser_stabilizer (s t : Finset G) (hs : s.Nonempty) (ht : t.Nonempty) :
    ((s : Set G) + (AddAction.stabilizer G (s + t) : Set G)).ncard +
        ((t : Set G) + (AddAction.stabilizer G (s + t) : Set G)).ncard ≤
      #(s + t) + Nat.card (AddAction.stabilizer G (s + t)) := by
  have hst : (s + t).Nonempty := hs.add ht
  rw [← coe_addStab hst, ← coe_add, ← coe_add, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have : Nat.card (AddAction.stabilizer G (s + t)) = #(s + t).addStab := by
    rw [← Set.ncard_coe_finset, coe_addStab hst]
    rfl
  rw [this]
  exact add_kneser s t

end Finset
