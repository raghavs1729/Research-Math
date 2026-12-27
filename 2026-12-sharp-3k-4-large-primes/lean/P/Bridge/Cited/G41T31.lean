import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Grynkiewicz, Theorem 3.1 with `k = 1` (arXiv:0710.1041v1, pp. 8–11)

`A, B, T` finite in an abelian group `G`, and `|(d + B) ∩ A| ≤ 1` for every `d ∉ T` (that is,
`|ν_d(A, −B)| ≤ k = 1` for `d ∉ T`). With `a = |A|`, `b = |B|`, `t = |T|`, `c = |A + B|` and
`M = t b (b − 1)` (the source's `M` at `k = 1`, where `δ = 0`):

* (i)   `a²b² ≤ c (M + ab)`;
* (ii)  `a (ab − c) ≤ c t (b − 1)` (the last bound of (ii); this is eq. (47) of Case 3 when `c = a + b`);
* (iii′) `2abd − M ≤ c d (d + 1)` for every integer `d ≥ 1`;
* (iii) `a²b² (M + 2x) ≤ c (M + x)(M + x + ab)` when `ab ∣ M + x` (the source's (iii));
* `t_ge`: `t ≥ 2a − c` for `b ≥ 2` ((iii′) at `d = b − 1`; for Case 3 of the proof of Theorem 4.1).

Proof. The additive energy is the same for `A + B` and `A − B` (Proposition 3.2:
`a + b = a' + b' ↔ a − b' = a' − b`), so `Σ_s r_s(r_s − 1) = Σ_d r'_d(r'_d − 1) ≤ t b(b − 1) = M`, where `r_s`
counts representations in `A + B` and `r'_d` in `A − B` (`r'_d ≤ b`, and `r'_d ≤ 1` off `T`). Then (i) is
Cauchy–Schwarz, (ii) follows from (i), and (iii′) from `r(r − 1) ≥ 2dr − d(d + 1)` for integers `r`
(the chord of `r ↦ r(r − 1)` between `d` and `d + 1`), which replaces the source's monotonicity argument for
(13)–(14) and gives (iii) at `d = (M + x)/(ab)`. The hypotheses `|A| ≥ |B| > 1`, `|A| ≥ |T|` of the source
are not needed for these bounds.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Sum of squares of fibre sizes = pairs in a common fibre. -/
theorem sum_sq_fibres {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (P : Finset α)
    (t : Finset β) (ht : ∀ x ∈ P, f x ∈ t) :
    ∑ y ∈ t, (P.filter (fun x => f x = y)).card ^ 2 = ((P ×ˢ P).filter (fun z => f z.1 = f z.2)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun z : α × α => f z.1) (t := t)
    (fun z hz => ht _ (mem_product.1 (mem_filter.1 hz).1).1)]
  apply sum_congr rfl
  intro y _
  rw [sq, ← card_product]
  congr 1
  ext z
  simp only [mem_filter, mem_product]
  constructor
  · intro h
    exact ⟨⟨⟨h.1.1, h.2.1⟩, h.1.2.trans h.2.2.symm⟩, h.1.2⟩
  · intro h
    exact ⟨⟨h.1.1.1, h.2⟩, h.1.1.2, h.1.2 ▸ h.2⟩

/-- Representations in `A + B`. -/
abbrev rS (A B : Finset G) (s : G) : ℕ := ((A ×ˢ B).filter (fun z => z.1 + z.2 = s)).card

/-- Representations in `A − B`. -/
abbrev rD (A B : Finset G) (d : G) : ℕ := ((A ×ˢ B).filter (fun z => z.1 - z.2 = d)).card

/-- **Proposition 3.2** (energy form): `Σ r_s² = Σ r'_d²`. -/
theorem energy_eq (A B : Finset G) :
    ∑ s ∈ A + B, rS A B s ^ 2 = ∑ d ∈ A - B, rD A B d ^ 2 := by
  rw [sum_sq_fibres (fun z : G × G => z.1 + z.2) (A ×ˢ B) (A + B)
      (fun z hz => add_mem_add (mem_product.1 hz).1 (mem_product.1 hz).2),
    sum_sq_fibres (fun z : G × G => z.1 - z.2) (A ×ˢ B) (A - B)
      (fun z hz => sub_mem_sub (mem_product.1 hz).1 (mem_product.1 hz).2)]
  refine card_bij' (fun w _ => ((w.1.1, w.2.2), (w.2.1, w.1.2)))
    (fun w _ => ((w.1.1, w.2.2), (w.2.1, w.1.2))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ h
    simp only [mem_filter, mem_product] at h ⊢
    obtain ⟨⟨⟨ha, hb⟩, ha', hb'⟩, e⟩ := h
    exact ⟨⟨⟨ha, hb'⟩, ha', hb⟩, by rw [sub_eq_sub_iff_add_eq_add]; exact e⟩
  · rintro ⟨⟨a, b⟩, ⟨a', b'⟩⟩ h
    simp only [mem_filter, mem_product] at h ⊢
    obtain ⟨⟨⟨ha, hb⟩, ha', hb'⟩, e⟩ := h
    exact ⟨⟨⟨ha, hb'⟩, ha', hb⟩, by rw [sub_eq_sub_iff_add_eq_add] at e; exact e⟩

theorem sum_rS (A B : Finset G) : ∑ s ∈ A + B, rS A B s = A.card * B.card := by
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise (fun z hz => add_mem_add (mem_product.1 hz).1
    (mem_product.1 hz).2)).symm

theorem sum_rD (A B : Finset G) : ∑ d ∈ A - B, rD A B d = A.card * B.card := by
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise (fun z hz => sub_mem_sub (mem_product.1 hz).1
    (mem_product.1 hz).2)).symm

theorem rD_eq (A B : Finset G) (d : G) : rD A B d = (B.filter (fun b => d + b ∈ A)).card := by
  refine card_bij' (fun z _ => z.2) (fun b _ => (d + b, b)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product] at h ⊢
    obtain ⟨⟨ha, hb⟩, e⟩ := h
    exact ⟨hb, by rw [← e, sub_add_cancel]; exact ha⟩
  · intro b h
    simp only [mem_filter, mem_product] at h ⊢
    exact ⟨⟨h.2, h.1⟩, by rw [add_sub_cancel_right]⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product] at h
    simp only [Prod.mk.injEq, and_true]
    rw [← h.2, sub_add_cancel]
  · intro b _; rfl

theorem rD_le (A B : Finset G) (d : G) : rD A B d ≤ B.card := by
  rw [rD_eq]; exact card_filter_le _ _

/-- The chord bound: `r(r − 1) ≥ 2dr − d(d + 1)` for integers `r, d`. -/
theorem chord (r d : ℤ) : 2 * d * r - d * (d + 1) ≤ r * (r - 1) := by
  have : 0 ≤ (r - d) * (r - d - 1) := by
    rcases le_or_gt (r - d) 0 with h | h
    · nlinarith
    · nlinarith
  nlinarith

/-- `Σ_s r_s(r_s − 1) ≤ M` under the hypothesis of Theorem 3.1 with `k = 1`. -/
theorem pairs_le (A B T : Finset G) (hT : ∀ d, d ∉ T → (B.filter (fun b => d + b ∈ A)).card ≤ 1) :
    ∑ s ∈ A + B, ((rS A B s : ℤ) * ((rS A B s : ℤ) - 1)) ≤
      (T.card : ℤ) * B.card * ((B.card : ℤ) - 1) := by
  have hE : ∑ s ∈ A + B, ((rS A B s : ℤ) * ((rS A B s : ℤ) - 1)) =
      ∑ d ∈ A - B, ((rD A B d : ℤ) * ((rD A B d : ℤ) - 1)) := by
    have e1 := energy_eq A B
    have e2 := sum_rS A B
    have e3 := sum_rD A B
    have e1' : ∑ s ∈ A + B, ((rS A B s : ℤ) ^ 2) = ∑ d ∈ A - B, ((rD A B d : ℤ) ^ 2) := by
      exact_mod_cast e1
    have e2' : ∑ s ∈ A + B, (rS A B s : ℤ) = (A.card : ℤ) * B.card := by exact_mod_cast e2
    have e3' : ∑ d ∈ A - B, (rD A B d : ℤ) = (A.card : ℤ) * B.card := by exact_mod_cast e3
    simp only [mul_sub, mul_one, sum_sub_distrib, ← sq]
    rw [e1', e2', e3']
  rw [hE]
  have hb0 : (0 : ℤ) ≤ (B.card : ℤ) * ((B.card : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos B.card with h | h
    · rw [h]; simp
    · have : (1 : ℤ) ≤ B.card := by exact_mod_cast h
      nlinarith
  calc ∑ d ∈ A - B, ((rD A B d : ℤ) * ((rD A B d : ℤ) - 1))
      ≤ ∑ d ∈ A - B, (if d ∈ T then (B.card : ℤ) * ((B.card : ℤ) - 1) else 0) := by
        apply sum_le_sum
        intro d _
        have hle : (rD A B d : ℤ) ≤ B.card := by exact_mod_cast rD_le A B d
        have h0 : (0 : ℤ) ≤ rD A B d := by positivity
        split_ifs with hd
        · rcases (show (rD A B d : ℤ) = 0 ∨ 1 ≤ (rD A B d : ℤ) by omega) with e | e
          · rw [e]; simpa using hb0
          · nlinarith
        · have : (rD A B d : ℤ) ≤ 1 := by rw [rD_eq]; exact_mod_cast hT d hd
          rcases (show (rD A B d : ℤ) = 0 ∨ (rD A B d : ℤ) = 1 by omega) with e | e <;> rw [e] <;> norm_num
    _ = ((A - B).filter (· ∈ T)).card * ((B.card : ℤ) * ((B.card : ℤ) - 1)) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (T.card : ℤ) * ((B.card : ℤ) * ((B.card : ℤ) - 1)) := by
        apply mul_le_mul_of_nonneg_right _ hb0
        exact_mod_cast card_le_card (fun d hd => (mem_filter.1 hd).2)
    _ = (T.card : ℤ) * B.card * ((B.card : ℤ) - 1) := by ring

/-- **Theorem 3.1, `k = 1`** (bounds (i), (ii), (iii′)). -/
theorem thm31_k1 (A B T : Finset G)
    (hT : ∀ d, d ∉ T → (B.filter (fun b => d + b ∈ A)).card ≤ 1) :
    let a : ℤ := A.card; let b : ℤ := B.card; let t : ℤ := T.card; let c : ℤ := (A + B).card
    let M : ℤ := t * b * (b - 1)
    a ^ 2 * b ^ 2 ≤ c * (M + a * b) ∧ a * (a * b - c) ≤ c * t * (b - 1) ∧
      ∀ d : ℤ, 2 * a * b * d - M ≤ c * d * (d + 1) := by
  intro a b t c M
  have hP := pairs_le A B T hT
  have hS : ∑ s ∈ A + B, (rS A B s : ℤ) = a * b := by
    show _ = (A.card : ℤ) * (B.card : ℤ); exact_mod_cast sum_rS A B
  have hsq : ∑ s ∈ A + B, ((rS A B s : ℤ) ^ 2) ≤ M + a * b := by
    have : ∑ s ∈ A + B, ((rS A B s : ℤ) ^ 2) =
        ∑ s ∈ A + B, ((rS A B s : ℤ) * ((rS A B s : ℤ) - 1)) + ∑ s ∈ A + B, (rS A B s : ℤ) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro s _; ring
    rw [this, hS]; linarith
  have hCS := sq_sum_le_card_mul_sum_sq (s := A + B) (f := fun s => (rS A B s : ℤ))
  rw [hS] at hCS
  have hc0 : (0 : ℤ) ≤ c := by positivity
  have h1 : a ^ 2 * b ^ 2 ≤ c * (M + a * b) := by
    calc a ^ 2 * b ^ 2 = (a * b) ^ 2 := by ring
      _ ≤ c * ∑ s ∈ A + B, ((rS A B s : ℤ) ^ 2) := hCS
      _ ≤ c * (M + a * b) := mul_le_mul_of_nonneg_left hsq hc0
  refine ⟨h1, ?_, ?_⟩
  · -- divide (i) by `b`
    rcases Nat.eq_zero_or_pos B.card with hb | hb
    · have hB : B = ∅ := card_eq_zero.1 hb
      have hc : c = 0 := by simp [c, hB]
      have : b = 0 := by simp [b, hb]
      rw [this, hc]; simp
    · have hb1 : (1 : ℤ) ≤ b := by show (1 : ℤ) ≤ (B.card : ℤ); exact_mod_cast hb
      have : b * (a * (a * b - c)) ≤ b * (c * t * (b - 1)) := by
        simp only [M] at h1; nlinarith
      exact le_of_mul_le_mul_left this (by omega)
  · intro d
    have hch : ∀ s ∈ A + B, 2 * d * (rS A B s : ℤ) - d * (d + 1) ≤
        (rS A B s : ℤ) * ((rS A B s : ℤ) - 1) := fun s _ => chord _ d
    have := sum_le_sum hch
    rw [sum_sub_distrib, ← mul_sum, hS, sum_const, nsmul_eq_mul] at this
    have hP' : ∑ s ∈ A + B, ((rS A B s : ℤ) * ((rS A B s : ℤ) - 1)) ≤ M := hP
    nlinarith

/-- **Theorem 3.1 (iii), `k = 1`**: for `1 ≤ x ≤ ab` with `ab ∣ M + x`. -/
theorem thm31_k1_iii (A B T : Finset G)
    (hT : ∀ d, d ∉ T → (B.filter (fun b => d + b ∈ A)).card ≤ 1) (x : ℤ)
    (hdvd : ((A.card : ℤ) * B.card) ∣ (T.card : ℤ) * B.card * ((B.card : ℤ) - 1) + x) :
    (A.card : ℤ) ^ 2 * (B.card : ℤ) ^ 2 * ((T.card : ℤ) * B.card * ((B.card : ℤ) - 1) + 2 * x) ≤
      ((A + B).card : ℤ) * ((T.card : ℤ) * B.card * ((B.card : ℤ) - 1) + x) *
        ((T.card : ℤ) * B.card * ((B.card : ℤ) - 1) + x + A.card * B.card) := by
  obtain ⟨-, -, h3⟩ := thm31_k1 A B T hT
  obtain ⟨D, hD⟩ := hdvd
  have := h3 D
  set M : ℤ := (T.card : ℤ) * B.card * ((B.card : ℤ) - 1) with hM
  set ab : ℤ := (A.card : ℤ) * B.card with hab
  have e1 : M + x = ab * D := hD
  have hsq : (0 : ℤ) ≤ ab ^ 2 := sq_nonneg _
  have key : ab ^ 2 * (2 * ab * D - M) ≤ ab ^ 2 * (((A + B).card : ℤ) * D * (D + 1)) :=
    mul_le_mul_of_nonneg_left (by simpa [hab, mul_assoc, mul_comm, mul_left_comm] using this) hsq
  have lhs : (A.card : ℤ) ^ 2 * (B.card : ℤ) ^ 2 * (M + 2 * x) = ab ^ 2 * (2 * ab * D - M) := by
    rw [hab]; linear_combination (2 * (A.card : ℤ) ^ 2 * (B.card : ℤ) ^ 2) * e1
  have rhs : ((A + B).card : ℤ) * (M + x) * (M + x + ab) =
      ab ^ 2 * (((A + B).card : ℤ) * D * (D + 1)) := by
    rw [e1]; ring
  rw [lhs, rhs]; exact key

/-- **Corollary for Case 3** ((iii′) at `d = |B| − 1`): `|T| ≥ 2|A| − |A + B|` when `|B| ≥ 2`. With
`|A + B| = |A| + |B|` this is `|T| ≥ |A| − |B|`: it contains (48) and excludes `|T| = |A| − |B| − 1`, the case
closed in the source by (49) and (iii). -/
theorem t_ge (A B T : Finset G) (hT : ∀ d, d ∉ T → (B.filter (fun b => d + b ∈ A)).card ≤ 1)
    (hB : 2 ≤ B.card) : 2 * (A.card : ℤ) - (A + B).card ≤ T.card := by
  obtain ⟨-, -, h3⟩ := thm31_k1 A B T hT
  have h := h3 ((B.card : ℤ) - 1)
  have hb : (2 : ℤ) ≤ B.card := by exact_mod_cast hB
  have hpos : (0 : ℤ) < (B.card : ℤ) * ((B.card : ℤ) - 1) := by nlinarith
  have : (B.card : ℤ) * ((B.card : ℤ) - 1) * (2 * (A.card : ℤ) - (A + B).card) ≤
      (B.card : ℤ) * ((B.card : ℤ) - 1) * T.card := by
    nlinarith
  exact le_of_mul_le_mul_left this hpos

end BridgePlan.Cited.G41
