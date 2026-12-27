import P.Bridge.HalfB.Translate
import P.Bridge.HalfB.Defs

/-!
# Block `HalfB`: changed trios (Definition and Lemma w8b-changed)

w8b-s4.tex, Definition w8b-changed and Lemma w8b-changed, for a configuration `K` with `q = 1` and a
cut `N` (`QCut`: the facts of a clean cut used here). With `s = ⌊p/8⌋` and
`f(x) = x` (`x ≤ s`), `x + 1` (`s < x`, core), `x + 2` (high, `16(L − x) ≤ N`):
`X^Δ = {s + 1} ∪ f(X)`, without `0` when `X ∈ Δ` (`chg`). This is the text's
`X_lo ∪ {s+1} ∪ (X_up + 1) ∪ (X_hi + 2)`.
* `card_chg`: `|X^Δ| = |X| + 1 − 𝟏_{X ∈ Δ}`.
* `chg_inj`: `X ↦ X^Δ` is injective (a recovery map not depending on the side).
* `avoid5`: no `a + b + c ≡ 5` when the three least elements add up to at least `6` (Lemma (a)).
* `contact_chg`: Lemma (b), contacts survive (reader's finding 5: only `z₁ = o(p) < s` is used).
* `shape_chg`, `int_chg`: the hypotheses of Lemma w8b-cover.
-/

open Finset

namespace BridgePlan.HalfB.Qone

variable {p : ℕ}

/-- The facts of a clean cut used for `q = 1`. -/
structure QCut (K : Config p) (N : ℤ) : Prop where
  big : 1000000 ≤ p
  N_pos : 0 < N
  Np : 64 * N ≤ p
  L_lo : ∀ i, 32 * K.L i + N ≥ 16 * p
  L_hi : ∀ i, 32 * K.L i ≤ 16 * p + N
  core : ∀ i, ∀ x ∈ K.S i, N < 16 * (K.L i - x) → 64 * x ≤ 16 * p + N
  full : ∀ i, ∀ x : ℤ, (p : ℤ) ≤ 1000 * x → 1000 * x ≤ 249 * p → x ∈ K.S i
  q1 : K.q = 1
  N64 : 64 ≤ N
  fullN : ∀ i, ∀ x : ℤ, N ≤ x → 1000 * x ≤ 249 * p → x ∈ K.S i

variable (K : Config p) (N : ℤ)

/-- The shift map. -/
def ff (i : Fin 3) (x : ℤ) : ℤ :=
  if x ≤ (p : ℤ) / 8 then x else if 16 * (K.L i - x) ≤ N then x + 2 else x + 1

/-- The changed set `X^Δ` (`del`: `X ∈ Δ`). -/
def chg (i : Fin 3) (del : Bool) : Finset ℤ :=
  if del then (insert ((p : ℤ) / 8 + 1) ((K.S i).image (ff K N i))).erase 0
  else insert ((p : ℤ) / 8 + 1) ((K.S i).image (ff K N i))

/-- The recovery map. -/
def gg (p y : ℤ) : ℤ := if y ≤ p / 8 then y else if 8 * y ≤ 3 * p then y - 1 else y - 2

variable {K N}

/-- The three kinds of points. -/
theorem ff_cases (hQ : QCut K N) (i : Fin 3) {x : ℤ} (hx : x ∈ K.S i) :
    (x ≤ (p : ℤ) / 8 ∧ ff K N i x = x) ∨
    ((p : ℤ) / 8 < x ∧ 64 * x ≤ 16 * p + N ∧ ff K N i x = x + 1) ∨
    (16 * (K.L i - x) ≤ N ∧ (p : ℤ) / 8 < x ∧ ff K N i x = x + 2) := by
  have hl := hQ.L_lo i; have hNp := hQ.Np; have hN := hQ.N_pos
  unfold ff
  by_cases h1 : x ≤ (p : ℤ) / 8
  · left; exact ⟨h1, by rw [if_pos h1]⟩
  · rw [if_neg h1]
    by_cases h2 : 16 * (K.L i - x) ≤ N
    · right; right; exact ⟨h2, by omega, by rw [if_pos h2]⟩
    · right; left
      exact ⟨by omega, hQ.core i x hx (by omega), by rw [if_neg h2]⟩

theorem sub_S (i : Fin 3) {x : ℤ} (hx : x ∈ K.S i) : 0 ≤ x ∧ x ≤ K.L i := by
  have := K.sub i hx; rw [mem_Icc] at this; exact this

/-- Recovery. -/
theorem gg_ff (hQ : QCut K N) (i : Fin 3) {x : ℤ} (hx : x ∈ K.S i) : gg p (ff K N i x) = x := by
  have hl := hQ.L_lo i; have hNp := hQ.Np; have hN := hQ.N_pos; have hb := hQ.big
  have hs := sub_S i hx
  unfold gg
  rcases ff_cases hQ i hx with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> rw [e]
  · rw [if_pos h1]
  · rw [if_neg (by omega), if_pos (by omega)]; ring
  · rw [if_neg (by omega), if_neg (by omega)]; ring

theorem ff_inj (hQ : QCut K N) (i : Fin 3) : Set.InjOn (ff K N i) (K.S i) := by
  intro x hx y hy h
  have := gg_ff hQ i hx; rw [h, gg_ff hQ i hy] at this; exact this.symm

theorem ff_ne (hQ : QCut K N) (i : Fin 3) {x : ℤ} (hx : x ∈ K.S i) : ff K N i x ≠ (p : ℤ) / 8 + 1 := by
  have hl := hQ.L_lo i; have hNp := hQ.Np; have hN := hQ.N_pos; have hb := hQ.big
  rcases ff_cases hQ i hx with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> rw [e] <;> omega

theorem ff_zero (hQ : QCut K N) (i : Fin 3) : ff K N i 0 = 0 := by
  unfold ff; rw [if_pos (by have := hQ.big; omega)]

/-- **Lemma w8b-changed (a)**, sizes. -/
theorem card_chg (hQ : QCut K N) (i : Fin 3) (del : Bool) :
    ((chg K N i del).card : ℤ) = (K.S i).card + 1 - (if del then 1 else 0) := by
  have hnot : (p : ℤ) / 8 + 1 ∉ (K.S i).image (ff K N i) := by
    simp only [mem_image, not_exists, not_and]
    intro x hx; exact ff_ne hQ i hx
  have hc : (insert ((p : ℤ) / 8 + 1) ((K.S i).image (ff K N i))).card = (K.S i).card + 1 := by
    rw [card_insert_of_notMem hnot, card_image_of_injOn (ff_inj hQ i)]
  have h0 : (0 : ℤ) ∈ insert ((p : ℤ) / 8 + 1) ((K.S i).image (ff K N i)) :=
    mem_insert_of_mem (mem_image.2 ⟨0, K.zero_mem i, ff_zero hQ i⟩)
  unfold chg
  cases del
  · simp only [Bool.false_eq_true, if_false]; rw [hc]; push_cast; ring
  · simp only [if_true]; rw [card_erase_of_mem h0, hc]; push_cast; omega

/-- Membership in a changed set. -/
theorem mem_chg {i : Fin 3} {del : Bool} {a : ℤ} :
    a ∈ chg K N i del ↔ (del = true → a ≠ 0) ∧
      (a = (p : ℤ) / 8 + 1 ∨ ∃ x ∈ K.S i, ff K N i x = a) := by
  unfold chg
  cases del <;> simp [mem_insert, mem_image, mem_erase]

/-- **Injectivity** (for fixed membership in `Δ`). -/
theorem chg_inj (hQ : QCut K N) {i j : Fin 3} {del : Bool} (h : chg K N i del = chg K N j del) :
    K.S i = K.S j := by
  have key : ∀ {i j : Fin 3}, chg K N i del = chg K N j del → K.S i ⊆ K.S j := by
    intro i j h x hx
    by_cases hx0 : x = 0
    · subst hx0; exact K.zero_mem j
    · have hne : ff K N i x ≠ 0 := by
        intro e; have := gg_ff hQ i hx; rw [e] at this; simp [gg] at this; exact hx0 this.symm
      have : ff K N i x ∈ chg K N j del := by
        rw [← h, mem_chg]; exact ⟨fun _ => hne, Or.inr ⟨x, hx, rfl⟩⟩
      rw [mem_chg] at this
      rcases this.2 with e | ⟨y, hy, e⟩
      · exact absurd e (ff_ne hQ i hx)
      · have := gg_ff hQ j hy; rw [e, gg_ff hQ i hx] at this; exact this ▸ hy
  exact Subset.antisymm (key h) (key h.symm)

end BridgePlan.HalfB.Qone
