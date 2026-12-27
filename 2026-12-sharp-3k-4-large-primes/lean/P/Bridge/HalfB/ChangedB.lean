import P.Bridge.HalfB.Changed

/-!
# Block `HalfB`: Lemma w8b-changed (a) avoidance, (b), and the hypotheses of Lemma w8b-cover

* `kind`: the four kinds of elements of `X^Δ` (low, `s + 1`, middle `x + 1`, high `x + 2`).
* `avoid5`: `5 ∉ A^Δ + B^Δ + C^Δ` (residues) when the low elements of the three sets are at least
  `n_A, n_B, n_C` with `n_A + n_B + n_C ≥ 6` (Lemma w8b-changed (a)).
* `contact_chg`: Lemma w8b-changed (b).
* `shape_chg`, `int_chg`, `mid_chg`: the hypotheses of Lemma w8b-cover.
-/

open Finset

namespace BridgePlan.HalfB.Qone

variable {p : ℕ} {K : Config p} {N : ℤ}

/-- The four kinds of elements of a changed set. -/
theorem kind (hQ : QCut K N) {i : Fin 3} {del : Bool} {a : ℤ} (ha : a ∈ chg K N i del) :
    a = (p : ℤ) / 8 + 1 ∨
    (a ∈ K.S i ∧ 0 ≤ a ∧ a ≤ (p : ℤ) / 8 ∧ (del = true → a ≠ 0)) ∨
    (∃ x ∈ K.S i, a = x + 1 ∧ (p : ℤ) / 8 < x ∧ 64 * x ≤ 16 * p + N) ∨
    (∃ x ∈ K.S i, a = x + 2 ∧ 16 * (K.L i - x) ≤ N ∧ x ≤ K.L i) := by
  rw [mem_chg] at ha
  obtain ⟨hd, h | ⟨x, hx, rfl⟩⟩ := ha
  · left; exact h
  · have hs := sub_S i hx
    rcases ff_cases hQ i hx with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;> rw [e]
    · right; left; exact ⟨hx, hs.1, h1, fun h => by rw [← e]; exact hd h⟩
    · right; right; left; exact ⟨x, hx, rfl, h1, h2⟩
    · right; right; right; exact ⟨x, hx, rfl, h1, hs.2⟩

/-- **Lemma w8b-changed (a)**, avoidance of `5`. -/
theorem avoid5 (hQ : QCut K N) (del : Fin 3 → Bool) (n : Fin 3 → ℤ)
    (hn : ∀ i, ∀ a ∈ K.S i, 0 ≤ a → a ≤ (p : ℤ) / 8 → (del i = true → a ≠ 0) → n i ≤ a)
    (h6 : 6 ≤ n 0 + n 1 + n 2) :
    ∀ a ∈ chg K N 0 (del 0), ∀ b ∈ chg K N 1 (del 1), ∀ c ∈ chg K N 2 (del 2),
      ¬ ((p : ℤ) ∣ a + b + c - 5) := by
  intro a ha b hb c hc ⟨k, hk⟩
  have hb0 := hQ.big; have hN := hQ.N_pos; have hNp := hQ.Np
  have l0 := hQ.L_lo 0; have l1 := hQ.L_lo 1; have l2 := hQ.L_lo 2
  have u0 := hQ.L_hi 0; have u1 := hQ.L_hi 1; have u2 := hQ.L_hi 2
  have av := K.avoid
  rw [hQ.q1] at av
  -- bounds on the elements
  have bd : ∀ {i : Fin 3} {del : Bool} {a : ℤ}, a ∈ chg K N i del → 0 ≤ a ∧ a ≤ K.L i + 2 := by
    intro i del a ha
    have := hQ.L_lo i
    rcases kind hQ ha with h | ⟨-, h1, h2, -⟩ | ⟨x, hx, rfl, h1, h2⟩ | ⟨x, hx, rfl, h1, h2⟩
    · omega
    · omega
    · have := sub_S i hx; omega
    · have := sub_S i hx; omega
  have ba := bd ha; have bb := bd hb; have bc := bd hc
  have hk01 : k = 0 ∨ k = 1 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (p : ℤ) * k ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · left; exact h
    · rcases (show k = 1 ∨ 2 ≤ k by omega) with h' | h'
      · right; exact h'
      · have : (p : ℤ) * 2 ≤ p * k := mul_le_mul_of_nonneg_left h' (by positivity)
        omega
  have n0 := hn 0; have n1 := hn 1; have n2 := hn 2
  rcases hk01 with rfl | rfl
  · simp only [mul_zero] at hk
    rcases kind hQ ha with h | ⟨ha', h1, h2, h3⟩ | ⟨x, hx, rfl, h1, h2⟩ | ⟨x, hx, rfl, h1, h2⟩ <;>
      try omega
    rcases kind hQ hb with h | ⟨hb', h1', h2', h3'⟩ | ⟨y, hy, rfl, h1', h2'⟩ | ⟨y, hy, rfl, h1', h2'⟩ <;>
      try omega
    rcases kind hQ hc with h | ⟨hc', h1'', h2'', h3''⟩ | ⟨z, hz, rfl, h1'', h2''⟩ |
      ⟨z, hz, rfl, h1'', h2''⟩ <;> try omega
    have := n0 a ha' h1 h2 h3; have := n1 b hb' h1' h2' h3'; have := n2 c hc' h1'' h2'' h3''
    omega
  · simp only [mul_one] at hk
    rcases kind hQ ha with h | ⟨ha', h1, h2, h3⟩ | ⟨x, hx, rfl, h1, h2⟩ | ⟨x, hx, rfl, h1, h2⟩ <;>
    rcases kind hQ hb with h' | ⟨hb', h1', h2', h3'⟩ | ⟨y, hy, rfl, h1', h2'⟩ | ⟨y, hy, rfl, h1', h2'⟩ <;>
    rcases kind hQ hc with h'' | ⟨hc', h1'', h2'', h3''⟩ | ⟨z, hz, rfl, h1'', h2''⟩ |
      ⟨z, hz, rfl, h1'', h2''⟩ <;>
    first
    | omega
    | exact av _ hx _ hy _ hz ⟨1, by omega⟩
    | exact av _ hx _ hy _ hc' ⟨1, by omega⟩
    | exact av _ hx _ hb' _ hz ⟨1, by omega⟩
    | exact av _ ha' _ hy _ hz ⟨1, by omega⟩

/-- **Lemma w8b-changed (b)**: a contact survives. -/
theorem contact_chg (hQ : QCut K N) {Y Z : Fin 3} {dY dZ : Bool} {y0 z0 y1 z1 : ℤ}
    (hy0 : y0 ∈ K.S Y) (hz0 : z0 ∈ K.S Z) (hy1 : y1 ∈ K.S Y) (hz1 : z1 ∈ K.S Z)
    (cy0 : N < 16 * (K.L Y - y0)) (cz0 : N < 16 * (K.L Z - z0)) (hy1h : 16 * (K.L Y - y1) ≤ N)
    (cz1 : N < 16 * (K.L Z - z1)) (hs : y0 + z0 = y1 + z1) (hz1d : dZ = true → z1 ≠ 0) :
    y0 + 1 ∈ chg K N Y dY ∧ z0 + 1 ∈ chg K N Z dZ ∧ y1 + 2 ∈ chg K N Y dY ∧ z1 ∈ chg K N Z dZ ∧
      8 * (y0 + 1) ≤ 3 * p ∧ 8 * (z0 + 1) ≤ 3 * p ∧ 3 * p < 8 * (y1 + 2) ∧ 8 * z1 ≤ 3 * p := by
  have hb0 := hQ.big; have hN := hQ.N_pos; have hNp := hQ.Np
  have lY := hQ.L_lo Y; have uY := hQ.L_hi Y; have lZ := hQ.L_lo Z
  have my0 := hQ.core Y y0 hy0 cy0; have mz0 := hQ.core Z z0 hz0 cz0
  have mz1 := hQ.core Z z1 hz1 cz1
  have sy0 := sub_S Y hy0; have sz0 := sub_S Z hz0; have sy1 := sub_S Y hy1
  have sz1 := sub_S Z hz1
  have ey0 : ff K N Y y0 = y0 + 1 := by unfold ff; rw [if_neg (by omega), if_neg (by omega)]
  have ez0 : ff K N Z z0 = z0 + 1 := by unfold ff; rw [if_neg (by omega), if_neg (by omega)]
  have ey1 : ff K N Y y1 = y1 + 2 := by unfold ff; rw [if_neg (by omega), if_pos hy1h]
  have ez1 : ff K N Z z1 = z1 := by unfold ff; rw [if_pos (by omega)]
  refine ⟨mem_chg.2 ⟨fun _ => by omega, Or.inr ⟨y0, hy0, ey0⟩⟩,
    mem_chg.2 ⟨fun _ => by omega, Or.inr ⟨z0, hz0, ez0⟩⟩,
    mem_chg.2 ⟨fun _ => by omega, Or.inr ⟨y1, hy1, ey1⟩⟩,
    mem_chg.2 ⟨hz1d, Or.inr ⟨z1, hz1, ez1⟩⟩, by omega, by omega, by omega, by omega⟩

/-- The shape of a changed set (Lemma w8b-cover). -/
theorem shape_chg (hQ : QCut K N) (i : Fin 3) (del : Bool) : Cover.Shape p (chg K N i del) := by
  intro a ha
  have hb0 := hQ.big; have hN := hQ.N_pos; have hNp := hQ.Np
  have l := hQ.L_lo i; have u := hQ.L_hi i
  rcases kind hQ ha with h | ⟨-, h1, h2, -⟩ | ⟨x, hx, rfl, h1, h2⟩ | ⟨x, hx, rfl, h1, h2⟩
  · left; omega
  · left; omega
  · left; omega
  · right; omega

/-- The full interval of a changed set (Lemma w8b-cover). -/
theorem int_chg (hQ : QCut K N) (i : Fin 3) (del : Bool) :
    ∀ x : ℤ, 2 * (p : ℤ) ≤ 100 * x → 100 * x ≤ 23 * p → x ∈ chg K N i del := by
  intro x h1 h2
  have hb0 := hQ.big; have hN := hQ.N_pos; have hNp := hQ.Np
  have l := hQ.L_lo i
  rw [mem_chg]
  refine ⟨fun _ => by omega, ?_⟩
  rcases lt_trichotomy x ((p : ℤ) / 8 + 1) with h | h | h
  · right; refine ⟨x, hQ.full i x (by omega) (by omega), ?_⟩
    unfold ff; rw [if_pos (by omega)]
  · left; exact h
  · right; refine ⟨x - 1, hQ.full i (x - 1) (by omega) (by omega), ?_⟩
    unfold ff; rw [if_neg (by omega), if_neg (by omega)]; ring

theorem mid_chg (hQ : QCut K N) (i : Fin 3) (del : Bool) : (p : ℤ) / 8 ∈ chg K N i del :=
  int_chg hQ i del _ (by have := hQ.big; omega) (by have := hQ.big; omega)

/-- `L + 2` is the largest element. -/
theorem top_chg (hQ : QCut K N) (i : Fin 3) (del : Bool) : K.L i + 2 ∈ chg K N i del := by
  have hb0 := hQ.big; have hN := hQ.N_pos; have hNp := hQ.Np; have l := hQ.L_lo i
  rw [mem_chg]
  refine ⟨fun _ => by omega, Or.inr ⟨K.L i, K.L_mem i, ?_⟩⟩
  unfold ff; rw [if_neg (by omega), if_pos (by omega)]

theorem zero_chg (i : Fin 3) : (0 : ℤ) ∈ chg K N i false := by
  unfold chg; simp only [Bool.false_eq_true, if_false]
  exact mem_insert_of_mem (mem_image.2 ⟨0, K.zero_mem i, by unfold ff; rw [if_pos (by positivity)]⟩)

theorem le_chg (hQ : QCut K N) {i : Fin 3} {del : Bool} {a : ℤ} (ha : a ∈ chg K N i del) :
    0 ≤ a ∧ a ≤ K.L i + 2 := by
  have := hQ.L_lo i; have hb0 := hQ.big; have hNp := hQ.Np; have hN := hQ.N_pos
  rcases kind hQ ha with h | ⟨-, h1, h2, -⟩ | ⟨x, hx, rfl, h1, h2⟩ | ⟨x, hx, rfl, h1, h2⟩
  · omega
  · omega
  · have := sub_S i hx; omega
  · have := sub_S i hx; omega

end BridgePlan.HalfB.Qone
