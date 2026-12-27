import P.Bridge.HalfA.Collide

-- ===== ExteriorHeight =====

/-!
# ENDPOINT X8: the exterior height (ENDPOINT l.69–71)

If every point of the two sides opposite `i` is low (`≤ α`) or high (`≥ L − β`), and the low-low, mixed
and high-high sum ranges are separated (`2α < L_min − β`, `L_max + α < 2L_min − 2β`, `2L_max − L_min + β < p`,
`L_max + α < p`), then the height `2s − p·[s high]` is a Freiman isomorphism of the pair, contradicting
`NoIntIsoStmt`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

open LowDensity

/-- The exterior height. -/
def ehgt (p : ℕ) (L β s : ℤ) : ℤ := 2 * s - p * (if L - β ≤ s then 1 else 0)

/-- **The height respects sums modulo `p`.** -/
theorem ehgt_iso (p : ℕ) (hp : (p : ℤ) % 2 = 1) {L₁ L₂ α β x y x' y' : ℤ}
    (hx : 0 ≤ x ∧ x ≤ L₁ ∧ (x ≤ α ∨ L₁ - β ≤ x)) (hx' : 0 ≤ x' ∧ x' ≤ L₁ ∧ (x' ≤ α ∨ L₁ - β ≤ x'))
    (hy : 0 ≤ y ∧ y ≤ L₂ ∧ (y ≤ α ∨ L₂ - β ≤ y)) (hy' : 0 ≤ y' ∧ y' ≤ L₂ ∧ (y' ≤ α ∨ L₂ - β ≤ y'))
    (hsep1 : α < L₁ - β ∧ α < L₂ - β) (h1 : 2 * α < min L₁ L₂ - β)
    (h2 : max L₁ L₂ + α < 2 * min L₁ L₂ - 2 * β) (h3 : 2 * max L₁ L₂ - min L₁ L₂ + β < p)
    (h4 : max L₁ L₂ + α < p) (h5 : L₁ + L₂ < 2 * p) :
    ((p : ℤ) ∣ (x + y) - (x' + y') ↔ ehgt p L₁ β x + ehgt p L₂ β y = ehgt p L₁ β x' + ehgt p L₂ β y') := by
  unfold ehgt
  have hm1 := min_le_left L₁ L₂; have hm2 := min_le_right L₁ L₂
  have hM1 := le_max_left L₁ L₂; have hM2 := le_max_right L₁ L₂
  have cx : (if L₁ - β ≤ x then (1 : ℤ) else 0) = 0 ∧ x ≤ α ∨ (if L₁ - β ≤ x then (1 : ℤ) else 0) = 1 ∧ L₁ - β ≤ x := by
    split_ifs with h
    · right; exact ⟨rfl, h⟩
    · left; exact ⟨rfl, by rcases hx.2.2 with h' | h' <;> [exact h'; exact absurd h' h]⟩
  have cx' : (if L₁ - β ≤ x' then (1 : ℤ) else 0) = 0 ∧ x' ≤ α ∨ (if L₁ - β ≤ x' then (1 : ℤ) else 0) = 1 ∧ L₁ - β ≤ x' := by
    split_ifs with h
    · right; exact ⟨rfl, h⟩
    · left; exact ⟨rfl, by rcases hx'.2.2 with h' | h' <;> [exact h'; exact absurd h' h]⟩
  have cy : (if L₂ - β ≤ y then (1 : ℤ) else 0) = 0 ∧ y ≤ α ∨ (if L₂ - β ≤ y then (1 : ℤ) else 0) = 1 ∧ L₂ - β ≤ y := by
    split_ifs with h
    · right; exact ⟨rfl, h⟩
    · left; exact ⟨rfl, by rcases hy.2.2 with h' | h' <;> [exact h'; exact absurd h' h]⟩
  have cy' : (if L₂ - β ≤ y' then (1 : ℤ) else 0) = 0 ∧ y' ≤ α ∨ (if L₂ - β ≤ y' then (1 : ℤ) else 0) = 1 ∧ L₂ - β ≤ y' := by
    split_ifs with h
    · right; exact ⟨rfl, h⟩
    · left; exact ⟨rfl, by rcases hy'.2.2 with h' | h' <;> [exact h'; exact absurd h' h]⟩
  generalize (if L₁ - β ≤ x then (1 : ℤ) else 0) = ix at *
  generalize (if L₁ - β ≤ x' then (1 : ℤ) else 0) = ix' at *
  generalize (if L₂ - β ≤ y then (1 : ℤ) else 0) = iy at *
  generalize (if L₂ - β ≤ y' then (1 : ℤ) else 0) = iy' at *
  constructor
  · rintro ⟨m, hm⟩
    have hp0 : (0 : ℤ) < p := by omega
    have hm1' : m = -1 ∨ m = 0 ∨ m = 1 := by
      have : -2 < m := by nlinarith
      have : m < 2 := by nlinarith
      omega
    rcases hm1' with rfl | rfl | rfl <;>
      rcases cx with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases cy with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rcases cx' with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> rcases cy' with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;>
      subst a1 a2 a3 a4 <;> omega
  · intro h
    rcases cx with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases cy with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rcases cx' with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> rcases cy' with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;>
      subst a1 a2 a3 a4 <;>
      first
      | exact ⟨0, by omega⟩
      | exact ⟨1, by omega⟩
      | exact ⟨-1, by omega⟩
      | (exfalso; omega)

/-- **The exterior height contradiction** (ENDPOINT l.71): low/high points on the two sides opposite `i`
with separated sum ranges contradict `NoIntIsoStmt`. -/
theorem exterior_height_false (hni : NoIntIsoStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 1 ≤ trioR A B C) (i : Fin 3)
    {α β : ℤ} (hloc : ∀ j, j ≠ i → ∀ s ∈ c.S j, s ≤ α ∨ c.L j - β ≤ s)
    (hsep1 : α < c.L (i + 1) - β ∧ α < c.L (i + 2) - β)
    (h1 : 2 * α < min (c.L (i + 1)) (c.L (i + 2)) - β)
    (h2 : max (c.L (i + 1)) (c.L (i + 2)) + α < 2 * min (c.L (i + 1)) (c.L (i + 2)) - 2 * β)
    (h3 : 2 * max (c.L (i + 1)) (c.L (i + 2)) - min (c.L (i + 1)) (c.L (i + 2)) + β < p)
    (h4 : max (c.L (i + 1)) (c.L (i + 2)) + α < p) : False := by
  have hrr := c.r_of_lift hc
  have hge := c.size_ge_of_lift hE hc
  have hp2 : p ≠ 2 := by
    intro hp2
    have h0 := hge 0; have h1 := hge 1; have h2 := hge 2
    unfold LiftCfg.r LiftCfg.sz at h0 h1 h2 hrr
    subst hp2; omega
  obtain ⟨kp, hkp'⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hpodd : (p : ℤ) % 2 = 1 := by omega
  obtain ⟨hE', hr'⟩ := extremal_at hE i
  obtain ⟨d1, d2, d12⟩ := LiftCfg.distinct3 i
  obtain ⟨d, hd, t, hX, -⟩ := hc
  have hLlt := c.L_lt
  have huniq : ∀ j, ∀ s ∈ c.S j, ∀ s' ∈ c.S j, d * (s : ZMod p) + t j = d * (s' : ZMod p) + t j → s = s' := by
    intro j s hs s' hs' h
    have h1 : (s : ZMod p) = s' := mul_left_cancel₀ hd (add_right_cancel h)
    rw [ZMod.intCast_eq_intCast_iff'] at h1
    have := c.sub j s hs; have := c.sub j s' hs'; have := hLlt j
    rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1
  classical
  let f : Fin 3 → ZMod p → ℤ := fun j a =>
    if h : ∃ s ∈ c.S j, d * (s : ZMod p) + t j = a then ehgt p (c.L j) β h.choose else 0
  have hf : ∀ j, ∀ s ∈ c.S j, f j (d * (s : ZMod p) + t j) = ehgt p (c.L j) β s := by
    intro j s hs
    have hex : ∃ s' ∈ c.S j, d * (s' : ZMod p) + t j = d * (s : ZMod p) + t j := ⟨s, hs, rfl⟩
    simp only [f, dif_pos hex]
    have := hex.choose_spec
    rw [huniq j _ this.1 s hs this.2]
  have hL12 : c.L (i + 1) + c.L (i + 2) < 2 * p := by have := hLlt (i + 1); have := hLlt (i + 2); omega
  have key : ∀ s1 ∈ c.S (i + 1), ∀ s1' ∈ c.S (i + 1), ∀ s2 ∈ c.S (i + 2), ∀ s2' ∈ c.S (i + 2),
      ((p : ℤ) ∣ (s1 + s2) - (s1' + s2') ↔
        ehgt p (c.L (i + 1)) β s1 + ehgt p (c.L (i + 2)) β s2 =
          ehgt p (c.L (i + 1)) β s1' + ehgt p (c.L (i + 2)) β s2') := by
    intro s1 h1' s1' h1'' s2 h2' s2' h2''
    have b1 := c.sub _ s1 h1'; have b1' := c.sub _ s1' h1''; have b2 := c.sub _ s2 h2'
    have b2' := c.sub _ s2' h2''
    exact ehgt_iso p hpodd ⟨b1.1, b1.2, hloc _ d1.symm _ h1'⟩ ⟨b1'.1, b1'.2, hloc _ d1.symm _ h1''⟩
      ⟨b2.1, b2.2, hloc _ d2.symm _ h2'⟩ ⟨b2'.1, b2'.2, hloc _ d2.symm _ h2''⟩ hsep1 h1 h2 h3 h4 hL12
  have hmono : ∀ j, ∀ s ∈ c.S j, ∀ s' ∈ c.S j, ehgt p (c.L j) β s = ehgt p (c.L j) β s' →
      (j = i + 1 ∨ j = i + 2) → s = s' := by
    intro j s hs s' hs' heq hj
    have bs := c.sub j s hs; have bs' := c.sub j s' hs'; have := hLlt j
    unfold ehgt at heq
    split_ifs at heq <;> omega
  apply hni p _ _ _ hE' (by rw [hr']; exact hr) (f (i + 1)) (f (i + 2))
  · intro a ha a' ha' heq
    rw [hX (i + 1)] at ha ha'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ha; obtain ⟨s', hs', rfl⟩ := mem_image.1 ha'
    rw [hf _ s hs, hf _ s' hs'] at heq
    rw [hmono _ s hs s' hs' heq (Or.inl rfl)]
  · intro a ha a' ha' heq
    rw [hX (i + 2)] at ha ha'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ha; obtain ⟨s', hs', rfl⟩ := mem_image.1 ha'
    rw [hf _ s hs, hf _ s' hs'] at heq
    rw [hmono _ s hs s' hs' heq (Or.inr rfl)]
  · intro a ha a' ha' b hb b' hb'
    rw [hX (i + 1)] at ha ha'; rw [hX (i + 2)] at hb hb'
    obtain ⟨s1, h1, rfl⟩ := mem_image.1 ha; obtain ⟨s1', h1', rfl⟩ := mem_image.1 ha'
    obtain ⟨s2, h2, rfl⟩ := mem_image.1 hb; obtain ⟨s2', h2', rfl⟩ := mem_image.1 hb'
    rw [hf _ s1 h1, hf _ s1' h1', hf _ s2 h2, hf _ s2' h2', ← key s1 h1 s1' h1' s2 h2 s2' h2']
    constructor
    · intro h
      have h' : d * ((s1 + s2 : ℤ) : ZMod p) = d * ((s1' + s2' : ℤ) : ZMod p) := by
        push_cast; linear_combination h
      have h'' := mul_left_cancel₀ hd h'
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h''
      obtain ⟨m, hm⟩ := h''
      exact ⟨-m, by linarith⟩
    · rintro ⟨m, hm⟩
      have : ((s1 + s2 : ℤ) : ZMod p) = ((s1' + s2' : ℤ) : ZMod p) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact ⟨-m, by linarith⟩
      push_cast at this
      linear_combination d * this

-- ===== IntegerThreeK =====

/-- **The integer `3k − 4` theorem** (G Theorem 1.1, arXiv:2402.15028v1; Freiman, Lev–Smeliansky, Stanchescu),
as a named statement in a safe form (`r ≤ min(|A|, |B|) − 4` covers the correction `δ`): if
`|A + B| = |A| + |B| + r` then `A` and `B` lie in progressions of one difference `d ≥ 1` with at most
`|A| + r + 1` and `|B| + r + 1` terms. -/
def IntThreeKStmt : Prop :=
  ∀ (A B : Finset ℤ), A.Nonempty → B.Nonempty → ∀ r : ℤ, ((A + B).card : ℤ) = A.card + B.card + r →
    r ≤ min (A.card : ℤ) B.card - 4 →
    ∃ d : ℤ, 1 ≤ d ∧ ∃ a₀ b₀ : ℤ, (∀ x ∈ A, ∃ k, 0 ≤ k ∧ k ≤ A.card + r ∧ x = a₀ + d * k) ∧
      (∀ y ∈ B, ∃ k, 0 ≤ k ∧ k ≤ B.card + r ∧ y = b₀ + d * k)

/-- **X7, the end of a set** (ENDPOINT l.65–67): `0 ∈ V`, `S` with two adjacent points, and
`|V − S| ≤ |V| + |S| + r` with `r ≤ min(|V|, |S|) − 4`: every point of `V` is at most `|V| + r`. -/
theorem ends_by (hG : IntThreeKStmt) {V S : Finset ℤ} (h0 : (0 : ℤ) ∈ V) {n₀ : ℤ} (hn₀ : n₀ ∈ S)
    (hn₁ : n₀ + 1 ∈ S) {r : ℤ} (hcard : ((V + S.image (fun s => -s)).card : ℤ) ≤ V.card + S.card + r)
    (hr : r ≤ min (V.card : ℤ) S.card - 4) : ∀ v ∈ V, v ≤ V.card + r := by
  classical
  set B := S.image (fun s => -s)
  have hB : (B.card : ℤ) = S.card := by rw [card_image_of_injective _ neg_injective]
  have hcard' : ((V + B).card : ℤ) ≤ V.card + S.card + r := hcard
  have hr' : ((V + B).card : ℤ) - V.card - B.card ≤ r := by rw [hB]; omega
  have hr'm : ((V + B).card : ℤ) - V.card - B.card ≤ min (V.card : ℤ) B.card - 4 := by
    rw [hB]; rw [hB] at hr'; omega
  obtain ⟨d, hd, a₀, b₀, hA, hBd⟩ := hG V B ⟨0, h0⟩ ⟨-n₀, mem_image.2 ⟨n₀, hn₀, rfl⟩⟩ _ (by ring) hr'm
  -- `d = 1` from the adjacent points of `S`
  obtain ⟨k₁, -, -, hk₁⟩ := hBd (-n₀) (mem_image.2 ⟨n₀, hn₀, rfl⟩)
  obtain ⟨k₂, -, -, hk₂⟩ := hBd (-(n₀ + 1)) (mem_image.2 ⟨n₀ + 1, hn₁, rfl⟩)
  have hd1 : d ∣ 1 := ⟨k₁ - k₂, by linarith⟩
  have hdeq : d = 1 := by have := Int.le_of_dvd one_pos hd1; omega
  subst hdeq
  obtain ⟨k₀, hk₀0, -, hk₀⟩ := hA 0 h0
  intro v hv
  obtain ⟨k, -, hk, hvk⟩ := hA v hv
  linarith

end BridgePlan.HalfA
