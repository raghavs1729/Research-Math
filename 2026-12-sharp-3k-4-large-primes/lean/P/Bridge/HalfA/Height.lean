import P.Bridge.HalfA.Dense

/-!
# The index-three height (LIMITFORMS l.65–67)

Two sides `i+1, i+2` of a lifted extremal failure whose upper deficits `v = L − s` have residues
`0` or `λ ≢ 0 (mod 3)` only, with no `λ`-deficit at most `D_i`: with `kλ ≡ p (mod 3)`, `k ∈ {1, 2}`,
the height `v ↦ kv − p·[v ≡ λ]` is a Freiman isomorphism of the pair into `ℤ`, contradicting 1.5(b)
(block B1's `no_integer_iso`, taken as the hypothesis `NoIntIsoStmt`).
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

/-- Block B1's statement 1.5(b) `no_integer_iso`, as a `Prop`. -/
def NoIntIsoStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → 1 ≤ trioR A B C →
    ∀ f g : ZMod p → ℤ, Set.InjOn f B → Set.InjOn g C →
      ¬ (∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, (x + y = x' + y' ↔ f x + g y = f x' + g y'))

/-- The height. -/
def hgt (p : ℕ) (k lam v : ℤ) : ℤ := k * v - p * (if v % 3 = lam % 3 then 1 else 0)

theorem ind_cases (lam v : ℤ) (hv : v % 3 = 0 ∨ v % 3 = lam % 3) (hlam : lam % 3 ≠ 0) :
    ((if v % 3 = lam % 3 then (1 : ℤ) else 0) = 0 ∧ v % 3 = 0) ∨
    ((if v % 3 = lam % 3 then (1 : ℤ) else 0) = 1 ∧ v % 3 = lam % 3) := by
  split_ifs with h
  · right; exact ⟨rfl, h⟩
  · left; exact ⟨rfl, by omega⟩

set_option maxHeartbeats 2000000 in
/-- **The height respects sums modulo `p`**. -/
theorem hgt_iso (p : ℕ) (k lam : ℤ) (hlam : lam % 3 ≠ 0) (hk : k = 1 ∨ k = 2)
    (hkp : (k * lam - p) % 3 = 0) (hpodd : (p : ℤ) % 2 = 1) (Dm : ℤ) (x y x' y' : ℤ)
    (rx : x % 3 = 0 ∨ x % 3 = lam % 3) (ry : y % 3 = 0 ∨ y % 3 = lam % 3)
    (rx' : x' % 3 = 0 ∨ x' % 3 = lam % 3) (ry' : y' % 3 = 0 ∨ y' % 3 = lam % 3)
    (sx : x ≤ Dm → x % 3 = 0) (sy : y ≤ Dm → y % 3 = 0) (sx' : x' ≤ Dm → x' % 3 = 0)
    (sy' : y' ≤ Dm → y' % 3 = 0) (px : 0 ≤ x) (py : 0 ≤ y) (px' : 0 ≤ x') (py' : 0 ≤ y')
    (hsum : x + y ≤ p + Dm ∧ x' + y' ≤ p + Dm) (hDm : Dm < p) :
    ((p : ℤ) ∣ (x + y) - (x' + y') ↔ hgt p k lam x + hgt p k lam y = hgt p k lam x' + hgt p k lam y') := by
  unfold hgt
  have cx := ind_cases lam x rx hlam; have cy := ind_cases lam y ry hlam
  have cx' := ind_cases lam x' rx' hlam; have cy' := ind_cases lam y' ry' hlam
  generalize (if x % 3 = lam % 3 then (1 : ℤ) else 0) = ix at *
  generalize (if y % 3 = lam % 3 then (1 : ℤ) else 0) = iy at *
  generalize (if x' % 3 = lam % 3 then (1 : ℤ) else 0) = ix' at *
  generalize (if y' % 3 = lam % 3 then (1 : ℤ) else 0) = iy' at *
  have hl : lam % 3 = 1 ∨ lam % 3 = 2 := by omega
  constructor
  · rintro ⟨m, hm⟩
    have hm1 : m = -1 ∨ m = 0 ∨ m = 1 := by
      have hp0 : (0 : ℤ) < p := by omega
      have h1 : -2 < m := by nlinarith
      have h2 : m < 2 := by nlinarith
      omega
    rcases hm1 with rfl | rfl | rfl <;> rcases hk with rfl | rfl <;>
      rcases cx with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases cy with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rcases cx' with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> rcases cy' with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;>
      subst a1 a2 a3 a4 <;> omega
  · intro h
    rcases hk with rfl | rfl <;>
      rcases cx with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases cy with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rcases cx' with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> rcases cy' with ⟨a4, b4⟩ | ⟨a4, b4⟩ <;>
      subst a1 a2 a3 a4 <;>
      first
      | exact ⟨0, by omega⟩
      | exact ⟨1, by omega⟩
      | exact ⟨-1, by omega⟩
      | exact ⟨2, by omega⟩
      | exact ⟨-2, by omega⟩
      | (exfalso; omega)

theorem extremal_at {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Extremal A B C) (i : Fin 3) :
    Extremal (side A B C i) (side A B C (i + 1)) (side A B C (i + 2)) ∧
      trioR (side A B C i) (side A B C (i + 1)) (side A B C (i + 2)) = trioR A B C := by
  fin_cases i
  · exact ⟨by simpa [side] using h, by simp [side]⟩
  · exact ⟨by simpa [side] using extremal_rot h, by simp [side, trioR]; ring⟩
  · exact ⟨by simpa [side] using extremal_rot (extremal_rot h), by simp [side, trioR]; ring⟩

/-- **The index-three height contradiction** (LIMITFORMS l.65–67). -/
theorem index_three_height (hni : NoIntIsoStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 1 ≤ trioR A B C)
    (i : Fin 3) (k lam : ℤ) (hlam : lam % 3 ≠ 0) (hk : k = 1 ∨ k = 2) (hkp : (k * lam - p) % 3 = 0)
    (hres : ∀ j, j ≠ i → ∀ s ∈ c.S j, (c.L j - s) % 3 = 0 ∨ (c.L j - s) % 3 = lam % 3)
    (hsmall : ∀ j, j ≠ i → ∀ s ∈ c.S j, c.L j - s ≤ c.D i → (c.L j - s) % 3 = 0) : False := by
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
  have hcard := c.card_of_lift hc
  obtain ⟨d, hd, t, hX, -⟩ := hc
  have hDi := c.D_eq i
  have hLlt := c.L_lt
  have hLn := c.L_nonneg'
  obtain ⟨d1, d2, d12⟩ := LiftCfg.distinct3 i
  -- the height functions on the two sides
  have huniq : ∀ j, ∀ s ∈ c.S j, ∀ s' ∈ c.S j, d * (s : ZMod p) + t j = d * (s' : ZMod p) + t j → s = s' := by
    intro j s hs s' hs' h
    have h1 : (s : ZMod p) = s' := mul_left_cancel₀ hd (add_right_cancel h)
    rw [ZMod.intCast_eq_intCast_iff'] at h1
    have := c.sub j s hs; have := c.sub j s' hs'; have := hLlt j
    rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1
  classical
  let f : Fin 3 → ZMod p → ℤ := fun j a =>
    if h : ∃ s ∈ c.S j, d * (s : ZMod p) + t j = a then hgt p k lam (c.L j - h.choose) else 0
  have hf : ∀ j, ∀ s ∈ c.S j, f j (d * (s : ZMod p) + t j) = hgt p k lam (c.L j - s) := by
    intro j s hs
    have hex : ∃ s' ∈ c.S j, d * (s' : ZMod p) + t j = d * (s : ZMod p) + t j := ⟨s, hs, rfl⟩
    simp only [f, dif_pos hex]
    have := hex.choose_spec
    rw [huniq j _ this.1 s hs this.2]
  -- the key equivalence for deficits on the two sides
  have key : ∀ s1 ∈ c.S (i + 1), ∀ s1' ∈ c.S (i + 1), ∀ s2 ∈ c.S (i + 2), ∀ s2' ∈ c.S (i + 2),
      ((p : ℤ) ∣ ((c.L (i + 1) - s1) + (c.L (i + 2) - s2)) - ((c.L (i + 1) - s1') + (c.L (i + 2) - s2')) ↔
        hgt p k lam (c.L (i + 1) - s1) + hgt p k lam (c.L (i + 2) - s2) =
          hgt p k lam (c.L (i + 1) - s1') + hgt p k lam (c.L (i + 2) - s2')) := by
    intro s1 h1 s1' h1' s2 h2 s2' h2'
    have b1 := c.sub _ s1 h1; have b1' := c.sub _ s1' h1'; have b2 := c.sub _ s2 h2
    have b2' := c.sub _ s2' h2'
    exact hgt_iso p k lam hlam hk hkp hpodd (c.D i) _ _ _ _
      (hres _ d1.symm _ h1) (hres _ d2.symm _ h2) (hres _ d1.symm _ h1') (hres _ d2.symm _ h2')
      (hsmall _ d1.symm _ h1) (hsmall _ d2.symm _ h2) (hsmall _ d1.symm _ h1') (hsmall _ d2.symm _ h2')
      (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
      (by have := hLlt (i + 1); have := hLlt (i + 2); omega)
  apply hni p _ _ _ hE' (by rw [hr']; exact hr) (f (i + 1)) (f (i + 2))
  · -- injectivity on side `i+1`
    intro a ha a' ha' heq
    rw [hX (i + 1)] at ha ha'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ha; obtain ⟨s', hs', rfl⟩ := mem_image.1 ha'
    rw [hf _ s hs, hf _ s' hs'] at heq
    have z2 := c.L_mem (i + 2)
    have := (key s hs s' hs' _ z2 _ z2).2 (by rw [heq])
    obtain ⟨m, hm⟩ := this
    have b := c.sub _ s hs; have b' := c.sub _ s' hs'; have := hLlt (i + 1)
    have : m = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    subst this
    have hss : s = s' := by omega
    rw [hss]
  · intro a ha a' ha' heq
    rw [hX (i + 2)] at ha ha'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ha; obtain ⟨s', hs', rfl⟩ := mem_image.1 ha'
    rw [hf _ s hs, hf _ s' hs'] at heq
    have z1 := c.L_mem (i + 1)
    have := (key _ z1 _ z1 s hs s' hs').2 (by rw [heq])
    obtain ⟨m, hm⟩ := this
    have b := c.sub _ s hs; have b' := c.sub _ s' hs'; have := hLlt (i + 2)
    have : m = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    subst this
    have hss : s = s' := by omega
    rw [hss]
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
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have : ((s1 + s2 : ℤ) : ZMod p) = ((s1' + s2' : ℤ) : ZMod p) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact ⟨m, by linarith⟩
      push_cast at this
      linear_combination d * this

end BridgePlan.HalfA
