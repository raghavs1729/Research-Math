import P.Bridge.HalfB.Cover

/-!
# Block `HalfB`: Lemma w8b-cover, parts (a) and (b)

w8b-s4.tex, Lemma w8b-cover. With the index function `c` of a covering progression of difference `d`
(`c(u) − c(u') ≡ (u − u') d⁻¹`) and `ν ∈ {±1, ±2}` representing `d⁻¹`:
* `cover_one` (`ν = ε = ±1`): `c(u) − c(u') = ε (u − u')` on `U`; hence `|u − u'| ≤ ℓ − 1` (part (a)).
* `cover_two` (`ν = 2ε`): `c(u) − c(u') = ε (φ(u) − φ(u'))`, `φ(w) = 2w` for core points and
  `2w − p` for high points; hence `|φ(u) − φ(u')| ≤ ℓ − 1` and, for two sets with
  `ℓ_d(U) + ℓ_d(V) ≤ p − 1`, `φ(u) + φ(v) = φ(u') + φ(v')` whenever `u + v = u' + v'` (part (b)).
The sets are sets of integers in `[0, 0.26p] ∪ [0.49p, 0.52p]` containing `⌊p/8⌋`.
-/

open Finset LowDensity

namespace BridgePlan.HalfB.Cover

/-- `φ`: `2w` below `3p/8`, `2w − p` above. -/
def phi (p w : ℤ) : ℤ := if 8 * w ≤ 3 * p then 2 * w else 2 * w - p

/-- The shape of the sets: core points in `[0, 0.26p]`, high points in `[0.49p, 0.52p]`. -/
def Shape (p : ℤ) (U : Finset ℤ) : Prop :=
  ∀ u ∈ U, (0 ≤ u ∧ 100 * u ≤ 26 * p) ∨ (49 * p ≤ 100 * u ∧ 100 * u ≤ 52 * p)

/-- The index determined by a small congruence. -/
theorem index_eq {p a b : ℤ} (h : p ∣ a - b) (ha : |a| ≤ p / 2 + p / 100) (hb : |b| ≤ 2 * p / 5)
    (hp : 100 ≤ p) : a = b := by
  apply eq_of_dvd_small h
  have := abs_sub a b
  have h1 : p / 2 + p / 100 + 2 * p / 5 < p := by omega
  linarith

variable {p : ℕ}

/-- **Lemma w8b-cover (a)**, the index form. -/
theorem cover_one [Fact p.Prime] (hp : 10000 ≤ p) {L : ℤ} (hL : 2 * L ≤ p + 2 * ((p : ℤ) / 100))
    {U : Finset ℤ} (hU : Shape p U) (hu0 : (p : ℤ) / 8 ∈ U) {d : ZMod p} (c : ℤ → ℤ)
    (hc : ∀ u ∈ U, 0 ≤ c u ∧ c u ≤ L - 1)
    (hcong : ∀ u ∈ U, ∀ u' ∈ U, (((c u - c u' : ℤ)) : ZMod p) = ((u - u' : ℤ) : ZMod p) * d⁻¹)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hν : (ε : ZMod p) = d⁻¹) :
    ∀ u ∈ U, ∀ u' ∈ U, c u - c u' = ε * (u - u') := by
  have key : ∀ w ∈ U, c w - c ((p : ℤ) / 8) = ε * (w - (p : ℤ) / 8) := by
    intro w hw
    apply index_eq (p := p) _ _ _ (by omega)
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := hcong w hw _ hu0
      push_cast at this ⊢
      rw [this, ← hν]; ring
    · have a1 := hc w hw; have a2 := hc _ hu0
      rw [abs_le]; constructor <;> omega
    · rcases hε with rfl | rfl <;> rcases hU w hw with h | h <;> rw [abs_le] <;> constructor <;> omega
  intro u hu u' hu'
  have e1 := key u hu; have e2 := key u' hu'
  linear_combination e1 - e2

theorem phi_mod (p w : ℤ) : p ∣ phi p w - 2 * w := by
  unfold phi; split_ifs
  · simp
  · exact ⟨-1, by ring⟩

/-- **Lemma w8b-cover (b)**, the index form. -/
theorem cover_two [Fact p.Prime] (hp : 10000 ≤ p) {L : ℤ} (hL : 2 * L ≤ p + 2 * ((p : ℤ) / 100))
    {U : Finset ℤ} (hU : Shape p U) (hu0 : (p : ℤ) / 8 ∈ U) {d : ZMod p} (c : ℤ → ℤ)
    (hc : ∀ u ∈ U, 0 ≤ c u ∧ c u ≤ L - 1)
    (hcong : ∀ u ∈ U, ∀ u' ∈ U, (((c u - c u' : ℤ)) : ZMod p) = ((u - u' : ℤ) : ZMod p) * d⁻¹)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hν : ((2 * ε : ℤ) : ZMod p) = d⁻¹) :
    ∀ u ∈ U, ∀ u' ∈ U, c u - c u' = ε * (phi p u - phi p u') := by
  have hp8 : phi p ((p : ℤ) / 8) = 2 * ((p : ℤ) / 8) := by unfold phi; rw [if_pos (by omega)]
  have key : ∀ w ∈ U, c w - c ((p : ℤ) / 8) = ε * (phi p w - phi p ((p : ℤ) / 8)) := by
    intro w hw
    apply index_eq (p := p) _ _ _ (by omega)
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := hcong w hw _ hu0
      obtain ⟨k, hk⟩ := phi_mod p w
      have hk' : phi p w = 2 * w + p * k := by linarith
      rw [hk', hp8]
      push_cast at this hν ⊢
      rw [this, ← hν]
      simp only [ZMod.natCast_self, zero_mul, mul_zero, add_zero]; ring
    · have a1 := hc w hw; have a2 := hc _ hu0
      rw [abs_le]; constructor <;> omega
    · rw [hp8]
      unfold phi
      rcases hε with rfl | rfl <;> rcases hU w hw with h | h <;>
        [rw [if_pos (by omega)]; rw [if_neg (by omega)]; rw [if_pos (by omega)]; rw [if_neg (by omega)]] <;>
        rw [abs_le] <;> constructor <;> omega
  intro u hu u' hu'
  have e1 := key u hu; have e2 := key u' hu'
  linear_combination e1 - e2

/-- Part (a): lengths. -/
theorem len_one {L : ℤ} {U : Finset ℤ} {c : ℤ → ℤ} (hc : ∀ u ∈ U, 0 ≤ c u ∧ c u ≤ L - 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h : ∀ u ∈ U, ∀ u' ∈ U, c u - c u' = ε * (u - u')) :
    ∀ u ∈ U, ∀ u' ∈ U, u - u' ≤ L - 1 := by
  intro u hu u' hu'
  have e1 := h u hu u' hu'; have e2 := h u' hu' u hu
  have a1 := hc u hu; have a2 := hc u' hu'
  rcases hε with rfl | rfl <;> linarith

/-- Part (b): lengths of `φ`. -/
theorem len_two {p L : ℤ} {U : Finset ℤ} {c : ℤ → ℤ} (hc : ∀ u ∈ U, 0 ≤ c u ∧ c u ≤ L - 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h : ∀ u ∈ U, ∀ u' ∈ U, c u - c u' = ε * (phi p u - phi p u')) :
    ∀ u ∈ U, ∀ u' ∈ U, phi p u - phi p u' ≤ L - 1 := by
  intro u hu u' hu'
  have e1 := h u hu u' hu'; have e2 := h u' hu' u hu
  have a1 := hc u hu; have a2 := hc u' hu'
  rcases hε with rfl | rfl <;> linarith

/-- Part (b): sums of `φ`. -/
theorem sum_two {L L' : ℤ} {U V : Finset ℤ} {c c' : ℤ → ℤ}
    (hc : ∀ u ∈ U, 0 ≤ c u ∧ c u ≤ L - 1) (hc' : ∀ v ∈ V, 0 ≤ c' v ∧ c' v ≤ L' - 1)
    (hLL : L + L' ≤ p - 1) {d : ZMod p}
    (hcong : ∀ u ∈ U, ∀ u' ∈ U, (((c u - c u' : ℤ)) : ZMod p) = ((u - u' : ℤ) : ZMod p) * d⁻¹)
    (hcong' : ∀ v ∈ V, ∀ v' ∈ V, (((c' v - c' v' : ℤ)) : ZMod p) = ((v - v' : ℤ) : ZMod p) * d⁻¹)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : ∀ u ∈ U, ∀ u' ∈ U, c u - c u' = ε * (phi p u - phi p u'))
    (h' : ∀ v ∈ V, ∀ v' ∈ V, c' v - c' v' = ε * (phi p v - phi p v'))
    {u u' v v' : ℤ} (hu : u ∈ U) (hu' : u' ∈ U) (hv : v ∈ V) (hv' : v' ∈ V) (hs : u + v = u' + v') :
    phi p u + phi p v = phi p u' + phi p v' := by
  have h0 : (c u - c u') + (c' v - c' v') = 0 := by
    apply eq_of_dvd_small (p := p)
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 := hcong u hu u' hu'; have e2 := hcong' v hv v' hv'
      push_cast at e1 e2 ⊢
      rw [e1, e2, ← add_mul]
      have : (u : ZMod p) - u' + (v - v') = 0 := by
        have : ((u + v : ℤ) : ZMod p) = ((u' + v' : ℤ) : ZMod p) := by rw [hs]
        push_cast at this; linear_combination this
      rw [this, zero_mul]; simp
    · have a1 := hc u hu; have a2 := hc u' hu'; have a3 := hc' v hv; have a4 := hc' v' hv'
      rw [sub_zero, abs_lt]; constructor <;> omega
  rw [h u hu u' hu', h' v hv v' hv'] at h0
  rcases hε with rfl | rfl <;> linarith

end BridgePlan.HalfB.Cover
