import P.Bridge.HalfB.CoverB

/-!
# Block `HalfB`: translates of normalized sets (proof of Lemma w8b-qone, Step 3 (iii))

w8b-s4.tex, proof of Lemma w8b-qone, Step 3 (iii): "Translates have translated cyclic gaps, so the
unique largest gaps correspond and `Y'' = Z''` as sets of integers." Integer form: two sets of integers
of the shape `[0, 0.26p] ∪ [0.49p, 0.52p]`, both containing `0`, one containing a point of
`[0.1p, 0.15p]`, whose residue sets are translates of each other, are equal.
-/

open Finset

namespace BridgePlan.HalfB.Cover

variable {p : ℕ}

/-- Residues of integers in `[0, p)` determine them. -/
theorem eq_of_cast {a b : ℤ} (ha0 : 0 ≤ a) (hap : a < p) (hb0 : 0 ≤ b) (hbp : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (p : ℤ) * k ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith
    · exact h
    · have : (p : ℤ) * 1 ≤ p * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith
  subst this; linarith

/-- **Translates are equal.** -/
theorem tr_eq [Fact p.Prime] (hp : 100 ≤ p) {Y Z : Finset ℤ} (hY : Shape p Y) (hZ : Shape p Z)
    (h0Y : (0 : ℤ) ∈ Y) (h0Z : (0 : ℤ) ∈ Z) {e : ℤ} (he : e ∈ Y) (he1 : 10 * e ≥ p)
    (he2 : 20 * e ≤ 3 * p) (τ : ZMod p)
    (htr : Z.image (fun z : ℤ => (z : ZMod p)) = Y.image (fun y : ℤ => (y : ZMod p) + τ)) :
    Y = Z := by
  have bY : ∀ y ∈ Y, 0 ≤ y ∧ y < p := fun y hy => by rcases hY y hy with h | h <;> omega
  have bZ : ∀ z ∈ Z, 0 ≤ z ∧ z < p := fun z hz => by rcases hZ z hz with h | h <;> omega
  -- `τ` is the residue of an element `z₀` of `Z`
  have h1 : (0 : ZMod p) + τ ∈ Z.image (fun z : ℤ => (z : ZMod p)) := by
    rw [htr]; exact mem_image.2 ⟨0, h0Y, by simp⟩
  obtain ⟨z0, hz0, ez0⟩ := mem_image.1 h1
  rw [zero_add] at ez0
  have h2 : ((0 : ℤ) : ZMod p) ∈ Y.image (fun y : ℤ => (y : ZMod p) + τ) := by
    rw [← htr]; exact mem_image.2 ⟨0, h0Z, rfl⟩
  obtain ⟨y0, hy0, ey0⟩ := mem_image.1 h2
  have hdv : (p : ℤ) ∣ y0 + z0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ez0]; simpa using ey0
  obtain ⟨k, hk⟩ := hdv
  have by0 := hY y0 hy0; have bz0 := hZ z0 hz0
  have hk01 : k = 0 ∨ k = 1 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (p : ℤ) * k ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    · left; exact h
    · rcases (show k = 1 ∨ 2 ≤ k by omega) with h' | h'
      · right; exact h'
      · have : (p : ℤ) * 2 ≤ p * k := mul_le_mul_of_nonneg_left h' (by positivity)
        omega
  have hτ : τ = 0 := by
    rcases hk01 with rfl | rfl
    · have : z0 = 0 := by omega
      rw [← ez0, this]; simp
    · exfalso
      -- `e + z₀` would be the residue of an element of `Z`
      have h3 : (e : ZMod p) + τ ∈ Z.image (fun z : ℤ => (z : ZMod p)) := by
        rw [htr]; exact mem_image.2 ⟨e, he, rfl⟩
      obtain ⟨z, hz, ez⟩ := mem_image.1 h3
      rw [← ez0] at ez
      have hd : (p : ℤ) ∣ z - (e + z0) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ez]; ring
      obtain ⟨m, hm⟩ := hd
      have bz := hZ z hz
      have : m = 0 := by
        rcases lt_trichotomy m 0 with h | h | h
        · have : (p : ℤ) * m ≤ p * (-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
          omega
        · exact h
        · have : (p : ℤ) * 1 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
          omega
      subst this
      omega
  subst hτ
  simp only [add_zero] at htr
  ext w; constructor
  · intro hw
    have : (w : ZMod p) ∈ Z.image (fun z : ℤ => (z : ZMod p)) := by rw [htr]; exact mem_image.2 ⟨w, hw, rfl⟩
    obtain ⟨z, hz, ez⟩ := mem_image.1 this
    have := eq_of_cast (bZ z hz).1 (bZ z hz).2 (bY w hw).1 (bY w hw).2 ez
    exact this ▸ hz
  · intro hw
    have : (w : ZMod p) ∈ Y.image (fun y : ℤ => (y : ZMod p)) := by rw [← htr]; exact mem_image.2 ⟨w, hw, rfl⟩
    obtain ⟨y, hy, ey⟩ := mem_image.1 this
    have := eq_of_cast (bY y hy).1 (bY y hy).2 (bZ w hw).1 (bZ w hw).2 ey
    exact this ▸ hy

end BridgePlan.HalfB.Cover
