import P.Bridge.Finite.EO4

/-!
(Copy of `TC1` in namespace `W` with the weaker bound `2a − 1 ≤ m`, for `lem:thshort`.)

# THRESHOLD's integer consequence: data, heights, counting (w4.tex `lem:thconf`, `rem:thabstract`)

`TC m a A`: `A ⊆ [0, m]`, `0, m ∈ A`, `|A| = a ≥ 14`, `gcd A = 1`, `|2A| ≤ 3a − 2`, Freiman functions on
`A` affine, `2a ≤ m`. `TC.noRes`: no height on `(P, P)` modulo a divisor of `m` (a height `(f, g)` on
`(P, P)` has `f − g` constant, and `(f, f)` pulls back to a Freiman function on `A`, affine, with
the same value at `0` and `m`). `TC.count`: `|D| + β ≤ 2u` (`lem:thconf`(c)).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite.W

set_option linter.unusedSectionVars false

/-- The threshold configuration, integer form. -/
structure TC (m a : ℤ) (A : Finset ℤ) : Prop where
  ha : 14 ≤ a
  hA : InIcc A m
  h0 : (0 : ℤ) ∈ A
  hmA : m ∈ A
  hc : (A.card : ℤ) = a
  hgcd : A.gcd id = 1
  h2A : ((A + A).card : ℤ) ≤ 3 * a - 2
  hF : ∀ f : ℤ → ℚ, (∀ x ∈ A, ∀ y ∈ A, ∀ x' ∈ A, ∀ y' ∈ A, x + y = x' + y' →
    f x + f y = f x' + f y') → ∃ c μ : ℚ, ∀ x ∈ A, f x = c * x + μ
  hm2 : 2 * a - 1 ≤ m

namespace TC

variable {m a : ℤ} {A : Finset ℤ} (h : TC m a A)
include h

theorem mpos : 0 < m := by have := h.ha; have := h.hm2; omega

theorem Pe : resid A m = A.erase m := resid_erase h.mpos h.hA h.h0 h.hmA

theorem Pcard : ((resid A m).card : ℤ) = a - 1 := by
  rw [h.Pe, card_erase_of_mem h.hmA]
  have : 1 ≤ A.card := card_pos.2 ⟨0, h.h0⟩
  have := h.hc; push_cast; omega

theorem memP {s : ℤ} : s ∈ resid A m ↔ s ∈ A ∧ s ≠ m := by
  rw [h.Pe, mem_erase]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

theorem Pb : ∀ x ∈ resid A m, 0 ≤ x ∧ x < m := fun x hx => resid_bd h.mpos hx

theorem sumD : resid (resid A m + resid A m) m = resid (A + A) m := resid_add A A m

/-- No height on `(P, P)` modulo a divisor of `m`. -/
theorem noRes {n : ℤ} (hn : 0 < n) (hnm : n ∣ m) (hR : ResHeight n (resid A n) (resid A n)) :
    False := by
  obtain ⟨f, g, hfg, hnc⟩ := hR
  have h0n : (0 : ℤ) ∈ resid A n := mem_resid.2 ⟨0, h.h0, by simp⟩
  have hfg' : ∀ X ∈ resid A n, g X = f X - (f 0 - g 0) := by
    intro X hX
    have := hfg X hX 0 h0n 0 h0n X hX (by rw [add_comm])
    linarith
  set F : ℤ → ℚ := fun x => f (x % n)
  have hFr : ∀ x ∈ A, ∀ y ∈ A, ∀ x' ∈ A, ∀ y' ∈ A, x + y = x' + y' → F x + F y = F x' + F y' := by
    intro x hx y hy x' hx' y' hy' e
    have hx1 : x % n ∈ resid A n := mem_resid.2 ⟨x, hx, rfl⟩
    have hy1 : y % n ∈ resid A n := mem_resid.2 ⟨y, hy, rfl⟩
    have hx2 : x' % n ∈ resid A n := mem_resid.2 ⟨x', hx', rfl⟩
    have hy2 : y' % n ∈ resid A n := mem_resid.2 ⟨y', hy', rfl⟩
    have := hfg _ hx1 _ hx2 _ hy1 _ hy2 (by rw [← Int.add_emod, ← Int.add_emod, e])
    rw [hfg' _ hy1, hfg' _ hy2] at this
    simp only [F]; linarith
  obtain ⟨c, μ, hcμ⟩ := h.hF F hFr
  have hm0 := h.mpos
  have e0 := hcμ 0 h.h0; have em := hcμ m h.hmA
  have hmn : m % n = 0 := Int.emod_eq_zero_of_dvd hnm
  simp only [F, hmn, Int.zero_emod] at e0 em
  have hc0 : c = 0 := by
    have : c * (m : ℚ) = 0 := by push_cast at e0; linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exfalso; have : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
      exact this h'
  have hconst : ∀ X ∈ resid A n, f X = μ := by
    intro X hX
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
    have := hcμ x hx
    simp only [F, hc0, zero_mul, zero_add] at this
    exact this
  rcases hnc with ⟨x, hx, x', hx', hne⟩ | ⟨y, hy, y', hy', hne⟩
  · exact hne (by rw [hconst x hx, hconst x' hx'])
  · exact hne (by rw [hfg' y hy, hfg' y' hy', hconst y hy, hconst y' hy'])

/-- `|D| + β ≤ 2u`. -/
theorem count : ((resid (A + A) m).card : ℤ) + betaR (A + A) m (resid A m) ≤ 2 * a - 2 := by
  have hc := count_E0 h.mpos h.hA h.hA h.h0 h.h0 h.hmA h.hmA
  rw [union_self] at hc
  have := h.Pcard; have := h.h2A
  omega

theorem lamT {s : ℤ} (hs : s ∈ A) : s ∈ A + A ∧ s + m ∈ A + A :=
  ⟨mem_add.2 ⟨s, hs, 0, h.h0, by ring⟩, mem_add.2 ⟨s, hs, m, h.hmA, rfl⟩⟩

/-- A missing residue reflects `P` into its complement. -/
theorem refl_miss {q : ℤ} (hq : q ∉ resid (A + A) m) (hqb : 0 ≤ q ∧ q < m)
    {x : ℤ} (hx : x ∈ resid A m) : (q - x) % m ∉ resid A m := by
  intro hy
  apply hq
  rw [← h.sumD]
  refine mem_resid.2 ⟨x + (q - x) % m, add_mem_add hx hy, ?_⟩
  rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, add_sub_cancel,
    Int.emod_eq_of_lt hqb.1 hqb.2]

end TC

end BridgePlan.Finite.W
