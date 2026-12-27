import P.Bridge.Finite.Th2
import P.Bridge.Finite.Perm
import P.Bridge.Finite.AffExt

/-!
# THRESHOLD: tools for equal diameters (`d = 1`)

* `cover_false` (w4.tex `thm:wrap` with Remark `rem:ties`, from `loss_ge_two`): if all three sizes
  are equal, no two sets `X, Z` of an extremal failure (`r ≥ 10`) have covers of lengths `m + 1`,
  `n + 1` with `m + n ≤ p`: the lifts inside the covers would have loss at most one (only `0 ≡ p`
  can collide).
* `hasHeightMod_insert`: a height for `(A ∖ m, B)` modulo a divisor of `m` is one for `(A, B)`.
* `betaR_le_of_sub`: the excess decreases on passing to a subset with the same residues.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem aff_one_zero (X : Finset (ZMod p)) : X.image (aff 1 0) = X := by
  ext x; simp [aff]

/-- **No covers of total length `p + 2` when the sizes are equal** (from `loss_ge_two`). -/
theorem cover_false (hL2 : LossGeTwoHyp p) {X Y Z : Finset (ZMod p)} (h : Extremal X Y Z)
    (hr : 10 ≤ trioR X Y Z) (hXY : X.card = Y.card) (hXZ : X.card = Z.card) {A : Finset ℤ}
    {m n : ℤ} (hA : IsLift A X) (hAb : InIcc A m) (hm : 1 ≤ m) (hn : 0 ≤ n) (s : ZMod p)
    (hZ : ∀ z ∈ Z, ∃ i : ℤ, 0 ≤ i ∧ i ≤ n ∧ z = s + i) (hmn : m + n ≤ p) : False := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set X' := X.image (aff 1 0) with hX'
  set Z' := Z.image (aff 1 s) with hZ'
  set Y' := Y.image (aff 1 (-s)) with hY'
  have hext : Extremal X' Z' Y' := h.swap23.affine one_ne_zero 0 s (-s) (by ring)
  have hXX : X' = X := aff_one_zero X
  have hA' : IsLift A X' := by rw [hXX]; exact hA
  set V := (Icc 0 n).filter (fun i : ℤ => ((i : ℤ) : ZMod p) ∈ Z') with hV
  have hVb : ∀ i ∈ V, 0 ≤ i ∧ i ≤ n := fun i hi => mem_Icc.1 (mem_filter.1 hi).1
  have hVl : IsLift V Z' := by
    have himg : V.image (fun z : ℤ => (z : ZMod p)) = Z' := by
      ext w; simp only [mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact (mem_filter.1 hi).2
      · intro hw
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
        obtain ⟨i, hi0, hin, rfl⟩ := hZ z hz
        have e : aff 1 s (s + (i : ZMod p)) = ((i : ℤ) : ZMod p) := by simp [aff]
        refine ⟨i, mem_filter.2 ⟨mem_Icc.2 ⟨hi0, hin⟩, ?_⟩, e.symm⟩
        rw [← e]; exact mem_image_of_mem _ hz
    refine ⟨himg, ?_⟩
    rw [← himg]; symm
    apply card_image_of_injOn
    intro i hi j hj e
    have hib := hVb i hi; have hjb := hVb j hj
    simp only at e
    have hdvd : (p : ℤ) ∣ i - j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [e, sub_self]
    obtain ⟨k, hk⟩ := hdvd
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (p : ℤ) * k ≤ -p := by nlinarith
      omega
    · rw [hk0, mul_zero] at hk; omega
    · have : (p : ℤ) ≤ p * k := by nlinarith
      omega
  have hcX' : X'.card = X.card := by rw [hXX]
  have hcZ' : Z'.card = Z.card := card_image_aff Z one_ne_zero s
  have hcY' : Y'.card = Y.card := card_image_aff Y one_ne_zero (-s)
  have hR : trioR X' Z' Y' = trioR X Y Z := by
    rw [hX', hZ', hY', trioR_aff X Z Y one_ne_zero, trioR_swap23]
  have h2 := hL2 X' Z' Y' hext (by omega) (by omega) (by omega) A V hA' hVl
  -- the loss is at most one
  have hT : ∀ t ∈ A + V, 0 ≤ t ∧ t ≤ p := by
    intro t ht
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    have := hAb x hx; have := hVb y hy
    constructor <;> omega
  have h1 := loss_le_high (A + V) p hp0 (fun t ht => (hT t ht).1)
  have hhigh : ((A + V).filter ((p : ℤ) ≤ ·)).card ≤ 1 := by
    have : (A + V).filter ((p : ℤ) ≤ ·) ⊆ {(p : ℤ)} := by
      intro t ht
      obtain ⟨ht, hpt⟩ := mem_filter.1 ht
      have := hT t ht
      rw [mem_singleton]; omega
    simpa using card_le_card this
  have hcm : (((A + V).image (· % (p : ℤ))).card : ℤ) = (X' + Z').card := by
    rw [card_resid_eq, image_cast_add hA' hVl]
  unfold loss at h2
  omega

/-- A height for `(A', B)` with `A = A' ∪ {m}`, `0 ∈ A'`, modulo a divisor of `m`, is one for
`(A, B)`. -/
theorem hasHeightMod_insert {A' B : Finset ℤ} {m : ℤ} {k : ℕ} (h0 : (0 : ℤ) ∈ A')
    (hk : (k : ℤ) ∣ m) (hH : HasHeightMod A' B k) : HasHeightMod (insert m A') B k := by
  obtain ⟨f, g, hfg, hnc⟩ := hH
  have hmk : ((m : ℤ) : ZMod k) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m k).2 hk
  have red : ∀ x ∈ insert m A', ∃ x0 ∈ A', ((x : ℤ) : ZMod k) = ((x0 : ℤ) : ZMod k) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨0, h0, by rw [hmk]; simp⟩
    · exact ⟨x, hx, rfl⟩
  refine ⟨f, g, fun x hx x' hx' y hy y' hy' e => ?_, ?_⟩
  · obtain ⟨x0, hx0, ex⟩ := red x hx
    obtain ⟨x0', hx0', ex'⟩ := red x' hx'
    have e' : ((x0 + y : ℤ) : ZMod k) = ((x0' + y' : ℤ) : ZMod k) := by
      push_cast at e ⊢; rw [← ex, ← ex']; exact e
    have := hfg x0 hx0 x0' hx0' y hy y' hy' e'
    rw [ex, ex']; exact this
  · rcases hnc with ⟨x, hx, x', hx', hne⟩ | hgc
    · exact Or.inl ⟨x, mem_insert_of_mem hx, x', mem_insert_of_mem hx', hne⟩
    · exact Or.inr hgc

/-- The excess decreases on a subset with the same residues. -/
theorem betaR_le_of_sub {T T' : Finset ℤ} {n : ℤ} (Λ : Finset ℤ) (hsub : T' ⊆ T)
    (hres : resid T' n = resid T n) : betaR T' n Λ ≤ betaR T n Λ := by
  unfold betaR
  rw [hres]
  have := card_le_card (filter_subset_filter (fun t => t % n ∉ Λ) hsub)
  omega

end BridgePlan.Finite
