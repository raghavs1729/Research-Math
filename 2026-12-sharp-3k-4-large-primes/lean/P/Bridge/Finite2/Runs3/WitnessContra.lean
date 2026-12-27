import P.Bridge.Finite2.Runs3.Witness
import P.Bridge.Finite2.Runs3.GoodB1
import P.Bridge.Finite2.Runs3.RowCol

/-!
# Rank witnesses exclude a table

`witnessF_contra`: a kernel vector `d ≠ 0` of the mixed differences of the gap table `F` with `|D| ≤ 12`;
`witnessInv_contra`: the same for `F' = F[B, A; -C]`, given as data `T` with `invOK`; the case `F''` is
`witnessInv_contra` for the trio with `B` and `C` exchanged.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity SysB

variable {p : ℕ} [Fact p.Prime]

theorem p13 {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C) : 13 ≤ p := by
  obtain ⟨⟨-, -, -, -, cA, cB, cC⟩, -⟩ := h.bad
  have := Finite.delta_nonneg' (trioR A B C) A B C
  have := Finite.delta_nonneg' (trioR A B C) B A C
  have := Finite.delta_nonneg' (trioR A B C) C A B
  have : (p : ℤ) = trioR A B C + A.card + B.card + C.card := by unfold trioR; ring
  omega

/-- **A rank witness of `F` excludes the table.** -/
theorem witnessF_contra (hR : RigidH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c) (F : Table)
    (hF : ∀ j l : ℤ, tget b c F j l = gtab RW RB RC (by norm_num) j l) (d : List ℤ)
    (hmix : mixedOK 3 b c F d = true) (hd : ∃ k : ℕ, k < 3 ∧ d.getD k 0 ≠ 0)
    (hDs : |Dsum 3 d| ≤ 12) : False := by
  have hav := avoid_of_extremal h
  refine rank_contra hR h hr RW RB RC (by norm_num) hb hc hav d
    (mixedOK_sound hmix hb hc fun j hj l hl => entry_of_tget hF hj hl) hd ?_
  by_cases hD0 : Dsum 3 d = 0
  · right; right
    refine ⟨hD0, fun k hk => ?_⟩
    obtain ⟨u, hu, hut, -⟩ := goodB1 h hb hc RW RB RC F hF 0 0 0 0 ((k + 2) % 3) (by omega)
      (by omega) (by simp only [dim]; omega)
    obtain ⟨j, -, l, -, -, rfl⟩ := (mem_possB0 RW RB RC F hF).1 hu
    simp only [runOf] at hut
    refine ⟨j, l, ?_⟩
    obtain ⟨hdec, -⟩ := decomp3 (gtab RW RB RC (by norm_num) j l - 1)
    rw [hut] at hdec
    push_cast at hdec ⊢
    omega
  · left
    have := p13 h hr
    obtain ⟨⟨-, -, -, -, -, cB, -⟩, -⟩ := h.bad
    have := Finite.delta_nonneg' (trioR A B C) B A C
    exact ⟨hD0, by omega, by omega⟩

/-- **A rank witness of `F' = F[B, A; -C]` excludes the table.** -/
theorem witnessInv_contra (hR : RigidH) {A B C : Finset (ZMod p)} (h : Extremal A B C)
    (hr : 1 ≤ trioR A B C) {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C c) (F : Table)
    (hF : ∀ j l : ℤ, tget b c F j l = gtab RW RB RC (by norm_num) j l) (T : Table) (d : List ℤ)
    (hinv : invOK b c F T = true) (hmix : mixedOK c b 3 T d = true)
    (hd : ∃ k : ℕ, k < c ∧ d.getD k 0 ≠ 0) : False := by
  have hav := avoid_of_extremal h
  have hav' : ∀ x ∈ B, ∀ y ∈ A, x + y ∉ C.image (fun x => -x) := by
    intro x hx y hy hm
    obtain ⟨z, hz, e⟩ := mem_image.1 hm
    exact avoids_of h y hy x hx z hz (by linear_combination -e)
  have hCBA : Extremal C B A := h.swap12.swap23.swap12
  have hrCBA : trioR C B A = trioR A B C := by unfold trioR; ring
  -- the entries of `T` are the gap table of `(B, A; -C)`
  have hT : ∀ j : ℕ, j < b → ∀ i : ℕ, i < 3 →
      (T.getD j []).getD i 0 = gtab RC.neg RB (liftA RW) hc j i := by
    intro j hj i hi
    unfold invOK at hinv
    have := List.all_eq_true.1 (List.all_eq_true.1 hinv j (List.mem_range.2 hj)) i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [hF, hF] at this
    rw [gtab_inv RW RB RC hav hc, Lmin_eq RW RB RC hc this.1 this.2]
    ring
  refine rank_contra hR hCBA (by rw [hrCBA]; exact hr) RC.neg RB (liftA RW) hc hb (by norm_num) hav' d
    (mixedOK_sound hmix hb (by norm_num) hT) hd ?_
  by_cases hD0 : Dsum c d = 0
  · right; right
    refine ⟨hD0, fun k hk => ?_⟩
    obtain ⟨hl₀, el₀⟩ := decomp_mod hc (1 - (k : ℤ))
    set l₀ := ((1 - (k : ℤ)) % c).toNat
    obtain ⟨x, y, hx, hy, e⟩ := start_contact h.swap23.swap12 (RC.isFirst_S l₀)
    obtain ⟨i, hi, rfl⟩ := (liftA RW).exists_of_isFirst (by norm_num) hx
    obtain ⟨j, hj, rfl⟩ := RB.exists_of_isFirst hb hy
    refine ⟨j, i, ?_⟩
    have hg := gap_of_cong RC.neg RB (liftA RW) hc hav' (i := -(l₀ : ℤ)) (j := j) (l := i) (by
      show ((RB.S j + (liftA RW).S i : ℤ) : ZMod p) =
        ((-(RC.S (-(-(l₀ : ℤ))) + RC.L (-(-(l₀ : ℤ))) - 1) + RC.L (-(-(l₀ : ℤ))) : ℤ) : ZMod p)
      rw [neg_neg]
      push_cast at e ⊢
      linear_combination e)
    rw [hg]
    have : -(l₀ : ℤ) + 1 = (k : ℤ) + c * ((1 - (k : ℤ)) / c) := by omega
    rw [this, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)
  · right; left
    refine ⟨hD0, ?_⟩
    have hcard := RW.card_eq_sum (by norm_num)
    have hWA : (A.image (fun x => -x)).card = A.card := card_image_of_injective _ neg_injective
    rw [hWA] at hcard
    obtain ⟨⟨-, -, -, -, cA, -, -⟩, -⟩ := h.bad
    have := Finite.delta_nonneg' (trioR A B C) A B C
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hcard
    have p0 := RW.pos 0; have p1 := RW.pos 1; have p2 := RW.pos 2
    by_contra hno
    push Not at hno
    have q0 := hno 0; have q1 := hno (-1); have q2 := hno (-2)
    simp only [liftA, RunLift.congr, RunLift.neg, neg_neg, neg_zero] at q0 q1 q2
    push_cast at hcard
    omega

end BridgePlan.Finite2
