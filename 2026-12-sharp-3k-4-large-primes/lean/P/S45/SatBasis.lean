import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Galois.Basic

/-!
# S45/SatBasis — a conjugation-stable subspace has a rational basis with a unit maximal minor

Let `L/K` be fields such that the elements of `L` fixed by every `K`-automorphism lie in `K`, `v` a
valuation on `L`, and `W ⊆ Lⁿ` a subspace stable under every `K`-automorphism (coordinatewise). Then
`W` is spanned by vectors with entries in `K`, all of them `v`-regular, having a maximal minor of value
`1` (`exists_sat_basis`). This is what "the saturated lattice of `G` at `D`" needs (mixednorm.md l.54;
activelog.md l.143–146): with `L = K̄`, `K = ℂ(z,x)`, `W = G`.

Proof (one induction on `dim W`, no discrete valuation ring needed). Take `w ∈ W ∖ 0` of minimal support
and a coordinate `a₀` where `v(w_a)` is largest; `w₀ = w / w_{a₀}` has `w₀(a₀) = 1` and regular entries.
For every automorphism `σ`, `σ w₀ − w₀ ∈ W` has smaller support, so it is `0`: `w₀` has entries in `K`.
`W' = W ∩ {x_{a₀} = 0}` is stable and smaller; by induction it has such a family `g'` with minor on rows
`J'`; add `w₀` and the row `a₀`: the new minor has first row `(1, 0, …, 0)`, so it equals the old one.
-/

noncomputable section

namespace Circle

namespace S45

namespace IF

open Module

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀) {n : Type*} [Fintype n] [DecidableEq n]

open Classical in
/-- the support of a vector -/
def supp (w : n → L) : Finset n := Finset.univ.filter fun a => w a ≠ 0

theorem supp_smul {c : L} (hc : c ≠ 0) (w : n → L) : supp (c • w) = supp w := by
  classical
  ext a; simp [supp, hc]

/-- **a conjugation-stable subspace has a rational spanning family with regular entries and a unit
maximal minor** -/
theorem exists_sat_basis
    (hfix : ∀ y : L, (∀ σ : L ≃ₐ[K] L, σ y = y) → ∃ c : K, algebraMap K L c = y)
    (W : Submodule L (n → L)) (hW : ∀ σ : L ≃ₐ[K] L, ∀ w ∈ W, (fun a => σ (w a)) ∈ W) :
    ∃ (m : ℕ) (g : Fin m → n → K) (J : Fin m → n),
      W = Submodule.span L (Set.range fun k a => algebraMap K L (g k a)) ∧
      (∀ k a, v (algebraMap K L (g k a)) ≤ 1) ∧
      v (Matrix.of fun j k => algebraMap K L (g k (J j))).det = 1 := by
  classical
  induction hd : finrank L W using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases hW0 : W = ⊥
  · refine ⟨0, Fin.elim0, Fin.elim0, ?_, fun k => Fin.elim0 k, ?_⟩
    · rw [hW0]; simp
    · simp
  -- a nonzero vector of minimal support
  have hex : ∃ k, ∃ w ∈ W, w ≠ 0 ∧ (supp w).card = k := by
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW0
    exact ⟨_, w, hw, hw0, rfl⟩
  obtain ⟨w, hwW, hw0, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ w' ∈ W, w' ≠ 0 → Nat.find hex ≤ (supp w').card := fun w' hw' hw'0 =>
    Nat.find_min' hex ⟨w', hw', hw'0, rfl⟩
  -- the coordinate of largest value
  obtain ⟨a₁, -⟩ := Function.ne_iff.1 hw0
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_max_image Finset.univ (fun a => v (w a)) ⟨a₁, Finset.mem_univ _⟩
  have hwa₀ : w a₀ ≠ 0 := by
    intro h
    apply hw0; funext a
    have := ha₀ a (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact (Valuation.zero_iff v).1 (le_antisymm this zero_le)
  set w₀ := (w a₀)⁻¹ • w with hw₀def
  have hw₀W : w₀ ∈ W := W.smul_mem _ hwW
  have hw₀a : w₀ a₀ = 1 := by simp [w₀, hwa₀]
  have hw₀s : supp w₀ = supp w := supp_smul (inv_ne_zero hwa₀) w
  have hw₀reg : ∀ a, v (w₀ a) ≤ 1 := fun a => by
    simp only [w₀, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hwa₀)), mul_one]
    exact ha₀ a (Finset.mem_univ _)
  -- `w₀` is fixed by every automorphism
  have hfixw : ∀ σ : L ≃ₐ[K] L, (fun a => σ (w₀ a)) = w₀ := by
    intro σ
    by_contra hne
    have hu : (fun a => σ (w₀ a)) - w₀ ∈ W := W.sub_mem (hW σ w₀ hw₀W) hw₀W
    have hu0 : (fun a => σ (w₀ a)) - w₀ ≠ 0 := sub_ne_zero.2 hne
    have hsub : supp ((fun a => σ (w₀ a)) - w₀) ⊂ supp w₀ := by
      refine Finset.ssubset_iff_of_subset (fun a ha => ?_) |>.2 ⟨a₀, ?_, ?_⟩
      · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at ha ⊢
        intro h; apply ha; rw [h, map_zero, sub_zero]
      · simp [supp, hw₀a]
      · simp [supp, hw₀a]
    have := hmin _ hu hu0
    have h2 := Finset.card_lt_card hsub
    rw [hw₀s, hcard] at h2
    omega
  have hrat : ∀ a, ∃ c : K, algebraMap K L c = w₀ a := fun a =>
    hfix _ fun σ => congrFun (hfixw σ) a
  choose g₀ hg₀ using hrat
  -- the smaller subspace
  set W' := W ⊓ LinearMap.ker (LinearMap.proj (R := L) (φ := fun _ : n => L) a₀) with hW'def
  have hW'mem : ∀ x, x ∈ W' ↔ x ∈ W ∧ x a₀ = 0 := fun x => by
    simp [W', LinearMap.mem_ker]
  have hW'st : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ W', (fun a => σ (x a)) ∈ W' := fun σ x hx => by
    rw [hW'mem] at hx ⊢
    exact ⟨hW σ x hx.1, by simp [hx.2]⟩
  have hlt : W' < W := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have : w₀ ∈ W' := h ▸ hw₀W
    rw [hW'mem, hw₀a] at this
    exact one_ne_zero this.2
  have hdlt : finrank L W' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨m', g', J', hspan', hreg', hdet'⟩ := ih _ hdlt W' hW'st rfl
  have hg'W' : ∀ k, (fun a => algebraMap K L (g' k a)) ∈ W' := fun k => by
    rw [hspan']; exact Submodule.subset_span ⟨k, rfl⟩
  have hg'a₀ : ∀ k, algebraMap K L (g' k a₀) = 0 := fun k => ((hW'mem _).1 (hg'W' k)).2
  refine ⟨m' + 1, Fin.cons g₀ g', Fin.cons a₀ J', ?_, ?_, ?_⟩
  · -- the span
    have hg₀v : (fun a => algebraMap K L (g₀ a)) = w₀ := funext hg₀
    apply le_antisymm
    · intro x hx
      have hx' : x - x a₀ • w₀ ∈ W' := by
        rw [hW'mem]
        refine ⟨W.sub_mem hx (W.smul_mem _ hw₀W), ?_⟩
        simp [hw₀a]
      rw [hspan'] at hx'
      have h1 : x a₀ • w₀ ∈ Submodule.span L (Set.range fun k a => algebraMap K L
          ((Fin.cons g₀ g' : Fin (m' + 1) → n → K) k a)) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by rw [← hg₀v]; rfl⟩)
      have h2 : Submodule.span L (Set.range fun k a => algebraMap K L (g' k a)) ≤
          Submodule.span L (Set.range fun k a => algebraMap K L
            ((Fin.cons g₀ g' : Fin (m' + 1) → n → K) k a)) :=
        Submodule.span_mono fun y ⟨k, hk⟩ => ⟨k.succ, by rw [← hk]; rfl⟩
      have := Submodule.add_mem _ h1 (h2 hx')
      rwa [add_sub_cancel] at this
    · rw [Submodule.span_le]
      rintro y ⟨k, rfl⟩
      refine Fin.cases ?_ (fun k => ?_) k
      · show (fun a => algebraMap K L (g₀ a)) ∈ W
        rw [hg₀v]; exact hw₀W
      · exact ((hW'mem _).1 (hg'W' k)).1
  · intro k a
    refine Fin.cases ?_ (fun k => ?_) k
    · show v (algebraMap K L (g₀ a)) ≤ 1
      rw [hg₀ a]; exact hw₀reg a
    · exact hreg' k a
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrest : ∀ k : Fin m', (Matrix.of fun j k => algebraMap K L
        ((Fin.cons g₀ g' : Fin (m' + 1) → n → K) k ((Fin.cons a₀ J' : Fin (m' + 1) → n) j))) 0 k.succ
        = 0 := fun k => by simp [hg'a₀]
    simp only [hrest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [hg₀ a₀, hw₀a, one_mul]
    convert hdet' using 3
    ext j k
    simp

end IF

end S45

end Circle
