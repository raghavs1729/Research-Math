import P.Kneser.Kneser
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The counting core of the larger-span argument (finite/strip.md l.50–92)

Classes `U, V` (finite subsets of an abelian group) with `|U + V| = |U| + |V| − 1`, not both
singletons; class masses `x_i, y_j ∈ [0, 1]` (in units of one class); masses `t_z` of the sum
classes with `t_{i+j} ≥ x_i + y_j`. With `a = Σ x`, `b = Σ y`, `S ≥ Σ_{U+V} t`:
`S < a + b + min a b`, `|U + V| < a + b` and `b + |U + V| ≤ S` are incompatible
(`CirclePlan.strip_count`).

The text's two cases are proved with one averaging: every sum `z` gets weight `1/ρ(z)` on each of
its `ρ(z)` representations, so `S ≥ Σ_i x_i w_i + Σ_j y_j w'_j` with `w_i = Σ_j 1/ρ(i+j) ≤ |V|`,
`w'_j ≤ |U|`, and, when `|U| = |V| ≥ 2`, `w_i ≤ |U| − 1/2` (each row meets a sum with two
representations).
-/

open scoped Pointwise Finset

namespace CirclePlan

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- the representations of `z` as `i + j`, `i ∈ U`, `j ∈ V` -/
def reps (U V : Finset G) (z : G) : Finset (G × G) := (U ×ˢ V).filter fun p => p.1 + p.2 = z

lemma card_reps_pos {U V : Finset G} {z : G} (hz : z ∈ U + V) : 0 < #(reps U V z) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.1 hz
  exact Finset.card_pos.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩⟩

/-- sums over `U × V` grouped by the value of `i + j` -/
lemma sum_product_eq_sum_add (U V : Finset G) (h : G × G → ℝ) :
    ∑ p ∈ U ×ˢ V, h p = ∑ z ∈ U + V, ∑ p ∈ reps U V z, h p := by
  refine (Finset.sum_fiberwise_of_maps_to (g := fun p : G × G => p.1 + p.2) ?_ h).symm
  intro p hp
  obtain ⟨hi, hj⟩ := Finset.mem_product.1 hp
  exact Finset.add_mem_add hi hj

lemma sum_inv_reps (U V : Finset G) :
    ∑ p ∈ U ×ˢ V, (1 / (#(reps U V (p.1 + p.2)) : ℝ)) = #(U + V) := by
  rw [sum_product_eq_sum_add]
  have : ∀ z ∈ U + V, ∑ p ∈ reps U V z, (1 / (#(reps U V (p.1 + p.2)) : ℝ)) = 1 := by
    intro z hz
    have hpos : (0 : ℝ) < #(reps U V z) := by exact_mod_cast card_reps_pos hz
    rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]]
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- the averaging bound `Σ_{U×V} (x_i + y_j)/ρ(i+j) ≤ Σ_{U+V} t` -/
lemma sum_avg_le {U V : Finset G} (x y t : G → ℝ)
    (ht : ∀ i ∈ U, ∀ j ∈ V, x i + y j ≤ t (i + j)) :
    ∑ p ∈ U ×ˢ V, (x p.1 + y p.2) * (1 / (#(reps U V (p.1 + p.2)) : ℝ)) ≤ ∑ z ∈ U + V, t z := by
  rw [sum_product_eq_sum_add]
  refine Finset.sum_le_sum fun z hz => ?_
  have hpos : (0 : ℝ) < #(reps U V z) := by exact_mod_cast card_reps_pos hz
  calc ∑ p ∈ reps U V z, (x p.1 + y p.2) * (1 / (#(reps U V (p.1 + p.2)) : ℝ))
      ≤ ∑ p ∈ reps U V z, t z * (1 / (#(reps U V z) : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨hi, hj⟩ := Finset.mem_product.1 hp1
        rw [hp2]
        exact mul_le_mul_of_nonneg_right (hp2 ▸ ht _ hi _ hj) (by positivity)
    _ = t z := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp

/-- each row meets a sum with at least two representations when `|U| = |V| ≥ 2` and
`|U + V| = 2|U| − 1` -/
lemma exists_two_reps {U V : Finset G} (hu : 2 ≤ #U) (huv : #U = #V)
    (hW : #(U + V) + 1 = #U + #V) {i : G} (hi : i ∈ U) :
    ∃ j ∈ V, 2 ≤ #(reps U V (i + j)) := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  obtain ⟨i', hi', hne⟩ := Finset.exists_mem_ne (by omega : 1 < #U) i
  have hdisj : Disjoint (V.image (i + ·)) (V.image (i' + ·)) := by
    refine Finset.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 hz'
    have h2 : 2 ≤ #(reps U V (i + j)) := by
      have hsub : ({(i, j), (i', j')} : Finset (G × G)) ⊆ reps U V (i + j) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi', hj'⟩, hjj⟩
      have hne' : (i, j) ≠ (i', j') := fun h => hne (Prod.mk.inj h).1.symm
      calc 2 = #({(i, j), (i', j')} : Finset (G × G)) := (Finset.card_pair hne').symm
        _ ≤ _ := Finset.card_le_card hsub
    exact absurd h2 (by have := hcon j hj; omega)
  have hsub : V.image (i + ·) ∪ V.image (i' + ·) ⊆ U + V := by
    refine Finset.union_subset ?_ ?_ <;> intro z hz <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    · exact Finset.add_mem_add hi hj
    · exact Finset.add_mem_add hi' hj
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (add_right_injective i),
    Finset.card_image_of_injective _ (add_right_injective i')] at this
  omega

/-- **Counting core of the larger span.** -/
theorem strip_count {U V : Finset G} (hU : U.Nonempty) (hV : V.Nonempty) (x y t : G → ℝ) (S : ℝ)
    (hx : ∀ i ∈ U, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ j ∈ V, 0 ≤ y j ∧ y j ≤ 1)
    (ht : ∀ i ∈ U, ∀ j ∈ V, x i + y j ≤ t (i + j)) (hS : ∑ z ∈ U + V, t z ≤ S)
    (hW : #(U + V) + 1 = #U + #V) (hgen : ¬ (#U = 1 ∧ #V = 1))
    (h1 : S < ∑ i ∈ U, x i + ∑ j ∈ V, y j + min (∑ i ∈ U, x i) (∑ j ∈ V, y j))
    (h2 : (#(U + V) : ℝ) < ∑ i ∈ U, x i + ∑ j ∈ V, y j)
    (h3 : ∑ j ∈ V, y j + #(U + V) ≤ S) : False := by
  set a := ∑ i ∈ U, x i
  set b := ∑ j ∈ V, y j
  set u := #U
  set v := #V
  set W := #(U + V)
  have hu1 : 1 ≤ u := Finset.card_pos.2 hU
  have hv1 : 1 ≤ v := Finset.card_pos.2 hV
  have ha : a ≤ u := by
    calc a ≤ ∑ i ∈ U, (1 : ℝ) := Finset.sum_le_sum fun i hi => (hx i hi).2
      _ = u := by simp [u]
  have hb : b ≤ v := by
    calc b ≤ ∑ j ∈ V, (1 : ℝ) := Finset.sum_le_sum fun j hj => (hy j hj).2
      _ = v := by simp [v]
  have hWr : (W : ℝ) + 1 = u + v := by exact_mod_cast hW
  -- the weights
  set ρ : G → ℝ := fun z => 1 / (#(reps U V z) : ℝ)
  have hρ1 : ∀ i ∈ U, ∀ j ∈ V, 0 ≤ ρ (i + j) ∧ ρ (i + j) ≤ 1 := by
    intro i hi j hj
    have hpos : (1 : ℝ) ≤ #(reps U V (i + j)) := by
      exact_mod_cast card_reps_pos (Finset.add_mem_add hi hj)
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hpos⟩
  set w : G → ℝ := fun i => ∑ j ∈ V, ρ (i + j)
  set w' : G → ℝ := fun j => ∑ i ∈ U, ρ (i + j)
  have hsumw : ∑ i ∈ U, w i = W := by
    rw [← sum_inv_reps U V, Finset.sum_product]
  have hsumw' : ∑ j ∈ V, w' j = W := by
    rw [← sum_inv_reps U V, Finset.sum_product_right]
  have hmain : ∑ i ∈ U, x i * w i + ∑ j ∈ V, y j * w' j ≤ S := by
    refine le_trans (le_of_eq ?_) ((sum_avg_le x y t ht).trans hS)
    rw [Finset.sum_product]
    simp only [add_mul, Finset.sum_add_distrib, w, w', Finset.mul_sum]
    rw [Finset.sum_comm (s := U) (t := V) (f := fun i j => y j * ρ (i + j))]
  -- lower bounds with a uniform bound on the weights
  have hlow : ∀ (cU cV : ℝ), (∀ i ∈ U, w i ≤ cU) → (∀ j ∈ V, w' j ≤ cV) →
      2 * W - cU * (u - a) - cV * (v - b) ≤ S := by
    intro cU cV hcU hcV
    have e1 : ∑ i ∈ U, (1 - x i) * w i ≤ cU * (u - a) := by
      calc ∑ i ∈ U, (1 - x i) * w i ≤ ∑ i ∈ U, (1 - x i) * cU :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hcU i hi) (by linarith [hx i hi])
        _ = cU * (u - a) := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib]
            simp [u, a, mul_comm]
    have e2 : ∑ j ∈ V, (1 - y j) * w' j ≤ cV * (v - b) := by
      calc ∑ j ∈ V, (1 - y j) * w' j ≤ ∑ j ∈ V, (1 - y j) * cV :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hcV j hj) (by linarith [hy j hj])
        _ = cV * (v - b) := by
            rw [← Finset.sum_mul, Finset.sum_sub_distrib]
            simp [v, b, mul_comm]
    have e3 : ∑ i ∈ U, x i * w i = W - ∑ i ∈ U, (1 - x i) * w i := by
      rw [← hsumw, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e4 : ∑ j ∈ V, y j * w' j = W - ∑ j ∈ V, (1 - y j) * w' j := by
      rw [← hsumw', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- `v ≤ u`
  have hvu : v ≤ u := by
    have : (W : ℝ) < 2 * u := by
      have := min_le_left a b
      linarith
    have : (v : ℝ) < u + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hα : 0 ≤ (u : ℝ) - a := by linarith
  have hβ : 0 ≤ (v : ℝ) - b := by linarith
  rcases Nat.lt_or_ge v u with hlt | hge
  · -- `v < u`
    have hl := hlow v u (fun i _ => (Finset.sum_le_sum fun j hj => (hρ1 _ ‹_› j hj).2).trans
      (by simp [v])) (fun j hj => (Finset.sum_le_sum fun i hi => (hρ1 i hi j hj).2).trans
      (by simp [u]))
    have hvu' : (v : ℝ) + 1 ≤ u := by exact_mod_cast hlt
    have hv1r : (1 : ℝ) ≤ v := by exact_mod_cast hv1
    have hmin := min_le_right a b
    have k1 : 0 ≤ ((u : ℝ) - 2) * (1 - (u - a) - (v - b)) := by
      apply mul_nonneg <;> linarith
    have k2 : 0 ≤ ((u : ℝ) - 1 - v) * (u - a) := mul_nonneg (by linarith) hα
    nlinarith
  · -- `u = v ≥ 2`
    have huv : u = v := le_antisymm hge hvu
    have hu2 : 2 ≤ u := by
      by_contra h
      exact hgen ⟨by omega, by omega⟩
    have hbound : ∀ i ∈ U, w i ≤ u - 1 / 2 := by
      intro i hi
      obtain ⟨j0, hj0, h2⟩ := exists_two_reps hu2 huv hW hi
      have h2r : (2 : ℝ) ≤ #(reps U V (i + j0)) := by exact_mod_cast h2
      have hj0' : ρ (i + j0) ≤ 1 / 2 := by
        simp only [ρ]
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      simp only [w]
      rw [← Finset.add_sum_erase V _ hj0]
      have : ∑ j ∈ V.erase j0, ρ (i + j) ≤ ∑ j ∈ V.erase j0, (1 : ℝ) :=
        Finset.sum_le_sum fun j hj => (hρ1 i hi j (Finset.mem_of_mem_erase hj)).2
      rw [Finset.sum_const, Finset.card_erase_of_mem hj0, nsmul_eq_mul, mul_one] at this
      have hv' : ((v - 1 : ℕ) : ℝ) = v - 1 := by rw [Nat.cast_sub hv1]; simp
      rw [hv'] at this
      rw [huv]
      linarith
    have hbound' : ∀ j ∈ V, w' j ≤ u - 1 / 2 := by
      intro j hj
      obtain ⟨i0, hi0, h2⟩ := exists_two_reps (U := V) (V := U) (by omega) huv.symm
        (by rw [add_comm V U]; omega) hj
      have hi0' : ρ (i0 + j) ≤ 1 / 2 := by
        simp only [ρ]
        have hr : reps V U (j + i0) = (reps U V (i0 + j)).map (Equiv.prodComm G G).toEmbedding := by
          ext ⟨p1, p2⟩
          simp only [reps, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_product,
            Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
          constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨h2, h1⟩, ?_⟩ <;>
            rw [add_comm, h3] <;> exact add_comm _ _
        rw [hr, Finset.card_map] at h2
        have : (2 : ℝ) ≤ #(reps U V (i0 + j)) := by exact_mod_cast h2
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      simp only [w']
      rw [← Finset.add_sum_erase U _ hi0]
      have : ∑ i ∈ U.erase i0, ρ (i + j) ≤ ∑ i ∈ U.erase i0, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi => (hρ1 i (Finset.mem_of_mem_erase hi) j hj).2
      rw [Finset.sum_const, Finset.card_erase_of_mem hi0, nsmul_eq_mul, mul_one] at this
      have hu' : ((u - 1 : ℕ) : ℝ) = u - 1 := by rw [Nat.cast_sub hu1]; simp
      rw [hu'] at this
      linarith
    have hl := hlow (u - 1 / 2) (u - 1 / 2) hbound hbound'
    have hvr : (v : ℝ) = u := by exact_mod_cast huv.symm
    have hu2r : (2 : ℝ) ≤ u := by exact_mod_cast hu2
    have k1 : 0 ≤ ((u : ℝ) - 2) * (1 - (u - a) - (v - b)) := by
      apply mul_nonneg <;> linarith
    rcases le_total a b with hab | hab
    · have hmin : min a b = a := min_eq_left hab
      rw [hmin] at h1
      nlinarith
    · have hmin : min a b = b := min_eq_right hab
      rw [hmin] at h1
      nlinarith

end CirclePlan
