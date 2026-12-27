import P.Grid.System

/-!
# Grid/Derivative — B2.7, the quadratic derivative identity (4) (quadraticsection.md l.67–89)

For multipliers `f_b, g_b` with `Σ_b Y_l^{f_b}(s) Y_l^{g_b}(s) = 0` on the run (this is (2)) and an
input direction `w` on list `i` at which the system has maximal rank:
`H x_j ⊥ w V_k` on `Ω`, `H = Σ_b f_b g_b`, for distinct `i, j, k`.
Proof without rational sections: first-order lifts (`exists_tangent`), the first-order symmetric
identity of products of extensions (`ext_symm_dot`), the rank-one structure at run frequencies,
and the character sum over the whole grid.
-/

open Finset Matrix Module Pointwise

noncomputable section

namespace Circle.Grid

variable (Q : ℕ) [NeZero Q] (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ)

theorem small_of_big (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hbig : ∀ l, R < (X0 l).card) : ∀ l, R + (X0 l).card ≤ Q := by
  have hperm := avoid_perm Q X0 hav
  have hR2 : ∀ l j k : Fin 3, l ≠ j → j ≠ k → l ≠ k → R + (X0 l).card ≤ Q := by
    intro l j k a b c
    have h1 := card_le_of_avoid Q (X0 l) (X0 j) (X0 k)
      (card_pos.1 (by have := hbig j; omega)) (hperm l j k a b c)
    have := hbig k
    omega
  intro l
  fin_cases l
  · exact hR2 0 1 2 (by decide) (by decide) (by decide)
  · exact hR2 1 0 2 (by decide) (by decide) (by decide)
  · exact hR2 2 0 1 (by decide) (by decide) (by decide)

/-- a function of `V_{X_i + X_j}` vanishing on `Ω` is zero (distinct lists) -/
theorem eq_zero_of_mem_pair (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hbig : ∀ l, R < (X0 l).card) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (F : ZMod Q → ℂ) (hF : F ∈ Vspace Q (X0 i + X0 j)) (h0 : ∀ t ∈ Omega Q R, F t = 0) : F = 0 := by
  have hc := card_add_le_of_avoid Q (X0 i) (X0 j) (X0 k) (avoid_perm Q X0 hav i j k hij hjk hik)
  have hk := hbig k
  exact Vspace_inj_on_Omega Q R (X0 i + X0 j) (by omega) F hF h0

/-- symmetric products of extensions -/
theorem ext_symm (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hbig : ∀ l, R < (X0 l).card) {f g : ZMod Q → ℂ} (hf : f ∈ multipliers Q R X0 x)
    (hg : g ∈ multipliers Q R X0 x) (l l' : Fin 3) :
    extOf Q R X0 x l f * extOf Q R X0 x l' g = extOf Q R X0 x l' f * extOf Q R X0 x l g := by
  by_cases hll : l = l'
  · subst hll; ring
  obtain ⟨k, hlk, hl'k⟩ := third l l' hll
  have m1 := Vspace_mul_mem Q _ _ _ _ (extOf_spec Q R X0 x hf l).1 (extOf_spec Q R X0 x hg l').1
  have m2 := Vspace_mul_mem Q _ _ _ _ (extOf_spec Q R X0 x hf l').1 (extOf_spec Q R X0 x hg l).1
  rw [add_comm] at m2
  have e := eq_zero_of_mem_pair Q R X0 hav hbig hll hl'k hlk _ (sub_mem m1 m2) (fun t ht => by
    simp only [Pi.sub_apply, Pi.mul_apply, (extOf_spec Q R X0 x hf l).2 t ht,
      (extOf_spec Q R X0 x hf l').2 t ht, (extOf_spec Q R X0 x hg l).2 t ht,
      (extOf_spec Q R X0 x hg l').2 t ht]
    ring)
  exact sub_eq_zero.1 e

/-- first-order symmetric identity of products of extensions -/
theorem ext_symm_dot (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hbig : ∀ l, R < (X0 l).card) {i j : Fin 3} (hij : i ≠ j) (w : ZMod Q → ℂ)
    {f g : ZMod Q → ℂ} (hf : f ∈ multipliers Q R X0 x) (hg : g ∈ multipliers Q R X0 x)
    {fd gd : ZMod Q → ℂ} {Yd Zd : Fin 3 → ZMod Q → ℂ}
    (hYd : ∀ l, Yd l ∈ Vspace Q (X0 l)) (hZd : ∀ l, Zd l ∈ Vspace Q (X0 l))
    (hYe : ∀ l, ∀ t ∈ Omega Q R, Yd l t = fd t * x l t + (if l = i then f t * w t else 0))
    (hZe : ∀ l, ∀ t ∈ Omega Q R, Zd l t = gd t * x l t + (if l = i then g t * w t else 0)) :
    Yd i * extOf Q R X0 x j g + extOf Q R X0 x i f * Zd j =
      Yd j * extOf Q R X0 x i g + extOf Q R X0 x j f * Zd i := by
  obtain ⟨k, hik, hjk⟩ := third i j hij
  have m1 := Vspace_mul_mem Q _ _ _ _ (hYd i) (extOf_spec Q R X0 x hg j).1
  have m2 := Vspace_mul_mem Q _ _ _ _ (extOf_spec Q R X0 x hf i).1 (hZd j)
  have m3 := Vspace_mul_mem Q _ _ _ _ (hYd j) (extOf_spec Q R X0 x hg i).1
  have m4 := Vspace_mul_mem Q _ _ _ _ (extOf_spec Q R X0 x hf j).1 (hZd i)
  rw [add_comm] at m3 m4
  have e := eq_zero_of_mem_pair Q R X0 hav hbig hij hjk hik _
    (sub_mem (add_mem m1 m2) (add_mem m3 m4)) (fun t ht => by
      have hji : j ≠ i := Ne.symm hij
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hYe i t ht, hYe j t ht, hZe i t ht,
        hZe j t ht, (extOf_spec Q R X0 x hf i).2 t ht, (extOf_spec Q R X0 x hf j).2 t ht,
        (extOf_spec Q R X0 x hg i).2 t ht, (extOf_spec Q R X0 x hg j).2 t ht, if_true, hji,
        if_false, add_zero]
      ring)
  exact sub_eq_zero.1 e

/-- **B2.7 (4)**: `H x_j ⊥ w V_k` on `Ω` -/
theorem quad_derivative (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hbig : ∀ l, R < (X0 l).card) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (w : ZMod Q → ℂ)
    (hmax : ∀ t : ℂ, (sysMat Q R X0 x + t • pertMat Q R X0 i w).rank ≤ (sysMat Q R X0 x).rank)
    {nb : ℕ} (f g : Fin nb → ZMod Q → ℂ) (hf : ∀ b, f b ∈ multipliers Q R X0 x)
    (hg : ∀ b, g b ∈ multipliers Q R X0 x)
    (h2 : ∀ s ∈ Srun Q R, ∀ l,
      ∑ b, extOf Q R X0 x l (f b) s * extOf Q R X0 x l (g b) s = 0)
    (v : ZMod Q → ℂ) (hv : v ∈ Vspace Q (X0 k)) :
    ∑ t : Omega Q R, (∑ b, f b t * g b t) * x j t * w t * v t = 0 := by
  have hR := small_of_big Q R X0 hav hbig
  have lift := fun {h : ZMod Q → ℂ} (hh : h ∈ multipliers Q R X0 x) =>
    exists_tangent Q R X0 x hR i w hmax hh
  choose fd Yd hYd hYe using fun b => lift (hf b)
  set E := extOf Q R X0 x
  set G : ZMod Q → ℂ := ∑ b, (Yd b i * E j (g b) - Yd b j * E i (g b))
  have hGapp : ∀ t, G t = ∑ b, (Yd b i t * E j (g b) t - Yd b j t * E i (g b) t) := by
    intro t; simp [G, Finset.sum_apply]
  -- `G ∈ V_{X_i + X_j}`
  have hGV : G ∈ Vspace Q (X0 i + X0 j) := by
    refine Submodule.sum_mem _ fun b _ => sub_mem ?_ ?_
    · exact Vspace_mul_mem Q _ _ _ _ (hYd b i) (extOf_spec Q R X0 x (hg b) j).1
    · have := Vspace_mul_mem Q _ _ _ _ (hYd b j) (extOf_spec Q R X0 x (hg b) i).1
      rwa [add_comm] at this
  -- on `Ω`
  have hGΩ : ∀ t ∈ Omega Q R, G t = (∑ b, f b t * g b t) * x j t * w t := by
    intro t ht
    rw [hGapp, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hji : j ≠ i := Ne.symm hij
    simp only [hYe b i t ht, hYe b j t ht, (extOf_spec Q R X0 x (hg b) i).2 t ht,
      (extOf_spec Q R X0 x (hg b) j).2 t ht, if_true, hji, if_false, add_zero, E]
    ring
  -- on the run
  have hGS : ∀ s ∈ Srun Q R, G s = 0 := by
    intro s hs
    by_cases hall : ∀ l, ∀ h ∈ multipliers Q R X0 x, E l h s = 0
    · rw [hGapp]
      exact Finset.sum_eq_zero fun b _ => by rw [hall j _ (hg b), hall i _ (hg b)]; ring
    push_neg at hall
    obtain ⟨l₀, g₀, hg₀, hc⟩ := hall
    obtain ⟨gd₀, Zd, hZd, hZe⟩ := lift hg₀
    set c := E l₀ g₀ s
    have sym : ∀ h ∈ multipliers Q R X0 x, ∀ l, E l h s * c = E l₀ h s * E l g₀ s :=
      fun h hh l => congrFun (ext_symm Q R X0 x hav hbig hh hg₀ l l₀) s
    set K := E j g₀ s * Zd i s - E i g₀ s * Zd j s
    have hterm : ∀ b, (Yd b i s * E j (g b) s - Yd b j s * E i (g b) s) * c ^ 2 =
        E l₀ (f b) s * E l₀ (g b) s * K := by
      intro b
      have hA := congrFun (ext_symm_dot Q R X0 x hav hbig hij w (hf b) hg₀ (hYd b) hZd
        (hYe b) hZe) s
      simp only [Pi.add_apply, Pi.mul_apply] at hA
      have s1 := sym (g b) (hg b) j
      have s2 := sym (g b) (hg b) i
      have s3 := sym (f b) (hf b) j
      have s4 := sym (f b) (hf b) i
      linear_combination c * Yd b i s * s1 - c * Yd b j s * s2 + c * E l₀ (g b) s * hA
        - E l₀ (g b) s * Zd j s * s4 + E l₀ (g b) s * Zd i s * s3
    have h2' := h2 s hs l₀
    have : G s * c ^ 2 = 0 := by
      rw [hGapp, Finset.sum_mul, Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_mul,
        h2', zero_mul]
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hc)
  -- character sum over the whole grid
  have h0 : (0 : ZMod Q) ∉ X0 i + X0 j + X0 k := by
    intro h
    obtain ⟨uv, huv, w', hw', e⟩ := Finset.mem_add.1 h
    obtain ⟨u, hu, v', hv', rfl⟩ := Finset.mem_add.1 huv
    exact avoid_perm Q X0 hav i j k hij hjk hik u hu v' hv' w' hw' e
  have hsum := sum_Vspace_eq_zero Q _ h0 (G * v) (Vspace_mul_mem Q _ _ _ _ hGV hv)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t => t ∈ Omega Q R)] at hsum
  rw [Finset.sum_eq_zero (s := univ) (f := fun t : {t // ¬ t ∈ Omega Q R} => (G * v) t.1)
    (fun t _ => by
      have : t.1 ∈ Srun Q R := by simpa [Omega] using t.2
      simp [hGS t.1 this]), add_zero] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.mul_apply, hGΩ t.1 t.2]

end Circle.Grid
