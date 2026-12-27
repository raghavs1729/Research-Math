import P.Poly.PlaneDichotomy
import P.Poly.M12Plane

/-!
# M12: case (C) and the assembly

`no_half_config`: if every pair of good vectors `x, y` (unit, `R_x, R_y ∈ K`) with `⟨x, y⟩ ≠ 0`, `y ∉ ℂx`
had `|⟨x, y⟩|² = 1/2`, then (with `b ≥ 3` and the connected orbit graph) take `v = p`, `v'` an orbit vector
joined to it, `e₂ = R_{v'}² v ⊥ v`, `W = span{v, e₂} ∋ v'`, and an orbit vector `z ∉ W` not orthogonal
to `W` (`exists_exit`): `|⟨v,z⟩|², |⟨e₂,z⟩|², |⟨v',z⟩|² ∈ {0, 1/2}` and `⟨v',z⟩ = ᾱ(⟨v,z⟩ − ⟨e₂,z⟩)` with
`|α|² = 1/2` force `|⟨v,z⟩|² = |⟨e₂,z⟩|² = 1/2`, so `z ∈ W` (Bessel), a contradiction.
Hence the dichotomy `plane_or_half` gives a plane, and `m12_of_plane` gives M12.
-/

open Matrix Relation
open scoped ComplexOrder

namespace CirclePlan.Poly

variable {b : ℕ}

theorem sum_norm_sq_of_dot {x : Fin b → ℂ} (h : star x ⬝ᵥ x = 1) : ∑ i, ‖x i‖ ^ 2 = 1 := by
  rw [dotProduct_star_self_eq] at h; exact_mod_cast h

theorem normSq_eq_star_mul (z : ℂ) : (Complex.normSq z : ℂ) = star z * z := by
  rw [Complex.normSq_eq_conj_mul_self]; rfl

/-- good vectors are moved to good vectors by unitary elements of `K` -/
theorem good_mulVec {U V : unitary (Matrix (Fin b) (Fin b) ℂ)} {g : Matrix (Fin b) (Fin b) ℂ}
    (hgu : g ∈ unitary (Matrix (Fin b) (Fin b) ℂ)) (hgK : g ∈ closureUV U V) {x : Fin b → ℂ}
    (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hRx : reflQuarter x ∈ closureUV U V) :
    ∑ i, ‖(g *ᵥ x) i‖ ^ 2 = 1 ∧ reflQuarter (g *ᵥ x) ∈ closureUV U V := by
  refine ⟨sum_norm_sq_of_dot ?_, ?_⟩
  · rw [inner_mulVec_unitary _ hgu]; exact star_dotProduct_self x hx
  · rw [← conj_reflQuarter g hgu x]
    exact mul_mem_closureUV _ _ _ (mul_mem_closureUV _ _ _ hgK _ hRx) _ (star_mem_closureUV _ _ hgu hgK)

/-- **case (C)**: the configuration where every joined pair has `|⟨x, y⟩|² = 1/2` is impossible -/
theorem no_half_config {u p : Fin b → ℂ} (hb3 : 3 ≤ b) (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u) (hp : ∑ i, ‖p i‖ ^ 2 = 1) (hp0 : ∀ i, p i ≠ 0)
    (hconn : ∀ j k : ℤ, ReflTransGen (OrbRel u p) j k)
    (hdich : ∀ x y : Fin b → ℂ, ∑ i, ‖x i‖ ^ 2 = 1 → ∑ i, ‖y i‖ ^ 2 = 1 →
      reflQuarter x ∈ closureUV (unitU u hu) (unitV u hu p hp) →
      reflQuarter y ∈ closureUV (unitU u hu) (unitV u hu p hp) →
      star x ⬝ᵥ y ≠ 0 → y - (star x ⬝ᵥ y) • x ≠ 0 → Complex.normSq (star x ⬝ᵥ y) = 1 / 2) :
    False := by
  have hb : 0 < b := by omega
  have hne_top : ∀ W : Submodule ℂ (Fin b → ℂ), Module.finrank ℂ W ≤ 2 → W ≠ ⊤ := by
    intro W hW htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW; omega
  -- the first pair `v, v'`
  obtain ⟨v, hv⟩ : ∃ v, v = orb u p 0 := ⟨_, rfl⟩
  have hvn : ∑ i, ‖v i‖ ^ 2 = 1 := hv ▸ norm_sq_orb_sum hu hp 0
  have hvv := star_dotProduct_self v hvn
  have hRv : reflQuarter v ∈ closureUV (unitU u hu) (unitV u hu p hp) := hv ▸ reflQuarter_orb_mem hu hp 0
  have hv0 := ne_zero_of_unit hvv
  have hW0 : Submodule.span ℂ {v} ≠ ⊤ :=
    hne_top _ ((finrank_span_singleton hv0).le.trans (by norm_num))
  obtain ⟨k₀, hk₀W, y, hyW, hy⟩ :=
    exists_exit hb hinj hp0 hconn _ hW0 (Submodule.mem_span_singleton_self v) hv0
  obtain ⟨v', hv'⟩ : ∃ v', v' = orb u p k₀ := ⟨_, rfl⟩
  rw [← hv'] at hk₀W hy
  have hv'n : ∑ i, ‖v' i‖ ^ 2 = 1 := hv' ▸ norm_sq_orb_sum hu hp k₀
  have hv'v' := star_dotProduct_self v' hv'n
  have hRv' : reflQuarter v' ∈ closureUV (unitU u hu) (unitV u hu p hp) :=
    hv' ▸ reflQuarter_orb_mem hu hp k₀
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyW
  have hα : star v ⬝ᵥ v' ≠ 0 := by
    intro h; apply hy; rw [dotProduct_smul, orth_symm h, smul_zero]
  have hne : v' - (star v ⬝ᵥ v') • v ≠ 0 := by
    intro h; apply hk₀W; rw [sub_eq_zero.mp h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hN := hdich v v' hvn hv'n hRv hRv' hα hne
  have hNc : star (star v ⬝ᵥ v') * (star v ⬝ᵥ v') = 1 / 2 := by
    rw [← normSq_eq_star_mul, hN]; push_cast; ring
  have hα' : star v' ⬝ᵥ v = star (star v ⬝ᵥ v') := by rw [star_dotProduct]
  -- `e₂ = R_{v'}² v`
  have hgu : reflQuarter v' ^ 2 ∈ unitary (Matrix (Fin b) (Fin b) ℂ) :=
    pow_mem (reflQuarter_mem_unitary v' hv'n) 2
  have hgK : reflQuarter v' ^ 2 ∈ closureUV (unitU u hu) (unitV u hu p hp) := by
    rw [pow_two]; exact mul_mem_closureUV _ _ _ hRv' _ hRv'
  obtain ⟨he2n, hRe2⟩ := good_mulVec hgu hgK hvn hRv
  obtain ⟨e2, he2def⟩ : ∃ e2, e2 = reflQuarter v' ^ 2 *ᵥ v := ⟨_, rfl⟩
  rw [← he2def] at he2n hRe2
  have he2e2 := star_dotProduct_self e2 he2n
  have he2 : e2 = v + (-2 * star (star v ⬝ᵥ v')) • v' := by
    rw [he2def, reflQuarter_pow_mulVec v' v hv'v' 2, hα']
    congr 2; rw [Complex.I_sq]; ring
  have hve2 : star v ⬝ᵥ e2 = 0 := by
    rw [he2, dotProduct_add, dotProduct_smul, hvv, smul_eq_mul]
    linear_combination (-2) * hNc
  have he2v : star e2 ⬝ᵥ v = 0 := orth_symm hve2
  set W := Submodule.span ℂ {v, e2} with hWdef
  have hvW : v ∈ W := Submodule.subset_span (by simp)
  have he2W : e2 ∈ W := Submodule.subset_span (by simp)
  have hW : W ≠ ⊤ := hne_top W (finrank_span_pair hvv he2e2 hve2).le
  have hv'eq : v' = (star v ⬝ᵥ v') • (v - e2) := by
    rw [he2, show v - (v + (-2 * star (star v ⬝ᵥ v')) • v') = (2 * star (star v ⬝ᵥ v')) • v' by module,
      smul_smul]
    have : (star v ⬝ᵥ v') * (2 * star (star v ⬝ᵥ v')) = 1 := by linear_combination 2 * hNc
    rw [this, one_smul]
  have hv'W : v' ∈ W := by
    rw [hv'eq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hvW he2W)
  -- the exit vector `z`
  obtain ⟨k, hkW, y, hyW, hy⟩ := exists_exit hb hinj hp0 hconn W hW hvW hv0
  obtain ⟨z, hz⟩ : ∃ z, z = orb u p k := ⟨_, rfl⟩
  rw [← hz] at hkW hy
  have hzn : ∑ i, ‖z i‖ ^ 2 = 1 := hz ▸ norm_sq_orb_sum hu hp k
  have hzz := star_dotProduct_self z hzn
  have hRz : reflQuarter z ∈ closureUV (unitU u hu) (unitV u hu p hp) := hz ▸ reflQuarter_orb_mem hu hp k
  have hval : ∀ e ∈ W, ∑ i, ‖e i‖ ^ 2 = 1 → reflQuarter e ∈ closureUV (unitU u hu) (unitV u hu p hp) →
      star e ⬝ᵥ z = 0 ∨ Complex.normSq (star e ⬝ᵥ z) = 1 / 2 := by
    intro e he hen hRe
    by_cases h0 : star e ⬝ᵥ z = 0
    · exact Or.inl h0
    · refine Or.inr (hdich e z hen hzn hRe hRz h0 ?_)
      intro h; apply hkW; rw [sub_eq_zero.mp h]; exact Submodule.smul_mem _ _ he
  have hb1 : star v' ⬝ᵥ z = star (star v ⬝ᵥ v') * (star v ⬝ᵥ z - star e2 ⬝ᵥ z) := by
    conv_lhs => rw [hv'eq]
    rw [star_smul, smul_dotProduct, star_sub, sub_dotProduct, smul_eq_mul]
  have hnb : Complex.normSq (star v' ⬝ᵥ z) =
      Complex.normSq (star v ⬝ᵥ v') * Complex.normSq (star v ⬝ᵥ z - star e2 ⬝ᵥ z) := by
    rw [hb1, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  rcases hval v hvW hvn hRv with h1 | h1 <;> rcases hval e2 he2W he2n hRe2 with h2 | h2
  · -- `z ⊥ W`
    apply hy
    rw [expand_pair hvv he2e2 hve2 hyW, dotProduct_add, dotProduct_smul, dotProduct_smul,
      orth_symm h1, orth_symm h2]
    simp
  · rw [h1, zero_sub, Complex.normSq_neg, h2, hN] at hnb
    rcases hval v' hv'W hv'n hRv' with h3 | h3
    · rw [h3, Complex.normSq_zero] at hnb; norm_num at hnb
    · rw [h3] at hnb; norm_num at hnb
  · rw [h2, sub_zero, h1, hN] at hnb
    rcases hval v' hv'W hv'n hRv' with h3 | h3
    · rw [h3, Complex.normSq_zero] at hnb; norm_num at hnb
    · rw [h3] at hnb; norm_num at hnb
  · -- Bessel: `z ∈ W`
    apply hkW
    obtain ⟨d, hd⟩ : ∃ d, d = z - ((star v ⬝ᵥ z) • v + (star e2 ⬝ᵥ z) • e2) := ⟨_, rfl⟩
    have hd1 : star v ⬝ᵥ d = 0 := by
      rw [hd, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, hvv, hve2]; simp
    have hd2 : star e2 ⬝ᵥ d = 0 := by
      rw [hd, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, he2e2, he2v]; simp
    have hc1 := normSq_eq_star_mul (star v ⬝ᵥ z)
    have hc2 := normSq_eq_star_mul (star e2 ⬝ᵥ z)
    rw [h1] at hc1; rw [h2] at hc2
    have hdd : star d ⬝ᵥ d = 0 := by
      calc star d ⬝ᵥ d
          = star d ⬝ᵥ z - ((star v ⬝ᵥ z) * (star d ⬝ᵥ v) + (star e2 ⬝ᵥ z) * (star d ⬝ᵥ e2)) := by
            nth_rewrite 2 [hd]
            rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        _ = star d ⬝ᵥ z := by rw [orth_symm hd1, orth_symm hd2]; ring
        _ = 0 := by
            rw [hd, star_sub, star_add, star_smul, star_smul, sub_dotProduct, add_dotProduct, smul_dotProduct,
              smul_dotProduct, hzz, smul_eq_mul, smul_eq_mul]
            push_cast at hc1 hc2
            linear_combination hc1 + hc2
    have hd0 : d = 0 := dotProduct_star_self_eq_zero.mp hdd
    rw [hd0, eq_comm, sub_eq_zero] at hd
    rw [hd]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hvW) (Submodule.smul_mem _ _ he2W)

/-- **M12** (one list): the closure of the monoid generated by `U` and `V = U R_p` contains `SU(b)`. -/
theorem specialUnitaryGroup_subset_closure {b : ℕ} (hb : 3 ≤ b) (u : Fin b → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u) (p : Fin b → ℂ)
    (hp : ∑ i, ‖p i‖ ^ 2 = 1) (hp0 : ∀ i, p i ≠ 0)
    (haper : ∀ r : ℕ, 2 ≤ r →
      ¬ ((∀ z ∈ spectrum ℂ (diagonal u), Complex.exp (2 * Real.pi * Complex.I / r) * z ∈
            spectrum ℂ (diagonal u)) ∧
         (∀ z ∈ spectrum ℂ (diagonal u * reflQuarter p),
            Complex.exp (2 * Real.pi * Complex.I / r) * z ∈
            spectrum ℂ (diagonal u * reflQuarter p)))) :
    (specialUnitaryGroup (Fin b) ℂ : Set (Matrix (Fin b) (Fin b) ℂ)) ⊆
      closure (Submonoid.closure {diagonal u, diagonal u * reflQuarter p} :
        Set (Matrix (Fin b) (Fin b) ℂ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  apply m12_of_plane hu hinj hp hp0 haper
  by_contra hno
  have hconn := orbit_connected (Nat.succ_pos n) hu hinj hp0 haper
  exact no_half_config hb hu hinj hp hp0 hconn fun x y hx hy hRx hRy hα hne =>
    (plane_or_half _ _ hx hy hRx hRy hα hne).resolve_left hno

end CirclePlan.Poly
