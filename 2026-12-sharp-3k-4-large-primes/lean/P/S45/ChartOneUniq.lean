import P.S45.Chart4Bridge

/-!
# S45/ChartOneUniq — the value `S = ρ ∏ ν_i(x_i)` does not depend on the normal form

`sval_unique_c1` (pure linear algebra, any field): let `μ, ν : V → F³` be linear maps whose `i`-th components see only
the coordinates of list `i`, `K` a subspace with `ν(K) = F³`, `ρ ≠ 0`, and
`ρ' (μh × μl)·μq = ρ (νh × νl)·νq` for `h, l ∈ K` and all `q`. Then `ρ' ∏ μ_i(x) = ρ ∏ ν_i(x)` for every `x`.

(Proof: with `h_j ∈ K`, `ν h_j = δ_j`, the identity on `q` restricted to one list gives `ρ ν_i = ρ' d_i μ_i`
with `d_i` a `2 × 2` minor of `M = (μ_i(h_j))`; evaluating at `h_j` forces `M` diagonal and `ρ' M₀₀M₁₁M₂₂ = ρ`;
then `ρ³ ∏ν_i = ρ'³ (M₀₀M₁₁M₂₂)² ∏ μ_i = ρ' ρ² ∏ μ_i`.)

Consequences: the value of `S_{s₀}` at a point is the same for every normal form of the joint space there, in
particular for the values of any `DistNormal` and for the chart's `(ρ(t, v), ν(t, v))`.
-/

noncomputable section

namespace Circle

namespace S45

section Uniq

variable {F : Type*} [Field F] {ι : Type*} (lst : ι → Fin 3)

/-- restriction of a vector to list `i` -/
def restr (i : Fin 3) (q : ι → F) : ι → F := fun a => if lst a = i then q a else 0

theorem restr_single (μ : (ι → F) →ₗ[F] (Fin 3 → F))
    (hμ : ∀ i q, (∀ a, lst a = i → q a = 0) → μ q i = 0) (i : Fin 3) (q : ι → F) :
    μ (restr lst i q) = Pi.single i (μ q i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    have h := hμ j (q - restr lst j q) (fun a ha => by simp [restr, ha])
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at h
    simp [h]
  · rw [Pi.single_eq_of_ne hj]
    exact hμ j _ (fun a ha => by simp only [restr]; rw [ite_eq_right_iff.2 (fun h => absurd (ha ▸ h) hj)])

/-- **uniqueness of `S` at a point** -/
theorem sval_unique_c1 (μ ν : (ι → F) →ₗ[F] (Fin 3 → F)) (K : Submodule F (ι → F)) {ρ ρ' : F} (hρ : ρ ≠ 0)
    (hμ : ∀ i q, (∀ a, lst a = i → q a = 0) → μ q i = 0)
    (hν : ∀ i q, (∀ a, lst a = i → q a = 0) → ν q i = 0)
    (honto : ∀ j, ∃ h ∈ K, ν h = Pi.single j 1)
    (hid : ∀ h ∈ K, ∀ l ∈ K, ∀ q, ρ' * trip (μ h) (μ l) (μ q) = ρ * trip (ν h) (ν l) (ν q)) (x : ι → F) :
    ρ' * ∏ i, μ x i = ρ * ∏ i, ν x i := by
  choose h hK hνh using honto
  have key : ∀ (i j j' : Fin 3) q, ρ' * trip (μ (h j)) (μ (h j')) (Pi.single i (μ q i)) =
      ρ * trip (Pi.single j 1) (Pi.single j' 1) (Pi.single i (ν q i)) := by
    intro i j j' q
    have := hid _ (hK j) _ (hK j') (restr lst i q)
    rwa [restr_single lst μ hμ, restr_single lst ν hν, hνh, hνh] at this
  set M : Fin 3 → Fin 3 → F := fun i j => μ (h j) i with hM
  have r0 : ∀ q, ρ * ν q 0 = ρ' * (M 1 1 * M 2 2 - M 2 1 * M 1 2) * μ q 0 := by
    intro q; have := key 0 1 2 q; simp [trip] at this; linear_combination -this
  have r1 : ∀ q, ρ * ν q 1 = ρ' * (M 2 2 * M 0 0 - M 0 2 * M 2 0) * μ q 1 := by
    intro q; have := key 1 2 0 q; simp [trip] at this; linear_combination -this
  have r2 : ∀ q, ρ * ν q 2 = ρ' * (M 0 0 * M 1 1 - M 1 0 * M 0 1) * μ q 2 := by
    intro q; have := key 2 0 1 q; simp [trip] at this; linear_combination -this
  have ev : ∀ i j, ν (h j) i = if i = j then 1 else 0 := fun i j => by
    rw [hνh]; simp [Pi.single_apply, eq_comm]
  set D0 := M 1 1 * M 2 2 - M 2 1 * M 1 2
  set D1 := M 2 2 * M 0 0 - M 0 2 * M 2 0
  set D2 := M 0 0 * M 1 1 - M 1 0 * M 0 1
  have d0 := r0 (h 0); have e01 := r0 (h 1); have e02 := r0 (h 2)
  have d1 := r1 (h 1); have e10 := r1 (h 0); have e12 := r1 (h 2)
  have d2 := r2 (h 2); have e20 := r2 (h 0); have e21 := r2 (h 1)
  simp only [ev] at d0 e01 e02 d1 e10 e12 d2 e20 e21
  simp only [Fin.isValue, ite_true, mul_one, mul_zero, Fin.reduceEq, ite_false] at d0 e01 e02 d1 e10 e12 d2 e20 e21
  have nz : ∀ {D m : F}, ρ = ρ' * D * m → ρ' * D ≠ 0 := fun {D m} hd h0 => by
    rw [h0, zero_mul] at hd; exact hρ hd
  have zr : ∀ {D m : F}, ρ' * D ≠ 0 → 0 = ρ' * D * m → m = 0 := fun {D m} hD h0 =>
    (mul_eq_zero.1 h0.symm).resolve_left hD
  have m01 : M 0 1 = 0 := zr (nz d0) e01
  have m02 : M 0 2 = 0 := zr (nz d0) e02
  have m10 : M 1 0 = 0 := zr (nz d1) e10
  have m12 : M 1 2 = 0 := zr (nz d1) e12
  have m20 : M 2 0 = 0 := zr (nz d2) e20
  have m21 : M 2 1 = 0 := zr (nz d2) e21
  have hD0 : D0 = M 1 1 * M 2 2 := by simp only [D0, m21, m12, mul_zero, sub_zero]
  have hD1 : D1 = M 2 2 * M 0 0 := by simp only [D1, m02, m20, mul_zero, sub_zero]
  have hD2 : D2 = M 0 0 * M 1 1 := by simp only [D2, m10, m01, mul_zero, sub_zero]
  have f0 := r0 x; have f1 := r1 x; have f2 := r2 x
  rw [hD0] at f0 d0; rw [hD1] at f1; rw [hD2] at f2
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  refine (mul_left_cancel₀ hρ2 ?_)
  set P := M 0 0 * M 1 1 * M 2 2
  have hP : ρ = ρ' * P := by rw [d0]; ring
  linear_combination (-(ρ * ν x 1) * (ρ * ν x 2)) * f0
    - (ρ' * (M 1 1 * M 2 2) * μ x 0) * (ρ * ν x 2) * f1
    - (ρ' * (M 1 1 * M 2 2) * μ x 0) * (ρ' * (M 2 2 * M 0 0) * μ x 1) * f2
    + (ρ' * (μ x 0 * μ x 1 * μ x 2) * (ρ' * P + ρ)) * hP

end Uniq

end S45

end Circle
