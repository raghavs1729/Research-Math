import P.Poly.ReducedWidthAlg

/-!
# B5.1, connectivity of positions

reducedwidth.md l.43–62: to a monomial `x^β` of `E` associate its position `pos β` (`= d β·b`) modulo
one, and join two monomials whose positions are at circle distance `≤ c`. If
`D(1) θ_v E = E Y_v` for all `v`, and all monomials of `D(1)` and of every `Y_v` have positions in a
window of length `c` (modulo one), the graph is connected.

Proof: let `S` be the component of `β₀` and `E_S` the part of `E` supported on `S`. Monomials of
`D(1) θ_v E_S - E_S Y_v` and of the same expression for the complement cannot coincide (their
positions would be adjacent), and the two expressions add to zero, so each vanishes. Then
`E θ_v E_S = E_S θ_v E` for all `v`, so `E_S = c E` (`eq_C_mul_of_X_mul_pderiv`), and `S` is all of
the support.
-/

open MvPolynomial Finsupp

namespace CirclePlan.Poly.ReducedWidth

variable {k V : Type*} [Field k] [CharZero k] [Fintype V] [DecidableEq V]

theorem reflTransGen_of_theta (E D1 : MvPolynomial V k) (Y : V → MvPolynomial V k)
    (hE : E ≠ 0) (hD1 : D1 ≠ 0) (hY : ∀ v, D1 * theta v E = E * Y v)
    (pos : (V →₀ ℕ) →+ ℝ) (L c : ℝ)
    (hΓ : ∀ v, ∀ γ ∈ D1.support ∪ (Y v).support, ∃ r : ℤ, L ≤ r + pos γ ∧ r + pos γ ≤ L + c)
    {β₀ : V →₀ ℕ} (hβ₀ : β₀ ∈ E.support) :
    ∀ β ∈ E.support, Relation.ReflTransGen
      (fun x y => x ∈ E.support ∧ y ∈ E.support ∧ ∃ n : ℤ, |pos x - pos y - n| ≤ c) β₀ β := by
  classical
  set Rel := fun x y : V →₀ ℕ => x ∈ E.support ∧ y ∈ E.support ∧ ∃ n : ℤ, |pos x - pos y - n| ≤ c
  set S : Set (V →₀ ℕ) := {β | Relation.ReflTransGen Rel β₀ β}
  set ES : MvPolynomial V k := ∑ β ∈ E.support.filter (· ∈ S), monomial β (E.coeff β)
  have hcoeffS : ∀ β, ES.coeff β = if β ∈ S then E.coeff β else 0 := by
    intro β
    simp only [ES, coeff_sum, coeff_monomial]
    by_cases h1 : β ∈ S <;> by_cases h2 : E.coeff β = 0 <;> simp [h1, h2]
  set ET := E - ES
  have hcoeffT : ∀ β, ET.coeff β = if β ∈ S then 0 else E.coeff β := by
    intro β; simp only [ET, MvPolynomial.coeff_sub, hcoeffS]; split_ifs <;> ring
  -- each part satisfies the identity separately
  have hsplit : ∀ v, D1 * theta v ES = ES * Y v := by
    intro v
    set Z := D1 * theta v ES - ES * Y v
    set Z' := D1 * theta v ET - ET * Y v
    have hZZ : Z + Z' = 0 := by
      simp only [Z, Z', ET, map_sub]
      linear_combination hY v
    have hsuppZ : ∀ μ ∈ Z.support, ∃ β ∈ E.support, β ∈ S ∧
        ∃ γ ∈ D1.support ∪ (Y v).support, μ = β + γ := by
      intro μ hμ
      have hθ : ∀ P : MvPolynomial V k, (theta v P).support ⊆ P.support := fun P => by
        rw [theta_apply]; exact support_X_mul_pderiv_subset v P
      have hS : ∀ β ∈ ES.support, β ∈ E.support ∧ β ∈ S := by
        intro β hβ
        rw [MvPolynomial.mem_support_iff, hcoeffS] at hβ
        split_ifs at hβ with h
        · exact ⟨MvPolynomial.mem_support_iff.mpr hβ, h⟩
        · exact absurd rfl hβ
      rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hμ) with h | h
      · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
        obtain ⟨h1, h2⟩ := hS y (hθ ES hy)
        exact ⟨y, h1, h2, x, Finset.mem_union_left _ hx, add_comm _ _⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
        obtain ⟨h1, h2⟩ := hS x hx
        exact ⟨x, h1, h2, y, Finset.mem_union_right _ hy, rfl⟩
    have hsuppZ' : ∀ μ ∈ Z'.support, ∃ β ∈ E.support, β ∉ S ∧
        ∃ γ ∈ D1.support ∪ (Y v).support, μ = β + γ := by
      intro μ hμ
      have hθ : ∀ P : MvPolynomial V k, (theta v P).support ⊆ P.support := fun P => by
        rw [theta_apply]; exact support_X_mul_pderiv_subset v P
      have hT : ∀ β ∈ ET.support, β ∈ E.support ∧ β ∉ S := by
        intro β hβ
        rw [MvPolynomial.mem_support_iff, hcoeffT] at hβ
        split_ifs at hβ with h
        · exact absurd rfl hβ
        · exact ⟨MvPolynomial.mem_support_iff.mpr hβ, h⟩
      rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hμ) with h | h
      · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
        obtain ⟨h1, h2⟩ := hT y (hθ ET hy)
        exact ⟨y, h1, h2, x, Finset.mem_union_left _ hx, add_comm _ _⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
        obtain ⟨h1, h2⟩ := hT x hx
        exact ⟨x, h1, h2, y, Finset.mem_union_right _ hy, rfl⟩
    have hZ0 : Z = 0 := by
      ext μ
      rw [MvPolynomial.coeff_zero]
      by_contra hμ
      have hμ' : Z'.coeff μ ≠ 0 := by
        have := congrArg (fun P => P.coeff μ) hZZ
        simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at this
        intro h; rw [h, add_zero] at this; exact hμ this
      obtain ⟨β, hβE, hβS, γ, hγ, hμβ⟩ := hsuppZ μ (MvPolynomial.mem_support_iff.mpr hμ)
      obtain ⟨β', hβ'E, hβ'S, γ', hγ', hμβ'⟩ := hsuppZ' μ (MvPolynomial.mem_support_iff.mpr hμ')
      obtain ⟨r, hr1, hr2⟩ := hΓ v γ hγ
      obtain ⟨r', hr1', hr2'⟩ := hΓ v γ' hγ'
      have hpos : pos β + pos γ = pos β' + pos γ' := by rw [← map_add, ← map_add, ← hμβ, hμβ']
      apply hβ'S
      refine Relation.ReflTransGen.tail hβS ⟨hβE, hβ'E, r - r', ?_⟩
      rw [abs_le]
      push_cast
      constructor <;> linarith
    linear_combination hZ0
  -- the Wronskian
  have hw : ∀ v, E * (X v * pderiv v ES) = ES * (X v * pderiv v E) := by
    intro v
    apply mul_left_cancel₀ hD1
    rw [← theta_apply, ← theta_apply]
    linear_combination E * hsplit v - ES * hY v
  obtain ⟨c0, hc0⟩ := CirclePlan.Poly.eq_C_mul_of_X_mul_pderiv hE hw
  have hβ₀S : β₀ ∈ S := Relation.ReflTransGen.refl
  have hc00 : c0 ≠ 0 := by
    intro h
    have := congrArg (fun P => P.coeff β₀) hc0
    simp only [hcoeffS, h, map_zero, zero_mul, MvPolynomial.coeff_zero] at this
    split_ifs at this with h'
    exact MvPolynomial.mem_support_iff.mp hβ₀ this
  intro β hβ
  by_contra hβS
  have := congrArg (fun P => P.coeff β) hc0
  simp only [hcoeffS, coeff_C_mul] at this
  split_ifs at this with h
  · exact hβS h
  · exact mul_ne_zero hc00 (MvPolynomial.mem_support_iff.mp hβ) this.symm

end CirclePlan.Poly.ReducedWidth
