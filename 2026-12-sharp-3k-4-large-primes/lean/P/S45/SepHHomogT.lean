import P.S45.SepHHomog

/-!
# S45/SepHHomogT — `low_homog` over an arbitrary trio (quarter port)

`low_homog` (SepHHomog.lean) reads of `inp : SepCoverIn MM …` only `AF`, `hS`, `hi`, `d`, `hd`, `w`, `hw`, and of
`MM` only `MM.T` (the assembly Audit 2). Here the same proofs over a trio `T` with these data as arguments, so the
result applies to `QuarterModel.T` as well: **`low_homog_T`**.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem evw_eulerX_T (hDx : PdExt Dx) {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    (P : Pwx m₁ m₂ m₃) : evw w (eulerX P) = ∑ a, xBar a * Dx a (evw w P) := by
  simp only [eulerX, map_sum, map_mul, evw_X_some, Dx_evw hDx hd hw]
  rfl

/-- `Σ_a x_a α_{list a, a} = 3` (`Σ_{a ∈ i} x_a α_{i,a} = 1` on each list) -/
theorem sum_x_alpha_T {s : Fin ED.n} (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0) :
    ∑ a, xBar a * alphaLog 𝕂 T AF.nv (listOf a) a = 3 := by
  classical
  have hN : ∀ i, ∑ a, AF.nv i a * xBar a ≠ 0 := by
    intro i h0
    apply hS
    simp only [Sval]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [sum_filter_nv]; exact h0
  have hoff : ∀ i a, listOf a ≠ i → alphaLog 𝕂 T AF.nv i a = 0 := by
    intro i a h; rw [alphaLog, nv_off AF i a h, zero_div]
  have e1 : ∀ a : Idx m₁ m₂ m₃, xBar a * alphaLog 𝕂 T AF.nv (listOf a) a =
      ∑ i, xBar a * alphaLog 𝕂 T AF.nv i a := by
    intro a
    rw [Finset.sum_eq_single (listOf a)]
    · intro i _ hi; rw [hoff i a (Ne.symm hi), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_comm]
  have e2 : ∀ i : Fin 3, ∑ a, xBar a * alphaLog 𝕂 T AF.nv i a = 1 := by
    intro i
    simp only [alphaLog, sum_filter_nv]
    rw [← div_self (hN i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_assoc', mul_comm]
  rw [Finset.sum_congr rfl fun i _ => e2 i]
  norm_num

/-- **the Euler relation**: `S_*·Den(w,x) = Num(w,x)` ⟹ `Num·(E Den + 3 Den) = Den·E Num` -/
theorem euler_rel_T (hDx : PdExt Dx) {s : Fin ED.n} (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hi : ∀ i a, listOf a = i → alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    {d : ℕ} (hd : 0 < d) {w : 𝕂} (hw : w ^ d = polyBar (X none)) {Num Den : Pwx m₁ m₂ m₃}
    (hrat : Sval 𝕂 T AF.ρ AF.nv * evw w Den = evw w Num) :
    Num * (eulerX Den + 3 * Den) = Den * eulerX Num := by
  set S := Sval 𝕂 T AF.ρ AF.nv
  -- derivative of `S·Den = Num`
  have hder : ∀ a, alphaLog 𝕂 T AF.nv (listOf a) a * S * evw w Den +
      S * Dx a (evw w Den) = Dx a (evw w Num) := by
    intro a
    rw [← hrat, Derivation.leibniz, hi (listOf a) a rfl, smul_eq_mul, smul_eq_mul]
    ring
  have hE : S * (evw w (eulerX Den) + 3 * evw w Den) = evw w (eulerX Num) := by
    rw [evw_eulerX_T hDx hd hw, evw_eulerX_T hDx hd hw, ← sum_x_alpha_T AF hS]
    rw [← Finset.sum_congr rfl fun a _ => congrArg (fun t => xBar a * t) (hder a)]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [add_comm]
    refine congrArg₂ _ ?_ ?_ <;> refine Finset.sum_congr rfl fun a _ => by ring
  have h3 : evw w (3 : Pwx m₁ m₂ m₃) = 3 := map_ofNat _ 3
  have h0 : evw w (Num * (eulerX Den + 3 * Den) - Den * eulerX Num) = 0 := by
    rw [map_sub, map_mul, map_mul, map_add, map_mul, ← hE, ← hrat, h3]; ring
  by_contra hne
  exact evw_ne_zero hd hw (sub_ne_zero.2 hne) h0

/-- **clauses 2–3 of `SepExtraIn.low`**: in every lowest-terms representation `S_* = Num(w,x)/Den(w,x)`, `Num`
and `Den` are homogeneous in `x` -/
theorem low_homog_T (hDx : PdExt Dx) {s : Fin ED.n} (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hi : ∀ i a, listOf a = i → alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    {d : ℕ} (hd : 0 < d) {w : 𝕂} (hw : w ^ d = polyBar (X none)) (Num Den : Pwx m₁ m₂ m₃) (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 T AF.ρ AF.nv * evw w Den = evw w Num)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) : HomogX Num ∧ HomogX Den := by
  have hrel := euler_rel_T hDx AF hS hi hd hw hrat
  have hNum : Num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hrat
    exact mul_ne_zero hS (evw_ne_zero hd hw hDen) hrat
  have hnp : ∀ {p : Pwx m₁ m₂ m₃}, p ∣ Num → p ∣ Den → ¬ Prime p := fun h1 h2 hp =>
    hcop _ hp.irreducible h1 h2
  refine ⟨homogX_of_dvd_eulerX hNum ?_, homogX_of_dvd_eulerX hDen ?_⟩
  · have h1 : Num ∣ eulerX Num * Den := ⟨eulerX Den + 3 * Den, by rw [mul_comm, ← hrel]⟩
    exact UniqueFactorizationMonoid.dvd_of_dvd_mul_left_of_no_prime_factors hNum (fun _ h1 h2 => hnp h1 h2) h1
  · have h1 : Den ∣ (eulerX Den + 3 * Den) * Num := ⟨eulerX Num, by rw [mul_comm, hrel]⟩
    have h2 := UniqueFactorizationMonoid.dvd_of_dvd_mul_left_of_no_prime_factors hDen
      (fun _ h1 h2 => hnp h2 h1) h1
    have h3 : Den ∣ 3 * Den := dvd_mul_left _ _
    simpa using dvd_sub h2 h3

end Sep

end S45

end Circle
