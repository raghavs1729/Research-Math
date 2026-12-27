import P.S45.SepA

/-!
# S45/SepHHomog — homogeneity of the numerator and denominator of `S_*` (`SepExtraIn.low`, clauses 2–3)

Source: w2-a7.tex l.744–745 ("all are multihomogeneous (the scaling torus is connected and permutes finitely many
factors)"), for the factors of `S_*` in `x` over `ℂ(w)`.

Here the clauses `HomogX Num ∧ HomogX Den` of `SepExtraIn.low` (for every lowest-terms representation
`S_* = Num(w,x)/Den(w,x)`) are **derived** from the log equations `hi` and `S_* ≠ 0` alone, by an algebraic
argument replacing the torus: since `α_i = n_i/n_i(x_i)`, `Σ_{a ∈ i} x_a α_{i,a} = 1` on each list, so the Euler
operator `E = Σ_a x_a ∂_a` satisfies `E S_* = 3 S_*` (`hi`). For `S_* = Num/Den` this gives
`Num·(E Den + 3 Den) = Den·E Num` in `ℂ[w,x]` (injectivity of `f ↦ f(w,x)`), so in lowest terms `Den ∣ E Den` and
`Num ∣ E Num`; and `P ∣ E P`, `P ≠ 0` forces `P` homogeneous in `x` (`homogX_of_dvd_eulerX`: the `x`-degree
grading `ψ : ℂ[w,x] → ℂ[w,x][t]`, `x_a ↦ t x_a`, turns `E` into `t·d/dt`).

* `low_homog`: clauses 2–3 of `SepExtraIn.low`, from `PdExt Dx` and `inp : SepCoverIn …` (any eigen-data).
* `SepExtraH inp` = `SepExtraIn inp` without those clauses; `SepExtraH.toIn`; **`cover_field_preH`**: the field
  `cover` as `cover_field_pre`, with `SepExtraH` in place of `SepExtraIn`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-! ### The Euler operator and the `x`-grading -/

/-- the `x`-degree of an exponent (`w` has weight zero) -/
def degX (m : ZX m₁ m₂ m₃ →₀ ℕ) : ℕ := ∑ a : Idx m₁ m₂ m₃, m (some a)

/-- the Euler operator `E = Σ_a x_a ∂_a` in the `x` variables -/
def eulerX (f : Pwx m₁ m₂ m₃) : Pwx m₁ m₂ m₃ := ∑ a : Idx m₁ m₂ m₃, X (some a) * pderiv (some a) f

theorem eulerX_add (p q : Pwx m₁ m₂ m₃) : eulerX (p + q) = eulerX p + eulerX q := by
  simp only [eulerX, map_add, mul_add, Finset.sum_add_distrib]

theorem eulerX_monomial (m : ZX m₁ m₂ m₃ →₀ ℕ) (c : ℂ) :
    eulerX (monomial m c : Pwx m₁ m₂ m₃) = monomial m (c * (degX m : ℂ)) := by
  classical
  simp only [eulerX, degX, pderiv_monomial, Nat.cast_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : m (some a) = 0
  · simp [h]
  · have hle : Finsupp.single (some a) 1 ≤ m := by
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 h
    rw [← pow_one (X (some a) : Pwx m₁ m₂ m₃), ← monomial_single_add, add_tsub_cancel_of_le hle]

/-- the `x`-grading `ψ : ℂ[w,x] → ℂ[w,x][t]`, `w ↦ w`, `x_a ↦ t x_a` -/
def psiX : Pwx m₁ m₂ m₃ →ₐ[ℂ] Polynomial (Pwx m₁ m₂ m₃) :=
  aeval fun o => Option.elim o (Polynomial.C (X none)) fun a => Polynomial.C (X (some a)) * Polynomial.X

theorem psiX_monomial (m : ZX m₁ m₂ m₃ →₀ ℕ) (c : ℂ) :
    psiX (monomial m c : Pwx m₁ m₂ m₃) = Polynomial.C (monomial m c) * Polynomial.X ^ degX m := by
  classical
  rw [psiX, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option,
    monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [Option.elim, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, degX, map_mul,
    map_pow, map_prod, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

theorem psiX_coeff_ne (P : Pwx m₁ m₂ m₃) {m : ZX m₁ m₂ m₃ →₀ ℕ} (hm : m ∈ P.support) :
    (psiX P).coeff (degX m) ≠ 0 := by
  classical
  intro h0
  have key : ((psiX P).coeff (degX m)).coeff m = P.coeff m := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff, _root_.MvPolynomial.coeff_sum]
    simp only [psiX_monomial, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro v _ hv
      split_ifs
      · simp [Ne.symm hv]
      · rfl
    · intro h; exact absurd hm h
  rw [h0] at key
  exact (mem_support_iff.1 hm) key.symm

theorem psiX_ne_zero {P : Pwx m₁ m₂ m₃} (hP : P ≠ 0) : psiX P ≠ 0 := by
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hP
  intro h
  exact psiX_coeff_ne P (mem_support_iff.2 hm) (by rw [h, Polynomial.coeff_zero])

theorem homogX_of_coeff (P : Pwx m₁ m₂ m₃)
    (h : ∀ k j, (psiX P).coeff k ≠ 0 → (psiX P).coeff j ≠ 0 → k = j) : HomogX P := by
  classical
  by_cases hs : P.support = ∅
  · exact ⟨0, fun c hc => by rw [hs] at hc; simp at hc⟩
  obtain ⟨m₀, hm₀⟩ := Finset.nonempty_of_ne_empty hs
  exact ⟨degX m₀, fun c hc => h _ _ (psiX_coeff_ne P hc) (psiX_coeff_ne P hm₀)⟩

theorem psiX_eulerX (P : Pwx m₁ m₂ m₃) :
    psiX (eulerX P) = Polynomial.X * Polynomial.derivative (psiX P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [eulerX_monomial, psiX_monomial, psiX_monomial, Polynomial.derivative_C_mul_X_pow]
    rcases Nat.eq_zero_or_pos (degX m) with h | h
    · simp [h]
    · obtain ⟨k, hk⟩ : ∃ k, degX m = k + 1 := ⟨degX m - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ]
      have e : (monomial m (c * ((k + 1 : ℕ) : ℂ)) : Pwx m₁ m₂ m₃) =
          monomial m c * ((k : Pwx m₁ m₂ m₃) + 1) := by
        rw [show ((k : Pwx m₁ m₂ m₃) + 1) = C ((k : ℂ) + 1) by simp, mul_comm (monomial m c),
          C_mul_monomial, mul_comm]
        push_cast; rfl
      rw [e]; push_cast; ring
  | add p q hp hq =>
    rw [eulerX_add, map_add, hp, hq, map_add, Polynomial.derivative_add, mul_add]

/-- **`P ∣ E P`, `P ≠ 0` ⟹ `P` homogeneous in `x`** -/
theorem homogX_of_dvd_eulerX {P : Pwx m₁ m₂ m₃} (hP : P ≠ 0) (h : P ∣ eulerX P) : HomogX P := by
  classical
  obtain ⟨a, ha⟩ := h
  set q := psiX P
  set r := psiX a
  have hq : q ≠ 0 := psiX_ne_zero hP
  have hqr : Polynomial.X * Polynomial.derivative q = q * r := by
    rw [← psiX_eulerX, ha, map_mul]
  -- `deg r = 0`
  have hle : (Polynomial.X * Polynomial.derivative q).natDegree ≤ q.natDegree := by
    by_cases hd : Polynomial.derivative q = 0
    · rw [hd, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · rw [Polynomial.natDegree_X_mul hd]
      have hq0 : q.natDegree ≠ 0 := by
        intro h0; exact hd (Polynomial.derivative_of_natDegree_zero h0)
      have := Polynomial.natDegree_derivative_lt hq0
      omega
  have hr : r.natDegree = 0 := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.natDegree_zero]
    · rw [hqr, Polynomial.natDegree_mul hq hr0] at hle; omega
  set r₀ := r.coeff 0
  have hrC : r = Polynomial.C r₀ := Polynomial.eq_C_of_natDegree_eq_zero hr
  have hcoef : ∀ k : ℕ, (k : Pwx m₁ m₂ m₃) * q.coeff k = q.coeff k * r₀ := by
    intro k
    have := congrArg (fun p : Polynomial (Pwx m₁ m₂ m₃) => p.coeff k) hqr
    simp only [hrC, Polynomial.coeff_mul_C] at this
    rw [← this]
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  have hk : ∀ k : ℕ, q.coeff k ≠ 0 → (k : Pwx m₁ m₂ m₃) = r₀ := by
    intro k hk0
    have := hcoef k
    rw [mul_comm] at this
    exact mul_left_cancel₀ hk0 this
  refine homogX_of_coeff P fun k j hk0 hj0 => ?_
  exact Nat.cast_injective ((hk k hk0).trans (hk j hj0).symm)

/-! ### `E S_* = 3 S_*` and the relation `Num·(E Den + 3 Den) = Den·E Num` -/

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem evw_eulerX (hDx : PdExt Dx) {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))
    (P : Pwx m₁ m₂ m₃) : evw w (eulerX P) = ∑ a, xBar a * Dx a (evw w P) := by
  simp only [eulerX, map_sum, map_mul, evw_X_some, Dx_evw hDx hd hw]
  rfl

/-- `Σ_a x_a α_{list a, a} = 3` (`Σ_{a ∈ i} x_a α_{i,a} = 1` on each list) -/
theorem sum_x_alpha {s : Fin ED.n} (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0) :
    ∑ a, xBar a * alphaLog 𝕂 MM.T AF.nv (listOf a) a = 3 := by
  classical
  have hN : ∀ i, ∑ a, AF.nv i a * xBar a ≠ 0 := by
    intro i h0
    apply hS
    simp only [Sval]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [sum_filter_nv]; exact h0
  have hoff : ∀ i a, listOf a ≠ i → alphaLog 𝕂 MM.T AF.nv i a = 0 := by
    intro i a h; rw [alphaLog, nv_off AF i a h, zero_div]
  have e1 : ∀ a : Idx m₁ m₂ m₃, xBar a * alphaLog 𝕂 MM.T AF.nv (listOf a) a =
      ∑ i, xBar a * alphaLog 𝕂 MM.T AF.nv i a := by
    intro a
    rw [Finset.sum_eq_single (listOf a)]
    · intro i _ hi; rw [hoff i a (Ne.symm hi), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_comm]
  have e2 : ∀ i : Fin 3, ∑ a, xBar a * alphaLog 𝕂 MM.T AF.nv i a = 1 := by
    intro i
    simp only [alphaLog, sum_filter_nv]
    rw [← div_self (hN i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_assoc', mul_comm]
  rw [Finset.sum_congr rfl fun i _ => e2 i]
  norm_num

/-- **the Euler relation**: `S_*·Den(w,x) = Num(w,x)` ⟹ `Num·(E Den + 3 Den) = Den·E Num` -/
theorem euler_rel (hDx : PdExt Dx) (inp : SepCoverIn MM S3 ED Δ Dx) {Num Den : Pwx m₁ m₂ m₃}
    (hrat : Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num) :
    Num * (eulerX Den + 3 * Den) = Den * eulerX Num := by
  set S := Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv
  -- derivative of `S·Den = Num`
  have hder : ∀ a, alphaLog 𝕂 MM.T inp.AF.nv (listOf a) a * S * evw inp.w Den +
      S * Dx a (evw inp.w Den) = Dx a (evw inp.w Num) := by
    intro a
    rw [← hrat, Derivation.leibniz, inp.hi (listOf a) a rfl, smul_eq_mul, smul_eq_mul]
    ring
  have hE : S * (evw inp.w (eulerX Den) + 3 * evw inp.w Den) = evw inp.w (eulerX Num) := by
    rw [evw_eulerX hDx inp.hd inp.hw, evw_eulerX hDx inp.hd inp.hw, ← sum_x_alpha inp.AF inp.hS]
    rw [← Finset.sum_congr rfl fun a _ => congrArg (fun t => xBar a * t) (hder a)]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [add_comm]
    refine congrArg₂ _ ?_ ?_ <;> refine Finset.sum_congr rfl fun a _ => by ring
  have h3 : evw inp.w (3 : Pwx m₁ m₂ m₃) = 3 := map_ofNat _ 3
  have h0 : evw inp.w (Num * (eulerX Den + 3 * Den) - Den * eulerX Num) = 0 := by
    rw [map_sub, map_mul, map_mul, map_add, map_mul, ← hE, ← hrat, h3]; ring
  by_contra hne
  exact evw_ne_zero inp.hd inp.hw (sub_ne_zero.2 hne) h0

/-- **clauses 2–3 of `SepExtraIn.low`**: in every lowest-terms representation `S_* = Num(w,x)/Den(w,x)`, `Num`
and `Den` are homogeneous in `x` -/
theorem low_homog (hDx : PdExt Dx) (inp : SepCoverIn MM S3 ED Δ Dx) (Num Den : Pwx m₁ m₂ m₃) (hDen : Den ≠ 0)
    (hrat : Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num)
    (hcop : ∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) : HomogX Num ∧ HomogX Den := by
  have hrel := euler_rel hDx inp hrat
  have hNum : Num ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hrat
    exact mul_ne_zero inp.hS (evw_ne_zero inp.hd inp.hw hDen) hrat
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

/-! ### Consumer form -/

/-- `SepExtraIn` without the homogeneity clauses (derived by `low_homog`) -/
structure SepExtraH (inp : SepCoverIn MM S3 ED Δ Dx) where
  F_irr : ∀ l, Irreducible (inp.F l)
  F_dvd : ∀ l, inp.F l ∣ coverSubst inp.d (S3.f l)
  F_conj : ∀ l, ∀ i < inp.d, ∀ j < inp.d, i ≠ j →
    ¬ Associated (rot (zetaPow inp.d i) (inp.F l)) (rot (zetaPow inp.d j) (inp.F l))
  F_graph : ∀ l, uPoly l ∣ atOne (inp.F l)
  low : ∀ Num Den : Pwx m₁ m₂ m₃, Den ≠ 0 →
    Sval 𝕂 MM.T inp.AF.ρ inp.AF.nv * evw inp.w Den = evw inp.w Num →
    (∀ p, Irreducible p → p ∣ Num → ¬ p ∣ Den) →
    (∃ Num₁, Num = (∏ l, inp.F l) * Num₁ ∧ ∀ l, ¬ inp.F l ∣ Num₁) ∧
      atOne Den ≠ 0 ∧ atOne Num ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ atOne Num = C c * (∏ l, uPoly l) * atOne Den

/-- `SepExtraIn` from `SepExtraH` -/
theorem SepExtraH.toIn (hDx : PdExt Dx) {inp : SepCoverIn MM S3 ED Δ Dx} (ex : SepExtraH inp) : SepExtraIn inp :=
  ⟨ex.F_irr, ex.F_dvd, ex.F_conj, ex.F_graph, fun Num Den hDen hrat hcop => by
    obtain ⟨h1, h4, h5, h6⟩ := ex.low Num Den hDen hrat hcop
    obtain ⟨hN, hD⟩ := low_homog hDx inp Num Den hDen hrat hcop
    exact ⟨h1, hN, hD, h4, h5, h6⟩⟩

/-- **the field `cover`** as `cover_field_pre`, with the homogeneity clauses derived (`SepExtraH`) -/
theorem cover_field_preH (hG : NormGridHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (hC : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
        (pre : SepCoverPre MM S3 ED Δ Dx), Nonempty (SepExtraH (pre.toIn hDx))) :
    CoverFieldStmt :=
  cover_field_pre hG hA hL hP fun MM S3 ED Δ hΔ => by
    obtain ⟨Dx, hDx, pre, ⟨ex⟩⟩ := hC MM S3 ED Δ hΔ
    exact ⟨Dx, hDx, pre, ⟨ex.toIn hDx⟩⟩

end Sep

end S45

end Circle
