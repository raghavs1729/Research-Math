import P.S45.FieldDescent

/-!
# S45/Taylor — B4.12 (ii), the step "polynomial in every variable" (activekrylov.md l.205–216)

* `const_algebraic` — an element of `K̄` killed by every `∂/∂x_a` is algebraic over `ℂ[z]`.
* `mem_CzbarX_of_iterate` — an element of `K̄` killed by `(∂/∂x_a)^M` for every `a` lies in `\overline{ℂ(z)}[x]`
  (`CzbarX`): subtract `(∂_a^n c / n!) x_a^n` one variable at a time.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the common constants of the `∂/∂x_a` are algebraic over `ℂ[z]` -/
theorem const_algebraic (hDx : PdExt Dx) (c : 𝕂) (h : ∀ b, Dx b c = 0) :
    IsAlgebraic (Algebra.adjoin ℂ {zBar m₁ m₂ m₃}) c := by
  have h1 := algebraic_of_pd_zero' (P := fun _ => False) hDx c fun b _ => h b
  have e : (insert (zBar m₁ m₂ m₃) (xBar '' {b : Idx m₁ m₂ m₃ | False})) = {zBar m₁ m₂ m₃} := by
    simp
  have e' : algP (fun _ : Idx m₁ m₂ m₃ => False) = Algebra.adjoin ℂ {zBar m₁ m₂ m₃} := by
    rw [algP, e]
  rw [e'] at h1
  exact h1

theorem iter_comm (hDx : PdExt Dx) (a b : Idx m₁ m₂ m₃) (k : ℕ) (c : 𝕂) :
    (Dx b)^[k] (Dx a c) = Dx a ((Dx b)^[k] c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pd_comm hDx b a, ih]

theorem iter_iter_comm (hDx : PdExt Dx) (a b : Idx m₁ m₂ m₃) (j k : ℕ) (c : 𝕂) :
    (Dx b)^[k] ((Dx a)^[j] c) = (Dx a)^[j] ((Dx b)^[k] c) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, iter_comm hDx]

theorem iter_zero_of (E : Derivation ℂ 𝕂 𝕂) (k : ℕ) : E^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_zero, ih]

theorem iter_smul (E : Derivation ℂ 𝕂 𝕂) (k : ℕ) (r c : 𝕂) (hr : E r = 0) :
    E^[k] (r * c) = r * E^[k] c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hr, smul_zero,
      add_zero, smul_eq_mul, ih]

theorem iter_sub (E : Derivation ℂ 𝕂 𝕂) (k : ℕ) (c d : 𝕂) : E^[k] (c - d) = E^[k] c - E^[k] d := by
  induction k generalizing c d with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_sub, ih]

/-- `D^k (f y^n)` for `D f = 0`, `D y = 1` -/
theorem iter_monomial (E : Derivation ℂ 𝕂 𝕂) {y : 𝕂} (hy : E y = 1) (k : ℕ) :
    ∀ (n : ℕ) (f : 𝕂), E f = 0 → E^[k] (f * y ^ n) = f * (n.descFactorial k : 𝕂) * y ^ (n - k) := by
  induction k with
  | zero => intro n f _; simp
  | succ k ih =>
    intro n f hf
    rw [Function.iterate_succ_apply]
    have h1 : E (f * y ^ n) = ((n : 𝕂) * f) * y ^ (n - 1) := by
      rw [Derivation.leibniz, hf, smul_zero, add_zero, Derivation.leibniz_pow, hy, smul_eq_mul,
        smul_eq_mul, nsmul_eq_mul]
      ring
    have hf' : E ((n : 𝕂) * f) = 0 := by
      rw [Derivation.leibniz, hf, smul_zero, zero_add, smul_eq_mul, Derivation.map_natCast, mul_zero]
    rw [h1, ih (n - 1) _ hf']
    rcases n with _ | n
    · simp [Nat.descFactorial]
    · rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
      simp only [Nat.sub_zero]
      push_cast
      ring

/-- `D_b^k (f y^n) = (D_b^k f) y^n` when `D_b y = 0` -/
theorem iter_mul_const (E : Derivation ℂ 𝕂 𝕂) {y : 𝕂} (hy : E y = 0) (n k : ℕ) (f : 𝕂) :
    E^[k] (f * y ^ n) = E^[k] f * y ^ n := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, hy, smul_zero, mul_zero,
      zero_add, smul_eq_mul]
    rw [mul_comm, ih, Function.iterate_succ_apply]

variable (hDx : PdExt Dx) (M : ℕ)

/-- elements with vanishing derivatives along `T` and `M`-th derivatives everywhere -/
def Pres (T : Finset (Idx m₁ m₂ m₃)) (M : ℕ) : Set 𝕂 :=
  {f | (∀ b ∈ T, Dx b f = 0) ∧ ∀ b, (Dx b)^[M] f = 0}

include hDx in
/-- one variable `a ∉ T` -/
theorem one_var {T : Finset (Idx m₁ m₂ m₃)} {a : Idx m₁ m₂ m₃} (ha : a ∉ T) (n : ℕ) (hn : n ≤ M) :
    ∀ e ∈ Pres (Dx := Dx) T M, (Dx a)^[n] e = 0 →
      e ∈ Algebra.adjoin ℂ (Pres (Dx := Dx) (insert a T) M ∪ {xBar a}) := by
  have hxa := pd_x hDx a a
  rw [ite_eq_left rfl] at hxa
  have hxb : ∀ b, b ≠ a → Dx b (xBar a) = 0 := fun b hb => by
    rw [pd_x hDx, ite_eq_right (Ne.symm hb)]
  induction n with
  | zero => intro e _ he; rw [show e = 0 from he]; exact Subalgebra.zero_mem _
  | succ n ih =>
    intro e ⟨heT, heM⟩ he
    have hfac : ((n.factorial : ℕ) : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    set f := ((n.factorial : ℕ) : 𝕂)⁻¹ * (Dx a)^[n] e
    have hcst : ∀ b, Dx b (((n.factorial : ℕ) : 𝕂)⁻¹) = 0 := fun b => by
      rw [show (((n.factorial : ℕ) : 𝕂)⁻¹) = algebraMap ℂ 𝕂 ((n.factorial : ℂ)⁻¹) by simp,
        Derivation.map_algebraMap]
    have hfa : Dx a f = 0 := by
      rw [Derivation.leibniz, hcst, smul_zero, add_zero, smul_eq_mul, ← Function.iterate_succ_apply' (Dx a),
        he, mul_zero]
    have hfP : f ∈ Pres (Dx := Dx) (insert a T) M := by
      refine ⟨fun b hb => ?_, fun b => ?_⟩
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact hfa
        · rw [Derivation.leibniz, hcst, smul_zero, add_zero, smul_eq_mul, ← iter_comm hDx,
            heT b hb, iter_zero_of, mul_zero]
      · rw [iter_smul _ _ _ _ (hcst b), iter_iter_comm hDx, heM b, iter_zero_of, mul_zero]
    set e' := e - f * xBar a ^ n
    have hmono := iter_monomial (Dx a) hxa n n f hfa
    have he' : (Dx a)^[n] e' = 0 := by
      rw [iter_sub, hmono, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      simp only [f]
      field_simp
      ring
    have he'P : e' ∈ Pres (Dx := Dx) T M := by
      refine ⟨fun b hb => ?_, fun b => ?_⟩
      · have hba : b ≠ a := fun h => ha (h ▸ hb)
        have h1 := iter_mul_const (Dx b) (hxb b hba) n 1 f
        simp only [Function.iterate_one] at h1
        rw [map_sub, heT b hb, h1, hfP.1 b (Finset.mem_insert_of_mem hb), zero_mul, sub_zero]
      · rw [iter_sub, heM b, zero_sub, neg_eq_zero]
        by_cases hba : b = a
        · rw [hba, iter_monomial (Dx a) hxa M n f hfa, Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero, mul_zero, zero_mul]
        · rw [iter_mul_const (Dx b) (hxb b hba), hfP.2 b, zero_mul]
    have h1 := ih (by omega) e' he'P he'
    have h2 : f * xBar a ^ n ∈ Algebra.adjoin ℂ (Pres (Dx := Dx) (insert a T) M ∪ {xBar a}) :=
      Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hfP))
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Or.inr rfl)) n)
    have h3 := Subalgebra.add_mem _ h1 h2
    rwa [sub_add_cancel] at h3

include hDx in
/-- all variables of `T` -/
theorem all_vars (T : Finset (Idx m₁ m₂ m₃)) :
    ∀ c ∈ Pres (Dx := Dx) ∅ M, c ∈ Algebra.adjoin ℂ (Pres (Dx := Dx) T M ∪ xBar '' T) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro c hc; exact Algebra.subset_adjoin (Or.inl hc)
  | insert a T ha ih =>
    intro c hc
    rw [Finset.coe_insert]
    have h1 := ih c hc
    have hle : Algebra.adjoin ℂ (Pres (Dx := Dx) T M ∪ xBar '' T) ≤
        Algebra.adjoin ℂ (Pres (Dx := Dx) (insert a T) M ∪ xBar '' (insert a (T : Set _))) := by
      rw [Algebra.adjoin_le_iff]
      rintro e (he | ⟨b, hb, rfl⟩)
      · have h2 := one_var hDx M ha M le_rfl e he (he.2 a)
        refine Algebra.adjoin_mono ?_ h2
        rintro f (hf | hf)
        · exact Or.inl hf
        · rw [Set.mem_singleton_iff.1 hf]
          exact Or.inr ⟨a, Set.mem_insert a _, rfl⟩
      · exact Algebra.subset_adjoin (Or.inr ⟨b, Set.mem_insert_of_mem _ hb, rfl⟩)
    exact hle h1

include hDx in
/-- **B4.12 (ii), Taylor step**: killed by `(∂/∂x_a)^M` for all `a` ⟹ in `\overline{ℂ(z)}[x]` -/
theorem mem_CzbarX_of_iterate (c : 𝕂) (hc : ∀ a, (Dx a)^[M] c = 0) : c ∈ CzbarX m₁ m₂ m₃ := by
  classical
  have h1 := all_vars hDx M Finset.univ c ⟨fun b hb => absurd hb (Finset.notMem_empty b), hc⟩
  refine Algebra.adjoin_mono ?_ h1
  rintro e (he | ⟨b, -, rfl⟩)
  · exact Or.inl (const_algebraic hDx e fun b => he.1 b (Finset.mem_univ b))
  · exact Or.inr ⟨b, rfl⟩

end S45

end Circle
