import P.S5.ExpWindow

/-!
# S5/GenExtreme — the extreme coefficients of the generic `f(T^Q, X_ξ(T))`

focalroots.md l.80–88: "The smallest and largest powers of `P` generically are
`L = min(Qj + β·L_•)`, `U = max(Qj + β·U_•)` … Terms tying at either end do not cancel identically
since they use distinct monomials in the respective extreme coefficients."

Over the coefficient ring `ℂ[ξ]`: `genRoot Q lo hi g` has powers in `[L, U]`, its coefficient at `T^U`
is `Σ_{wt_hi c = U} g_c ∏_a ξ_{a,hi a}^{c_a}`, at `T^L` it is `Σ_{wt_lo c = L} g_c ∏_a ξ_{a,lo a}^{c_a}`,
and both are nonzero polynomials in `ξ`.
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

section general

variable {R : Type*} [CommSemiring R] {ι : Type*}

theorem natDegree_prod_le_of_le (s : Finset ι) (f : ι → R[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
  (natDegree_prod_le s f).trans (Finset.sum_le_sum h)

theorem coeff_mul_of_le {p q : R[X]} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ h₁ h₂
    rw [HasAntidiagonal.mem_antidiagonal] at h₁
    by_cases H : m < i
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp H), zero_mul]
    · have : n < j := by
        by_contra H'
        exact h₂ (Prod.ext (by simp only; omega) (by simp only; omega))
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq this), mul_zero]
  · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr (rfl : m + n = m + n)) h

theorem coeff_prod_of_le (s : Finset ι) (f : ι → R[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj,
      coeff_mul_of_le (h j (mem_insert_self j s))
        (natDegree_prod_le_of_le s f n fun i hi => h i (mem_insert_of_mem hi)),
      ih fun i hi => h i (mem_insert_of_mem hi)]

theorem coeff_X_pow_mul_self (p : R[X]) (n : ℕ) : (X ^ n * p).coeff n = p.coeff 0 := by
  have := coeff_X_pow_mul p n 0
  rwa [zero_add] at this

theorem dvd_coeff_prod_of_dvd (s : Finset ι) (f : ι → R[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, X ^ n i ∣ f i) :
    X ^ (∑ i ∈ s, n i) ∣ ∏ i ∈ s, f i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  choose! g hg using h
  have hprod : ∏ i ∈ s, f i = X ^ (∑ i ∈ s, n i) * ∏ i ∈ s, g i := by
    rw [Finset.prod_congr rfl hg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine ⟨⟨_, hprod⟩, ?_⟩
  rw [hprod, coeff_X_pow_mul_self, coeff_zero_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [hg i hi, coeff_X_pow_mul_self]

theorem coeff_pow_of_dvd (p : R[X]) (n k : ℕ) (h : X ^ n ∣ p) :
    X ^ (k * n) ∣ p ^ k ∧ (p ^ k).coeff (k * n) = p.coeff n ^ k := by
  obtain ⟨q, rfl⟩ := h
  rw [mul_pow, ← pow_mul, mul_comm n k, coeff_X_pow_mul_self, coeff_X_pow_mul_self,
    coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow]
  exact ⟨dvd_mul_right _ _, rfl⟩

end general

/-! ### the generic digit family over `ℂ[ξ]` (the same objects as `gX`, `gRoot`, `spec` of
S5/JacGeneric, restated so that this chain of files imports only S5/ExpWindow: Lake's trace logs
double with every import level) -/

/-- the generic digit family over the coefficient ring `ℂ[ξ]` -/
def genX (lo hi : Idx m₁ m₂ m₃ → ℤ) (a : Idx m₁ m₂ m₃) :
    (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
  ∑ u ∈ Icc (lo a) (hi a), C (MvPolynomial.X (a, u)) * X ^ u.toNat

/-- the generic `g(T^Q, X(T))` -/
def genRoot (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] :=
  MvPolynomial.aeval (fun o => Option.elim o (X ^ Q) (genX lo hi)) g

/-- specialization of the coefficients at `ξ` -/
def genSpec (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) :
    (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X] →ₐ[ℂ] ℂ[X] :=
  Polynomial.mapAlgHom (MvPolynomial.aeval ξ)

theorem genSpec_apply (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) (p : (MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ)[X]) :
    genSpec ξ p = p.map (MvPolynomial.eval ξ) := by
  simp only [genSpec, Polynomial.coe_mapAlgHom]
  rfl

theorem genSpec_genX (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ) (a : Idx m₁ m₂ m₃) :
    genSpec ξ (genX lo hi a) = digitFamily lo hi (fun a u => ξ (a, u)) a := by
  simp [genX, digitFamily, genSpec_apply]

theorem genSpec_genRoot (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ × ℤ → ℂ)
    (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    genSpec ξ (genRoot Q lo hi g) = rootPoly Q g (digitFamily lo hi (fun a u => ξ (a, u))) := by
  rw [genRoot, MvPolynomial.comp_aeval_apply, rootPoly]
  congr 2
  funext o
  cases o with
  | none => simp [genSpec_apply]
  | some a => exact genSpec_genX lo hi ξ a


theorem natDegree_gX_le (lo hi : Idx m₁ m₂ m₃ → ℤ) (a : Idx m₁ m₂ m₃) :
    (genX lo hi a).natDegree ≤ (hi a).toNat :=
  natDegree_sum_le_of_forall_le _ _ fun u hu =>
    (natDegree_C_mul_X_pow_le _ _).trans (Int.toNat_le_toNat (mem_Icc.mp hu).2)

theorem X_pow_dvd_gX (lo hi : Idx m₁ m₂ m₃ → ℤ) (a : Idx m₁ m₂ m₃) :
    X ^ (lo a).toNat ∣ genX lo hi a :=
  Finset.dvd_sum fun u hu =>
    dvd_mul_of_dvd_right (pow_dvd_pow X (Int.toNat_le_toNat (mem_Icc.mp hu).1)) _

theorem coeff_gX (lo hi : Idx m₁ m₂ m₃ → ℤ) (a : Idx m₁ m₂ m₃) (n : ℤ) (h0 : 0 ≤ lo a)
    (hn : n ∈ Icc (lo a) (hi a)) : (genX lo hi a).coeff n.toNat = MvPolynomial.X (a, n) := by
  rw [genX, finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro u hu hne
    rw [coeff_C_mul_X_pow, if_neg]
    intro h
    apply hne
    have h1 := (mem_Icc.mp hu).1
    have h2 := (mem_Icc.mp hn).1
    have e1 := Int.toNat_of_nonneg (le_trans h0 h1)
    have e2 := Int.toNat_of_nonneg (le_trans h0 h2)
    omega
  · intro h; exact absurd hn h

/-- the expansion of `g(T^Q, X(T))` over the terms of `g` -/
theorem gRoot_eq_sum (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    genRoot Q lo hi g = ∑ c ∈ g.support, C (MvPolynomial.C (g.coeff c)) *
      (X ^ (Q * c none) * ∏ a : Idx m₁ m₂ m₃, genX lo hi a ^ c (some a)) := by
  conv_lhs => rw [genRoot, g.as_sum, map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [Option.elim, ← pow_mul]

/-- top of one term -/
theorem term_top (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : ZX m₁ m₂ m₃ →₀ ℕ)
    (hw : ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a) :
    (X ^ (Q * c none) * ∏ a : Idx m₁ m₂ m₃, genX lo hi a ^ c (some a)).natDegree ≤
        wt Q (fun a => (hi a).toNat) c ∧
      (X ^ (Q * c none) * ∏ a : Idx m₁ m₂ m₃, genX lo hi a ^ c (some a)).coeff
        (wt Q (fun a => (hi a).toNat) c) =
        ∏ a : Idx m₁ m₂ m₃, (MvPolynomial.X (a, hi a)) ^ c (some a) := by
  have hdeg : ∀ a ∈ (univ : Finset (Idx m₁ m₂ m₃)),
      (genX lo hi a ^ c (some a)).natDegree ≤ c (some a) * (hi a).toNat :=
    fun a _ => natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_gX_le lo hi a))
  have hcoeff : ∀ a : Idx m₁ m₂ m₃, (genX lo hi a ^ c (some a)).coeff (c (some a) * (hi a).toNat) =
      MvPolynomial.X (a, hi a) ^ c (some a) := by
    intro a
    by_cases hc : c (some a) = 0
    · simp [hc]
    · obtain ⟨h0, h1⟩ := hw a hc
      rw [coeff_pow_of_natDegree_le (natDegree_gX_le lo hi a),
        coeff_gX lo hi a (hi a) h0 (mem_Icc.mpr ⟨h1, le_rfl⟩)]
  refine ⟨?_, ?_⟩
  · refine (natDegree_mul_le).trans ?_
    rw [wt]
    exact Nat.add_le_add (natDegree_X_pow_le _) (natDegree_prod_le_of_le _ _ _ hdeg)
  · rw [wt, add_comm, coeff_X_pow_mul, coeff_prod_of_le _ _ _ hdeg]
    exact Finset.prod_congr rfl fun a _ => hcoeff a

/-- bottom of one term -/
theorem term_bot (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (c : ZX m₁ m₂ m₃ →₀ ℕ)
    (hw : ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a) :
    X ^ (wt Q (fun a => (lo a).toNat) c) ∣
        (X ^ (Q * c none) * ∏ a : Idx m₁ m₂ m₃, genX lo hi a ^ c (some a)) ∧
      (X ^ (Q * c none) * ∏ a : Idx m₁ m₂ m₃, genX lo hi a ^ c (some a)).coeff
        (wt Q (fun a => (lo a).toNat) c) =
        ∏ a : Idx m₁ m₂ m₃, (MvPolynomial.X (a, lo a)) ^ c (some a) := by
  have hd : ∀ a ∈ (univ : Finset (Idx m₁ m₂ m₃)),
      X ^ (c (some a) * (lo a).toNat) ∣ genX lo hi a ^ c (some a) :=
    fun a _ => (coeff_pow_of_dvd _ _ _ (X_pow_dvd_gX lo hi a)).1
  obtain ⟨hdv, hco⟩ := dvd_coeff_prod_of_dvd _ _ _ hd
  have hcoeff : ∀ a : Idx m₁ m₂ m₃, (genX lo hi a ^ c (some a)).coeff (c (some a) * (lo a).toNat) =
      MvPolynomial.X (a, lo a) ^ c (some a) := by
    intro a
    by_cases hc : c (some a) = 0
    · simp [hc]
    · obtain ⟨h0, h1⟩ := hw a hc
      rw [(coeff_pow_of_dvd _ _ _ (X_pow_dvd_gX lo hi a)).2,
        coeff_gX lo hi a (lo a) h0 (mem_Icc.mpr ⟨le_rfl, h1⟩)]
  refine ⟨?_, ?_⟩
  · rw [wt, pow_add]
    exact mul_dvd_mul_left _ hdv
  · rw [wt, add_comm, coeff_X_pow_mul, hco]
    exact Finset.prod_congr rfl fun a _ => hcoeff a

variable (Q : ℕ) (lo hi : Idx m₁ m₂ m₃ → ℤ) (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ)

/-- **top coefficient** of the generic `g(T^Q, X(T))` -/
theorem gRoot_top (hw : ∀ c ∈ g.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a) (U : ℕ)
    (hU : ∀ c ∈ g.support, wt Q (fun a => (hi a).toNat) c ≤ U) :
    (genRoot Q lo hi g).natDegree ≤ U ∧
      (genRoot Q lo hi g).coeff U = ∑ c ∈ g.support.filter (fun c => wt Q (fun a => (hi a).toNat) c = U),
        MvPolynomial.C (g.coeff c) * ∏ a : Idx m₁ m₂ m₃, (MvPolynomial.X (a, hi a)) ^ c (some a) := by
  rw [gRoot_eq_sum]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun c hc =>
    (natDegree_C_mul_le _ _).trans ((term_top Q lo hi c (hw c hc)).1.trans (hU c hc)), ?_⟩
  rw [finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [coeff_C_mul]
  split_ifs with h
  · rw [← h, (term_top Q lo hi c (hw c hc)).2]
  · rw [coeff_eq_zero_of_natDegree_lt, mul_zero]
    exact lt_of_le_of_lt (term_top Q lo hi c (hw c hc)).1 (lt_of_le_of_ne (hU c hc) h)

/-- **bottom coefficient** of the generic `g(T^Q, X(T))` -/
theorem gRoot_bot (hw : ∀ c ∈ g.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a) (L : ℕ)
    (hL : ∀ c ∈ g.support, L ≤ wt Q (fun a => (lo a).toNat) c) :
    X ^ L ∣ genRoot Q lo hi g ∧
      (genRoot Q lo hi g).coeff L = ∑ c ∈ g.support.filter (fun c => wt Q (fun a => (lo a).toNat) c = L),
        MvPolynomial.C (g.coeff c) * ∏ a : Idx m₁ m₂ m₃, (MvPolynomial.X (a, lo a)) ^ c (some a) := by
  rw [gRoot_eq_sum]
  refine ⟨Finset.dvd_sum fun c hc => dvd_mul_of_dvd_right
    ((pow_dvd_pow X (hL c hc)).trans (term_bot Q lo hi c (hw c hc)).1) _, ?_⟩
  rw [finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [coeff_C_mul]
  split_ifs with h
  · rw [← h, (term_bot Q lo hi c (hw c hc)).2]
  · obtain ⟨q, hq⟩ := (term_bot Q lo hi c (hw c hc)).1
    rw [hq, coeff_X_pow_mul', if_neg, mul_zero]
    exact not_le.mpr (lt_of_le_of_ne (hL c hc) (Ne.symm h))

/-- tying terms do not cancel: distinct terms give distinct monomials -/
theorem tie_ne_zero' (p : Idx m₁ m₂ m₃ → ℤ)
    (A : Finset (ZX m₁ m₂ m₃ →₀ ℕ)) (hA : A ⊆ g.support) (hne : A.Nonempty)
    (hnone : ∀ c ∈ A, ∀ c' ∈ A, (∀ a, c (some a) = c' (some a)) → c none = c' none) :
    ∑ c ∈ A, MvPolynomial.C (g.coeff c) *
      ∏ a : Idx m₁ m₂ m₃, (MvPolynomial.X (a, p a) : MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ) ^ c (some a)
        ≠ 0 := by
  classical
  let κ : (ZX m₁ m₂ m₃ →₀ ℕ) → (Idx m₁ m₂ m₃ × ℤ →₀ ℕ) :=
    fun c => ∑ a : Idx m₁ m₂ m₃, Finsupp.single (a, p a) (c (some a))
  have hκ : ∀ c a, κ c (a, p a) = c (some a) := by
    intro c a
    simp only [κ, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro h; exact hb (Prod.mk.inj h).1.symm
    · intro h; exact absurd (mem_univ a) h
  have hmono : ∀ c, ∏ a : Idx m₁ m₂ m₃,
      (MvPolynomial.X (a, p a) : MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ) ^ c (some a) =
        MvPolynomial.monomial (κ c) 1 := by
    intro c
    simp only [κ, MvPolynomial.X_pow_eq_monomial]
    rw [MvPolynomial.monomial_sum_one]
  have hinj : ∀ c ∈ A, ∀ c' ∈ A, κ c = κ c' → c = c' := by
    intro c hc c' hc' h
    have hs : ∀ a, c (some a) = c' (some a) := fun a => by rw [← hκ c a, ← hκ c' a, h]
    have hn : c none = c' none := hnone c hc c' hc' hs
    ext o
    cases o with
    | none => exact hn
    | some a => exact hs a
  obtain ⟨c₀, hc₀⟩ := hne
  intro hsum
  have := congrArg (fun q : MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ => q.coeff (κ c₀)) hsum
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single c₀] at this
  · rw [hmono, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl] at this
    exact (MvPolynomial.mem_support_iff.mp (hA hc₀)) this
  · intro c hc hne'
    rw [hmono, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
    exact fun h => hne' (hinj c hc c₀ hc₀ h.symm)
  · intro h; exact absurd hc₀ h

theorem tie_ne_zero (hQ : 0 < Q) (p : Idx m₁ m₂ m₃ → ℤ) (W : ℕ)
    (A : Finset (ZX m₁ m₂ m₃ →₀ ℕ)) (hA : A ⊆ g.support) (hne : A.Nonempty)
    (hW : ∀ c ∈ A, wt Q (fun a => (p a).toNat) c = W) :
    ∑ c ∈ A, MvPolynomial.C (g.coeff c) *
      ∏ a : Idx m₁ m₂ m₃, (MvPolynomial.X (a, p a) : MvPolynomial (Idx m₁ m₂ m₃ × ℤ) ℂ) ^ c (some a)
        ≠ 0 := by
  refine tie_ne_zero' g p A hA hne fun c hc c' hc' hs => ?_
  have h1 := hW c hc
  have h2 := hW c' hc'
  simp only [wt, hs] at h1 h2
  have : Q * c none = Q * c' none := by omega
  exact Nat.eq_of_mul_eq_mul_left hQ this

end Circle.S5
