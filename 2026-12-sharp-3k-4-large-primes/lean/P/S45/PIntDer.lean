import P.S45.PIntDefs

/-!
# S45/PIntDer — `PDerExists`: the derivations `∂_{P_c}` of `F = Frac ℂ(P)[T,T⁻¹]`

Construction: a ring homomorphism `Ψ_c : F → F[ε]` (dual numbers) with `fst ∘ Ψ_c = id`, built in three steps
(polynomials, `ℂ(P)`, Laurent polynomials, `F`); `∂_c f` is the `ε`-coefficient of `Ψ_c f`.
Integrality: write `f = a(τ)/g(τ)` with `a, g ∈ ℂ(P)[X]` coprime, `τ = T` or `T⁻¹` (whichever has `w τ ≤ 1`).
-/

open MvPolynomial Circle

noncomputable section

namespace Circle.S45.PInt

open Sep

section Abstract

variable {K F : Type} [Field K] [Field F] (ι : K →+* F) (τ : F)

theorem frac_of_closure (hgen : ∀ f : F, f ∈ Subfield.closure (Set.range ι ∪ {τ})) (f : F) :
    ∃ a g : Polynomial K, Polynomial.eval₂ ι τ g ≠ 0 ∧
      f = Polynomial.eval₂ ι τ a / Polynomial.eval₂ ι τ g := by
  refine Subfield.closure_induction (motive := fun x _ => ∃ a g : Polynomial K,
    Polynomial.eval₂ ι τ g ≠ 0 ∧ x = Polynomial.eval₂ ι τ a / Polynomial.eval₂ ι τ g)
    ?_ ?_ ?_ ?_ ?_ ?_ (hgen f)
  · rintro x (⟨k, rfl⟩ | rfl)
    · exact ⟨Polynomial.C k, 1, by simp, by simp⟩
    · exact ⟨Polynomial.X, 1, by simp, by simp⟩
  · exact ⟨1, 1, by simp, by simp⟩
  · rintro x y _ _ ⟨a, g, hg, rfl⟩ ⟨a', g', hg', rfl⟩
    refine ⟨a * g' + a' * g, g * g', by simp [Polynomial.eval₂_mul, hg, hg'], ?_⟩
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add]
    field_simp
  · rintro x _ ⟨a, g, hg, rfl⟩
    exact ⟨-a, g, hg, by simp [Polynomial.eval₂_neg, neg_div]⟩
  · rintro x _ ⟨a, g, hg, rfl⟩
    by_cases ha : Polynomial.eval₂ ι τ a = 0
    · exact ⟨0, 1, by simp, by simp [ha]⟩
    · exact ⟨g, a, ha, by simp⟩
  · rintro x y _ _ ⟨a, g, hg, rfl⟩ ⟨a', g', hg', rfl⟩
    refine ⟨a * a', g * g', by simp [Polynomial.eval₂_mul, hg, hg'], ?_⟩
    simp only [Polynomial.eval₂_mul]
    field_simp

theorem frac_coprime (hgen : ∀ f : F, f ∈ Subfield.closure (Set.range ι ∪ {τ})) (f : F) :
    ∃ a g u v : Polynomial K, Polynomial.eval₂ ι τ g ≠ 0 ∧
      f = Polynomial.eval₂ ι τ a / Polynomial.eval₂ ι τ g ∧ u * a + v * g = 1 := by
  classical
  obtain ⟨a, g, hg, rfl⟩ := frac_of_closure ι τ hgen f
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a g
  obtain ⟨g', hg'⟩ := EuclideanDomain.gcd_dvd_right a g
  have hd0 : EuclideanDomain.gcd a g ≠ 0 := by
    intro h; apply hg0; rw [hg', h, zero_mul]
  have hb := EuclideanDomain.gcd_eq_gcd_ab a g
  have h1 : EuclideanDomain.gcdA a g * a' + EuclideanDomain.gcdB a g * g' = 1 := by
    apply mul_left_cancel₀ hd0
    calc EuclideanDomain.gcd a g * (EuclideanDomain.gcdA a g * a' + EuclideanDomain.gcdB a g * g')
        = (EuclideanDomain.gcd a g * a') * EuclideanDomain.gcdA a g +
          (EuclideanDomain.gcd a g * g') * EuclideanDomain.gcdB a g := by ring
      _ = EuclideanDomain.gcd a g := by rw [← ha', ← hg']; exact hb.symm
      _ = EuclideanDomain.gcd a g * 1 := (mul_one _).symm
  have e1 : Polynomial.eval₂ ι τ a =
      Polynomial.eval₂ ι τ (EuclideanDomain.gcd a g) * Polynomial.eval₂ ι τ a' := by
    rw [← Polynomial.eval₂_mul, ← ha']
  have e2 : Polynomial.eval₂ ι τ g =
      Polynomial.eval₂ ι τ (EuclideanDomain.gcd a g) * Polynomial.eval₂ ι τ g' := by
    rw [← Polynomial.eval₂_mul, ← hg']
  have hd : Polynomial.eval₂ ι τ (EuclideanDomain.gcd a g) ≠ 0 := by
    intro h; apply hg; rw [e2, h, zero_mul]
  have hg'' : Polynomial.eval₂ ι τ g' ≠ 0 := by
    intro h; apply hg; rw [e2, h, mul_zero]
  refine ⟨a', g', _, _, hg'', ?_, h1⟩
  rw [e1, e2]
  field_simp

theorem int_of_gen {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation F Γ) (δ : F → F)
    (hadd : ∀ f g, δ (f + g) = δ f + δ g) (hmul : ∀ f g, δ (f * g) = f * δ g + g * δ f)
    (hgen : ∀ f : F, f ∈ Subfield.closure (Set.range ι ∪ {τ}))
    (hι : ∀ k, w (ι k) ≤ 1) (hδι : ∀ k, w (δ (ι k)) ≤ 1) (hτ : w τ ≤ 1) (hδτ : δ τ = 0)
    (f : F) (hf : w f ≤ 1) : w (δ f) ≤ 1 := by
  have key : ∀ b : Polynomial K, w (b.eval₂ ι τ) ≤ 1 ∧ w (δ (b.eval₂ ι τ)) ≤ 1 := by
    intro b
    induction b using Polynomial.induction_on with
    | C a => simpa using ⟨hι a, hδι a⟩
    | add p q hp hq =>
      rw [Polynomial.eval₂_add, hadd]
      exact ⟨w.map_add_le hp.1 hq.1, w.map_add_le hp.2 hq.2⟩
    | monomial n a h =>
      have e : (Polynomial.C a * Polynomial.X ^ (n + 1)).eval₂ ι τ =
          (Polynomial.C a * Polynomial.X ^ n).eval₂ ι τ * τ := by
        simp [Polynomial.eval₂_mul, pow_succ, mul_assoc]
      rw [e, hmul, hδτ, mul_zero, zero_add, map_mul, map_mul]
      exact ⟨mul_le_one h.1 hτ, mul_le_one hτ h.2⟩
  obtain ⟨a, g, u, v, hg, rfl, huv⟩ := frac_coprime ι τ hgen f
  have huv' : u.eval₂ ι τ * a.eval₂ ι τ + v.eval₂ ι τ * g.eval₂ ι τ = 1 := by
    rw [← Polynomial.eval₂_mul, ← Polynomial.eval₂_mul, ← Polynomial.eval₂_add, huv,
      Polynomial.eval₂_one]
  have hG1 : w (g.eval₂ ι τ) = 1 := by
    refine le_antisymm (key g).1 (not_lt.1 fun hlt => ?_)
    have hA : w (a.eval₂ ι τ) < 1 := by
      have : a.eval₂ ι τ = a.eval₂ ι τ / g.eval₂ ι τ * g.eval₂ ι τ := by field_simp
      rw [this, map_mul]
      exact (mul_le_mul' hf le_rfl).trans_lt (by rwa [one_mul])
    have : w (1 : F) < 1 := by
      rw [← huv']
      refine w.map_add_lt ?_ ?_
      · rw [map_mul]; exact (mul_le_mul' (key u).1 le_rfl).trans_lt (by rwa [one_mul])
      · rw [map_mul]; exact (mul_le_mul' (key v).1 le_rfl).trans_lt (by rwa [one_mul])
    simp at this
  have hq : δ (a.eval₂ ι τ) = a.eval₂ ι τ / g.eval₂ ι τ * δ (g.eval₂ ι τ) +
      g.eval₂ ι τ * δ (a.eval₂ ι τ / g.eval₂ ι τ) := by
    rw [← hmul]; congr 1; field_simp
  have hq' : δ (a.eval₂ ι τ / g.eval₂ ι τ) =
      (δ (a.eval₂ ι τ) - a.eval₂ ι τ / g.eval₂ ι τ * δ (g.eval₂ ι τ)) / g.eval₂ ι τ := by
    rw [eq_div_iff hg, hq]; ring
  rw [hq', map_div₀, hG1, div_one]
  exact w.map_sub_le (key a).2 (by rw [map_mul]; exact mul_le_one hf (key g).2)

end Abstract

section Concrete

variable {σ : Type} [DecidableEq σ] {kk F : Type} [Field kk] [Field F]
  [Algebra (MvPolynomial σ ℂ) kk] [IsFractionRing (MvPolynomial σ ℂ) kk]
  [Algebra (LaurentPolynomial kk) F] [IsFractionRing (LaurentPolynomial kk) F]

variable (kk F) in
/-- `T` -/
def TFg : F := algebraMap (LaurentPolynomial kk) F (LaurentPolynomial.T 1)

variable (kk F) in
/-- `cF` as a ring homomorphism -/
def cFhom : kk →+* F :=
  (algebraMap (LaurentPolynomial kk) F).comp LaurentPolynomial.C

omit [IsFractionRing (LaurentPolynomial kk) F] in
theorem algT (n : ℤ) :
    algebraMap (LaurentPolynomial kk) F (LaurentPolynomial.T n) =
      (TFg kk F) ^ n := by
  have hnat : ∀ k : ℕ, algebraMap (LaurentPolynomial kk) F
      (LaurentPolynomial.T (k : ℤ)) = (TFg kk F) ^ k := by
    intro k; rw [TFg, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using hnat k
  · rw [zpow_neg, zpow_natCast, ← hnat k]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← LaurentPolynomial.T_add]; simp

omit [IsFractionRing (LaurentPolynomial kk) F] in
theorem TF_ne : (TFg kk F) ≠ 0 := by
  intro h
  have h1 := algT (kk := kk) (F := F) 0
  have h2 := algT (kk := kk) (F := F) 1
  rw [zpow_one] at h2
  have : (1 : F) = 0 := by
    have h3 := algT (kk := kk) (F := F) (-1)
    have h4 : algebraMap (LaurentPolynomial kk) F
        (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    rw [map_mul, h2, h, mul_zero] at h4
    exact h4.symm
  exact one_ne_zero this

theorem gen_TF (τ : F)
    (hτ : (TFg kk F) ∈ Subfield.closure (Set.range ((cFhom kk F)) ∪ {τ}))
    (f : F) :
    f ∈ Subfield.closure (Set.range ((cFhom kk F)) ∪ {τ}) := by
  have key : ∀ p : LaurentPolynomial kk,
      algebraMap (LaurentPolynomial kk) F p ∈
        Subfield.closure (Set.range ((cFhom kk F)) ∪ {τ}) := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | C_mul_T n a =>
      rw [map_mul, algT]
      exact mul_mem (Subfield.subset_closure (Or.inl ⟨a, rfl⟩)) (zpow_mem hτ n)
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := LaurentPolynomial kk) f
  exact div_mem (key a) (key b)

/-- step 1: polynomials -/
def Phi1 (kk F : Type) [Field kk] [Field F]
    [Algebra (MvPolynomial σ ℂ) kk] [IsFractionRing (MvPolynomial σ ℂ) kk]
    [Algebra (LaurentPolynomial kk) F] [IsFractionRing (LaurentPolynomial kk) F] (c : σ) :
    MvPolynomial σ ℂ →+* TrivSqZeroExt F F :=
  MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom F F).comp
      (((cFhom kk F)).comp ((algebraMap (MvPolynomial σ ℂ) kk).comp MvPolynomial.C)))
    (fun a => TrivSqZeroExt.inl ((cFhom kk F) (algebraMap (MvPolynomial σ ℂ) kk (MvPolynomial.X a))) + TrivSqZeroExt.inr (if a = c then 1 else 0))

theorem Phi1_C (c : σ) (x : ℂ) :
    Phi1 kk F c (MvPolynomial.C x) = TrivSqZeroExt.inl ((cFhom kk F) (algebraMap (MvPolynomial σ ℂ) kk (MvPolynomial.C x))) := by
  simp [Phi1]

theorem Phi1_X (c a : σ) :
    Phi1 kk F c (MvPolynomial.X a) =
      TrivSqZeroExt.inl ((cFhom kk F) (algebraMap (MvPolynomial σ ℂ) kk (MvPolynomial.X a))) + TrivSqZeroExt.inr (if a = c then 1 else 0) := by
  simp [Phi1]

theorem fst_Phi1 (c : σ) (p : MvPolynomial σ ℂ) :
    (Phi1 kk F c p).fst = (cFhom kk F) (algebraMap (MvPolynomial σ ℂ) kk p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [Phi1_C]; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp => 
    rw [map_mul, map_mul, map_mul, TrivSqZeroExt.fst_mul, hp, Phi1_X]
    split_ifs <;> simp

theorem snd_Phi1 (c : σ) (p : MvPolynomial σ ℂ) :
    ∃ k : kk, (Phi1 kk F c p).snd = (cFhom kk F) k := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by rw [Phi1_C]; simp⟩
  | add p q hp hq =>
    obtain ⟨k, hk⟩ := hp
    obtain ⟨k', hk'⟩ := hq
    exact ⟨k + k', by simp [hk, hk']⟩
  | mul_X p a hp =>
    obtain ⟨k, hk⟩ := hp
    refine ⟨algebraMap (MvPolynomial σ ℂ) kk p * (if a = c then 1 else 0) +
      k * algebraMap (MvPolynomial σ ℂ) kk (MvPolynomial.X a), ?_⟩
    rw [map_mul, TrivSqZeroExt.snd_mul, hk, fst_Phi1, Phi1_X]
    split_ifs <;> simp

theorem Phi1_unit (c : σ) (y : nonZeroDivisors (MvPolynomial σ ℂ)) :
    IsUnit (Phi1 kk F c (y : MvPolynomial σ ℂ)) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_Phi1, isUnit_iff_ne_zero]
  exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
    (nonZeroDivisors.coe_ne_zero y))

/-- step 2: `ℂ(P)` -/
def Psi1 (kk F : Type) [Field kk] [Field F]
    [Algebra (MvPolynomial σ ℂ) kk] [IsFractionRing (MvPolynomial σ ℂ) kk]
    [Algebra (LaurentPolynomial kk) F] [IsFractionRing (LaurentPolynomial kk) F] (c : σ) : kk →+* TrivSqZeroExt F F :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial σ ℂ)) (g := Phi1 kk F c) (Phi1_unit c)

theorem Psi1_alg (c : σ) (p : MvPolynomial σ ℂ) :
    Psi1 kk F c (algebraMap (MvPolynomial σ ℂ) kk p) = Phi1 kk F c p :=
  IsLocalization.lift_eq _ _

theorem Psi1_frac (c : σ) (k : kk) :
    ∃ a b : MvPolynomial σ ℂ,
      algebraMap (MvPolynomial σ ℂ) kk b ≠ 0 ∧
      k * algebraMap (MvPolynomial σ ℂ) kk b =
        algebraMap (MvPolynomial σ ℂ) kk a ∧
      Psi1 kk F c k * Phi1 kk F c b = Phi1 kk F c a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℂ) k
  have hb' : algebraMap (MvPolynomial σ ℂ) kk b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hb)
  refine ⟨a, b, hb', div_mul_cancel₀ _ hb', ?_⟩
  rw [← Psi1_alg, ← Psi1_alg, ← map_mul, div_mul_cancel₀ _ hb']

theorem fst_Psi1 (c : σ) (k : kk) : (Psi1 kk F c k).fst = (cFhom kk F) k := by
  obtain ⟨a, b, hb, hk, h⟩ := Psi1_frac (F := F) c k
  have h' := congrArg TrivSqZeroExt.fst h
  rw [TrivSqZeroExt.fst_mul, fst_Phi1, fst_Phi1, ← hk, map_mul] at h'
  exact mul_right_cancel₀ ((map_ne_zero _).2 hb) h'

theorem snd_Psi1 (c : σ) (k : kk) :
    ∃ k' : kk, (Psi1 kk F c k).snd = (cFhom kk F) k' := by
  obtain ⟨a, b, hb, hk, h⟩ := Psi1_frac (F := F) c k
  obtain ⟨ka, hka⟩ := snd_Phi1 (kk := kk) (F := F) c a
  obtain ⟨kb, hkb⟩ := snd_Phi1 (kk := kk) (F := F) c b
  have h' := congrArg TrivSqZeroExt.snd h
  rw [TrivSqZeroExt.snd_mul, fst_Phi1, fst_Psi1, hka, hkb] at h'
  simp only [smul_eq_mul, op_smul_eq_mul] at h'
  refine ⟨(ka - k * kb) / algebraMap (MvPolynomial σ ℂ) kk b, ?_⟩
  rw [map_div₀, map_sub, map_mul, eq_div_iff ((map_ne_zero _).2 hb), ← h']
  ring

variable (kk F) in
/-- the unit `T` of the dual numbers -/
def uT : (TrivSqZeroExt F F)ˣ :=
  Units.map (TrivSqZeroExt.inlHom F F).toMonoidHom (Units.mk0 (TFg kk F) TF_ne)

omit [IsFractionRing (LaurentPolynomial kk) F] in
theorem uT_zpow (n : ℤ) :
    (((uT kk F) ^ n : (TrivSqZeroExt F F)ˣ) :
      TrivSqZeroExt F F) = TrivSqZeroExt.inl ((TFg kk F) ^ n) := by
  rw [uT, ← map_zpow, Units.coe_map]
  simp [TrivSqZeroExt.inlHom]

/-- step 3: Laurent polynomials -/
def Phi2 (kk F : Type) [Field kk] [Field F]
    [Algebra (MvPolynomial σ ℂ) kk] [IsFractionRing (MvPolynomial σ ℂ) kk]
    [Algebra (LaurentPolynomial kk) F] [IsFractionRing (LaurentPolynomial kk) F] (c : σ) :
    LaurentPolynomial kk →+* TrivSqZeroExt F F :=
  LaurentPolynomial.eval₂ (Psi1 kk F c) (uT kk F)

theorem fst_Phi2 (c : σ) (p : LaurentPolynomial kk) :
    (Phi2 kk F c p).fst = algebraMap (LaurentPolynomial kk) F p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    rw [Phi2, LaurentPolynomial.eval₂_C_mul_T, uT_zpow, TrivSqZeroExt.fst_mul, fst_Psi1, map_mul, algT]
    rfl

theorem Phi2_unit (c : σ) (y : nonZeroDivisors (LaurentPolynomial kk)) :
    IsUnit (Phi2 kk F c (y : LaurentPolynomial kk)) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_Phi2, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.coe_ne_zero y)

/-- step 4: `F` -/
def Psi (kk F : Type) [Field kk] [Field F]
    [Algebra (MvPolynomial σ ℂ) kk] [IsFractionRing (MvPolynomial σ ℂ) kk]
    [Algebra (LaurentPolynomial kk) F] [IsFractionRing (LaurentPolynomial kk) F] (c : σ) : F →+* TrivSqZeroExt F F :=
  IsLocalization.lift (M := nonZeroDivisors (LaurentPolynomial kk)) (g := Phi2 kk F c) (Phi2_unit c)

theorem Psi_alg (c : σ) (p : LaurentPolynomial kk) :
    Psi kk F c (algebraMap (LaurentPolynomial kk) F p) = Phi2 kk F c p :=
  IsLocalization.lift_eq _ _

theorem fst_Psi (c : σ) (f : F) : (Psi kk F c f).fst = f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := LaurentPolynomial kk) f
  have hb' : algebraMap (LaurentPolynomial kk) F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hb)
  have h : Psi kk F c (algebraMap (LaurentPolynomial kk) F a /
      algebraMap (LaurentPolynomial kk) F b) * Phi2 kk F c b = Phi2 kk F c a := by
    rw [← Psi_alg, ← Psi_alg, ← map_mul, div_mul_cancel₀ _ hb']
  have h' := congrArg TrivSqZeroExt.fst h
  rw [TrivSqZeroExt.fst_mul, fst_Phi2, fst_Phi2] at h'
  rw [eq_div_iff hb', h']

/-- `∂_{P_c}` -/
def der (kk F : Type) [Field kk] [Field F]
    [Algebra (MvPolynomial σ ℂ) kk] [IsFractionRing (MvPolynomial σ ℂ) kk]
    [Algebra (LaurentPolynomial kk) F] [IsFractionRing (LaurentPolynomial kk) F] (c : σ) (f : F) : F := (Psi kk F c f).snd

theorem der_add (c : σ) (f g : F) : der kk F c (f + g) = der kk F c f + der kk F c g := by
  simp [der]

theorem der_mul (c : σ) (f g : F) :
    der kk F c (f * g) = f * der kk F c g + g * der kk F c f := by
  simp only [der, map_mul, TrivSqZeroExt.snd_mul, fst_Psi, smul_eq_mul, op_smul_eq_mul]
  ring

theorem der_T (c : σ) (n : ℤ) :
    der kk F c (algebraMap (LaurentPolynomial kk) F (LaurentPolynomial.T n)) = 0 := by
  rw [der, Psi_alg, Phi2, LaurentPolynomial.eval₂_T, uT_zpow, TrivSqZeroExt.snd_inl]

theorem der_cF (c : σ) (k : kk) : der kk F c ((cFhom kk F) k : F) = (Psi1 kk F c k).snd := by
  rw [der, cFhom, RingHom.comp_apply, Psi_alg, Phi2, LaurentPolynomial.eval₂_C]

end Concrete

theorem alg_C {m₁ m₂ m₃ : ℕ} (x : ℂ) :
    algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) (MvPolynomial.C x) =
      algebraMap ℂ (Fp m₁ m₂ m₃) x := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃),
    MvPolynomial.algebraMap_eq]

/-- the derivations `∂_{p_c}` exist -/
theorem pDerExists : PDerExists := by
  intro m₁ m₂ m₃
  have hcF : ∀ k : Fp m₁ m₂ m₃, cF k = (cFhom (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃)) k := fun _ => rfl
  have hTF : (TF : FTA m₁ m₂ m₃) = (TFg (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃)) := rfl
  refine ⟨fun c f => der (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃) c f, der_add, der_mul, der_T, ?_, ?_, ?_⟩
  · intro c k
    rw [show (cC k : FTA m₁ m₂ m₃) = cF (algebraMap ℂ (Fp m₁ m₂ m₃) k) from rfl, hcF, der_cF, ← alg_C,
      Psi1_alg, Phi1_C, TrivSqZeroExt.snd_inl]
  · intro c a
    rw [pF, hcF, der_cF, Psi1_alg, Phi1_X]
    split_ifs <;> simp
  · intro Γ _ w hw c f hf
    have hδι : ∀ k : Fp m₁ m₂ m₃, w (der (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃) c (cFhom (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃) k)) ≤ 1 := by
      intro k
      obtain ⟨k', hk'⟩ := snd_Psi1 (F := FTA m₁ m₂ m₃) c k
      rw [der_cF, hk']
      exact hw k'
    have hT1 : der (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃) c (TFg (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃)) = 0 := der_T c 1
    by_cases h : w (TFg (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃)) ≤ 1
    · exact int_of_gen (cFhom (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃)) (TFg (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃)) w (der (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃) c) (der_add c) (der_mul c)
        (gen_TF _ (Subfield.subset_closure (Or.inr rfl))) hw hδι h hT1 f hf
    · have hinv : der (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃) c ((TFg (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃))⁻¹) = 0 := by
        have := der_T (kk := Fp m₁ m₂ m₃) (F := FTA m₁ m₂ m₃) c (-1)
        rwa [algT, zpow_neg, zpow_one] at this
      refine int_of_gen (cFhom (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃)) (TFg (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃))⁻¹ w (der (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃) c) (der_add c)
        (der_mul c) (gen_TF _ ?_) hw hδι ?_ hinv f hf
      · have := inv_mem (Subfield.subset_closure
          (s := Set.range (cFhom (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃)) ∪
            {(TFg (Fp m₁ m₂ m₃) (FTA m₁ m₂ m₃))⁻¹}) (Or.inr rfl))
        rwa [inv_inv] at this
      · rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

end Circle.S45.PInt

#print axioms Circle.S45.PInt.pDerExists
