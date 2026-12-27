import P.S45.NormGridAlg

/-!
# S45/NormGridCount — `NormGrid` from the named inputs (`lem:w2-norm`, the substitution and the count)

`normGrid_of_inputs`: for a positive active orbit `Δ` (`IsPositiveActive`), the grid input `NormGrid` of the
corrected norm count holds at every large admissible order, from
* `PlaneSection`, `NormLine` (named inputs, `NormGridDefs`);
* `LhatGood` at every large order (the substituted `L̂ = L(T^Q, x(T,p))`: extreme exponents and zeros moving
  with `p`; `lem:w2-inputs`(a), Laurent-primitivity, `L(1,·) ≢ 0` on `E`) — proved in `NormGridGrid`.

Proof (`lem:w2-norm`): take the section `c` of `PlaneSection` (twist `k ≥ ηQ`), multiply by the band polynomial
(`c₁`, twist `k₁ = k − #band`, vanishing at the band points), and by `T^{k₁}` (`c₂`, a section of `ℋ_Q`).
`NormLine` for `c₁`: `N̂₁ = A/∏_{s∈𝒮}(T − T_s)`; for `c₂`: `N̂₂ = T^{k₁|Δ|} N̂₁` is regular at `∞`, so
`deg A ≤ |𝒮| − k₁`. The divisibility `g(z) N^k = L R` (`DividesPow`) specializes to `g(T^Q) N̂₁^k = L̂ R̂`, and
`L̂ = T^{lo} Λ`, `R̂` with denominators `T^N d^M` (`d` the denominator of `φ`). For generic `p`, `Λ` has no zero at
`0` and at the zeros of `g(T^Q) d`, so `Λ ∣ A^k W` with `W = g(T^Q) T^{N'} d^M` coprime to `Λ`. The vanishing at
`∞` is moved to `⌈εQ⌉` points `Z` off the zeros of `Λ` (`A' = A ∏_{t∈Z}(T − t)`).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

local notation "cl₀" => (![true, true, false] : Fin 3 → Bool)

/-! ### The substituted `L̂` (interface proved in `NormGridGrid`) -/

/-- **`L̂` at the order `Q`**: `L(T^Q, x(T,p)) = T^{lo} Λ_p(T)` with `Λ_p = Λt(p)` polynomial in `T` and `p`; for
generic `p`, `Λ_p(0) ≠ 0` and `deg Λ_p ≥ Q w(L) − κ`; for every `t ≠ 0`, `Λ_p(t)` is a nonzero polynomial in `p` -/
def LhatGood (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (κ : ℝ) : Prop :=
  ∃ (lo : ℤ) (Λt : MvPolynomial (Idx m₁ m₂ m₃) (Polynomial ℂ)) (h : MvPolynomial (Idx m₁ m₂ m₃) ℂ), h ≠ 0 ∧
    (∀ p, subst T Q cl₀ p L =
      RatFunc.X ^ lo * algebraMap _ RF (MvPolynomial.eval (fun a => Polynomial.C (p a)) Λt)) ∧
    (∀ p, MvPolynomial.eval p h ≠ 0 →
      (MvPolynomial.eval (fun a => Polynomial.C (p a)) Λt).eval 0 ≠ 0 ∧
      (Q : ℝ) * width T 1 L ≤ (MvPolynomial.eval (fun a => Polynomial.C (p a)) Λt).natDegree + κ) ∧
    (∀ t : ℂ, t ≠ 0 → MvPolynomial.map (Polynomial.evalRingHom t) Λt ≠ 0)

theorem eval_eval_C {σ : Type*} (Λt : MvPolynomial σ (Polynomial ℂ)) (p : σ → ℂ) (t : ℂ) :
    (MvPolynomial.eval (fun a => Polynomial.C (p a)) Λt).eval t =
      MvPolynomial.eval p (MvPolynomial.map (Polynomial.evalRingHom t) Λt) := by
  rw [MvPolynomial.eval_map]
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂Hom (RingHom.id _) (fun a => Polynomial.C (p a)) Λt) = _
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
  congr 1
  funext a
  simp

/-! ### Clearing denominators -/

/-- the `ℂ`-algebra of rational functions with denominator `T^N d^M` -/
def Clr (d : Polynomial ℂ) : Subalgebra ℂ RF where
  carrier := {f | ∃ N M : ℕ, ∃ P : Polynomial ℂ,
    (RatFunc.X : RF) ^ N * algebraMap _ RF d ^ M * f = algebraMap _ RF P}
  mul_mem' := by
    rintro f g ⟨N1, M1, P1, h1⟩ ⟨N2, M2, P2, h2⟩
    exact ⟨N1 + N2, M1 + M2, P1 * P2, by rw [map_mul, ← h1, ← h2]; ring⟩
  add_mem' := by
    rintro f g ⟨N1, M1, P1, h1⟩ ⟨N2, M2, P2, h2⟩
    refine ⟨N1 + N2, M1 + M2, Polynomial.X ^ N2 * d ^ M2 * P1 + Polynomial.X ^ N1 * d ^ M1 * P2, ?_⟩
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, ← h1, ← h2]
    ring
  algebraMap_mem' := fun r => ⟨0, 0, Polynomial.C r, by
    rw [pow_zero, pow_zero, one_mul, one_mul, RatFunc.algebraMap_C]; rfl⟩

theorem poly_mem_Clr (d P : Polynomial ℂ) : algebraMap _ RF P ∈ Clr d :=
  ⟨0, 0, P, by simp⟩

theorem zpow_mem_Clr (d : Polynomial ℂ) (u : ℤ) : (RatFunc.X : RF) ^ u ∈ Clr d := by
  have hX : (RatFunc.X : RF) ≠ 0 := RatFunc.X_ne_zero
  rcases le_or_gt 0 u with hu | hu
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hu
    exact ⟨0, 0, Polynomial.X ^ n, by simp [RatFunc.algebraMap_X]⟩
  · refine ⟨(-u).toNat, 0, 1, ?_⟩
    rw [pow_zero, mul_one, map_one, ← zpow_natCast, ← zpow_add₀ hX]
    have : ((-u).toNat : ℤ) + u = 0 := by omega
    rw [this, zpow_zero]

theorem subst_mem_Clr (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (d : Polynomial ℂ)
    (p : Idx m₁ m₂ m₃ → ℂ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) : subst T Q cl p f ∈ Clr d := by
  have hv : ∀ o, (Option.elim o (RatFunc.X ^ Q) (xT T Q cl p) : RF) ∈ Clr d := by
    intro o
    cases o with
    | none =>
      have := poly_mem_Clr d (Polynomial.X ^ Q)
      simpa [RatFunc.algebraMap_X] using this
    | some a =>
      show xT T Q cl p a ∈ Clr d
      refine Subalgebra.sum_mem _ fun a' _ => Subalgebra.mul_mem _ ?_
        (by rw [← RatFunc.algebraMap_C]; exact poly_mem_Clr _ _)
      unfold Gc
      split_ifs
      · exact Subalgebra.sum_mem _ fun u _ =>
          Subalgebra.mul_mem _ (by rw [← RatFunc.algebraMap_C]; exact poly_mem_Clr _ _) (zpow_mem_Clr d u)
      · exact Subalgebra.zero_mem _
  induction f using MvPolynomial.induction_on with
  | C r => rw [subst, aeval_C]; exact Subalgebra.algebraMap_mem _ _
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f o hf => rw [map_mul, subst, aeval_X]; exact Subalgebra.mul_mem _ hf (hv o)

/-- the common denominator of `φ` -/
def denomφ {r : ℕ} (φ : Fin r → RF) : Polynomial ℂ := ∏ j, (φ j).denom

theorem denomφ_ne_zero {r : ℕ} (φ : Fin r → RF) : denomφ φ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => (φ j).denom_ne_zero

theorem φ_mem_Clr {r : ℕ} (φ : Fin r → RF) (j : Fin r) : φ j ∈ Clr (denomφ φ) := by
  classical
  refine ⟨0, 1, (φ j).num * ∏ i ∈ Finset.univ.erase j, (φ i).denom, ?_⟩
  have hd : algebraMap (Polynomial ℂ) RF (φ j).denom ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact (φ j).denom_ne_zero
  have e : algebraMap (Polynomial ℂ) RF (φ j).denom * φ j = algebraMap _ RF (φ j).num := by
    have := RatFunc.num_div_denom (φ j)
    rw [div_eq_iff hd] at this
    rw [this, mul_comm]
  rw [denomφ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), pow_zero, one_mul, pow_one, map_mul,
    map_mul, mul_comm (algebraMap _ RF (φ j).denom), mul_assoc, e]
  ring

/-! ### Generic nonvanishing of `N̂` -/

theorem eval_normHatG (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) {r : ℕ}
    (Np : MvPolynomial (Fin r) (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) (φ : Fin r → RF) (p : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial.eval (fun a => RatFunc.C (p a)) (normHatG T Q cl Np φ) = normHat T Q cl Np φ p := by
  unfold normHatG normHat
  change (MvPolynomial.eval₂Hom (RingHom.id RF) (fun a => RatFunc.C (p a))) _ = _
  rw [MvPolynomial.hom_eval₂]
  have e : (MvPolynomial.eval₂Hom (RingHom.id RF) fun a => RatFunc.C (p a)).comp
      (substG T Q cl).toRingHom = (subst T Q cl p).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [substG, subst, MvPolynomial.algebraMap_eq]
    · cases o with
      | none => simp [substG, subst]
      | some a =>
        simp only [substG, subst, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, aeval_X, Option.elim, map_sum, map_mul, coe_eval₂Hom, eval₂_C, eval₂_X,
          RingHom.id_apply, xT, eval₂_sum]
        simp [eval₂_mul, eval₂_C, eval₂_X]
  rw [e]
  congr 1
  funext j
  simp

theorem exists_generic_ne {σ : Type*} (F : MvPolynomial σ RF) (hF : F ≠ 0) :
    ∃ h : MvPolynomial σ ℂ, h ≠ 0 ∧ ∀ p : σ → ℂ, MvPolynomial.eval p h ≠ 0 →
      MvPolynomial.eval (fun a => RatFunc.C (p a)) F ≠ 0 := by
  classical
  set S := F.support
  set D : Polynomial ℂ := ∏ m ∈ S, (F.coeff m).denom with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => (F.coeff m).denom_ne_zero
  have hcl : ∀ m ∈ S, ∃ Pm : Polynomial ℂ, algebraMap _ RF D * F.coeff m = algebraMap _ RF Pm := by
    intro m hm
    refine ⟨(F.coeff m).num * ∏ i ∈ S.erase m, (F.coeff i).denom, ?_⟩
    have hd : algebraMap (Polynomial ℂ) RF (F.coeff m).denom ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact (F.coeff m).denom_ne_zero
    have e : algebraMap (Polynomial ℂ) RF (F.coeff m).denom * F.coeff m =
        algebraMap _ RF (F.coeff m).num := by
      have := RatFunc.num_div_denom (F.coeff m)
      rw [div_eq_iff hd] at this
      rw [this, mul_comm]
    rw [hD, ← Finset.mul_prod_erase _ _ hm, map_mul, map_mul, mul_comm (algebraMap _ RF (F.coeff m).denom),
      mul_assoc, e]
    ring
  choose! Pm hPm using hcl
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ ∈ S := by
    by_contra hne; push Not at hne
    exact hF (MvPolynomial.ext _ _ fun m => by
      by_contra hc; exact hne m (MvPolynomial.mem_support_iff.2 hc))
  have hP0 : Pm m₀ ≠ 0 := by
    intro h0
    have := hPm m₀ hm₀
    rw [h0, map_zero, mul_eq_zero] at this
    rcases this with h | h
    · exact hD0 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 h)
    · exact (MvPolynomial.mem_support_iff.1 hm₀) h
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, (Pm m₀).eval t₀ ≠ 0 := by
    by_contra hc; push Not at hc
    exact hP0 (Polynomial.funext fun t => by simpa using hc t)
  refine ⟨∑ m ∈ S, MvPolynomial.monomial m ((Pm m).eval t₀), ?_, ?_⟩
  · intro h0
    have := congrArg (fun F : MvPolynomial σ ℂ => F.coeff m₀) h0
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at this
    rw [Finset.sum_eq_single m₀ (fun b _ hb => by rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hb)])
      (fun h => absurd hm₀ h), MvPolynomial.coeff_monomial, if_pos rfl] at this
    exact ht₀ this
  · intro p hp hz
    apply hp
    have key : algebraMap _ RF D * MvPolynomial.eval (fun a => RatFunc.C (p a)) F =
        algebraMap _ RF (∑ m ∈ S, Pm m * Polynomial.C (m.prod fun a n => p a ^ n)) := by
      rw [MvPolynomial.eval_eq, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← mul_assoc, hPm m hm, map_mul, RatFunc.algebraMap_C, Finsupp.prod]
      congr 1
      simp [map_prod, map_pow]
    rw [hz, mul_zero] at key
    have key' := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) RF)).1 key.symm
    have := congrArg (Polynomial.eval t₀) key'
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum] at this
    rw [map_sum]
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_C]

/-! ### Small facts -/

theorem mass_nonneg (T : Trio m₁ m₂ m₃) : 0 ≤ T.A.mass :=
  Finset.sum_nonneg fun i _ => sub_nonneg.2 (T.A.pos i).le

theorem card_Tpts_le (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ) :
    ((Tpts T Q L).card : ℝ) ≤ T.A.mass * Q := by
  have h1 : (Tpts T Q L).card ≤ ⌊T.A.mass * Q⌋₊ - L :=
    Finset.card_image_le.trans (by simp)
  have h2 : ((⌊T.A.mass * Q⌋₊ - L : ℕ) : ℝ) ≤ T.A.mass * Q :=
    (Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.floor_le (mul_nonneg (mass_nonneg T) (Nat.cast_nonneg _)))
  exact (Nat.cast_le.2 h1).trans h2

/-- the band polynomial `∏_{band}(T − ζ^n)` -/
def Pband (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ) : Polynomial ℂ :=
  ∏ t ∈ bandPts T Q L, (Polynomial.X - Polynomial.C t)

theorem natDegree_Pband (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ) : (Pband T Q L).natDegree ≤ L := by
  rw [Pband, Polynomial.natDegree_prod _ _ fun t _ => Polynomial.X_sub_C_ne_zero t]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Ioc]; omega

theorem eval_Pband {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {L : ℕ} {t : ℂ} (ht : t ∈ bandPts T Q L) :
    (Pband T Q L).eval t = 0 := by
  rw [Pband, Polynomial.eval_prod]
  exact Finset.prod_eq_zero ht (by simp)

theorem bandPts_ne_zero {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {L : ℕ} {t : ℂ} (ht : t ∈ bandPts T Q L) :
    t ≠ 0 := by
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 ht
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

theorem gammaSet_mono (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (cl : Fin 3 → Bool) {L dF k k' : ℕ} (hk : k' ≤ k)
    {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc : c ∈ T.GammaSet Rsp Q cl L dF k) :
    c ∈ T.GammaSet Rsp Q cl L dF k' := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨fun a u hu => ?_, h2, h3, h4⟩
  obtain ⟨hm, u', hu', hle⟩ := h1 a u hu
  exact ⟨hm, u', hu', by push_cast at hle ⊢; omega⟩

theorem algebraMap_comp_eq (g q : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) RF (g.comp q) = Polynomial.aeval (algebraMap (Polynomial ℂ) RF q) g := by
  rw [Polynomial.comp_eq_aeval]
  exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) RF) q g).symm

theorem comp_pow_ne_zero {g : Polynomial ℂ} (hg : g ≠ 0) {Q : ℕ} (hQ : Q ≠ 0) :
    g.comp (Polynomial.X ^ Q) ≠ 0 := by
  intro h
  apply hg
  apply Polynomial.funext
  intro z
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero hQ)
  have := congrArg (Polynomial.eval t) h
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, ht, Polynomial.eval_zero] at this
  rw [this, Polynomial.eval_zero]

/-- a common denominator of all endpoints (`S3.exists_denom`, restated) -/
theorem exists_denom (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ D : ℕ, 0 < D ∧ ∀ Q : ℕ, D ∣ Q → QInt MM.T Q := by
  classical
  have hrat : ∀ a : Idx m₁ m₂ m₃, (∃ q : ℚ, MM.T.startOf a = q) ∧ ∃ q : ℚ, MM.T.endOf a = q := by
    obtain ⟨hA, hB, hC⟩ := MM.rational
    intro a
    rcases a with i | i | i
    exacts [hA i, hB i, hC i]
  have h1 : ∀ a, ∃ q : ℚ, MM.T.startOf a = q := fun a => (hrat a).1
  have h2 : ∀ a, ∃ q : ℚ, MM.T.endOf a = q := fun a => (hrat a).2
  choose qs hqs using h1
  choose qe hqe using h2
  have hint : ∀ (r : ℚ) (Q : ℕ), r.den ∣ Q → ∃ z : ℤ, (Q : ℝ) * (r : ℝ) = z := by
    rintro r Q ⟨t, rfl⟩
    refine ⟨t * r.num, ?_⟩
    have : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    push_cast
    rw [← this]; ring
  refine ⟨∏ a, (qs a).den * (qe a).den, Finset.prod_pos fun a _ => Nat.mul_pos (qs a).den_pos (qe a).den_pos,
    fun Q hQ a => ⟨?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := hint _ Q (dvd_trans (dvd_trans (dvd_mul_right _ _)
      (Finset.dvd_prod_of_mem (fun a => (qs a).den * (qe a).den) (Finset.mem_univ a))) hQ)
    exact ⟨z, by rw [hqs a, hz]⟩
  · obtain ⟨z, hz⟩ := hint _ Q (dvd_trans (dvd_trans (dvd_mul_left _ _)
      (Finset.dvd_prod_of_mem (fun a => (qs a).den * (qe a).den) (Finset.mem_univ a))) hQ)
    exact ⟨z, by rw [hqe a, hz]⟩

/-! ### The assembly -/

/-- **`NormGrid` from the named inputs** (`lem:w2-norm`): at every large admissible order, for every `L`, `k` -/
theorem normGrid_of_inputs {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hd1 : ∀ s, 1 ≤ ED.d s) (hPA : IsPositiveActiveL MM S3 ED Δ)
    (hS : PlaneSection MM S3 ED Δ) (hN : NormLine MM S3 ED Δ)
    (hG : ∃ Q₃ : ℕ, ∀ (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Q : ℕ) [NeZero Q], Q₃ ≤ Q → LaurentPrimitive L →
      MvPolynomial.aeval genE (atOne L) ≠ 0 → LhatGood MM.T Q L (2 * L.totalDegree))
    (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k : ℕ) :
    ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L k ε κ Q := by
  classical
  obtain ⟨dF, Lb, q₀, Q₀, η, hLb, hη, hq₀, hOrb, hdΔ, hPQ⟩ := hPA
  obtain ⟨Q₁, hQ₁⟩ := hS hd1 hOrb dF Lb q₀ hq₀ hLb η hη
  obtain ⟨C, hC⟩ := hN hd1 hOrb hdΔ dF Lb q₀ hq₀ hLb
  obtain ⟨Q₁', hQ₁'⟩ := hC η hη
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  obtain ⟨Q₃, hQ₃⟩ := hG
  obtain ⟨Q₄, hQ₄⟩ := exists_nat_gt (2 / η)
  refine ⟨q₀ * D, η / 2, 2 * L.totalDegree + (Δ.card * (Lb + 1) + C : ℕ),
    max (max Q₀ Q₁) (max Q₁' (max Q₃ Q₄)), Nat.mul_pos hq₀ hD, by positivity, ?_⟩
  intro Q hQ _ hadmD hLP hLE hdiv
  have hadm : Admissible q₀ Q := ⟨hadmD.1, dvd_trans (dvd_mul_right _ _) hadmD.2⟩
  have hqint : QInt MM.T Q := hDQ Q (dvd_trans (dvd_mul_left _ _) hadmD.2)
  have hQ0 : Q₀ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
  have hQ1 : Q₁ ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
  have hQ1' : Q₁' ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have hQ3 : Q₃ ≤ Q := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hQ
  have hQ4 : Q₄ ≤ Q := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hQ
  have hηQ : 2 < η * Q := by
    have h1 : 2 / η < Q := lt_of_lt_of_le hQ₄ (Nat.cast_le.2 hQ4)
    rw [div_lt_iff₀ hη] at h1
    linarith
  obtain ⟨kk, hk, hgap, hne, hle, hact, -⟩ := hPQ Q hQ0 hadm
  have hgapAt : GapAt MM S3 ED Δ dF Lb q₀ η Q kk := ⟨hadm, hqint, hk, hgap, hne, hle, hact⟩
  have h𝒰 : PosPlaneAtQ MM S3 ED Δ Q (MM.T.posPlane S3.Rsp Q cl₀ Lb dF kk) :=
    ⟨dF, Lb, q₀, kk, η, hη, hq₀, hadm, hk, rfl, hgap, hne, hle, hact⟩
  obtain ⟨r, Y, hY, c, hc, φ, hrel, hNne⟩ := hQ₁ Q hQ1 kk hgapAt
  obtain ⟨g, R, hg, hgR⟩ := hdiv _ h𝒰 Y hY
  -- the polynomial norm form
  have hd : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s _ => Nat.one_le_iff_ne_zero.1 (hd1 s)
  have hcl : GalClosed ED Δ := galClosed_active hle hact
  have hYmem : ∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∈
      MM.T.posPlane S3.Rsp Q cl₀ Lb dF kk := fun j => by
    rw [← hY]; exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨Np, hNp⟩ := normPoly_poly hcl hd fun j => hle (hYmem j)
  have hΔ : 1 ≤ Δ.card := Finset.card_pos.2 (by simpa using hOrb.1)
  -- `g(z) N^k = L R` in `ℂ[z,x][c]`
  set gz : MvPolynomial (ZX m₁ m₂ m₃) ℂ := Polynomial.aeval (MvPolynomial.X none) g
  have hdivN : MvPolynomial.C gz * Np ^ k = MvPolynomial.C L * R := by
    apply MvPolynomial.map_injective _ polyBarHom_injective
    rw [map_mul, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_C, hNp]
    exact hgR
  obtain ⟨h₁, hh₁, H₁⟩ := hQ₁' Q hQ1' kk hgapAt r Y hY Np hNp c hc φ hrel
  -- `N̂ ≠ 0` generically
  obtain ⟨h₃, hh₃, H₃⟩ := exists_generic_ne _ (hNne Np hNp)
  -- `L̂`
  obtain ⟨lo, Λt, hL, hhL, HLsub, HLgen, HLt⟩ := hQ₃ L Q hQ3 hLP hLE
  -- the points to avoid
  set d := denomφ φ
  set gQ : Polynomial ℂ := g.comp (Polynomial.X ^ Q)
  have hgQ : gQ ≠ 0 := comp_pow_ne_zero hg (NeZero.ne Q)
  have hd0 : d ≠ 0 := denomφ_ne_zero φ
  set F : Finset ℂ := ((gQ * d).roots.toFinset).erase 0
  set Hs : Finset (MvPolynomial (Idx m₁ m₂ m₃) ℂ) :=
    {h₁, h₃, hL} ∪ F.image fun t => MvPolynomial.map (Polynomial.evalRingHom t) Λt
  obtain ⟨p, hp⟩ := exists_eval_ne_zero_all Hs id fun h hh => by
    rcases Finset.mem_union.1 hh with hh | hh
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> assumption
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hh
      exact HLt t (Finset.ne_of_mem_erase ht)
  have hp₁ : MvPolynomial.eval p h₁ ≠ 0 := hp h₁ (by simp [Hs])
  have hp₃ : MvPolynomial.eval p h₃ ≠ 0 := hp h₃ (by simp [Hs])
  have hpL : MvPolynomial.eval p hL ≠ 0 := hp hL (by simp [Hs])
  have hpF : ∀ t ∈ F, MvPolynomial.eval p (MvPolynomial.map (Polynomial.evalRingHom t) Λt) ≠ 0 :=
    fun t ht => hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
  obtain ⟨R1, R2, R3, R4, R5, I1'⟩ := H₁ p hp₁
  have hN1 : normHat MM.T Q cl₀ Np φ p ≠ 0 := by rw [← eval_normHatG]; exact H₃ p hp₃
  have I1 := I1' hN1
  obtain ⟨Λ0, Λdeg⟩ := HLgen p hpL
  set Λ := MvPolynomial.eval (fun a => Polynomial.C (p a)) Λt with hΛdef
  -- `N̂ = A / (∏_{𝒮}(T − T_s) ∏_{band ∪ {1}} (T − t)^{|Δ|})`
  set S₁ : Finset ℂ := Tpts MM.T Q Lb ∪ insert (1 : ℂ) (bandPts MM.T Q Lb)
  set μ : ℂ → ℕ := fun t => if t ∈ Tpts MM.T Q Lb then 1 else Δ.card
  obtain ⟨A, hA⟩ := poly_of_regAt_mult S₁ μ
    (fun t ht => by
      by_cases h0 : t = 0
      · rw [h0]; exact R5
      · refine R1 t h0 (fun h => ht (Finset.mem_union_left _ h))
          (fun h => ht (Finset.mem_union_right _ (Finset.mem_insert_of_mem h)))
          (fun h => ht (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _))))
    (fun t ht => by
      by_cases hT : t ∈ Tpts MM.T Q Lb
      · simpa [μ, hT] using R2 t hT
      · have hμ : μ t = Δ.card := by simp [μ, hT]
        rw [hμ]
        rcases Finset.mem_insert.1 ((Finset.mem_union.1 ht).resolve_left hT) with h1 | hb
        · rw [h1]; exact R4
        · exact R3 t hb)
  set B : Polynomial ℂ := ∏ t ∈ S₁, (Polynomial.X - Polynomial.C t) ^ μ t
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero t)
  have hBm : algebraMap (Polynomial ℂ) RF B ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hB0
  have hA0 : A ≠ 0 := by
    intro h; rw [h, map_zero] at hA; exact mul_ne_zero hN1 hBm hA
  have hband : (bandPts MM.T Q Lb).card ≤ Lb := Finset.card_image_le.trans (by rw [Nat.card_Ioc]; omega)
  have hBdeg : B.natDegree ≤ (Tpts MM.T Q Lb).card + Δ.card * (Lb + 1) := by
    rw [Polynomial.natDegree_prod _ _ fun t _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero t)]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hu : ∑ t ∈ S₁, μ t + ∑ t ∈ Tpts MM.T Q Lb ∩ insert (1 : ℂ) (bandPts MM.T Q Lb), μ t =
        ∑ t ∈ Tpts MM.T Q Lb, μ t + ∑ t ∈ insert (1 : ℂ) (bandPts MM.T Q Lb), μ t :=
      Finset.sum_union_inter
    have h1 : ∑ t ∈ Tpts MM.T Q Lb, μ t = (Tpts MM.T Q Lb).card := by
      rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl fun t ht => by simp [μ, ht]
    have h2 : ∑ t ∈ insert (1 : ℂ) (bandPts MM.T Q Lb), μ t ≤ Δ.card * (Lb + 1) := by
      calc ∑ t ∈ insert (1 : ℂ) (bandPts MM.T Q Lb), μ t
          ≤ ∑ t ∈ insert (1 : ℂ) (bandPts MM.T Q Lb), Δ.card :=
            Finset.sum_le_sum fun t _ => by
              simp only [μ]; split_ifs
              · exact hΔ
              · exact le_rfl
        _ = (insert (1 : ℂ) (bandPts MM.T Q Lb)).card * Δ.card := by simp
        _ ≤ (Lb + 1) * Δ.card :=
            Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans (by omega))
        _ = Δ.card * (Lb + 1) := by ring
    omega
  have hAdeg : (A.natDegree : ℤ) + (Δ.card * kk : ℕ) ≤
      ((Tpts MM.T Q Lb).card + Δ.card * (Lb + 1) + C : ℕ) := by
    have := congrArg RatFunc.intDegree hA
    rw [RatFunc.intDegree_mul hN1 hBm, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at this
    set P1 := Δ.card * (Lb + 1)
    set P2 := Δ.card * kk
    have hB' : (B.natDegree : ℤ) ≤ ((Tpts MM.T Q Lb).card + P1 : ℕ) := by exact_mod_cast hBdeg
    push_cast at hB' ⊢
    omega
  -- the specialization of `g N^k = L R`
  have hspec := congrArg (MvPolynomial.eval₂ (subst MM.T Q cl₀ p).toRingHom φ) hdivN
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow] at hspec
  have hgz : (subst MM.T Q cl₀ p).toRingHom gz = algebraMap _ RF gQ := by
    rw [algebraMap_comp_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply]
    congr 1
    simp [subst, map_pow, RatFunc.algebraMap_X]
  obtain ⟨N, M, Rn, hRn⟩ : MvPolynomial.eval₂ (subst MM.T Q cl₀ p).toRingHom φ R ∈ Clr d :=
    MvPolynomial.eval₂_mem (fun i _ => subst_mem_Clr _ _ _ _ _ _) fun j => φ_mem_Clr φ j
  have hLs : (subst MM.T Q cl₀ p).toRingHom L = RatFunc.X ^ lo * algebraMap _ RF Λ := HLsub p
  rw [hgz, hLs] at hspec
  set n' := (-lo).toNat
  set W : Polynomial ℂ := gQ * Polynomial.X ^ (N + n') * d ^ M
  have hW0 : W ≠ 0 := mul_ne_zero (mul_ne_zero hgQ (pow_ne_zero _ Polynomial.X_ne_zero)) (pow_ne_zero _ hd0)
  have hXz : (RatFunc.X : RF) ^ lo * RatFunc.X ^ n' = RatFunc.X ^ lo.toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]
    congr 1; omega
  have hkey : A ^ k * W = Λ * (Rn * B ^ k * Polynomial.X ^ lo.toNat) := by
    apply IsFractionRing.injective (Polynomial ℂ) RF
    set a := algebraMap (Polynomial ℂ) RF
    set N1 := normHat MM.T Q cl₀ Np φ p
    set Rh := MvPolynomial.eval₂ (subst MM.T Q cl₀ p).toRingHom φ R
    have e1 : N1 * a B = a A := hA
    have e2 : RatFunc.X ^ N * a d ^ M * Rh = a Rn := hRn
    have e3 : a gQ * N1 ^ k = RatFunc.X ^ lo * a Λ * Rh := hspec
    calc a (A ^ k * W) = (a A) ^ k * a gQ * (RatFunc.X ^ N * RatFunc.X ^ n') * a d ^ M := by
          simp only [W, map_mul, map_pow, a, RatFunc.algebraMap_X]; ring
      _ = (N1 * a B) ^ k * a gQ * (RatFunc.X ^ N * RatFunc.X ^ n') * a d ^ M := by rw [e1]
      _ = (a gQ * N1 ^ k) * a B ^ k * (RatFunc.X ^ N * RatFunc.X ^ n') * a d ^ M := by ring
      _ = (RatFunc.X ^ lo * a Λ * Rh) * a B ^ k * (RatFunc.X ^ N * RatFunc.X ^ n') * a d ^ M := by
          rw [e3]
      _ = a Λ * (RatFunc.X ^ N * a d ^ M * Rh) * a B ^ k * (RatFunc.X ^ lo * RatFunc.X ^ n') := by ring
      _ = a Λ * a Rn * a B ^ k * RatFunc.X ^ lo.toNat := by rw [e2, hXz]
      _ = a (Λ * (Rn * B ^ k * Polynomial.X ^ lo.toNat)) := by
          simp only [map_mul, map_pow, a, RatFunc.algebraMap_X]; ring
  have hΛdvd : Λ ∣ A ^ k * W := ⟨_, hkey⟩
  have hcop : IsCoprime Λ W := isCoprime_of_roots _ W rfl hW0 fun t ht => by
    by_cases ht0 : t = 0
    · rw [ht0]; exact Λ0
    · have htF : t ∈ F := by
        refine Finset.mem_erase.2 ⟨ht0, Multiset.mem_toFinset.2 ((Polynomial.mem_roots
          (mul_ne_zero hgQ hd0)).2 ?_)⟩
        simp only [W, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at ht
        rw [Polynomial.IsRoot, Polynomial.eval_mul]
        rcases mul_eq_zero.1 ht with h | h
        · rcases mul_eq_zero.1 h with h | h
          · rw [h, zero_mul]
          · exact absurd (pow_eq_zero_iff'.1 h).1 ht0
        · rw [pow_eq_zero_iff'.1 h |>.1, mul_zero]
      rw [eval_eval_C]; exact hpF t htF
  -- the further points
  have hΛ0 : Λ ≠ 0 := fun h => Λ0 (by rw [h, Polynomial.eval_zero])
  have hinf : {t : ℂ | Λ.eval t ≠ 0}.Infinite := by
    have hfin : {t : ℂ | Λ.eval t ≠ 0}ᶜ.Finite := by
      refine (Λ.roots.toFinset.finite_toSet).subset fun t ht => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at ht
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hΛ0).2 ht)
    exact Set.Finite.infinite_compl hfin |> fun h => by simpa using h
  obtain ⟨Z, hZs, hZc⟩ := hinf.exists_subset_card_eq ⌈η / 2 * Q⌉₊
  set A' := A * ∏ t ∈ Z, (Polynomial.X - Polynomial.C t)
  have hPZ : (∏ t ∈ Z, (Polynomial.X - Polynomial.C t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t _ => Polynomial.X_sub_C_ne_zero t
  have hA'deg : A'.natDegree = A.natDegree + Z.card := by
    rw [Polynomial.natDegree_mul hA0 hPZ, Polynomial.natDegree_prod _ _ fun t _ => Polynomial.X_sub_C_ne_zero t]
    simp
  -- `⌈ηQ/2⌉ ≤ |Δ| k`
  have hkε : ⌈η / 2 * Q⌉₊ ≤ Δ.card * kk := by
    have h1 : (⌈η / 2 * Q⌉₊ : ℝ) < η / 2 * Q + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (⌈η / 2 * Q⌉₊ : ℝ) ≤ kk := by linarith
    have h3 : ⌈η / 2 * Q⌉₊ ≤ kk := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_left _ hΔ)
  -- the pole set: `𝒮` and `|Δ|(L+1) + C` further points
  obtain ⟨S', hS'sub, hS'card⟩ := Infinite.exists_superset_card_eq (Tpts MM.T Q Lb)
    ((Tpts MM.T Q Lb).card + Δ.card * (Lb + 1) + C) (by omega)
  set B' : Polynomial ℂ := ∏ s ∈ S', (Polynomial.X - Polynomial.C s)
  have hB'deg : B'.natDegree = S'.card := by
    rw [Polynomial.natDegree_prod _ _ fun t _ => Polynomial.X_sub_C_ne_zero t]; simp
  refine ⟨A', B', Λ, W, S', Z, mul_ne_zero hA0 hPZ, ?_, dvd_refl _, ?_, ?_, ?_, ?_, ?_, ?_, hcop⟩
  · rw [hA'deg, hB'deg, hS'card, hZc]
    omega
  · rw [hS'card]
    have := card_Tpts_le MM.T Q Lb
    have h0 : (0 : ℝ) ≤ 2 * L.totalDegree := by positivity
    push_cast
    linarith
  · rw [hZc]; exact Nat.le_ceil _
  · intro t ht
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero ht (by simp))
  · intro t ht; exact hZs ht
  · have h0 : (0 : ℝ) ≤ ((Δ.card * (Lb + 1) + C : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · exact dvd_trans hΛdvd (mul_dvd_mul_right (pow_dvd_pow_of_dvd (dvd_mul_right A _) k) W)

end NG

end S45

end Circle
