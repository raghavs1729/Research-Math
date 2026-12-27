import P.QC.QC2CPChain

/-!
# QC/QC2CPWindow — the window and the zeros of the substituted Pfaffian coordinates (`lem:w3-detH`), valuation form

Source: `w3-orbit.tex`, Lemma `lem:w3-detH`: "the `T`-exponents of coordinate `I` of `T^{QB₀}Ψ(T^Q, GᵗP)` lie in
`[Σ_I B_α, Σ_I E_α + R]`; `Ψ` vanishes at the `R = Q/4` points `ξ = ζ^k`; so `T^{QB₀}Ψ/∏(T − ξ)` has order
`≥ Σ_I B_α` at `0` and degree `≤ Σ_I E_α`" (`B_α = ⌈Q b_α⌉`, `E_α = ⌊Q e_α⌋`).

`psi_window`: for every valuation `v` of `ℂ(P)(T)` which is `≤ 1` on the constants,
`v(ψ(Pf(ω_{Iᶜ})) · T^{QB₀}) ≤ v(∏_{k<Q/4}(T − ζ^k)) · v(T^Q − 1)^{r−1} · ∏_{a∈I} max(v(T)^{B_a}, v(T)^{E_a})`.

Lemmas: `coeff_lin_mul`, `LWin_of_lin_mul`, `LWin_of_prod_mul` (dividing by `T − ξ`, `ξ ≠ 0`, keeps the lowest
exponent and lowers the highest by one), `dvd_prod_of_eval` (distinct zeros), `val_T`, `val_T_ne_zero`,
`val_le_of_LWin` (ultrametric bound from a window), `zpow_sum_finset`, `max_zpow_sum_le`, `psiK_pf`
(`ψ(Pf(ω_e)) · T^{Q·Kmax·r} = (T^Q − 1)^{r−1} σ(G)`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "Fq" => Fp m₁ m₂ m₃
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "ι" => Idx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-! ## dividing a Laurent polynomial by linear factors -/

section Laurent

variable {K : Type*} [Field K]

theorem coeff_lin_mul (ξ : K) (g : LaurentPolynomial K) (k : ℤ) :
    ((LaurentPolynomial.T 1 - LaurentPolynomial.C ξ) * g).coeff k = g.coeff (k - 1) - ξ * g.coeff k := by
  have e : (LaurentPolynomial.T 1 - LaurentPolynomial.C ξ) * g = g * LaurentPolynomial.T 1 - ξ • g := by
    rw [LaurentPolynomial.smul_eq_C_mul]; ring
  rw [e]
  have h1 := QC.coeff_mul_T g 1 k
  simp [h1]

/-- dividing by `T − ξ`, `ξ ≠ 0`: the lowest exponent stays, the highest drops by one -/
theorem LWin_of_lin_mul {ξ : K} (hξ : ξ ≠ 0) {a b : ℤ} {g : LaurentPolynomial K}
    (h : QC.LWin a (b + 1) ((LaurentPolynomial.T 1 - LaurentPolynomial.C ξ) * g)) : QC.LWin a b g := by
  classical
  by_cases hg : g = 0
  · rw [hg]; exact QC.LWin.zero a b
  have hs := QC.support_nonempty hg
  intro k hk
  constructor
  · set k0 := g.coeff.support.min' hs with hk0
    have hmem : k0 ∈ g.coeff.support := Finset.min'_mem _ _
    have h0 : g.coeff (k0 - 1) = 0 := by
      by_contra hne
      have := Finset.min'_le g.coeff.support (k0 - 1) (Finsupp.mem_support_iff.2 hne)
      omega
    have hc : ((LaurentPolynomial.T 1 - LaurentPolynomial.C ξ) * g).coeff k0 ≠ 0 := by
      rw [coeff_lin_mul, h0, zero_sub, neg_ne_zero]
      exact mul_ne_zero hξ (Finsupp.mem_support_iff.1 hmem)
    have h1 := (h k0 (Finsupp.mem_support_iff.2 hc)).1
    exact h1.trans (Finset.min'_le _ _ hk)
  · set k1 := g.coeff.support.max' hs with hk1
    have hmem : k1 ∈ g.coeff.support := Finset.max'_mem _ _
    have h0 : g.coeff (k1 + 1) = 0 := by
      by_contra hne
      have := Finset.le_max' g.coeff.support (k1 + 1) (Finsupp.mem_support_iff.2 hne)
      omega
    have hc : ((LaurentPolynomial.T 1 - LaurentPolynomial.C ξ) * g).coeff (k1 + 1) ≠ 0 := by
      rw [coeff_lin_mul, h0, mul_zero, sub_zero, add_sub_cancel_right]
      exact Finsupp.mem_support_iff.1 hmem
    have h1 := (h (k1 + 1) (Finsupp.mem_support_iff.2 hc)).2
    have h2 := Finset.le_max' _ _ hk
    omega

theorem LWin_of_prod_mul (ξ : ℕ → K) (s : Finset ℕ) (hξ : ∀ k ∈ s, ξ k ≠ 0) :
    ∀ {a b : ℤ} {g : LaurentPolynomial K},
      QC.LWin a (b + s.card) ((∏ k ∈ s, (LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ k))) * g) →
      QC.LWin a b g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a b g h
    simpa using h
  | insert j s hj ih =>
    intro a b g h
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj] at h
    have h' : QC.LWin a (b + 1 + s.card) ((∏ k ∈ s, (LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ k))) *
        ((LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ j)) * g)) := by
      have e : (LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ j)) *
          (∏ k ∈ s, (LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ k))) * g =
          (∏ k ∈ s, (LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ k))) *
            ((LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ j)) * g) := by ring
      rw [← e]
      refine h.mono le_rfl ?_
      push_cast; omega
    exact LWin_of_lin_mul (hξ j (Finset.mem_insert_self j s))
      (ih (fun k hk => hξ k (Finset.mem_insert_of_mem hk)) h')

theorem evL_lin (η : Kˣ) (c : K) :
    QC.evL η (LaurentPolynomial.T 1 - LaurentPolynomial.C c) = (η : K) - c := by
  simp only [map_sub, QC.evL, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, zpow_one, RingHom.id_apply]

/-- distinct zeros give a product of linear factors -/
theorem dvd_prod_of_eval (ξ : ℕ → Kˣ) (s : Finset ℕ) (hinj : Set.InjOn ξ s) (f : LaurentPolynomial K)
    (hz : ∀ k ∈ s, QC.evL (ξ k) f = 0) :
    ∃ g : LaurentPolynomial K,
      f = (∏ k ∈ s, (LaurentPolynomial.T 1 - LaurentPolynomial.C ((ξ k : Kˣ) : K))) * g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, by simp⟩
  | insert j s hj ih =>
    obtain ⟨g, hg⟩ := ih (fun x hx y hy hxy => hinj (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy)
      (fun k hk => hz k (Finset.mem_insert_of_mem hk))
    have h0 := hz j (Finset.mem_insert_self j s)
    rw [hg, map_mul, map_prod] at h0
    have hne : ∏ k ∈ s, QC.evL (ξ j) (LaurentPolynomial.T 1 - LaurentPolynomial.C ((ξ k : Kˣ) : K)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
      rw [evL_lin, sub_ne_zero]
      intro hjk
      have : j = k := hinj (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hk) (Units.ext hjk)
      exact hj (this ▸ hk)
    obtain ⟨g', hg'⟩ := QC.dvd_X_sub_of_eval (ξ j) ((mul_eq_zero.1 h0).resolve_left hne)
    refine ⟨g', ?_⟩
    rw [Finset.prod_insert hj, hg, hg']; ring

end Laurent

/-! ## valuations of Laurent polynomials with a window -/

section Val

variable {K : Type*} [Field K] {A : Type*} [Field A] [Algebra (LaurentPolynomial K) A]
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)

theorem val_T (n : ℤ) : v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T n)) =
    v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T 1)) ^ n := by
  have hnat : ∀ k : ℕ, v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T (k : ℤ))) =
      v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T 1)) ^ k := by
    intro k
    rw [← map_pow, ← map_pow, LaurentPolynomial.T_pow, mul_one]
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [hnat, zpow_natCast]
  · rw [zpow_neg, zpow_natCast, ← hnat]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one,
      map_one]

theorem val_T_ne_zero : v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T 1)) ≠ 0 := by
  intro h
  have h1 : v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T 1)) *
      v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T (-1))) = 1 := by
    rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one,
      map_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- the ultrametric bound from a window -/
theorem val_le_of_LWin (hc : ∀ c : K, v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.C c)) ≤ 1)
    {lo hi : ℤ} {g : LaurentPolynomial K} (h : QC.LWin lo hi g) :
    v (algebraMap (LaurentPolynomial K) A g) ≤
      max (v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T 1)) ^ lo)
        (v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T 1)) ^ hi) := by
  have hx := val_T_ne_zero (K := K) v
  set x := v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.T 1)) with hxdef
  have e : g = ∑ k ∈ g.coeff.support, LaurentPolynomial.C (g.coeff k) * LaurentPolynomial.T k := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single g]
    rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun k _ => LaurentPolynomial.single_eq_C_mul_T _ _
  rw [e, map_sum]
  refine v.map_sum_le fun k hk => ?_
  obtain ⟨h1, h2⟩ := h k hk
  rw [map_mul, v.map_mul, val_T, ← hxdef]
  have hm : v (algebraMap (LaurentPolynomial K) A (LaurentPolynomial.C (g.coeff k))) * x ^ k ≤ x ^ k := by
    calc _ ≤ 1 * x ^ k := mul_le_mul_left (hc _) _
      _ = x ^ k := one_mul _
  refine hm.trans ?_
  rcases le_total 1 x with h3 | h3
  · exact le_max_of_le_right (zpow_le_zpow_right₀ h3 h2)
  · exact le_max_of_le_left (zpow_le_zpow_right_of_le_one₀ (pos_iff_ne_zero.2 hx) h3 h1)

theorem zpow_sum_finset {G : Type*} [CommGroupWithZero G] {x : G} (hx : x ≠ 0) {α : Type*} (s : Finset α)
    (f : α → ℤ) : x ^ (∑ a ∈ s, f a) = ∏ a ∈ s, x ^ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add₀ hx, ih]

theorem max_zpow_sum_le {x : Γ} (hx : x ≠ 0) {α : Type*} (s : Finset α) (B E : α → ℤ) :
    max (x ^ (∑ a ∈ s, B a)) (x ^ (∑ a ∈ s, E a)) ≤ ∏ a ∈ s, max (x ^ B a) (x ^ E a) := by
  rw [zpow_sum_finset hx, zpow_sum_finset hx]
  exact max_le (Finset.prod_le_prod fun a _ => le_max_left _ _)
    (Finset.prod_le_prod fun a _ => le_max_right _ _)

end Val

/-! ## the substituted Pfaffians -/

/-- `ψ(Pf(ω_e)) · T^{Q·Kmax·r} = (T^Q − 1)^{r−1} σ(G)` when `Pf(ω̃_e) = (z − 1)^{r−1} G` -/
theorem psiK_pf (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) {r : ℕ}
    (e : Fin (2 * r) → ι) (G : SZ)
    (hPG : Matrix.pf ((S5.omegaPoly QM.T).submatrix e e) = (MvPolynomial.X none - 1) ^ (r - 1) * G) :
    psiK QM Q hG (Matrix.pf ((omegaGen QM.T).submatrix e e)) *
        algebraMap Lp FTT (LaurentPolynomial.T ((Q : ℤ) * (((S5.kMax QM.T).toNat * r : ℕ) : ℤ))) =
      algebraMap Lp FTT ((LaurentPolynomial.T (Q : ℤ) - 1) ^ (r - 1) * substLaurent QM.T Q G) := by
  have h1 : algebraMap SZ Kz (Matrix.pf ((S5.omegaPoly QM.T).submatrix e e)) =
      (genPt (none : ZX m₁ m₂ m₃) : Kz) ^ ((S5.kMax QM.T).toNat * r) *
        Matrix.pf ((omegaGen QM.T).submatrix e e) := by
    rw [← Matrix.pf_map]
    have : ((S5.omegaPoly QM.T).submatrix e e).map (algebraMap SZ Kz) =
        ((genPt (none : ZX m₁ m₂ m₃) : Kz) ^ (S5.kMax QM.T).toNat) • (omegaGen QM.T).submatrix e e := by
      ext k l
      have := congrFun (congrFun (S5.omegaPoly_map QM.T) (e k)) (e l)
      rw [Matrix.map_apply, Matrix.smul_apply] at this
      rw [Matrix.map_apply, Matrix.submatrix_apply, this, Matrix.smul_apply, Matrix.submatrix_apply]
    rw [this, Matrix.pf_smul, show 2 * r / 2 = r by omega, ← pow_mul]
  have h2 := congrArg (psiK QM Q hG) h1
  rw [psiK_alg, hPG, map_mul (psiK QM Q hG), map_pow (psiK QM Q hG), psiK_genPt, sigmaH_none, ← map_pow,
    LaurentPolynomial.T_pow] at h2
  rw [map_mul (QC.sigmaH QM.T Q), map_pow, map_sub, map_one, sigmaH_none, QC.sigmaH_apply] at h2
  rw [h2, mul_comm]
  congr 3
  push_cast; ring

/-- **the window and zeros of `Ψ`, valuation form** (`lem:w3-detH`) -/
theorem psi_window {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) :
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q → ∀ hG : (∀ l, QC.ListGrid QM Q l),
      ∀ (r p : ℕ), twoR QM.T = 2 * r → p + 2 * r = Fintype.card (Idx m₁ m₂ m₃) → 1 ≤ r →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (FT m₁ m₂ m₃) Γ),
        (∀ c : Fp m₁ m₂ m₃, v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.C c)) ≤ 1) →
      ∀ (I : {I : Finset (Idx m₁ m₂ m₃) // I.card = p}) (hI : I.1ᶜ.card = 2 * r),
        v (psiK QM Q hG (Matrix.pf ((omegaGen QM.T).submatrix (QC.cEmb I.1 hI) (QC.cEmb I.1 hI))) *
            algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T (∑ a : Idx m₁ m₂ m₃, ⌈(Q : ℝ) * QM.T.startOf a⌉))) ≤
          v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (∏ k ∈ Finset.range (Q / 4),
              (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ k))))) *
            v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T (Q : ℤ) - 1)) ^ (r - 1) *
            ∏ a ∈ I.1, max (v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T 1)) ^ (⌈(Q : ℝ) * QM.T.startOf a⌉ : ℤ))
                           (v (algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (LaurentPolynomial.T 1)) ^ (⌊(Q : ℝ) * QM.T.endOf a⌋ : ℤ)) := by
  classical
  obtain ⟨q₁, hq₁, HG⟩ := QC.exists_listGrid QM
  obtain ⟨q₂, hq₂, HE⟩ := QC.exists_q0_exact QM
  refine ⟨4 * q₁ * q₂, 1, by positivity, fun Q _ hadm _ hG r p _ _ hr1 Γ _ v hv I hI => ?_⟩
  have hQ : 0 < Q := hadm.1
  have hE := HE Q ⟨hQ, (Dvd.intro_left (4 * q₁) rfl).trans hadm.2⟩
  have h4 : 4 ∣ Q := (Dvd.intro (q₁ * q₂) (by ring)).trans hadm.2
  have hq := QC.isPrimitiveRoot_zeta Q
  obtain ⟨G, hPG, hwin⟩ := S5.pfG_window QM.T QM.liftAvoid I.1 hI
  set toFT := algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) with htoFT
  set Bc : Idx m₁ m₂ m₃ → ℤ := fun v => ⌈(Q : ℝ) * QM.T.startOf v⌉ with hBc
  set Ef : Idx m₁ m₂ m₃ → ℤ := fun v => ⌊(Q : ℝ) * QM.T.endOf v⌋ with hEf
  set N : ℕ := (S5.kMax QM.T).toNat * r with hNdef
  have ha3 : ∑ v, (QM.T.endOf v - QM.T.startOf v) = 3 / 4 := by
    simp only [Fintype.sum_sum_type, Trio.endOf, Trio.startOf]
    have hA := QM.massA; have hB := QM.massB; have hC := QM.massC
    simp only [ArcList.mass] at hA hB hC
    linarith
  set R4 : ℕ := Q / 4 with hR4
  have hQ4 : (R4 : ℝ) = Q / 4 := by
    simp only [R4]; rw [Nat.cast_div h4 (by norm_num)]; norm_num
  -- the window of `σ(G)`
  have hwinG : QC.LWin ((Q : ℤ) * N + ∑ v ∈ I.1, Bc v - ∑ v, Bc v)
      ((Q : ℤ) * N + ∑ v ∈ I.1, Ef v - ∑ v, Bc v + R4) (substLaurent QM.T Q G) := by
    refine QC.window_subst QM.T Q G _ _ fun c hc => ?_
    obtain ⟨hl, hu⟩ := hwin c hc
    have hQr : (0 : ℝ) ≤ Q := by positivity
    have hb : ∀ v, (Bc v : ℝ) = Q * QM.T.startOf v := fun v => (hE v).1
    have he : ∀ v, (Ef v : ℝ) = Q * QM.T.endOf v := fun v => (hE v).2
    simp only [S5.nuW] at hl hu
    have hN : (N : ℝ) = ((S5.kMax QM.T).toNat : ℝ) * r := by simp only [N]; push_cast; ring
    constructor
    · have eL : (((Q : ℤ) * N + ∑ v ∈ I.1, Bc v - ∑ v, Bc v : ℤ) : ℝ) =
          Q * ((N : ℝ) + ∑ v ∈ I.1, QM.T.startOf v - ∑ v, QM.T.startOf v) := by
        push_cast; simp only [hb]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      have eR : ((Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * Bc v : ℤ) : ℝ) =
          Q * ((c none : ℝ) + ∑ a, (c (some a) : ℝ) * QM.T.startOf a) := by
        push_cast; simp only [hb]; rw [mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun a _ => by ring
      have key : (((Q : ℤ) * N + ∑ v ∈ I.1, Bc v - ∑ v, Bc v : ℤ) : ℝ) ≤
          ((Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * Bc v : ℤ) : ℝ) := by
        rw [eL, eR, hN]; exact mul_le_mul_of_nonneg_left hl hQr
      exact_mod_cast key
    · have eL : ((Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * Ef v : ℤ) : ℝ) =
          Q * ((c none : ℝ) + ∑ a, (c (some a) : ℝ) * QM.T.endOf a) := by
        push_cast; simp only [he]; rw [mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun a _ => by ring
      have eR : (((Q : ℤ) * N + ∑ v ∈ I.1, Ef v - ∑ v, Bc v + R4 : ℤ) : ℝ) =
          Q * ((N : ℝ) + ∑ v ∈ I.1, QM.T.endOf v - ∑ v, QM.T.startOf v + (1 - 3 / 4)) := by
        push_cast; rw [hQ4]; simp only [hb, he]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      have key : ((Q * (c none : ℤ) + ∑ v, (c (some v) : ℤ) * Ef v : ℤ) : ℝ) ≤
          (((Q : ℤ) * N + ∑ v ∈ I.1, Ef v - ∑ v, Bc v + R4 : ℤ) : ℝ) := by
        rw [eL, eR, hN, ← ha3]; exact mul_le_mul_of_nonneg_left hu hQr
      exact_mod_cast key
  -- `f_I = T^{ΣB − Q·Kmax·r} σ(G_I)`
  set f : LaurentPolynomial (Fp m₁ m₂ m₃) :=
    LaurentPolynomial.T (∑ v, Bc v - (Q : ℤ) * N) * substLaurent QM.T Q G with hf
  have hwinf : QC.LWin (∑ v ∈ I.1, Bc v) (∑ v ∈ I.1, Ef v + R4) f := by
    refine ((QC.LWin.T (K := Fp m₁ m₂ m₃) (∑ v, Bc v - (Q : ℤ) * N)).mul hwinG).mono ?_ ?_ <;> linarith
  set D : LaurentPolynomial (Fp m₁ m₂ m₃) := (LaurentPolynomial.T (Q : ℤ) - 1) ^ (r - 1) with hD
  have hid : psiK QM Q hG (Matrix.pf ((omegaGen QM.T).submatrix (QC.cEmb I.1 hI) (QC.cEmb I.1 hI))) *
      toFT (LaurentPolynomial.T (∑ v, Bc v)) = toFT (D * f) := by
    have h1 := psiK_pf QM Q hG (QC.cEmb I.1 hI) G hPG
    have e : D * f = LaurentPolynomial.T (∑ v, Bc v - (Q : ℤ) * N) * (D * substLaurent QM.T Q G) := by
      rw [hf]; ring
    rw [e, map_mul, ← h1]
    have e2 : (LaurentPolynomial.T (∑ v, Bc v) : LaurentPolynomial (Fp m₁ m₂ m₃)) =
        LaurentPolynomial.T (∑ v, Bc v - (Q : ℤ) * N) * LaurentPolynomial.T ((Q : ℤ) * N) := by
      rw [← LaurentPolynomial.T_add, sub_add_cancel]
    rw [e2, map_mul]; ring
  -- zeros
  set ξ : ℕ → ℂˣ := fun k => Units.mk0 (zeta Q ^ k) (pow_ne_zero _ (hq.ne_zero (NeZero.ne Q))) with hξ
  have hzero : ∀ k ∈ Finset.range R4, QC.evL (QC.uF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (ξ k)) f = 0 := by
    intro k hk
    rw [hf, map_mul, QC.evL_subst_G QM Q hG (Finset.mem_range.1 hk) hr1 (QC.cEmb I.1 hI) G hPG, mul_zero]
  have hinj : Set.InjOn (fun k => QC.uF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (ξ k)) (Finset.range R4 : Finset ℕ) := by
    intro k hk k' hk' h
    have h1 := congrArg (fun u : (Fp m₁ m₂ m₃)ˣ => (u : Fp m₁ m₂ m₃)) h
    simp only [QC.uF_val, ξ, Units.val_mk0] at h1
    have h2 := (algebraMap ℂ (Fp m₁ m₂ m₃)).injective h1
    have hkQ : k < Q := by simp at hk; omega
    have hkQ' : k' < Q := by simp at hk'; omega
    exact hq.pow_inj hkQ hkQ' h2
  obtain ⟨g, hg⟩ := dvd_prod_of_eval (fun k => QC.uF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (ξ k)) (Finset.range R4)
    hinj f hzero
  set PP : LaurentPolynomial (Fp m₁ m₂ m₃) := ∏ k ∈ Finset.range R4,
    (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ k))) with hPP
  have hg' : f = PP * g := hg
  have hwing : QC.LWin (∑ v ∈ I.1, Bc v) (∑ v ∈ I.1, Ef v) g := by
    refine LWin_of_prod_mul (fun k => algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ k)) (Finset.range R4)
      (fun k _ => (map_ne_zero_iff _ (algebraMap ℂ (Fp m₁ m₂ m₃)).injective).2
        (pow_ne_zero _ (hq.ne_zero (NeZero.ne Q)))) ?_
    rw [Finset.card_range, ← hPP, ← hg']
    exact hwinf
  -- valuations
  have hx := val_T_ne_zero (K := Fp m₁ m₂ m₃) v
  have hvg := (val_le_of_LWin v hv hwing).trans (max_zpow_sum_le hx I.1 Bc Ef)
  have e : toFT (D * (PP * g)) = toFT (LaurentPolynomial.T (Q : ℤ) - 1) ^ (r - 1) * (toFT PP * toFT g) := by
    rw [hD, map_mul, map_mul, map_pow]
  rw [hid, hg', e, v.map_mul, v.map_mul, v.map_pow, ← mul_assoc,
    mul_comm (v (toFT (LaurentPolynomial.T (Q : ℤ) - 1)) ^ (r - 1))]
  exact mul_le_mul_right hvg _

end Circle.QC2.CP

#print axioms Circle.QC2.CP.psi_window
