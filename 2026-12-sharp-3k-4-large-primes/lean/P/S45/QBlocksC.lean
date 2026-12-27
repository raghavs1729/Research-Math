import P.S45.QGridC
import P.S45.PIntH

/-!
# S45/QBlocksC — blocks I and S0 at the quarter, closed class (`QIntegralOffSKc`, `QSimplePoleSKc`)

PIntH's `integralOffS0H_of` / `simplePoleS0H_of` (Jacobian argument, lem:w3-norm "Poles of N") over the quarter grid
`gridDataQc` (closed pattern `clC`, `QuarterModel`), for the substituted field `h` of a section of the closed class
widened by `k_Q` at the top (`IsSectionFieldKc`). Changes against the circle:
* the excluded points are all `ζ^n`, `n < ⌊aQ⌋`, so the circle's band case (BandVanish) does not occur;
* over `T = ∞` the frame is applied to `T^{−k_Q} h` (digits `≤ E_a + k_Q`), giving `w(λ_s(h)) ≤ w(T)^{k_Q}`
  (w3-norm.tex l.178–181).
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace Circle

namespace S45

namespace PInt

open Sep LaurentPolynomial

variable {m₁ m₂ m₃ : ℕ}

theorem mem_digitsK {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool} {kQ : ℕ} {a : Idx m₁ m₂ m₃}
    {B E : ℤ} (hdig : T.digitsOfArc Q cl a = Finset.Icc B E) {u : ℤ} (hu : u ∈ digitsK T Q cl kQ a) :
    B ≤ u ∧ u ≤ E + kQ := by
  unfold digitsK at hu
  obtain ⟨⟨u0, j⟩, hp, rfl⟩ := Finset.mem_image.1 hu
  rw [Finset.mem_product, hdig, Finset.mem_Icc, Finset.mem_range] at hp
  constructor <;> push_cast <;> omega

theorem lamL_smul {T : Trio m₁ m₂ m₃} (ED : EigenData T) {L : Type} [Field L] (κ : Kbar m₁ m₂ m₃ →+* L)
    (s : Fin ED.n) (r : L) (h : Idx m₁ m₂ m₃ → L) :
    lamL ED κ s (fun a => r * h a) = r * lamL ED κ s h := by
  simp only [lamL, Finset.mul_sum, mul_assoc]

/-- **block I at the quarter, closed class** -/
theorem qIntegralOffSKc_of (hG : GridDataQc) (hD : PDerExists) (hE : EigenRoot) : QIntegralOffSKc := by
  classical
  intro m₁ m₂ m₃ MM ED
  obtain ⟨q₀, Q₀, hq₀, H⟩ := hG MM
  refine ⟨q₀, Q₀, hq₀, fun Q _ hQ hadm kQ c hv hK0 hsec Ω _ ι ψb hψ Γ _ w hw s hs => ?_⟩
  obtain ⟨Bz, Ez, hdig, ⟨A0, d0, h0G, h0A, h0d, h0c⟩, ⟨Ai, di, hiG, hiA, hid, hic⟩, hn⟩ := H Q hQ hadm
  let wF : Valuation ((FTA m₁ m₂ m₃)) Γ := w.comap ι
  have hwF : ∀ x : Fp m₁ m₂ m₃, wF (cF x) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero]; exact zero_le_one
    · exact (hw x hx).le
  have hwv : ∀ f : (FTA m₁ m₂ m₃), w (ι f) = wF f := fun f => rfl
  have hT0 : (TF : (FTA m₁ m₂ m₃)) ≠ 0 := TF_ne_zero
  have hδT : ∀ (n : Idx m₁ m₂ m₃ → ℤ) (δ : Idx m₁ m₂ m₃ → (FTA m₁ m₂ m₃) → (FTA m₁ m₂ m₃)), IsPDer δ →
      ∀ c' a, δ c' ((TF : (FTA m₁ m₂ m₃)) ^ (-n a)) = 0 := fun n δ hδ c' a => hδ.TFz c' _
  have hshift : ∀ (n : Idx m₁ m₂ m₃ → ℤ) (r : ℤ) a, (TF : (FTA m₁ m₂ m₃)) ^ (-n a) * ((TF : FTA m₁ m₂ m₃) ^ r * hv a) =
      ∑ u ∈ digitsK MM.T Q clC kQ a,
        cF (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * (TF : (FTA m₁ m₂ m₃)) ^ (u + r - n a) := by
    intro n r a
    rw [hsec a, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show u + r - n a = -n a + (r + u) by ring, zpow_add₀ hT0, zpow_add₀ hT0]; ring
  refine ⟨fun hcase => ?_, fun hgt => ?_⟩
  · rcases hcase with hlt | ⟨heq, hall⟩
    · -- the point `0`
      have hlt' : wF TF < 1 := hlt
      have hK0' : (contract (MM.T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA MM.T Q clC)).mulVec hv = 0 := hK0
      refine integral_frame_gen hD hE MM.T ED Q clC hv hK0' Ω ι ψb hψ Γ w hw
        (fun a => (TF : (FTA m₁ m₂ m₃)) ^ (-Bz a)) (fun a => zpow_ne_zero _ hT0) (hδT Bz)
        (A0.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))))
        ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) d0) ?_ ?_ ?_ ?_ s hs
      · have := frame_map MM.T Q clC _ d0 h0G
        rw [← this]
        congr 1
        ext a b
        simp only [Matrix.map_apply, Matrix.of_apply, map_mul, TF_zpow]
      · intro a b
        rw [hwv, Matrix.map_apply]
        exact val_alg_le wF hwF _ fun k hk => by
          rw [map_zpow₀]; exact zp_le hlt'.le (h0A a b k hk)
      · rw [hwv]
        refine val_alg_unit wF hwF d0 (Finsupp.mem_support_iff.2 h0c) fun k hk hk0 => ?_
        rw [map_zpow₀]
        exact zp_lt hlt' (lt_of_le_of_ne (h0d k hk) (Ne.symm hk0))
      · intro a
        have e := hshift Bz 0 a
        rw [zpow_zero, one_mul] at e
        rw [hwv, e]
        refine sum_dig_le wF hwF _ _ _ fun u hu => ?_
        have := mem_digitsK (hdig a) hu
        rw [map_zpow₀]
        exact zp_le hlt'.le (by omega)
    · -- `w(T) = 1` away from the points `ζ^n`, `n < ⌊aQ⌋`: all determinants are units
      have heq' : wF TF = 1 := heq
      have hTk : ∀ k : ℤ, wF ((TF : (FTA m₁ m₂ m₃)) ^ k) = 1 := fun k => by rw [map_zpow₀, heq', one_zpow]
      set N := ⌊MM.T.A.mass * Q⌋₊ with hN
      have hsub1 : ∀ a, wF (hv a) ≤ 1 := fun a => by
        rw [hsec a]
        exact sum_dig_le wF hwF _ _ _ fun u _ => (hTk u).le
      have hunit : ∀ n ∈ (Finset.range N).erase N, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1 := by
        intro n hn'
        exact hall n (Finset.mem_range.1 (Finset.mem_erase.1 hn').2)
      obtain ⟨A, π, c', k', e, hGA, hc', hπ⟩ := hn N
      have hπ1 : π = 1 := hπ.resolve_right (fun h => lt_irrefl _ h.1)
      rw [hπ1, one_mul] at hGA
      have hdd : wF ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃)))
          (LaurentPolynomial.C c' * LaurentPolynomial.T k' *
            ∏ n ∈ (Finset.range N).erase N, linF m₁ m₂ m₃ Q n ^ e n)) = 1 := by
        rw [map_mul, map_mul, map_mul, map_mul, ← cF_eq, val_cF wF hwF hc', ← TF_zpow, hTk, one_mul, one_mul,
          map_prod, map_prod]
        refine Finset.prod_eq_one fun n hn' => ?_
        rw [map_pow, map_pow, alg_linF, hunit n hn', one_pow]
      refine integral_frame_gen hD hE MM.T ED Q clC hv hK0 Ω ι ψb hψ Γ w hw
        (fun _ => 1) (fun _ => one_ne_zero) (fun δ hδ c' _ => hδ.one c')
        (A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))))
        ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (LaurentPolynomial.C c' * LaurentPolynomial.T k' *
          ∏ n ∈ (Finset.range N).erase N, linF m₁ m₂ m₃ Q n ^ e n)) ?_ ?_ ?_ ?_ s hs
      · have h1 := frame_map MM.T Q clC A _ hGA
        rw [← h1]
        congr 1
        ext a b
        simp only [Matrix.of_apply, one_mul]
      · intro a b
        rw [hwv, Matrix.map_apply]
        exact val_alg_le wF hwF _ fun k' _ => (hTk k').le
      · rw [hwv]; exact hdd
      · intro a
        rw [hwv, one_mul]
        exact hsub1 a
  · -- the point `∞`, through `T^{−k_Q} h`
    have hgt' : 1 < wF TF := hgt
    set hv' : Idx m₁ m₂ m₃ → FTA m₁ m₂ m₃ := fun a => (TF : FTA m₁ m₂ m₃) ^ (-(kQ : ℤ)) * hv a with hv'def
    have hK0' : (contract (MM.T.tauZ ((TF : FTA m₁ m₂ m₃) ^ Q)) (xA MM.T Q clC)).mulVec hv' = 0 := by
      have : hv' = (TF : FTA m₁ m₂ m₃) ^ (-(kQ : ℤ)) • hv := by funext a; rfl
      rw [this, Matrix.mulVec_smul, hK0, smul_zero]
    have key := integral_frame_gen hD hE MM.T ED Q clC hv' hK0' Ω ι ψb hψ Γ w hw
      (fun a => (TF : (FTA m₁ m₂ m₃)) ^ (-Ez a)) (fun a => zpow_ne_zero _ hT0) (hδT Ez)
      (Ai.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))))
      ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) di) ?_ ?_ ?_ ?_ s hs
    · have e : (fun a => ι (hv' a)) = fun a => ι ((TF : FTA m₁ m₂ m₃) ^ (-(kQ : ℤ))) * ι (hv a) := by
        funext a; rw [hv'def, map_mul]
      rw [e, lamL_smul, map_mul, map_zpow₀ ι, map_zpow₀ w, hwv TF] at key
      have hpos : 0 < wF TF := lt_trans zero_lt_one hgt'
      have hTk0 : wF TF ^ (kQ : ℤ) ≠ 0 := zpow_ne_zero _ hpos.ne'
      have e2 : wF TF ^ (-(kQ : ℤ)) = (wF TF ^ (kQ : ℤ))⁻¹ := zpow_neg _ _
      rw [e2, inv_mul_le_iff₀ (zero_lt_iff.2 hTk0), mul_one, zpow_natCast] at key
      rw [hwv TF]
      exact key
    · have := frame_map MM.T Q clC _ di hiG
      rw [← this]
      congr 1
      ext a b
      simp only [Matrix.map_apply, Matrix.of_apply, map_mul, TF_zpow]
    · intro a b
      rw [hwv, Matrix.map_apply]
      exact val_alg_le wF hwF _ fun k hk => by
        rw [map_zpow₀]; exact zp_le' hgt'.le (hiA a b k hk)
    · rw [hwv]
      refine val_alg_unit wF hwF di (Finsupp.mem_support_iff.2 hic) fun k hk hk0 => ?_
      rw [map_zpow₀]
      exact zp_lt' hgt' (lt_of_le_of_ne (hid k hk) hk0)
    · intro a
      rw [hwv, hv'def]
      dsimp only
      rw [hshift Ez (-(kQ : ℤ)) a]
      refine sum_dig_le wF hwF _ _ _ fun u hu => ?_
      have := mem_digitsK (hdig a) hu
      rw [map_zpow₀]
      exact zp_le' hgt'.le (by omega)

/-- **block S0 at the quarter, closed class** -/
theorem qSimplePoleSKc_of (hG : GridDataQc) (hD : PDerExists) (hE : EigenRoot) : QSimplePoleSKc := by
  classical
  intro m₁ m₂ m₃ MM ED
  obtain ⟨q₀, Q₀, hq₀, H⟩ := hG MM
  refine ⟨q₀, Q₀, hq₀, fun Q _ hQ hadm kQ c hv hK0 hsec Ω _ ι ψb hψ Γ _ w hw n₀ hn₀N hlt s hs => ?_⟩
  obtain ⟨Bz, Ez, hdig, -, -, hn⟩ := H Q hQ hadm
  let wF : Valuation ((FTA m₁ m₂ m₃)) Γ := w.comap ι
  have hwF : ∀ x : Fp m₁ m₂ m₃, wF (cF x) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero]; exact zero_le_one
    · exact (hw x hx).le
  have hwv : ∀ f : (FTA m₁ m₂ m₃), w (ι f) = wF f := fun f => rfl
  have hlt0 : wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n₀)) < 1 := hlt
  have hprim : IsPrimitiveRoot (zeta Q) Q := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
  have hζ0 : zeta Q ≠ 0 := hprim.ne_zero (NeZero.ne Q)
  have hcC : ∀ z : ℂ, z ≠ 0 → wF (cC z) = 1 := fun z hz =>
    val_cF wF hwF ((map_ne_zero (algebraMap ℂ (Fp m₁ m₂ m₃))).2 hz)
  have heq' : wF TF = 1 := by
    have e : (TF : (FTA m₁ m₂ m₃)) = cC (zeta Q ^ n₀) + (TF - cC (zeta Q ^ n₀)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left wF (by rw [hcC _ (pow_ne_zero _ hζ0)]; exact hlt0),
      hcC _ (pow_ne_zero _ hζ0)]
  have hTk : ∀ k : ℤ, wF ((TF : (FTA m₁ m₂ m₃)) ^ k) = 1 := fun k => by rw [map_zpow₀, heq', one_zpow]
  set N := ⌊MM.T.A.mass * Q⌋₊ with hN
  have hsub1 : ∀ a, wF (hv a) ≤ 1 := fun a => by
    rw [hsec a]
    exact sum_dig_le wF hwF _ _ _ fun u _ => (hTk u).le
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hNltQ : N < Q := by
    have h4 := MM.massA
    have h1 : (N : ℝ) ≤ MM.T.A.mass * Q := Nat.floor_le (by rw [h4]; positivity)
    have : (N : ℝ) < Q := by rw [h4] at h1; linarith
    exact_mod_cast this
  have hn₀Q : n₀ < Q := lt_trans hn₀N hNltQ
  set lin : (FTA m₁ m₂ m₃) := TF - cC (zeta Q ^ n₀) with hlin
  have hlin0 : lin ≠ 0 := linA_ne_zero _
  have hunit : ∀ n ∈ (Finset.range N).erase n₀, wF ((TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n)) = 1 := by
    intro n hn'
    obtain ⟨hnn, hnN⟩ := Finset.mem_erase.1 hn'
    rw [Finset.mem_range] at hnN
    have hzz : zeta Q ^ n₀ - zeta Q ^ n ≠ 0 := by
      intro h0
      exact hnn (hprim.pow_inj (by omega) (by omega) (sub_eq_zero.1 h0).symm)
    have e : (TF : (FTA m₁ m₂ m₃)) - cC (zeta Q ^ n) = cC (zeta Q ^ n₀ - zeta Q ^ n) + lin := by
      rw [hlin, map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left wF (by rw [hcC _ hzz]; exact hlt0), hcC _ hzz]
  obtain ⟨A, π, c', k', e, hGA, hc', hπ⟩ := hn n₀
  set dd : (LaurentPolynomial (Fp m₁ m₂ m₃)) := LaurentPolynomial.C c' * LaurentPolynomial.T k' *
    ∏ n ∈ (Finset.range N).erase n₀, linF m₁ m₂ m₃ Q n ^ e n with hddef
  have hπ0 : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π ≠ 0 := by
    rcases hπ with h1 | ⟨_, h1⟩
    · rw [h1, map_one]; exact one_ne_zero
    · rw [h1, alg_linF]; exact hlin0
  have hdd1 : wF ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd) = 1 := by
    rw [hddef, map_mul, map_mul, map_mul, map_mul, ← cF_eq, val_cF wF hwF hc', ← TF_zpow, hTk, one_mul, one_mul,
      map_prod, map_prod]
    refine Finset.prod_eq_one fun n hn' => ?_
    rw [map_pow, map_pow, alg_linF, hunit n hn', one_pow]
  have hdd0 : (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hdd1; exact zero_ne_one hdd1
  have hmain := integral_frame_mul_gen hD hE MM.T ED Q clC hv hK0 Ω ι ψb hψ Γ w hw
    (fun _ => 1) (fun _ => one_ne_zero) (fun δ hδ c' _ => hδ.one c')
    (A.map (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))))
    ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) (π * dd)) ?_ ?_ ?_ ?_ s hs
  · have h2 : w (ι ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) π)) *
        w (lamL ED ψb s (fun a => ι (hv a))) ≤ 1 := by
      have h3 := hmain
      rw [map_mul (algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))), map_mul ι, map_mul w,
        map_mul w, hwv ((algebraMap ((LaurentPolynomial (Fp m₁ m₂ m₃))) ((FTA m₁ m₂ m₃))) dd), hdd1,
        mul_one] at h3
      exact h3
    rw [map_mul]
    rcases hπ with h1 | ⟨_, h1⟩
    · rw [h1, map_one, map_one, map_one, one_mul] at h2
      exact mul_le_one' hlt0.le h2
    · rw [h1, alg_linF] at h2
      exact h2
  · have h1 := frame_map MM.T Q clC A _ hGA
    rw [← h1]
    congr 1
    ext a b
    simp only [Matrix.of_apply, one_mul]
  · intro a b
    rw [hwv, Matrix.map_apply]
    exact val_alg_le wF hwF _ fun k _ => (hTk k).le
  · rw [map_mul]
    exact mul_ne_zero hπ0 hdd0
  · intro a
    rw [one_mul, hwv]
    exact hsub1 a

/-- **block I at the quarter** -/
theorem qIntegralOffSKc : QIntegralOffSKc := qIntegralOffSKc_of gridDataQc pDerExists eigenRoot

/-- **block S0 at the quarter** -/
theorem qSimplePoleSKc : QSimplePoleSKc := qSimplePoleSKc_of gridDataQc pDerExists eigenRoot

end PInt

end S45

end Circle
