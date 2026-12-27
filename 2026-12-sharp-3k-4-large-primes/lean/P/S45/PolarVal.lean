import P.S45.ChartCoincide
import P.S3.PolarBFinal
import P.S3.Orbit15Galois
import P.S3.OrdRoots
import P.S3.PolarIIMain

/-!
# S45/PolarVal — clause (b) of `PolarPairVal0` at every valuation centred at a point of `𝒮`

Source: w2-a6.tex, `lem:w2-polar` (b); w2-a7.tex l.655–657 ("Over each `T_s` the `d` conjugate evaluations have, by
Lemma `lem:w2-polar`, exactly one simple pole counted with multiplicity").

* `chiZ`: `χ(μ) = det(μ ω_J − τ(Y)_J)` over `ℂ(z,x)`; `chiZ_map_bar`: over `K̄` it is `det ω_J · ∏_s (μ − λ_s(Y))^{2d_s}`
  (`EigenData.factor` at `μ x − Y`, identity of polynomials over an infinite field); `chiZ_map_ι`: its image in the
  polar chart is `chiE`.
* `polar_at_datum`: for a kernel field `Y` whose chart field is a regular section with `g ≠ 0` (so `PolarIIbH`, from
  the scalar test, gives (iii)), at every datum `(Ω, ι, ψb, w)` centred at a point of `𝒮` exactly one `λ_s(Y)` has a
  pole, simple (`w(λ_s(Y)) w(T^Q − 1) = 1`), and all others are integral. Proof: the coefficient conditions of (iii)
  are statements on elements of `ℂ(z,x)` in the chart valuation; by `val_le_one_iff_chart` (G1) they hold for `w`;
  `S3.PV.roots_polar` (pure algebra over any valued field) concludes.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- `χ(μ) = det(μ ω_J − τ(Y)_J)` over `ℂ(z,x)` -/
def chiZ (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → K) (J : Finset (Idx m₁ m₂ m₃)) : Polynomial K :=
  (Matrix.of fun a b : J => Polynomial.C (omegaGen T a.1 b.1) * Polynomial.X -
    Polynomial.C (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K)) Y a.1 b.1)).det

/-- `ω_J` over `ℂ(z,x)` -/
def omZ (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) : Matrix J J K :=
  Matrix.of fun a b : J => omegaGen T a.1 b.1

theorem chiZ_eval (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → K) (J : Finset (Idx m₁ m₂ m₃)) (μ : K) :
    (chiZ T Y J).eval μ = (Matrix.of fun a b : J =>
      contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K)) (μ • (fun v => genPt (some v)) - Y) a.1 b.1).det := by
  rw [chiZ, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, omegaGen, contract,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **the characteristic polynomial over `K̄`** -/
theorem chiZ_map_bar {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) {Y : Idx m₁ m₂ m₃ → K} (hY : Y ∈ Hgen T) :
    (chiZ T Y J).map (algebraMap K Kb) =
      Polynomial.C (algebraMap K Kb (omZ T J).det) * S3.O15.charP ED Y := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := Set.range (algebraMap K Kb))
  · rintro _ ⟨μ, rfl⟩
    simp only [Set.mem_setOf_eq]
    have hw : μ • S3.O15.xK - Y ∈ Hgen T :=
      (Hgen T).sub_mem ((Hgen T).smul_mem _ (S45.x_mem_Hgen' T)) hY
    have hf := ED.factor J hJ _ hw
    have hlam : ∀ s, ED.lam s (toBar (μ • S3.O15.xK - Y)) =
        algebraMap K Kb μ - ED.lam s (toBar Y) := by
      intro s
      rw [S3.O15.toBar_sub_smul, map_sub, map_smul, show ED.lam s (toBar S3.O15.xK) = 1 from ED.at_x s,
        smul_eq_mul, mul_one]
    simp only [hlam] at hf
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, chiZ_eval, Polynomial.eval_mul, Polynomial.eval_C, S3.O15.charP, Polynomial.eval_prod]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [RingHom.map_det, RingHom.map_det, omZ]
    exact hf
  · exact Set.infinite_range_of_injective (algebraMap K Kb).injective

/-! ### the image in the polar chart -/

theorem iota_contract (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → K) (a b : Idx m₁ m₂ m₃) :
    S3.PV.ι (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K)) Y a b) =
      contract (T.tauZ (S3.zsE : Kst m₁ m₂ m₃)) (fun c => S3.PV.ι (Y c)) a b := by
  simp only [contract, map_sum, map_mul, S3.PV.tauZ_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [S3.PV.ι_genPt]; rfl

theorem chiZ_map_ι (T : Trio m₁ m₂ m₃) (Y : Idx m₁ m₂ m₃ → K) (J : Finset (Idx m₁ m₂ m₃)) :
    (chiZ T Y J).map S3.PV.ι = S3.chiE T (fun a => S3.PV.ι (Y a)) J := by
  rw [chiZ, S3.chiE, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_mapRingHom,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, S3.PV.iota_omega, iota_contract]

theorem omZ_det_ι (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) :
    S3.PV.ι (omZ T J).det = (S3.omJ T J).det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, omZ, Matrix.of_apply, S3.PV.iota_omega, S3.omJ]

theorem subVecE_eq_ι (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    subVecE Y = fun a => S3.PV.ι (algebraMap _ K (Y a)) := by
  funext a; rw [S3.PV.ι_alg]; rfl

/-- the coefficients of `X^{N−2}(X − g)²` -/
theorem coeff_ref {F : Type*} [Field F] (N : ℕ) (hN : 2 ≤ N) (g : F) (k : ℕ) :
    (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 : Polynomial F).coeff k =
      if k = N then 1 else if k = N - 1 then -2 * g else if k = N - 2 then g ^ 2 else 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hs1 : M + 2 - 1 = M + 1 := by omega
  have hs2 : M + 2 - 2 = M := by omega
  rw [hs1, hs2]
  have e : (Polynomial.X ^ M * (Polynomial.X - Polynomial.C g) ^ 2 : Polynomial F) =
      Polynomial.X ^ (M + 2) - Polynomial.C (2 * g) * Polynomial.X ^ (M + 1) +
        Polynomial.C (g ^ 2) * Polynomial.X ^ M := by
    simp only [map_mul, map_pow, Polynomial.C_ofNat]
    ring
  rw [e]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring

/-! ### valuations: small helpers -/

theorem lt_one_iff_not_inv_le {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    {x : F} (hx : x ≠ 0) : v x < 1 ↔ ¬ v x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero v).2 hx)), not_le]

theorem isEquiv_le_one {F Γ Γ' : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] {v : Valuation F Γ} {v' : Valuation F Γ'} (h : v.IsEquiv v') (x : F) :
    v x ≤ 1 ↔ v' x ≤ 1 := by
  have := h x 1; rwa [map_one, map_one] at this

theorem isEquiv_lt_one {F Γ Γ' : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] {v : Valuation F Γ} {v' : Valuation F Γ'} (h : v.IsEquiv v') (x : F) :
    v x < 1 ↔ v' x < 1 := by
  have := h 1 x; rw [map_one, map_one] at this
  rw [← not_le, ← not_le, this]

theorem isEquiv_eq_one {F Γ Γ' : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] {v : Valuation F Γ} {v' : Valuation F Γ'} (h : v.IsEquiv v') (x : F) :
    v x = 1 ↔ v' x = 1 := by
  have h1 := h x 1; have h2 := h 1 x
  rw [map_one, map_one] at h1 h2
  rw [le_antisymm_iff, le_antisymm_iff, h1, h2]

/-! ### clause (b) at a datum -/

section main

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {L : ℕ}

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **(b) at every datum centred at a point of `𝒮`**: for a kernel field `Y` whose chart field is a regular
section with `g ≠ 0`, exactly one eigenvalue `λ_s(Y)` has a pole, simple, and `d_s = 1`; all others are
integral -/
theorem polar_at_datum (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l) (Rsp₀ : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse T Rsp₀) (hsc : T.ScalarTest) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (ED : EigenData T)
    {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hY : PolyKernelField T Y)
    (hreg : S3.RegSecE (Hgen T) (subVecE Y)) {g : Kvt m₁ m₂ m₃} (hg : g ≠ 0)
    (hs : ∀ l, RegRed (S3.usumE (subVecE Y) l) (rRespE T Rsp l * g))
    (hne : ∀ a, (T.digitsOfArc Q S3.IK.cl a).Nonempty)
    (hS : ∀ n ∈ Finset.Icc 0 (⌊T.A.mass * Q⌋₊ - L), ∀ l,
      n + Fintype.card (S3.PII.Al m₁ m₂ m₃ l) < (T.digitsOfList Q S3.IK.cl l).card)
    {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kb →+* Ω)
    (hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f))
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (hn : ∃ n ∈ Finset.Icc 0 (⌊T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) :
    ∃ s, ED.d s = 1 ∧ w (ψb (lamHat ED s Y)) * w (ι (TF ^ Q - 1)) = 1 ∧
      ∀ s', s' ≠ s → ED.d s' ≠ 0 → w (ψb (lamHat ED s' Y)) ≤ 1 := by
  classical
  -- transfer from the chart (G1)
  have tr := val_le_one_iff_chart hne hS ι ψb hc w ht hn
  have hφι0 : ∀ y : K, y ≠ 0 → S3.PV.φ (S3.PV.ι y) ≠ 0 := fun y hy =>
    (map_ne_zero _).2 ((map_ne_zero _).2 hy)
  have hψ0 : ∀ y : K, y ≠ 0 → ψb (algebraMap K Kb y) ≠ 0 := fun y hy =>
    (map_ne_zero_iff ψb ψb.injective).2 ((map_ne_zero _).2 hy)
  have tr_lt : ∀ y : K, S3.PV.val (S3.PV.φ (S3.PV.ι y)) < 1 → w (ψb (algebraMap K Kb y)) < 1 := by
    intro y hy
    by_cases h0 : y = 0
    · subst h0; simp
    rw [lt_one_iff_not_inv_le _ (hφι0 y h0)] at hy
    rw [lt_one_iff_not_inv_le _ (hψ0 y h0)]
    have key := tr y⁻¹
    simp only [map_inv₀] at key hy ⊢
    rwa [key]
  have tr_eq : ∀ y : K, S3.PV.val (S3.PV.φ (S3.PV.ι y)) = 1 → w (ψb (algebraMap K Kb y)) = 1 := by
    intro y hy
    have h0 : y ≠ 0 := by rintro rfl; simp at hy
    refine le_antisymm ((tr y).2 hy.le) ?_
    have h2 : S3.PV.val (S3.PV.φ (S3.PV.ι y⁻¹)) ≤ 1 := by rw [map_inv₀, map_inv₀, map_inv₀, hy, inv_one]
    have h3 := (tr y⁻¹).2 h2
    rw [map_inv₀, map_inv₀, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero w).2 (hψ0 y h0)))] at h3
    exact h3
  -- the polar pair in the chart (scalar test)
  obtain ⟨J, hJ, hdet, hJ2, hcoef, hint⟩ :=
    S3.PB.polarIIb_gen T hm Rsp₀ hR hsc Rsp (subVecE Y) g hreg hg hs
  have hJr : J.card = (omegaGen T).rank := by rw [hJ, S3.PV.rank_chart]
  set Yk : Idx m₁ m₂ m₃ → K := fun a => algebraMap _ K (Y a) with hYkdef
  have hYk : Yk ∈ Hgen T := hY
  set N := J.card with hNdef
  have hdetZ : (omZ T J).det ≠ 0 := by
    intro h; apply hdet; rw [← omZ_det_ι, h, map_zero]
  set c : ℕ → K := fun k => (chiZ T Yk J).coeff k / (omZ T J).det with hcdef
  have hfac := chiZ_map_bar ED J hJr hYk
  have hcoefP : ∀ k, (S3.O15.charP ED Yk).coeff k = algebraMap K Kb (c k) := by
    intro k
    have h := congrArg (fun p : Polynomial Kb => p.coeff k) hfac
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h
    have hd0 : algebraMap K Kb (omZ T J).det ≠ 0 := (map_ne_zero _).2 hdetZ
    rw [hcdef, map_div₀, h, mul_div_cancel_left₀ _ hd0]
  set a : Fin ED.n → Ω := fun s => ψb (lamHat ED s Y) with hadef
  set P : Polynomial Ω := ∏ s, (Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s) with hPdef
  have hPmap : P = (S3.O15.charP ED Yk).map ψb := by
    simp only [hPdef, S3.O15.charP, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, hadef, lamHat]
    rfl
  have hP : ∀ k, P.coeff k = ψb (algebraMap K Kb (c k)) := fun k => by
    rw [hPmap, Polynomial.coeff_map, hcoefP]
  -- the chart images of the coefficient elements
  set sK : K := genPt (none : ZX m₁ m₂ m₃) - 1 with hsKdef
  have hιs : S3.PV.ι sK = S3.svE := by
    rw [hsKdef, map_sub, S3.PV.ι_genPt, map_one]
    have := S3.PB.zsE_eq (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    rw [S3.zsE] at this
    rw [this]; ring
  have hιc : ∀ e k, S3.PV.ι (sK ^ e * c k) =
      S3.svE ^ e * (S3.chiE T (subVecE Y) J).coeff k / (S3.omJ T J).det := by
    intro e k
    rw [hcdef, map_mul, map_pow, map_div₀, hιs, omZ_det_ι, ← Polynomial.coeff_map, chiZ_map_ι,
      subVecE_eq_ι, mul_div_assoc]
  set π : Ω := ψb (algebraMap K Kb sK) with hπdef
  have hπ : π = ι (TF ^ Q - 1) := by
    have h := hc (X none - 1)
    rw [map_sub, map_sub, map_one, map_one, substA, eval₂Hom_X', Option.elim] at h
    rw [hπdef, hsKdef, map_sub, map_one]
    simpa [polyBar, genPt] using h
  obtain ⟨n₀, hn₀S, hn₀⟩ := hn
  have hπlt : w π < 1 := by rw [hπ, val_pi ht hn₀]; exact hn₀
  -- the elements `e_k = s^{N−k} c_k` and their reductions
  have hreg' : ∀ k ≤ N, S3.PV.val (S3.PV.φ (S3.PV.ι (sK ^ (N - k) * c k))) ≤ 1 ∧
      S3.PV.val (S3.PV.φ (S3.PV.ι (sK ^ (N - k) * c k)) -
        S3.PV.ψ ((Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 : Polynomial (Kvt m₁ m₂ m₃)).coeff k))
        < 1 := fun k hk => by
    rw [hιc]; exact S3.PV.regRed_val (hcoef k hk)
  have hN2 : 2 ≤ N := hJ2
  have hNsum : ∑ s, 2 * ED.d s = N := by rw [ED.sum_d, hJr]
  -- the reference value `g'`
  set e1 : K := sK ^ (N - (N - 1)) * c (N - 1) with he1def
  set B : Ω := ψb (algebraMap K Kb e1) with hBdef
  have h2Ω : (2 : Ω) ≠ 0 := by
    have : ψb (algebraMap K Kb 2) = 2 := by rw [map_ofNat, map_ofNat]
    rw [← this]; exact hψ0 2 two_ne_zero
  have hval2 : S3.PV.val (S3.PV.φ (S3.PV.ι (2 : K))) = 1 := by
    have := S3.PV.val_C (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 2 two_ne_zero
    rwa [map_ofNat, ← map_ofNat S3.PV.φ 2, ← map_ofNat S3.PV.ι 2] at this
  have hw2 : w (2 : Ω) = 1 := by
    have := tr_eq 2 hval2; rwa [map_ofNat, map_ofNat] at this
  have href1 : (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 : Polynomial (Kvt m₁ m₂ m₃)).coeff
      (N - 1) = -2 * g := by
    rw [coeff_ref N hN2]; simp only [show N - 1 ≠ N by omega, if_false, if_true]
  have hX1 := hreg' (N - 1) (by omega)
  rw [href1] at hX1
  have hψ2g : S3.PV.val (S3.PV.ψ (-2 * g)) = 1 :=
    S3.PV.val_ψ_unit (mul_ne_zero (neg_ne_zero.2 two_ne_zero) hg)
  have hvalB : S3.PV.val (S3.PV.φ (S3.PV.ι e1)) = 1 := S3.PII.val_eq_one_of_cong hψ2g hX1.2
  have hwB : w B = 1 := tr_eq e1 hvalB
  set g' : Ω := -B / 2 with hg'def
  have hwg' : w g' = 1 := by rw [hg'def, map_div₀, Valuation.map_neg, hwB, hw2, div_one]
  -- the valuation subring
  set A := w.valuationSubring
  have hE : w.IsEquiv A.valuation := Valuation.isEquiv_valuation_valuationSubring w
  -- monicity
  have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow _
  have hPdeg : P.natDegree = N := by
    rw [hPdef, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    exact hNsum
  have hPk : ∀ e k, π ^ e * P.coeff k = ψb (algebraMap K Kb (sK ^ e * c k)) := fun e k => by
    rw [hP, map_mul, map_mul, map_pow, map_pow]
  -- the hypotheses of `roots_polar`
  have h1 : ∀ k ≤ N, w (π ^ (N - k) * P.coeff k -
      (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g') ^ 2 : Polynomial Ω).coeff k) < 1 := by
    intro k hk
    rw [coeff_ref N hN2]
    by_cases hkN : k = N
    · subst hkN
      rw [if_pos rfl, Nat.sub_self, pow_zero, one_mul, ← hPdeg, hPm.coeff_natDegree, sub_self, map_zero]
      exact zero_lt_one
    rw [if_neg hkN]
    by_cases hk1 : k = N - 1
    · subst hk1
      rw [if_pos rfl, hPk, ← he1def, ← hBdef, hg'def]
      have : B - -2 * (-B / 2) = 0 := by field_simp; ring
      rw [this, map_zero]; exact zero_lt_one
    rw [if_neg hk1]
    by_cases hk2 : k = N - 2
    · subst hk2
      rw [if_pos rfl, hPk]
      set e2 : K := sK ^ (N - (N - 2)) * c (N - 2) with he2def
      have hX2 := hreg' (N - 2) (by omega)
      have href2 : (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
          Polynomial (Kvt m₁ m₂ m₃)).coeff (N - 2) = g ^ 2 := by
        rw [coeff_ref N hN2]
        simp only [show N - 2 ≠ N by omega, show N - 2 ≠ N - 1 by omega, if_false, if_true]
      rw [href2] at hX2
      have hy : S3.PV.val (S3.PV.φ (S3.PV.ι (e2 - e1 ^ 2 / 4))) < 1 := by
        set X1 := S3.PV.φ (S3.PV.ι e1)
        set X2 := S3.PV.φ (S3.PV.ι e2)
        set cc := S3.PV.ψ (-2 * g)
        have e : S3.PV.φ (S3.PV.ι (e2 - e1 ^ 2 / 4)) =
            (X2 - S3.PV.ψ (g ^ 2)) - (X1 - cc) * ((X1 + cc) * (1 / 4)) := by
          have h4 : S3.PV.φ (S3.PV.ι (4 : K)) = 4 := by rw [map_ofNat, map_ofNat]
          rw [map_sub, map_sub, map_div₀, map_div₀, map_pow, map_pow, h4]
          have : S3.PV.ψ (g ^ 2) = cc ^ 2 / 4 := by
            rw [map_pow]
            have : cc = -2 * S3.PV.ψ g := by simp only [cc, map_mul, map_neg, map_ofNat]
            rw [this]; field_simp; ring
          rw [this]; field_simp; ring
        rw [e]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hX2.2 ?_)
        rw [map_mul]
        have hc1 : S3.PV.val (X1 + cc) ≤ 1 :=
          le_trans (Valuation.map_add _ _ _) (max_le hX1.1 (S3.PV.val_ψ_le _))
        have h14 : S3.PV.val ((1 : S3.PV.Ω m₁ m₂ m₃) / 4) ≤ 1 := by
          have := S3.PV.val_C (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (1 / 4) (by norm_num)
          rw [show (algebraMap ℂ (S3.PV.Ω m₁ m₂ m₃)) (1 / 4) = 1 / 4 by rw [map_div₀, map_one, map_ofNat]] at this
          rw [this]
        calc S3.PV.val (X1 - cc) * S3.PV.val ((X1 + cc) * (1 / 4))
            ≤ S3.PV.val (X1 - cc) * 1 := by
              gcongr; rw [map_mul]; exact mul_le_one' hc1 h14
          _ < 1 := by rw [mul_one]; exact hX1.2
      have := tr_lt _ hy
      have e' : ψb (algebraMap K Kb (e2 - e1 ^ 2 / 4)) = ψb (algebraMap K Kb e2) - g' ^ 2 := by
        rw [hg'def, map_sub, map_sub, map_div₀, map_div₀, map_pow, map_pow, ← hBdef]
        have h4 : ψb (algebraMap K Kb 4) = 4 := by rw [map_ofNat, map_ofNat]
        rw [h4, div_pow, neg_sq]; norm_num
      rwa [e'] at this
    rw [if_neg hk2]
    have hX := hreg' k hk
    have hrefk : (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
        Polynomial (Kvt m₁ m₂ m₃)).coeff k = 0 := by
      rw [coeff_ref N hN2]; simp only [hkN, hk1, hk2, if_false]
    rw [hrefk, map_zero, sub_zero] at hX
    rw [sub_zero, hPk]
    exact tr_lt _ hX.2
  have h2 : ∀ k ≤ N, w (π ^ 2 * P.coeff k) ≤ 1 := by
    intro k hk
    rw [hPk]
    obtain ⟨g'', hg''⟩ := hint k hk
    refine (tr _).2 ?_
    rw [hιc]; exact (S3.PV.regRed_val hg'').1
  -- the indices with `d ≠ 0`
  have hP' : (∏ i : {s : Fin ED.n // ED.d s ≠ 0}, (Polynomial.X - Polynomial.C (a i.1)) ^ (2 * ED.d i.1)) = P := by
    rw [hPdef, ← Finset.prod_subtype (Finset.univ.filter fun s => ED.d s ≠ 0) (p := fun s => ED.d s ≠ 0)
      (by simp) (fun s => (Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s))]
    refine Finset.prod_filter_of_ne fun s _ hs => ?_
    intro h0; apply hs; rw [h0, mul_zero, pow_zero]
  have hN' : (∑ i : {s : Fin ED.n // ED.d s ≠ 0}, 2 * ED.d i.1) = N := by
    rw [← hNsum, ← Finset.sum_subtype (Finset.univ.filter fun s => ED.d s ≠ 0) (p := fun s => ED.d s ≠ 0)
      (by simp) (fun s => 2 * ED.d s)]
    refine Finset.sum_filter_of_ne fun s _ hs => ?_
    intro h0; apply hs; rw [h0, mul_zero]
  obtain ⟨i₀, hdi, hsi, hoth⟩ := S3.PV.roots_polar A (fun i : {s : Fin ED.n // ED.d s ≠ 0} => a i.1)
    (fun i => ED.d i.1) (fun i => Nat.one_le_iff_ne_zero.2 i.2) (s := π) (g := g')
    ((isEquiv_lt_one hE π).1 hπlt) ((isEquiv_eq_one hE g').1 hwg') (by rw [hN']; exact hN2)
    (fun k hk => (isEquiv_lt_one hE _).1 (by rw [hN'] at hk ⊢; rw [hP']; exact h1 k hk))
    (fun k hk => (isEquiv_le_one hE _).1 (by rw [hN'] at hk; rw [hP']; exact h2 k hk))
  refine ⟨i₀.1, hdi, ?_, fun s' hs' hd' => (isEquiv_le_one hE _).2
    (hoth ⟨s', hd'⟩ fun h => hs' (congrArg Subtype.val h))⟩
  have hsa : A.valuation (π * a i₀) = 1 := by
    rw [← (isEquiv_eq_one hE g').1 hwg']
    exact Valuation.map_eq_of_sub_lt _ (by rw [(isEquiv_eq_one hE g').1 hwg']; exact hsi)
  have := (isEquiv_eq_one hE _).2 hsa
  rw [map_mul, mul_comm, hπ] at this
  exact this

/-- **clause (b) of `PolarPairVal0`**: for a kernel field `Y` of a subspace with active set `Δ` -/
theorem polar_at_datum_Δ (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l) (Rsp₀ : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse T Rsp₀) (hsc : T.ScalarTest) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (ED : EigenData T) (Δ : Finset (Fin ED.n)) (hΔd : ∀ s ∈ Δ, ED.d s ≠ 0)
    {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hY : PolyKernelField T Y)
    (hact : ∀ s ∉ Δ, lamHat ED s Y = 0)
    (hreg : S3.RegSecE (Hgen T) (subVecE Y)) {g : Kvt m₁ m₂ m₃} (hg : g ≠ 0)
    (hs : ∀ l, RegRed (S3.usumE (subVecE Y) l) (rRespE T Rsp l * g))
    (hne : ∀ a, (T.digitsOfArc Q S3.IK.cl a).Nonempty)
    (hS : ∀ n ∈ Finset.Icc 0 (⌊T.A.mass * Q⌋₊ - L), ∀ l,
      n + Fintype.card (S3.PII.Al m₁ m₂ m₃ l) < (T.digitsOfList Q S3.IK.cl l).card)
    {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kb →+* Ω)
    (hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f))
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (hn : ∃ n ∈ Finset.Icc 0 (⌊T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) :
    ∃ s ∈ Δ, w (ψb (lamHat ED s Y)) * w (ι (TF ^ Q - 1)) = 1 ∧
      ∀ s' ∈ Δ, s' ≠ s → w (ψb (lamHat ED s' Y)) ≤ 1 := by
  obtain ⟨s, -, hpole, hoth⟩ := polar_at_datum hm Rsp₀ hR hsc Rsp ED hY hreg hg hs hne hS ι ψb hc w ht hn
  refine ⟨s, ?_, hpole, fun s' hs' hne' => hoth s' hne' (hΔd s' hs')⟩
  by_contra hsΔ
  rw [hact s hsΔ, map_zero, map_zero, zero_mul] at hpole
  exact zero_ne_one hpole

/-- the digit bound at the points of `𝒮 = {0, …, ⌊aQ⌋ − L}` (`hn`, also for `n = 0`) -/
theorem digit_bound_MM (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hQint : S3.IK.QInt MM.T Q) {L : ℕ}
    (hL : 2 * m₃ + 1 ≤ L) (hdig : ∀ a, (MM.T.digitsOfArc Q S3.IK.cl a).Nonempty)
    (h1 : 1 ≤ ⌊MM.T.A.mass * Q⌋₊ - L) :
    ∀ n ∈ Finset.Icc 0 (⌊MM.T.A.mass * Q⌋₊ - L), ∀ l,
      n + Fintype.card (S3.PII.Al m₁ m₂ m₃ l) < (MM.T.digitsOfList Q S3.IK.cl l).card := by
  intro n hn l
  rw [Finset.mem_Icc] at hn
  have hnS : max n 1 ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L) :=
    Finset.mem_Icc.2 ⟨le_max_right _ _, max_le hn.2 h1⟩
  obtain ⟨a₁, ha₁⟩ := S3.exists_arc_of_MM MM l
  have hb1 := S3.PII.S_bound MM.T Q hQint MM.balanced hL hnS l a₁ ha₁
  have hpos := S3.PII.card_Al_pos MM.T Q hdig (l := l) (by omega)
  obtain ⟨a, ha⟩ := S3.PII.exists_jIndex (l := l) (k := Fintype.card (S3.PII.Al m₁ m₂ m₃ l) - 1)
    (Nat.sub_lt hpos one_pos)
  have := S3.PII.S_bound MM.T Q hQint MM.balanced hL hnS l a.1 a.2
  rw [ha] at this
  omega

end main

end Sep

end S45

end Circle
