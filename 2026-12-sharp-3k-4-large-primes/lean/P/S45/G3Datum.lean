import P.S45.G3Trans

/-!
# S45/G3Datum — the polar shape at every κ-compatible datum, from the polar chart

`chiT Z J = det(μ ω(T^Q,x)_J − τ(Z)_J)` over `ℂ(T,x)`. Through a root embedding `κ` it factors as
`det ω_J ∏_s (μ − λ_s(κ ∘ Z))^{2d_s}` (`chiT_map_kappa`, from `factorBar`), through the chart map `ε` as
`det ω_J ∏_s (μ − λ^Ω_s(ε ∘ Z))^{2d_s}` (`chiT_map_eps`, from `factorΩ`), for `Z ∈ SpanT`. So the coefficient elements
`y_k = chiT_k / det ω_J ∈ ℂ(T,x)` carry the polar shape from the chart (`coeffs_of_roots`) to every datum
(`transfer_polar`, `tr_T`): **`polar_datum_T`**.
-/

open MvPolynomial Polynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "KT" => Trio.KT m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "Ωc" => S3.PV.Ω m₁ m₂ m₃

/-- `ω(T^Q, x)` -/
def WT (T : Trio m₁ m₂ m₃) (Q : ℕ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) KT :=
  contract (T.tauZ ((Trio.varT : KT) ^ Q)) Trio.varX

/-- `det(μ ω_J − τ(Z)_J)` over `ℂ(T,x)` -/
def chiT (T : Trio m₁ m₂ m₃) (Q : ℕ) (Z : Idx m₁ m₂ m₃ → KT) (J : Finset (Idx m₁ m₂ m₃)) : Polynomial KT :=
  (Matrix.of fun a b : J => Polynomial.C (WT T Q a.1 b.1) * Polynomial.X -
    Polynomial.C (contract (T.tauZ ((Trio.varT : KT) ^ Q)) Z a.1 b.1)).det

theorem WT_eq_psiQ (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a b : Idx m₁ m₂ m₃) :
    WT T Q a b = S3.IK.psiQ Q (omegaGen T a b) := by
  simp only [WT, omegaGen, contract, map_sum, map_mul, PInt.tauZ_map, S3.IK.psiQ_z, S3.IK.psiQ_x]

theorem chiT_eval {T : Trio m₁ m₂ m₃} {Q : ℕ} {F : Type*} [Field F] (ρ : KT →+* F) {z₀ : F}
    {x₀ : Idx m₁ m₂ m₃ → F} (hz : ρ ((Trio.varT : KT) ^ Q) = z₀) (hx : ∀ a, ρ (Trio.varX a) = x₀ a)
    (Z : Idx m₁ m₂ m₃ → KT) (J : Finset (Idx m₁ m₂ m₃)) (μ : F) :
    ((chiT T Q Z J).map ρ).eval μ =
      (Matrix.of fun a b : J => contract (T.tauZ z₀) (fun c => μ * x₀ c - ρ (Z c)) a.1 b.1).det := by
  rw [chiT, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
  congr 1
  have hc : ∀ (v : Idx m₁ m₂ m₃ → KT) a b, ρ (contract (T.tauZ ((Trio.varT : KT) ^ Q)) v a b) =
      contract (T.tauZ z₀) (fun c => ρ (v c)) a b := by
    intro v a b; simp only [contract, map_sum, map_mul, PInt.tauZ_map, hz]
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [WT, hc, hc]
  have hx' : (fun c => ρ (Trio.varX c)) = x₀ := funext hx
  rw [hx']
  simp only [contract, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

theorem chiT_map_kappa {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] (ED : EigenData T) {κ : KT →+* Kb}
    (hκ : IsRootEmb Q κ) (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    {Z : Idx m₁ m₂ m₃ → KT} (hZ : Z ∈ SpanT T Q) :
    (chiT T Q Z J).map κ = Polynomial.C (Matrix.of fun a b : J => algebraMap _ Kb (omegaGen T a.1 b.1)).det *
      ∏ s, (Polynomial.X - Polynomial.C (ED.lam s (fun a => κ (Z a)))) ^ (2 * ED.d s) := by
  apply Polynomial.funext
  intro μ
  have hz : κ ((Trio.varT : KT) ^ Q) = zBar m₁ m₂ m₃ := by rw [← S3.IK.psiQ_z Q, hκ]; rfl
  have hx : ∀ a, κ (Trio.varX a) = algebraMap _ Kb (genPt (some a)) := fun a => by rw [← S3.IK.psiQ_x Q, hκ]
  rw [chiT_eval κ hz hx]
  have he : (fun c => μ * algebraMap (Kzx m₁ m₂ m₃) Kb (genPt (some c)) - κ (Z c)) =
      μ • toBar (fun v => genPt (some v) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) - fun c => κ (Z c) := by
    funext c; simp [toBar]
  have hw : (fun c => μ * algebraMap (Kzx m₁ m₂ m₃) Kb (genPt (some c)) - κ (Z c)) ∈ SpanB T := by
    rw [he]
    exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, x_mem_Hgen' T, rfl⟩)) (kappa_spanT hκ hZ)
  rw [factorBar T ED J hJ _ hw, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, he, map_sub, map_smul,
    ED.at_x, smul_eq_mul, mul_one]

theorem chiT_map_eps {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] (ED : EigenData T) {τ : Ωc}
    (hτ : τ ^ Q = 1 + (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)))
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    {Z : Idx m₁ m₂ m₃ → KT} (hZ : Z ∈ SpanT T Q) :
    (chiT T Q Z J).map (S3.PII.eps Q hτ) =
      Polynomial.C (Matrix.of fun a b : J => S3.PV.κz (omegaGen T a.1 b.1)).det *
        ∏ s, (Polynomial.X - Polynomial.C (S3.PV.lamΩ ED s (fun a => S3.PII.eps Q hτ (Z a)))) ^ (2 * ED.d s) := by
  apply Polynomial.funext
  intro μ
  have hz : S3.PII.eps Q hτ ((Trio.varT : KT) ^ Q) = S3.PV.zΩ := by
    rw [map_pow, S3.PII.eps_varT, hτ, S3.PV.zΩ_eq, S3.PI.φ_zsE]
  have hx : ∀ a, S3.PII.eps Q hτ (Trio.varX a) = S3.PV.φ (S3.xsE a) := fun a => S3.PII.eps_varX Q hτ a
  rw [chiT_eval _ hz hx]
  have hw : (fun c => μ * S3.PV.φ (S3.xsE c) - S3.PII.eps Q hτ (Z c)) ∈ S3.PV.Wsp T := by
    have : (fun c => μ * S3.PV.φ (S3.xsE c) - S3.PII.eps Q hτ (Z c)) =
        μ • (fun c => S3.PV.φ (S3.xsE c)) - fun c => S3.PII.eps Q hτ (Z c) := by funext c; simp
    rw [this]
    exact sub_mem (Submodule.smul_mem _ _ (S3.PV.x_mem_Wsp T)) (eps_spanT hτ hZ)
  rw [S3.PV.factorΩ T ED J hJ _ hw, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  congr 1
  have := S3.PV.lamΩ_lin ED s μ (-1) (fun a => S3.PV.φ (S3.xsE a)) (fun a => S3.PII.eps Q hτ (Z a))
  rw [S3.PV.lamΩ_x] at this
  have e : (fun c => μ * S3.PV.φ (S3.xsE c) - S3.PII.eps Q hτ (Z c)) =
      fun a => μ * S3.PV.φ (S3.xsE a) + (-1) * S3.PII.eps Q hτ (Z a) := by funext c; ring
  rw [e, this]; ring

/-- products over the indices with `d ≠ 0` -/
theorem prod_subtype_d {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (a : ι → F) :
    (∏ i : {i : ι // d i ≠ 0}, (Polynomial.X - Polynomial.C (a i.1)) ^ (2 * d i.1)) =
      ∏ i, (Polynomial.X - Polynomial.C (a i)) ^ (2 * d i) := by
  rw [← Finset.prod_subtype (Finset.univ.filter fun i => d i ≠ 0) (p := fun i => d i ≠ 0)
    (by simp) (fun i => (Polynomial.X - Polynomial.C (a i)) ^ (2 * d i))]
  refine Finset.prod_filter_of_ne fun i _ hi => ?_
  intro h0; apply hi; rw [h0, mul_zero, pow_zero]

theorem sum_subtype_d {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    (∑ i : {i : ι // d i ≠ 0}, 2 * d i.1) = ∑ i, 2 * d i := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun i => d i ≠ 0) (p := fun i => d i ≠ 0)
    (by simp) (fun i => 2 * d i)]
  refine Finset.sum_filter_of_ne fun i _ hi => ?_
  intro h0; apply hi; rw [h0, mul_zero]

/-- **the polar shape at every κ-compatible datum, from the chart** -/
theorem polar_datum_T {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] (ED : EigenData T)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hJdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    {Z : Idx m₁ m₂ m₃ → KT} (hZ : Z ∈ SpanT T Q)
    {n : ℕ} (hne : ∀ a, (T.digitsOfArc Q S3.IK.cl a).Nonempty)
    (hnb : ∀ l, n + Fintype.card (S3.PII.Al m₁ m₂ m₃ l) < (T.digitsOfList Q S3.IK.cl l).card)
    {τ : Ωc} (hτ : τ ^ Q = 1 + (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)))
    (hτn : (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (τ - algebraMap ℂ Ωc (zeta Q ^ n)) < 1)
    (i₀ : Fin ED.n) (hd₀ : ED.d i₀ = 1) (G : Ωc) (hG : S3.PV.val G = 1)
    (hpolc : S3.PV.val (S3.PV.sΩ * S3.PV.lamΩ ED i₀ (fun a => S3.PII.eps Q hτ (Z a)) - G) < 1)
    (hintc : ∀ t, t ≠ i₀ → ED.d t ≠ 0 → S3.PV.val (S3.PV.lamΩ ED t (fun a => S3.PII.eps Q hτ (Z a))) ≤ 1)
    (hinj : Function.Injective (substA T Q clA)) {κ : KT →+* Kb} (hκ : IsRootEmb Q κ)
    {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kb →+* Ω} (hT : CompatT T Q κ ι ψb)
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) :
    ∃ i, ED.d i = 1 ∧ w (ψb (ED.lam i fun a => κ (Z a))) * w (ι (TF ^ Q - 1)) = 1 ∧
      ∀ i', i' ≠ i → ED.d i' ≠ 0 → w (ψb (ED.lam i' fun a => κ (Z a))) ≤ 1 := by
  classical
  set N := ∑ s, 2 * ED.d s with hNdef
  have hN2 : 2 ≤ N := by
    rw [hNdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hd₀]; omega
  set DW : KT := (Matrix.of fun a b : J => WT T Q a.1 b.1).det with hDW
  set y : ℕ → KT := fun k => (chiT T Q Z J).coeff k / DW with hy
  set sT : KT := (Trio.varT : KT) ^ Q - 1 with hsT
  -- the determinants
  have hDWκ : κ DW = (Matrix.of fun a b : J => algebraMap _ Kb (omegaGen T a.1 b.1)).det := by
    rw [hDW, RingHom.map_det]; congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, WT_eq_psiQ]
    exact hκ _
  have hDWε : S3.PII.eps Q hτ DW = (Matrix.of fun a b : J => S3.PV.κz (omegaGen T a.1 b.1)).det := by
    rw [hDW, RingHom.map_det]; congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, WT_eq_psiQ, S3.PII.eps_psiQ,
      S3.PV.κz_apply]
  have hdetK : (Matrix.of fun a b : J => algebraMap _ Kb (omegaGen T a.1 b.1)).det ≠ 0 := by
    have : (Matrix.of fun a b : J => algebraMap (Kzx m₁ m₂ m₃) Kb (omegaGen T a.1 b.1)).det =
        algebraMap _ Kb (Matrix.of fun a b : J => omegaGen T a.1 b.1).det := by
      rw [RingHom.map_det]; rfl
    rw [this]; exact (_root_.map_ne_zero _).2 hJdet
  have hdetΩ : (Matrix.of fun a b : J => S3.PV.κz (omegaGen T a.1 b.1)).det ≠ 0 := by
    have : (Matrix.of fun a b : J => S3.PV.κz (omegaGen T a.1 b.1)).det =
        (S3.PV.κz : Kzx m₁ m₂ m₃ →ₐ[ℂ] Ωc).toRingHom (Matrix.of fun a b : J => omegaGen T a.1 b.1).det := by
      rw [RingHom.map_det]; rfl
    rw [this]; exact (_root_.map_ne_zero _).2 hJdet
  -- the chart coefficients
  set ac : Fin ED.n → Ωc := fun s => S3.PV.lamΩ ED s (fun a => S3.PII.eps Q hτ (Z a)) with hac
  have hPc : ∀ k, (∏ s, (Polynomial.X - Polynomial.C (ac s)) ^ (2 * ED.d s)).coeff k = S3.PII.eps Q hτ (y k) := by
    intro k
    have h := congrArg (fun p : Polynomial Ωc => p.coeff k) (chiT_map_eps ED hτ J hJ hZ)
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at h
    rw [hy, map_div₀, h, hDWε, mul_div_cancel_left₀ _ hdetΩ]
  have hsε : S3.PII.eps Q hτ sT = S3.PV.sΩ := by
    rw [hsT, map_sub, map_pow, S3.PII.eps_varT, hτ, map_one]; ring
  -- the polar shape in the chart
  obtain ⟨h1c, h2c⟩ := G3.coeffs_of_roots S3.PV.val (fun i : {s : Fin ED.n // ED.d s ≠ 0} => ac i.1)
    (fun i => ED.d i.1) (s := S3.PV.sΩ) (G := G) S3.PV.val_s_lt.le hG.le ⟨i₀, by rw [hd₀]; exact one_ne_zero⟩ hd₀
    hpolc (fun i hi => hintc i.1 (fun h => hi (Subtype.ext h)) i.2) S3.PV.val_s_lt
  rw [sum_subtype_d, prod_subtype_d] at h1c h2c
  have hrefint : ∀ k, S3.PV.val ((Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C G) ^ 2 :
      Polynomial Ωc).coeff k) ≤ 1 := by
    intro k
    rw [G3.coeff_ref' N hN2]
    have h2 : S3.PV.val (2 : Ωc) ≤ 1 := by
      rw [show (2 : Ωc) = 1 + 1 by norm_num]; exact le_trans (Valuation.map_add _ _ _) (by simp)
    split_ifs
    · simp
    · rw [map_mul, Valuation.map_neg, hG, mul_one]; exact h2
    · rw [map_pow, hG, one_pow]
    · simp
  have hreg : ∀ k ≤ N, S3.PV.val (S3.PII.eps Q hτ (sT ^ (N - k) * y k)) ≤ 1 ∧
      S3.PV.val (S3.PII.eps Q hτ (sT ^ (N - k) * y k) -
        (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C G) ^ 2 : Polynomial Ωc).coeff k) < 1 := by
    intro k hk
    have e : S3.PII.eps Q hτ (sT ^ (N - k) * y k) =
        S3.PV.sΩ ^ (N - k) * (∏ s, (Polynomial.X - Polynomial.C (ac s)) ^ (2 * ED.d s)).coeff k := by
      rw [map_mul, map_pow, hsε, hPc]
    rw [e]
    have hl := h1c k hk
    refine ⟨?_, hl⟩
    have : S3.PV.sΩ ^ (N - k) * (∏ s, (Polynomial.X - Polynomial.C (ac s)) ^ (2 * ED.d s)).coeff k =
        (S3.PV.sΩ ^ (N - k) * (∏ s, (Polynomial.X - Polynomial.C (ac s)) ^ (2 * ED.d s)).coeff k -
          (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C G) ^ 2 : Polynomial Ωc).coeff k) +
        (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C G) ^ 2 : Polynomial Ωc).coeff k := by ring
    rw [this]; exact le_trans (Valuation.map_add _ _ _) (max_le hl.le (hrefint k))
  have hint : ∀ k ≤ N, S3.PV.val (S3.PII.eps Q hτ (sT ^ 2 * y k)) ≤ 1 := by
    intro k hk
    rw [map_mul, map_pow, hsε, ← hPc]; exact h2c k hk
  -- the datum
  set a : Fin ED.n → Ω := fun s => ψb (ED.lam s fun a => κ (Z a)) with ha
  have hPw : ∀ k, (∏ s, (Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s)).coeff k = (ψb.comp κ) (y k) := by
    intro k
    have h := congrArg (fun p : Polynomial Kb => (p.map ψb).coeff k) (chiT_map_kappa ED hκ J hJ hZ)
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X] at h
    rw [RingHom.comp_apply, hy, map_div₀, hDWκ, map_div₀]
    rw [h, mul_div_cancel_left₀ _ ((_root_.map_ne_zero ψb).2 hdetK)]
  have hρs : (ψb.comp κ) sT = ι (TF ^ Q - 1) := by
    have h1 := compatT_T hT
    simp only [RingHom.comp_apply, hsT, map_sub, map_pow, h1, map_one]
  have hπlt : w ((ψb.comp κ) sT) < 1 := by rw [hρs, val_pi ht hn]; exact hn
  have h2 : S3.PV.val (S3.PII.eps Q hτ 2) = 1 := by
    rw [map_ofNat]
    have := S3.PV.val_C (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 2 two_ne_zero
    rwa [map_ofNat] at this
  obtain ⟨i, hdi, hpi, hoi⟩ := G3.transfer_polar (ψb.comp κ) w (S3.PII.eps Q hτ) S3.PV.val
    (fun y' => by rw [RingHom.comp_apply]; exact tr_T hne hnb hτ hτn hinj hT w ht hn y') h2 hN2 sT y G hG hreg hint
    a ED.d hNdef.symm hPw hπlt
  refine ⟨i, hdi, ?_, hoi⟩
  rw [← hρs]; exact hpi

end Sep

end S45

end Circle
