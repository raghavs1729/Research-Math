import P.S45.TangentB
import P.S45.RegInt

/-!
# S45/IntegralLam — `λ_s(Y)` is integral over `ℂ[z,x]` for polynomial kernel fields `Y` (`d_s ≠ 0`)

The source (w2-a7.tex, proofs of `lem:w2-ram`, `lem:w2-norm`, `prop:w2-mixed`): "`λ(Y)` is integral over the
polynomial ring as an eigenvalue of `J_Y`". Here:
* `jac_represents`: the Jacobian `J_Y = (∂_b Y_a)` represents `A_Y`: `τ(x, J_Y u, ·) = τ(Y, u, ·)`
  (differentiate the polynomial identity `τ_z(x, Y(x), ·) = 0`; source `lem:w2-inker`);
* `jac_preserves_kerF`: `J_Y H ⊆ H` (from the representation and `τ(H, H, ·) = 0`; this is
  B3.13 `jacobian_preserves_H`, over `K̄`);
* `exists_eigen_op`: `λ_s(Y)` is an eigenvalue of `A_Y` on a complement of `H` when `d_s ≠ 0`
  (`det A_h = ∏ λ_t(h)^{2 d_t}` at `h = Y − λ_s(Y) x`);
* **`integral_lam`**: `λ_s(Y)` is a root of the monic characteristic polynomial of the polynomial matrix
  `J_Y`, so `IntegralPoly (λ_s(Y))` (the named input `hint` of `poleOrder_source`, `mixed_zero_source`;
  the input of B4.12 (i)–(ii)) holds for every `s` with `d_s ≠ 0`, in particular for `s ∈ Δ`.
-/

open MvPolynomial Matrix Module CommutingOps

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

variable {T : Trio m₁ m₂ m₃}

/-- the polynomial entries `z^{N - K}` of `τ` -/
abbrev altR (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ →
    MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
  altExtendR fun i j k => X none ^ T.expo i j k

theorem spec_altR (y : Idx m₁ m₂ m₃ → 𝕂) (u v w : Idx m₁ m₂ m₃) :
    spec T 𝕂 y (altR T u v w) = zF 𝕂 T ^ T.Nbig.toNat * T.tauZ (zF 𝕂 T) u v w := by
  have hz := zF_ne_zero T 𝕂
  have h1 := map_altExtendR ((spec T 𝕂 y : _ →+* 𝕂) : _ →+ 𝕂)
    (fun i j k => (MvPolynomial.X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ^ T.expo i j k) u v w
  refine h1.trans ?_
  rw [Trio.tauZ, ← altExtendR_eq, ← altExtendR_mul]
  congr 1
  funext i j k
  show spec T 𝕂 y (MvPolynomial.X none ^ T.expo i j k) = _
  rw [map_pow, spec, MvPolynomial.eval₂Hom_X']
  show zF 𝕂 T ^ T.expo i j k = _
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz, T.expo_cast,
    Int.toNat_of_nonneg T.Nbig_nonneg, sub_eq_add_neg]

theorem pderiv_altR (b u v w : Idx m₁ m₂ m₃) : pderiv (some b) (altR T u v w) = 0 := by
  have h : ∀ e : ℕ, pderiv (some b) ((X none : Rx) ^ e) = 0 := fun e => by
    rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne (by simp), smul_zero, smul_zero]
  rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;>
    simp [altExtendR, h]

theorem pderiv_Mpoly (b v w : Idx m₁ m₂ m₃) : pderiv (some b) (T.Mpoly v w) = altR T b v w := by
  simp only [Trio.Mpoly, of_apply, map_sum, Derivation.leibniz, pderiv_altR, smul_zero, zero_add,
    pderiv_X, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp
  · intro u _ hub; rw [Pi.single_eq_of_ne (by simpa using hub)]; simp
  · simp

theorem Mpoly_mulVec {Y : Idx m₁ m₂ m₃ → Rx}
    (hY : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T) : T.Mpoly *ᵥ Y = 0 := by
  funext v
  apply IsFractionRing.injective Rx (Kzx m₁ m₂ m₃)
  have h1 := RingHom.map_mulVec (algebraMap Rx (Kzx m₁ m₂ m₃)) T.Mpoly Y v
  rw [h1, Pi.zero_apply, map_zero, T.Mpoly_map, smul_mulVec]
  have h0 : omegaGen T *ᵥ (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) = 0 := hY
  have hv := congrFun h0 v
  simp only [Pi.smul_apply, smul_eq_mul]
  erw [hv, mul_zero]

/-- the Jacobian of `Y` over `K̄` -/
def jacK (Y : Idx m₁ m₂ m₃ → Rx) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂 :=
  of fun a b => polyBar (pderiv (some b) (Y a))

theorem deriv_identity {Y : Idx m₁ m₂ m₃ → Rx}
    (hY : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T) (b v : Idx m₁ m₂ m₃) :
    T3 T 𝕂 (Pi.single b 1) (Pi.single v 1) (toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) +
      T3 T 𝕂 (xF 𝕂 T) (Pi.single v 1) (jacK Y *ᵥ Pi.single b 1) = 0 := by
  have hp := congrArg (pderiv (some b)) (congrFun (Mpoly_mulVec hY) v)
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Pi.zero_apply,
    map_zero, pderiv_Mpoly] at hp
  have hs := congrArg (spec T 𝕂 (xF 𝕂 T)) hp
  simp only [map_sum, map_add, map_mul, map_zero, spec_altR] at hs
  have hM : ∀ w, spec T 𝕂 (xF 𝕂 T) (T.Mpoly v w) =
      zF 𝕂 T ^ T.Nbig.toNat * contract (T.tauZ (zF 𝕂 T)) (xF 𝕂 T) v w := by
    intro w
    have := congrFun (congrFun (Mpoly_spec T 𝕂 (xF 𝕂 T)) v) w
    simpa only [map_apply, Matrix.smul_apply, smul_eq_mul] using this
  simp only [hM] at hs
  have hz : zF 𝕂 T ^ T.Nbig.toNat ≠ 0 := pow_ne_zero _ (zF_ne_zero T 𝕂)
  rw [T3_apply, T3_apply, single_dotProduct, single_dotProduct, one_mul, one_mul]
  apply mul_left_cancel₀ hz
  rw [mul_zero, ← hs, mul_add]
  simp only [mulVec, dotProduct, Finset.mul_sum, contract, jacK, of_apply]
  conv_rhs => rw [Finset.sum_add_distrib, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single b (fun u _ hub => by rw [Pi.single_eq_of_ne hub, zero_mul]) (by simp),
      Pi.single_eq_same, one_mul,
      show (toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) w = polyBar (Y w) from rfl,
      polyBar_eq_spec]
    ring
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single b (fun u _ hub => by rw [Pi.single_eq_of_ne hub, mul_zero, mul_zero,
      mul_zero]) (by simp), Pi.single_eq_same, mul_one, polyBar_eq_spec, Finset.sum_mul,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
where polyBar_eq_spec (p : Rx) : polyBar p = spec T 𝕂 (xF 𝕂 T) p := (spec_xF p).symm

/-- **`J_Y` represents `A_Y`**: `τ(x, J_Y u, ·) = τ(Y, u, ·)` -/
theorem jac_represents {Y : Idx m₁ m₂ m₃ → Rx}
    (hY : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T) (u : Idx m₁ m₂ m₃ → 𝕂) :
    T3 T 𝕂 (xF 𝕂 T) (jacK Y *ᵥ u) = T3 T 𝕂 (toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) u := by
  have hT := T3_isAlt3 T 𝕂
  have key : (T3 T 𝕂 (xF 𝕂 T)).comp (jacK Y).mulVecLin =
      T3 T 𝕂 (toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) := by
    refine (Pi.basisFun 𝕂 (Idx m₁ m₂ m₃)).ext fun b => (Pi.basisFun 𝕂 (Idx m₁ m₂ m₃)).ext fun v => ?_
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply]
    have h1 := deriv_identity hY b v
    rw [T3_swap23 T 𝕂 (xF 𝕂 T), T3_swap23 T 𝕂 (Pi.single b 1), hT.swap12] at h1
    linear_combination -h1
  exact LinearMap.congr_fun key u

/-- **B3.13 over `K̄`**: `J_Y` preserves `H` -/
theorem jac_preserves_kerF {Y : Idx m₁ m₂ m₃ → Rx}
    (hY : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T) {n : Idx m₁ m₂ m₃ → 𝕂}
    (hn : n ∈ kerF 𝕂 T) : jacK Y *ᵥ n ∈ kerF 𝕂 T := by
  have hT := T3_isAlt3 T 𝕂
  have hh := toBar_mem_kerF hY
  rw [← mem_ker_T3, LinearMap.mem_ker, jac_represents hY]
  refine LinearMap.ext fun u => ?_
  exact (kills hT (T3_maximal T 𝕂) ⟨_, (mem_ker_T3 T 𝕂 _).2 hh⟩ u n ((mem_ker_T3 T 𝕂 n).2 hn)).2

variable (ED : EigenData T)

/-- `λ_s(Y)` is an eigenvalue of `A_Y` on a complement of `H` when `d_s ≠ 0` -/
theorem exists_eigen_op {h : Idx m₁ m₂ m₃ → 𝕂} (hh : h ∈ kerF 𝕂 T) {s : Fin ED.n} (hds : ED.d s ≠ 0)
    {C : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂)} (hC : IsCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) C) :
    ∃ c : C, c ≠ 0 ∧ op (T3_isAlt3 T 𝕂) hC ⟨h, (mem_ker_T3 T 𝕂 h).2 hh⟩ c = ED.lam s h • c := by
  classical
  have hT := T3_isAlt3 T 𝕂
  set hk : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := ⟨h, (mem_ker_T3 T 𝕂 h).2 hh⟩
  set hx : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) :=
    ⟨xF 𝕂 T, by rw [LinearMap.mem_ker]; exact LinearMap.ext fun v => hT.h12 (xF 𝕂 T) v⟩
  set lam := ED.lam s h
  have hdet := det_op ED hT hC (hk - lam • hx)
  have hz : ∏ t, ED.lam t ((hk - lam • hx : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) : Idx m₁ m₂ m₃ → 𝕂) ^
      (2 * ED.d t) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    have : ED.lam s ((hk - lam • hx : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) : Idx m₁ m₂ m₃ → 𝕂) = 0 := by
      simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, hk, hx, smul_eq_mul]
      rw [show xF 𝕂 T = toBar (fun v => genPt (some v)) from rfl, ED.at_x, mul_one, sub_self]
    rw [this, zero_pow (by omega)]
  rw [hz, map_sub, map_smul, op_self] at hdet
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (bot_lt_iff_ne_bot.1 (LinearMap.bot_lt_ker_of_det_eq_zero hdet))
  refine ⟨c, hc0, ?_⟩
  have := LinearMap.mem_ker.1 hc
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at this
  exact sub_eq_zero.1 this

/-- **`λ_s(Y)` is integral over `ℂ[z,x]`** for a polynomial kernel field `Y` and `d_s ≠ 0` (the form of
`IntegralPoly`) -/
theorem integral_lam {Y : Idx m₁ m₂ m₃ → Rx}
    (hY : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T) {s : Fin ED.n} (hds : ED.d s ≠ 0) :
    ∃ p : Polynomial Rx, p.Monic ∧
      p.eval₂ polyBarHom (ED.lam s (toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a))) = 0 := by
  classical
  set h := toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)
  have hh : h ∈ kerF 𝕂 T := toBar_mem_kerF hY
  set lam := ED.lam s h
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  obtain ⟨c, hc0, hc⟩ := exists_eigen_op ED hh hds hC
  set J := jacK Y
  -- `J c - λ c ∈ H`
  have h1 : J *ᵥ (c : Idx m₁ m₂ m₃ → 𝕂) - lam • (c : Idx m₁ m₂ m₃ → 𝕂) ∈ kerF 𝕂 T := by
    rw [← mem_ker_T3, LinearMap.mem_ker, map_sub, map_smul, jac_represents hY]
    have hop := op_spec' hT (T3_maximal T 𝕂) hC ⟨h, (mem_ker_T3 T 𝕂 h).2 hh⟩ c
    rw [hc, Submodule.coe_smul, map_smul] at hop
    show T3 T 𝕂 h ↑c - lam • T3 T 𝕂 (xF 𝕂 T) ↑c = 0
    rw [← hop, sub_self]
  -- `det (J - λ) = 0`
  have hdet : (J - lam • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂)).det = 0 := by
    by_contra hne
    set M := J - lam • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂)
    have hinj : Function.Injective M.mulVec :=
      mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hne))
    have hmaps : ∀ n ∈ kerF 𝕂 T, M *ᵥ n ∈ kerF 𝕂 T := fun n hn => by
      rw [show M *ᵥ n = J *ᵥ n - lam • n by simp [M, sub_mulVec, smul_mulVec]]
      exact Submodule.sub_mem _ (jac_preserves_kerF hY hn) (Submodule.smul_mem _ _ hn)
    let R : kerF 𝕂 T →ₗ[𝕂] kerF 𝕂 T := M.mulVecLin.restrict (p := kerF 𝕂 T) (q := kerF 𝕂 T) hmaps
    have hRi : Function.Injective R := fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab))
    obtain ⟨n, hn⟩ := (LinearMap.injective_iff_surjective.1 hRi) ⟨_, h1⟩
    have hn' : M *ᵥ (n : Idx m₁ m₂ m₃ → 𝕂) = M *ᵥ (c : Idx m₁ m₂ m₃ → 𝕂) := by
      have h2 : M *ᵥ (n : Idx m₁ m₂ m₃ → 𝕂) = J *ᵥ (c : Idx m₁ m₂ m₃ → 𝕂) - lam • (c : Idx m₁ m₂ m₃ → 𝕂) :=
        congrArg Subtype.val hn
      rw [h2]; simp [M, sub_mulVec, smul_mulVec]
    have hcn := hinj hn'
    have hcmem : (c : Idx m₁ m₂ m₃ → 𝕂) ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := by
      rw [mem_ker_T3, ← hcn]; exact n.2
    apply hc0
    exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ hcmem c.2)
  -- the characteristic polynomial
  let Jp : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Rx := of fun a b => pderiv (some b) (Y a)
  have hJ : J = Jp.map polyBarHom := by ext a b; rfl
  refine ⟨Jp.charpoly, Jp.charpoly_monic, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, ← hJ, Matrix.eval_charpoly]
  have e : Matrix.scalar (Idx m₁ m₂ m₃) lam - J = -(J - lam • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) 𝕂)) := by
    rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
  rw [e, det_neg, hdet, mul_zero]

/-- **B3.15, the form used in B4.9**: for a polynomial kernel field `Y` on which every eigenform
outside `Δ` vanishes (a positive field), `J_Y^N D ⊆ G` with `N = dim D/H` -/
theorem jac_pow_mem_Gsp {Δ : Finset (Fin ED.n)} (hΔ : Δ.Nonempty) {Y : Idx m₁ m₂ m₃ → Rx}
    (hY : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T)
    (hin : ∀ t ∉ Δ, ED.lam t (toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) = 0) :
    ∃ N : ℕ, ∀ d : Idx m₁ m₂ m₃ → 𝕂, (jacK Y ^ N) *ᵥ d ∈ Gsp ED Δ := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))
  have hT := T3_isAlt3 T 𝕂
  have hmax := T3_maximal T 𝕂
  set h := toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)
  have hh : h ∈ kerF 𝕂 T := toBar_mem_kerF hY
  set hk : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := ⟨h, (mem_ker_T3 T 𝕂 h).2 hh⟩
  set B : Module.End 𝕂 (Idx m₁ m₂ m₃ → 𝕂) := (jacK Y).mulVecLin
  have hB : ∀ z, T3 T 𝕂 (xF 𝕂 T) (B z) = T3 T 𝕂 hk z := fun z => jac_represents hY z
  set N := finrank 𝕂 C
  have hpow : ∀ d, (jacK Y ^ N) *ᵥ d = (B ^ N) d := fun d => by
    rw [show B = Matrix.toLin' (jacK Y) from rfl, ← Matrix.toLin'_pow]; rfl
  have hB0 : (B - (0 : 𝕂) • LinearMap.id : Module.End 𝕂 _) = B := by simp
  have hq := quotient_pow hT hmax hC hk B hB 0 N
  rw [hB0] at hq
  obtain ⟨s₀, hs₀⟩ := hΔ
  have hkerG : ∀ n ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)), n ∈ Gsp ED Δ := fun n hn =>
    Submodule.mem_iSup_of_mem s₀ (Submodule.mem_iSup_of_mem hs₀
      (ker_le_joint ED s₀ ((mem_ker_T3 T 𝕂 n).1 hn)))
  refine ⟨N, fun d => ?_⟩
  rw [hpow]
  obtain ⟨n, hn, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : d ∈ _ ⊔ C)
  rw [map_add]
  refine Submodule.add_mem _ (hkerG _ (hq.1 n hn)) ?_
  -- the complement, by joint spaces of the `op`s
  have hx0 : xF 𝕂 T ∈ LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)) := by
    rw [LinearMap.mem_ker]; exact LinearMap.ext fun v => hT.h12 (xF 𝕂 T) v
  have hwt := weight_mem hT hmax hC
    (fun s => (ED.lam s).domRestrict (LinearMap.ker (T3 T 𝕂 (xF 𝕂 T)))) (fun s => 2 * ED.d s) hx0
    (fun s => ED.at_x s) (det_op ED hT hC)
  have hint := isInternal_jointSpace (op hT hC) (op_commute hT hmax hC)
  have hcmem : (⟨c, hc⟩ : C) ∈ ⨆ χ : JointWeight (op hT hC), CommutingOps.jointSpace (op hT hC) χ.1 := by
    rw [hint.submodule_iSup_eq_top]; trivial
  have key : ∀ u : C, (B ^ N) (u : Idx m₁ m₂ m₃ → 𝕂) - ((((op hT hC hk) ^ N) u : C) : Idx m₁ m₂ m₃ → 𝕂)
      ∈ Gsp ED Δ := fun u => by
    have e : (op hT hC hk - (0 : 𝕂) • (1 : Module.End 𝕂 C)) = op hT hC hk := by
      ext w; simp
    have := hq.2 u
    rw [e] at this
    exact hkerG _ this
  show (B ^ N) ((⟨c, hc⟩ : C) : Idx m₁ m₂ m₃ → 𝕂) ∈ Gsp ED Δ
  suffices hall : ∀ u : C, u ∈ (⨆ χ : JointWeight (op hT hC), CommutingOps.jointSpace (op hT hC) χ.1) →
      (B ^ N) (u : Idx m₁ m₂ m₃ → 𝕂) ∈ Gsp ED Δ from hall _ hcmem
  intro u hu
  refine Submodule.iSup_induction
    (fun χ : JointWeight (op hT hC) => CommutingOps.jointSpace (op hT hC) χ.1)
    (motive := fun u : C => (B ^ N) (u : Idx m₁ m₂ m₃ → 𝕂) ∈ Gsp ED Δ) hu ?_ ?_ ?_
  · intro χ u hu
    have h1 := key u
    obtain ⟨t, ht⟩ := hwt χ
    have h2 : ((((op hT hC hk) ^ N) u : C) : Idx m₁ m₂ m₃ → 𝕂) ∈ Gsp ED Δ := by
      by_cases htΔ : t ∈ Δ
      · have hmem : ((op hT hC hk) ^ N) u ∈ CommutingOps.jointSpace (op hT hC) χ.1 := by
          induction N with
          | zero => simpa using hu
          | succ k ih =>
            rw [pow_succ', Module.End.mul_apply]
            exact mapsTo_jointSpace (op hT hC) (op_commute hT hmax hC) χ.1 hk ih
        exact Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem htΔ
          (joint_le ED hT hC χ.1 t ht _ hmem))
      · have h3 := pow_apply_jointSpace (op hT hC) hu hk
        rw [ht hk] at h3
        have h0 : ED.lam t h = 0 := hin t htΔ
        simp only [LinearMap.domRestrict_apply] at h3
        have e' : (op hT hC hk - (0 : 𝕂) • (1 : Module.End 𝕂 C)) = op hT hC hk := by
          ext w; simp
        rw [show ((hk : LinearMap.ker (T3 T 𝕂 (xF 𝕂 T))) : Idx m₁ m₂ m₃ → 𝕂) = h from rfl, h0,
          e'] at h3
        rw [h3]; exact Submodule.zero_mem _
    have h4 := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at h4
  · simp
  · intro u v hu hv; rw [Submodule.coe_add, map_add]; exact Submodule.add_mem _ hu hv

/-! ## the inputs `hint`, `hJN` of `poleOrder_source` / `mixed_zero_source`, discharged -/

/-- for a positive field (`Y ∈ 𝒰` with `active 𝒰 = Δ`) every eigenform outside `Δ` vanishes on `Y` -/
theorem lam_eq_zero_of_active {Δ : Finset (Fin ED.n)}
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (hact : ED.active 𝒰 = ↑Δ)
    {Yk : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hY : Yk ∈ 𝒰) (t : Fin ED.n) (ht : t ∉ Δ) :
    ED.lam t (toBar Yk) = 0 := by
  by_contra h0
  exact ht (by rw [← Finset.mem_coe, ← hact]; exact ⟨Yk, hY, h0⟩)

/-- `hint` of `poleOrder_source`: `IntegralPoly (λ_s(Y))` for `s ∈ Δ` (`d_s = 1` there) -/
theorem hint_of {Δ : Finset (Fin ED.n)} (hd : ∀ s ∈ Δ, ED.d s = 1) {Y : Idx m₁ m₂ m₃ → Rx}
    (hY : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T) (s : Δ) :
    ∃ p : Polynomial Rx, p.Monic ∧
      p.eval₂ polyBarHom (ED.lam s (toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a))) = 0 :=
  integral_lam ED hY (by rw [hd s s.2]; exact one_ne_zero)

/-- `hJN` of `poleOrder_source`, in its form with the derivations `Dx` -/
theorem hJN_of {Dx : Idx m₁ m₂ m₃ → Derivation ℂ 𝕂 𝕂} (hDx : PdExt Dx) {Δ : Finset (Fin ED.n)}
    (hΔ : Δ.Nonempty) {Y : Idx m₁ m₂ m₃ → Rx}
    (hY : (fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) ∈ Hgen T)
    (hin : ∀ t ∉ Δ, ED.lam t (toBar fun a => algebraMap Rx (Kzx m₁ m₂ m₃) (Y a)) = 0) :
    ∃ N : ℕ, ∀ d : Idx m₁ m₂ m₃ → 𝕂, ((Matrix.of fun a b =>
      Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec d ∈ Gsp ED Δ := by
  have e : (Matrix.of fun a b => Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) =
      jacK Y := by
    ext a b; exact hDx b (Y a)
  rw [e]; exact jac_pow_mem_Gsp ED hΔ hY hin

end S45

end Circle
