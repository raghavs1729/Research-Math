import P.S45.DistNorm
import P.S45.IntegralLam
import P.S45.Galois
import Mathlib.FieldTheory.Galois.Infinite

/-!
# S45/DistNormBridge — B4.8 in the form consumed by B4.11 (`hnorm`)

The norm count needs `L ∣ N^k` with **indeterminate** combination coefficients (`DividesPow`: the substituted
section is a `ℂ(T)`-combination of positive fields). The section 4 reductions (`mixed_zero_final`) supply
the divisibility for each positive field `Y` separately (`L ∣ P^k` for the polynomial `P` with
`P = N(Y) = ∏_{s∈Δ} ℓ_s(Y)`). This file proves the passage:

* `normPoly_poly` — `N(c) = ∏_{s∈Δ} Σ_j c_j ℓ_s(Y_j)` has coefficients in `ℂ[z,x]` (Galois invariant, hence
  in `ℂ(z,x)`; integral over `ℂ[z,x]` because each `ℓ_s(Y_j)` is, `integral_lam`);
* `C_dvd_of_forall_eval` — `L ∣ P(c₀)` for all `c₀ ∈ ℂ^r` gives `L ∣ P` in `ℂ[z,x][c]` (linear functionals on
  `ℂ[z,x]/(L)`);
* `dividesAtQ_of_fields` — per-field divisibility at the order `Q` gives `DividesAtQ`;
* `normCount_of_fields`, `hnorm_of_grid` — B4.8 from per-field divisibility, the latter in the shape of the
  hypothesis `hnorm` of `mixed_zero_final` **plus** two hypotheses on `L` (Laurent-primitive,
  `L(1,·) ≢ 0` on `E`), which `hnorm` omits.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

local notation "Rzx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-! ### Specialization of divisibility -/

/-- **`L ∣ P(c₀)` for all `c₀ ∈ ℂ^r` gives `L ∣ P`** in `ℂ[z,x][c]` -/
theorem C_dvd_of_forall_eval {r : ℕ} (L : Rzx) (P : MvPolynomial (Fin r) Rzx)
    (h : ∀ c₀ : Fin r → ℂ, L ∣ MvPolynomial.eval (fun j => MvPolynomial.C (c₀ j)) P) :
    MvPolynomial.C L ∣ P := by
  classical
  rw [MvPolynomial.C_dvd_iff_dvd_coeff]
  intro m
  let I : Ideal Rzx := Ideal.span {L}
  let π : Rzx →ₗ[ℂ] Rzx ⧸ I := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  suffices hπ : π (P.coeff m) = 0 by
    have := (Ideal.Quotient.eq_zero_iff_mem).1 hπ
    exact Ideal.mem_span_singleton.1 this
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (π (P.coeff m))).1 fun φ => ?_
  -- the scalar polynomial `Q_φ = Σ_d φ(π(coeff_d P)) c^d` vanishes on `ℂ^r`
  let Qφ : MvPolynomial (Fin r) ℂ := ∑ d ∈ P.support, MvPolynomial.monomial d (φ (π (P.coeff d)))
  have hev : ∀ c₀ : Fin r → ℂ, MvPolynomial.eval c₀ Qφ =
      φ (π (MvPolynomial.eval (fun j => MvPolynomial.C (c₀ j)) P)) := by
    intro c₀
    rw [MvPolynomial.eval_eq (fun j => MvPolynomial.C (c₀ j)) P]
    simp only [Qφ, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 : (∏ i ∈ d.support, (MvPolynomial.C (c₀ i) : Rzx) ^ d i) =
        MvPolynomial.C (d.prod fun n e => c₀ n ^ e) := by
      rw [Finsupp.prod, map_prod]; simp only [map_pow]
    rw [e1, mul_comm (P.coeff d), ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul, mul_comm]
  have hzero : Qφ = 0 := by
    apply MvPolynomial.funext
    intro c₀
    rw [hev, map_zero]
    have h0 : π (MvPolynomial.eval (fun j => MvPolynomial.C (c₀ j)) P) = 0 := by
      show Ideal.Quotient.mk I _ = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.mem_span_singleton.2 (h c₀))
    rw [h0, map_zero]
  by_cases hm : m ∈ P.support
  · have := congrArg (fun q => q.coeff m) hzero
    rw [MvPolynomial.coeff_zero] at this
    simp only [Qφ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at this
    rw [Finset.sum_ite_eq P.support m (fun d => φ (π (P.coeff d))), if_pos hm] at this
    exact this
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, map_zero]

/-! ### The norm form has coefficients in `ℂ[z,x]` -/

section Norm

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}

theorem fixed_rat (y : 𝕂) (hy : ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, σ y = y) :
    ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = y := by
  have h : y ∈ (⊥ : IntermediateField (Kzx m₁ m₂ m₃) 𝕂) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun σ _ => hy σ
  exact IntermediateField.mem_bot.1 h

/-- the linear form `Σ_j c_j ℓ_s(Y_j)` -/
def linForm (ED : EigenData T) {r : ℕ} (Y : Fin r → Idx m₁ m₂ m₃ → Rzx) (s : Fin ED.n) :
    MvPolynomial (Fin r) 𝕂 :=
  ∑ j, MvPolynomial.C (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a))) * MvPolynomial.X j

theorem normPoly_eq {r : ℕ} (Y : Fin r → Idx m₁ m₂ m₃ → Rzx) :
    normPoly ED Δ Y = ∏ s ∈ Δ, linForm ED Y s := rfl

/-- the conjugate of a linear form is the linear form of the conjugate index -/
theorem map_linForm {r : ℕ} {Y : Fin r → Idx m₁ m₂ m₃ → Rzx}
    (hY : ∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∈ Hgen T) (σ : Gal m₁ m₂ m₃)
    {s t : Fin ED.n} (hst : Conj ED σ s t) :
    MvPolynomial.map (σ : 𝕂 →+* 𝕂) (linForm ED Y s) = linForm ED Y t := by
  simp only [linForm, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  have h := hst _ (toBar_mem (hY j))
  rw [← h]
  show σ (ED.lam s _) = σ (ED.lam s (act σ.symm _))
  rw [act_toBar]

theorem conj_target_dist {σ : Gal m₁ m₂ m₃} {s t t' : Fin ED.n} (h : Conj ED σ s t) (h' : Conj ED σ s t') :
    t = t' := lam_inj fun v hv => by rw [← h v hv, ← h' v hv]

/-- **the norm form is Galois invariant** -/
theorem map_normPoly (hcl : GalClosed ED Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0) {r : ℕ}
    {Y : Fin r → Idx m₁ m₂ m₃ → Rzx} (hY : ∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∈ Hgen T)
    (σ : Gal m₁ m₂ m₃) :
    MvPolynomial.map (σ : 𝕂 →+* 𝕂) (normPoly ED Δ Y) = normPoly ED Δ Y := by
  classical
  have hex : ∀ (τ : Gal m₁ m₂ m₃) (s : Fin ED.n), s ∈ Δ → ∃ t, Conj ED τ s t := fun τ s hs => by
    have hx : xF 𝕂 T ∈ kerF 𝕂 T := (mem_ker_T3 T 𝕂 _).1 (by
      rw [LinearMap.mem_ker]; refine LinearMap.ext fun v => ?_; rw [(T3_isAlt3 T 𝕂).h12]; rfl)
    obtain ⟨z, hz, hz0, -⟩ := exists_eigenvector (hd s hs) (xF 𝕂 T) hx
    exact exists_conj τ s hz hz0
  choose! π hπ using hex σ
  choose! π' hπ' using hex σ.symm
  rw [normPoly_eq, map_prod]
  refine Finset.prod_bij' (fun s _ => π s) (fun t _ => π' t) (fun s hs => hcl σ s _ hs (hπ s hs))
    (fun t ht => hcl σ.symm t _ ht (hπ' t ht)) (fun s hs => ?_) (fun t ht => ?_)
    (fun s hs => map_linForm hY σ (hπ s hs))
  · -- `π' (π s) = s`
    have h1 := hπ' (π s) (hcl σ s _ hs (hπ s hs))
    exact (conj_target_dist (hπ s hs).symm h1).symm
  · have h1 := hπ (π' t) (hcl σ.symm t _ ht (hπ' t ht))
    have h2 := (hπ' t ht).symm
    rw [AlgEquiv.symm_symm] at h2
    exact (conj_target_dist h2 h1).symm

/-- **the norm form has coefficients in `ℂ[z,x]`** -/
theorem normPoly_poly (hcl : GalClosed ED Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0) {r : ℕ}
    {Y : Fin r → Idx m₁ m₂ m₃ → Rzx} (hY : ∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∈ Hgen T) :
    ∃ Np : MvPolynomial (Fin r) Rzx, MvPolynomial.map polyBarHom Np = normPoly ED Δ Y := by
  classical
  -- coefficients integral
  let S := integralClosure Rzx 𝕂
  have hR : algebraMap Rzx 𝕂 = polyBarHom := by
    rw [IsScalarTower.algebraMap_eq Rzx (Kzx m₁ m₂ m₃) 𝕂]; rfl
  have hlin : ∀ s ∈ Δ, linForm ED Y s ∈ (MvPolynomial.map (S.val : S →+* 𝕂)).range := by
    intro s hs
    refine Subring.sum_mem _ fun j _ => Subring.mul_mem _ ?_ ⟨MvPolynomial.X j, by simp⟩
    obtain ⟨p, hp, hp0⟩ := integral_lam ED (hY j) (hd s hs)
    refine ⟨MvPolynomial.C ⟨_, ⟨p, hp, by rw [hR]; exact hp0⟩⟩, by simp⟩
  have hN : normPoly ED Δ Y ∈ (MvPolynomial.map (S.val : S →+* 𝕂)).range := by
    rw [normPoly_eq]; exact Subring.prod_mem _ hlin
  obtain ⟨M, hM⟩ := hN
  have hcoeff : ∀ m, ∃ p : Rzx, polyBar p = (normPoly ED Δ Y).coeff m := by
    intro m
    have hint : IsIntegral Rzx ((normPoly ED Δ Y).coeff m) := by
      rw [← hM, MvPolynomial.coeff_map]; exact (M.coeff m).2
    have hfix : ∀ σ : Gal m₁ m₂ m₃, σ ((normPoly ED Δ Y).coeff m) = (normPoly ED Δ Y).coeff m := by
      intro σ
      have := congrArg (fun q => q.coeff m) (map_normPoly hcl hd hY σ)
      rwa [MvPolynomial.coeff_map] at this
    obtain ⟨p, hp⟩ := poly_of_integral_rat {()} (fun _ => (normPoly ED Δ Y).coeff m)
      (fun _ _ => by
        obtain ⟨q, hq, hq0⟩ := hint
        exact ⟨q, hq, by rw [← hR]; exact hq0⟩)
      (by simpa using fixed_rat _ hfix)
    exact ⟨p, by simpa using hp⟩
  choose p hp using hcoeff
  refine ⟨∑ m ∈ (normPoly ED Δ Y).support, MvPolynomial.monomial m (p m), ?_⟩
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq (normPoly ED Δ Y).support m p]
  split_ifs with hm
  · rw [polyBarHom_apply, hp]
  · rw [map_zero, MvPolynomial.notMem_support_iff.1 hm]

/-- evaluating the norm form at `c₀ ∈ ℂ^r` gives `N(Σ c₀_j Y_j)` -/
theorem eval_normPoly {r : ℕ} (Y : Fin r → Idx m₁ m₂ m₃ → Rzx) (c₀ : Fin r → ℂ) :
    MvPolynomial.eval (fun j => algebraMap ℂ 𝕂 (c₀ j)) (normPoly ED Δ Y) =
      ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃)
        (∑ j, MvPolynomial.C (c₀ j) * Y j a)) := by
  rw [normPoly_eq, map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  have e : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (∑ j, MvPolynomial.C (c₀ j) * Y j a)) =
      ∑ j, algebraMap ℂ 𝕂 (c₀ j) • toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a) := by
    funext a
    simp only [toBar, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  rw [e, map_sum]
  simp only [linForm, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Norm

/-! ### Per-field divisibility -/

section Fields

theorem polyBarHom_C (c : ℂ) : polyBarHom (MvPolynomial.C c : Rzx) = algebraMap ℂ 𝕂 c := by
  show algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap Rzx (Kzx m₁ m₂ m₃) (algebraMap ℂ Rzx c)) = _
  rw [← IsScalarTower.algebraMap_apply ℂ Rzx (Kzx m₁ m₂ m₃),
    ← IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂]

/-- `L ∣ N(Y)^k` for every positive field `Y` of every positive plane at the order `Q` -/
def FieldsDivAtQ (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (k Q : ℕ) [NeZero Q] : Prop :=
  ∀ 𝒰, PosPlaneAtQ MM S3 ED Δ Q 𝒰 → ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
    (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) → L ∣ P ^ k

/-- **per-field divisibility gives divisibility with indeterminate coefficients** -/
theorem dividesAtQ_of_fields {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hd : ∀ s ∈ Δ, ED.d s ≠ 0) {L : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {k Q : ℕ}
    [NeZero Q] (h : FieldsDivAtQ MM S3 ED Δ L k Q) : DividesAtQ MM S3 ED Δ L k Q := by
  classical
  intro 𝒰 h𝒰 r Y hY
  have h𝒰' := h𝒰
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h𝒰H, hact⟩ := h𝒰'
  have hcl : GalClosed ED Δ := galClosed_active h𝒰H hact
  have hYmem : ∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∈ 𝒰 := fun j => by
    rw [← hY]; exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨Np, hNp⟩ := normPoly_poly hcl hd fun j => h𝒰H (hYmem j)
  have hdvd : MvPolynomial.C L ∣ Np ^ k := C_dvd_of_forall_eval L (Np ^ k) fun c₀ => by
    set Yc : Idx m₁ m₂ m₃ → Rzx := fun a => ∑ j, MvPolynomial.C (c₀ j) * Y j a
    have hYc : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yc a)) ∈ 𝒰 := by
      have e : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yc a)) =
          ∑ j, algebraMap Rzx (Kzx m₁ m₂ m₃) (MvPolynomial.C (c₀ j)) •
            fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a) := by
        funext a; simp [Yc, map_sum, map_mul, Finset.sum_apply, Algebra.smul_def]
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hYmem j)
    have hP : polyBar (MvPolynomial.eval (fun j => MvPolynomial.C (c₀ j)) Np) =
        ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yc a)) := by
      rw [← eval_normPoly, ← hNp, ← polyBarHom_apply, MvPolynomial.eval_map]
      show polyBarHom (MvPolynomial.eval₂ (RingHom.id _) _ Np) = _
      rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      congr 1
      try (funext j; simp [polyBarHom_C])
    have := h 𝒰 h𝒰 Yc hYc _ hP
    rwa [← map_pow] at this
  obtain ⟨R₀, hR₀⟩ := hdvd
  refine ⟨1, R₀, one_ne_zero, ?_⟩
  have h1 : polyBar (Polynomial.aeval (MvPolynomial.X none : Rzx) (1 : Polynomial ℂ)) = 1 := by
    simp [polyBar]
  rw [h1, MvPolynomial.C_1, one_mul, ← hNp, ← map_pow, hR₀, map_mul, MvPolynomial.map_C]
  rfl

/-- **B4.8 from per-field divisibility at every large order** (corrected statement, `DistNorm`) -/
theorem normCount_of_fields (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ) (L : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hL : LaurentPrimitive L) (hLE : MvPolynomial.aeval genE (atOne L) ≠ 0) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (hdiv : ∃ Q₁ : ℕ, ∀ Q ≥ Q₁, ∀ [NeZero Q], FieldsDivAtQ MM S3 ED Δ L k Q)
    (hgrid : ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L k ε κ Q) :
    width MM.T 1 L < k * MM.T.A.mass := by
  obtain ⟨_, _, _, _, _, _, _, _, hd1, _⟩ := id hΔ
  have hd : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  obtain ⟨Q₁, hQ₁⟩ := hdiv
  exact normCount_corrected MM S3 ED Δ L hL hLE k hk
    ⟨Q₁, fun Q hQ _ => dividesAtQ_of_fields hd (hQ₁ Q hQ)⟩ hgrid

/-- **B4.8 in the shape of `hnorm`** (`mixed_zero_final`, `k = 2`, `2a < 1`), with two
hypotheses on `L` added (Laurent-primitive, `L(1,·) ≢ 0` on `E`), from the grid input -/
theorem hnorm_of_grid (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ) (ha : MM.T.A.mass < 1 / 2)
    (hgrid : ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ∃ (q₀ : ℕ) (ε κ : ℝ) (Q₂ : ℕ), 0 < q₀ ∧ 0 < ε ∧
      ∀ Q ≥ Q₂, ∀ [NeZero Q], Admissible q₀ Q → NormGrid MM S3 ED Δ L 2 ε κ Q) :
    ∀ L : MvPolynomial (ZX m₁ m₂ m₃) ℂ, L ≠ 0 → LaurentPrimitive L →
      MvPolynomial.aeval genE (atOne L) ≠ 0 →
      (∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, (∃ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 ∧ (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰) →
        ∀ P : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
        polyBar P = ∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) →
        L ∣ P ^ 2) → width MM.T 1 L < 1 := by
  intro L _ hL hLE hdiv
  have h := normCount_of_fields MM S3 ED Δ hΔ L hL hLE 2 (Or.inr rfl)
    ⟨0, fun Q _ _ 𝒰 h𝒰 Y hY P hP => hdiv Y ⟨𝒰, h𝒰.posPlaneAt, hY⟩ P hP⟩ (hgrid L)
  push_cast at h
  linarith

end Fields

end S45

end Circle
