import P.S45.G3Newton
import P.S45.PolarVal
import P.S45.PoleTH

/-!
# S45/G3Trans — from the polar chart to every κ-compatible datum (G1 and G3 transfer in the T-form)

* `val_le_one_iff_FTA`: two data on `F = ℂ(p)(T)` trivial on `ℂ(p)` and centred at the same `ζ^n` have the same
  valuation ring on `F` (`val_le_iff_of_data`, for every element of `F`).
* `tr_T` (G1-T): a κ-compatible datum centred at `ζ^n` and the polar chart at `τ ≡ ζ^n` (`ε : ℂ(T,x) → Ω`)
  have the same valuation ring on `ℂ(T,x)` (both factor through the substitution `ℂ(T,x) → F`).
* `SpanT`: the `ℂ(T,x)`-span of the kernel fields `psiQ ∘ F`, `F ∈ H`; `κ` maps it into the `K̄`-span of `H`, `ε`
  into `Wsp`. `factorBar`: `EigenData.factor` on the `K̄`-span of `H`.
* `polar_datum_T`: for `Z ∈ SpanT` whose chart image has the polar shape (one index `i₀`, `d = 1`,
  `s λ_{i₀} ≡ G`, `G` a unit, the other `λ_t` integral), every κ-compatible datum centred at a point of `𝒮` has
  one index with `w(λ)w(T^Q − 1) = 1` and the other eigenvalues (`d ≠ 0`) integral.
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

/-! ## G1 on `F` -/

section fta

variable {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] {Γ₁ Γ₂ : Type} [LinearOrderedCommGroupWithZero Γ₁]
  [LinearOrderedCommGroupWithZero Γ₂] {Q : ℕ} [NeZero Q] {n : ℕ}

theorem val_le_one_iff_FTA (ι₁ : FTA m₁ m₂ m₃ →+* Ω₁) (w₁ : Valuation Ω₁ Γ₁)
    (ht₁ : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w₁ (ι₁ (cF x)) = 1) (hn₁ : w₁ (ι₁ (TF - cC (zeta Q ^ n))) < 1)
    (ι₂ : FTA m₁ m₂ m₃ →+* Ω₂) (w₂ : Valuation Ω₂ Γ₂)
    (ht₂ : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w₂ (ι₂ (cF x)) = 1) (hn₂ : w₂ (ι₂ (TF - cC (zeta Q ^ n))) < 1)
    (x : FTA m₁ m₂ m₃) : w₁ (ι₁ x) ≤ 1 ↔ w₂ (ι₂ x) ≤ 1 := by
  obtain ⟨ℓ1, ℓ2, hℓ2, rfl⟩ := IsFractionRing.div_surjective (A := LaurentPolynomial (Fp m₁ m₂ m₃)) x
  have h2 : ℓ2 ≠ 0 := nonZeroDivisors.ne_zero hℓ2
  by_cases h1 : ℓ1 = 0
  · subst h1; simp
  obtain ⟨N1, A1, hA1⟩ := LaurentPolynomial.exists_T_pow ℓ1
  obtain ⟨N2, A2, hA2⟩ := LaurentPolynomial.exists_T_pow ℓ2
  have hA10 : A1 ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero] at hA1
    exact hA1.elim h1 (LaurentPolynomial.isUnit_T _).ne_zero
  have hA20 : A2 ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero] at hA2
    exact hA2.elim h2 (LaurentPolynomial.isUnit_T _).ne_zero
  have hz : algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃) ℓ2 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 h2
  have p1 : 0 < w₁ (ι₁ (algebraMap _ (FTA m₁ m₂ m₃) ℓ2)) := pos_iff_ne_zero.2 ((map_ne_zero w₁).2 ((map_ne_zero ι₁).2 hz))
  have p2 : 0 < w₂ (ι₂ (algebraMap _ (FTA m₁ m₂ m₃) ℓ2)) := pos_iff_ne_zero.2 ((map_ne_zero w₂).2 ((map_ne_zero ι₂).2 hz))
  rw [map_div₀, map_div₀, map_div₀, map_div₀, div_le_one₀ p1, div_le_one₀ p2,
    val_substL_eq ι₁ w₁ ht₁ hn₁ hA1 hA10, val_substL_eq ι₁ w₁ ht₁ hn₁ hA2 hA20,
    val_substL_eq ι₂ w₂ ht₂ hn₂ hA1 hA10, val_substL_eq ι₂ w₂ ht₂ hn₂ hA2 hA20]
  have h01 : 0 < w₁ (ι₁ (TF - cC (zeta Q ^ n))) :=
    pos_iff_ne_zero.2 ((map_ne_zero w₁).2 ((map_ne_zero ι₁).2 (TF_sub_ne _)))
  have h02 : 0 < w₂ (ι₂ (TF - cC (zeta Q ^ n))) :=
    pos_iff_ne_zero.2 ((map_ne_zero w₂).2 ((map_ne_zero ι₂).2 (TF_sub_ne _)))
  rw [pow_le_pow_iff_right_of_lt_one₀ h01 hn₁, pow_le_pow_iff_right_of_lt_one₀ h02 hn₂]

end fta

/-! ## G1 on `ℂ(T,x)` -/

section gt

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {n : ℕ} (hne : ∀ a, (T.digitsOfArc Q S3.IK.cl a).Nonempty)
  (hnb : ∀ l, n + Fintype.card (S3.PII.Al m₁ m₂ m₃ l) < (T.digitsOfList Q S3.IK.cl l).card)
  {τ : S3.PV.Ω m₁ m₂ m₃} (hτ : τ ^ Q = 1 + (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)))
  (hτn : (S3.PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) (τ - algebraMap ℂ (S3.PV.Ω m₁ m₂ m₃) (zeta Q ^ n)) < 1)

include hne hnb hτn in
theorem jN_substT (f : Rx) : jN hne hnb hτ hτn (substT T Q clA f) = S3.PII.evΩ τ f := by
  have : (jN hne hnb hτ hτn).comp (substT T Q clA) = S3.PII.evΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) τ := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
    · rw [RingHom.comp_apply, substT, eval₂Hom_C, S3.PII.evΩ_C, cC, RingHom.comp_apply, jN_cF, pHom_C]
    · rcases o with _ | a
      · rw [RingHom.comp_apply, substT, eval₂Hom_X', S3.PII.evΩ_X_none]
        exact jN_TF hne hnb hτ hτn
      · rw [RingHom.comp_apply, substT, eval₂Hom_X', S3.PII.evΩ_X_some]
        have h := jN_substA hne hnb hτ hτn (X (some a))
        rw [substA, eval₂Hom_X'] at h
        exact h.trans (by rw [S3.PV.ι_alg]; rfl)
  exact congrArg (fun F : Rx →+* Ωc => F f) this

include hne hnb hτn in
/-- **G1-T** -/
theorem tr_T (hinj : Function.Injective (substA T Q clA)) {κ : Trio.KT m₁ m₂ m₃ →+* Kb}
    {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kb →+* Ω} (hT : CompatT T Q κ ι ψb)
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ)
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) (y : KT) :
    w (ψb (κ y)) ≤ 1 ↔ S3.PV.val (S3.PII.eps Q hτ y) ≤ 1 := by
  let σ : KT →+* FTA m₁ m₂ m₃ := IsFractionRing.lift (substT_injective T Q hinj)
  have hσ : ∀ f : Rx, σ (algebraMap Rx KT f) = substT T Q clA f := fun f => IsFractionRing.lift_algebraMap _ _
  have h1 : ψb.comp κ = ι.comp σ := IsFractionRing.ringHom_ext (A := Rx) fun f => by
    rw [RingHom.comp_apply, RingHom.comp_apply, hσ]; exact hT f
  have h2 : S3.PII.eps Q hτ = (jN hne hnb hτ hτn).comp σ := IsFractionRing.ringHom_ext (A := Rx) fun f => by
    rw [S3.PII.eps_alg, RingHom.comp_apply, hσ, jN_substT hne hnb hτ hτn]
  have e1 : ψb (κ y) = ι (σ y) := congrArg (fun F : KT →+* Ω => F y) h1
  have e2 : S3.PII.eps Q hτ y = jN hne hnb hτ hτn (σ y) := congrArg (fun F : KT →+* Ωc => F y) h2
  rw [e1, e2]
  exact val_le_one_iff_FTA ι w ht hn (jN hne hnb hτ hτn) S3.PV.val (jN_ht hne hnb hτ hτn) (jN_hn hne hnb hτ hτn) _

end gt

/-! ## spans and the factorization -/

/-- the `ℂ(T,x)`-span of the kernel fields `F(T^Q, x)`, `F ∈ H` -/
def SpanT (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : Submodule KT (Idx m₁ m₂ m₃ → KT) :=
  Submodule.span KT ((fun F : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ => fun a => S3.IK.psiQ Q (F a)) '' (Hgen T))

/-- the `K̄`-span of `H` -/
def SpanB (T : Trio m₁ m₂ m₃) : Submodule Kb (Idx m₁ m₂ m₃ → Kb) :=
  Submodule.span Kb ((fun u : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ => fun a => algebraMap _ Kb (u a)) '' (Hgen T))

theorem kappa_spanT {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {κ : KT →+* Kb} (hκ : IsRootEmb Q κ)
    {Z : Idx m₁ m₂ m₃ → KT} (hZ : Z ∈ SpanT T Q) : (fun a => κ (Z a)) ∈ SpanB T := by
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    refine Submodule.subset_span ⟨F, hF, ?_⟩
    funext a; exact (hκ (F a)).symm
  | zero => simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun a => κ ((x + y) a)) = (fun a => κ (x a)) + fun a => κ (y a) := by funext a; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : (fun a => κ ((c • x) a)) = κ c • fun a => κ (x a) := by funext a; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem eps_spanT {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {τ : Ωc}
    (hτ : τ ^ Q = 1 + (S3.PV.sΩ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)))
    {Z : Idx m₁ m₂ m₃ → KT} (hZ : Z ∈ SpanT T Q) : (fun a => S3.PII.eps Q hτ (Z a)) ∈ S3.PV.Wsp T := by
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    refine Submodule.subset_span ⟨F, hF, ?_⟩
    funext a; show S3.PV.κz (F a) = _; rw [S3.PII.eps_psiQ, S3.PV.κz_apply]
  | zero => simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun a => S3.PII.eps Q hτ ((x + y) a)) = (fun a => S3.PII.eps Q hτ (x a)) +
        fun a => S3.PII.eps Q hτ (y a) := by funext a; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : (fun a => S3.PII.eps Q hτ ((c • x) a)) = S3.PII.eps Q hτ c • fun a => S3.PII.eps Q hτ (x a) := by
      funext a; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

/-- the polynomial of `λ_s` over `K̄` -/
def lamPolyB {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) : MvPolynomial (Idx m₁ m₂ m₃) Kb :=
  ∑ a, MvPolynomial.X a * MvPolynomial.C (ED.lam s (fun b => if a = b then 1 else 0))

theorem eval_lamPolyB {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (w : Idx m₁ m₂ m₃ → Kb) :
    MvPolynomial.eval w (lamPolyB ED s) = ED.lam s w := by
  rw [LinearMap.pi_apply_eq_sum_univ (ED.lam s) w, lamPolyB, map_sum]
  simp [smul_eq_mul]

/-- **`EigenData.factor` on the `K̄`-span of `H`** -/
theorem factorBar (T : Trio m₁ m₂ m₃) (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) :
    ∀ w ∈ SpanB T, (Matrix.of fun a b : J => contract (T.tauZ (zBar m₁ m₂ m₃)) w a.1 b.1).det =
      (Matrix.of fun a b : J => algebraMap _ Kb (omegaGen T a.1 b.1)).det * ∏ s, ED.lam s w ^ (2 * ED.d s) := by
  intro w hw
  let M : Matrix J J (MvPolynomial (Idx m₁ m₂ m₃) Kb) :=
    Matrix.of fun a b => ∑ u, MvPolynomial.X u * MvPolynomial.C (T.tauZ (zBar m₁ m₂ m₃) u a.1 b.1)
  let P : MvPolynomial (Idx m₁ m₂ m₃) Kb :=
    M.det - MvPolynomial.C (Matrix.of fun a b : J => algebraMap _ Kb (omegaGen T a.1 b.1)).det *
      ∏ s, lamPolyB ED s ^ (2 * ED.d s)
  have hM : ∀ w, (M.map (MvPolynomial.eval w)) =
      Matrix.of fun a b : J => contract (T.tauZ (zBar m₁ m₂ m₃)) w a.1 b.1 := by
    intro w; ext a b; simp [M, contract]
  have hP : ∀ w, MvPolynomial.eval w P = (Matrix.of fun a b : J => contract (T.tauZ (zBar m₁ m₂ m₃)) w a.1 b.1).det -
      (Matrix.of fun a b : J => algebraMap _ Kb (omegaGen T a.1 b.1)).det * ∏ s, ED.lam s w ^ (2 * ED.d s) := by
    intro w
    simp only [P, map_sub, map_mul, MvPolynomial.eval_C, map_prod, map_pow, eval_lamPolyB]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM]
  have := S3.PV.polyId_extend (algebraMap (Kzx m₁ m₂ m₃) Kb) (Hgen T) P (fun u hu => by
    show MvPolynomial.eval (fun a => algebraMap _ Kb (u a)) P = 0
    rw [hP, sub_eq_zero]
    have e := ED.factor J hJ u hu
    have e1 : (Matrix.of fun a b : J => algebraMap _ Kb
        (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) u a.1 b.1)) =
        Matrix.of fun a b : J => contract (T.tauZ (zBar m₁ m₂ m₃)) (fun a => algebraMap _ Kb (u a)) a.1 b.1 := by
      ext a b
      simp only [Matrix.of_apply, contract, map_sum, map_mul, PInt.tauZ_map]
      rfl
    rw [e1] at e
    exact e) w hw
  rwa [hP, sub_eq_zero] at this

end Sep

end S45

end Circle
