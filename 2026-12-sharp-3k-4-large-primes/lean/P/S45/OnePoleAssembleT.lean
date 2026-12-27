import P.S45.OnePoleDesc
import P.S45.PIntT
import P.S45.OnePoleAssemble

/-!
# S45/OnePoleAssembleT — block A in the T-form: the one-pole grid from `PolarPairVal0TU`

`onePoleValMM_ofT : PolarPairVal0TU → OnePoleValMM` and `onePoleGridMM_ofT : PolarPairVal0TU → OnePoleGridMM`, from
`gridNondeg` (G0), `integralOffS0T` (I, T-form), `simplePoleS0T` (S0, T-form), `poleAtS0T_of` (P, T-form),
`exists_point_embedding`, `exists_coeff_familyT` (T, for the section's field over `ℂ(T,x)`), `onePole_count0` (C)
and `onePoleGridMM_of_val` (V).

The quantity whose coefficients are studied is `μ(ι, ψb) = Σ_a ι(h_a) ψb(λ_{s₀}(e_a))`, `h_a = Σ_u c_{a,u}(p) T^u`
(the section's field after substitution); it equals `ψb(λ_{s₀}(κ ∘ fieldX c))` for every datum compatible with a
root embedding `κ` (`lamT_eq`), and every datum compatible in the old sense is compatible with some `κ`
(`exists_compatT`). `point_regularT`, `pole_witnessT` are `point_regular`, `pole_witness` with `ψb Λ`
replaced by `Mu Ω ι ψb` (generated mechanically). `exists_coeff_familyT`: by `fieldX_descent`,
`μ = Σ_{i<Q} Q⁻¹ ι(T)^{-i} ψb(λ_{s₀}(R_i)/B(z))` with polynomial kernel fields `R_i`, and each
`λ_{s₀}(R_i)/B(z) ∈ ℂ(z)‾[x] ∩ E_{s₀}` has a coefficient family (`exists_coeff_family`).
-/

open MvPolynomial

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

/-- **regularity at a point of `C_Q`** -/
theorem point_regularT {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (Q : ℕ) [NeZero Q]
    (cl : Fin 3 → Bool) (hdet : (GA T Q cl).det ≠ 0) (N L : ℕ) (Mu : ∀ (Ω : Type) [Field Ω], (FTA m₁ m₂ m₃ →+* Ω) → (Kbar m₁ m₂ m₃ →+* Ω) → Ω)
    (g : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))))
    (hg : ∀ (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
      (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : Lf →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) →
      ι TF = j (φ (AdjoinRoot.root _)) → Mu Ω ι ψb = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) g)
    (HI : ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      (w (ι TF) ≠ 1 ∨ ∀ n ∈ Finset.Icc 0 (N - L), w (ι (TF - cC (zeta Q ^ n))) = 1) → w (Mu Ω ι ψb) ≤ 1)
    (HS : ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ n ∈ Finset.Icc 0 (N - L), w (ι (TF - cC (zeta Q ^ n))) < 1 →
        w (ι (TF - cC (zeta Q ^ n)) * Mu Ω ι ψb) ≤ 1)
    (Ps : Place (LField ED s₀)) (hPs : Ps.ord (zL ED s₀ - 1) = 1)
    (HP1 : ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      (∃ n ∈ Finset.Icc 0 (N - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
      (∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃))) → w (Mu Ω ι ψb) ≤ 1)
    (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf) (V : ValuationSubring Lf) (P : Place (LField ED s₀))
    (hP : ∀ x : LField ED s₀, φ (AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) x) ∈ V ↔ x ∈ P.1) (β : Idx m₁ m₂ m₃ →₀ ℕ) :
    (P ≠ Ps → φ (g.coeff β) ∈ V) ∧
      (P = Ps → φ (Polynomial.aeval (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) (hPoly0 Q N) * g.coeff β) ∈ V) := by
  classical
  have hz := zL_transcendental ED s₀
  have _ := LField_finite ED s₀
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hC : ∀ c : ℂ, φ (AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) (algebraMap ℂ (LField ED s₀) c)) ∈ V :=
    fun c => (hP _).2 (P.2.1 c)
  have hCA : ∀ c : ℂ, φ (algebraMap ℂ (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) c) ∈ V := fun c => hC c
  obtain ⟨Ω, _, ι, ψb, j, W, hψ, hL, hT, hW1, hW2, hW3⟩ := exists_point_embedding ED s₀ Q cl hdet Lf φ V hC
  set w := W.valuation with hwdef
  have hw : (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) := fun x hx =>
    val_eq_one_of_mem W ((map_ne_zero ι).2 ((map_ne_zero cF).2 hx)) (hW1 x hx).1 (hW1 x hx).2
  have hΛ := hg Lf φ Ω ι ψb j hψ hL hT
  have hcoef : ∀ q : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))),
      w (MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) q) ≤ 1 → ∀ β, φ (q.coeff β) ∈ V := by
    intro q hq β
    have h1 : MvPolynomial.eval₂ j (fun a => ι (pF a)) (MvPolynomial.map φ q) ∈ W := by
      rw [MvPolynomial.eval₂_map]; exact (W.valuation_le_one_iff _).1 hq
    have h2 := hW3 _ h1 β
    rwa [MvPolynomial.coeff_map] at h2
  -- the root is integral at `P_*`
  have hrootV : P = Ps → φ (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) ∈ V := by
    intro hPe
    have hne : zL ED s₀ - 1 ≠ 0 := fun h0 => by rw [h0] at hPs; simp [Place.ord] at hPs
    have h1 : zL ED s₀ - 1 ∈ Ps.1 := (mem_iff_ord hz Ps hne).2 (by omega)
    have hzP : zL ED s₀ ∈ Ps.1 := by
      have := add_mem h1 (one_mem Ps.1); rwa [sub_add_cancel] at this
    have hrQ : (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) ^ Q = AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) (zL ED s₀) := by
      have h := AdjoinRoot.eval₂_root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at h
      exact h
    have hV' : φ (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) ^ Q ∈ V := by
      rw [← map_pow, hrQ]; exact (hP _).2 (hPe ▸ hzP)
    by_contra hnot
    have hinv := (V.mem_or_inv_mem (φ (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))))).resolve_left hnot
    have hr0 : φ (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) ≠ 0 := fun h0 => hnot (h0 ▸ zero_mem V)
    have : φ (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) = φ (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) ^ Q * (φ (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))))⁻¹ ^ (Q - 1) := by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hr0), ← pow_succ']
      congr 1; omega
    exact hnot (this ▸ mul_mem hV' (pow_mem hinv _))
  have hcc : ∀ z : ℂ, w (ι (cC z)) ≤ 1 := fun z => by
    by_cases hz0 : z = 0
    · rw [hz0, map_zero, map_zero, map_zero]; exact zero_le_one
    · exact (hw _ ((map_ne_zero (algebraMap ℂ (Fp m₁ m₂ m₃))).2 hz0)).le
  by_cases hc : (w (ι TF) ≠ 1 ∨ ∀ n ∈ Finset.Icc 0 (N - L), w (ι (TF - cC (zeta Q ^ n))) = 1)
  · have h1 := HI Ω ι ψb hψ _ w hw hc
    rw [hΛ] at h1
    have h2 := hcoef g h1 β
    refine ⟨fun _ => h2, fun hPe => ?_⟩
    rw [map_mul]
    exact mul_mem (aeval_mem_of_mem φ V hCA (hrootV hPe) _) h2
  · push Not at hc
    obtain ⟨hT1, n, hn, hne⟩ := hc
    have hle : w (ι (TF - cC (zeta Q ^ n))) ≤ 1 := by
      rw [map_sub]; exact le_trans (Valuation.map_sub w _ _) (max_le hT1.le (hcc _))
    have hlt := lt_of_le_of_ne hle hne
    by_cases hPe : P = Ps
    · refine ⟨fun h => absurd hPe h, fun _ => ?_⟩
      have h1 := HS Ω ι ψb hψ _ w hw n hn hlt
      have e : ι (TF - cC (zeta Q ^ n)) * Mu Ω ι ψb = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a))
          (MvPolynomial.C (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) - algebraMap ℂ (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) (zeta Q ^ n)) * g) := by
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ← hΛ]
        congr 1
        rw [RingHom.comp_apply, map_sub, map_sub, map_sub, hT, iota_cC ED s₀ Q cl φ ι ψb j hψ hL]
        rfl
      rw [e] at h1
      have h2 := hcoef _ h1 β
      rw [MvPolynomial.coeff_C_mul] at h2
      have hroot0 : (hPoly0 Q N).eval (zeta Q ^ n) = 0 :=
        hPoly0_root hQ ((Finset.mem_Icc.1 hn).2.trans (Nat.sub_le _ _))
      obtain ⟨h', hh'⟩ : (Polynomial.X - Polynomial.C (zeta Q ^ n)) ∣ hPoly0 Q N :=
        Polynomial.dvd_iff_isRoot.2 hroot0
      have e2 : Polynomial.aeval (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) (hPoly0 Q N) * g.coeff β =
          Polynomial.aeval (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) h' *
            ((AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) - algebraMap ℂ (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) (zeta Q ^ n)) * g.coeff β) := by
        rw [hh', map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; ring
      rw [e2, map_mul]
      exact mul_mem (aeval_mem_of_mem φ V hCA (hrootV hPe) _) h2
    · refine ⟨fun _ => ?_, fun h => absurd h hPe⟩
      have hx : ∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃)) := by
        by_contra hcon
        push Not at hcon
        have hsub : ∀ x ∈ Ps.1, x ∈ P.1 := fun x hx =>
          (hP x).1 ((hW2 _).1 (by rw [← hL]; exact (W.valuation_le_one_iff _).1 (hcon x hx)))
        have hne' : ∃ y ∈ P.1, y ∉ Ps.1 := by
          by_contra h2
          push Not at h2
          exact hPe (Subtype.ext (SetLike.ext fun x => ⟨h2 x, hsub x⟩))
        exact P.2.2 (SetLike.ext fun x => ⟨fun _ => trivial, fun _ => eq_top_of_place_lt hz Ps P.1 hsub hne' x⟩)
      have h1 := HP1 Ω ι ψb hψ _ w hw ⟨n, hn, hlt⟩ hx
      rw [hΛ] at h1
      exact hcoef g h1 β

/-- **the pole**: a point over `P_*` at which some coefficient is not integral -/
theorem pole_witnessT {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (Q : ℕ) [NeZero Q]
    (cl : Fin 3 → Bool) (Mu : ∀ (Ω : Type) [Field Ω], (FTA m₁ m₂ m₃ →+* Ω) → (Kbar m₁ m₂ m₃ →+* Ω) → Ω) (g : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))))
    (hg : ∀ (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
      (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : Lf →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) →
      ι TF = j (φ (AdjoinRoot.root _)) → Mu Ω ι ψb = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) g)
    (Ps : Place (LField ED s₀)) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ) (hψ : (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f))) (hw : (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1))
    (hPsw : ∀ x : LField ED s₀, x ∈ Ps.1 → w (ψb (x : Kbar m₁ m₂ m₃)) ≤ 1) (hpole : 1 < w (Mu Ω ι ψb)) :
    ∃ β, ∃ (L : Type) (_ : Field L) (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* L) (V : ValuationSubring L),
      (∀ x ∈ Ps.1, φ (AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) x) ∈ V) ∧ φ (g.coeff β) ∉ V := by
  classical
  have hzroot : Polynomial.eval₂ (ψb.comp (algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃))) (ι TF) (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero]
    have h := hψ (MvPolynomial.X none)
    rw [substA, MvPolynomial.eval₂Hom_X'] at h
    rw [← map_pow]
    exact h.symm
  let φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Ω := AdjoinRoot.lift (ψb.comp (algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃))) (ι TF) hzroot
  have hL : ∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = (RingHom.id Ω) (φ (AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) x)) :=
    fun x => by rw [AdjoinRoot.lift_of]; rfl
  have hT : ι TF = (RingHom.id Ω) (φ (AdjoinRoot.root (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))) := by rw [AdjoinRoot.lift_root]; rfl
  have hΛ := hg Ω φ Ω ι ψb (RingHom.id Ω) hψ hL hT
  by_contra hcon
  push Not at hcon
  have hall : ∀ β, w (φ (g.coeff β)) ≤ 1 := fun β =>
    (Valuation.mem_valuationSubring_iff w _).1 (hcon β Ω _ φ w.valuationSubring fun x hx =>
      (Valuation.mem_valuationSubring_iff w _).2 (by
        have e : φ (AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) x) = ψb (x : Kbar m₁ m₂ m₃) := (hL x).symm
        rw [e]; exact hPsw x hx))
  refine absurd hpole (not_lt.2 ?_)
  rw [hΛ, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le w fun d _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_one' (hall d) (Finset.prod_le_one' fun i _ => ?_)
  have hX : algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) (MvPolynomial.X i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)
  have h1 : w (ι (pF i)) = 1 := hw _ hX
  rw [map_pow, h1, one_pow]

/-- `polyBar` as a ring map -/
def pbHom : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* Kbar m₁ m₂ m₃ :=
  (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).comp (algebraMap _ _)

theorem polyBar_aeval_none (B : Polynomial ℂ) :
    polyBar (Polynomial.aeval (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) B) = Polynomial.aeval (zBar m₁ m₂ m₃) B := by
  have h1 : polyBar (Polynomial.aeval (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) B) =
      pbHom (Polynomial.aeval (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) B) := rfl
  rw [h1, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def]
  congr 1

/-- **coefficient family for the section's field** -/
theorem exists_coeff_familyT {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (Q : ℕ) [NeZero Q]
    (hii : ∀ Y, PolyKernelField T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃)
    (hinj : Function.Injective (substA T Q clA)) (hdet : (GA T Q clA).det ≠ 0)
    (hdetG : (T.Gmat Q clA).det ≠ 0) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (hK : KernelT T Q (T.fieldX Q clA c)) :
    ∃ g : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))),
      ∀ (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf)
        (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : Lf →+* Ω),
        (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f)) →
        (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) →
        ι TF = j (φ (AdjoinRoot.root _)) →
        PInt.lamL ED ψb s₀ (fun a => ι (secF T Q c a)) = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) g := by
  classical
  obtain ⟨B, R, hB, hRk, hexp⟩ := fieldX_descent T Q hdetG c hK
  set Bz : MvPolynomial (ZX m₁ m₂ m₃) ℂ := Polynomial.aeval (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) B with hBz
  set pb : Kbar m₁ m₂ m₃ := polyBar Bz with hpb
  have hz := zL_transcendental ED s₀
  have hpbz : pb = Polynomial.aeval (zBar m₁ m₂ m₃) B := polyBar_aeval_none B
  have hBz0 : Bz ≠ 0 := fun h0 =>
    hB (Polynomial.toMvPolynomial_injective (R := ℂ) (none : ZX m₁ m₂ m₃) (by rw [map_zero]; exact h0))
  have hpb0 : pb ≠ 0 := by
    intro h0
    apply hBz0
    apply IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
    apply (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective
    rw [map_zero, map_zero]; exact h0
  have hpbin : pb⁻¹ ∈ CzbarX m₁ m₂ m₃ := by
    refine Algebra.subset_adjoin (Or.inl ?_)
    have hmem : pb ∈ Algebra.adjoin ℂ {zBar m₁ m₂ m₃} := by
      rw [hpbz]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _
    have : IsAlgebraic (Algebra.adjoin ℂ {zBar m₁ m₂ m₃}) pb :=
      isAlgebraic_algebraMap (R := Algebra.adjoin ℂ {zBar m₁ m₂ m₃}) (A := Kbar m₁ m₂ m₃) ⟨pb, hmem⟩
    exact this.inv
  set Λ : ℕ → Kbar m₁ m₂ m₃ := fun i => pb⁻¹ * lamHat ED s₀ (R i) with hΛ
  have hΛ1 : ∀ i, Λ i ∈ CzbarX m₁ m₂ m₃ := fun i => mul_mem hpbin (hii (R i) (hRk i))
  have hΛ2 : ∀ i, Λ i ∈ eigenField ED s₀ := fun i =>
    mul_mem (inv_mem (IntermediateField.algebraMap_mem _ (algebraMap _ (Kzx m₁ m₂ m₃) Bz)))
      (lamHat_mem s₀ (hRk i))
  choose g hg using fun i => exists_coeff_family ED s₀ Q clA (Λ i) (hΛ1 i) (hΛ2 i)
  have hz0 : zL ED s₀ ≠ 0 := fun h0 => hz (h0 ▸ isAlgebraic_zero)
  obtain ⟨rU, hrU⟩ := exists_root_unit (zL ED s₀) hz0 Q
  refine ⟨∑ i ∈ Finset.range Q, MvPolynomial.C (AdjoinRoot.of _ (algebraMap ℂ (LField ED s₀) ((Q : ℂ)⁻¹)) *
    ((rU⁻¹ ^ i : (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))ˣ) :
      AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))) * g i, ?_⟩
  intro Lf _ φ Ω _ ι ψb j hψ hL hT
  obtain ⟨κ, hκ, hTκ⟩ := exists_compatT T Q hinj ι ψb hψ
  have hC : ∀ q : ℂ, (j.comp φ) (AdjoinRoot.of _ (algebraMap ℂ (LField ED s₀) q)) = ι (cC q) := by
    intro q
    rw [RingHom.comp_apply, ← hL]
    have h1 := hψ (MvPolynomial.C q)
    rw [polyBar_C', substA, eval₂Hom_C] at h1
    exact h1
  have hroot : (j.comp φ) (((rU⁻¹ : (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))ˣ)) :
      AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) = (ι TF)⁻¹ := by
    have h1 : (j.comp φ) ((rU⁻¹ : (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))ˣ) :
        AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) *
        (j.comp φ) (rU : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    simp only [RingHom.comp_apply] at h1
    rw [hrU, ← hT] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hvec : (fun a => κ (T.fieldX Q clA c a)) = ∑ i ∈ Finset.range Q,
      κ ((Q : Trio.KT m₁ m₂ m₃)⁻¹ * Trio.varT ^ (-(i : ℤ))) •
        (pb⁻¹ • toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (R i a)) := by
    funext a
    rw [hexp a, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul κ, hκ, map_div₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, toBar, div_eq_inv_mul]
    rfl
  have hLHS : PInt.lamL ED ψb s₀ (fun a => ι (secF T Q c a)) = ∑ i ∈ Finset.range Q,
      ψb (κ ((Q : Trio.KT m₁ m₂ m₃)⁻¹ * Trio.varT ^ (-(i : ℤ)))) * ψb (Λ i) := by
    rw [← lamT_eq hTκ hdet, lamT, hvec, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, map_mul]
    rfl
  have hci : ∀ i : ℕ, ψb (κ ((Q : Trio.KT m₁ m₂ m₃)⁻¹ * Trio.varT ^ (-(i : ℤ)))) =
      (j.comp φ) (AdjoinRoot.of _ (algebraMap ℂ (LField ED s₀) ((Q : ℂ)⁻¹)) *
        ((rU⁻¹ ^ i : (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))ˣ) :
          AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)))) := by
    intro i
    have hQ : ((Q : Trio.KT m₁ m₂ m₃)) = algebraMap ℂ (Trio.KT m₁ m₂ m₃) (Q : ℂ) := (map_natCast _ Q).symm
    rw [map_mul κ, map_mul ψb, map_inv₀ κ, map_inv₀ ψb, hQ, compatT_C hTκ, map_zpow₀ κ, map_zpow₀ ψb,
      compatT_T hTκ, map_mul (j.comp φ), hC, Units.val_pow_eq_pow_val, map_pow, hroot, map_inv₀ cC, map_inv₀ ι,
      zpow_neg, zpow_natCast, inv_pow]
  rw [hLHS, show (MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) :
      MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))) → Ω) =
      MvPolynomial.eval₂Hom (j.comp φ) (fun a => ι (pF a)) from rfl, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hci, map_mul (MvPolynomial.eval₂Hom (j.comp φ) fun a => ι (pF a)), MvPolynomial.eval₂Hom_C,
    MvPolynomial.coe_eval₂Hom, ← hg i Lf φ Ω ι ψb j hψ hL hT]

/-- `det G(T) ≠ 0` over `ℂ(T,x)` from a compatible datum -/
theorem det_Gmat_ne {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃}
    {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kbar m₁ m₂ m₃ →+* Ω} (h : CompatT T Q κ ι ψb)
    (hdet : (GA T Q clA).det ≠ 0) : (T.Gmat Q clA).det ≠ 0 := by
  intro h0
  apply hdet
  apply ι.injective
  rw [map_zero, RingHom.map_det]
  have e : ι.mapMatrix (GA T Q clA) = (ψb.comp κ).mapMatrix (T.Gmat Q clA) := by
    ext a b; exact (compatT_Gmat h a b).symm
  rw [e, ← RingHom.map_det, h0, map_zero]

/-- **block A in the T-form**: the one-pole grid in valuation form from the polar pair with the polar link -/
theorem onePoleValMM_ofT (hPP : PolarPairVal0TU) : OnePoleValMM := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ s₀ hs₀ hii
  obtain ⟨L, dF, q₁, Q₁, hq₁, HP⟩ := poleAtS0T_of gridNondeg hPP MM S3 ED Δ hΔ s₀ hs₀ hii
  obtain ⟨q₂, Q₂, hq₂, HG⟩ := gridNondeg MM
  obtain ⟨q₃, Q₃, hq₃, HI⟩ := integralOffS0T MM S3 ED L dF
  obtain ⟨q₄, Q₄, hq₄, HS⟩ := simplePoleS0T MM S3 ED L dF
  have hd : ED.d s₀ ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, hd1, _⟩ := hΔ
    rw [hd1 s₀ hs₀]; exact one_ne_zero
  refine ⟨5 / 12, by norm_num, fun Q₀ => ?_⟩
  have hq : 0 < q₁ * q₂ * q₃ * q₄ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₁ hq₂) hq₃) hq₄
  set Q : ℕ := q₁ * q₂ * q₃ * q₄ * (Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + 12) with hQdef
  have hQge : Q₀ + Q₁ + Q₂ + Q₃ + Q₄ + 12 ≤ Q := Nat.le_mul_of_pos_left _ hq
  have hQpos : 0 < Q := by omega
  haveI : NeZero Q := ⟨by omega⟩
  have hadm : ∀ qi, qi ∣ q₁ * q₂ * q₃ * q₄ → Admissible qi Q := fun qi hqi =>
    ⟨hQpos, Dvd.dvd.mul_right hqi _⟩
  have ha1 := hadm q₁ ⟨q₂ * q₃ * q₄, by ring⟩
  have ha2 := hadm q₂ ⟨q₁ * q₃ * q₄, by ring⟩
  have ha3 := hadm q₃ ⟨q₁ * q₂ * q₄, by ring⟩
  have ha4 := hadm q₄ ⟨q₁ * q₂ * q₃, by ring⟩
  obtain ⟨Ps, hPs, k, c, hc, hband, hK, HP1, κ', hκ', Ω', iΩ, ι', ψb', Γ', iΓ, w', hT', hw', hPsw, hpole⟩ :=
    HP Q (by omega) ha1
  obtain ⟨hdet, hinj⟩ := HG Q (by omega) ha2
  have hdetG := det_Gmat_ne hT' hdet
  let Mu : ∀ (Ω : Type) [Field Ω], (FTA m₁ m₂ m₃ →+* Ω) → (Kbar m₁ m₂ m₃ →+* Ω) → Ω :=
    fun Ω _ ι ψb => PInt.lamL ED ψb s₀ (fun a => ι (secF MM.T Q c a))
  obtain ⟨g, hg⟩ := exists_coeff_familyT ED s₀ Q hii hinj hdet hdetG c hK
  have hpole' : 1 < w' (Mu Ω' ι' ψb') := by
    show 1 < w' (PInt.lamL ED ψb' s₀ (fun a => ι' (secF MM.T Q c a)))
    rw [← lamT_eq hT' hdet]; exact hpole
  obtain ⟨β, hβ⟩ := pole_witnessT ED s₀ Q clA Mu g hg Ps Ω' ι' ψb' Γ' w' (compat_of_compatT hκ' hT') hw' hPsw
    hpole'
  obtain ⟨h, cc, s₀', N', hh, -, hmul, hN, hzero⟩ := onePole_count0 (Q := Q) (by omega)
    (a := MM.T.A.mass) (by linarith [MM.quarter_lt]) MM.le_third
  refine ⟨Q, by omega, hQpos, Ps, hPs, g.coeff β, h, cc, s₀', N', hmul, hN, hzero, ?_, hβ⟩
  intro Lf _ φ V P hP
  have key := point_regularT ED s₀ Q clA hdet ⌊MM.T.A.mass * Q⌋₊ L Mu g hg
    (fun Ω _ ι ψb hψ Γ _ w hw hcase => by
      obtain ⟨κ, hκ, hTκ⟩ := exists_compatT MM.T Q hinj ι ψb hψ
      have := HI Q (by omega) ha3 k c hc hband hK κ hκ Ω ι ψb hTκ Γ w hw hcase s₀ hd
      show w (PInt.lamL ED ψb s₀ (fun a => ι (secF MM.T Q c a))) ≤ 1
      rwa [lamT_eq hTκ hdet] at this)
    (fun Ω _ ι ψb hψ Γ _ w hw n hn hlt => by
      obtain ⟨κ, hκ, hTκ⟩ := exists_compatT MM.T Q hinj ι ψb hψ
      have := HS Q (by omega) ha4 k c hc hband hK κ hκ Ω ι ψb hTκ Γ w hw n hn hlt s₀ hd
      show w (ι (TF - cC (zeta Q ^ n)) * PInt.lamL ED ψb s₀ (fun a => ι (secF MM.T Q c a))) ≤ 1
      rwa [lamT_eq hTκ hdet] at this)
    Ps hPs
    (fun Ω _ ι ψb hψ Γ _ w hw hn hx => by
      obtain ⟨κ, hκ, hTκ⟩ := exists_compatT MM.T Q hinj ι ψb hψ
      have := HP1 κ hκ Ω ι ψb hTκ Γ w hw hn hx
      show w (PInt.lamL ED ψb s₀ (fun a => ι (secF MM.T Q c a))) ≤ 1
      rwa [lamT_eq hTκ hdet] at this)
    Lf φ V P hP β
  rw [hh]
  exact key

/-- **the one-pole grid at a matched minimum** (corrected C3), T-form, from the polar pair with the polar link -/
theorem onePoleGridMM_ofT (hPP : PolarPairVal0TU) : OnePoleGridMM :=
  onePoleGridMM_of_val (onePoleValMM_ofT hPP)

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.onePoleGridMM_ofT
