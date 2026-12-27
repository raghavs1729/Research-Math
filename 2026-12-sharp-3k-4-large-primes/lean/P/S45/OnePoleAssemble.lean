import P.S45.PIntS0
import P.S45.PoleAtS0
import P.S45.OnePoleFam
import P.S45.OnePoleGrid0
import P.Curve.OnePoleCount0

/-!
# S45/OnePoleAssemble — block A: the one-pole grid from its blocks (w2-a7.tex l.652–664)

`onePoleValMM_of : PolarPairVal0 → OnePoleValMM` and `onePoleGridMM_of : PolarPairVal0 → OnePoleGridMM`, from
`gridNondeg` (G0), `integralOffS0` (I), `simplePoleS0` (S0), `poleAtS0_of` (P), `exists_point_embedding`,
`exists_coeff_family` (T), `onePole_count0` (C) and `onePoleGridMM_of_val` (V).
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

theorem val_eq_one_of_mem {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {x : Ω} (hx : x ≠ 0) (h1 : x ∈ W)
    (h2 : x⁻¹ ∈ W) : W.valuation x = 1 := by
  have a := (W.valuation_le_one_iff x).2 h1
  have b := (W.valuation_le_one_iff x⁻¹).2 h2
  rw [map_inv₀] at b
  have hv : W.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  exact le_antisymm a ((inv_le_one₀ (pos_iff_ne_zero.2 hv)).1 b)

/-- values of polynomials with coefficients in `ℂ` at an element of `V` -/
theorem aeval_mem_of_mem {A L : Type} [CommRing A] [Algebra ℂ A] [Field L] (φ : A →+* L) (V : ValuationSubring L)
    (hC : ∀ c : ℂ, φ (algebraMap ℂ A c) ∈ V) {r : A} (hr : φ r ∈ V) (p : Polynomial ℂ) :
    φ (Polynomial.aeval r p) ∈ V := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    exact mul_mem (hC a) (pow_mem hr n)

theorem hPoly0_root {Q N n : ℕ} (hQ : 0 < Q) (hn : n ≤ N) : (hPoly0 Q N).eval (zetaQ Q ^ n) = 0 := by
  rw [hPoly0, Polynomial.eval_mul]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, pow_zero, (zetaQ_primitive hQ).pow_eq_one]; simp
  · have : (hPoly Q N).eval (zetaQ Q ^ n) = 0 := by
      rw [hPoly, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (i := n) (Finset.mem_Ioc.2 ⟨hpos, hn⟩) (by simp)
    rw [this, zero_mul]

/-- constants under a compatible pair `(ι, ψb, j ∘ φ)` -/
theorem iota_cC {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool)
    {Lf : Type} [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf) {Ω : Type} [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
    (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : Lf →+* Ω) (hψ : (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)))
    (hL : ∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) x))) (c : ℂ) :
    ι (cC c) = j (φ (AdjoinRoot.of (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) (algebraMap ℂ (LField ED s₀) c))) := by
  rw [← hL]
  have h := hψ (MvPolynomial.C c)
  rw [substA, MvPolynomial.eval₂Hom_C] at h
  rw [← h]
  rfl

/-- **regularity at a point of `C_Q`** -/
theorem point_regular {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (Q : ℕ) [NeZero Q]
    (cl : Fin 3 → Bool) (hdet : (GA T Q cl).det ≠ 0) (N L : ℕ) (Λ : Kbar m₁ m₂ m₃)
    (g : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))))
    (hg : ∀ (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
      (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : Lf →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) →
      ι TF = j (φ (AdjoinRoot.root _)) → ψb Λ = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) g)
    (HI : ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      (w (ι TF) ≠ 1 ∨ ∀ n ∈ Finset.Icc 0 (N - L), w (ι (TF - cC (zeta Q ^ n))) = 1) → w (ψb Λ) ≤ 1)
    (HS : ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      ∀ n ∈ Finset.Icc 0 (N - L), w (ι (TF - cC (zeta Q ^ n))) < 1 →
        w (ι (TF - cC (zeta Q ^ n)) * ψb Λ) ≤ 1)
    (Ps : Place (LField ED s₀)) (hPs : Ps.ord (zL ED s₀ - 1) = 1)
    (HP1 : ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ), (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
      (∃ n ∈ Finset.Icc 0 (N - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
      (∃ x : LField ED s₀, x ∈ Ps.1 ∧ 1 < w (ψb (x : Kbar m₁ m₂ m₃))) → w (ψb Λ) ≤ 1)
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
      have e : ι (TF - cC (zeta Q ^ n)) * ψb Λ = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a))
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
theorem pole_witness {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s₀ : Fin ED.n) (Q : ℕ) [NeZero Q]
    (cl : Fin 3 → Bool) (Λ : Kbar m₁ m₂ m₃) (g : MvPolynomial (Idx m₁ m₂ m₃) (AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀))))
    (hg : ∀ (Lf : Type) [Field Lf] (φ : AdjoinRoot (Polynomial.X ^ Q - Polynomial.C (zL ED s₀) : Polynomial (LField ED s₀)) →+* Lf) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
      (ψb : Kbar m₁ m₂ m₃ →+* Ω) (j : Lf →+* Ω), (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f)) →
      (∀ x : LField ED s₀, ψb (x : Kbar m₁ m₂ m₃) = j (φ (AdjoinRoot.of _ x))) →
      ι TF = j (φ (AdjoinRoot.root _)) → ψb Λ = MvPolynomial.eval₂ (j.comp φ) (fun a => ι (pF a)) g)
    (Ps : Place (LField ED s₀)) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ) (hψ : (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q cl f))) (hw : (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1))
    (hPsw : ∀ x : LField ED s₀, x ∈ Ps.1 → w (ψb (x : Kbar m₁ m₂ m₃)) ≤ 1) (hpole : 1 < w (ψb Λ)) :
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

/-- **block A**: the one-pole grid in valuation form from the polar pair -/
theorem onePoleValMM_of (hPP : PolarPairVal0) : OnePoleValMM := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ s₀ hs₀ hii
  obtain ⟨L, dF, q₁, Q₁, hq₁, HP⟩ := poleAtS0_of gridNondeg hPP MM S3 ED Δ hΔ s₀ hs₀ hii
  obtain ⟨q₂, Q₂, hq₂, HG⟩ := gridNondeg MM
  obtain ⟨q₃, Q₃, hq₃, HI⟩ := PInt.integralOffS0 MM S3 ED L dF
  obtain ⟨q₄, Q₄, hq₄, HS⟩ := PInt.simplePoleS0 MM S3 ED L dF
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
  obtain ⟨Ps, hPs, k, c, Y, hc, hband, hY, hsec, HP1, Ω', iΩ, ι', ψb', Γ', iΓ, w', hψ', hw', hPsw, hpole⟩ :=
    HP Q (by omega) ha1
  obtain ⟨hdet, -⟩ := HG Q (by omega) ha2
  have hΛ1 : lamHat ED s₀ Y ∈ CzbarX m₁ m₂ m₃ := hii Y hY
  have hΛ2 : lamHat ED s₀ Y ∈ eigenField ED s₀ := IntermediateField.subset_adjoin _ _ ⟨_, hY, rfl⟩
  obtain ⟨g, hg⟩ := exists_coeff_family ED s₀ Q clA _ hΛ1 hΛ2
  obtain ⟨β, hβ⟩ := pole_witness ED s₀ Q clA _ g hg Ps Ω' ι' ψb' Γ' w' hψ' hw' hPsw hpole
  obtain ⟨h, cc, s₀', N', hh, -, hmul, hN, hzero⟩ := onePole_count0 (Q := Q) (by omega)
    (a := MM.T.A.mass) (by linarith [MM.quarter_lt]) MM.le_third
  refine ⟨Q, by omega, hQpos, Ps, hPs, g.coeff β, h, cc, s₀', N', hmul, hN, hzero, ?_, hβ⟩
  intro Lf _ φ V P hP
  have key := point_regular ED s₀ Q clA hdet ⌊MM.T.A.mass * Q⌋₊ L (lamHat ED s₀ Y) g hg
    (fun Ω _ ι ψb hψ Γ _ w hw hcase =>
      HI Q (by omega) ha3 k c Y hc hband hY hsec Ω ι ψb hψ Γ w hw hcase s₀ hd)
    (fun Ω _ ι ψb hψ Γ _ w hw n hn hlt =>
      HS Q (by omega) ha4 k c Y hc hband hY hsec Ω ι ψb hψ Γ w hw n hn hlt s₀ hd)
    Ps hPs HP1 Lf φ V P hP β
  rw [hh]
  exact key

/-- **the one-pole grid at a matched minimum** (corrected C3), from the polar pair -/
theorem onePoleGridMM_of (hPP : PolarPairVal0) : OnePoleGridMM :=
  onePoleGridMM_of_val (onePoleValMM_of hPP)

end Sep

end S45

end Circle

#print axioms Circle.S45.Sep.onePoleGridMM_of
