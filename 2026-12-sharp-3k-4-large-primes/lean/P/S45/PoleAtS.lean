import P.S45.OnePoleDefs
import P.Curve.PoleCore
import P.Curve.PointVal

/-!
# S45/PoleAtS — block P of the one-pole grid: `PoleAtS` (w2-a7.tex l.655–660; `lem:w2-polar`)

Named input: **`PolarPairVal`**, the valuation form of `lem:w2-polar` on the grid (clauses (a), (b)) together with
"the local lattices coincide" (clause (c), `ChartCoincideAt`); and `GridNondeg`.
Proved here: `poleAtS_of : GridNondeg → PolarPairVal → PoleAtS`.

**Statement finding.** `PolarEHyp` (one existential order `Q`, a local `ℂ(s,v,t)`-combination) does not give the
section needed at every large admissible `Q` (a global section of twist `k` vanishing on the band with `g ≠ 0` at the
points of `𝒮`); it is not used.

The proof uses no decomposition groups: with `E = eigenField ED s₀ ⊇ 𝕃`, `f = λ_{s₀}(Y)`, `π = z − 1` and
`u = w ∘ ψb`, the trace formula `u(a) = u(Tr_{E/ℂ(z,x)}(a f^j) π^j)` (`Curve/PoleCore.lean`) reads the valuation of
`𝕃` off the valuation of `ℂ(z,x)`, which is discrete with uniformizer `π` and independent of the point of `𝒮`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **"the local lattices coincide"** (w2-a7.tex l.659; w2-a6.tex l.871–873): the valuations centred at the points
of `𝒮` induce the same valuation ring of `ℂ(z,x)` (the ring `𝒪` of `s = z − 1` with `(v,t)` generic) -/
def ChartCoincideAt (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
    (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f)) →
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
    (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
    (∃ n ∈ Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
  ∀ (Ω' : Type) [Field Ω'] (ι' : FTA m₁ m₂ m₃ →+* Ω') (ψb' : Kbar m₁ m₂ m₃ →+* Ω'),
    (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb' (polyBar f) = ι' (substA T Q clA f)) →
  ∀ (Γ' : Type) [LinearOrderedCommGroupWithZero Γ'] (w' : Valuation Ω' Γ'),
    (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w' (ι' (cF x)) = 1) →
    (∃ n ∈ Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L), w' (ι' (TF - cC (zeta Q ^ n))) < 1) →
  ∀ y : Kzx m₁ m₂ m₃, w (ψb (algebraMap _ (Kbar m₁ m₂ m₃) y)) ≤ 1 ↔ w' (ψb' (algebraMap _ (Kbar m₁ m₂ m₃) y)) ≤ 1

/-- **named input of block P: the polar pair in valuation form** (`lem:w2-polar` (a), (b) as used in w2-a7.tex
l.655–659). At a positive active orbit `Δ` there are `L`, `dF` such that at every large admissible `Q` the set `𝒮`
is nonempty and there is a section `c ∈ GammaSet` vanishing on the band, with polynomial kernel field `Y`, such that
* (a) at every `T_n`, `n ∈ 𝒮`, some list sum of the outputs is nonzero (`g ≠ 0`);
* (b) at every valuation as in block I centred at a point of `𝒮`, exactly one conjugate `λ_s(Y)`, `s ∈ Δ`, has a
  pole, and it is simple with unit leading coefficient (`λ = g/s + O(1)`): `w(λ_s(Y)) w(T^Q − 1) = 1`;
* (c) the local lattices coincide (`ChartCoincideAt`). -/
def PolarPairVal : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
    ∃ L dF q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    1 ≤ ⌊MM.T.A.mass * Q⌋₊ - L ∧ ChartCoincideAt MM.T Q L ∧
    ∃ (k : ℕ) (c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
      (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      c ∈ MM.T.GammaSet S3.Rsp Q clA L dF k ∧ BandVanish MM.T Q clA L c ∧ PolyKernelField MM.T Y ∧
      IsSectionField MM.T Q clA Y c ∧
      (∀ n ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), ∃ l : Fin 3,
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          ∑ u ∈ MM.T.digitsOfArc Q clA a, c a u * MvPolynomial.C ((zeta Q ^ (n : ℤ)) ^ u) ≠ 0) ∧
      ∀ (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω),
        (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA MM.T Q clA f)) →
        ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
        (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) →
        (∃ n ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), w (ι (TF - cC (zeta Q ^ n))) < 1) →
        ∃ s ∈ Δ, w (ψb (lamHat ED s Y)) * w (ι (TF ^ Q - 1)) = 1 ∧
          ∀ s' ∈ Δ, s' ≠ s → w (ψb (lamHat ED s' Y)) ≤ 1

/-! ## a valuation centred at a point `T = ζ^n` -/

section datum

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω}
  {ψb : Kbar m₁ m₂ m₃ →+* Ω} {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation Ω Γ} {n : ℕ}

/-- `ℂ(p)[X] → Ω`, `X ↦ T` -/
def phiP (ι : FTA m₁ m₂ m₃ →+* Ω) : Polynomial (Fp m₁ m₂ m₃) →+* Ω :=
  ι.comp ((algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)).comp
    (Polynomial.toLaurent : Polynomial (Fp m₁ m₂ m₃) →+* LaurentPolynomial (Fp m₁ m₂ m₃)))

theorem phiP_C (x : Fp m₁ m₂ m₃) : phiP ι (Polynomial.C x) = ι (cF x) := by
  simp [phiP, cF]

theorem phiP_X : phiP ι (Polynomial.X : Polynomial (Fp m₁ m₂ m₃)) = ι TF := by
  simp [phiP, TF]

theorem zeta_pow_self : zeta Q ^ Q = 1 := by
  unfold zeta
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne Q))]
  exact Complex.exp_two_pi_mul_I

theorem zeta_ne : zeta Q ≠ 0 := fun h => by
  have := zeta_pow_self (Q := Q); rw [h, zero_pow (NeZero.ne Q)] at this; exact zero_ne_one this

theorem phiP_sub (z : ℂ) :
    phiP ι (Polynomial.X - Polynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) z)) = ι (TF - cC z) := by
  rw [(phiP ι).map_sub, phiP_X, phiP_C, ι.map_sub]; rfl

theorem TF_sub (z : ℂ) : (TF - cC z : FTA m₁ m₂ m₃) =
    algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) _
      (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) z)) := by
  rw [RingHom.map_sub]; rfl

theorem val_pi (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) :
    w (ι (TF ^ Q - 1)) = w (ι (TF - cC (zeta Q ^ n))) := by
  have h := val_X_pow_sub_one (phiP ι) w (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n))
    (fun x hx => by rw [phiP_C]; exact ht x hx) (by rw [phiP_sub]; exact hn) Q
    (Nat.cast_ne_zero.2 (NeZero.ne Q))
    (by rw [← map_pow, ← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow, map_one])
  have e : phiP ι (Polynomial.X ^ Q - 1) = ι (TF ^ Q - 1) := by
    rw [(phiP ι).map_sub, (phiP ι).map_pow, phiP_X, (phiP ι).map_one, ι.map_sub, ι.map_pow, ι.map_one]
  rw [phiP_sub, e] at h
  exact h

theorem val_T_le (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) : w (ι TF) ≤ 1 := by
  have e : ι TF = ι (TF - cC (zeta Q ^ n)) + ι (cF (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n))) := by
    rw [← ι.map_add]; congr 1; show _ = _ - cC _ + cC _; ring
  rw [e]
  refine (w.map_add _ _).trans (max_le hn.le ?_)
  exact (ht _ ((map_ne_zero _).2 (pow_ne_zero _ zeta_ne))).le

theorem val_const_le (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) (x : Fp m₁ m₂ m₃) :
    w (ι (cF x)) ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, map_zero]; exact zero_le_one
  · exact (ht x hx).le

variable (hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f))
include hc

/-- the value group of `ℂ(z,x)` is generated by `w(T^Q − 1)` -/
theorem val_grp (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) (y : Kzx m₁ m₂ m₃) (hy : y ≠ 0) :
    ∃ m : ℤ, w (ψb (algebraMap _ (Kbar m₁ m₂ m₃) y)) = w (ι (TF ^ Q - 1)) ^ m := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) y
  have e : ψb (algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) a / algebraMap _ _ b)) =
      ι (substA T Q clA a / substA T Q clA b) := by
    rw [map_div₀, map_div₀, map_div₀]
    exact congrArg₂ _ (hc a) (hc b)
  have hne : substA T Q clA a / substA T Q clA b ≠ 0 := fun h0 => by
    rw [h0, map_zero] at e
    exact hy ((map_eq_zero _).1 ((map_eq_zero ψb).1 e))
  obtain ⟨m, hm⟩ := val_laurentFrac ι w (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n))
    ((map_ne_zero _).2 (pow_ne_zero _ zeta_ne)) ht (by rw [← TF_sub]; exact hn) _ hne
  exact ⟨m, by rw [e, hm, val_pi ht hn, TF_sub]⟩

/-- `w ∘ ψb ≤ 1` on `ℂ[z]` -/
theorem val_Rz_le (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) (r : Kbar m₁ m₂ m₃) (hr : r ∈ Rz m₁ m₂ m₃) :
    w (ψb r) ≤ 1 := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    have : zBar m₁ m₂ m₃ = polyBar (X none) := rfl
    rw [this, hc]
    have : substA T Q clA (X none) = TF ^ Q := by simp [substA]
    rw [this, map_pow, map_pow]
    exact pow_le_one₀ zero_le (val_T_le ht hn)
  | algebraMap c =>
    have : algebraMap ℂ (Kbar m₁ m₂ m₃) c = polyBar (C c) := by
      rw [polyBar, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [this, hc]
    have : substA T Q clA (C c) = cF (algebraMap ℂ (Fp m₁ m₂ m₃) c) := by simp [substA, cC]
    rw [this]
    exact val_const_le ht _
  | add x y _ _ hx hy => rw [map_add]; exact (w.map_add _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact mul_le_one hx hy

/-- elements integral over `ℂ[z]` are integral at `w ∘ ψb` -/
theorem val_integral_le (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1)
    (hn : w (ι (TF - cC (zeta Q ^ n))) < 1) {x : Kbar m₁ m₂ m₃} (hx : IsIntegral (Rz m₁ m₂ m₃) x) :
    w (ψb x) ≤ 1 :=
  (Valuation.mem_valuationSubring_iff w _).1
    (mem_valuationSubring_of_isIntegral ψb w.valuationSubring
      (fun r => (Valuation.mem_valuationSubring_iff w _).2 (val_Rz_le hc ht hn _ r.2)) hx)

end datum

/-! ## Galois bookkeeping -/

section galois

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T}

instance (s : Fin ED.n) : FiniteDimensional (Kzx m₁ m₂ m₃) (eigenField ED s) :=
  eigenField_finiteDimensional ED s

theorem Rz_range (r : 𝕂) (hr : r ∈ Rz m₁ m₂ m₃) : ∃ r' : Kzx m₁ m₂ m₃, algebraMap _ 𝕂 r' = r := by
  have h : Rz m₁ m₂ m₃ ≤ (IsScalarTower.toAlgHom ℂ (Kzx m₁ m₂ m₃) 𝕂).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨genPt none, rfl⟩)
  exact h hr

/-- an embedding of an intermediate field is the restriction of an automorphism -/
theorem lift_gal (E : IntermediateField (Kzx m₁ m₂ m₃) 𝕂) (σ : E →ₐ[Kzx m₁ m₂ m₃] 𝕂) :
    ∃ τ : Gal m₁ m₂ m₃, ∀ e : E, σ e = τ e := by
  have : Algebra.IsAlgebraic E 𝕂 := Algebra.IsAlgebraic.tower_top (K := Kzx m₁ m₂ m₃) E
  obtain ⟨τ', hτ'⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := Kzx m₁ m₂ m₃) (L := E) (M := 𝕂) (E := 𝕂) σ
  refine ⟨AlgEquiv.ofBijective τ' (Algebra.IsAlgebraic.algHom_bijective τ'), fun e => ?_⟩
  rw [← hτ']; rfl

/-- an automorphism fixing `λ_s` fixes its field -/
theorem conj_fix {τ : Gal m₁ m₂ m₃} {s : Fin ED.n} (h : Conj ED τ s s) (e : 𝕂)
    (he : e ∈ eigenField ED s) : τ e = e := by
  unfold eigenField at he
  induction he using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨k, hk, rfl⟩ := hx; exact conj_apply_toBar h hk
  | algebraMap x => exact τ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem lamHat_mem (s : Fin ED.n) {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ}
    (hY : PolyKernelField T Y) : lamHat ED s Y ∈ eigenField ED s :=
  IntermediateField.subset_adjoin _ _ ⟨_, hY, rfl⟩

theorem substA_z (Q : ℕ) [NeZero Q] :
    substA T Q clA (X none - 1) = (TF ^ Q - 1 : FTA m₁ m₂ m₃) := by
  rw [RingHom.map_sub, RingHom.map_one]; simp [substA]

/-- the elements of `E_{s₀}` integral over `ℂ[z]` -/
def intSet (ED : EigenData T) (s₀ : Fin ED.n) : Set (eigenField ED s₀) :=
  {a | IsIntegral (Rz m₁ m₂ m₃) (a : 𝕂)}

/-- a valuation centred at a point of `𝒮` at which `λ_{s₀}(Y)` is the polar conjugate is good -/
theorem goodVal {Δ : Finset (Fin ED.n)} (hcl : GalClosed ED Δ) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ)
    (hd : ED.d s₀ ≠ 0) {Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hY : PolyKernelField T Y)
    {Q : ℕ} [NeZero Q] {Ω : Type} [Field Ω] {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kbar m₁ m₂ m₃ →+* Ω}
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation Ω Γ} {n : ℕ}
    (hc : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f))
    (ht : ∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) (hn : w (ι (TF - cC (zeta Q ^ n))) < 1)
    (hpole : w (ψb (lamHat ED s₀ Y)) * w (ι (TF ^ Q - 1)) = 1)
    (hoth : ∀ s' ∈ Δ, s' ≠ s₀ → w (ψb (lamHat ED s' Y)) ≤ 1) :
    GoodVal (w.comap ψb) (eigenField ED s₀).val ⟨lamHat ED s₀ Y, lamHat_mem s₀ hY⟩
      (genPt none - 1 : Kzx m₁ m₂ m₃) (intSet ED s₀) := by
  have eπ : ψb (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (genPt none - 1)) = ι (TF ^ Q - 1) := by
    have : algebraMap (Kzx m₁ m₂ m₃) 𝕂 (genPt none - 1) = polyBar (X none - 1) := by
      simp only [polyBar, genPt, map_sub, map_one]
    rw [this, hc, substA_z]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show w (ψb _) < 1
    rw [eπ, val_pi ht hn]; exact hn
  · show w (ψb (lamHat ED s₀ Y)) * w (ψb _) = 1
    rw [eπ]; exact hpole
  · intro σ hσ
    obtain ⟨τ, hτ⟩ := lift_gal _ σ
    obtain ⟨z, hz, hz0⟩ := exists_joint_vec ED s₀ hd
    obtain ⟨t, ht'⟩ := exists_conj τ s₀ hz hz0
    have htΔ := hcl τ s₀ t hs₀ ht'
    by_cases hts : t = s₀
    · subst hts
      exact absurd (AlgHom.ext fun e' => by rw [hτ]; exact conj_fix ht' _ e'.2) hσ
    · show w (ψb (σ _)) ≤ 1
      rw [hτ]
      have e : τ (lamHat ED s₀ Y) = lamHat ED t Y := conj_apply_toBar ht' hY
      show w (ψb (τ (lamHat ED s₀ Y))) ≤ 1
      rw [e]; exact hoth t htΔ hts
  · intro y hy
    obtain ⟨m, hm⟩ := val_grp hc ht hn y hy
    refine ⟨m, ?_⟩
    show w (ψb _) = w (ψb _) ^ m
    rw [eπ]; exact hm
  · intro a ha σ
    obtain ⟨τ, hτ⟩ := lift_gal _ σ
    show w (ψb (σ a)) ≤ 1
    rw [hτ]
    refine val_integral_le hc ht hn ?_
    have ha' : IsIntegral (Rz m₁ m₂ m₃) (a : 𝕂) := ha
    refine ha'.map_of_comp_eq (RingHom.id _) (τ : 𝕂 →+* 𝕂) ?_
    ext r
    obtain ⟨r', hr'⟩ := Rz_range (r : 𝕂) r.2
    show algebraMap (Rz m₁ m₂ m₃) 𝕂 r = τ (algebraMap (Rz m₁ m₂ m₃) 𝕂 r)
    have : algebraMap (Rz m₁ m₂ m₃) 𝕂 r = algebraMap _ 𝕂 r' := hr'.symm
    rw [this]; exact (τ.commutes r').symm

end galois

/-! ## the valuation of `𝕃` from that of `ℂ(z,x)` -/

section value

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {s₀ : Fin ED.n}

/-- an element of `𝕃` is a quotient of an element integral over `ℂ[z]` by an element of `ℂ(z,x)` -/
theorem exists_int_mul {x : 𝕂} (hx : x ∈ LField ED s₀) (hx0 : x ≠ 0) :
    ∃ (a : eigenField ED s₀) (c : Kzx m₁ m₂ m₃), a ∈ intSet ED s₀ ∧ a ≠ 0 ∧ c ≠ 0 ∧
      (a : 𝕂) = algebraMap _ 𝕂 c * x := by
  obtain ⟨y, hy0, hint⟩ := (mem_LField.1 hx).2.exists_integral_multiple
  obtain ⟨c, hc⟩ := Rz_range (y : 𝕂) y.2
  have hyx : y • x = algebraMap _ 𝕂 c * x := by rw [hc]; rfl
  have hc0 : c ≠ 0 := fun h => hy0 (Subtype.ext (by rw [← hc, h, map_zero]; rfl))
  refine ⟨⟨algebraMap _ 𝕂 c * x, mul_mem (IntermediateField.algebraMap_mem _ _) (mem_LField.1 hx).1⟩,
    c, ?_, ?_, hc0, rfl⟩
  · show IsIntegral (Rz m₁ m₂ m₃) (algebraMap _ 𝕂 c * x)
    rw [← hyx]; exact hint
  · intro h
    have := congrArg Subtype.val h
    exact mul_ne_zero ((map_ne_zero _).2 hc0) hx0 this

theorem good_value {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u : Valuation (Kbar m₁ m₂ m₃) Γ}
    {f : eigenField ED s₀} {p₀ : Kzx m₁ m₂ m₃}
    (hg : GoodVal u (eigenField ED s₀).val f p₀ (intSet ED s₀)) {x : 𝕂}
    (hx : x ∈ LField ED s₀) (hx0 : x ≠ 0) : ∃ m : ℤ, u x = u (algebraMap _ 𝕂 p₀) ^ m := by
  obtain ⟨a, c, ha, ha0, hc0, e⟩ := exists_int_mul hx hx0
  obtain ⟨m, hm⟩ := hg.value ha ha0
  obtain ⟨m', hm'⟩ := hg.grp c hc0
  have h1 : u (a : 𝕂) = u (algebraMap _ 𝕂 c) * u x := by rw [e, map_mul]
  have hm2 : u (a : 𝕂) = u (algebraMap _ 𝕂 p₀) ^ m := hm
  refine ⟨m - m', ?_⟩
  rw [zpow_sub₀ hg.pi_ne, ← hm2, ← hm', h1, mul_div_assoc, mul_comm, div_mul_cancel₀]
  exact (map_ne_zero u).2 ((map_ne_zero _).2 hc0)

theorem good_compare {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {u : Valuation (Kbar m₁ m₂ m₃) Γ}
    {f : eigenField ED s₀} {p₀ : Kzx m₁ m₂ m₃}
    {Γ' : Type} [LinearOrderedCommGroupWithZero Γ'] {u' : Valuation 𝕂 Γ'}
    (hg : GoodVal u (eigenField ED s₀).val f p₀ (intSet ED s₀))
    (hg' : GoodVal u' (eigenField ED s₀).val f p₀ (intSet ED s₀))
    (hK : ∀ y : Kzx m₁ m₂ m₃, u (algebraMap _ 𝕂 y) ≤ 1 ↔ u' (algebraMap _ 𝕂 y) ≤ 1)
    {x : 𝕂} (hx : x ∈ LField ED s₀) : u x ≤ 1 ↔ u' x ≤ 1 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨a, c, ha, ha0, hc0, e⟩ := exists_int_mul hx hx0
  have hcK : algebraMap (Kzx m₁ m₂ m₃) 𝕂 c ≠ 0 := (map_ne_zero _).2 hc0
  have key : ∀ {Γ'' : Type} [LinearOrderedCommGroupWithZero Γ''] (v : Valuation 𝕂 Γ''),
      v x ≤ 1 ↔ v (a : 𝕂) ≤ v (algebraMap _ 𝕂 c) := fun v => by
    rw [e, map_mul]
    exact (mul_le_iff_le_one_right (pos_iff_ne_zero.2 ((map_ne_zero v).2 hcK))).symm
  rw [key u, key u']
  exact hg.compare hg' hK ha ha0 hc0

end value

/-! ## one valuation centred at `T = ζ^n` -/

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_datum (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (hinj : Function.Injective (substA T Q clA)) (n : ℕ) :
    ∃ (Ω : Type) (_ : Field Ω) (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω)
      (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (w : Valuation Ω Γ),
      (∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψb (polyBar f) = ι (substA T Q clA f)) ∧
      (∀ x : Fp m₁ m₂ m₃, x ≠ 0 → w (ι (cF x)) = 1) ∧ w (ι (TF - cC (zeta Q ^ n))) < 1 := by
  let Ω := AlgebraicClosure (FTA m₁ m₂ m₃)
  let ι : FTA m₁ m₂ m₃ →+* Ω := algebraMap _ _
  let φK : Kzx m₁ m₂ m₃ →+* FTA m₁ m₂ m₃ := IsFractionRing.lift hinj
  letI : Algebra (Kzx m₁ m₂ m₃) Ω := (ι.comp φK).toAlgebra
  let ψa : Kbar m₁ m₂ m₃ →ₐ[Kzx m₁ m₂ m₃] Ω := IsAlgClosed.lift
  have hφ : Function.Injective (phiP ι) :=
    ι.injective.comp ((IsFractionRing.injective (LaurentPolynomial (Fp m₁ m₂ m₃)) (FTA m₁ m₂ m₃)).comp
      Polynomial.toLaurent_injective)
  obtain ⟨B, hB1, hB2⟩ := exists_valuationSubring_at (phiP ι) hφ
    (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ n))
  refine ⟨Ω, inferInstance, ι, ψa.toRingHom, B.ValueGroup, inferInstance, B.valuation, fun f => ?_,
    fun x hx => ?_, ?_⟩
  · show ψa (algebraMap (Kzx m₁ m₂ m₃) _ (algebraMap _ _ f)) = _
    rw [ψa.commutes]
    show ι (φK (algebraMap _ _ f)) = _
    rw [IsFractionRing.lift_algebraMap]
  · rw [← phiP_C]; exact hB1 x hx
  · rw [← phiP_sub]; exact hB2

/-! ## the theorem -/

/-- **Block P: the pole at the points of `𝒮`**, from the polar pair in valuation form and the nondegenerate grid -/
theorem poleAtS_of (hG : GridNondeg) (hP : PolarPairVal) : PoleAtS := by
  intro m₁ m₂ m₃ MM S3 ED Δ hΔ s₀ hs₀ _
  obtain ⟨L, dF, q₁, Q₁, hq₁, hP'⟩ := hP MM S3 ED Δ hΔ
  obtain ⟨q₂, Q₂, hq₂, hG'⟩ := hG MM
  obtain ⟨dF', L', q₃, Q₃, η, hη, hq₃, horb, hd1, hact⟩ := hΔ
  have hcl : GalClosed ED Δ := by
    have hQpos : 0 < q₃ * (Q₃ + 1) := Nat.mul_pos hq₃ (Nat.succ_pos _)
    have : NeZero (q₃ * (Q₃ + 1)) := ⟨hQpos.ne'⟩
    obtain ⟨k, -, h⟩ := hact (q₃ * (Q₃ + 1))
      (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hq₃)) ⟨hQpos, dvd_mul_right _ _⟩
    exact galClosed_active h.2.2.1 h.2.2.2.1
  have hdall : ∀ s ∈ Δ, ED.d s ≠ 0 := fun s hs => by rw [hd1 s hs]; exact one_ne_zero
  have hd : ED.d s₀ ≠ 0 := hdall s₀ hs₀
  refine ⟨L, dF, q₁ * q₂, max Q₁ Q₂, Nat.mul_pos hq₁ hq₂, fun Q _ hQ hadm => ?_⟩
  have hadm1 : Admissible q₁ Q := ⟨hadm.1, (dvd_mul_right _ _).trans hadm.2⟩
  have hadm2 : Admissible q₂ Q := ⟨hadm.1, (dvd_mul_left _ _).trans hadm.2⟩
  obtain ⟨hS, hCC, k, c, Y, hc1, hc2, hY, hc4, -, hb⟩ := hP' Q (le_of_max_le_left hQ) hadm1
  obtain ⟨-, hinj⟩ := hG' Q (le_of_max_le_right hQ) hadm2
  have h1S : 1 ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L) := Finset.mem_Icc.2 ⟨le_rfl, hS⟩
  obtain ⟨Ω₀, _, ι₀, ψ₀, Γ₀, _, w₀, hc₀, ht₀, hn₀⟩ := exists_datum MM.T Q hinj 1
  obtain ⟨s, hsΔ, hpole, hoth⟩ := hb Ω₀ ι₀ ψ₀ hc₀ Γ₀ w₀ ht₀ ⟨1, h1S, hn₀⟩
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ hsΔ
  -- compose with `σ`: now `s₀` is the polar index
  let ψ₁ : Kbar m₁ m₂ m₃ →+* Ω₀ := ψ₀.comp (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃)
  have hc₁ : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, ψ₁ (polyBar f) = ι₀ (substA MM.T Q clA f) := fun f => by
    rw [← hc₀]
    show ψ₀ (σ (algebraMap (Kzx m₁ m₂ m₃) _ (algebraMap _ _ f))) = _
    rw [σ.commutes]; rfl
  have hlam : ∀ t t', Conj ED σ t t' → ψ₁ (lamHat ED t Y) = ψ₀ (lamHat ED t' Y) := fun t t' h =>
    congrArg ψ₀ (conj_apply_toBar h hY)
  have hpole₁ : w₀ (ψ₁ (lamHat ED s₀ Y)) * w₀ (ι₀ (TF ^ Q - 1)) = 1 := by rw [hlam _ _ hσ]; exact hpole
  have hoth₁ : ∀ s' ∈ Δ, s' ≠ s₀ → w₀ (ψ₁ (lamHat ED s' Y)) ≤ 1 := fun s' hs' hne => by
    obtain ⟨z, hz, hz0⟩ := exists_joint_vec ED s' (hdall s' hs')
    obtain ⟨t', ht'⟩ := exists_conj σ s' hz hz0
    rw [hlam _ _ ht']
    exact hoth t' (hcl σ s' t' hs' ht') fun h => hne (Conj.inj (h ▸ ht') hσ)
  have hg₀ := goodVal hcl hs₀ hd hY hc₁ ht₀ hn₀ hpole₁ hoth₁
  -- the place
  let uL : Valuation (LField ED s₀) Γ₀ := (w₀.comap ψ₁).comap (algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃))
  have hπe : algebraMap (LField ED s₀) (Kbar m₁ m₂ m₃) (zL ED s₀ - 1) =
      algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt none - 1) := by
    rw [map_sub, map_sub, map_one, map_one]; rfl
  have huπ : uL (zL ED s₀ - 1) = (w₀.comap ψ₁) (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt none - 1)) :=
    congrArg (w₀.comap ψ₁) hπe
  have hπlt : uL (zL ED s₀ - 1) < 1 := huπ ▸ hg₀.pi_lt
  have hπne : uL (zL ED s₀ - 1) ≠ 0 := huπ ▸ hg₀.pi_ne
  have hπ0 : zL ED s₀ - 1 ≠ 0 := fun h => hπne (by rw [h, map_zero])
  obtain ⟨v, hvs, hvO, hvπ⟩ := exists_int_valuation uL (zL ED s₀ - 1) hπ0 hπlt fun x hx0 => by
    obtain ⟨m, hm⟩ := good_value hg₀ x.2 (fun h => hx0 (Subtype.ext h))
    exact ⟨m, by rw [huπ]; exact hm⟩
  let Ps : CirclePlan.Curve.Place (LField ED s₀) := ⟨uL.valuationSubring, fun c =>
      (Valuation.mem_valuationSubring_iff _ _).2
        (val_Rz_le hc₁ ht₀ hn₀ _ (Subalgebra.algebraMap_mem (Rz m₁ m₂ m₃) c)),
    fun h => by
      have : (zL ED s₀ - 1)⁻¹ ∈ uL.valuationSubring := h ▸ ValuationSubring.mem_top _
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 hπne)] at this
      exact absurd hπlt (not_lt.2 this)⟩
  have hord : Ps.ord (zL ED s₀ - 1) = 1 := by
    rw [CirclePlan.Curve.Place.ord_eq Ps hvs hvO, hvπ, WithZero.log_exp]; norm_num
  have hpol : 1 < w₀ (ψ₁ (lamHat ED s₀ Y)) := by
    have h1 : w₀ (ι₀ (TF ^ Q - 1)) < 1 := by rw [val_pi ht₀ hn₀]; exact hn₀
    by_contra hcon
    have := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (not_lt.1 hcon) h1 zero_le zero_lt_one
    rw [hpole₁, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨Ps, hord, k, c, Y, hc1, hc2, hY, hc4, ?_, ?_⟩
  · intro Ω _ ι ψb hc Γ _ w ht hnex hxex
    obtain ⟨n, hnS, hn⟩ := hnex
    obtain ⟨x, hxP, hx1⟩ := hxex
    by_contra hcon
    obtain ⟨s', hs'Δ, hpole', hoth'⟩ := hb Ω ι ψb hc Γ w ht ⟨n, hnS, hn⟩
    have hs' : s' = s₀ := by
      by_contra hne
      exact hcon (hoth' s₀ hs₀ (Ne.symm hne))
    rw [hs'] at hpole' hoth'
    have hg := goodVal hcl hs₀ hd hY hc ht hn hpole' hoth'
    have hK : ∀ y : Kzx m₁ m₂ m₃, (w₀.comap ψ₁) (algebraMap _ (Kbar m₁ m₂ m₃) y) ≤ 1 ↔
        (w.comap ψb) (algebraMap _ (Kbar m₁ m₂ m₃) y) ≤ 1 := fun y =>
      hCC Ω₀ ι₀ ψ₁ hc₁ Γ₀ w₀ ht₀ ⟨1, h1S, hn₀⟩ Ω ι ψb hc Γ w ht ⟨n, hnS, hn⟩ y
    have hx2 : (w.comap ψb) (x : Kbar m₁ m₂ m₃) ≤ 1 :=
      (good_compare hg₀ hg hK x.2).1 ((Valuation.mem_valuationSubring_iff _ _).1 hxP)
    exact absurd hx1 (not_lt.2 hx2)
  · exact ⟨Ω₀, inferInstance, ι₀, ψ₁, Γ₀, inferInstance, w₀, hc₁, ht₀,
      fun x hx => (Valuation.mem_valuationSubring_iff _ _).1 hx, hpol⟩

end Sep

end S45

end Circle
