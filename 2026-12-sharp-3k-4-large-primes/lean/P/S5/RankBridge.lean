import P.S5.B58Parts
import P.S5.PsiWinA
import P.S5.PsiEven
import P.S5.PsiNonzero

/-!
# S5/RankBridge — B5.8(ii): the rank of `ω(T^Q, X(T))` over `ℂ(T)` is `2r` once it is `2r` at a point

graphroots.md l.131–134 ("`ω(T^Q,X(T))` has full generic rank `2r` as a rational matrix, by using a
fixed ordinary `T`"). Lower bound: a nonzero principal minor at the point stays nonzero over `ℂ(T)`
(through `T^{Q Kmax} ω`, polynomial entries). Upper bound: a nonzero minor over `ℂ(T)` of size `> 2r`
would give one of the generic `ω` (through `omegaPoly`), whose rank is `2r` by definition.
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

theorem le_rank_of_minor {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) {k : ℕ} (e : Fin k → n) (h : (A.submatrix e e).det ≠ 0) : k ≤ A.rank := by
  have h1 := rank_submatrix_le A e e
  have h2 : (A.submatrix e e).rank = k := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)),
      Fintype.card_fin]
  omega

/-- `T^{Q Kmax} ω(T^Q, X(T))` with polynomial entries -/
def omegaT (T : Trio m₁ m₂ m₃) (Q : ℕ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ[X] :=
  (omegaPoly T).map (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ Q) Xf))

/-- `ω(T^Q, X(T))` over `ℂ(T)` -/
abbrev omegaRat (T : Trio m₁ m₂ m₃) (Q : ℕ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RatFunc ℂ) :=
  contract (T.tauZ ((RatFunc.X : RatFunc ℂ) ^ Q)) (fun a => algebraMap ℂ[X] (RatFunc ℂ) (Xf a))

theorem omegaT_map (T : Trio m₁ m₂ m₃) (Q : ℕ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) :
    (omegaT T Q Xf).map (algebraMap ℂ[X] (RatFunc ℂ)) =
      (((RatFunc.X : RatFunc ℂ) ^ Q) ^ (kMax T).toNat) • omegaRat T Q Xf := by
  ext v w
  rw [map_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [omegaT, omegaPoly, map_apply, contract, map_sum, map_mul, Finset.mul_sum,
    MvPolynomial.aeval_X, Option.elim_some]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hτ : algebraMap ℂ[X] (RatFunc ℂ) (MvPolynomial.aeval (R := ℂ)
      (fun o => Option.elim o (X ^ Q) Xf) (tauPoly T u v w)) =
      ((RatFunc.X : RatFunc ℂ) ^ Q) ^ (kMax T).toNat * T.tauZ ((RatFunc.X : RatFunc ℂ) ^ Q) u v w := by
    have hm : algebraMap ℂ[X] (RatFunc ℂ) (MvPolynomial.aeval (R := ℂ)
        (fun o => Option.elim o (X ^ Q) Xf)
        (altExtendR (fun i j k => (MvPolynomial.X none : SZ m₁ m₂ m₃) ^ (kMax T - T.K i j k).toNat)
          u v w)) = altExtend (fun i j k => ((RatFunc.X : RatFunc ℂ) ^ Q) ^
            (kMax T - T.K i j k).toNat) u v w := by
      have h := map_altExtendR ((algebraMap ℂ[X] (RatFunc ℂ)).comp
        (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ Q) Xf)).toRingHom)
        (fun i j k => (MvPolynomial.X none : SZ m₁ m₂ m₃) ^ (kMax T - T.K i j k).toNat) u v w
      refine h.trans ?_
      congr 1
      funext i j k
      simp [RatFunc.algebraMap_X]
    rw [tauPoly, hm, Trio.tauZ, mul_altExtend]
    congr 1
    funext i j k
    have hz : ((RatFunc.X : RatFunc ℂ) ^ Q) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    have h0 : 0 ≤ kMax T - T.K i j k := sub_nonneg.mpr (K_le_kMax T i j k)
    have e1 : ((RatFunc.X : RatFunc ℂ) ^ Q) ^ (kMax T - T.K i j k).toNat =
        ((RatFunc.X : RatFunc ℂ) ^ Q) ^ ((kMax T - T.K i j k).toNat : ℤ) := (zpow_natCast _ _).symm
    have e2 : ((RatFunc.X : RatFunc ℂ) ^ Q) ^ (kMax T).toNat =
        ((RatFunc.X : RatFunc ℂ) ^ Q) ^ ((kMax T).toNat : ℤ) := (zpow_natCast _ _).symm
    rw [e1, e2, ← zpow_add₀ hz, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (kMax_nonneg T)]
    ring_nf
  rw [hτ]
  ring

theorem omegaT_eval (T : Trio m₁ m₂ m₃) (Q : ℕ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) (r : ℂ) (hr : r ≠ 0) :
    (omegaT T Q Xf).map (Polynomial.evalRingHom r) =
      ((r ^ Q) ^ (kMax T).toNat) • omegaAt T (r ^ Q) (evalFamily Xf r) := by
  ext v w
  rw [map_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [omegaT, omegaPoly, map_apply, omegaAt, contract, map_sum, map_mul, Finset.mul_sum,
    MvPolynomial.aeval_X, Option.elim_some, coe_evalRingHom, evalFamily]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hτ : (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ Q) Xf) (tauPoly T u v w)).eval r =
      (r ^ Q) ^ (kMax T).toNat * T.tauZ (r ^ Q) u v w := by
    have hm : (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ Q) Xf)
        (altExtendR (fun i j k => (MvPolynomial.X none : SZ m₁ m₂ m₃) ^ (kMax T - T.K i j k).toNat)
          u v w)).eval r = altExtend (fun i j k => (r ^ Q) ^ (kMax T - T.K i j k).toNat) u v w := by
      have h := map_altExtendR ((Polynomial.evalRingHom r).comp
        (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ Q) Xf)).toRingHom)
        (fun i j k => (MvPolynomial.X none : SZ m₁ m₂ m₃) ^ (kMax T - T.K i j k).toNat) u v w
      refine h.trans ?_
      congr 1
      funext i j k
      simp
    rw [tauPoly, hm, Trio.tauZ, mul_altExtend]
    congr 1
    funext i j k
    have hz : r ^ Q ≠ 0 := pow_ne_zero _ hr
    have h0 : 0 ≤ kMax T - T.K i j k := sub_nonneg.mpr (K_le_kMax T i j k)
    have e1 : (r ^ Q) ^ (kMax T - T.K i j k).toNat = (r ^ Q) ^ ((kMax T - T.K i j k).toNat : ℤ) :=
      (zpow_natCast _ _).symm
    have e2 : (r ^ Q) ^ (kMax T).toNat = (r ^ Q) ^ ((kMax T).toNat : ℤ) := (zpow_natCast _ _).symm
    rw [e1, e2, ← zpow_add₀ hz, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (kMax_nonneg T)]
    ring_nf
  rw [hτ]
  ring

theorem det_sub_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : Type*}
    (A : Matrix n n R) {k : ℕ} (e : Fin k → n) :
    ((A.map φ).submatrix e e).det = φ ((A.submatrix e e).det) := by
  rw [Matrix.submatrix_map, RingHom.map_det]; rfl

theorem det_sub_smul {K : Type*} [Field K] {n : Type*} (c : K) (A : Matrix n n K) {k : ℕ}
    (e : Fin k → n) : ((c • A).submatrix e e).det = c ^ k * (A.submatrix e e).det := by
  have h : (c • A).submatrix e e = c • (A.submatrix e e) := by ext; simp
  rw [h, det_smul, Fintype.card_fin]

/-- **B5.8(ii) from a point**: if `ω(r^Q, X(r))` has rank `2r` at some `r ≠ 0`, then `ω(T^Q, X(T))`
has rank `2r` over `ℂ(T)` -/
theorem rank_omegaRat (T : Trio m₁ m₂ m₃) (Q : ℕ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) (r : ℂ) (hr : r ≠ 0)
    (hrank : (omegaAt T (r ^ Q) (evalFamily Xf r)).rank = twoR T) :
    (omegaRat T Q Xf).rank = twoR T := by
  classical
  have hc : ((RatFunc.X : RatFunc ℂ) ^ Q) ^ (kMax T).toNat ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ RatFunc.X_ne_zero)
  have hinjR : Function.Injective (algebraMap ℂ[X] (RatFunc ℂ)) :=
    IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    have hs := (contract_altExtend_alt (fun i j k => ((RatFunc.X : RatFunc ℂ) ^ Q) ^ (-(T.K i j k)))
      (fun a => algebraMap ℂ[X] (RatFunc ℂ) (Xf a))).2
    obtain ⟨e, -, he⟩ := exists_principal_minor_ne_zero (omegaRat T Q Xf) (fun v w => hs v w)
    have h1 : ((omegaT T Q Xf).submatrix e e).det ≠ 0 := by
      intro h0
      have := det_sub_map (algebraMap ℂ[X] (RatFunc ℂ)) (omegaT T Q Xf) e
      rw [omegaT_map, det_sub_smul, h0, map_zero] at this
      exact he ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hc))
    have h2 : ((omegaPoly T).submatrix e e).det ≠ 0 := by
      intro h0
      apply h1
      have := det_sub_map (MvPolynomial.aeval (R := ℂ) (fun o => Option.elim o (X ^ Q) Xf)).toRingHom
        (omegaPoly T) e
      rw [h0, map_zero] at this
      exact this
    have h3 : ((omegaGen T).submatrix e e).det ≠ 0 := by
      intro h0
      apply h2
      have := det_sub_map (algebraMap (SZ m₁ m₂ m₃) (Kzx m₁ m₂ m₃)) (omegaPoly T) e
      rw [omegaPoly_map, det_sub_smul, h0, mul_zero] at this
      exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp this.symm
    have h4 := le_rank_of_minor (omegaGen T) e h3
    have h5 : (omegaGen T).rank = twoR T := rfl
    omega
  · have hs := (contract_altExtend_alt (fun i j k => (r ^ Q) ^ (-(T.K i j k)))
      (evalFamily Xf r)).2
    obtain ⟨e, -, he⟩ := exists_principal_minor_ne_zero (omegaAt T (r ^ Q) (evalFamily Xf r))
      (fun v w => hs v w)
    have hev : ((omegaT T Q Xf).submatrix e e).det ≠ 0 := by
      intro h0
      have := det_sub_map (Polynomial.evalRingHom r) (omegaT T Q Xf) e
      rw [omegaT_eval T Q Xf r hr, det_sub_smul, h0, map_zero] at this
      exact he ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (pow_ne_zero _
        (pow_ne_zero _ hr))))
    have hM : ((omegaRat T Q Xf).submatrix e e).det ≠ 0 := by
      intro h0
      have := det_sub_map (algebraMap ℂ[X] (RatFunc ℂ)) (omegaT T Q Xf) e
      rw [omegaT_map, det_sub_smul, h0, mul_zero] at this
      exact hev (hinjR (by rw [← this, map_zero]))
    have := le_rank_of_minor _ e hM
    omega

/-- **B5.8 from its core**: a `RankPoint` with `M > 0` is a `GoodPoint` (with
tangency B3.9(b)) -/
theorem goodPoint_of_rankPoint' (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (htang : TangencyB39 MM S3) (i : Fin 3) (Q m : ℕ) (ξs : Fin m → ℂ)
    (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ) (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (hp : RankPoint MM S3 i Q m ξs ξ0 ε t ξ) (hM : 0 < trimCount MM Q i) :
    GoodPoint MM S3 i Q m ξs ξ0 ε t ξ := by
  classical
  refine goodPoint_of_rankPoint MM S3 htang i Q m ξs ξ0 ε t ξ hp ?_
  have hp' := hp
  obtain ⟨-, -, -, -, -, -, -, -, hc, -, hiv⟩ := hp'
  set P := rootPoly Q (S3.f i) (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ)
  have hlt : (Finset.univ.image t).card < (nzRoots P).card := by
    have h1 : (Finset.univ.image t).card ≤ m := by
      calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have : (m : ℤ) < (nzRoots P).card := by
      have := hc; omega
    omega
  obtain ⟨r, hr, hrt⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hrs : ∀ s, r ≠ t s := fun s h => hrt (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, h.symm⟩)
  have hr0 : r ≠ 0 := (Finset.mem_filter.mp hr).2
  exact rank_omegaRat MM.T Q _ r hr0 (hiv r hr hrs)

/-- **the core of B5.8**: a `RankPoint` near the initial solution of B5.7 -/
def TangencyCore (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∀ (i : Fin 3) (D' : ℝ), DWindow MM S3 i D' →
    ∃ Q₀ : ℕ, ∀ Q, Q.Prime → Q₀ ≤ Q → ∀ ξs : Fin ⌊Q * D'⌋₊ → ℂ, Function.Injective ξs →
      (∀ s, ξs s ^ Q = 1) → ∀ ξ0 ε, MarkedNbhd MM S3 Q _ ξs ξ0 ε →
        ∀ ε', 0 < ε' → ε' ≤ ε → ∃ t ξ, RankPoint MM S3 i Q _ ξs ξ0 ε' t ξ

/-- `M > 0` for large `Q` -/
theorem trimCount_pos (MM : MatchedMinimum m₁ m₂ m₃) (hpos : ∀ a, 0 ≤ MM.T.startOf a)
    (i : Fin 3) (hne : ∃ a : Idx m₁ m₂ m₃, listOf a = i) :
    ∃ Q₀ : ℕ, ∀ Q, Q₀ ≤ Q → 0 < trimCount MM Q i := by
  classical
  refine ⟨⌈∑ v, 3 / (MM.T.endOf v - MM.T.startOf v)⌉₊, fun Q hQ => ?_⟩
  have hQ3 : ∀ v, 3 ≤ (Q : ℝ) * (MM.T.endOf v - MM.T.startOf v) := by
    intro v
    have hev := sub_pos.mpr (startOf_lt_endOf MM.T v)
    have h1 : 3 / (MM.T.endOf v - MM.T.startOf v) ≤ ∑ v, 3 / (MM.T.endOf v - MM.T.startOf v) :=
      Finset.single_le_sum (f := fun v => 3 / (MM.T.endOf v - MM.T.startOf v))
        (fun v _ => div_nonneg (by norm_num) (sub_pos.mpr (startOf_lt_endOf MM.T v)).le)
        (Finset.mem_univ v)
    have h2 := Nat.le_ceil (∑ v, 3 / (MM.T.endOf v - MM.T.startOf v))
    have h3 : (⌈∑ v, 3 / (MM.T.endOf v - MM.T.startOf v)⌉₊ : ℝ) ≤ Q := by exact_mod_cast hQ
    rw [← div_le_iff₀ hev]
    linarith
  have hgap : ∀ v, 1 ≤ hiW MM.T Q v - loW MM.T Q v := by
    intro v
    have h1 := Int.ceil_lt_add_one ((Q : ℝ) * MM.T.startOf v)
    have h2 := Int.sub_one_lt_floor ((Q : ℝ) * MM.T.endOf v)
    have h3 := hQ3 v
    have : ((loW MM.T Q v : ℤ) : ℝ) + 1 ≤ (hiW MM.T Q v : ℝ) := by
      simp only [loW, hiW]; nlinarith
    have : (loW MM.T Q v : ℤ) + 1 ≤ hiW MM.T Q v := by exact_mod_cast this
    omega
  obtain ⟨a, ha⟩ := hne
  unfold trimCount
  calc (0 : ℤ) < hiW MM.T Q a - loW MM.T Q a := by have := hgap a; omega
    _ ≤ _ := Finset.single_le_sum (f := fun v => hiW MM.T Q v - loW MM.T Q v)
        (fun v _ => by have := hgap v; omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)

/-- **B5.8 (corrected) from its core** -/
theorem tangencyHyp_of_core (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a) (htang : TangencyB39 MM S3) (hcore : TangencyCore MM S3) :
    TangencyHyp MM S3 := by
  intro i D' hD
  obtain ⟨hc₁, hc₂, hc₃⟩ := MM.counts
  have hne : ∃ a : Idx m₁ m₂ m₃, listOf a = i := by
    fin_cases i
    · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
  obtain ⟨Q₁, hQ₁⟩ := hcore i D' hD
  obtain ⟨Q₂, hQ₂⟩ := trimCount_pos MM hpos i hne
  refine ⟨Q₁ + Q₂, fun Q hQp hQ ξs hinj hroot ξ0 ε hnb ε' hε' hε'le => ?_⟩
  obtain ⟨t, ξ, hp⟩ := hQ₁ Q hQp (by omega) ξs hinj hroot ξ0 ε hnb ε' hε' hε'le
  exact ⟨t, ξ, goodPoint_of_rankPoint' MM S3 htang i Q _ ξs ξ0 ε' t ξ hp (hQ₂ Q (by omega))⟩

end Circle.S5c
