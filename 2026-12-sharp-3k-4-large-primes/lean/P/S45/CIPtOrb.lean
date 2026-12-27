import P.S3.GraphPtOrbit
import P.S45.Iso3PtGen

/-!
# S45/CIPtOrb — at a point, every system of values of the orbit is a permutation of every other

For `PlanePtTrio` (the trio form of (A4), `CIActPt`), at a point `p` with no genericity polynomial: two systems of
values `Lam`, `Lam'` of the eigenform coefficients at `p` (`S3.G16.BranchVal`) agree on the orbit of `sℓ` up to a
permutation of the orbit, on every polynomial kernel field `W`, as soon as `det (z^D ω)_{JJ}(p) ≠ 0`
(`orbit_match`). Only `d ≥ 1` on the orbit is used.

Route (`w2-a6.tex` l.921–923: Galois permutes the eigenforms and their multiplicities):
* `perm_at1`, `perm_global1`, `orbitPoly1`: copies of `S3.O15.perm_at`, `perm_global`, `S3.GPt.orbitPoly_exists`
  with `1 ≤ d` on the orbit only;
* `charR`: `det (L(W) − X ω)_{JJ}` over `R = ℂ[z, x]`; its image is `det ω_{JJ} · ∏_s (X − λ_s(W))^{2 d_s}`
  (`charR_map`, from `EigenData.factor` as in `Iso3.det_rel`), so `det ω_{JJ} · λ_u(W)` is integral over `R`
  (`integral_scaled`);
* `orbitR`: `∏_{u ∈ orbit} (X − det ω_{JJ} · λ_u(W))` has coefficients in `R` (Galois-fixed, integral, `R`
  integrally closed);
* `orbit_value`: its value at `c` is, at every system of values, `∏_u (c − det ω_{JJ}(p) Λ_u(W))`, a polynomial in
  `(p, c)` alone; `orbit_match`.
-/

open Circle Polynomial

noncomputable section

namespace Circle

namespace S45

namespace PtOrb

open S3.O15 S3.G16 Iso3

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-! ## Galois permutes the orbit (with `d ≥ 1` on the orbit only) -/

/-- `S3.O15.perm_at` with `1 ≤ d s` at `s` only -/
theorem perm_at1 {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    {h : Idx m₁ m₂ m₃ → K} (hh : h ∈ Hgen T)
    (hsep : ∀ s t, s ≠ t → ED.lam s (toBar h) ≠ ED.lam t (toBar h)) (σ : Kb ≃ₐ[K] Kb) (s : Fin ED.n)
    (hds : 1 ≤ ED.d s) :
    ∃ t, σ (ED.lam s (toBar h)) = ED.lam t (toBar h) ∧ ED.d t = ED.d s := by
  classical
  set a : Fin ED.n → Kb := fun t => ED.lam t (toBar h) with ha
  have hai : Function.Injective a := fun s t hst => by
    by_contra hne; exact hsep s t hne hst
  have hσa : Function.Injective (fun t => σ (a t)) := σ.injective.comp hai
  have hP := charP_map ED J hJ hdet hh σ
  have hroot : (charP ED h).eval (σ (a s)) = 0 := by
    rw [← hP, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    have : 2 * ED.d s ≠ 0 := by omega
    simp [a, zero_pow this]
  rw [charP, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨t, -, ht⟩ := hroot
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht
  have hdt : 2 * ED.d t ≠ 0 := by
    intro h0; rw [h0, pow_zero] at ht; exact one_ne_zero ht
  have hst : σ (a s) = a t := sub_eq_zero.1 ((pow_eq_zero_iff hdt).1 ht)
  refine ⟨t, hst, ?_⟩
  have h1 := rootMult_prod (fun u => σ (a u)) hσa (fun u => 2 * ED.d u) s
  have h2 := rootMult_prod a hai (fun u => 2 * ED.d u) t
  rw [hP, hst] at h1
  change (charP ED h).rootMultiplicity (a t) = 2 * ED.d t at h2
  omega

/-- `S3.O15.perm_global` with `1 ≤ d s` at `s` only -/
theorem perm_global1 {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (σ : Kb ≃ₐ[K] Kb) (s : Fin ED.n) (hds : 1 ≤ ED.d s) :
    ∃ t, ED.d t = ED.d s ∧ ∀ h ∈ Hgen T, ED.lam t (toBar h) = σ (ED.lam s (toBar h)) := by
  classical
  obtain ⟨h₀, h₀H, hsep⟩ := exists_sep ED
  obtain ⟨t, ht, hdt⟩ := perm_at1 ED J hJ hdet h₀H hsep σ s hds
  refine ⟨t, hdt, fun h hh => ?_⟩
  set S : Finset (Fin ED.n × Fin ED.n) := Finset.univ.filter fun p => p.1 ≠ p.2
  set φ : Fin ED.n × Fin ED.n → (Idx m₁ m₂ m₃ → K) →ₗ[K] Kb := fun p => lamK ED p.1 - lamK ED p.2
  have hfin := bad_finite φ S h₀ h (fun p hp => Or.inl (by
    simpa [φ, lamK_apply, sub_eq_zero] using hsep p.1 p.2 (Finset.mem_filter.1 hp).2))
  set G : Set K := Set.univ \ {c : K | ∃ i ∈ S, φ i (h₀ + c • h) = 0}
  have hG : G.Infinite := Set.infinite_univ.sdiff hfin
  have hsepc : ∀ c ∈ G, ∀ u v, u ≠ v → ED.lam u (toBar (h₀ + c • h)) ≠ ED.lam v (toBar (h₀ + c • h)) := by
    intro c hc u v huv he
    apply hc.2
    exact ⟨(u, v), by simp [S, huv], by simp [φ, lamK_apply, he]⟩
  have hmem : ∀ c, h₀ + c • h ∈ Hgen T := fun c => (Hgen T).add_mem h₀H ((Hgen T).smul_mem _ hh)
  have : Nonempty (Fin ED.n) := ⟨s⟩
  choose! f hf using fun c (hc : c ∈ G) => perm_at1 ED J hJ hdet (hmem c) (hsepc c hc) σ s hds
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, heq⟩ :=
    hG.exists_ne_map_eq_of_mapsTo (f := f) (Set.mapsTo_univ _ _) Set.finite_univ
  have e1 := (hf c₁ hc₁).1
  have e2 := (hf c₂ hc₂).1
  rw [heq] at e1
  set t' := f c₂
  rw [lam_add_smul, lam_add_smul, map_add, map_mul, AlgEquiv.commutes] at e1 e2
  have hne' : algebraMap K Kb c₁ - algebraMap K Kb c₂ ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hne ((algebraMap K Kb).injective h)
  have hB : σ (ED.lam s (toBar h)) = ED.lam t' (toBar h) := by
    have : (algebraMap K Kb c₁ - algebraMap K Kb c₂) * (σ (ED.lam s (toBar h)) - ED.lam t' (toBar h)) = 0 := by
      linear_combination e1 - e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne')
  have hA : σ (ED.lam s (toBar h₀)) = ED.lam t' (toBar h₀) := by
    rw [hB] at e1; linear_combination e1
  have htt : t = t' := by
    by_contra hne2; exact hsep t t' hne2 (by rw [← ht, hA])
  rw [htt, hB]

/-- **the orbit polynomial has coefficients in `K`** (`S3.GPt.orbitPoly_exists` with `1 ≤ d` on the orbit only) -/
theorem orbitPoly1 {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (sℓ : Fin ED.n) (hd1 : ∀ u ∈ orbitSet ED sℓ, 1 ≤ ED.d u) {h : Idx m₁ m₂ m₃ → K} (hh : h ∈ Hgen T) :
    ∃ Q : Polynomial K, Q.map (algebraMap K Kb) =
      ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h))) := by
  classical
  have hfix : ∀ σ : Kb ≃ₐ[K] Kb,
      (∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h)))).map (σ : Kb →+* Kb) =
        ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h))) := by
    intro σ
    have key : ∀ u, ∃ t, u ∈ orbitSet ED sℓ → ∀ h ∈ Hgen T, ED.lam t (toBar h) = σ (ED.lam u (toBar h)) := by
      intro u
      by_cases hu : u ∈ orbitSet ED sℓ
      · obtain ⟨t, -, ht⟩ := perm_global1 ED J hJ hdet σ u (hd1 u hu)
        exact ⟨t, fun _ => ht⟩
      · exact ⟨u, fun h' => absurd h' hu⟩
    choose f hf using key
    have hmemo : ∀ u ∈ orbitFinset ED sℓ, u ∈ orbitSet ED sℓ := fun u hu => by
      rw [← coe_orbitFinset]; exact hu
    have hmem : ∀ u ∈ orbitFinset ED sℓ, f u ∈ orbitFinset ED sℓ := by
      intro u hu
      have : f u ∈ (↑(orbitFinset ED sℓ) : Set (Fin ED.n)) := by
        rw [coe_orbitFinset]; exact orbit_trans (hmemo u hu) ⟨σ, hf u (hmemo u hu)⟩
      exact this
    have hinj : ∀ u ∈ orbitFinset ED sℓ, ∀ u' ∈ orbitFinset ED sℓ, f u = f u' → u = u' :=
      fun u hu u' hu' e => eq_of_lam_eq ED fun g hg => σ.injective (by
        rw [← hf u (hmemo u hu) g hg, ← hf u' (hmemo u' hu') g hg, e])
    have himg : (orbitFinset ED sℓ).image f = orbitFinset ED sℓ :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmem)
        (by rw [Finset.card_image_of_injOn hinj])
    rw [Polynomial.map_prod]
    calc ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h))).map (σ : Kb →+* Kb)
        = ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam (f u) (toBar h))) :=
          Finset.prod_congr rfl fun u hu => by
            rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hf u (hmemo u hu) h hh]; rfl
      _ = ∏ u ∈ (orbitFinset ED sℓ).image f, (X - C (ED.lam u (toBar h))) :=
          (Finset.prod_image (f := fun u => (X - C (ED.lam u (toBar h)) : Polynomial Kb)) hinj).symm
      _ = _ := by rw [himg]
  set P := ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar h))) with hP
  have hcoef : ∀ n, P.coeff n ∈ Set.range (algebraMap K Kb) := by
    intro n
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (P.coeff n)).2 fun σ => ?_
    have := congrArg (fun P : Polynomial Kb => P.coeff n) (hfix σ)
    simpa [Polynomial.coeff_map] using this
  obtain ⟨Q, hQ⟩ := (Polynomial.lifts_iff_coeff_lifts P).2 hcoef
  exact ⟨Q, hQ⟩

/-! ## integrality of `det ω_{JJ} · λ_u(W)` -/

theorem algebraMap_R_Kb_injective : Function.Injective (algebraMap R Kb) := by
  rw [IsScalarTower.algebraMap_eq R K Kb]
  exact (algebraMap K Kb).injective.comp (IsFractionRing.injective R K)

/-- the vector of `K` of a polynomial vector -/
abbrev vK (W : Idx m₁ m₂ m₃ → R) : Idx m₁ m₂ m₃ → K := fun a => algebraMap R K (W a)

/-- `EigenData.factor` for `W − c x` with a polynomial kernel field `W`, in `K̄` (the generic half of
`Iso3.det_rel`) -/
theorem det_gen {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) {W : Idx m₁ m₂ m₃ → R} (hW : PolyKernelField T W) (c : ℂ) :
    algebraMap R Kb (Matrix.of fun a b : J => LP T (fun u => W u - MvPolynomial.C c * MvPolynomial.X (some u))
        a.1 b.1).det =
      algebraMap R Kb (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det *
        ∏ s, (ED.lam s (toBar (vK W)) - algebraMap ℂ Kb c) ^ (2 * ED.d s) := by
  set g : Idx m₁ m₂ m₃ → R := fun u => W u - MvPolynomial.C c * MvPolynomial.X (some u) with hg
  set h : Idx m₁ m₂ m₃ → K := fun u => algebraMap R K (g u) with hh'
  have hh : h ∈ Hgen T := by
    have e : h = (fun a => algebraMap R K (W a)) - algebraMap ℂ K c • (fun v => (genPt (some v) : K)) := by
      funext u
      show algebraMap R K (W u - MvPolynomial.C c * MvPolynomial.X (some u)) = _
      rw [map_sub, map_mul, algebraMap_C]; rfl
    rw [e]; exact (Hgen T).sub_mem hW ((Hgen T).smul_mem _ (x_mem_Hgen' T))
  have hf := ED.factor J hJ h hh
  have hl : ∀ s, ED.lam s (toBar h) = ED.lam s (toBar fun a => algebraMap R K (W a)) - algebraMap ℂ Kb c := by
    intro s
    have e : toBar h = toBar (fun a => algebraMap R K (W a)) -
        algebraMap ℂ Kb c • toBar (fun v => (genPt (some v) : K)) := by
      funext u
      show algebraMap K Kb (algebraMap R K (W u - MvPolynomial.C c * MvPolynomial.X (some u))) = _
      rw [map_sub, map_mul, algebraMap_C, map_sub, map_mul, ← IsScalarTower.algebraMap_apply ℂ K Kb]; rfl
    rw [e, map_sub, map_smul, ED.at_x, smul_eq_mul, mul_one]
  set ζ : Kb := algebraMap K Kb ((genPt (none : ZX m₁ m₂ m₃) : K) ^ S3.Dexp T) with hζ
  have e1 : algebraMap R Kb (Matrix.of fun a b : J => LP T g a.1 b.1).det = ζ ^ J.card *
      (Matrix.of fun a b : J =>
        algebraMap K Kb (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1)).det := by
    have e : (algebraMap R Kb).mapMatrix (Matrix.of fun a b : J => LP T g a.1 b.1) =
        ζ • (Matrix.of fun a b : J =>
          algebraMap K Kb (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1)) := by
      ext a b
      show algebraMap R Kb (LP T g a.1 b.1) = ζ * algebraMap K Kb _
      rw [IsScalarTower.algebraMap_apply R K Kb, map_LP, map_mul]
    rw [RingHom.map_det, e, Matrix.det_smul, Fintype.card_coe]
  have e2 : algebraMap R Kb (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det = ζ ^ J.card *
      (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)).det := by
    have e : (algebraMap R Kb).mapMatrix (Matrix.of fun a b : J => S3.omegaP T a.1 b.1) =
        ζ • (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)) := by
      ext a b
      show algebraMap R Kb (LP T (fun u => MvPolynomial.X (some u)) a.1 b.1) = ζ * algebraMap K Kb _
      rw [IsScalarTower.algebraMap_apply R K Kb, map_LP, map_mul]; rfl
    rw [RingHom.map_det, e, Matrix.det_smul, Fintype.card_coe]
  rw [e1, e2, hf]
  simp only [hl]
  ring

/-- `det (L(W) − X ω)_{JJ}` over `R` -/
def charR (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (W : Idx m₁ m₂ m₃ → R) : Polynomial R :=
  (Matrix.of fun a b : J => C (LP T W a.1 b.1) - X * C (S3.omegaP T a.1 b.1)).det

theorem LP_sub (T : Trio m₁ m₂ m₃) (W : Idx m₁ m₂ m₃ → R) (c : R) (v w : Idx m₁ m₂ m₃) :
    LP T (fun u => W u - c * MvPolynomial.X (some u)) v w = LP T W v w - c * S3.omegaP T v w := by
  rw [← LP_x]
  simp only [LP, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem charR_eval (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (W : Idx m₁ m₂ m₃ → R) (c : R) :
    (charR T J W).eval c =
      (Matrix.of fun a b : J => LP T (fun u => W u - c * MvPolynomial.X (some u)) a.1 b.1).det := by
  rw [charR, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, LP_sub]

/-- **the characteristic polynomial over `R`** -/
theorem charR_map {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) {W : Idx m₁ m₂ m₃ → R} (hW : PolyKernelField T W) :
    (charR T J W).map (algebraMap R Kb) =
      C (algebraMap R Kb (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det) *
        ∏ s, (X - C (ED.lam s (toBar (vK W)))) ^ (2 * ED.d s) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := Set.range (algebraMap ℂ Kb))
  · rintro _ ⟨c, rfl⟩
    simp only [Set.mem_setOf_eq]
    have hc : algebraMap ℂ Kb c = algebraMap R Kb (MvPolynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply ℂ R Kb, MvPolynomial.algebraMap_eq]
    rw [Polynomial.eval_map, hc, Polynomial.eval₂_at_apply, charR_eval, det_gen ED J hJ hW c, ← hc,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← neg_sub,
      Even.neg_pow (even_two_mul _)]
  · exact Set.infinite_range_of_injective (algebraMap ℂ Kb).injective

/-- **`det ω_{JJ} · λ_u(W)` is integral over `R`** (for `d_u ≥ 1`) -/
theorem integral_scaled {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) {W : Idx m₁ m₂ m₃ → R} (hW : PolyKernelField T W) (u : Fin ED.n)
    (hu : 1 ≤ ED.d u) :
    IsIntegral R (algebraMap R Kb (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det *
      ED.lam u (toBar (vK W))) := by
  classical
  set P := charR T J W
  have hm := charR_map ED J hJ hW
  have hroot : Polynomial.aeval (ED.lam u (toBar (vK W))) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hm, Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u) ?_)
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    exact zero_pow (by omega)
  have hmon : (∏ s, (X - C (ED.lam s (toBar (vK W)))) ^ (2 * ED.d s) : Polynomial Kb).Monic :=
    monic_prod_of_monic _ _ fun s _ => (monic_X_sub_C _).pow _
  have hlc : algebraMap R Kb P.leadingCoeff =
      algebraMap R Kb (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det := by
    rw [← Polynomial.leadingCoeff_map_of_injective algebraMap_R_Kb_injective, hm, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
  have hint := isIntegral_leadingCoeff_smul P _ hroot
  rwa [Algebra.smul_def, hlc] at hint

/-! ## the scaled orbit polynomial over `R` -/

/-- **the scaled orbit polynomial has coefficients in `R`** -/
theorem orbitR {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (sℓ : Fin ED.n) (hd1 : ∀ u ∈ orbitSet ED sℓ, 1 ≤ ED.d u) {W : Idx m₁ m₂ m₃ → R}
    (hW : PolyKernelField T W) :
    ∃ Pz : Polynomial R, Pz.map (algebraMap R Kb) =
      ∏ u ∈ orbitFinset ED sℓ, (X - C (algebraMap R Kb (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det *
        ED.lam u (toBar (vK W)))) := by
  classical
  set D : R := (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det with hD
  set h' : Idx m₁ m₂ m₃ → K := algebraMap R K D • vK W with hh'
  have hmem : h' ∈ Hgen T := (Hgen T).smul_mem _ hW
  have hlam : ∀ u, ED.lam u (toBar h') = algebraMap R Kb D * ED.lam u (toBar (vK W)) := by
    intro u
    have e : toBar h' = algebraMap R Kb D • toBar (vK W) := by
      funext a
      simp only [toBar, hh', vK, Pi.smul_apply, smul_eq_mul, map_mul, IsScalarTower.algebraMap_apply R K Kb]
    rw [e, map_smul, smul_eq_mul]
  obtain ⟨Q, hQ⟩ := orbitPoly1 ED J hJ hdet sℓ hd1 hmem
  simp only [hlam] at hQ
  set P := ∏ u ∈ orbitFinset ED sℓ, (X - C (algebraMap R Kb D * ED.lam u (toBar (vK W)))) with hP
  -- the roots are integral
  set S := integralClosure R Kb
  have hr : ∀ u ∈ orbitFinset ED sℓ, algebraMap R Kb D * ED.lam u (toBar (vK W)) ∈ S := by
    intro u hu
    have hu' : u ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hu
    exact integral_scaled ED J hJ hW u (hd1 u hu')
  have hPS : ∀ n, IsIntegral R (P.coeff n) := by
    set P' : Polynomial S := ∏ u ∈ (orbitFinset ED sℓ).attach,
      (X - C (⟨algebraMap R Kb D * ED.lam u.1 (toBar (vK W)), hr u.1 u.2⟩ : S))
    have e : P'.map S.val.toRingHom = P := by
      rw [Polynomial.map_prod, hP]
      conv_rhs => rw [← Finset.prod_attach]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    intro n
    rw [← e, Polynomial.coeff_map]
    exact (P'.coeff n).2
  have hcoef : ∀ n, P.coeff n ∈ Set.range (algebraMap R Kb) := by
    intro n
    have h1 : P.coeff n = algebraMap K Kb (Q.coeff n) := by rw [← hQ, Polynomial.coeff_map]
    have h2 : IsIntegral R (Q.coeff n) := by
      have := hPS n
      rw [h1] at this
      exact isIntegral_algebraMap_iff.1 this
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    exact ⟨y, by rw [h1, ← hy, ← IsScalarTower.algebraMap_apply]⟩
  obtain ⟨Pz, hPz⟩ := (Polynomial.lifts_iff_coeff_lifts P).2 hcoef
  exact ⟨Pz, hPz⟩

/-- **the value of the scaled orbit polynomial at a system of values** -/
theorem orbit_value {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃)) (sℓ : Fin ED.n)
    {W : Idx m₁ m₂ m₃ → R} (Pz : Polynomial R)
    (hPz : Pz.map (algebraMap R Kb) =
      ∏ u ∈ orbitFinset ED sℓ, (X - C (algebraMap R Kb (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det *
        ED.lam u (toBar (vK W))))) (c : ℂ)
    {p : ZX m₁ m₂ m₃ → ℂ} {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ} (hLam : BranchVal ED p Lam) :
    ∏ u ∈ orbitFinset ED sℓ, (c - MvPolynomial.eval p (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det *
      fieldAt (Lam u) p W) = MvPolynomial.eval p (Pz.eval (MvPolynomial.C c)) := by
  classical
  set D : R := (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det with hD
  let Rel : MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ :=
    MvPolynomial.rename Sum.inl (Pz.eval (MvPolynomial.C c)) -
      ∏ u ∈ orbitFinset ED sℓ, (MvPolynomial.C c - MvPolynomial.rename Sum.inl D * formPoly ED u W)
  have hc : algebraMap ℂ Kb c = algebraMap R Kb (MvPolynomial.C c) := by
    rw [IsScalarTower.algebraMap_apply ℂ R Kb, MvPolynomial.algebraMap_eq]
  have hRel : MvPolynomial.aeval (eigVals ED) Rel = 0 := by
    simp only [Rel, map_sub, map_prod, map_mul, aeval_eigVals_rename, aeval_formPoly, MvPolynomial.aeval_C]
    have e : algebraMap R Kb (Pz.eval (MvPolynomial.C c)) =
        (Pz.map (algebraMap R Kb)).eval (algebraMap R Kb (MvPolynomial.C c)) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [e, hPz, ← hc, Polynomial.eval_prod, sub_eq_zero]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hpt := hLam Rel hRel
  simp only [Rel, map_sub, map_prod, map_mul, MvPolynomial.eval_rename, eval_formPoly, MvPolynomial.eval_C,
    Sum.elim_comp_inl] at hpt
  exact (sub_eq_zero.1 hpt).symm

/-- **two systems of values agree on the orbit up to a permutation** (on a polynomial kernel field, at a point
where `det (z^D ω)_{JJ} ≠ 0`) -/
theorem orbit_match {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (sℓ : Fin ED.n) (hd1 : ∀ u ∈ orbitSet ED sℓ, 1 ≤ ED.d u) {W : Idx m₁ m₂ m₃ → R}
    (hW : PolyKernelField T W) {p : ZX m₁ m₂ m₃ → ℂ}
    (hp : MvPolynomial.eval p (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det ≠ 0)
    {Lam Lam' : Fin ED.n → Idx m₁ m₂ m₃ → ℂ} (h1 : BranchVal ED p Lam) (h2 : BranchVal ED p Lam')
    {s : Fin ED.n} (hs : s ∈ orbitSet ED sℓ) :
    ∃ t ∈ orbitSet ED sℓ, fieldAt (Lam s) p W = fieldAt (Lam' t) p W := by
  classical
  obtain ⟨Pz, hPz⟩ := orbitR ED J hJ hdet sℓ hd1 hW
  set d := MvPolynomial.eval p (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det with hd
  set c := d * fieldAt (Lam s) p W
  have hs' : s ∈ orbitFinset ED sℓ := by
    have : s ∈ (↑(orbitFinset ED sℓ) : Set (Fin ED.n)) := by rw [coe_orbitFinset]; exact hs
    exact this
  have e1 := orbit_value ED J sℓ Pz hPz c h1
  have e2 := orbit_value ED J sℓ Pz hPz c h2
  have hz : ∏ u ∈ orbitFinset ED sℓ, (c - d * fieldAt (Lam u) p W) = 0 :=
    Finset.prod_eq_zero hs' (sub_self _)
  rw [hz, ← e2] at e1
  obtain ⟨t, ht, hzt⟩ := Finset.prod_eq_zero_iff.1 e1.symm
  refine ⟨t, by rw [← coe_orbitFinset]; exact ht, ?_⟩
  have : d * (fieldAt (Lam s) p W - fieldAt (Lam' t) p W) = 0 := by
    rw [mul_sub]; exact sub_eq_zero.2 (sub_eq_zero.1 hzt)
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hp)

end PtOrb

end S45

end Circle
