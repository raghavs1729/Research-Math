import P.S3.GraphPtSpec
import P.S3.Mult17GGlue
import P.S3.RankBound

/-!
# S3/Mult17GRoot — clause (i) of `GraphPointwise` (`PtEigenRoot`) from B3.16 at points (`S3.GPt.GraphPt`)

the plan, part D3. For a separating `h₀ ∈ H` and a point `p = (e^t, Z_t(y + w))` of a focal chart with the
kernel `H₀ ⊕ ℂw`, `−ℓ_p(h₀(p))` is a root of the specialization of `minpoly_𝕂(−λ_{sℓ}(h₀))`:
* `minpoly_eq_orbit`: for separating `g ∈ H`, `minpoly_𝕂(λ_{sℓ}(g)) = ∏_{u ∈ orbit(sℓ)} (X − λ_u(g))` over `K̄`
  (`orbitPoly_exists`; the orbit members are conjugates; distinct roots);
* with `g = −h₀ = Y/d` (`Y` a polynomial kernel field) and the orbit polynomial `Q_Y = N/D`, `minpoly(λ_{sℓ}(g))` is
  `N(dX)/(D d^k)`; at `p`, `branchVal_orbit_eval` and `GraphPt` (one orbit index takes the value
  `β = ℓ_p(Y(p)) = −d(p) ℓ_p(h₀(p))` on `Y(p) = Z_t(h + βw)`) give `N_p(β) = 0`.
* `BranchValExists` (D1, named here): a system of branch values exists at every point off a nonzero polynomial.
* `ptEigenRoot_of_graphPt`: `PtEigenRoot` for every set `U` of such chart points (with `w`, `Lv` as in the glue).
-/

open Polynomial Circle

noncomputable section

namespace S3.M17

open S3.O15 S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- **D1 (named)**: branch values exist at every point off a nonzero polynomial -/
def BranchValExists {T : Trio m₁ m₂ m₃} (ED : EigenData T) : Prop :=
  ∃ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, D ≠ 0 ∧ ∀ p, MvPolynomial.eval p D ≠ 0 → ∃ Lam, BranchVal ED p Lam

theorem altExtend_swap23 {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u a b : Idx m₁ m₂ m₃) :
    altExtend g u b a = -altExtend g u a b := by
  rcases u with i | j | k <;> rcases a with i' | j' | k' <;> rcases b with i'' | j'' | k'' <;>
    simp only [altExtend, neg_neg, neg_zero]

theorem omegaGen_skew (T : Trio m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) : omegaGen T b a = -omegaGen T a b := by
  simp only [omegaGen, Circle.contract, Trio.tauZ]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [altExtend_swap23]; ring

theorem exists_J (T : Trio m₁ m₂ m₃) : ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
    (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := by
  obtain ⟨J, hJ, hdet⟩ := exists_principal_det_ne_zero (omegaGen T) (omegaGen_skew T)
  exact ⟨J, hJ, hdet⟩

/-- **the minimal polynomial is the orbit polynomial** at a separating vector -/
theorem minpoly_eq_orbit {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n)
    {g : Idx m₁ m₂ m₃ → K} (hg : g ∈ Hgen T) (hsep : ∀ s t, s ≠ t → ED.lam s (toBar g) ≠ ED.lam t (toBar g)) :
    (minpoly K (ED.lam sℓ (toBar g))).map (algebraMap K Kb) =
      ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar g))) := by
  classical
  obtain ⟨J, hJ, hdet⟩ := exists_J T
  obtain ⟨Q, hQ⟩ := orbitPoly_exists ED hd J hJ hdet sℓ hg
  set μ := ED.lam sℓ (toBar g)
  have hint : IsIntegral K μ := Algebra.IsIntegral.isIntegral μ
  have hmonbar : (∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar g))) : Kb[X]).Monic :=
    monic_prod_of_monic _ _ fun u _ => monic_X_sub_C _
  have hQm : Q.Monic := monic_of_injective (algebraMap K Kb).injective (by rw [hQ]; exact hmonbar)
  have hsℓ : sℓ ∈ orbitFinset ED sℓ := by
    simp [orbitFinset, mem_orbitSet_self]
  have hroot : aeval μ Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hQ, eval_prod]
    exact Finset.prod_eq_zero hsℓ (by simp [μ])
  have hdvd : minpoly K μ ∣ Q := minpoly.dvd K μ hroot
  -- every orbit value is a root of the minimal polynomial over `K̄`
  have hroots : ∀ u ∈ orbitFinset ED sℓ, ED.lam u (toBar g) ∈ ((minpoly K μ).map (algebraMap K Kb)).roots := by
    intro u hu
    have hu' : u ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hu
    obtain ⟨σ, hσ⟩ := hu'
    rw [mem_roots (map_ne_zero (minpoly.ne_zero hint)), IsRoot, hσ g hg, eval_map_algebraMap]
    rw [show σ μ = (σ : Kb →ₐ[K] Kb) μ from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hinj : Set.InjOn (fun u => ED.lam u (toBar g)) (orbitFinset ED sℓ) := fun u _ v _ e => by
    by_contra hne; exact hsep u v hne e
  have hcard : (orbitFinset ED sℓ).card ≤ (minpoly K μ).natDegree := by
    calc (orbitFinset ED sℓ).card = ((orbitFinset ED sℓ).image fun u => ED.lam u (toBar g)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((minpoly K μ).map (algebraMap K Kb)).roots.toFinset.card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
          exact Multiset.mem_toFinset.2 (hroots u hu)
      _ ≤ Multiset.card ((minpoly K μ).map (algebraMap K Kb)).roots := Multiset.toFinset_card_le _
      _ ≤ ((minpoly K μ).map (algebraMap K Kb)).natDegree := card_roots' _
      _ = (minpoly K μ).natDegree := natDegree_map _
  have hQdeg : Q.natDegree = (orbitFinset ED sℓ).card := by
    rw [← natDegree_map (f := algebraMap K Kb), hQ, natDegree_prod_of_monic _ _ fun u _ => monic_X_sub_C _]
    simp
  have heq : Q = minpoly K μ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hQm hdvd (by rw [hQdeg]; exact hcard)
  rw [← heq, hQ]

/-- coefficientwise specialization of `N'/c` -/
theorem polyAt_of_clear {p : ZX m₁ m₂ m₃ → ℂ} {M : K[X]} {N' : R[X]} {c : R}
    (h : N'.map (algebraMap R K) = C (algebraMap R K c) * M) (hc : MvPolynomial.eval p c ≠ 0) :
    PolyAt p M (C (MvPolynomial.eval p c)⁻¹ * N'.map (MvPolynomial.eval p)) := by
  intro n
  refine ⟨N'.coeff n, c, hc, ?_, ?_⟩
  · have := congrArg (fun P : K[X] => P.coeff n) h
    simp only [coeff_map, coeff_C_mul] at this
    rw [this, mul_comm]
  · rw [coeff_C_mul, coeff_map]; field_simp

/-- full-coordinate kernel vectors give `L_t`-kernel vectors (as `S3.ker_Lt_of`) -/
theorem ker_Lt_of' (T : Trio m₁ m₂ m₃) (t : ℂ) (X h : Idx m₁ m₂ m₃ → ℂ)
    (hh : (Circle.contract (T.tauZ (Complex.exp t)) (fun a => S3.shift T t a * X a)).mulVec h = 0) :
    (T.Lt t X).mulVec (fun a => h a / S3.shift T t a) = 0 := by
  rw [S3.Lt_eq_conj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have : (Matrix.diagonal (S3.shift T t)).mulVec (fun a => h a / S3.shift T t a) = h := by
    funext a; rw [Matrix.mulVec_diagonal]; simp only [S3.shift]; field_simp
  rw [this, hh, Matrix.mulVec_zero]

/-- the chart description of the points of `U` (for `PtEigenRoot`): `p = (e^t, Z_t(y + w_c))` with an admissible
`w_c`, the glue's `w(p) = Z_t w_c`, and `Lv p` vanishing on `Z_t H₀`, nonzero on `w(p)` -/
def ChartPts (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ P ∈ U, ∃ (t : ℂ) (v wc : Idx m₁ m₂ m₃ → ℂ), G.Pt t v ∧ wc ∈ G.Kker T t v ∧ (∀ i, G.nu t v wc i ≠ 0) ∧
    (∀ h, (T.Lt t (G.y t v + wc)).mulVec h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • wc) ∧
    P.1 = Complex.exp t ∧ P.2 = Zt T t (G.y t v + wc) ∧ w P = Zt T t wc ∧
    (∀ h ∈ G.H0 T t v, ∑ a, Lv P a * Zt T t h a = 0) ∧ ∑ a, Lv P a * w P a ≠ 0

set_option maxHeartbeats 1000000 in
/-- **clause (i) of `GraphPointwise` (`PtEigenRoot`) from `GraphPt` and the existence of branch values** -/
theorem ptEigenRoot_of_graphPt {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hGP : GraphPt MM S3 ED sℓ) (hBV : BranchValExists ED)
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart MM.T S3.Rsp G) (hsepG : ChartSep G)
    {U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} {w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (hU : ChartPts MM.T G U w Lv) : PtEigenRoot MM.T ED sℓ U w Lv := by
  classical
  intro h₀ hh₀ hsep
  obtain ⟨cZ, hcZ, hpt⟩ := hGP G hG hsepG
  obtain ⟨Dbv, hDbv, hbv⟩ := hBV
  -- `g = −h₀ = Y/d`
  set g : Idx m₁ m₂ m₃ → K := -h₀
  have hgH : g ∈ Hgen MM.T := (Hgen MM.T).neg_mem hh₀
  have hgsep : ∀ s t, s ≠ t → ED.lam s (toBar g) ≠ ED.lam t (toBar g) := fun s t hst e => by
    apply hsep s t hst
    have : toBar g = -toBar h₀ := by funext a; simp [g, toBar]
    rw [this, map_neg, map_neg] at e
    exact neg_inj.1 e
  obtain ⟨⟨d, hdm⟩, hdint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ g
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hdm
  choose Y hY using fun a => hdint a (Finset.mem_univ a)
  -- `Y = d • g` as vectors over `K`
  set Yk : Idx m₁ m₂ m₃ → K := fun a => algebraMap R K (Y a)
  have hYk : Yk = algebraMap R K d • g := by
    funext a; simp only [Yk, hY, Pi.smul_apply, Algebra.smul_def]; rfl
  have hYH : Yk ∈ Hgen MM.T := by rw [hYk]; exact (Hgen MM.T).smul_mem _ hgH
  -- the orbit polynomial of `Y`, cleared
  obtain ⟨J, hJ, hdet⟩ := exists_J MM.T
  obtain ⟨QY, hQY⟩ := orbitPoly_exists ED hd J hJ hdet sℓ hYH
  obtain ⟨D, hD0, N, hN⟩ := clear_denom (σ := ZX m₁ m₂ m₃) QY
  set k := (orbitFinset ED sℓ).card
  set M := minpoly K (ED.lam sℓ (toBar g))
  have hM := minpoly_eq_orbit ED hd sℓ hgH hgsep
  -- `N(dX) = D d^k M` over `K`
  have hlam : ∀ u, ED.lam u (toBar Yk) = algebraMap K Kb (algebraMap R K d) * ED.lam u (toBar g) := fun u => by
    rw [hYk, ← lamK_apply, map_smul, lamK_apply, Algebra.smul_def]
  have hNM : (N.comp (C d * X)).map (algebraMap R K) = C (algebraMap R K (D * d ^ k)) * M := by
    apply map_injective (algebraMap K Kb) (algebraMap K Kb).injective
    set ψ : R →+* Kb := (algebraMap K Kb).comp (algebraMap R K)
    have e1 : N.map ψ = C (ψ D) * ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u (toBar Yk))) := by
      rw [← hQY, ← Polynomial.map_map, hN, Polynomial.map_mul, Polynomial.map_C]; rfl
    have e2 : (C d * X : R[X]).map ψ = C (ψ d) * X := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    rw [Polynomial.map_map, map_comp, e1, e2, Polynomial.map_mul, Polynomial.map_C, hM, mul_comp, C_comp,
      prod_comp]
    simp only [sub_comp, X_comp, C_comp, hlam]
    have e3 : ∀ u ∈ orbitFinset ED sℓ, (C (ψ d) * X - C (algebraMap K Kb (algebraMap R K d) * ED.lam u (toBar g)) :
        Kb[X]) = C (ψ d) * (X - C (ED.lam u (toBar g))) := fun u _ => by
      rw [C_mul, mul_sub]; rfl
    rw [Finset.prod_congr rfl e3, Finset.prod_mul_distrib, Finset.prod_const, ← C_pow, ← mul_assoc, ← C_mul]
    congr 2
    show ψ D * ψ d ^ k = algebraMap K Kb (algebraMap R K (D * d ^ k))
    rw [map_mul, map_pow, map_mul, map_pow]; rfl
  have hμ : ED.lam sℓ (toBar g) = -(ED.lam sℓ (toBar h₀)) := by
    have : toBar g = -toBar h₀ := by funext a; simp [g, toBar]
    rw [this, map_neg]
  have hMeq : M = minpoly K (-(ED.lam sℓ (toBar h₀))) := by simp only [M]; rw [hμ]
  refine ⟨D * d * Dbv * cZ, by simp [hD0, hd0, hDbv, hcZ], fun p hpU hpD Qp hQp => ?_⟩
  simp only [map_mul] at hpD
  have hcZp : MvPolynomial.eval p cZ ≠ 0 := right_ne_zero_of_mul hpD
  have hDbvp : MvPolynomial.eval p Dbv ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hpD)
  have hdp : MvPolynomial.eval p d ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hpD))
  have hDp : MvPolynomial.eval p D ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hpD))
  -- the specialization of `M`
  have hQp' := polyAt_of_clear hNM (by rw [map_mul, map_pow]; exact mul_ne_zero hDp (pow_ne_zero _ hdp))
  rw [hMeq] at hQp'
  rw [hQp.unique hQp']
  -- the values of `h₀` at `p`
  have hh₀reg : ∀ a, RegAt p (h₀ a) (-(MvPolynomial.eval p (Y a)) / MvPolynomial.eval p d) := fun a => by
    rw [← map_neg]
    refine regAt_of_frac (n := -Y a) ?_ hdp
    rw [map_neg, hY a]
    simp only [Algebra.smul_def, g, Pi.neg_apply]; ring
  have hval : ∀ a, val p (h₀ a) = -(MvPolynomial.eval p (Y a)) / MvPolynomial.eval p d := fun a =>
    (hh₀reg a).val_eq
  -- the chart point
  obtain ⟨t, v, wc, hPt, hwc, hnu, hker, hp1, hp2, hw, hLH, hLw⟩ := hU _ hpU
  have hptOf : ptOf MM.T t (G.y t v + wc) = p := by
    funext o; rcases o with _ | a
    · exact hp1.symm
    · exact (congrFun hp2 a).symm
  obtain ⟨Lam, hLam⟩ := hbv p hDbvp
  obtain ⟨s₀, hs₀, hs₀v⟩ := hpt t v wc hPt hwc hnu hker (by rw [hptOf]; exact hcZp) Lam (by rw [hptOf]; exact hLam)
  -- `Y(p)` is in the kernel at `p`
  have hz : p none ≠ 0 := by rw [show p none = Complex.exp t from hp1]; exact Complex.exp_ne_zero _
  have hYp : (fun a => MvPolynomial.eval p (Y a)) ∈ LinearMap.ker (omegaAt MM.T p).mulVecLin :=
    mem_ker_spec MM.T hz hYH fun a => RegAt.ofR (Y a)
  have hYker : (MM.T.Lt t (G.y t v + wc)).mulVec (fun a => MvPolynomial.eval p (Y a) / _root_.S3.shift MM.T t a) = 0 := by
    refine ker_Lt_of' MM.T t _ _ ?_
    have := LinearMap.mem_ker.1 hYp
    rw [Matrix.mulVecLin_apply] at this
    have hom : omegaAt MM.T p = Circle.contract (MM.T.tauZ (Complex.exp t))
        (fun a => _root_.S3.shift MM.T t a * (G.y t v + wc) a) := by
      unfold omegaAt
      congr 1
      all_goals first | rw [show p none = Complex.exp t from hp1] | (funext a; exact congrFun hp2 a)
    rw [hom] at this; exact this
  obtain ⟨hc, hcH, β, hβ⟩ := (hker _).1 hYker
  have hYeq : (fun a => MvPolynomial.eval p (Y a)) = Zt MM.T t (hc + β • wc) := by
    funext a
    have := congrFun hβ a
    simp only [Zt, _root_.S3.shift] at this ⊢
    rw [← this]; try field_simp
  -- `β = −d(p) ℓ_p(h₀(p))`
  have hβv : β = -(MvPolynomial.eval p d) * ellv w Lv h₀ p := by
    have hs : ∑ a, Lv (toPt p) a * MvPolynomial.eval p (Y a) = β * ∑ a, Lv (toPt p) a * w (toPt p) a := by
      have hYa : ∀ a, MvPolynomial.eval p (Y a) = Zt MM.T t (hc + β • wc) a := congrFun hYeq
      simp only [hYa]
      rw [hw]
      have e : Zt MM.T t (hc + β • wc) = Zt MM.T t hc + β • Zt MM.T t wc := by
        funext a; simp only [Zt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hLH hc hcH, zero_add,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h1 : (∑ a, Lv (toPt p) a * val p (h₀ a)) * MvPolynomial.eval p d =
        -(β * ∑ a, Lv (toPt p) a * w (toPt p) a) := by
      rw [← hs, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hval]; field_simp
    rw [ellv]
    field_simp
    first | linear_combination h1 | linear_combination -h1
  -- the orbit product at `p`
  have hprod := branchVal_orbit_eval ED (orbitFinset ED sℓ) Y QY hQY D N hN p Lam hLam β
  have hs₀Δ : s₀ ∈ orbitFinset ED sℓ := by rw [← Finset.mem_coe, coe_orbitFinset]; exact hs₀
  have hs₀β : ∑ a, Lam s₀ a * MvPolynomial.eval p (Y a) = β := by
    simp only [congrFun hYeq]; exact hs₀v hc hcH β
  have hNp : (N.map (MvPolynomial.eval p)).eval β = 0 := by
    rw [← hprod, Finset.prod_eq_zero hs₀Δ (by rw [hs₀β, sub_self]), mul_zero]
  -- conclude
  rw [IsRoot, eval_mul, eval_C, map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, eval_comp,
    eval_mul, eval_C, eval_X]
  rw [show MvPolynomial.eval p d * -ellv w Lv h₀ p = β by rw [hβv]; ring, hNp, mul_zero]

end S3.M17
