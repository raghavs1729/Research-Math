import P.S3.BQGraphJoin
import P.QD.QGActiveVanish

/-!
# S3/BQTrioRoot — `RootAll ⇒ OrbitRoot ⇒ GraphPt ⇒ PtEigenRoot` over a trio

`graphPt_of_orbitRoot` (`P/S3/GraphPtRoot.lean`), `orbitRoot_of_rootAll` (`Mult17GBlockA`) and
`ptEigenRoot_of_graphPt` (`Mult17GRoot`) use the matched minimum only through `MM.T`; restated over a trio (bodies
copied, `MM.T ↦ T`, `RootAll MM ↦ the RootAllT`, `GraphPt MM ↦ GraphPtT`), as the quarter grid did for `activeGraphVanish`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.GPt

open MvPolynomial Matrix Circle S3 S3.PV

variable {m₁ m₂ m₃ : ℕ}

/-- **B3.16 at points, product form** -/
def OrbitRootT {T : Trio m₁ m₂ m₃} (S3 : S3Data T) (ED : EigenData T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart T S3.Rsp G → G16.ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (ptOf T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, G16.BranchVal ED (ptOf T t (G.y t v + w)) Lam →
        ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
          ∏ u ∈ O15.orbitFinset ED sℓ, (∑ a, Lam u a * G16.Zt T t (h₀ + β • w) a - β) = 0

/-- **one index from the product form** -/
theorem graphPt_of_orbitRootT {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {ED : EigenData T}
    {sℓ : Fin ED.n} (h : OrbitRootT S3 ED sℓ) : _root_.S3.M17.GraphPtT S3 ED sℓ := by
  classical
  intro G hG hsep
  obtain ⟨cZ, hcZ, hpt⟩ := h G hG hsep
  refine ⟨cZ, hcZ, fun t v w hP hw hnu hker hc Lam hLam => ?_⟩
  have hprod := hpt t v w hP hw hnu hker hc Lam hLam
  by_contra hne
  push Not at hne
  -- every index of the orbit fails somewhere on `H₀ × ℂ`
  have hφ : ∀ u ∈ O15.orbitFinset ED sℓ,
      ∃ x ∈ (H0sub T G t v).prod (⊤ : Submodule ℂ ℂ), formOf T t w (Lam u) x ≠ 0 := by
    intro u hu
    have hu' : u ∈ O15.orbitSet ED sℓ := by
      rw [← O15.coe_orbitFinset]; exact hu
    obtain ⟨h₀, hh₀, β, hβ⟩ := hne u hu'
    exact ⟨(h₀, β), ⟨mem_H0sub.2 hh₀, Submodule.mem_top⟩, by
      rw [formOf_apply]; exact fun h0 => hβ (sub_eq_zero.1 h0)⟩
  obtain ⟨x, hx, hall⟩ := O15.exists_forall_ne_zero ((H0sub T G t v).prod (⊤ : Submodule ℂ ℂ))
    (fun u => formOf T t w (Lam u)) (O15.orbitFinset ED sℓ) hφ
  have h0 := hprod x.1 (mem_H0sub.1 hx.1) x.2
  rw [Finset.prod_eq_zero_iff] at h0
  obtain ⟨u, hu, hz⟩ := h0
  exact hall u hu hz

end S3.GPt

open Polynomial Circle Matrix

namespace S3.M17

open S3.O15 S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

set_option maxHeartbeats 2000000 in
/-- **block A: the product form `OrbitRoot` from `RootAll`** -/
theorem orbitRoot_of_rootAllT {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {ED : EigenData T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hR : _root_.S3.M17.RootAllT S3 ED sℓ) : OrbitRootT S3 ED sℓ := by
  classical
  intro G hG hsep
  -- basis kernel fields
  obtain ⟨⟨dd, hddm⟩, hddint⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ))
    Finset.univ (fun ia : Fin (Module.finrank K (Hgen T)) × Idx m₁ m₂ m₃ => bvec T ia.1 ia.2)
  have hdd0 : dd ≠ 0 := nonZeroDivisors.ne_zero hddm
  choose n hn using fun ia => hddint ia (Finset.mem_univ ia)
  have hnK : ∀ i a, algebraMap _ K (n (i, a)) = algebraMap _ K dd * bvec T i a := fun i a => by
    rw [hn (i, a), Algebra.smul_def]
  set Yb : Fin (Module.finrank K (Hgen T)) → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
    fun i a => n (i, a)
  have hYb : ∀ i, PolyKernelField T (Yb i) := fun i => by
    show (fun a => algebraMap _ K (n (i, a))) ∈ Hgen T
    have : (fun a => algebraMap _ K (n (i, a))) = algebraMap _ K dd • bvec T i := by
      funext a; rw [hnK]; rfl
    rw [this]; exact (Hgen T).smul_mem _ (bvec_mem T i)
  obtain ⟨D, hD0, hpres⟩ := exists_param_orbit ED hd sℓ Yb hYb
  obtain ⟨Dg, hDg, hgood⟩ := generic_goodPt T
  refine ⟨D * dd * Dg, by simp [hD0, hdd0, hDg], fun t v w hPt hw hnu hker hc Lam hLam h₀ hh₀ β => ?_⟩
  set p := _root_.S3.GPt.ptOf T t (G.y t v + w)
  simp only [map_mul] at hc
  have hDgp : MvPolynomial.eval p Dg ≠ 0 := right_ne_zero_of_mul hc
  have hddp : MvPolynomial.eval p dd ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hDp : MvPolynomial.eval p D ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  obtain ⟨-, hbreg, hspan⟩ := hgood p hDgp
  -- `Z_t(h₀ + βw)` is in the kernel at `p`
  set g := G16.Zt T t (h₀ + β • w)
  have hLt : (T.Lt t (G.y t v + w)).mulVec (h₀ + β • w) = 0 := (hker _).2 ⟨h₀, hh₀, β, rfl⟩
  have hgker : g ∈ LinearMap.ker (omegaAt T p).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact full_ker_of_Lt T t _ _ hLt
  obtain ⟨c, hcg⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hspan hgker)
  set c₀ := fun i => c i / MvPolynomial.eval p dd
  set Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun a => ∑ i, MvPolynomial.C (c₀ i) * Yb i a
  have hYH : PolyKernelField T Y := by
    show (fun a => algebraMap _ K (Y a)) ∈ Hgen T
    have : (fun a => algebraMap _ K (Y a)) = ∑ i, algebraMap ℂ K (c₀ i) • fun a => algebraMap _ K (Yb i a) := by
      funext a
      simp only [Y, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K, MvPolynomial.algebraMap_eq]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hYb i)
  have hnval : ∀ i a, MvPolynomial.eval p (n (i, a)) = MvPolynomial.eval p dd * val p (bvec T i a) := by
    intro i a
    have h1 := regAt_of_frac (p := p) (a := bvec T i a) (n := n (i, a)) (d := dd)
      (by rw [hnK, mul_comm]) hddp
    rw [h1.val_eq]; field_simp
  have hYp : ∀ a, MvPolynomial.eval p (Y a) = g a := by
    intro a
    rw [← hcg]
    simp only [Y, Yb, c₀, map_sum, map_mul, MvPolynomial.eval_C, hnval, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, vval]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  obtain ⟨Q, N, hQ, hN⟩ := hpres c₀
  have hroot := hR G hG hsep t v w hPt hw hnu h₀ hh₀ β
  have hprod := rootR_prod hroot Y hYH hYp Q D N hQ hN Lam hLam
  have h0 : ∏ u ∈ orbitFinset ED sℓ, (β - ∑ a, Lam u a * g a) = 0 :=
    (mul_eq_zero.1 hprod).resolve_left hDp
  obtain ⟨u, hu, hu0⟩ := Finset.prod_eq_zero_iff.1 h0
  exact Finset.prod_eq_zero hu (by rw [← neg_eq_zero, neg_sub]; exact hu0)


set_option maxHeartbeats 1000000 in
/-- **clause (i) of `GraphPointwise` (`PtEigenRoot`) from `GraphPt` and the existence of branch values** -/
theorem ptEigenRoot_of_graphPtT {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {ED : EigenData T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hGP : _root_.S3.M17.GraphPtT S3 ED sℓ) (hBV : BranchValExists ED)
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T S3.Rsp G) (hsepG : ChartSep G)
    {U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} {w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (hU : ChartPts T G U w Lv) : PtEigenRoot T ED sℓ U w Lv := by
  classical
  intro h₀ hh₀ hsep
  obtain ⟨cZ, hcZ, hpt⟩ := hGP G hG hsepG
  obtain ⟨Dbv, hDbv, hbv⟩ := hBV
  -- `g = −h₀ = Y/d`
  set g : Idx m₁ m₂ m₃ → K := -h₀
  have hgH : g ∈ Hgen T := (Hgen T).neg_mem hh₀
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
  have hYH : Yk ∈ Hgen T := by rw [hYk]; exact (Hgen T).smul_mem _ hgH
  -- the orbit polynomial of `Y`, cleared
  obtain ⟨J, hJ, hdet⟩ := exists_J T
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
  have hptOf : _root_.S3.GPt.ptOf T t (G.y t v + wc) = p := by
    funext o; rcases o with _ | a
    · exact hp1.symm
    · exact (congrFun hp2 a).symm
  obtain ⟨Lam, hLam⟩ := hbv p hDbvp
  obtain ⟨s₀, hs₀, hs₀v⟩ := hpt t v wc hPt hwc hnu hker (by rw [hptOf]; exact hcZp) Lam (by rw [hptOf]; exact hLam)
  -- `Y(p)` is in the kernel at `p`
  have hz : p none ≠ 0 := by rw [show p none = Complex.exp t from hp1]; exact Complex.exp_ne_zero _
  have hYp : (fun a => MvPolynomial.eval p (Y a)) ∈ LinearMap.ker (omegaAt T p).mulVecLin :=
    mem_ker_spec T hz hYH fun a => RegAt.ofR (Y a)
  have hYker : (T.Lt t (G.y t v + wc)).mulVec (fun a => MvPolynomial.eval p (Y a) / _root_.S3.shift T t a) = 0 := by
    refine ker_Lt_of' T t _ _ ?_
    have := LinearMap.mem_ker.1 hYp
    rw [Matrix.mulVecLin_apply] at this
    have hom : omegaAt T p = Circle.contract (T.tauZ (Complex.exp t))
        (fun a => _root_.S3.shift T t a * (G.y t v + wc) a) := by
      unfold omegaAt
      congr 1
      all_goals first | rw [show p none = Complex.exp t from hp1] | (funext a; exact congrFun hp2 a)
    rw [hom] at this; exact this
  obtain ⟨hc, hcH, β, hβ⟩ := (hker _).1 hYker
  have hYeq : (fun a => MvPolynomial.eval p (Y a)) = G16.Zt T t (hc + β • wc) := by
    funext a
    have := congrFun hβ a
    simp only [G16.Zt, _root_.S3.shift] at this ⊢
    rw [← this]; try field_simp
  -- `β = −d(p) ℓ_p(h₀(p))`
  have hβv : β = -(MvPolynomial.eval p d) * ellv w Lv h₀ p := by
    have hs : ∑ a, Lv (toPt p) a * MvPolynomial.eval p (Y a) = β * ∑ a, Lv (toPt p) a * w (toPt p) a := by
      have hYa : ∀ a, MvPolynomial.eval p (Y a) = G16.Zt T t (hc + β • wc) a := congrFun hYeq
      simp only [hYa]
      rw [hw]
      have e : G16.Zt T t (hc + β • wc) = G16.Zt T t hc + β • G16.Zt T t wc := by
        funext a; simp only [G16.Zt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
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


/-- **`PtEigenRoot` from `RootAllT`** (`ptEigenRoot_of_rootAll` over a trio) -/
theorem ptEigenRoot_of_rootAllT {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {ED : EigenData T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hR : RootAllT S3 ED sℓ)
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T S3.Rsp G) (hsepG : ChartSep G)
    {U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} {w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (hU : ChartPts T G U w Lv) : PtEigenRoot T ED sℓ U w Lv :=
  ptEigenRoot_of_graphPtT hd (graphPt_of_orbitRootT (orbitRoot_of_rootAllT hd hR)) (branchValExists ED) hG hsepG hU

end S3.M17
