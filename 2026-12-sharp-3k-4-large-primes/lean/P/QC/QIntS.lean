import P.QC.QIntCases
import P.QC.QIntUniq
import P.QC.QIntPivot
import P.QC.QIntGal

/-!
# QC/QIntS — `lem:w3-integral` at the points of `𝒮` (`v(T) = 1`, `v(det G) < 1`)

An integral section `h` of the substituted `H` is an integral combination of substituted chart-regular vectors of `H`
(`pivotBasis` for the chart valuation); for such a vector `Y` and inactive `s`, `λ_s(Y)` is a root of the rational
monic polynomial of `inactivePoly`, whose coefficients are regular in the chart (`inactiveRegular`), hence integral
after substitution (`ChartCompare`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QInt

open QC2

theorem prod_coeff_int {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {ι : Type*} (s : Finset ι) (r : ι → K) (hr : ∀ i ∈ s, v (r i) ≤ 1) (k : ℕ) :
    v ((∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).coeff k) ≤ 1 := by
  classical
  set A := v.valuationSubring
  have : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) = (∏ i ∈ s.attach, (Polynomial.X -
      Polynomial.C (⟨r i, (Valuation.mem_valuationSubring_iff v _).2 (hr i i.2)⟩ : A))).map A.subtype := by
    rw [Polynomial.map_prod, ← Finset.prod_attach]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  rw [this, Polynomial.coeff_map]
  exact (Valuation.mem_valuationSubring_iff v _).1 (Subtype.property _)

/-- **`lem:w3-integral` at the points of `𝒮`** (inactive eigenforms) -/
theorem integral_S (hCC : ChartCompare) (hRV : RegOfVal) (hE : QuarterPolarExists) (hb : QuarterPolarB)
    {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (i₀ : Fin ED.n) (hpol : IsPolarOn ED (Hgen QM.T) i₀)
    (hRS : ∀ Y ∈ Hgen QM.T, (∀ a, val (φ (ι (Y a))) ≤ 1) → RegSecE (Hgen QM.T) (fun a => ι (Y a)))
    (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (ψb : Kbar m₁ m₂ m₃ →+* AlgebraicClosure (FT m₁ m₂ m₃))
    (hψb : ∀ y : Kzx m₁ m₂ m₃, ψb (algebraMap _ (Kbar m₁ m₂ m₃) y) =
      algebraMap (FT m₁ m₂ m₃) _ (psiK QM Q hG y))
    (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (AlgebraicClosure (FT m₁ m₂ m₃)) Γ)
    (hv : ∀ c : Fp m₁ m₂ m₃, v (algebraMap (FT m₁ m₂ m₃) _ (cF c)) ≤ 1)
    (hT : v (algebraMap (FT m₁ m₂ m₃) _ (tF 1)) = 1)
    (hdet : v (algebraMap (FT m₁ m₂ m₃) _ (GF QM Q).det) < 1)
    (h : Idx m₁ m₂ m₃ → FT m₁ m₂ m₃) (hh : h ∈ substSpan (psiK QM Q hG) (Hgen QM.T))
    (hint : ∀ a, v (algebraMap (FT m₁ m₂ m₃) _ (h a)) ≤ 1)
    (s : Fin ED.n) (hs : s ∉ galOrbit ED i₀) :
    v (lamL ED ψb s (fun a => algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) (h a))) ≤ 1 := by
  classical
  set alg := algebraMap (FT m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) with halgdef
  let w : Valuation (FT m₁ m₂ m₃) Γ := v.comap alg
  letI : Algebra (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) := (alg.comp (psiK QM Q hG)).toAlgebra
  have halg : ∀ y, algebraMap (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) y = alg (psiK QM Q hG y) :=
    fun y => rfl
  let wz : Valuation (Kzx m₁ m₂ m₃) (V : ValuationSubring (Ω m₁ m₂ m₃)).ValueGroup :=
    (val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comap ((φ : Kst m₁ m₂ m₃ →+* Ω m₁ m₂ m₃).comp ι)
  obtain ⟨r, Y, a, hYU, hYint, hpiv, hexp⟩ := pivotBasis wz (Hgen QM.T)
  have hexp' : ∀ h ∈ substSpan (psiK QM Q hG) (Hgen QM.T),
      h = ∑ j, h (a j) • vmap (psiK QM Q hG) (Y j) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      funext b
      have e := congrArg (psiK QM Q hG) (congrFun (hexp u hu) b)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at e
      simpa [vmap] using e
    | zero => simp
    | add x y _ _ hx hy =>
      conv_lhs => rw [hx, hy]
      simp [add_smul, Finset.sum_add_distrib]
    | smul c x _ hx =>
      conv_lhs => rw [hx]
      simp [Finset.smul_sum, smul_smul]
  have hlin : lamL ED ψb s (fun b => alg (h b)) =
      ∑ j, alg (h (a j)) * ψb (ED.lam s (toBar (Y j))) := by
    have e := hexp' h hh
    have e2 : (fun b => alg (h b)) =
        fun b => ∑ j, alg (h (a j)) * algebraMap (Kzx m₁ m₂ m₃) (AlgebraicClosure (FT m₁ m₂ m₃)) (Y j b) := by
      funext b
      conv_lhs => rw [e]
      simp [vmap, halg, map_sum]
    rw [e2, lamL]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← lamL_alg ED ψb (fun y => by rw [hψb, halg]) s (Y j), lamL, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hlin]
  refine Valuation.map_sum_le v fun j _ => ?_
  rw [map_mul]
  refine mul_le_one' (hint _) ?_
  have hreg := hRS (Y j) (hYU j) (fun b => hYint j b)
  obtain ⟨p, hmon, hp⟩ := inactivePoly QM.T ED hd i₀ (Y j) (hYU j)
  have hroots : ∀ s' ∈ Finset.univ.filter (fun s => s ∉ galOrbit ED i₀),
      val (κ (ED.lam s' (toBar (Y j)))) ≤ 1 := by
    intro s' hs'
    have hs'' := (Finset.mem_filter.1 hs').2
    have hne : s' ≠ i₀ := by
      rintro rfl
      exact hs'' ((mem_galOrbit ED s' s').2 ⟨AlgEquiv.refl, fun _ _ => rfl⟩)
    have := inactiveRegular hE hb QM SD ED hd i₀ hpol s' hne _ hreg
    have e : (fun b => φ (ι (Y j b))) = fun b => κ (toBar (Y j) b) := by
      funext b; rw [toBar, κ_alg]
    rw [← lamΩ_bar, ← e]
    exact this
  have hcoef : ∀ k, v (alg (psiK QM Q hG (p.coeff k))) ≤ 1 := by
    intro k
    have h1 : val (φ (ι (p.coeff k))) ≤ 1 := by
      have e : φ (ι (p.coeff k)) = (∏ s' ∈ Finset.univ.filter (fun s => s ∉ galOrbit ED i₀),
          (Polynomial.X - Polynomial.C (κ (ED.lam s' (toBar (Y j)))))).coeff k := by
        have := congrArg (fun q : Polynomial (Kbar m₁ m₂ m₃) => (q.map κ).coeff k) hp
        simp only [Polynomial.coeff_map, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C] at this
        rw [← this, κ_alg]
      rw [e]
      exact prod_coeff_int val _ _ hroots k
    exact hCC QM Q hG Γ w hv hT hdet (p.coeff k) (hRV _ _ _ _ h1)
  refine val_root_le' v (p := p.map (alg.comp (psiK QM Q hG))) (hmon.map _)
    (fun k => by rw [Polynomial.coeff_map]; exact hcoef k) ?_
  have e : p.map (alg.comp (psiK QM Q hG)) = ∏ s' ∈ Finset.univ.filter (fun s => s ∉ galOrbit ED i₀),
      (Polynomial.X - Polynomial.C (ψb (ED.lam s' (toBar (Y j))))) := by
    have := congrArg (fun q : Polynomial (Kbar m₁ m₂ m₃) => q.map ψb) hp
    simp only [Polynomial.map_map, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at this
    rw [← this]
    congr 1
    ext y
    simp [hψb]
  rw [e, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩) (by simp)

end Circle.QInt

#print axioms Circle.QInt.integral_S
