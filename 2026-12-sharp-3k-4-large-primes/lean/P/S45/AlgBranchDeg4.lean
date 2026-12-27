import P.S45.AlgBranchSimple

/-!
# S45/AlgBranchDeg4 — step 4 at the band: `S3.O15.Step4B`

`(T − u)(Gᵀ)⁻¹` has entries in `locRing u` (simple zeros of the list blocks), hence so has `(T − u) JacX`; the orbit roots
times `T − u` are integral over `locRing u`, and `(T − u)^j f = e_j(…)` lies in it (valuation subrings are integrally
closed). Source: w2-a6.tex l.949–950 ("in the band, multiplying the field by a local parameter costs pole order at most
`j`"). Proved for every `u ≠ 0`, in particular at the band points.
-/

open MvPolynomial Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)
open scoped LaurentPolynomial

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "D" => Idx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

section T

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

theorem evT_T (e : ℤ) : Orb.evT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (𝐓 e) = (varT : KT m₁ m₂ m₃) ^ e := by
  rw [Orb.evT, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]; rfl

theorem evT_toLaurent (q : Polynomial ℂ) :
    Orb.evT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (Polynomial.toLaurent q) = Polynomial.aeval (varT : KT m₁ m₂ m₃) q := by
  rw [Orb.evT, LaurentPolynomial.eval₂_toLaurent, Polynomial.aeval_def]; rfl

theorem evalU_κ (u : ℂˣ) (y : LaurentPolynomial ℂ) :
    evalU (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u (Orb.κ y) = algebraMap ℂ Rp (LaurentPolynomial.eval₂ (RingHom.id ℂ) u y) := by
  have h := Orb.laurent_ext ((evalU (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u).comp Orb.κ)
    ((algebraMap ℂ Rp).comp (LaurentPolynomial.eval₂ (RingHom.id ℂ) u)) (fun z => by
      simp [evalU, Orb.κ, Orb.ιL, LaurentPolynomial.eval₂_C]) (by
      simp [evalU, Orb.κ, Orb.unitT, LaurentPolynomial.eval₂_T])
  exact congrArg (fun φ : LaurentPolynomial ℂ →+* Rp => φ y) h

theorem phi_mem (u : ℂˣ) (F : LP) : phiQ T Q F ∈ locRing T Q hne u := ⟨F, 1, by simp, by simp [evalU]⟩

include hne

theorem Gt_mem (u : ℂˣ) (a b : D) : (T.Gmat Q clO).transpose a b ∈ locRing T Q hne u := by
  rw [← Orb.evT_G0T T Q clO, Matrix.map_apply, ← Orb.phi_κ T Q clO, RingHom.comp_apply]
  exact phi_mem T Q hne u _

/-- `(T − u)/det Xl` is regular at `u` -/
theorem reg_inv_det (l : Fin 3) (u : ℂˣ) :
    ((varT : KT m₁ m₂ m₃) - algebraMap ℂ _ u) * ((Xl T Q l).det)⁻¹ ∈ locRing T Q hne u := by
  classical
  set p := (P0 T Q hne l).det
  have hp : p ≠ 0 := fun h0 => by
    have := (Xl_isUnit T Q hne l).ne_zero
    rw [det_Xl T Q hne] at this
    rw [show (P0 T Q hne l).det = 0 from h0, map_zero, mul_zero] at this
    exact this rfl
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp (u : ℂ)
  have hk := rootMult_det_P0 T Q hne l (u : ℂ)
  set k := p.rootMultiplicity (u : ℂ)
  have hqu : q.eval (u : ℂ) ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.2 h)
  set Pf : KT m₁ m₂ m₃ := ∏ i : {a : D // listOf a = l}, (varT : KT m₁ m₂ m₃) ^ IK.firstDigit T Q clO hne i.1
  have hPf : Pf ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ IK.varT_ne_zero
  have hdet : (Xl T Q l).det = Pf * ((varT : KT m₁ m₂ m₃) - algebraMap ℂ _ u) ^ k * Polynomial.aeval varT q := by
    rw [det_Xl T Q hne]
    change Pf * Polynomial.aeval varT p = _
    rw [hq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_assoc]
  set yD : LaurentPolynomial ℂ := (∏ i : {a : D // listOf a = l}, 𝐓 (IK.firstDigit T Q clO hne i.1)) *
    Polynomial.toLaurent q
  refine ⟨lin u ^ (1 - k), Orb.κ yD, ?_, ?_⟩
  · have h1 : phiQ T Q (Orb.κ yD) = Pf * Polynomial.aeval varT q := by
      rw [← RingHom.comp_apply, Orb.phi_κ, map_mul, map_prod, evT_toLaurent]
      simp only [evT_T, Pf]
    rw [h1, map_pow, phiQ_lin, hdet]
    have hl := IK.varT_sub_ne_zero (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (u : ℂ)
    have hq0 : q ≠ 0 := by rintro rfl; exact hqu (by simp)
    have hqa : Polynomial.aeval (varT : KT m₁ m₂ m₃) q ≠ 0 :=
      (map_ne_zero_iff _ (IK.aeval_varT_injective (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))).2 hq0
    interval_cases k
    · simp only [pow_zero, mul_one, tsub_zero, pow_one]; field_simp
    · simp only [pow_one, tsub_self, pow_zero]; field_simp
  · rw [evalU_κ]
    refine (map_ne_zero_iff _ (algebraMap ℂ Rp).injective).2 ?_
    simp only [yD, map_mul, map_prod, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_toLaurent]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _) ?_
    exact hqu

/-- **`(T − u)(Gᵀ)⁻¹` is regular at `u`** -/
theorem reg_Gt_inv (u : ℂˣ) (a b : D) :
    ((varT : KT m₁ m₂ m₃) - algebraMap ℂ _ u) * ((T.Gmat Q clO).transpose)⁻¹ a b ∈ locRing T Q hne u := by
  classical
  rw [Gt_inv T Q hne]
  split_ifs with h
  · set l := listOf b
    set A := locRing T Q hne u
    let X' : Matrix {x : D // listOf x = l} {x : D // listOf x = l} A := fun i j => ⟨Xl T Q l i j, Gt_mem T Q hne u _ _⟩
    have hX : Xl T Q l = X'.map A.subtype := by ext i j; rfl
    have hadj : (Xl T Q l).adjugate ⟨a, h⟩ ⟨b, rfl⟩ ∈ A := by
      rw [hX, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
      exact (X'.adjugate ⟨a, h⟩ ⟨b, rfl⟩).2
    rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
    exact A.mul_mem _ _ (reg_inv_det T Q hne l u) hadj
  · rw [mul_zero]; exact (locRing T Q hne u).zero_mem

theorem reg_jacX (u : ℂˣ) (sec : D → ℤ → Rp) (i j : D) :
    ((varT : KT m₁ m₂ m₃) - algebraMap ℂ _ u) * JacX T Q sec i j ∈ locRing T Q hne u := by
  rw [JacX, Matrix.mul_apply, Finset.mul_sum]
  refine (locRing T Q hne u).sum_mem fun e _ => ?_
  rw [mul_left_comm]
  exact (locRing T Q hne u).mul_mem _ _ (phi_mem T Q hne u _) (reg_Gt_inv T Q hne u e j)

end T

/-- **step 4 at the band, at one frame** (for `ED` with all `d ≥ 1`; at every `u ≠ 0`) -/
theorem step4B_core (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ)
    (hQ : IK.QInt T Q) (hbal : T.Balanced) (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k)
    (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty) (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (s : Fin ED.n) (j : ℕ)
    {c : MvPolynomial D K} (hc : CoeffPoly ED s j c) {sec : D → ℤ → Rp} (hsec : sec ∈ T.GammaSet Rsp Q clO L dF k)
    (u : ℂˣ) : PRegAt T Q u (phiQ T Q (lin u) ^ j * fSec T Q c sec) := by
  classical
  obtain ⟨ψb, hψ⟩ := exists_psib (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q
  have hdvd := jac_core T Q Rsp L dF k hQ hbal hav hL hk hne ED hd ψb hψ s hsec
  set A := locRing T Q hne u
  set ι := algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))
  set Y := T.fieldX Q clO sec
  set YF : D → AlgebraicClosure (KT m₁ m₂ m₃) := fun a => ι (Y a)
  set μ : Fin ED.n → AlgebraicClosure (KT m₁ m₂ m₃) := fun t => mu ψb ED t YF
  set w : KT m₁ m₂ m₃ := phiQ T Q (lin u)
  have hw : w = (varT : KT m₁ m₂ m₃) - algebraMap ℂ _ u := phiQ_lin T Q _
  let M' : Matrix D D A := fun i j => ⟨w * JacX T Q sec i j, by rw [hw]; exact reg_jacX T Q hne u sec i j⟩
  have hM : M'.map A.subtype = w • JacX T Q sec := by ext i j; rfl
  have hroot : ∀ t ∈ orbitFinset ED s, ((JacX T Q sec).charpoly.map ι).eval (μ t) = 0 := fun t ht => by
    obtain ⟨g, hg⟩ := dvd_trans (Finset.dvd_prod_of_mem _ ht) hdvd
    rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp [μ, mu, YF, ι]
  have hint : ∀ t ∈ orbitFinset ED s, IsIntegral A (ι w * μ t) := fun t ht => by
    refine ⟨M'.charpoly, charpoly_monic M', ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, ← charpoly_map, IsScalarTower.algebraMap_eq A (KT m₁ m₂ m₃)
      (AlgebraicClosure (KT m₁ m₂ m₃)), RingHom.coe_comp, ← Matrix.map_map]
    rw [show (M'.map (algebraMap A (KT m₁ m₂ m₃))) = w • JacX T Q sec from hM, eval_charpoly]
    have h1 : (w • JacX T Q sec).map ι = ι w • (JacX T Q sec).map ι := by
      ext i j; simp [Matrix.map_apply, Matrix.smul_apply]
    rw [h1, show scalar D (ι w * μ t) - ι w • (JacX T Q sec).map ι =
      ι w • (scalar D (μ t) - (JacX T Q sec).map ι) by
        rw [smul_sub, scalar_apply, scalar_apply, ← smul_one_eq_diagonal, ← smul_one_eq_diagonal, smul_smul],
      det_smul, ← eval_charpoly, charpoly_map, hroot t ht, mul_zero]
  have hf : ι (fSec T Q c sec) = ((orbitFinset ED s).val.map μ).esymm j := by
    rw [← coeff_transfer ψb ED (Y := YF) ?_ hc]
    · rw [fSec, eval_map, hom_eval₂]
      congr 1
      exact RingHom.ext fun y => (hψ y).symm
    · have h0 := IK.fieldX_mem_ker T Q Rsp L dF k hQ hbal hav hL hk hsec
      have hom : ((omegaGen T).map fun y => ψb (algebraMap K Kb y)) =
          (contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) varX).map ι := by
        ext v w'; rw [Matrix.map_apply, Matrix.map_apply, ← psiQ_omega T Q, Matrix.map_apply]; exact hψ _
      rw [hom]
      funext v
      have := congrArg ι (congrFun h0 v)
      simpa [mulVec, dotProduct, map_sum, map_mul, YF, Y] using this
  have hwf : IsIntegral A (w ^ j * fSec T Q c sec) := by
    rw [← isIntegral_algebraMap_iff (B := AlgebraicClosure (KT m₁ m₂ m₃)), map_mul, map_pow]
    change IsIntegral A (ι w ^ j * ι (fSec T Q c sec))
    rw [hf, ← esymm_mul, Finset.esymm_map_val]
    exact IsIntegral.sum _ fun B hB => IsIntegral.prod _ fun t ht => hint t ((Finset.mem_powersetCard.1 hB).1 ht)
  obtain ⟨r, hr⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A)).1 hwf
  rw [← hr]
  exact r.2

/-- **step 4 at the band**: `Step4B` for every `ED` with all `d ≥ 1` -/
theorem step4B_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) : Step4B MM S3 ED := by
  intro dF L q₀ _ hL η hη
  obtain ⟨Q₁, hQ₁⟩ := frame_aux MM.T L hη
  exact ⟨Q₁, fun Q _ hQ _ hI k hk _ _ s j _ _ c hc sec hsec n _ =>
    let ⟨hLk, hne⟩ := hQ₁ Q hQ hI k hk
    step4B_core MM.T Q S3.Rsp L dF k hI MM.balanced MM.liftAvoid hL hLk hne ED hd s j hc hsec (zU Q n)⟩

end S3.O15.AlgB
