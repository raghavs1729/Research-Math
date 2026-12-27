import P.S45.AlgBranchDeg2

/-!
# S45/AlgBranchDeg2b — step 2 assembled: `jacDivides_of : (∀ s, 1 ≤ ED.d s) → JacDivides MM S3 ED`

Over `F' = \overline{K_T}`: `ω' JacX = ι_Y τ` (`omega_jacX`), `charpoly_dvd`, and `χ(N_J ω_J⁻¹) = ∏_t (X − λ_t(Y))^{2d_t}`
from `det_transfer` at the kernel vectors `c x − Y`.
-/

open MvPolynomial Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "D" => Idx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

theorem det_map' {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n] [DecidableEq n] (φ : R →+* S)
    (M : Matrix n n R) : (M.map φ).det = φ M.det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]

section T

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

theorem psiQ_tauZ (u a b : D) :
    IK.psiQ Q (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K) u a b) = T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q) u a b := by
  rw [Trio.tauZ, Trio.tauZ, altExtend_map]
  congr 1
  funext i j k
  rw [map_zpow₀, IK.psiQ_z]

theorem psiQ_omega : (omegaGen T).map (IK.psiQ Q) = contract (T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)) varX := by
  ext v w
  simp only [Matrix.map_apply, omegaGen, contract, map_sum, map_mul, IK.psiQ_x, psiQ_tauZ]

theorem contract_tauZ_skew {F : Type*} [Field F] (z : F) (x : D → F) :
    (contract (T.tauZ z) x)ᵀ = -contract (T.tauZ z) x := by
  ext v w
  rw [transpose_apply, Matrix.neg_apply, Trio.tauZ, contract_skew]

/-- the rank of the image of `ω` under a field map -/
theorem rank_map_omega {F : Type*} [Field F] (φ : K →+* F) {J : Finset D} (hJ : J.card = (omegaGen T).rank)
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0) :
    J.card = ((omegaGen T).map φ).rank := by
  apply le_antisymm
  · let r : Fin J.card → D := fun i => (J.equivFin.symm i).1
    refine Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r r ?_
    have h1 : ((omegaGen T).map φ).submatrix r r =
        ((Matrix.of fun a b : J => omegaGen T a.1 b.1).map φ).submatrix J.equivFin.symm J.equivFin.symm := by
      ext i j; rfl
    rw [h1, det_submatrix_equiv_self, det_map']
    exact (map_ne_zero φ).2 hdet
  · obtain ⟨r, c, h⟩ := Circle.GenRank.exists_submatrix_det_ne_zero ((omegaGen T).map φ)
    rw [hJ]
    refine Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c fun h0 => h ?_
    rw [show ((omegaGen T).map φ).submatrix r c = ((omegaGen T).submatrix r c).map φ from rfl, det_map',
      h0, map_zero]

/-- **step 2 at one frame** (for `ED` with all `d ≥ 1`) -/
theorem jac_core (Rsp : SeparatedResponse m₁ m₂ m₃) (L dF k : ℕ) (hQ : IK.QInt T Q) (hbal : T.Balanced)
    (hav : T.LiftAvoid) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k) (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)
    (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (ψb : Kb →+* AlgebraicClosure (KT m₁ m₂ m₃))
    (hψ : ∀ y : K, ψb (algebraMap K Kb y) = algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (IK.psiQ Q y))
    (s : Fin ED.n) {sec : D → ℤ → Rp} (hsec : sec ∈ T.GammaSet Rsp Q clO L dF k) :
    (∏ t ∈ orbitFinset ED s, (Polynomial.X - Polynomial.C (∑ a, algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))
        (T.fieldX Q clO sec a) * ψb (ED.lam t (Pi.single a 1))))) ∣
      (JacX T Q sec).charpoly.map (algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))) := by
  classical
  set τ := T.tauZ ((varT : KT m₁ m₂ m₃) ^ Q)
  set Y := T.fieldX Q clO sec
  set ωF := (contract τ varX).map (algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)))
  set NF := (contract τ Y).map (algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)))
  set YF : D → (AlgebraicClosure (KT m₁ m₂ m₃)) := fun a => algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (Y a)
  set xF : D → (AlgebraicClosure (KT m₁ m₂ m₃)) := fun a => ψb (algebraMap K Kb (genPt (some a)))
  have hxF : ∀ a, xF a = algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (varX a) := fun a => by simp only [xF, hψ, IK.psiQ_x]
  have hom : ((omegaGen T).map fun y => ψb (algebraMap K Kb y)) = ωF := by
    ext v w
    simp only [Matrix.map_apply, hψ, ωF]
    rw [← psiQ_omega T Q, Matrix.map_apply]
  obtain ⟨J, hJ, hdet⟩ := exists_minorJ T
  have hφ : ωF = (omegaGen T).map ((algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))).comp (IK.psiQ Q)) := by
    rw [← hom]; ext v w; simp [hψ]
  have hrank : J.card = ωF.rank := by rw [hφ]; exact rank_map_omega T _ hJ hdet
  have hdetF : (ωF.submatrix (Subtype.val : J → D) (Subtype.val : J → D)).det =
      ψb (algebraMap K Kb (Matrix.of fun a b : J => omegaGen T a.1 b.1).det) := by
    rw [← hom]
    show (((omegaGen T).map fun y => ψb (algebraMap K Kb y)).submatrix _ _).det = _
    rw [show ((omegaGen T).map fun y => ψb (algebraMap K Kb y)).submatrix (Subtype.val : J → D) (Subtype.val : J → D) =
      (Matrix.of fun a b : J => omegaGen T a.1 b.1).map (ψb.comp (algebraMap K Kb)) from rfl, det_map']
    rfl
  have hdetF0 : (ωF.submatrix (Subtype.val : J → D) (Subtype.val : J → D)).det ≠ 0 := by
    rw [hdetF]; exact (map_ne_zero _).2 ((map_ne_zero _).2 hdet)
  -- the kernel vectors
  have hY0 : (contract τ varX) *ᵥ Y = 0 := IK.fieldX_mem_ker T Q Rsp L dF k hQ hbal hav hL hk hsec
  have hx0 : (contract τ varX) *ᵥ varX = 0 := contract_self _ _
  have hker : ∀ c : (AlgebraicClosure (KT m₁ m₂ m₃)), ((omegaGen T).map fun y => ψb (algebraMap K Kb y)) *ᵥ (fun a => c * xF a - YF a) = 0 :=
    fun c => by
      rw [hom]
      have e : (fun a => c * xF a - YF a) = c • (fun a => algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (varX a)) - fun a => algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (Y a) := by
        funext a; simp [hxF, YF]
      rw [e, mulVec_sub, mulVec_smul]
      have h1 : ωF *ᵥ (fun a => algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (varX a)) = fun v => algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (((contract τ varX) *ᵥ varX) v) := by
        funext v; simp [ωF, mulVec, dotProduct, map_sum, map_mul]
      have h2 : ωF *ᵥ (fun a => algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (Y a)) = fun v => algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃)) (((contract τ varX) *ᵥ Y) v) := by
        funext v; simp [ωF, mulVec, dotProduct, map_sum, map_mul]
      rw [h1, h2, hx0, hY0]
      funext v; simp
  -- the divisor of `χ(JacX)`
  have hrel : ωF * (JacX T Q sec).map (algebraMap (KT m₁ m₂ m₃) (AlgebraicClosure (KT m₁ m₂ m₃))) = NF := by
    rw [← Matrix.map_mul, omega_jacX T Q Rsp L dF k hQ hbal hav hL hk hne hsec]
  have hskew : ωFᵀ = -ωF := by rw [← transpose_map, contract_tauZ_skew, Matrix.map_neg _ (map_neg _)]
  have hskewN : NFᵀ = -NF := by rw [← transpose_map, contract_tauZ_skew, Matrix.map_neg _ (map_neg _)]
  have hdvd := charpoly_dvd hskew hskewN hrel J hrank hdetF0
  rw [charpoly_map] at hdvd
  -- its values
  set μ : Fin ED.n → (AlgebraicClosure (KT m₁ m₂ m₃)) := fun t => mu ψb ED t YF
  have hval : ∀ c : (AlgebraicClosure (KT m₁ m₂ m₃)), (NF.submatrix (Subtype.val : J → D) (Subtype.val : J → D) *
      (ωF.submatrix (Subtype.val : J → D) (Subtype.val : J → D))⁻¹).charpoly.eval c =
        (∏ t, (Polynomial.X - Polynomial.C (μ t)) ^ (2 * ED.d t)).eval c := fun c => by
    have h1 := det_mul_eval_charpoly (NJ := NF.submatrix (Subtype.val : J → D) (Subtype.val : J → D)) hdetF0 c
    have h2 : c • ωF.submatrix (Subtype.val : J → D) (Subtype.val : J → D) -
        NF.submatrix (Subtype.val : J → D) (Subtype.val : J → D) =
        Matrix.of fun a b : J => ∑ u, (c * xF u - YF u) * ψb (algebraMap K Kb
          (T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u a.1 b.1)) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, submatrix_apply, Matrix.map_apply, ωF, NF, contract, map_sum,
        map_mul, smul_eq_mul, Matrix.of_apply, hψ, psiQ_tauZ, hxF, YF, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [h2, det_transfer ψb ED (hker c) J hJ, ← hdetF] at h1
    have h3 : ∀ t, mu ψb ED t (fun a => c * xF a - YF a) = c - μ t := fun t => by
      rw [mu_sub, mu_x]; ring
    simp only [h3] at h1
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact mul_left_cancel₀ hdetF0 h1
  have hχ := Polynomial.funext hval
  rw [hχ] at hdvd
  refine dvd_trans ?_ hdvd
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun t _ => dvd_pow_self _ (by have := hd t; omega))
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _))

end T

/-- **step 2 at one frame** in the frozen form, for `ED` with all `d ≥ 1` -/
theorem jacDividesAt_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s)
    (dF L Q : ℕ) [NeZero Q] (k : ℕ) (hQ : IK.QInt MM.T Q) (hL : 2 * m₃ + 1 ≤ L) (hk : L ≤ k)
    (hne : ∀ a, (MM.T.digitsOfArc Q clO a).Nonempty) : JacDividesAt MM S3 ED dF L Q k :=
  fun ψb hψ s sec hsec => jac_core MM.T Q S3.Rsp L dF k hQ MM.balanced MM.liftAvoid hL hk hne ED hd ψb hψ s hsec

/-- the frame gives `L ≤ k` and nonempty digits for large `Q` -/
theorem frame_aux (T : Trio m₁ m₂ m₃) (L : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ Q₁ : ℕ, ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → IK.QInt T Q → ∀ k : ℕ, η * Q ≤ k →
      L ≤ k ∧ ∀ a, (T.digitsOfArc Q clO a).Nonempty := by
  obtain ⟨Qb, hQb⟩ := Orb.exists_big T
  refine ⟨max Qb ⌈(L : ℝ) / η⌉₊, fun Q _ hQ hI k hk => ⟨?_, Orb.digits_nonempty T Q clO hI
    (hQb Q (le_trans (le_max_left _ _) hQ))⟩⟩
  have h1 : (L : ℝ) / η ≤ Q := (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hQ))
  rw [div_le_iff₀ hη] at h1
  have : (L : ℝ) ≤ k := by linarith
  exact_mod_cast this

/-- **step 2**: `JacDivides` for every `ED` with all `d ≥ 1` -/
theorem jacDivides_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) : JacDivides MM S3 ED := by
  intro dF L q₀ _ hL η hη
  obtain ⟨Q₁, hQ₁⟩ := frame_aux MM.T L hη
  exact ⟨Q₁, fun Q _ hQ _ hI k hk _ _ =>
    let ⟨hLk, hne⟩ := hQ₁ Q hQ hI k hk
    jacDividesAt_of MM S3 ED hd dF L Q k hI hL hLk hne⟩

end S3.O15.AlgB
