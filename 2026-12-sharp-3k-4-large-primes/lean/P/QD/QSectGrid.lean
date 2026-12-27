import P.QD.QSectDefs

/-!
# QD/QSectGrid — S5: `Circle.QSect.GridStmt`

Source: `w3-norm.tex` l.93–98. For a subspace `𝒱 ⊆ H` all of whose regular sections have list sums reducing to `0`, a
Laurent vector `y` of the substituted `𝒱` with coordinate `a` supported in `[B_a, E_a + k]`, `k ≤ ηQ`, is `g · x(T)`:

1. the list sums of `y` vanish on `𝒮` (`QSums.sums_vanish`);
2. so `y = n·G` with `n` Laurent (`QBun.full_lattice`);
3. the frames of `G` at `0`, `∞` (`QBun.full_frames`) and the window of `y` make `n` a polynomial vector `c` of degree
   `≤ k` (`poly_of_frames`);
4. the kernel equation of `y` at `T = ζ^s` gives the relations of `eq:w3-short` for `c`;
5. Q22 (`QC.quarter_shortTest_of`) gives `c = g₀ p`, hence `y = g₀ · G(T)ᵗp`.
-/

open MvPolynomial Circle Circle.QC S3 LaurentPolynomial QBun

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Circle.QSect

/-! ## abstract lemmas on Laurent polynomials -/

section Abstract

variable {K : Type*} [Field K]

/-- a Laurent polynomial with exponents in `[0, k]` is a polynomial of degree `≤ k` -/
theorem exists_poly_of_window (f : K[T;T⁻¹]) (k : ℕ) (h0 : Lo 0 f) (h1 : Hi (k : ℤ) f) :
    ∃ p : Polynomial K, Polynomial.toLaurent p = f ∧ p.natDegree ≤ k := by
  classical
  refine ⟨∑ i ∈ Finset.range (k + 1), Polynomial.monomial i (f.coeff (i : ℤ)), ?_, ?_⟩
  · rw [map_sum]
    simp only [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    ext j
    rw [AddMonoidAlgebra.coeff_sum, sum_apply]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hj : j ∈ f.coeff.support
    · have a1 := h0 j hj
      have a2 := h1 j hj
      rw [Finset.sum_eq_single j.toNat]
      · rw [Int.toNat_of_nonneg a1]; simp
      · intro b _ hb
        exact if_neg (by omega)
      · intro hn
        exact absurd (Finset.mem_range.2 (by omega)) hn
    · rw [Finsupp.notMem_support_iff.1 hj]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · subst h; exact Finsupp.notMem_support_iff.1 hj
      · rfl
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by have := Finset.mem_range.1 hi; omega)

theorem Lo_of_mul {d n : K[T;T⁻¹]} (hd : d ≠ 0) (h0 : lo d = 0) {a : ℤ} (h : Lo a (d * n)) : Lo a n := by
  by_cases hn : n = 0
  · rw [hn]; exact Lo.zero a
  · have e := lo_mul hd hn
    rw [h0, zero_add] at e
    have := le_lo (mul_ne_zero hd hn) h
    exact (Lo_of_lo n).mono (by omega)

theorem Hi_of_mul {d n : K[T;T⁻¹]} (hd : d ≠ 0) (h0 : hi d = 0) {a : ℤ} (h : Hi a (d * n)) : Hi a n := by
  by_cases hn : n = 0
  · rw [hn]; exact Hi.zero a
  · have e := hi_mul hd hn
    rw [h0, zero_add] at e
    have := hi_le (mul_ne_zero hd hn) h
    exact (Hi_of_hi n).mono (by omega)

theorem frame_solve {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (G M : Matrix ι ι R)
    (d : R) (h : G * M = d • (1 : Matrix ι ι R)) (n y : ι → R) (hn : ∀ a, y a = ∑ a', n a' * G a' a) (b : ι) :
    ∑ a, y a * M a b = d * n b := by
  have hy : y = Matrix.vecMul n G := funext fun a => by rw [hn a]; rfl
  have e : ∑ a, y a * M a b = Matrix.vecMul y M b := rfl
  rw [e, hy, Matrix.vecMul_vecMul, h, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul]

/-- the coefficients `n = y G⁻¹` are polynomials of degree `≤ k` -/
theorem poly_of_frames {ι : Type*} [Fintype ι] [DecidableEq ι] (G A0 Ai : Matrix ι ι K[T;T⁻¹]) (B E : ι → ℤ)
    (d0 di : K[T;T⁻¹])
    (f1 : G * (Matrix.of fun a b => T (-B a) * A0 a b) = d0 • (1 : Matrix ι ι K[T;T⁻¹]))
    (f2 : ∀ a b, Lo 0 (A0 a b)) (f3 : d0 ≠ 0) (f4 : lo d0 = 0)
    (g1 : G * (Matrix.of fun a b => T (-E a) * Ai a b) = di • (1 : Matrix ι ι K[T;T⁻¹]))
    (g2 : ∀ a b, Hi 0 (Ai a b)) (g3 : di ≠ 0) (g4 : hi di = 0)
    (k : ℕ) (n y : ι → K[T;T⁻¹]) (hn : ∀ a, y a = ∑ a', n a' * G a' a)
    (hlo : ∀ a, Lo (B a) (y a)) (hhi : ∀ a, Hi (E a + k) (y a)) (b : ι) :
    ∃ p : Polynomial K, Polynomial.toLaurent p = n b ∧ p.natDegree ≤ k := by
  refine exists_poly_of_window (n b) k (Lo_of_mul f3 f4 ?_) (Hi_of_mul g3 g4 ?_)
  · rw [← frame_solve G _ d0 f1 n y hn b]
    refine Lo.sum _ _ fun a _ => ?_
    exact ((hlo a).mul ((Lo.T' le_rfl).mul (f2 a b))).mono (by omega)
  · rw [← frame_solve G _ di g1 n y hn b]
    refine Hi.sum _ _ fun a _ => ?_
    exact ((hhi a).mul ((Hi.T' le_rfl).mul (g2 a b))).mono (by omega)

end Abstract

/-! ## the grid statement -/

/-- **S5** -/
theorem grid : GridStmt := by
  classical
  intro m₁ m₂ m₃ QM hGI
  obtain ⟨η, q₀, Q₀, hη, hq₀, hshort⟩ := QC.quarter_shortTest_of QM hGI
  refine ⟨η, q₀, Q₀, hη, hq₀, fun Q _ hadm hQ0 hG 𝒱 h𝒱 hred k hk y hy hwin => ?_⟩
  -- steps 1, 2: `y = n·G`
  obtain ⟨n, hn⟩ := QBun.full_lattice QM Q hG y
    (fun l r hr => QSums.sums_vanish QM Q hG 𝒱 hred y hy l r hr)
  -- step 3: `n = toLaurent c`, `deg c ≤ k`
  obtain ⟨A0, Ai, d0, di, f1, f2, f3, f4, g1, g2, g3, g4⟩ := QBun.full_frames QM Q hG
  have hlo : ∀ a, Lo (Bz QM Q a) (y a) := fun a e he => (hwin a e he).1
  have hhi : ∀ a, Hi (Ez QM Q a + k) (y a) := fun a e he => (hwin a e he).2
  choose c hc hcdeg using fun b => poly_of_frames (Gm QM Q) A0 Ai (Bz QM Q) (Ez QM Q) d0 di f1 f2 f3 f4
    g1 g2 g3 g4 k n y hn hlo hhi b
  have hn' : ∀ a, y a = ∑ a', Polynomial.toLaurent (c a') * gLaurent QM.T Q a' a := by
    intro a
    rw [hn a]
    exact Finset.sum_congr rfl fun a' _ => by rw [hc a']; rfl
  -- evaluation of polynomials at `T = ζ^s`
  have hev : ∀ (s : ℕ) (p : Polynomial (Fp m₁ m₂ m₃)),
      QC2.evS Q s (Polynomial.toLaurent p) = p.eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ))) :=
    fun s p => Circle.QC.evL_toLaurent (QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) p
  have hys : ∀ (s : ℕ) (a : Idx m₁ m₂ m₃), QC2.evS Q s (y a) =
      QC2.evS Q s (QC2.gvec QM Q
        (fun a' => (c a').eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)))) a) := by
    intro s a
    rw [hn' a]
    simp only [QC2.gvec, map_sum, map_mul, QC2.evS_C, hev]
  -- step 4: the kernel equation over `ℂ(P)[T, T⁻¹]`
  have hyH : (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (y a)) ∈
      QC2.substSpan (QC2.psiK QM Q hG) (Hgen QM.T) :=
    Submodule.span_mono (Set.image_mono h𝒱) hy
  have hker : ∀ v, ∑ w, QC2.Wl QM Q v w * y w = 0 := by
    intro v
    apply IsFractionRing.injective (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
    rw [map_zero, map_sum]
    simpa only [map_mul] using QC2.ker_substSpan QM Q hG hyH v
  have hrel : ∀ s : ℕ, ∀ i j : Fin 3,
      listSum j (fun a => QC2.evS Q s (QC2.gvec QM Q QC2.pvec a)) *
        listSum i (fun a => QC2.evS Q s (QC2.gvec QM Q
          (fun a' => (c a').eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)))) a)) =
      listSum i (fun a => QC2.evS Q s (QC2.gvec QM Q QC2.pvec a)) *
        listSum j (fun a => QC2.evS Q s (QC2.gvec QM Q
          (fun a' => (c a').eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)))) a)) := by
    intro s i j
    refine QC2.jform_kernel _ _ (fun v => ?_) (QC2.exists_arc_QM QM) j i
    have := congrArg (QC2.evS Q s) (hker v)
    simp only [map_sum, map_mul, QC2.evS_Wl, map_zero, hys s] at this
    exact this
  -- step 5: Q22
  obtain ⟨g, hg⟩ := hshort Q hadm hQ0 c
    (fun a => le_trans (by exact_mod_cast hcdeg a) hk) (fun s _ i j _ => by
      have h := hrel s i j
      simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, QC2.listSum_evS_gvec] at h
      dsimp only
      have e : ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          algebraMap ℂ (Fp m₁ m₂ m₃) (hVec QM.T Q s a) *
            algebraMap _ (Fp m₁ m₂ m₃) (MvPolynomial.X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ) =
          ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
            algebraMap ℂ (Fp m₁ m₂ m₃) (hVec QM.T Q s a) * QC2.pvec a := fun l => rfl
      rw [e i, e j]
      linear_combination h)
  refine ⟨Polynomial.toLaurent g, fun a => ?_⟩
  rw [hn' a]
  simp only [QC2.gvec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [hg a', map_mul, Polynomial.toLaurent_C]
  exact mul_assoc _ _ _

end Circle.QSect
