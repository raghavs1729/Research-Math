import P.S3.PolarBMain

/-!
# S3/PolarBFinal — **`PolarIIbH MM.T Rsp`** (B3.14 (iii) for every regular section of `ℂ(s,v,t) ⊗ H`)

General form `polarIIb_gen` (any trio with nonempty lists, a line response, `ScalarTest`); for a matched minimum
`polarIIbH_of` (inputs `S3 : S3Data MM.T`, only `S3.hR`, and the named input `hsc : MM.T.ScalarTest`). Proof outline in `S3/PolarBMain`.
-/

open MvPolynomial Circle Matrix

noncomputable section

namespace S3.PB

open PV PII PI

variable {m₁ m₂ m₃ : ℕ}

local notation "Ks" => Kst m₁ m₂ m₃
local notation "Kv" => Kvt m₁ m₂ m₃

/-- `χ(μ) = det ω_J · charpoly A` when `ω_J A = τ(Y')_J` -/
theorem chiE_eq (T : Trio m₁ m₂ m₃) (Y' : Idx m₁ m₂ m₃ → Ks) (J : Finset (Idx m₁ m₂ m₃)) (A : Matrix J J Ks)
    (hωA : omJ T J * A = Matrix.of fun a b : J => contract (T.tauZ (zsE : Ks)) Y' a.1 b.1) :
    chiE T Y' J = Polynomial.C (omJ T J).det * A.charpoly := by
  have e : (Matrix.of fun a b : J => Polynomial.C (contract (T.tauZ zsE) xsE a.1 b.1) * Polynomial.X -
      Polynomial.C (contract (T.tauZ zsE) Y' a.1 b.1)) = (omJ T J).map Polynomial.C * charmatrix A := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.of_apply, charmatrix, RingHom.mapMatrix_apply, Matrix.mul_sub, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∑ c, (omJ T J).map Polynomial.C a c * (Matrix.scalar J Polynomial.X) c b =
        Polynomial.C (omJ T J a b) * Polynomial.X := by
      rw [Finset.sum_eq_single b (fun c _ hc => by simp [Matrix.scalar_apply, diagonal_apply_ne _ hc])
        (by simp)]
      simp [Matrix.scalar_apply]
    have h2 : ∑ c, (omJ T J).map Polynomial.C a c * A.map Polynomial.C c b =
        Polynomial.C (contract (T.tauZ zsE) Y' a.1 b.1) := by
      have := congrFun (congrFun hωA a) b
      rw [Matrix.of_apply, Matrix.mul_apply] at this
      rw [← this, map_sum]
      simp only [Matrix.map_apply, map_mul]
    rw [h1, h2]
    rfl
  rw [chiE, e, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

/-- **B3.14 (iii) on the generic kernel** -/
theorem polarIIb_gen (T : Trio m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (Rsp₀ : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp₀) (hsc : T.ScalarTest)
    (Rsp : SeparatedResponse m₁ m₂ m₃) : PolarIIbH T Rsp := by
  classical
  intro Y' g hY hg hs
  obtain ⟨hspan, hreg⟩ := hY
  choose yb hyb using hreg
  have hker := Mbar_reduction T (Hgen T) le_rfl Y' hspan yb hyb
  have hsum : ∀ l, listSum l yb = rRespE T Rsp l * g := fun l =>
    regRed_unique (regRed_sum _ _ _ fun a _ => hyb a) (hs l)
  set k : Idx m₁ m₂ m₃ → Kv := g⁻¹ • yb with hkdef
  have hyk : yb = g • k := by rw [hkdef, smul_smul, mul_inv_cancel₀ hg, one_smul]
  have hk : MbK T *ᵥ k = 0 := by
    funext a
    have := hker a
    simp only [Matrix.mulVec, dotProduct, MbK, hkdef, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [show ∑ b, algebraMap _ Kv (Mbar T a b) * (g⁻¹ * yb b) = g⁻¹ * ∑ b, algebraMap _ Kv (Mbar T a b) * yb b
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring, this, mul_zero]
  have hks : ∀ l, listSum l k = rRespE T Rsp l := fun l => by
    rw [hkdef, map_smul, hsum, smul_eq_mul]; field_simp
  obtain ⟨J, hJω, hJd, hω, hJr⟩ := exists_J T hm hsc
  obtain ⟨hidem, hrk⟩ := B0_idem T hm Rsp₀ hR Rsp J hJd hJr k hk hks
  set B0 := (blkA J (MbK T))⁻¹ * blkA J (contract Jform k) with hB0
  set τJ : Matrix J J Ks := fun a b => contract (T.tauZ (zsE : Ks)) Y' a.1 b.1 with hτJ
  set A := (omJ T J)⁻¹ * τJ with hA
  -- `s A = (ω_J/s)⁻¹ τ_J` is regular with reduction `g B₀`
  have hR : MReg ((svE : Ks) • A) (g • B0) := by
    have hW : MReg ((svE : Ks)⁻¹ • omJ T J) (blkA J (MbK T)) := fun a b => by
      have := regRed_omega_div T a.1 b.1
      rw [div_eq_inv_mul] at this
      exact this
    have hinv := mreg_inv hW hJd
    have hτ : MReg τJ (blkA J (contract Jform yb)) := fun a b => regRed_tauY T Y' yb hyb a.1 b.1
    have e1 : (svE : Ks) • A = ((svE : Ks)⁻¹ • omJ T J)⁻¹ * τJ := by
      have : ((svE : Ks)⁻¹ • omJ T J)⁻¹ = (svE : Ks) • (omJ T J)⁻¹ := by
        refine Matrix.inv_eq_left_inv ?_
        rw [smul_mul_smul_comm, mul_inv_cancel₀ svE_ne, one_smul,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hω)]
      rw [this, hA, Matrix.smul_mul]
    have e2 : g • B0 = (blkA J (MbK T))⁻¹ * blkA J (contract Jform yb) := by
      have : blkA J (contract Jform yb) = g • blkA J (contract Jform k) := by
        refine Matrix.ext fun a b => ?_
        simp only [blkA, Matrix.submatrix_apply, Matrix.smul_apply, contract, hyk, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [this, Matrix.mul_smul, hB0]
    rw [e1, e2]
    exact mreg_mul hinv hτ
  obtain ⟨h1, h2⟩ := polar_coeffs A B0 g hR hidem hrk
  have hωA : omJ T J * A = Matrix.of fun a b : J => contract (T.tauZ (zsE : Ks)) Y' a.1 b.1 := by
    rw [hA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hω), Matrix.one_mul]
    rfl
  have hchi : ∀ i, (chiE T Y' J).coeff i / (omJ T J).det = A.charpoly.coeff i := fun i => by
    rw [chiE_eq T Y' J A hωA, Polynomial.coeff_C_mul, mul_div_cancel_left₀ _ hω]
  refine ⟨J, hJω, hω, ?_, fun i hi => ?_, fun i _ => ?_⟩
  · have := Matrix.rank_le_card_height B0
    rw [hrk, Fintype.card_coe] at this
    exact this
  · rw [mul_div_assoc, hchi]
    have := h1 i (by rw [Fintype.card_coe]; exact hi)
    rwa [Fintype.card_coe] at this
  · obtain ⟨g', hg'⟩ := h2 i
    exact ⟨g', by rw [mul_div_assoc, hchi]; exact hg'⟩

/-- **B3.14 (iii) on the generic kernel, for a matched minimum** -/
theorem polarIIbH_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hsc : MM.T.ScalarTest)
    (Rsp : SeparatedResponse m₁ m₂ m₃) : PolarIIbH MM.T Rsp :=
  polarIIb_gen MM.T (exists_arc_of_MM MM) S3.Rsp S3.hR hsc Rsp

end S3.PB
