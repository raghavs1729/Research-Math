import P.QA.PcovJ
import P.QA.DegLem

/-!
# QA/PcovDeg — `𝒫(cJ + τ₀)` is a polynomial of degree at most `2ν` in `c` (the pole order of `lem:w3-weights`)

w3-second.tex l.372–378: `ℒ_{cJ+τ₀} = c 𝒥(δ) + ℒ_{τ₀}(δ)` and `𝒥(δ)` has rank at most `2ν` ("the rank on a pure
tensor"). Here, over the generic polynomial ring: `det X⁽⁰⁾ · 𝒥 = (u ⊗ I)ᵀ (𝔐 F) (E (u ⊗ I))` through a space of
dimension `2ν` (`QA/PureRank`, `QA/PcovJ`), so `det X⁽⁰⁾^q · det (Uᵀ (c𝒥 + ℒ₀) W)` has degree at most `2ν` in `c`
(`QA.natDegree_det_add_mul_le`); `det X⁽⁰⁾ ≠ 0` (its constant term is `x̄₀^ν`), and the ring is a domain.
The statement is `DegJ (Pcov ..) (2 * 2 ^ n₀)` written out (`DegJ` lives in `QA/PoleAlg.lean`).
-/

open Matrix Polynomial Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ n₀ q : ℕ}

theorem det_Xi_ne_zero {R : Type*} [CommRing R] [IsDomain R] (il : Fin n₀ → Fin 3)
    (k : PIn n₀ q → Idx m₁ m₂ m₃ → R) (h : bar 0 (k (Sum.inl ())) ≠ 0) : det (Xi il k 0) ≠ 0 := by
  intro hd
  have hM : (Xi il k 0).map (eval 0) = bar 0 (k (Sum.inl ())) • (1 : Matrix (Ax n₀) (Ax n₀) R) := by
    ext e e'
    simp [Xi, Matrix.one_apply, Polynomial.eval_finsetSum]
    split_ifs <;> simp
  have h2 := congrArg (eval 0) hd
  rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, coe_evalRingHom, hM, det_smul, det_one,
    mul_one, eval_zero] at h2
  exact pow_ne_zero _ h h2

theorem Lmat_add {S : Type*} [CommRing S] (il : Fin n₀ → Fin 3)
    (τ τ' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → S) (k : PIn n₀ q → Idx m₁ m₂ m₃ → S) :
    Lmat il (fun a b d => τ a b d + τ' a b d) k = Lmat il τ k + Lmat il τ' k := by
  have e : ∀ x, (ctrS (fun a b d => τ a b d + τ' a b d) x).map C = (ctrS τ x).map C + (ctrS τ' x).map C :=
    fun x => by
      refine Matrix.ext fun v w => ?_
      simp only [ctrS, Matrix.map_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib, map_add]
  simp only [Lmat, e, Matrix.add_kronecker, smul_add, Finset.sum_add_distrib]
  abel

/-- the generic ring -/
abbrev GR (m₁ m₂ m₃ n₀ q : ℕ) := MvPolynomial (CVar (Idx m₁ m₂ m₃) (PIn n₀ q)) ℂ

/-- the generic form and inputs -/
def τh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q :=
  fun a b d => MvPolynomial.X (Sum.inl (a, b, d))

def kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q := fun c u => MvPolynomial.X (Sum.inr (c, u))

theorem bar_kh_ne_zero (h0 : 0 < m₁) : bar 0 ((kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q) (Sum.inl ())) ≠ 0 := by
  intro h
  have h2 := congrArg (MvPolynomial.aeval (R := ℂ) (S₁ := ℂ)
    (fun v : CVar (Idx m₁ m₂ m₃) (PIn n₀ q) => if v = Sum.inr (Sum.inl (), Sum.inl ⟨0, h0⟩) then 1 else 0)) h
  simp only [bar, kh, map_sum, apply_ite (MvPolynomial.aeval _), MvPolynomial.aeval_X, map_zero] at h2
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_eq_single ⟨0, h0⟩] at h2
  · simp [lst] at h2
  · intro i _ hi
    simp [lst, hi]
  · simp

/-- the two coefficient matrices over `GR[δ]` -/
def Am (il : Fin n₀ → Fin 3) : Matrix (Fin q) (Fin q) (GR m₁ m₂ m₃ n₀ q)[X] :=
  ((Umat 0 (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)).map C)ᵀ * Lmat il (τh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q) (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q) * (Umat 1 (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)).map C

def Bm (il : Fin n₀ → Fin 3) : Matrix (Fin q) (Fin q) (GR m₁ m₂ m₃ n₀ q)[X] :=
  ((Umat 0 (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)).map C)ᵀ * Lmat il (JR _) (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q) * (Umat 1 (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)).map C

/-- `det (A + c B)` -/
def Edet (il : Fin n₀ → Fin 3) : (GR m₁ m₂ m₃ n₀ q)[X][X] :=
  det ((Am (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il).map C + (X : (GR m₁ m₂ m₃ n₀ q)[X][X]) • (Bm il).map C)

theorem natDegree_Edet (h0 : 0 < m₁) (il : Fin n₀ → Fin 3) :
    natDegree (Edet (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il) ≤ 2 * 2 ^ n₀ := by
  obtain ⟨d, hdd⟩ : ∃ d, d = det (Xi il (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q) 0) := ⟨_, rfl⟩
  have hd : d ≠ 0 := hdd ▸ det_Xi_ne_zero il _ (bar_kh_ne_zero h0)
  have hM := det_smul_Mf (Xi il (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)) (commute_Xi il _)
  rw [← hdd] at hM
  set P := ((Umat 0 (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)).map C)ᵀ * (Uinc (GR m₁ m₂ m₃ n₀ q) m₁ m₂ m₃ n₀)ᵀ * Mf (Xi il (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)) *
    Ff (GR m₁ m₂ m₃ n₀ q)[X] n₀
  set Q := Ef (Xi il (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)) * Uinc (GR m₁ m₂ m₃ n₀ q) m₁ m₂ m₃ n₀ * (Umat 1 (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)).map C
  have hfac : d • Bm (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il = P * Q := by
    have hM' := fun Z : Matrix (Fin 3 × Ax n₀) (Fin q) (GR m₁ m₂ m₃ n₀ q)[X] => congrArg (fun M => M * Z) hM
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at hM'
    rw [Bm, Lmat_JR]
    simp only [P, Q, Matrix.mul_assoc, ← hM', Matrix.mul_smul]
  have hE : C (d ^ q) * Edet (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il =
      det ((d • Am (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il).map C +
        (X : (GR m₁ m₂ m₃ n₀ q)[X][X]) • (P * Q).map C) := by
    have e : (d • Am (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il).map C +
        (X : (GR m₁ m₂ m₃ n₀ q)[X][X]) • (d • Bm il).map C =
        C d • ((Am il).map C + (X : (GR m₁ m₂ m₃ n₀ q)[X][X]) • (Bm il).map C) := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul, map_mul]
      ring_nf
    rw [← hfac, e, det_smul, Fintype.card_fin, C_pow, Edet]
  have h1 := QA.natDegree_det_add_mul_le (d • Am (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il) P Q
  rw [← hE, natDegree_C_mul (pow_ne_zero _ hd)] at h1
  refine h1.trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_fun]

/-- **`DegJ (Pcov ..) (2ν)`**, written out -/
theorem degJ_Pcov (h0 : 0 < m₁) (il : Fin n₀ → Fin 3) (b : ℕ) :
    ∃ ps : Fin (2 * 2 ^ n₀ + 1) → MvPolynomial (CVar (Idx m₁ m₂ m₃) (PIn n₀ q)) ℂ,
      ∀ (c : ℂ) (τ₀ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (k : PIn n₀ q → Idx m₁ m₂ m₃ → ℂ),
        Ev (Pcov m₁ m₂ m₃ il q b) (fun a b d => c * Jform a b d + τ₀ a b d) k =
          ∑ j : Fin (2 * 2 ^ n₀ + 1), c ^ (j : ℕ) * Ev (ps j) τ₀ k := by
  refine ⟨fun j => ((Edet (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il).coeff j).coeff b, fun c τ₀ k => ?_⟩
  set φ : GR m₁ m₂ m₃ n₀ q →+* ℂ :=
    (MvPolynomial.aeval (Sum.elim (fun t => τ₀ t.1 t.2.1 t.2.2) fun c => k c.1 c.2) :
      GR m₁ m₂ m₃ n₀ q →ₐ[ℂ] ℂ).toRingHom with hφ
  have hτ : (fun a b d => φ (τh a b d)) = τ₀ := by funext a b d; simp [φ, τh]
  have hk : (fun c u => φ (kh c u)) = k := by funext c u; simp [φ, kh]
  have hJ : (fun a b d => φ (JR (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (GR m₁ m₂ m₃ n₀ q) a b d)) = JR ℂ := by funext a b d; simp [JR]
  have hU : ∀ σ, ((Umat σ (kh : PIn n₀ q → Idx m₁ m₂ m₃ → GR m₁ m₂ m₃ n₀ q)).map C).map (mapRingHom φ) =
      (Umat σ k).map C := by
    intro σ; ext; simp [Umat, φ, kh]
  have hA : (Am (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il).map (mapRingHom φ) =
      ((Umat 0 k).map C)ᵀ * Lmat il τ₀ k * (Umat 1 k).map C := by
    rw [Am, Matrix.map_mul, Matrix.map_mul, transpose_map, hU, hU, ← Lmat_map, hτ, hk]
  have hB : (Bm (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il).map (mapRingHom φ) =
      ((Umat 0 k).map C)ᵀ * Lmat il (JR ℂ) k * (Umat 1 k).map C := by
    rw [Bm, Matrix.map_mul, Matrix.map_mul, transpose_map, hU, hU, ← Lmat_map, hJ, hk]
  have hLc : Lmat il (fun a b d => c * Jform a b d + τ₀ a b d) k = C c • Lmat il (JR ℂ) k + Lmat il τ₀ k := by
    rw [Lmat_add il (fun a b d => c * Jform a b d) τ₀ k]
    congr 1
    rw [show (fun a b d => c * Jform a b d) = c • (JR ℂ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) by
      funext a b d; simp [Jform_eq_JR], Lmat_smul]
  set ψ := eval₂RingHom (mapRingHom φ) (C c)
  have hψ : ψ (Edet (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il) =
      det (((Umat 0 k).map C)ᵀ * Lmat il (fun a b d => c * Jform a b d + τ₀ a b d) k * (Umat 1 k).map C) := by
    refine (RingHom.map_det (n := Fin q) (R := (GR m₁ m₂ m₃ n₀ q)[X][X]) (S := ℂ[X]) ψ _).trans ?_
    rw [RingHom.mapMatrix_apply]
    have e : ((Am (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (q := q) il).map C +
        (X : (GR m₁ m₂ m₃ n₀ q)[X][X]) • (Bm il).map C).map ψ =
        (Am il).map (mapRingHom φ) + C c • (Bm il).map (mapRingHom φ) := by
      ext i j : 2
      simp [ψ, mul_comm]
    rw [e, hA, hB, hLc]
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    abel
  rw [ev_Pcov, Pval, ← hψ]
  simp only [ψ, coe_eval₂RingHom]
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (natDegree_Edet h0 il)), finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← C_pow, coeff_mul_C, coe_mapRingHom, coeff_map, mul_comm]
  rfl

end Fuchs
