import P.S45.DualAlg
import P.Circle.ActiveStatements
import Mathlib.RingTheory.Derivation.Lie

/-!
# S45/DualPotential — B4.6, corrected, from B4.3, B4.4 (i) and the submersion property

**Finding.** The source's `R_i(p) = b_i⁻¹ dn_i(p − α_i(p) x_i)` (activepotential.md l.60–68) is the
differential of the covector `n_i` *evaluated on* the vector `q = p − α_i(p) x_i`: a covector in the velocity
of `n_i`. So `L_i = {p : Σ_a ∂_b(n_i(a)) q_a = 0 for all b}`. `potentialKer` uses the derivative
of `n_i` *along* `q`, `Σ_b q_b ∂_b(n_i(a)) = 0`. That space contains `L_i`, with equality only if a diagonal
block of the inverse Hessian is nondegenerate, which the source does not claim. `potKer` is the source's space.

`dualPotential_of` proves B4.6 for `potKer`. Hypotheses: an `ActiveForm` (B4.3), `S ≠ 0` and
`α_i = d_i log S` (B4.4), and `Submersive`, that `x ↦ (n_1, n_2, n_3)` is a submersion onto the product of the
images (l.21–23, 41–55: read off on the graph chart; an input here).
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- a derivation of `K̄` killing `ℂ[z, x]` is zero -/
theorem derivation_eq_zero (E : Derivation ℂ 𝕂 𝕂)
    (h : ∀ f : MvPolynomial (ZX m₁ m₂ m₃) ℂ, E (algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap _ _ f)) = 0) :
    E = 0 := by
  have hK : ∀ c : Kzx m₁ m₂ m₃, E (algebraMap (Kzx m₁ m₂ m₃) 𝕂 c) = 0 := by
    intro c
    obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
    set F := algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap _ _ f)
    set H := algebraMap (Kzx m₁ m₂ m₃) 𝕂 (algebraMap _ _ g)
    have hH : H ≠ 0 := by
      intro h0
      have h1 := (map_eq_zero (algebraMap (Kzx m₁ m₂ m₃) 𝕂)).1 h0
      exact nonZeroDivisors.ne_zero hg (IsFractionRing.injective _ (Kzx m₁ m₂ m₃) (by rw [h1, map_zero]))
    rw [map_div₀]
    have h1 : E (F / H * H) = 0 := by rw [div_mul_cancel₀ _ hH]; exact h f
    rw [Derivation.leibniz, h g, smul_zero, zero_add, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hH
  let E' : Derivation (Kzx m₁ m₂ m₃) 𝕂 𝕂 := Derivation.mk'
    { toFun := E
      map_add' := map_add E
      map_smul' := fun c y => by
        rw [Algebra.smul_def, Derivation.leibniz, hK, smul_zero, add_zero, RingHom.id_apply,
          Algebra.smul_def (R := Kzx m₁ m₂ m₃), smul_eq_mul] } (fun a b => E.leibniz a b)
  ext y
  have hy : IsIntegral (Kzx m₁ m₂ m₃) y := Algebra.IsIntegral.isIntegral y
  have h1 := E'.map_aeval (minpoly (Kzx m₁ m₂ m₃) y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  have hs := (minpoly.irreducible hy).separable
  exact (mul_eq_zero.1 h1.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval _ y))

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem pd_comm (hDx : PdExt Dx) (a b : Idx m₁ m₂ m₃) (c : 𝕂) : Dx a (Dx b c) = Dx b (Dx a c) := by
  have h : ⁅Dx a, Dx b⁆ = 0 := by
    apply derivation_eq_zero
    intro f
    rw [Derivation.commutator_apply, hDx, hDx, hDx, hDx, MvPolynomial.pderiv_comm, sub_self]
  have h1 := DFunLike.congr_fun h c
  rw [Derivation.commutator_apply] at h1
  exact sub_eq_zero.1 h1

theorem pd_x (hDx : PdExt Dx) (a b : Idx m₁ m₂ m₃) : Dx b (xBar a) = if a = b then 1 else 0 := by
  classical
  have h := hDx b (MvPolynomial.X (some a))
  refine h.trans ?_
  rw [MvPolynomial.pderiv_X]
  by_cases hab : a = b
  · subst hab; simp
  · have : (some a : ZX m₁ m₂ m₃) ≠ some b := fun h => hab (Option.some_injective _ h)
    simp [hab]

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s : Fin ED.n}

/-- the source's `L_i = ker R_i` -/
def potKer (AF : ActiveForm ED Δ Dx s) (i : Fin 3) : Set (Idx m₁ m₂ m₃ → 𝕂) :=
  {p | p = listPart i p ∧
    let q := p - (∑ a, alphaLog 𝕂 T AF.nv i a * p a) • listPart i (fun a => xBar a)
    ∀ b, ∑ a, Dx b (AF.nv i a) * q a = 0}

/-- `x ↦ (n_1, n_2, n_3)` is a submersion onto the product of its images -/
def Submersive (AF : ActiveForm ED Δ Dx s) : Prop :=
  ∀ w : Fin 3 → Idx m₁ m₂ m₃ → 𝕂, (∀ b, ∑ i, ∑ a, Dx b (AF.nv i a) * w i a = 0) →
    ∀ i b, ∑ a, Dx b (AF.nv i a) * w i a = 0

theorem nv_off (AF : ActiveForm ED Δ Dx s) (i : Fin 3) (a : Idx m₁ m₂ m₃) (h : listOf a ≠ i) :
    AF.nv i a = 0 := (AF.conormal i).2.1 a h

theorem sum_filter_nv (AF : ActiveForm ED Δ Dx s) (i : Fin 3) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), AF.nv i a * xF 𝕂 T a =
      ∑ a, AF.nv i a * xBar a := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : listOf a = i
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h, nv_off AF i a h, zero_mul]

/-- the data of the differential algebra for an active form -/
def logData (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv)) :
    LogData Dx (listOf : Idx m₁ m₂ m₃ → Fin 3) where
  x := xBar
  n := AF.nv
  ρ := AF.ρ
  e := AF.e
  hcomm := pd_comm hDx
  hx := pd_x hDx
  n_off := nv_off AF
  n_e := AF.normed
  s_ne := fun i => by
    have h := right_ne_zero_of_mul hS
    rw [← sum_filter_nv]
    exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  ρ_ne := AF.ρ_ne
  hlog := fun a => by
    have h1 : Sval 𝕂 T AF.ρ AF.nv = AF.ρ * ∏ i, ∑ a, AF.nv i a * xBar a := by
      simp only [Sval, sum_filter_nv]
    rw [← h1, ← hlog (listOf a) a rfl]
    congr 1
    rw [Finset.sum_eq_single (listOf a) (fun i _ hi => by
      rw [nv_off AF i a hi.symm, zero_div]) (by simp), alphaLog, sum_filter_nv]

theorem indep_of (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hsub : Submersive AF) : (logData hDx AF hS hlog).Indep := by
  classical
  let Q := logData hDx AF hS hlog
  intro w hw i v
  have h1 := hsub w (fun b => by
    have h2 := hw (Pi.single b 1)
    have h3 : ∀ c, dv Dx (Pi.single b 1) c = Dx b c := fun c => by
      rw [dv, Finset.sum_eq_single b (fun b' _ hb => by simp [hb]) (by simp)]; simp
    simp only [LogData.nu, h3] at h2
    exact h2) i
  have : Q.nu i v (w i) = ∑ b, v b * ∑ a, Dx b (AF.nv i a) * w i a := by
    simp only [LogData.nu, dv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
      show v b * Dx b (AF.nv i a) * w i a = _
      ring
  rw [this]
  exact Finset.sum_eq_zero fun b _ => by rw [h1 b, mul_zero]

/-- **B4.6**, tangent form, with the source's `L_i` -/
theorem dualPotential_of (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s)
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hsub : Submersive AF) :
    (∀ g ∈ Gsp ED Δ, ∀ i, listPart i g ∈ potKer AF i) ∧
    (∀ d, (dDir Dx d AF.ρ = 0 ∧ ∀ i a, dDir Dx d (AF.nv i a) = 0) ↔
      ∀ i, listPart i d ∈ potKer AF i) ∧
    ∀ i, ∃ L : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂), (L : Set (Idx m₁ m₂ m₃ → 𝕂)) = potKer AF i ∧
      finrank 𝕂 L + (Matrix.of fun a b : Idx m₁ m₂ m₃ => Dx b (AF.nv i a)).rank =
        (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = i).card := by
  classical
  let Q := logData hDx AF hS hlog
  have hal : ∀ i p, ∑ a, alphaLog 𝕂 T AF.nv i a * p a = Q.al i p := fun i p => by
    rw [LogData.al, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [alphaLog, sum_filter_nv]
    show AF.nv i a / _ * p a = AF.nv i a * p a / _
    rw [div_mul_eq_mul_div]; rfl
  have hxi : ∀ i, listPart i (fun a => xBar a) = Q.xi i := fun i => rfl
  have hlist : ∀ i (p : Idx m₁ m₂ m₃ → 𝕂), p = listPart i p ↔ ∀ a, listOf a ≠ i → p a = 0 := by
    intro i p
    constructor
    · intro h a ha; rw [h]; simp [listPart, ha]
    · intro h; funext a
      by_cases ha : listOf a = i
      · simp [listPart, ha]
      · simp [listPart, ha, h a ha]
  have hL : ∀ i p, p ∈ potKer AF i ↔ p ∈ Q.L i := by
    intro i p
    rw [LogData.mem_L, ← hlist, ← hal, ← hxi]; rfl
  have halp : ∀ i d, Q.al i (listPart i d) = Q.al i d := fun i d => by
    rw [← hal, ← hal]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : listOf a = i
    · simp [listPart, ha]
    · simp [alphaLog, nv_off AF i a ha]
  -- the condition for `listPart i d` in terms of `ν`
  have hnu : ∀ i d, listPart i d ∈ Q.L i ↔ ∀ v, Q.nu i v (d - Q.al i d • Q.x) = 0 := by
    intro i d
    have h1 : ∀ b, ∑ a, Dx b (Q.n i a) * (listPart i d - Q.al i (listPart i d) • Q.xi i) a =
        ∑ a, Dx b (Q.n i a) * (d - Q.al i d • Q.x) a := by
      intro b
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : listOf a = i
      · rw [halp]; simp [listPart, LogData.xi, ha]
      · rw [Q.n_off i a ha]; simp
    rw [LogData.mem_L]
    simp only [h1]
    constructor
    · rintro ⟨-, h⟩ v
      have : Q.nu i v (d - Q.al i d • Q.x) =
          ∑ b, v b * ∑ a, Dx b (Q.n i a) * (d - Q.al i d • Q.x) a := by
        simp only [LogData.nu, dv, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      rw [this]
      exact Finset.sum_eq_zero fun b _ => by rw [h b, mul_zero]
    · intro h
      refine ⟨fun a ha => by simp [listPart, ha], fun b => ?_⟩
      have h2 := h (Pi.single b 1)
      have h3 : ∀ c, dv Dx (Pi.single b 1) c = Dx b c := fun c => by
        rw [dv, Finset.sum_eq_single b (fun b' _ hb => by simp [hb]) (by simp)]; simp
      simpa only [LogData.nu, h3] using h2
  have hI : Q.Indep := indep_of hDx AF hS hlog hsub
  refine ⟨fun g hg i => ?_, fun d => ⟨fun h i => ?_, fun h => ?_⟩, fun i => ⟨Q.L i, ?_, ?_⟩⟩
  · rw [hL, hnu]
    exact Q.of_fibre hI g (fun i a => AF.const_nv g hg i a) i
  · rw [hL, hnu]
    exact Q.of_fibre hI d h.2 i
  · exact Q.fibre_of d fun i => (hnu i d).1 ((hL i _).1 (h i))
  · ext p; exact (hL i p).symm
  · rw [LogData.finrank_L]; exact Q.finrank_W i

end S45

end Circle
