import P.S3.GraphPtSeedCut
import P.S3.GraphPtSeedB1
import P.S3.GraphPtOrbit
import P.S3.GraphPtSeedSelA

/-!
# S3/GraphPtSeedSelB — the algebra for `SeedSelAt`

* `exists_minor`: a principal block `J` of `ω` with `|J| = rank ω`, `det ω_J ≠ 0`, and a polynomial
  `E = z^m det ω_J ≠ 0`.
* `exists_orbit_data`: for a polynomial kernel field, presentations `D_O Q_O = N_O` of the orbit polynomials over
  the set of orbits, whose product with exponents `2 d_O` is a presentation of `∏_s (X − λ_s)^{2 d_s}`.
* `presentation_unique`: two presentations of the same orbit polynomial: `D₁ N₂ = D₂ N₁`.
-/

open Circle Polynomial

noncomputable section

namespace S3.GPt

open S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem exists_minor (T : Trio m₁ m₂ m₃) :
    ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
      (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 ∧
      ∃ (E : R) (m : ℕ), E ≠ 0 ∧ algebraMap R K E =
        (genPt (none : ZX m₁ m₂ m₃) : K) ^ m * (Matrix.of fun a b : J => omegaGen T a.1 b.1).det := by
  classical
  obtain ⟨J, hJ, hdet⟩ := exists_principal_det_ne_zero (omegaGen T) (fun a b => by
    show ∑ u, genPt (some u) * T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K) u b a =
      -∑ u, genPt (some u) * T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K) u a b
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Trio.tauZ, altExtend_swap23]; ring)
  have hdet' : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := hdet
  have hz : algebraMap R K (MvPolynomial.X none) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R K)]
    exact MvPolynomial.X_ne_zero _
  have hx : algebraMap R K (MvPolynomial.X none) = (genPt (none : ZX m₁ m₂ m₃) : K) := rfl
  set MP : Matrix J J R := Matrix.of fun a b => ∑ u, MvPolynomial.X (some u) * tauP T u a.1 b.1 with hMP
  have hM : (algebraMap R K).mapMatrix MP =
      ((genPt (none : ZX m₁ m₂ m₃) : K) ^ expBound T) • Matrix.of fun a b : J => omegaGen T a.1 b.1 := by
    refine Matrix.ext fun a b => ?_
    show algebraMap R K (MP a b) = (genPt (none : ZX m₁ m₂ m₃) : K) ^ expBound T * omegaGen T a.1 b.1
    rw [hMP, Matrix.of_apply, map_sum, omegaGen, Circle.contract, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, tauP_map T (algebraMap R K) hz]
    simp only [genPt]
    ring
  have h1 : algebraMap R K MP.det = (genPt (none : ZX m₁ m₂ m₃) : K) ^ (expBound T * J.card) *
      (Matrix.of fun a b : J => omegaGen T a.1 b.1).det := by
    rw [RingHom.map_det, hM, Matrix.det_smul, Fintype.card_coe, ← pow_mul]
  refine ⟨J, hJ, hdet', MP.det, _, ?_, h1⟩
  intro h0
  rw [h0, map_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ (hx ▸ hz)) hdet' h1.symm

theorem mem_orbitFinset {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s u : Fin ED.n) :
    u ∈ orbitFinset ED s ↔ u ∈ orbitSet ED s := by
  rw [← coe_orbitFinset]; exact Finset.mem_coe.symm

theorem exists_orbit_data {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s)
    (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (Y : Idx m₁ m₂ m₃ → R) (hY : PolyKernelField T Y) :
    ∃ (𝒪 : Finset (Finset (Fin ED.n))) (QO : Finset (Fin ED.n) → Polynomial K) (DO : Finset (Fin ED.n) → R)
      (NO : Finset (Fin ED.n) → Polynomial R) (e : Finset (Fin ED.n) → ℕ),
      (∀ O ∈ 𝒪, ∃ u, O = orbitFinset ED u ∧ DO O ≠ 0 ∧
        (QO O).map (algebraMap K Kb) =
          ∏ u' ∈ O, (X - C (ED.lam u' (toBar fun a => algebraMap _ K (Y a)))) ∧
        (NO O).map (algebraMap _ K) = C (algebraMap _ K (DO O)) * QO O) ∧
      ((∏ O ∈ 𝒪, NO O ^ e O).map (algebraMap R K)).map (algebraMap K Kb) =
        C (algebraMap K Kb (algebraMap R K (∏ O ∈ 𝒪, DO O ^ e O))) *
          ∏ s, (X - C (ED.lam s (toBar fun a => algebraMap _ K (Y a)))) ^ (2 * ED.d s) := by
  classical
  have hex : ∀ s, ∃ (Q : Polynomial K) (D : R) (N : Polynomial R), D ≠ 0 ∧
      Q.map (algebraMap K Kb) =
        ∏ u' ∈ orbitFinset ED s, (X - C (ED.lam u' (toBar fun a => algebraMap _ K (Y a)))) ∧
      N.map (algebraMap _ K) = C (algebraMap _ K D) * Q := fun s => by
    obtain ⟨Q, hQ⟩ := orbitPoly_exists ED hd J hJ hdet s hY
    obtain ⟨D, N, hD, hN⟩ : ∃ (D : R) (N : Polynomial R), D ≠ 0 ∧
        N.map (algebraMap R K) = C (algebraMap R K D) * Q := exists_clear Q
    exact ⟨Q, D, N, hD, hQ, hN⟩
  choose Q D N hD hQ hN using hex
  have hrefl : ∀ s, s ∈ orbitFinset ED s := fun s => (mem_orbitFinset ED s s).2 (mem_orbitSet_self ED s)
  have heq : ∀ s u, u ∈ orbitFinset ED s → orbitFinset ED u = orbitFinset ED s := by
    intro s u hu
    have hu' := (mem_orbitFinset ED s u).1 hu
    ext v
    rw [mem_orbitFinset, mem_orbitFinset]
    exact ⟨fun hv => orbit_trans hu' hv, fun hv => orbit_trans (orbit_symm hu') hv⟩
  set QO : Finset (Fin ED.n) → Polynomial K :=
    fun O => if h : ∃ s, orbitFinset ED s = O then Q h.choose else 1 with hQO
  set DO : Finset (Fin ED.n) → R :=
    fun O => if h : ∃ s, orbitFinset ED s = O then D h.choose else 1 with hDO
  set NO : Finset (Fin ED.n) → Polynomial R :=
    fun O => if h : ∃ s, orbitFinset ED s = O then N h.choose else 1 with hNO
  set e : Finset (Fin ED.n) → ℕ :=
    fun O => if h : ∃ s, orbitFinset ED s = O then 2 * ED.d h.choose else 0 with he
  refine ⟨Finset.univ.image (orbitFinset ED), QO, DO, NO, e, ?_, ?_⟩
  · intro O hO
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hO
    have h : ∃ s', orbitFinset ED s' = orbitFinset ED s := ⟨s, rfl⟩
    refine ⟨h.choose, h.choose_spec.symm, ?_, ?_, ?_⟩
    · rw [hDO]; simp only [dite_eq_left h]; exact hD _
    · rw [hQO]; simp only [dite_eq_left h]; rw [hQ, h.choose_spec]
    · rw [hNO, hDO, hQO]; simp only [dite_eq_left h]; exact hN _
  · have key : ∀ O ∈ Finset.univ.image (orbitFinset ED),
        ((NO O ^ e O).map (algebraMap R K)).map (algebraMap K Kb) =
          C (algebraMap K Kb (algebraMap R K (DO O ^ e O))) *
            ∏ u ∈ O, (X - C (ED.lam u (toBar fun a => algebraMap _ K (Y a)))) ^ (2 * ED.d u) := by
      intro O hO
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hO
      have h : ∃ s', orbitFinset ED s' = orbitFinset ED s := ⟨s, rfl⟩
      have hs' := h.choose_spec
      rw [hNO, hDO, he]
      simp only [dite_eq_left h]
      rw [Polynomial.map_pow, Polynomial.map_pow, hN, Polynomial.map_mul, Polynomial.map_C, hQ, mul_pow,
        map_pow, map_pow, map_pow, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr hs' fun u hu => ?_
      rw [d_orbitSet ED hd J hJ hdet ((mem_orbitFinset ED _ u).1 (hs' ▸ hu))]
    rw [Polynomial.map_prod, Polynomial.map_prod, Finset.prod_congr rfl key, Finset.prod_mul_distrib,
      prod_classes (orbitFinset ED) hrefl heq
        (fun u => (X - C (ED.lam u (toBar fun a => algebraMap _ K (Y a)))) ^ (2 * ED.d u)),
      map_prod, map_prod, map_prod]

/-- two presentations of the same polynomial over `K̄` -/
theorem presentation_unique {P : Polynomial Kb} {Q₁ Q₂ : Polynomial K} {D₁ D₂ : R} {N₁ N₂ : Polynomial R}
    (hQ₁ : Q₁.map (algebraMap K Kb) = P) (hQ₂ : Q₂.map (algebraMap K Kb) = P)
    (hN₁ : N₁.map (algebraMap _ K) = C (algebraMap _ K D₁) * Q₁)
    (hN₂ : N₂.map (algebraMap _ K) = C (algebraMap _ K D₂) * Q₂) :
    C D₁ * N₂ = C D₂ * N₁ := by
  have hQ : Q₁ = Q₂ := Polynomial.map_injective _ (algebraMap K Kb).injective (hQ₁.trans hQ₂.symm)
  apply Polynomial.map_injective _ (IsFractionRing.injective R K)
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, hN₁, hN₂, hQ]
  ring

end S3.GPt
