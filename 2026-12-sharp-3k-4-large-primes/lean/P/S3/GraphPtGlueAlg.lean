import P.S3.GraphPtGlueDefs
import P.S3.Principal
import P.Claim4.Alt

/-!
# S3/GraphPtGlueAlg — the glue of the seed: algebra

* `exists_J`: a nonsingular principal block of `ω` of size `rank ω` (skewness of `τ_z`).
* `presentation_exists`: every orbit polynomial has a presentation `D · Q = N` with `D ≠ 0`.
* `two_roots`: the pigeonhole on `c`: if `∏_{u ∈ O} ((a + c b) − (A_u + c B_u)) = 0` for more than `|O|` values of
  `c`, then `a = A_u` and `b = B_u` for one `u ∈ O`.
* `betaF_add_mul`, `polyKernel_add_mul`: linearity in the field.
* `orbitFinset_eq`.
-/

open Circle

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem omegaGen_skew (T : Trio m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) : omegaGen T b a = -omegaGen T a b := by
  simp only [omegaGen, contract, Trio.tauZ]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [c4_altExtend_swap23]; ring

theorem exists_J (T : Trio m₁ m₂ m₃) : ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
    (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 := by
  obtain ⟨J, hJ, hdet⟩ := S3.exists_principal_det_ne_zero (omegaGen T) (omegaGen_skew T)
  exact ⟨J, hJ, hdet⟩

/-- every orbit polynomial has a presentation -/
theorem presentation_exists {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (u : Fin ED.n)
    (Y : Idx m₁ m₂ m₃ → R) (hY : PolyKernelField T Y) :
    ∃ (Q : Polynomial K) (D : R) (N : Polynomial R), D ≠ 0 ∧
      Q.map (algebraMap K Kb) = ∏ u' ∈ orbitFinset ED u,
        (Polynomial.X - Polynomial.C (ED.lam u' (toBar fun a => algebraMap _ K (Y a)))) ∧
      N.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q := by
  obtain ⟨J, hJ, hdet⟩ := exists_J T
  obtain ⟨Q, hQ⟩ := orbitPoly_exists ED hd J hJ hdet u hY
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) Q
  refine ⟨Q, b, IsLocalization.integerNormalization (nonZeroDivisors R) Q, nonZeroDivisors.ne_zero hbM, hQ, ?_⟩
  rw [hb, Algebra.smul_def]
  rfl

/-- the pigeonhole on `c` -/
theorem two_roots {n : ℕ} (O : Finset (Fin n)) (S : Finset ℕ) (hS : O.card < S.card) (a b : ℂ)
    (A B : Fin n → ℂ) (h : ∀ c ∈ S, ∏ u ∈ O, ((a + (c : ℂ) * b) - (A u + (c : ℂ) * B u)) = 0) :
    ∃ u ∈ O, a = A u ∧ b = B u := by
  have h1 : ∀ c ∈ S, ∃ u ∈ O, (a + (c : ℂ) * b) - (A u + (c : ℂ) * B u) = 0 := fun c hc =>
    Finset.prod_eq_zero_iff.1 (h c hc)
  obtain ⟨c₀, hc₀⟩ : S.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hS)
  obtain ⟨u₀, -, -⟩ := h1 c₀ hc₀
  haveI : Inhabited (Fin n) := ⟨u₀⟩
  choose! f hfO hf using h1
  obtain ⟨c, hc, c', hc', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hS hfO
  have e1 := hf c hc
  have e2 := hf c' hc'
  rw [← heq] at e2
  have hcc : (c : ℂ) - (c' : ℂ) ≠ 0 := sub_ne_zero.2 (fun h => hne (Nat.cast_injective h))
  have hb : b = B (f c) := by
    have : ((c : ℂ) - (c' : ℂ)) * (b - B (f c)) = 0 := by linear_combination e1 - e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hcc)
  refine ⟨f c, hfO c hc, ?_, hb⟩
  rw [hb] at e1
  linear_combination e1

theorem betaF_add_mul (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3)
    (g g' : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) :
    betaF T G t v w i (fun a => g a + c * g' a) = betaF T G t v w i g + c * betaF T G t v w i g' := by
  have e : Zt T (-t) (fun a => g a + c * g' a) = Zt T (-t) g + c • Zt T (-t) g' := by
    funext a; simp only [Zt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1 := (nuL G t v).map_add (Zt T (-t) g) (c • Zt T (-t) g')
  rw [(nuL G t v).map_smul] at h1
  simp only [nuL_apply] at h1
  simp only [betaF, e, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem polyKernel_add_mul {T : Trio m₁ m₂ m₃} {Y Ys : Idx m₁ m₂ m₃ → R} (hY : PolyKernelField T Y)
    (hYs : PolyKernelField T Ys) (c : ℂ) :
    PolyKernelField T (fun a => Y a + MvPolynomial.C c * Ys a) := by
  have e : (fun a => algebraMap R K (Y a + MvPolynomial.C c * Ys a)) =
      (fun a => algebraMap R K (Y a)) + algebraMap R K (MvPolynomial.C c) • (fun a => algebraMap R K (Ys a)) := by
    funext a; simp only [map_add, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  show _ ∈ Hgen T
  rw [e]
  exact (Hgen T).add_mem hY ((Hgen T).smul_mem _ hYs)

theorem orbitFinset_eq {T : Trio m₁ m₂ m₃} {ED : EigenData T} {u s : Fin ED.n} (h : u ∈ orbitFinset ED s) :
    orbitFinset ED u = orbitFinset ED s := by
  have hu : u ∈ orbitSet ED s := by rw [← coe_orbitFinset]; exact h
  ext x
  have e1 : x ∈ orbitFinset ED u ↔ x ∈ orbitSet ED u := by rw [← coe_orbitFinset]; exact Iff.rfl
  have e2 : x ∈ orbitFinset ED s ↔ x ∈ orbitSet ED s := by rw [← coe_orbitFinset]; exact Iff.rfl
  rw [e1, e2]
  exact ⟨fun hx => orbit_trans hu hx, fun hx => orbit_trans (orbit_symm hu) hx⟩

end S3.GPt
