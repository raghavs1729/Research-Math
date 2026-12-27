import P.S3.DegreeC5Side

/-!
# S3/DegreeC5Frac — `K_T` is the fraction field of the local ring `ℂ[p][s]`; the monic argument (w2-a6 l.942–944)

Proved here (compiles, standard axioms):
* `alg_mem_phi`: `ℂ[T, x] ⊆ φ(ℂ[p][T^±])`; `exists_shift`: `P · T^{εN} ∈ jS(ℂ[p][s])`;
* `frac_surj`, `θ_injective`: `K_T = Frac(θ(ℂ[p][s]))`; `integral_mem`: an element of `K_T` integral over
  `θ(ℂ[p][s])` is in it (`ℂ[p][s]` is a UFD);
* `side_core` (**the monic argument over the local ring**): if `ι f = e_j(μ_t, t ∈ σ)` with every `μ_t` a root of
  `χ(JacX sec)`, and `κ ≤ ε(u − ρ a)` on the support of `sec`, then `f · (T^{−εκ} θ(det g))^j ∈ θ(ℂ[p][s])`.
-/

open Finset Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.O15.C5

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "AA" => Polynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "KTT" => Trio.KT m₁ m₂ m₃
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

theorem eps_cases {ε : ℤ} (hε : ε * ε = 1) : ε = 1 ∨ ε = -1 := by
  have h : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
  rcases mul_eq_zero.1 h with h | h
  · left; omega
  · right; omega

/-- every Laurent polynomial is `jS a / T^{εN}` -/
theorem exists_shift {ε : ℤ} (hε : ε * ε = 1) (P : LP) : ∃ (N : ℕ) (a : AA), P * 𝐓 ((N : ℤ) * ε) = jS ε a := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨N₁, a₁, h₁⟩ := hp
    obtain ⟨N₂, a₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, a₁ * Polynomial.X ^ N₂ + a₂ * Polynomial.X ^ N₁, ?_⟩
    have e1 : (𝐓 (((N₁ + N₂ : ℕ) : ℤ) * ε) : LP) = 𝐓 ((N₁ : ℤ) * ε) * 𝐓 ((N₂ : ℤ) * ε) := by
      rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring
    rw [map_add, map_mul, map_mul, jS_X_pow, jS_X_pow, ← h₁, ← h₂, e1]
    ring
  | C_mul_T n r =>
    rcases eps_cases hε with rfl | rfl
    · refine ⟨n.natAbs, Polynomial.C r * Polynomial.X ^ (n + n.natAbs).toNat, ?_⟩
      rw [map_mul, jS_C, jS_X_pow, mul_assoc, ← LaurentPolynomial.T_add]
      congr 2
      rw [Int.toNat_of_nonneg (by omega)]; ring
    · refine ⟨n.natAbs, Polynomial.C r * Polynomial.X ^ (-n + n.natAbs).toNat, ?_⟩
      rw [map_mul, jS_C, jS_X_pow, mul_assoc, ← LaurentPolynomial.T_add]
      congr 2
      rw [Int.toNat_of_nonneg (by omega)]; ring

section

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

include hne in
/-- `ℂ[T, x] ⊆ φ(ℂ[p][T^±])` -/
theorem alg_mem_phi (r : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ∃ P : LP, phiQ T Q P = algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) KTT r := by
  induction r using MvPolynomial.induction_on with
  | C z =>
    refine ⟨𝐂 (MvPolynomial.C z), ?_⟩
    rw [IK.phi_C, MvPolynomial.aeval_C]; rfl
  | add p q hp hq =>
    obtain ⟨P₁, h₁⟩ := hp
    obtain ⟨P₂, h₂⟩ := hq
    exact ⟨P₁ + P₂, by rw [map_add, map_add, h₁, h₂]⟩
  | mul_X p i hp =>
    obtain ⟨P₁, h₁⟩ := hp
    rcases i with _ | b
    · refine ⟨P₁ * 𝐓 1, ?_⟩
      rw [map_mul, map_mul, h₁, IK.phi_T, zpow_one]; rfl
    · refine ⟨P₁ * Orb.ψc T Q clO (MvPolynomial.X b), ?_⟩
      rw [map_mul, map_mul, h₁, phi_ψc T Q clO hne, Orb.ιK, LaurentPolynomial.eval₂_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rfl

include hne in
theorem θ_injective {ε : ℤ} (hε : ε * ε = 1) : Function.Injective (θ T Q ε) := fun _ _ h =>
  jS_injective hε (phi_injective T Q clO hne h)

include hne in
/-- `K_T` is the field of fractions of `θ(ℂ[p][s])` -/
theorem frac_surj {ε : ℤ} (hε : ε * ε = 1) (z : KTT) : ∃ x y : AA, z = θ T Q ε x / θ T Q ε y := by
  obtain ⟨n, d, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) z
  obtain ⟨Pn, hn⟩ := alg_mem_phi T Q hne n
  obtain ⟨Pd, hd⟩ := alg_mem_phi T Q hne d
  obtain ⟨N₁, a₁, h₁⟩ := exists_shift hε Pn
  obtain ⟨N₂, a₂, h₂⟩ := exists_shift hε Pd
  have e₁ : θ T Q ε a₁ = algebraMap _ KTT n * (varT : KTT) ^ ((N₁ : ℤ) * ε) := by
    rw [θ, RingHom.comp_apply, ← h₁, map_mul, hn, IK.phi_T]
  have e₂ : θ T Q ε a₂ = algebraMap _ KTT d * (varT : KTT) ^ ((N₂ : ℤ) * ε) := by
    rw [θ, RingHom.comp_apply, ← h₂, map_mul, hd, IK.phi_T]
  refine ⟨a₁ * Polynomial.X ^ N₂, a₂ * Polynomial.X ^ N₁, ?_⟩
  rw [map_mul, map_mul, θ_X_pow, θ_X_pow, e₁, e₂]
  have h1 : (varT : KTT) ^ ((N₁ : ℤ) * ε) ≠ 0 := zpow_ne_zero _ IK.varT_ne_zero
  have h2 : (varT : KTT) ^ ((N₂ : ℤ) * ε) ≠ 0 := zpow_ne_zero _ IK.varT_ne_zero
  by_cases hd0 : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) KTT d = 0
  · rw [hd0]; simp
  · field_simp

include hne in
/-- an element of `K_T` integral over `θ(ℂ[p][s])` is in it -/
theorem integral_mem {ε : ℤ} (hε : ε * ε = 1) (y : KTT) (hy : (θ T Q ε).IsIntegralElem y) :
    ∃ h : AA, θ T Q ε h = y := by
  letI : Algebra AA KTT := (θ T Q ε).toAlgebra
  haveI : FaithfulSMul AA KTT := (faithfulSMul_iff_algebraMap_injective _ _).2 (θ_injective T Q hne hε)
  haveI : IsFractionRing AA KTT := IsFractionRing.of_field (surj := fun z => frac_surj T Q hne hε z)
  exact IsIntegrallyClosed.isIntegral_iff.1 hy

end

theorem esymm_mul {F : Type*} [CommRing F] {τ : Type*} (σ : Finset τ) (f : τ → F) (a : F) (j : ℕ) :
    (σ.val.map fun t => a * f t).esymm j = a ^ j * (σ.val.map f).esymm j := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hA).2]

/-- **the monic argument over the local ring** (w2-a6 l.942–944), one side -/
theorem side_core {T : Trio m₁ m₂ m₃} {Q : ℕ} [NeZero Q] (S : Side T Q)
    (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty) (κ : ℕ) (sec : Idx m₁ m₂ m₃ → ℤ → Rp)
    (htw : ∀ a, ∀ u ∈ T.digitsOfArc Q clO a, sec a u ≠ 0 → (κ : ℤ) ≤ S.ε * (u - S.ρ a))
    {Ω : Type*} [Field Ω] (ι : KTT →+* Ω) {τ : Type*} (σ : Finset τ) (μ : τ → Ω)
    (hroot : ∀ t ∈ σ, ((JacX T Q sec).charpoly.map ι).eval (μ t) = 0) (j : ℕ) (f : KTT)
    (hf : ι f = (σ.val.map μ).esymm j) :
    ∃ h : AA, θ T Q S.ε h = f * ((varT : KTT) ^ (-((κ : ℤ) * S.ε)) * θ T Q S.ε (gS S).det) ^ j := by
  set w := (varT : KTT) ^ (-((κ : ℤ) * S.ε)) * θ T Q S.ε (gS S).det
  letI algΩ : Algebra AA Ω := (ι.comp (θ T Q S.ε)).toAlgebra
  have hint : ∀ t ∈ σ, IsIntegral AA (ι w * μ t) := fun t ht => by
    refine ⟨(nS S κ sec * (gS S).adjugate).charpoly, Matrix.charpoly_monic _, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    exact root_scaled S hne κ sec htw ι (μ t) (hroot t ht)
  have hwf : IsIntegral AA (ι (f * w ^ j)) := by
    rw [map_mul, map_pow, hf, mul_comm, ← esymm_mul, Finset.esymm_map_val]
    exact IsIntegral.sum _ fun B hB => IsIntegral.prod _ fun t ht => hint t ((Finset.mem_powersetCard.1 hB).1 ht)
  refine integral_mem T Q hne S.hε _ ?_
  obtain ⟨p, hp, hp0⟩ := hwf
  refine ⟨p, hp, ι.injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  exact hp0

end S3.O15.C5
