import P.S45.NormGridBridge

/-!
# S45/NormGridFSec — the orbit coefficient on a section is the substituted norm

For an orbit `Δ = orbit(s)` and `c` representing `e_{|Δ|} = ∏_{t∈Δ} λ_t` on `H` (`CoeffPoly`), a polynomial spanning
family `Y` of `𝒰 ≤ H`, the norm form `Np` (`map polyBarHom Np = normPoly ED Δ Y`) and a section with
`fieldX sec = Σ_j φ_j(T) Y_j(T^Q, x)` (`CombRel`):
`fSec c sec = ρ₀ (N̂_x)`, `N̂_x = Np(T^Q, x, φ(T)) ∈ ℂ(T)[x]`, and `N̂_x` at `x = G(T)ᵀ p` is `N̂(T)` (`normHat`).

Proof: `c(Σ_j X_j Y_j) = Np` in `ℂ(z,x)[X]` (both sides agree at every point of `ℂ(z,x)^r`, an infinite field;
`e_{|Δ|}` of the orbit is the product, and each `λ_t` is linear); then `z ↦ T^Q`, `X_j ↦ φ_j`.
-/

open MvPolynomial Circle S3 S3.O15

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "KTT" => Trio.KT m₁ m₂ m₃
local notation "RX" => MvPolynomial (Idx m₁ m₂ m₃) RF

/-- `z ↦ T^Q`, `x ↦ x` into `ℂ(T)[x]` -/
def substX (Q : ℕ) : Rx →ₐ[ℂ] RX :=
  aeval fun o => Option.elim o (MvPolynomial.C (RatFunc.X ^ Q)) (fun a => X a)

/-- the substituted norm with `x` indeterminate -/
def normHatX (Q : ℕ) {r : ℕ} (Np : MvPolynomial (Fin r) Rx) (φ : Fin r → RF) : RX :=
  MvPolynomial.eval₂ (substX (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q).toRingHom (fun j => MvPolynomial.C (φ j)) Np

theorem evp_substX (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) (p : Idx m₁ m₂ m₃ → ℂ) :
    ((evp T Q cl p).toRingHom.comp (substX Q).toRingHom) = (subst T Q cl p).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
  · simp [substX, evp, subst]
  · rcases o with _ | a
    · simp [substX, evp, subst]
    · simp [substX, evp, subst]

theorem evp_normHatX (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (cl : Fin 3 → Bool) {r : ℕ}
    (Np : MvPolynomial (Fin r) Rx) (φ : Fin r → RF) (p : Idx m₁ m₂ m₃ → ℂ) :
    evp T Q cl p (normHatX Q Np φ) = normHat T Q cl Np φ p := by
  have h := evp_substX T Q cl p
  rw [normHatX, ← AlgHom.coe_toRingHom, eval₂_comp_left, normHat]
  congr 1
  funext j
  simp [evp]

theorem ρ₀_C (r : RF) : ρ₀ (MvPolynomial.C r : RX) = toKT r := by
  rw [ρ₀, coe_eval₂Hom, eval₂_C]; rfl

theorem ρ₀_substX (Q : ℕ) [NeZero Q] :
    (ρ₀ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).comp (substX Q).toRingHom = (IK.psiQ Q).comp (algebraMap Rx K) := by
  refine MvPolynomial.ringHom_ext (fun z => ?_) (fun o => ?_)
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [MvPolynomial.algHom_C, MvPolynomial.algebraMap_apply, ρ₀_C, AlgHom.commutes, IK.psiQ_algebraMap,
      substTQ, aeval_C, ← IsScalarTower.algebraMap_apply]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rcases o with _ | a
    · rw [substX, aeval_X]
      change ρ₀ (MvPolynomial.C (RatFunc.X ^ Q)) = _
      rw [ρ₀_C, map_pow, toKT_X]
      exact (IK.psiQ_z Q).symm
    · rw [substX, aeval_X]
      change ρ₀ (X a) = _
      rw [ρ₀, coe_eval₂Hom, eval₂_X]
      exact (IK.psiQ_x Q a).symm

/-- `e_{|Δ|}` of an orbit is the product -/
theorem orbEsymm_card {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (h : Idx m₁ m₂ m₃ → K) :
    orbEsymm ED s (orbitFinset ED s).card h = ∏ t ∈ orbitFinset ED s, ED.lam t (toBar h) := by
  rw [orbEsymm, Finset.esymm_map_val, Finset.powersetCard_self, Finset.sum_singleton]

theorem toBar_sum {r : ℕ} (v : Fin r → K) (Yk : Fin r → Idx m₁ m₂ m₃ → K) :
    toBar (∑ j, v j • Yk j) = ∑ j, algebraMap K Kb (v j) • toBar (Yk j) := by
  funext a
  simp [toBar, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]

instance : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

/-- **`c(Σ_j X_j Y_j) = Np` over `ℂ(z,x)`** -/
theorem coeffPoly_norm {T : Trio m₁ m₂ m₃} {ED : EigenData T} {s : Fin ED.n} {Δ : Finset (Fin ED.n)}
    (hΔ : orbitFinset ED s = Δ) {c : MvPolynomial (Idx m₁ m₂ m₃) K} (hc : CoeffPoly ED s Δ.card c)
    {𝒰 : Submodule K (Idx m₁ m₂ m₃ → K)} (h𝒰 : 𝒰 ≤ Hgen T) {r : ℕ}
    {Y : Fin r → Idx m₁ m₂ m₃ → Rx} (hY : SpansWith 𝒰 Y) {Np : MvPolynomial (Fin r) Rx}
    (hNp : MvPolynomial.map polyBarHom Np = normPoly ED Δ Y) :
    MvPolynomial.eval₂ MvPolynomial.C
        (fun a => ∑ j, MvPolynomial.C (algebraMap Rx K (Y j a)) * X j) c =
      MvPolynomial.map (algebraMap Rx K) Np := by
  refine MvPolynomial.funext fun v => ?_
  apply (algebraMap K Kb).injective
  have hmem : ∀ j, (fun a => algebraMap Rx K (Y j a)) ∈ 𝒰 := fun j => by
    rw [← hY]; exact Submodule.subset_span ⟨j, rfl⟩
  have hh : (∑ j, v j • fun a => algebraMap Rx K (Y j a)) ∈ Hgen T :=
    h𝒰 (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j))
  have e1 : MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C
      (fun a => ∑ j, MvPolynomial.C (algebraMap Rx K (Y j a)) * X j) c) =
      MvPolynomial.eval (∑ j, v j • fun a => algebraMap Rx K (Y j a)) c := by
    rw [eval₂_comp_left, MvPolynomial.eval]
    congr 1
    · exact RingHom.ext fun z => by simp
    · funext a; simp [Finset.sum_apply, mul_comm]
  rw [e1, eval_map]
  rw [hc _ hh, ← hΔ, orbEsymm_card, hΔ]
  rw [eval₂_comp_left (algebraMap K Kb),
    show ((algebraMap K Kb).comp (algebraMap Rx K)) = polyBarHom from rfl, ← eval_map, hNp, normPoly, map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [toBar_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, eval_C, eval_X, mul_comm]
  rfl

/-- **`fSec = ρ₀ N̂_x`** -/
theorem fSec_eq (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] {ED : EigenData T} {s : Fin ED.n}
    {Δ : Finset (Fin ED.n)} (hΔ : orbitFinset ED s = Δ) {c : MvPolynomial (Idx m₁ m₂ m₃) K}
    (hc : CoeffPoly ED s Δ.card c) {𝒰 : Submodule K (Idx m₁ m₂ m₃ → K)} (h𝒰 : 𝒰 ≤ Hgen T) {r : ℕ}
    {Y : Fin r → Idx m₁ m₂ m₃ → Rx} (hY : SpansWith 𝒰 Y) {Np : MvPolynomial (Fin r) Rx}
    (hNp : MvPolynomial.map polyBarHom Np = normPoly ED Δ Y)
    {sec : Idx m₁ m₂ m₃ → ℤ → Rp} {φ : Fin r → RF} (hcomb : CombRel T Q Y sec φ) :
    fSec T Q c sec = ρ₀ (normHatX Q Np φ) := by
  have key := congrArg (MvPolynomial.eval₂Hom (IK.psiQ Q) (fun j => toKT (φ j)))
    (coeffPoly_norm hΔ hc h𝒰 hY hNp)
  rw [eval₂_comp_left] at key
  rw [show (MvPolynomial.eval₂Hom (IK.psiQ Q) fun j => toKT (φ j)) (MvPolynomial.map (algebraMap Rx K) Np) =
    MvPolynomial.eval₂ ((IK.psiQ Q).comp (algebraMap Rx K)) (fun j => toKT (φ j)) Np from
      eval₂_map _ _ _ _] at key
  have hL : MvPolynomial.eval₂ (IK.psiQ Q) (T.fieldX Q clO sec) c =
      MvPolynomial.eval₂ ((MvPolynomial.eval₂Hom (IK.psiQ Q) (fun j => toKT (φ j))).comp MvPolynomial.C)
        (fun a => MvPolynomial.eval₂Hom (IK.psiQ Q) (fun j => toKT (φ j))
          (∑ j, MvPolynomial.C (algebraMap Rx K (Y j a)) * X j)) c := by
    congr 1
    · exact (RingHom.ext fun z => by simp)
    · funext a
      rw [hcomb a]
      simp [IK.psiQ_algebraMap, mul_comm]
  rw [fSec, eval_map, hL]
  refine key.trans ?_
  rw [normHatX, eval₂_comp_left, ρ₀_substX]
  congr 1
  funext j
  exact (ρ₀_C (φ j)).symm


end NG

end S45

end Circle
