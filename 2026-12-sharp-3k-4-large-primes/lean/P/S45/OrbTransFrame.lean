import P.S45.OrbTransChar
import P.S45.OrbTransNat
import P.S45.Iso3Lines
import P.Poly.GenericRank

/-!
# S45/OrbTransFrame — block (B0), part 3: the line clause of `Iso3.OrbitLinesGen` at a point is `PhiB = 0`

`PhiB ED J W s α β` is the encoding `PhiR` over `BigR ED` for the polynomial array `z^N τ_z`, the point `(z, x)`,
a polynomial kernel field `W` and the values `λ_t(W)`. `pt_frame`: at a point `p` with `z ≠ 0`, `det ω_J(p) ≠ 0`,
a system of values `Lam` separated by `W(p)` and `d_s = 1`, the line clause of `Iso3.OrbitLinesGen` for
`Iso3.PtJointSp T z x (Lam s)` and the list `i` holds iff `PhiB ED J W s α β` vanishes at `(p, Lam)` for all
`α, β` in the list `i` (from `pt_lines_iff`, `pt_char`).
-/

open Module Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace OrbTrans

open S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

/-- the encoding over `BigR ED` -/
def PhiB {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (W : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (s : Fin ED.n) (α β : Idx m₁ m₂ m₃) : BigR ED :=
  PhiR (fun u v w => inZ ED (tauP T u v w)) (fun a => inZ ED (X (some a))) (fun a => inZ ED (W a))
    (fun t => lamP ED t W) ED.d J s α β


/-! ### Scaling of the trilinear form -/

section scaling

variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

theorem genKA_smul (Tr : D →ₗ[K] D →ₗ[K] D →ₗ[K] K) {κ : K} (hκ : κ ≠ 0) (x g : D) (c : K) (k : ℕ) :
    genKA (κ • Tr) x g c k = genKA Tr x g c k := by
  induction k with
  | zero =>
    ext u
    simp only [genKA, LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_zero, hκ, false_or]
  | succ k ih =>
    ext u
    simp only [genKA, Submodule.mem_comap, Submodule.mem_map, ih, LinearMap.smul_apply,
      LinearMap.sub_apply]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [smul_comm c κ, ← smul_sub]
    exact (smul_right_injective _ hκ).eq_iff

theorem ker_smul_tri (Tr : D →ₗ[K] D →ₗ[K] D →ₗ[K] K) {κ : K} (hκ : κ ≠ 0) (x : D) :
    LinearMap.ker ((κ • Tr) x) = LinearMap.ker (Tr x) := by
  ext u
  simp only [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_zero, hκ, false_or]

theorem jointA_smul (Tr : D →ₗ[K] D →ₗ[K] D →ₗ[K] K) {κ : K} (hκ : κ ≠ 0) (x : D) (lam : D → K) :
    jointA (κ • Tr) x lam = jointA Tr x lam := by
  ext u
  simp only [jointA, Submodule.mem_iInf, genKA_smul Tr hκ]
  constructor
  · intro h g
    exact h ⟨g.1, by rw [ker_smul_tri Tr hκ]; exact g.2⟩
  · intro h g
    exact h ⟨g.1, by rw [← ker_smul_tri Tr hκ]; exact g.2⟩

end scaling

theorem genK_eq_genKA (T : Trio m₁ m₂ m₃) (z : ℂ) (X g : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) (k : ℕ) :
    Iso3.genK T z X g c k = genKA (tri (T.tauZ z)) X g c k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Iso3.genK, genKA, ih]

theorem ptJointSp_eq_jointA (T : Trio m₁ m₂ m₃) (z : ℂ) (X lam : Idx m₁ m₂ m₃ → ℂ) :
    Iso3.PtJointSp T z X lam = jointA (tri (T.tauZ z)) X (dotF lam) := by
  simp only [Iso3.PtJointSp, jointA, genK_eq_genKA]
  rfl

/-- the array at a point is a nonzero multiple of `τ_z` -/
theorem tri_tauP_eval (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0) :
    tri (fun u v w => eval p (tauP T u v w)) = (p none ^ T.Nbig.toNat) • tri (T.tauZ (p none)) := by
  refine LinearMap.ext fun y => LinearMap.ext fun u => LinearMap.ext fun v => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, tri_apply, tri_apply]
  have hc : ∀ a b, ∑ x, y x * eval p (tauP T x a b) =
      p none ^ T.Nbig.toNat * ∑ x, y x * T.tauZ (p none) x a b := by
    intro a b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := tauP_map T (eval p) (by rw [eval_X]; exact hz) c a b
    rw [eval_X] at h
    rw [h]; ring
  simp only [dotProduct, mulVec, contract, smul_eq_mul, Finset.mul_sum, hc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  ring

theorem isAlt3_tauP_eval (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0) :
    CommutingOps.IsAlt3 (tri (fun u v w => eval p (tauP T u v w))) := by
  rw [tri_tauP_eval T p hz]
  constructor
  · intro u v
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, Trio.tauZ,
      tri_altExtend_self₁₂, smul_zero]
  · intro u v
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, Trio.tauZ,
      tri_altExtend_self₂₃, smul_zero]

theorem blk_tauP_eval (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) (J : Finset (Idx m₁ m₂ m₃)) :
    (blk (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) J).det =
      eval p (blk (tauP T) (fun a => X (some a)) J).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, blk_map]
  simp only [eval_X]

theorem ctr_tauP_eval (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) :
    ctr (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) = T.Mpoly.map (eval p) := by
  rw [Mpoly_eq_ctr, ctr_map]
  simp only [eval_X]

theorem rank_ctr_tauP_eval (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0)
    (y : Idx m₁ m₂ m₃ → ℂ) :
    (ctr (fun u v w => eval p (tauP T u v w)) y).rank ≤ (omegaGen T).rank := by
  set p' : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o (p none) y with hp'
  have h1 : (fun u v w => eval p (tauP T u v w)) = fun u v w => eval p' (tauP T u v w) := by
    funext u v w
    have h := tauP_map T (eval p) (by rw [eval_X]; exact hz) u v w
    have h' := tauP_map T (eval p') (by rw [eval_X]; exact hz) u v w
    rw [eval_X] at h h'
    rw [h, h']; rfl
  have h2 : y = fun a => p' (some a) := rfl
  rw [h1, h2, ctr_tauP_eval]
  refine le_trans (rank_eval_le_genRank _ _) ?_
  exact le_of_eq T.rank_Mpoly_map

theorem ker_tauP_eval (T : Trio m₁ m₂ m₃) (W : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hW : PolyKernelField T W) (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0) :
    tri (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) (fun a => eval p (W a)) = 0 := by
  have hτ := isAlt3_tauP_eval T p hz
  have hM : T.Mpoly *ᵥ W = 0 := by
    funext v
    apply IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
    have h0 : (omegaGen T) *ᵥ (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (W a)) = 0 := hW
    have h1 : (T.Mpoly.map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃))) *ᵥ
        (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (W a)) = 0 := by
      rw [T.Mpoly_map]
      change (_ • omegaGen T) *ᵥ _ = 0
      rw [smul_mulVec, h0, smul_zero]
    have h2 := congrFun h1 v
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h2
    simp only [mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero]
    exact h2
  have hc : ctr (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) *ᵥ
      (fun a => eval p (W a)) = 0 := by
    rw [ctr_tauP_eval]
    funext v
    have h2 := congrArg (eval p) (congrFun hM v)
    simp only [mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero] at h2
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    exact h2
  refine LinearMap.ext fun v => ?_
  rw [hτ.swap23, tri_ctr, hc, dotProduct_zero, neg_zero, LinearMap.zero_apply]

theorem evP_PhiB {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (W : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (p : ZX m₁ m₂ m₃ → ℂ)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (s : Fin ED.n) (α β : Idx m₁ m₂ m₃) :
    evP ED p Lam (PhiB ED J W s α β) =
      PhiR (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) (fun a => eval p (W a))
        (fun t => dotF (Lam t) fun a => eval p (W a)) ED.d J s α β := by
  rw [PhiB, PhiR_map]
  simp only [evP_inZ, evP_lamP, eval_X]
  rfl

/-- **the line clause at a point is the vanishing of `PhiB`** -/
theorem pt_frame {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank)
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (W : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hW : PolyKernelField T W)
    (p : ZX m₁ m₂ m₃ → ℂ) (hz : p none ≠ 0)
    (hδ : eval p (blk (tauP T) (fun a => X (some a)) J).det ≠ 0)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (hLam : BranchVal ED p Lam)
    (hsep : ∀ t t', t ≠ t' →
      (∑ a, Lam t a * eval p (W a)) ≠ ∑ a, Lam t' a * eval p (W a))
    (s : Fin ED.n) (hs : ED.d s = 1) (i : Fin 3) :
    (∃ e : Idx m₁ m₂ m₃ → ℂ,
        ∀ q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
        ∀ u ∈ Iso3.PtJointSp T (p none) (fun i => p (some i)) (Lam s),
          (∀ u' ∈ Iso3.PtJointSp T (p none) (fun i => p (some i)) (Lam s),
            tri (T.tauZ (p none)) (fun i => p (some i)) (q - u) u' = 0) →
          ∃ c : ℂ, u - c • e ∈ LinearMap.ker (tri (T.tauZ (p none)) fun i => p (some i))) ↔
      ∀ α β : Idx m₁ m₂ m₃, listOf α = i → listOf β = i → evP ED p Lam (PhiB ED J W s α β) = 0 := by
  classical
  have hκ : p none ^ T.Nbig.toNat ≠ 0 := pow_ne_zero _ hz
  have hτ := isAlt3_tauP_eval T p hz
  have hdet' : (blk (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) J).det ≠ 0 := by
    rw [blk_tauP_eval]; exact hδ
  have key := pt_lines_iff (fun u v w => eval p (tauP T u v w)) hτ (fun a => p (some a)) J hdet'
    (fun y => hJ ▸ rank_ctr_tauP_eval T p hz y) Lam ED.d
    (fun g hg μ => pt_char ED J hJ hdet p Lam hLam hdet' g hg μ)
    (fun a => eval p (W a)) (ker_tauP_eval T W hW p hz) hsep s hs i
  rw [tri_tauP_eval T p hz, jointA_smul _ hκ, ker_smul_tri _ hκ, ← ptJointSp_eq_jointA] at key
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hκ, false_or] at key
  simp only [evP_PhiB]
  exact key

end OrbTrans

end S45

end Circle
