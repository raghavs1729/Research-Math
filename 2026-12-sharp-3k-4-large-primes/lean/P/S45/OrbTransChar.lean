import P.S45.OrbTransSpec
import P.S45.OrbTransPt
import P.S45.OrbTransNat

/-!
# S45/OrbTransChar — block (B0), part 2: the factor identity at points

`pt_char`: at a point `p` with a system of values `Lam` (`S3.G16.BranchVal`) and `det ω_J(p) ≠ 0` (`J` a principal
minor of the generic contraction of size its rank), for every `g` in the kernel of the contraction at `p` and
every `μ`: `det (L(g)_J − μ ω_J) = det ω_J ∏_t (Lam_t(g) − μ)^{2 d_t}` (arrays `z^N τ_z` at `p`).
Proof: `δ(p) g` is the value at `p` of the polynomial kernel field `Σ_k g_k Y_k`, `Y_k = δ e_k − adj(ω_J) ω_{J,k}`
(cofactor fields), and `EigenData.factor` for `Σ_k g_k Y_k − μ' x` specializes by `BranchVal`.
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace OrbTrans

open S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-! ## Linear algebra: a kernel vector is detected on the rows of a maximal invertible minor -/

/-- a sum against a vector extended by zero off `J` -/
theorem sum_extJ {R : Type*} [CommRing R] {D : Type*} [Fintype D] [DecidableEq D] (J : Finset D)
    (c : D → R) (u : J → R) :
    ∑ k, c k * (if h : k ∈ J then u ⟨k, h⟩ else 0) = ∑ b : J, c b.1 * u b := by
  calc ∑ k, c k * (if h : k ∈ J then u ⟨k, h⟩ else 0)
      = ∑ k ∈ J, c k * (if h : k ∈ J then u ⟨k, h⟩ else 0) :=
        (Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by rw [dite_eq_right_of_eq_false (eq_false hk), mul_zero])).symm
    _ = ∑ b ∈ J.attach, c b.1 * (if h : b.1 ∈ J then u ⟨b.1, h⟩ else 0) :=
        (Finset.sum_attach J (fun k => c k * (if h : k ∈ J then u ⟨k, h⟩ else 0))).symm
    _ = ∑ b : J, c b.1 * u b := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_congr rfl fun b _ => by rw [dite_eq_left_of_eq_true (eq_true b.2)]

/-- if the `J × J` minor of `M` is invertible and `|J| = rank M`, a vector killed by the `J`-rows is in the kernel -/
theorem mulVec_zero_of_rows {F : Type*} [Field F] {D : Type*} [Fintype D] [DecidableEq D]
    (M : Matrix D D F) (J : Finset D) (hJ : J.card = M.rank)
    (hdet : (Matrix.of fun a b : J => M a.1 b.1).det ≠ 0) (y : D → F)
    (hy : ∀ a ∈ J, (M *ᵥ y) a = 0) : M *ᵥ y = 0 := by
  set B : Matrix J J F := Matrix.of fun a b : J => M a.1 b.1 with hB
  let Rr : LinearMap.range M.mulVecLin →ₗ[F] (J → F) :=
    (LinearMap.funLeft F F (Subtype.val : J → D)).comp (Submodule.subtype _)
  have hRr : ∀ v, Rr v = fun a : J => v.1 a.1 := fun v => rfl
  have hsurj : Function.Surjective Rr := by
    intro w
    let v : D → F := fun k => if h : k ∈ J then (B⁻¹ *ᵥ w) ⟨k, h⟩ else 0
    refine ⟨⟨M *ᵥ v, ⟨v, rfl⟩⟩, ?_⟩
    rw [hRr]
    funext a
    show (M *ᵥ v) a.1 = w a
    have h1 : (M *ᵥ v) a.1 = (B *ᵥ (B⁻¹ *ᵥ w)) a := by
      simp only [mulVec, dotProduct]
      exact sum_extJ J (fun k => M a.1 k) (B⁻¹ *ᵥ w)
    rw [h1, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  have hfr : Module.finrank F (LinearMap.range M.mulVecLin) = Module.finrank F (J → F) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hJ, Matrix.finrank_range_mulVecLin]
  have hinj : Function.Injective Rr :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2 hsurj
  have h0 : Rr ⟨M *ᵥ y, ⟨y, rfl⟩⟩ = Rr 0 := by
    rw [hRr, hRr]
    funext a
    exact hy a.1 a.2
  exact congrArg Subtype.val (hinj h0)

/-! ## Cofactor fields -/

section cof

variable {R S : Type*} [CommRing R] [CommRing S]

/-- the cofactor field `δ c − adj(ω_J) (ω c)|_J` (extended by zero off `J`) -/
def cofV (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) (c : Idx m₁ m₂ m₃ → R) : Idx m₁ m₂ m₃ → R :=
  fun a => (blk τ x J).det * c a -
    (if h : a ∈ J then ((blk τ x J).adjugate *ᵥ fun b : J => (ctr τ x *ᵥ c) b.1) ⟨a, h⟩ else 0)

theorem cofV_map (f : R →+* S) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) (c : Idx m₁ m₂ m₃ → R) (a : Idx m₁ m₂ m₃) :
    f (cofV τ x J c a) = cofV (fun u v w => f (τ u v w)) (fun a => f (x a)) J (fun a => f (c a)) a := by
  have hv : ∀ b, f ((ctr τ x *ᵥ c) b) = (ctr (fun u v w => f (τ u v w)) (fun a => f (x a)) *ᵥ fun a => f (c a)) b := by
    intro b
    rw [← ctr_map]
    simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  unfold cofV
  rw [map_sub, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, blk_map]
  congr 1
  by_cases h : a ∈ J
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h), ← blk_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_adjugate]
    show f (∑ b : J, (blk τ x J).adjugate ⟨a, h⟩ b * (ctr τ x *ᵥ c) b.1) =
      ∑ b : J, f.mapMatrix (blk τ x J).adjugate ⟨a, h⟩ b * _
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_mul, hv]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h), map_zero]

/-- the `J`-rows of `ω (cofV c)` vanish -/
theorem cofV_rows (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) (c : Idx m₁ m₂ m₃ → R) (a : Idx m₁ m₂ m₃) (ha : a ∈ J) :
    (ctr τ x *ᵥ cofV τ x J c) a = 0 := by
  have h1 : (ctr τ x *ᵥ cofV τ x J c) a =
      (blk τ x J).det * (ctr τ x *ᵥ c) a -
        ∑ k, ctr τ x a k * (if h : k ∈ J then ((blk τ x J).adjugate *ᵥ fun b : J => (ctr τ x *ᵥ c) b.1) ⟨k, h⟩ else 0) := by
    rw [show (ctr τ x *ᵥ cofV τ x J c) a = ∑ k, ctr τ x a k * cofV τ x J c k from rfl,
      show (ctr τ x *ᵥ c) a = ∑ k, ctr τ x a k * c k from rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [cofV]; ring
  have h2 : ∑ b : J, ctr τ x a b.1 * ((blk τ x J).adjugate *ᵥ fun b : J => (ctr τ x *ᵥ c) b.1) b =
      (blk τ x J *ᵥ ((blk τ x J).adjugate *ᵥ fun b : J => (ctr τ x *ᵥ c) b.1)) ⟨a, ha⟩ := rfl
  rw [h1, sum_extJ J (fun k => ctr τ x a k), h2, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
    Pi.smul_apply, smul_eq_mul, sub_self]

/-- at a kernel vector, `cofV c = δ c` -/
theorem cofV_ker (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R) (x : Idx m₁ m₂ m₃ → R)
    (J : Finset (Idx m₁ m₂ m₃)) (c : Idx m₁ m₂ m₃ → R) (hc : ctr τ x *ᵥ c = 0) (a : Idx m₁ m₂ m₃) :
    cofV τ x J c a = (blk τ x J).det * c a := by
  have h0 : (fun b : J => (ctr τ x *ᵥ c) b.1) = 0 := by rw [hc]; rfl
  unfold cofV
  rw [h0, mulVec_zero]
  simp

theorem altExtendR_swap23 (g : Fin m₁ → Fin m₂ → Fin m₃ → R) (a b c : Idx m₁ m₂ m₃) :
    altExtendR g a c b = -altExtendR g a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp [altExtendR]

end cof

/-! ## The generic side -/

theorem genZ_ne_zero : (genPt (none : ZX m₁ m₂ m₃) : K) ≠ 0 := by
  intro h0
  have : (MvPolynomial.X (none : ZX m₁ m₂ m₃) : Rp) = 0 :=
    IsFractionRing.injective Rp K (by rw [map_zero]; exact h0)
  exact MvPolynomial.X_ne_zero _ this

/-- the `J`-block of the polynomial array at a polynomial vector, over `K` -/
theorem blk_det_K (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (W : Idx m₁ m₂ m₃ → Rp) :
    algebraMap Rp K (blk (tauP T) W J).det =
      ((genPt (none : ZX m₁ m₂ m₃) : K) ^ T.Nbig.toNat) ^ J.card *
        (Matrix.of fun a b : J =>
          contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K)) (fun a => algebraMap Rp K (W a)) a.1 b.1).det := by
  have hm : (blk (tauP T) W J).map (algebraMap Rp K) =
      ((genPt (none : ZX m₁ m₂ m₃) : K) ^ T.Nbig.toNat) •
        (Matrix.of fun a b : J =>
          contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K)) (fun a => algebraMap Rp K (W a)) a.1 b.1) := by
    ext a b
    simp only [Matrix.map_apply, blk, ctr, map_sum, map_mul, Matrix.smul_apply, Matrix.of_apply, contract,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h := tauP_map T (algebraMap Rp K) genZ_ne_zero u a.1 b.1
    rw [h]
    show _ = genPt none ^ T.Nbig.toNat * (_ * T.tauZ (genPt none) u a.1 b.1)
    have e : (algebraMap Rp K) (X none) = genPt (none : ZX m₁ m₂ m₃) := rfl
    rw [e]; ring
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, det_smul, Fintype.card_coe]

/-- **the factor identity at a point, for every kernel vector** -/
theorem pt_char {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank)
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0)
    (p : ZX m₁ m₂ m₃ → ℂ) (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (hLam : BranchVal ED p Lam)
    (hδ : (blk (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) J).det ≠ 0)
    (g : Idx m₁ m₂ m₃ → ℂ)
    (hg : tri (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) g = 0) (μ : ℂ) :
    (blk (fun u v w => eval p (tauP T u v w)) g J -
        μ • blk (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) J).det =
      (blk (fun u v w => eval p (tauP T u v w)) (fun a => p (some a)) J).det *
        ∏ t, (dotF (Lam t) g - μ) ^ (2 * ED.d t) := by
  classical
  set τ' : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun u v w => eval p (tauP T u v w) with hτ'
  set X' : Idx m₁ m₂ m₃ → ℂ := fun a => p (some a) with hX'
  set δ : ℂ := (blk τ' X' J).det with hδdef
  set z : K := genPt (none : ZX m₁ m₂ m₃) with hz
  have hz0 : z ≠ 0 := genZ_ne_zero
  -- `g` is in the kernel of the contraction at `p`
  have hker : ctr τ' X' *ᵥ g = 0 := by
    funext b
    have h1 : tri τ' X' g (Pi.single b 1) = 0 := by rw [hg]; rfl
    rw [tri_ctr, mulVec_single_one] at h1
    simp only [dotProduct, col_apply] at h1
    have hsk : ∀ k, ctr τ' X' b k = -ctr τ' X' k b := by
      intro k
      simp only [ctr, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have : tauP T u b k = -tauP T u k b := altExtendR_swap23 _ u k b
      rw [hτ']; simp only [this, map_neg]; ring
    simp only [mulVec, dotProduct, Pi.zero_apply, hsk, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- the polynomial kernel field
  set xP : Idx m₁ m₂ m₃ → Rp := fun a => X (some a) with hxP
  set Yg : Idx m₁ m₂ m₃ → Rp := cofV (tauP T) xP J (fun a => C (g a)) with hYg
  have hYg_eval : ∀ a, eval p (Yg a) = δ * g a := by
    intro a
    have h := cofV_map (eval p : Rp →+* ℂ) (tauP T) xP J (fun a => C (g a)) a
    simp only [hxP, eval_X, eval_C] at h
    rw [hYg, hxP, h]
    exact cofV_ker τ' X' J g hker a
  have hM : ∀ a k, algebraMap Rp K (ctr (tauP T) xP a k) = z ^ T.Nbig.toNat * omegaGen T a k := by
    intro a k
    have h := congrFun (congrFun T.Mpoly_map a) k
    rw [Mpoly_eq_ctr] at h
    exact h
  have hYg_mem : (fun a => algebraMap Rp K (Yg a)) ∈ Hgen T := by
    show (omegaGen T).mulVecLin _ = 0
    rw [mulVecLin_apply]
    refine mulVec_zero_of_rows (omegaGen T) J hJ hdet _ fun a ha => ?_
    have h := congrArg (algebraMap Rp K) (cofV_rows (tauP T) xP J (fun a => C (g a)) a ha)
    rw [map_zero] at h
    simp only [mulVec, dotProduct, map_sum, map_mul, hM, mul_assoc, ← Finset.mul_sum] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero _ hz0)
    · exact h
  have hx_mem : (fun a => algebraMap Rp K (xP a)) ∈ Hgen T := S45.x_mem_Hgen' T
  -- the vector `Yg − μ' x`
  set μ' : ℂ := δ * μ with hμ'
  set W : Idx m₁ m₂ m₃ → Rp := fun a => Yg a - C μ' * xP a with hW
  have hW_mem : (fun a => algebraMap Rp K (W a)) ∈ Hgen T := by
    have e : (fun a => algebraMap Rp K (W a)) =
        (fun a => algebraMap Rp K (Yg a)) - algebraMap Rp K (C μ') • (fun a => algebraMap Rp K (xP a)) := by
      funext a; simp only [hW, map_sub, map_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact (Hgen T).sub_mem hYg_mem ((Hgen T).smul_mem _ hx_mem)
  have hf := ED.factor J hJ _ hW_mem
  have hlam : ∀ s, ED.lam s (toBar fun a => algebraMap Rp K (W a)) =
      evG ED (lamP ED s Yg) - evG ED (inZ ED (C μ')) := by
    intro s
    have e : (toBar fun a => algebraMap Rp K (W a)) =
        (toBar fun a => algebraMap Rp K (Yg a)) -
          algebraMap K Kb (algebraMap Rp K (C μ')) • toBar (fun v => genPt (some v)) := by
      funext a
      simp only [toBar, hW, hxP, map_sub, map_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [e, map_sub, map_smul, ED.at_x s, smul_eq_mul, mul_one, evG_lamP, evG_inZ]
  simp only [hlam] at hf
  set A : Matrix J J K := Matrix.of fun a b : J =>
    contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) (fun a => algebraMap Rp K (W a)) a.1 b.1 with hA'
  set B : Matrix J J K := Matrix.of fun a b : J => omegaGen T a.1 b.1 with hB'
  have hA : (Matrix.of fun a b : J => algebraMap K Kb
      (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) (fun a => algebraMap Rp K (W a)) a.1 b.1)).det =
        algebraMap K Kb A.det := by
    rw [RingHom.map_det]; rfl
  have hB : (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)).det = algebraMap K Kb B.det := by
    rw [RingHom.map_det]; rfl
  rw [hA, hB] at hf
  have hdW : algebraMap Rp K (blk (tauP T) W J).det = (z ^ T.Nbig.toNat) ^ J.card * A.det :=
    blk_det_K T J W
  have hdX : algebraMap Rp K (blk (tauP T) xP J).det = (z ^ T.Nbig.toNat) ^ J.card * B.det :=
    blk_det_K T J xP
  -- the relation in `BigR`
  set E : BigR ED := inZ ED (blk (tauP T) W J).det -
    inZ ED (blk (tauP T) xP J).det * ∏ t, (lamP ED t Yg - inZ ED (C μ')) ^ (2 * ED.d t) with hE
  have hE0 : evG ED E = 0 := by
    rw [hE, map_sub, map_mul, map_prod, evG_inZ, evG_inZ, hdW, hdX, map_mul, map_mul, hf]
    simp only [map_pow, map_sub]
    ring
  have hP := branchVal_evP hLam hE0
  rw [hE, map_sub, map_mul, map_prod, evP_inZ, evP_inZ] at hP
  simp only [map_pow, map_sub, evP_inZ, evP_lamP, hYg_eval, eval_C] at hP
  -- the determinants at the point
  have h1 : eval p (blk (tauP T) xP J).det = δ := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, blk_map]
    simp only [hxP, eval_X]
    rfl
  have hc : Fintype.card J = J.card := Fintype.card_coe J
  have h2 : eval p (blk (tauP T) W J).det = δ ^ J.card * (blk τ' g J - μ • blk τ' X' J).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, blk_map]
    have e : blk (fun u v w => eval p (tauP T u v w)) (fun a => eval p (W a)) J =
        δ • (blk τ' g J - μ • blk τ' X' J) := by
      ext a b
      simp only [blk, ctr, hW, hxP, map_sub, map_mul, eval_C, eval_X, hYg_eval, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [hμ']; ring
    rw [e, det_smul, hc]
  have h3 : ∏ t, (∑ a, Lam t a * (δ * g a) - μ') ^ (2 * ED.d t) =
      δ ^ J.card * ∏ t, (dotF (Lam t) g - μ) ^ (2 * ED.d t) := by
    have e : ∀ t, (∑ a, Lam t a * (δ * g a) - μ') ^ (2 * ED.d t) =
        δ ^ (2 * ED.d t) * (dotF (Lam t) g - μ) ^ (2 * ED.d t) := by
      intro t
      rw [← mul_pow, dotF, hμ', mul_sub, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [e]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ED.sum_d, ← hJ]
  rw [h1, h2, h3] at hP
  have hδc : δ ^ J.card ≠ 0 := pow_ne_zero _ hδ
  apply mul_left_cancel₀ hδc
  linear_combination hP

end OrbTrans

end S45

end Circle
