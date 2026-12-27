import P.Fuchs.Minors
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Instances.Matrix

/-!
# The rank covariant with a unitarily invariant norm (B2.3e–f; unitarytest.md l.151–189)

The source uses the covariant `v ↦ (ι_v T)^{∧(k+2)}` and "an invariant Hermitian norm, by averaging".
Here the covariant is replaced by the family of all `p × p` minors of compressions of contractions,
with a norm that is invariant under unitary changes of basis **by construction** (a supremum over
unit vectors), so no averaging over a compact group is needed:

* trilinear forms `τ : ι → ι → ι → ℂ`; `ctr τ x` the contraction in the first slot;
  `transform τ G` the change of basis `τ(G·, G·, G·)`; `ctr_transform`;
* `Kset ι p`: unit vectors `x`, and two `p`-tuples of unit vectors `a`, `b` (compact);
* `hmap p τ ∈ C(Kset ι p, ℂ)`: `(x, a, b) ↦ det (aᵢᵀ (ι_x τ) b_j)`; `Gcov p τ = ‖hmap p τ‖`;
* `Gcov_transform_unitary`: invariance under unitary `G`;
* `exists_Gcov_transform_le`: a constant invertible change of basis changes `Gcov` by a bounded factor;
* `Gcov_le_of_entries`: `Gcov` is bounded when the entries are;
* `rank_lt_of_Gcov_eq_zero`: `Gcov p τ = 0` ⇒ `rank (ι_x τ) < p` for every `x`;
* `differentiableAt_hmap`: `z ↦ hmap p (τ z)` is holomorphic (as a map into the Banach algebra
  `C(Kset ι p, ℂ)`) where the entries of `τ z` are;
* `exists_Gcov_le_split` (the order at `1`): if `τ = S + R + N` with `rank ι_x S ≤ p − 4` and
  `rank ι_x N ≤ 2` for all `x`, then `Gcov p τ ≤ C ρ² (1 + ν)²`, `ρ, ν` entry bounds of `R, N`.
-/

open Matrix Metric

noncomputable section

set_option linter.unusedSectionVars false

namespace Fuchs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- contraction in the first slot -/
def ctr (τ : ι → ι → ι → ℂ) (x : ι → ℂ) : Matrix ι ι ℂ := fun v w => ∑ u, x u * τ u v w

/-- change of basis `τ(G·, G·, G·)` -/
def transform (τ : ι → ι → ι → ℂ) (G : Matrix ι ι ℂ) : ι → ι → ι → ℂ :=
  fun a b c => ∑ u, ∑ v, ∑ w, τ u v w * G u a * G v b * G w c

theorem sum4_rev {α : Type*} [Fintype α] (f : α → α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem sum3_rot {α : Type*} [Fintype α] (f : α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem ctr_transform (τ : ι → ι → ι → ℂ) (G : Matrix ι ι ℂ) (x : ι → ℂ) :
    ctr (transform τ G) x = Gᵀ * ctr τ (G *ᵥ x) * G := by
  ext v w
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, transpose_apply]
  simp only [ctr, transform, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_rev]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ctr_add (S R : ι → ι → ι → ℂ) (x : ι → ℂ) :
    ctr (fun a b d => S a b d + R a b d) x = ctr S x + ctr R x := by
  ext v w; simp [ctr, mul_add, Finset.sum_add_distrib]

/-- unit vectors (Euclidean norm) -/
def usph (ι : Type*) [Fintype ι] : Set (ι → ℂ) := {v | ∑ i, ‖v i‖ ^ 2 = 1}

/-- the compact parameter set of the covariant -/
def Kset (ι : Type*) [Fintype ι] (p : ℕ) : Set ((ι → ℂ) × (Fin p → ι → ℂ) × (Fin p → ι → ℂ)) :=
  {k | k.1 ∈ usph ι ∧ (∀ i, k.2.1 i ∈ usph ι) ∧ ∀ i, k.2.2 i ∈ usph ι}

theorem norm_le_one_of_mem_usph {v : ι → ℂ} (hv : v ∈ usph ι) (i : ι) : ‖v i‖ ≤ 1 := by
  have h : ‖v i‖ ^ 2 ≤ 1 := by
    rw [← hv]
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (v i)]

theorem isClosed_usph : IsClosed (usph ι) :=
  isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2) continuous_const

theorem isCompact_Kset (p : ℕ) : IsCompact (Kset ι p) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {k : (ι → ℂ) × (Fin p → ι → ℂ) × (Fin p → ι → ℂ) | k.1 ∈ usph ι} :=
      isClosed_usph.preimage continuous_fst
    have h2 : IsClosed {k : (ι → ℂ) × (Fin p → ι → ℂ) × (Fin p → ι → ℂ) |
        ∀ i, k.2.1 i ∈ usph ι} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_usph.preimage (by fun_prop)
    have h3 : IsClosed {k : (ι → ℂ) × (Fin p → ι → ℂ) × (Fin p → ι → ℂ) |
        ∀ i, k.2.2 i ∈ usph ι} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_usph.preimage (by fun_prop)
    exact h1.inter (h2.inter h3)
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun k hk => ?_
    rw [mem_closedBall, dist_zero_right]
    refine (norm_prod_le_iff.mpr ⟨?_, (norm_prod_le_iff.mpr ⟨?_, ?_⟩)⟩)
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => norm_le_one_of_mem_usph hk.1 i
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => norm_le_one_of_mem_usph (hk.2.1 i) j
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => norm_le_one_of_mem_usph (hk.2.2 i) j

instance (p : ℕ) : CompactSpace (Kset ι p) := isCompact_iff_compactSpace.mp (isCompact_Kset p)

/-- the compressed contraction `(aᵢᵀ (ι_x τ) b_j)` -/
def compress {p : ℕ} (τ : ι → ι → ι → ℂ) (x : ι → ℂ) (a b : Fin p → ι → ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  fun i j => a i ⬝ᵥ (ctr τ x *ᵥ b j)

/-- the covariant as a continuous function on `Kset` -/
def hmap (p : ℕ) (τ : ι → ι → ι → ℂ) : C(Kset ι p, ℂ) where
  toFun k := (compress τ k.1.1 k.1.2.1 k.1.2.2).det
  continuous_toFun := by
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [compress, ctr, dotProduct, mulVec]
    fun_prop

/-- the invariant norm of the covariant -/
def Gcov (p : ℕ) (τ : ι → ι → ι → ℂ) : ℝ := ‖hmap p τ‖

theorem compress_transform {p : ℕ} (τ : ι → ι → ι → ℂ) (G : Matrix ι ι ℂ) (x : ι → ℂ)
    (a b : Fin p → ι → ℂ) :
    compress (transform τ G) x a b =
      compress τ (G *ᵥ x) (fun i => G *ᵥ a i) (fun j => G *ᵥ b j) := by
  ext i j
  simp only [compress, ctr_transform]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem sum_norm_sq_eq (w : ι → ℂ) : ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem mulVec_mem_usph {M : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) {v : ι → ℂ}
    (hv : v ∈ usph ι) : M *ᵥ v ∈ usph ι := by
  have h : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
      (mem_unitaryGroup_iff'.mp hM), one_mulVec]
  have h2 : ((∑ i, ‖(M *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_norm_sq_eq, sum_norm_sq_eq, h]
  show ∑ i, ‖(M *ᵥ v) i‖ ^ 2 = 1
  rw [Complex.ofReal_injective h2]; exact hv

theorem mapK_mem {p : ℕ} {M : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) {k} (hk : k ∈ Kset ι p) :
    (M *ᵥ k.1, fun i => M *ᵥ k.2.1 i, fun j => M *ᵥ k.2.2 j) ∈ Kset ι p :=
  ⟨mulVec_mem_usph hM hk.1, fun i => mulVec_mem_usph hM (hk.2.1 i),
    fun j => mulVec_mem_usph hM (hk.2.2 j)⟩

theorem Gcov_transform_le_of_unitary (p : ℕ) (τ : ι → ι → ι → ℂ) {M : Matrix ι ι ℂ}
    (hM : M ∈ unitaryGroup ι ℂ) : Gcov p (transform τ M) ≤ Gcov p τ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun k => ?_
  have := (hmap p τ).norm_coe_le_norm ⟨_, mapK_mem hM k.2⟩
  simpa [hmap, compress_transform] using this

theorem Gcov_transform_unitary (p : ℕ) (τ : ι → ι → ι → ℂ) {M : Matrix ι ι ℂ}
    (hM : M ∈ unitaryGroup ι ℂ) : Gcov p (transform τ M) = Gcov p τ := by
  refine le_antisymm (Gcov_transform_le_of_unitary p τ hM) ?_
  have hM' : star M ∈ unitaryGroup ι ℂ := Unitary.star_mem hM
  have hMM : M * star M = 1 := mem_unitaryGroup_iff.mp hM
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun k => ?_
  have := (hmap p (transform τ M)).norm_coe_le_norm ⟨_, mapK_mem hM' k.2⟩
  simpa [hmap, compress_transform, mulVec_mulVec, hMM] using this

theorem norm_compress_le {p : ℕ} (τ : ι → ι → ι → ℂ) {β : ℝ} (hτ : ∀ a b d, ‖τ a b d‖ ≤ β)
    {x : ι → ℂ} {a b : Fin p → ι → ℂ} (hx : ∀ u, ‖x u‖ ≤ 1) (ha : ∀ i v, ‖a i v‖ ≤ 1)
    (hb : ∀ j w, ‖b j w‖ ≤ 1) (i j : Fin p) :
    ‖compress τ x a b i j‖ ≤ (Fintype.card ι : ℝ) ^ 3 * β := by
  simp only [compress, ctr, dotProduct, mulVec]
  calc ‖∑ v, a i v * ∑ w, (∑ u, x u * τ u v w) * b j w‖
      ≤ ∑ v, ‖a i v * ∑ w, (∑ u, x u * τ u v w) * b j w‖ := norm_sum_le _ _
    _ ≤ ∑ v : ι, ∑ w : ι, ∑ u : ι, β := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (ha i v)).trans ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (hb j w)).trans ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hx u)).trans (hτ u v w)
    _ = (Fintype.card ι : ℝ) ^ 3 * β := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem Gcov_le_of_entries (p : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (τ : ι → ι → ι → ℂ) (β : ℝ), 0 ≤ β →
    (∀ a b d, ‖τ a b d‖ ≤ β) → Gcov p τ ≤ c * β ^ p := by
  refine ⟨p.factorial * ((Fintype.card ι : ℝ) ^ 3) ^ p, by positivity, fun τ β hβ hτ => ?_⟩
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_
  have h := norm_det_le_of_rows (compress τ k.1.1 k.1.2.1 k.1.2.2)
    (fun _ => (Fintype.card ι : ℝ) ^ 3 * β) fun i j => norm_compress_le τ hτ
      (norm_le_one_of_mem_usph k.2.1) (fun i => norm_le_one_of_mem_usph (k.2.2.1 i))
      (fun j => norm_le_one_of_mem_usph (k.2.2.2 j)) i j
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  calc ‖(hmap p τ) k‖ = ‖(compress τ k.1.1 k.1.2.1 k.1.2.2).det‖ := rfl
    _ ≤ p.factorial * ((Fintype.card ι : ℝ) ^ 3 * β) ^ p := h
    _ = p.factorial * ((Fintype.card ι : ℝ) ^ 3) ^ p * β ^ p := by ring

/-- Euclidean norm -/
def enorm (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- normalization to the unit sphere -/
def nrm (v : ι → ℂ) : ι → ℂ := ((enorm v : ℂ)⁻¹) • v

theorem enorm_nonneg (v : ι → ℂ) : 0 ≤ enorm v := Real.sqrt_nonneg _

theorem enorm_ne_zero {v : ι → ℂ} (hv : v ≠ 0) : enorm v ≠ 0 := by
  intro h
  rw [enorm, Real.sqrt_eq_zero (by positivity)] at h
  apply hv
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h i (Finset.mem_univ i)
  simpa using this

theorem eq_smul_nrm (v : ι → ℂ) : v = (enorm v : ℂ) • nrm v := by
  by_cases hv : v = 0
  · subst hv; simp [nrm]
  · have h := enorm_ne_zero hv
    rw [nrm, smul_smul, mul_inv_cancel₀ (by exact_mod_cast h), one_smul]

theorem nrm_mem_usph {v : ι → ℂ} (hv : v ≠ 0) : nrm v ∈ usph ι := by
  have h := enorm_ne_zero hv
  have hs : enorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := Real.sq_sqrt (by positivity)
  show ∑ i, ‖nrm v i‖ ^ 2 = 1
  simp only [nrm, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (enorm_nonneg v), mul_pow, ← Finset.mul_sum, ← hs]
  field_simp

theorem compress_smul {p : ℕ} (τ : ι → ι → ι → ℂ) (s : ℂ) (x : ι → ℂ) (sa sb : Fin p → ℂ)
    (a b : Fin p → ι → ℂ) :
    (compress τ (s • x) (fun i => sa i • a i) (fun j => sb j • b j)).det =
      s ^ p * (∏ i, sa i) * (∏ j, sb j) * (compress τ x a b).det := by
  have : compress τ (s • x) (fun i => sa i • a i) (fun j => sb j • b j) =
      diagonal (fun i => s * sa i) * compress τ x a b * diagonal sb := by
    ext i j
    simp only [compress, mul_diagonal, diagonal_mul, ctr, Pi.smul_apply, smul_eq_mul,
      dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [this, det_mul, det_mul, det_diagonal, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem det_compress_eq_nrm {p : ℕ} (τ : ι → ι → ι → ℂ) (x : ι → ℂ) (a b : Fin p → ι → ℂ) :
    (compress τ x a b).det = (enorm x : ℂ) ^ p * (∏ i, (enorm (a i) : ℂ)) *
      (∏ j, (enorm (b j) : ℂ)) * (compress τ (nrm x) (fun i => nrm (a i)) (fun j => nrm (b j))).det := by
  have h := compress_smul τ (enorm x : ℂ) (nrm x) (fun i => (enorm (a i) : ℂ))
    (fun j => (enorm (b j) : ℂ)) (fun i => nrm (a i)) (fun j => nrm (b j))
  have hx : (enorm x : ℂ) • nrm x = x := (eq_smul_nrm x).symm
  have ha : (fun i => (enorm (a i) : ℂ) • nrm (a i)) = a := funext fun i => (eq_smul_nrm _).symm
  have hb : (fun j => (enorm (b j) : ℂ) • nrm (b j)) = b := funext fun j => (eq_smul_nrm _).symm
  rw [hx, ha, hb] at h
  exact h

theorem rank_lt_of_Gcov_eq_zero {p : ℕ} (hp : 0 < p) {τ : ι → ι → ι → ℂ} (h : Gcov p τ = 0)
    (x : ι → ℂ) : (ctr τ x).rank < p := by
  by_contra hcon
  push Not at hcon
  set X := ctr τ x
  -- `p` vectors `X bⱼ` that are linearly independent
  have hfr : p ≤ Module.finrank ℂ (LinearMap.range X.mulVecLin) := by
    rw [finrank_range_mulVecLin]; exact hcon
  set Bas := Module.finBasis ℂ (LinearMap.range X.mulVecLin)
  set f : Fin p → LinearMap.range X.mulVecLin := fun j => Bas (Fin.castLE hfr j)
  have hf : LinearIndependent ℂ f :=
    Bas.linearIndependent.comp _ (Fin.castLE_injective hfr)
  have hb : ∀ j, ∃ bj : ι → ℂ, X *ᵥ bj = (f j : ι → ℂ) := fun j => by
    obtain ⟨bj, hbj⟩ := LinearMap.mem_range.mp (f j).2
    exact ⟨bj, by simpa using hbj⟩
  choose b hbX using hb
  set v : Fin p → ι → ℂ := fun j => X *ᵥ b j
  have hv : LinearIndependent ℂ v := by
    have := hf.map' (LinearMap.range X.mulVecLin).subtype (Submodule.ker_subtype _)
    convert this using 1
    funext j; exact hbX j
  -- a left inverse gives the `aᵢ`
  have hinj : LinearMap.ker (Fintype.linearCombination ℂ v) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hv)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  set a : Fin p → ι → ℂ := fun i u => L (fun j => if u = j then 1 else 0) i
  have ha : ∀ i (y : ι → ℂ), a i ⬝ᵥ y = L y i := by
    intro i y
    conv_rhs => rw [pi_eq_sum_univ y]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, a]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hLv : ∀ j, L (v j) = Pi.single j 1 := by
    intro j
    have := congrArg (fun g => g (Pi.single j 1)) hL
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rwa [Fintype.linearCombination_apply_single, one_smul] at this
  have hcomp : compress τ x a b = 1 := by
    ext i j
    simp only [compress, ha]
    rw [show X *ᵥ b j = v j from rfl, hLv, Pi.single_apply, Matrix.one_apply]
  -- normalize
  have hdet := det_compress_eq_nrm τ x a b
  rw [hcomp, det_one] at hdet
  have hne : (compress τ (nrm x) (fun i => nrm (a i)) (fun j => nrm (b j))).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet; exact one_ne_zero hdet
  have hx0 : x ≠ 0 := by
    intro hx
    apply hv.ne_zero ⟨0, hp⟩
    show X *ᵥ b ⟨0, hp⟩ = 0
    have : X = 0 := by ext u w; simp [X, ctr, hx]
    rw [this, zero_mulVec]
  have hfac : ∀ i, a i ≠ 0 ∧ b i ≠ 0 := by
    intro i
    constructor
    · intro hai
      have := congrFun hcomp i
      have h1 := congrFun this i
      simp [compress, hai] at h1
    · intro hbi
      have := congrFun hcomp i
      have h1 := congrFun this i
      simp [compress, hbi] at h1
  have hk : (nrm x, fun i => nrm (a i), fun j => nrm (b j)) ∈ Kset ι p :=
    ⟨nrm_mem_usph hx0, fun i => nrm_mem_usph (hfac i).1, fun j => nrm_mem_usph (hfac j).2⟩
  have := (hmap p τ).norm_coe_le_norm ⟨_, hk⟩
  rw [show ‖hmap p τ‖ = Gcov p τ from rfl, h] at this
  exact hne (norm_le_zero_iff.mp this)

theorem enorm_mulVec_le (C : Matrix ι ι ℂ) {v : ι → ℂ} (hv : v ∈ usph ι) :
    enorm (C *ᵥ v) ≤ Real.sqrt (∑ i, (∑ j, ‖C i j‖) ^ 2) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  calc ‖(C *ᵥ v) i‖ = ‖∑ j, C i j * v j‖ := rfl
    _ ≤ ∑ j, ‖C i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖C i j‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_usph hv j)

theorem exists_Gcov_transform_le (p : ℕ) (C : Matrix ι ι ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ τ : ι → ι → ι → ℂ, Gcov p (transform τ C) ≤ c * Gcov p τ := by
  set cC := Real.sqrt (∑ i, (∑ j, ‖C i j‖) ^ 2)
  have hcC : 0 ≤ cC := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨1, zero_le_one, fun τ => le_of_eq ?_⟩
    rw [one_mul]
    have : hmap 0 (transform τ C) = hmap 0 τ := by
      ext k
      show (compress (transform τ C) k.1.1 k.1.2.1 k.1.2.2).det =
        (compress τ k.1.1 k.1.2.1 k.1.2.2).det
      rw [Matrix.det_isEmpty, Matrix.det_isEmpty]
    show ‖hmap 0 (transform τ C)‖ = ‖hmap 0 τ‖
    rw [this]
  refine ⟨cC ^ (3 * p), by positivity, fun τ => ?_⟩
  refine (ContinuousMap.norm_le _ (mul_nonneg (pow_nonneg hcC _) (norm_nonneg _))).mpr fun k => ?_
  have hx := k.2.1
  have ha := k.2.2.1
  have hb := k.2.2.2
  set x := k.1.1
  set a := k.1.2.1
  set b := k.1.2.2
  show ‖(compress (transform τ C) x a b).det‖ ≤ _
  rw [compress_transform, det_compress_eq_nrm]
  set fac : ℂ := (enorm (C *ᵥ x) : ℂ) ^ p * (∏ i, (enorm (C *ᵥ a i) : ℂ)) *
    ∏ j, (enorm (C *ᵥ b j) : ℂ)
  have hfac : ‖fac‖ ≤ cC ^ (3 * p) := by
    simp only [fac, norm_mul, norm_pow, norm_prod, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (enorm_nonneg _)]
    have e1 := enorm_mulVec_le C hx
    have e2 : ∏ i, enorm (C *ᵥ a i) ≤ cC ^ p := by
      calc ∏ i, enorm (C *ᵥ a i) ≤ ∏ _i : Fin p, cC :=
            Finset.prod_le_prod₀ (fun _ _ => enorm_nonneg _) fun i _ => enorm_mulVec_le C (ha i)
        _ = cC ^ p := by simp
    have e3 : ∏ j, enorm (C *ᵥ b j) ≤ cC ^ p := by
      calc ∏ j, enorm (C *ᵥ b j) ≤ ∏ _j : Fin p, cC :=
            Finset.prod_le_prod₀ (fun _ _ => enorm_nonneg _) fun j _ => enorm_mulVec_le C (hb j)
        _ = cC ^ p := by simp
    calc enorm (C *ᵥ x) ^ p * (∏ i, enorm (C *ᵥ a i)) * ∏ j, enorm (C *ᵥ b j)
        ≤ cC ^ p * cC ^ p * cC ^ p := by
          have h1 : 0 ≤ ∏ i, enorm (C *ᵥ a i) := Finset.prod_nonneg fun _ _ => enorm_nonneg _
          have h2 : 0 ≤ ∏ j, enorm (C *ᵥ b j) := Finset.prod_nonneg fun _ _ => enorm_nonneg _
          have h3 : enorm (C *ᵥ x) ^ p ≤ cC ^ p := pow_le_pow_left₀ (enorm_nonneg _) e1 p
          exact mul_le_mul (mul_le_mul h3 e2 h1 (pow_nonneg hcC _)) e3 h2
            (mul_nonneg (pow_nonneg hcC _) (pow_nonneg hcC _))
      _ = cC ^ (3 * p) := by ring
  by_cases hall : C *ᵥ x ≠ 0 ∧ (∀ i, C *ᵥ a i ≠ 0) ∧ ∀ j, C *ᵥ b j ≠ 0
  · have hk : (nrm (C *ᵥ x), fun i => nrm (C *ᵥ a i), fun j => nrm (C *ᵥ b j)) ∈ Kset ι p :=
      ⟨nrm_mem_usph hall.1, fun i => nrm_mem_usph (hall.2.1 i),
        fun j => nrm_mem_usph (hall.2.2 j)⟩
    have hD := (hmap p τ).norm_coe_le_norm ⟨_, hk⟩
    rw [norm_mul]
    exact mul_le_mul hfac hD (norm_nonneg _) (by positivity)
  · have hz : fac = 0 := by
      simp only [not_and_or, not_forall, not_not] at hall
      rcases hall with h | ⟨i, h⟩ | ⟨j, h⟩
      · simp [fac, h, enorm, zero_pow hp.ne']
      · simp only [fac]
        rw [Finset.prod_eq_zero (s := Finset.univ) (f := fun i => (enorm (C *ᵥ a i) : ℂ))
          (Finset.mem_univ i) (by simp [h, enorm])]; simp
      · simp only [fac]
        rw [Finset.prod_eq_zero (s := Finset.univ) (f := fun j => (enorm (C *ᵥ b j) : ℂ))
          (Finset.mem_univ j) (by simp [h, enorm])]; simp
    rw [hz, zero_mul, norm_zero]
    exact mul_nonneg (pow_nonneg hcC _) (norm_nonneg _)

/-- the coefficient functions `(x, a, b) ↦ x_u a_{iv} b_{jw}` -/
def phiK (p : ℕ) (i j : Fin p) (u v w : ι) : C(Kset ι p, ℂ) where
  toFun k := k.1.1 u * k.1.2.1 i v * k.1.2.2 j w
  continuous_toFun := by fun_prop

/-- the entries of the compressed contraction as elements of `C(Kset ι p, ℂ)` -/
def entryK (p : ℕ) (τ : ι → ι → ι → ℂ) (i j : Fin p) : C(Kset ι p, ℂ) :=
  ∑ u, ∑ v, ∑ w, τ u v w • phiK p i j u v w

theorem hmap_eq_det (p : ℕ) (τ : ι → ι → ι → ℂ) :
    hmap p τ = (Matrix.of fun i j => entryK p τ i j).det := by
  ext k
  have h := RingHom.map_det ((Pi.evalRingHom (fun _ : Kset ι p => ℂ) k).comp
    (ContinuousMap.coeFnRingHom (α := Kset ι p) (β := ℂ))) (Matrix.of fun i j => entryK p τ i j)
  simp only [RingHom.comp_apply, Pi.evalRingHom_apply, ContinuousMap.coeFnRingHom_apply] at h
  rw [h]
  show (compress τ k.1.1 k.1.2.1 k.1.2.2).det = _
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.comp_apply,
    Pi.evalRingHom_apply, ContinuousMap.coeFnRingHom_apply, entryK, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiK,
    ContinuousMap.coe_mk, compress, ctr, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [sum3_rot]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => by ring

theorem differentiableAt_hmap (p : ℕ) {τ : ℂ → ι → ι → ι → ℂ} {z : ℂ}
    (hτ : ∀ a b d, DifferentiableAt ℂ (fun z => τ z a b d) z) :
    DifferentiableAt ℂ (fun z => hmap p (τ z)) z := by
  simp_rw [hmap_eq_det, det_apply]
  have hE : ∀ i j, DifferentiableAt ℂ (fun z => entryK p (τ z) i j) z := fun i j => by
    simp only [entryK]
    exact DifferentiableAt.fun_sum fun u _ => DifferentiableAt.fun_sum fun v _ =>
      DifferentiableAt.fun_sum fun w _ => (hτ u v w).smul_const _
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_smul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => by simpa using hE (σ i) i

theorem compress_eq_mul {p : ℕ} (τ : ι → ι → ι → ℂ) (x : ι → ℂ) (a b : Fin p → ι → ℂ) :
    compress τ x a b = Matrix.of a * ctr τ x * (Matrix.of b)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  simp only [compress, dotProduct, mulVec, Matrix.of_apply, transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rank_compress_le {p : ℕ} (τ : ι → ι → ι → ℂ) (x : ι → ℂ) (a b : Fin p → ι → ℂ) :
    (compress τ x a b).rank ≤ (ctr τ x).rank := by
  rw [compress_eq_mul]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem compress_add3 {p : ℕ} (S R N : ι → ι → ι → ℂ) (x : ι → ℂ) (a b : Fin p → ι → ℂ) :
    compress (fun u v w => S u v w + R u v w + N u v w) x a b =
      compress S x a b + compress R x a b + compress N x a b := by
  simp only [compress_eq_mul]
  rw [show (fun u v w => S u v w + R u v w + N u v w) =
      (fun u v w => (fun u v w => S u v w + R u v w) u v w + N u v w) from rfl, ctr_add, ctr_add]
  simp only [Matrix.mul_add, Matrix.add_mul]

/-- The order at `1`: a split `τ = S + R + N` with `rank ι_x S ≤ p − 4`, `rank ι_x N ≤ 2`. -/
theorem exists_Gcov_le_split (p : ℕ) (μ : ℝ) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧
    ∀ (S R N : ι → ι → ι → ℂ) (ρ ν : ℝ),
      (∀ x, (ctr S x).rank + 4 ≤ p) → (∀ x, (ctr N x).rank ≤ 2) →
      (∀ a b d, ‖S a b d‖ ≤ μ) → 0 ≤ ρ → ρ ≤ ρ₀ → (∀ a b d, ‖R a b d‖ ≤ ρ) → 0 ≤ ν →
      (∀ a b d, ‖N a b d‖ ≤ ν) →
      Gcov p (fun a b d => S a b d + R a b d + N a b d) ≤ C * ρ ^ 2 * (1 + ν) ^ 2 := by
  set n3 : ℝ := (Fintype.card ι : ℝ) ^ 3
  set μ' : ℝ := max 1 (n3 * μ)
  refine ⟨3 ^ p * p.factorial * μ' ^ p * (n3 + 1) ^ 2 * (n3 + 1) ^ 2, 1 / (n3 + 1),
    by positivity, by positivity, fun S R N ρ ν hS hN hSb hρ0 hρ hRb hν0 hNb => ?_⟩
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun k => ?_
  have hx := norm_le_one_of_mem_usph k.2.1
  have ha := fun i => norm_le_one_of_mem_usph (k.2.2.1 i)
  have hb := fun j => norm_le_one_of_mem_usph (k.2.2.2 j)
  have hn3 : 0 ≤ n3 := by positivity
  have hρ' : n3 * ρ ≤ 1 := by
    calc n3 * ρ ≤ n3 * (1 / (n3 + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hrS : (compress S k.1.1 k.1.2.1 k.1.2.2).rank + 4 ≤ p := by
    have := hS k.1.1
    have h2 := rank_compress_le S k.1.1 k.1.2.1 k.1.2.2
    omega
  have h := norm_det_add_le (compress S k.1.1 k.1.2.1 k.1.2.2) (compress R k.1.1 k.1.2.1 k.1.2.2)
    (compress N k.1.1 k.1.2.1 k.1.2.2) hrS
    ((rank_compress_le _ _ _ _).trans (hN _)) (le_max_left _ _) hρ'
    (fun i j => (norm_compress_le S hSb hx ha hb i j).trans (le_max_right _ _))
    (fun i j => norm_compress_le R hRb hx ha hb i j)
    (fun i j => norm_compress_le N hNb hx ha hb i j)
  calc ‖(hmap p fun a b d => S a b d + R a b d + N a b d) k‖
      = ‖(compress S k.1.1 k.1.2.1 k.1.2.2 + compress R k.1.1 k.1.2.1 k.1.2.2 +
          compress N k.1.1 k.1.2.1 k.1.2.2).det‖ := by
        show ‖(compress _ k.1.1 k.1.2.1 k.1.2.2).det‖ = _
        rw [compress_add3]
    _ ≤ 3 ^ p * p.factorial * μ' ^ p * (n3 * ρ) ^ 2 * (1 + n3 * ν) ^ 2 := h
    _ ≤ 3 ^ p * p.factorial * μ' ^ p * ((n3 + 1) ^ 2 * ρ ^ 2) * ((n3 + 1) ^ 2 * (1 + ν) ^ 2) := by
        have hμ' : 0 ≤ μ' := le_trans zero_le_one (le_max_left _ _)
        gcongr
        · rw [mul_pow]; gcongr; linarith
        · rw [← mul_pow]; gcongr; nlinarith
    _ = 3 ^ p * p.factorial * μ' ^ p * (n3 + 1) ^ 2 * (n3 + 1) ^ 2 * ρ ^ 2 * (1 + ν) ^ 2 := by
        ring

end Fuchs
