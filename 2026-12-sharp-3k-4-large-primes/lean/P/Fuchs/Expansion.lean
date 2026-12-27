import P.Fuchs.Frame
import P.Fuchs.Covariant
import P.Circle.Tensor
import P.AltRankEven

/-!
# B2.3d: the expansion (4) of `F` near `z = 1` (unitarytest.md l.117–149)

Trio level. Lists `A, B, C` with starts/ends from `Circle.Trio`, all of mass `a`, `0 < a < 1`,
`ε = 1 − 3a`. With `t = z − 1 = e^w` and a local frame `L(w) = blk3 (W_X(e^w) e^{wB_X})`
(`W_X(0) = 1`, `|W_X(t) − 1| ≤ K|t|`), the transformed form
`F_L(w) = transform (t⁻¹ τ_{1+t}) L(w)` satisfies, entrywise in the original coordinates,

  `F_L(w) = e^{−εw} J + S_D + O(e^{a Re w})`,

where `J = Jform` and `S_D = Sneg(π·, π·, π·)` with `π` the listwise projection onto `E` along the
line of the widths (`projE`). This is (4) with the complements chosen as the lines of `w`
(l.134–136).

* `blk3`: block-diagonal matrix on `Idx = Fin m₁ ⊕ Fin m₂ ⊕ Fin m₃`;
* `projE`, `SD`;
* `expansion_at_one` (B2.3d);
* `rank_ctr_Jform_le_two` (the degree condition, l.184–187: contraction of a decomposable form);
* `rank_ctr_SD_le` (`rank ι_x S_D` is the restricted rank of `ι_{πx} S` on `E`).
-/

open Matrix Metric Circle

noncomputable section

namespace Fuchs

variable {m₁ m₂ m₃ : ℕ}

/-- block-diagonal matrix on `Idx` -/
def blk3 (GA : Matrix (Fin m₁) (Fin m₁) ℂ) (GB : Matrix (Fin m₂) (Fin m₂) ℂ)
    (GC : Matrix (Fin m₃) (Fin m₃) ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ :=
  fromBlocks GA 0 0 (fromBlocks GB 0 0 GC)

/-- projection onto `E` along the line of the widths: `v ↦ v − (u(v)/a) w` -/
def projE {m : ℕ} (x y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  1 - (1 / (mass x y : ℂ)) • Bmat x y

/-- `S_D = Sneg(π·, π·, π·)` -/
def SD (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ :=
  transform (T.Sneg (F := ℂ)) (blk3 (projE T.A.b T.A.e) (projE T.B.b T.B.e) (projE T.C.b T.C.e))

/-- an antisymmetric matrix has even rank (leaf (h)) -/
theorem even_rank_of_antisymm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : ∀ v w, M w v = -M v w) : Even M.rank := by
  set B : LinearMap.BilinForm ℂ (ι → ℂ) := Matrix.toLinearMap₂' ℂ M
  have hB : B.IsAlt := by
    intro v
    show Matrix.toLinearMap₂' ℂ M v v = 0
    rw [Matrix.toLinearMap₂'_apply']
    have h : v ⬝ᵥ (M *ᵥ v) = -(v ⬝ᵥ (M *ᵥ v)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hM]; ring
    have h2 : (2 : ℂ) * (v ⬝ᵥ (M *ᵥ v)) = 0 := by linear_combination h
    simpa using h2
  have h := even_finrank_sub_finrank_ker B hB
  have hker : LinearMap.ker B = LinearMap.ker Mᵀ.mulVecLin := by
    ext u
    simp only [LinearMap.mem_ker]
    constructor
    · intro hu
      funext w
      have := congrArg (fun f => f (Pi.single w 1)) hu
      simp only [B, Matrix.toLinearMap₂'_apply', LinearMap.zero_apply] at this
      have e : (Mᵀ.mulVecLin u) w = u ⬝ᵥ (M *ᵥ Pi.single w 1) := by
        simp [mulVec, dotProduct, Pi.single_apply, mul_comm, vecMul]
      rw [Pi.zero_apply, e]; exact this
    · intro hu
      refine LinearMap.ext fun w => ?_
      show Matrix.toLinearMap₂' ℂ M u w = 0
      rw [Matrix.toLinearMap₂'_apply', dotProduct_mulVec, ← mulVec_transpose]
      have : Mᵀ *ᵥ u = 0 := hu
      rw [this, zero_dotProduct]
  have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [finrank_range_mulVecLin, rank_transpose] at hrn
  rw [hker] at h
  have : Module.finrank ℂ (ι → ℂ) - Module.finrank ℂ (LinearMap.ker Mᵀ.mulVecLin) = M.rank := by
    omega
  rwa [this] at h

theorem altExtend_swap23 (g : Fin m₁ → Fin m₂ → Fin m₃ → ℂ) (u v w : Idx m₁ m₂ m₃) :
    altExtend g u w v = -altExtend g u v w := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [altExtend]

/-- the Levi-Civita symbol on the three lists -/
def leviCivita : Fin 3 → Fin 3 → Fin 3 → ℂ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

theorem Jform_eq (u v w : Idx m₁ m₂ m₃) :
    (Jform (F := ℂ)) u v w = leviCivita (listOf u) (listOf v) (listOf w) := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [Jform, altExtend, listOf, leviCivita]

/-- the degree condition: `ι_x J` has rank at most two -/
theorem rank_ctr_Jform_le_two (x : Idx m₁ m₂ m₃ → ℂ) :
    (ctr (Jform (F := ℂ) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) x).rank ≤ 2 := by
  set U : Matrix (Idx m₁ m₂ m₃) (Fin 3) ℂ := fun v l => if listOf v = l then 1 else 0
  set V : Matrix (Fin 3) (Idx m₁ m₂ m₃) ℂ :=
    fun l w => ∑ u, x u * leviCivita (listOf u) l (listOf w)
  have hUV : ctr (Jform (F := ℂ)) x = U * V := by
    ext v w
    rw [Matrix.mul_apply]
    simp only [ctr, Jform_eq, U, V, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have h3 : (ctr (Jform (F := ℂ) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) x).rank ≤ 3 := by
    rw [hUV]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width U).trans (by simp))
  have heven : Even (ctr (Jform (F := ℂ) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) x).rank :=
    even_rank_of_antisymm _ fun v w => by
      simp only [ctr, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [Jform, altExtend_swap23]; ring
  obtain ⟨r, hr⟩ := heven
  omega

theorem listSum_apply (l : Fin 3) (y : Idx m₁ m₂ m₃ → ℂ) :
    listSum l y = ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), y v := rfl

theorem listSum_zero (y : Idx m₁ m₂ m₃ → ℂ) : listSum 0 y = ∑ i, y (Sum.inl i) := by
  rw [listSum_apply, Finset.sum_filter]; simp [Fintype.sum_sum_type, listOf]

theorem listSum_one (y : Idx m₁ m₂ m₃ → ℂ) : listSum 1 y = ∑ j, y (Sum.inr (Sum.inl j)) := by
  rw [listSum_apply, Finset.sum_filter]; simp [Fintype.sum_sum_type, listOf]

theorem listSum_two (y : Idx m₁ m₂ m₃ → ℂ) : listSum 2 y = ∑ k, y (Sum.inr (Sum.inr k)) := by
  rw [listSum_apply, Finset.sum_filter]; simp [Fintype.sum_sum_type, listOf]

theorem mem_zeroSum_iff (y : Idx m₁ m₂ m₃ → ℂ) :
    y ∈ zeroSum (F := ℂ) ↔ (∑ i, y (Sum.inl i) = 0 ∧ ∑ j, y (Sum.inr (Sum.inl j)) = 0 ∧
      ∑ k, y (Sum.inr (Sum.inr k)) = 0) := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h; exact ⟨by rw [← listSum_zero]; exact h 0, by rw [← listSum_one]; exact h 1,
      by rw [← listSum_two]; exact h 2⟩
  · rintro ⟨h0, h1, h2⟩ l
    fin_cases l
    · rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, listSum_zero]; exact h0
    · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, listSum_one]; exact h1
    · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, listSum_two]; exact h2

theorem sum_projE_mulVec {m : ℕ} {x y : Fin m → ℝ} (hm : mass x y ≠ 0) (v : Fin m → ℂ) :
    ∑ i, (projE x y *ᵥ v) i = 0 := by
  have hw : ∑ i, widths x y i = (mass x y : ℂ) := by
    simp [widths, mass, Complex.ofReal_sum]
  simp only [projE, sub_mulVec, one_mulVec, smul_mulVec, Bmat, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [mulVec, dotProduct, vecMulVec_apply]
  have : ∑ i, ∑ j, widths x y i * 1 * v j = (∑ i, widths x y i) * ∑ j, v j := by
    rw [Finset.sum_mul_sum]; simp
  rw [this, hw]
  have hm' : (mass x y : ℂ) ≠ 0 := by exact_mod_cast hm
  field_simp
  ring

theorem projE_mulVec_of_sum {m : ℕ} {x y : Fin m → ℝ} {v : Fin m → ℂ} (hv : ∑ i, v i = 0) :
    projE x y *ᵥ v = v := by
  have hB : Bmat x y *ᵥ v = 0 := by
    ext i
    simp [Bmat, mulVec, dotProduct, vecMulVec_apply, ← Finset.mul_sum, hv]
  rw [projE, sub_mulVec, one_mulVec, smul_mulVec, hB, smul_zero, sub_zero]

theorem blk3_mulVec_apply_inl (GA : Matrix (Fin m₁) (Fin m₁) ℂ) (GB : Matrix (Fin m₂) (Fin m₂) ℂ)
    (GC : Matrix (Fin m₃) (Fin m₃) ℂ) (y : Idx m₁ m₂ m₃ → ℂ) (i : Fin m₁) :
    (blk3 GA GB GC *ᵥ y) (Sum.inl i) = (GA *ᵥ fun i => y (Sum.inl i)) i := by
  simp [blk3, mulVec, dotProduct, Fintype.sum_sum_type]

theorem blk3_mulVec_apply_inl' (GA : Matrix (Fin m₁) (Fin m₁) ℂ) (GB : Matrix (Fin m₂) (Fin m₂) ℂ)
    (GC : Matrix (Fin m₃) (Fin m₃) ℂ) (y : Idx m₁ m₂ m₃ → ℂ) (j : Fin m₂) :
    (blk3 GA GB GC *ᵥ y) (Sum.inr (Sum.inl j)) = (GB *ᵥ fun j => y (Sum.inr (Sum.inl j))) j := by
  simp [blk3, mulVec, dotProduct, Fintype.sum_sum_type]

theorem blk3_mulVec_apply_inr' (GA : Matrix (Fin m₁) (Fin m₁) ℂ) (GB : Matrix (Fin m₂) (Fin m₂) ℂ)
    (GC : Matrix (Fin m₃) (Fin m₃) ℂ) (y : Idx m₁ m₂ m₃ → ℂ) (k : Fin m₃) :
    (blk3 GA GB GC *ᵥ y) (Sum.inr (Sum.inr k)) = (GC *ᵥ fun k => y (Sum.inr (Sum.inr k))) k := by
  simp [blk3, mulVec, dotProduct, Fintype.sum_sum_type]

/-- `rank ι_x S_D` is at most a restricted rank of `S` on `E` at a point of `E` -/
theorem rank_ctr_SD_le (T : Trio m₁ m₂ m₃) (hA : 0 < T.A.mass) (hB : 0 < T.B.mass)
    (hC : 0 < T.C.mass) (x : Idx m₁ m₂ m₃ → ℂ) :
    ∃ v ∈ zeroSum (F := ℂ), (ctr (SD T) x).rank ≤
      restrictRank (contract (T.Sneg (F := ℂ)) v) zeroSum := by
  set P0 := blk3 (projE T.A.b T.A.e) (projE T.B.b T.B.e) (projE T.C.b T.C.e)
  have hmem : ∀ y, P0 *ᵥ y ∈ zeroSum (F := ℂ) := by
    intro y
    rw [mem_zeroSum_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [P0, blk3_mulVec_apply_inl]; exact sum_projE_mulVec hA.ne' _
    · simp only [P0, blk3_mulVec_apply_inl']; exact sum_projE_mulVec hB.ne' _
    · simp only [P0, blk3_mulVec_apply_inr']; exact sum_projE_mulVec hC.ne' _
  have hfix : ∀ y ∈ zeroSum (F := ℂ), P0 *ᵥ y = y := by
    intro y hy
    rw [mem_zeroSum_iff] at hy
    ext u
    rcases u with i | j | k
    · rw [blk3_mulVec_apply_inl, projE_mulVec_of_sum hy.1]
    · rw [blk3_mulVec_apply_inl', projE_mulVec_of_sum hy.2.1]
    · rw [blk3_mulVec_apply_inr', projE_mulVec_of_sum hy.2.2]
  refine ⟨P0 *ᵥ x, hmem x, ?_⟩
  set M := contract (T.Sneg (F := ℂ)) (P0 *ᵥ x)
  have hctr : ctr (SD T) x = P0ᵀ * M * P0 := ctr_transform _ _ _
  set Rad := restrictRad M zeroSum
  -- the kernel contains the preimage of the radical
  have hker : Submodule.comap P0.mulVecLin Rad ≤ LinearMap.ker (P0ᵀ * M * P0).mulVecLin := by
    intro y hy
    simp only [Submodule.mem_comap, mulVecLin_apply] at hy
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    ext z
    have h := hy.2 (P0 *ᵥ Pi.single z 1) (hmem _)
    rw [← mulVec_mulVec, ← mulVec_mulVec, Pi.zero_apply, ← h]
    simp [mulVec, dotProduct, Pi.single_apply, transpose_apply]
  -- range of `P0` is `E`
  have hrange : LinearMap.range P0.mulVecLin = zeroSum := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩; exact hmem z
    · intro hy; exact ⟨y, hfix y hy⟩
  have hRadE : Rad ≤ zeroSum := fun y hy => hy.1
  have hcomap := LinearMap.rank_comap P0.mulVecLin Rad
  rw [hrange, inf_of_le_right hRadE] at hcomap
  have hrn := LinearMap.finrank_range_add_finrank_ker P0.mulVecLin
  rw [hrange] at hrn
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (P0ᵀ * M * P0).mulVecLin
  rw [finrank_range_mulVecLin] at hrn2
  have hc : Module.finrank ℂ (Submodule.comap P0.mulVecLin Rad) =
      Module.finrank ℂ Rad + Module.finrank ℂ (LinearMap.ker P0.mulVecLin) := by
    have := congrArg Cardinal.toNat hcomap
    simpa [Module.finrank] using this
  have hmono := Submodule.finrank_mono hker
  rw [hctr]
  change _ ≤ Module.finrank ℂ (zeroSum (F := ℂ) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) -
    Module.finrank ℂ Rad
  omega

/-! ### helpers for the expansion -/

theorem one_add_ne_zero_of_norm_le {s : ℂ} (hs : ‖s‖ ≤ 1 / 2) : 1 + s ≠ 0 := by
  intro h
  have : s = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at hs; norm_num at hs

theorem hasDerivAt_one_add_zpow (k : ℤ) {s : ℂ} (hs : 1 + s ≠ 0) :
    HasDerivAt (fun t : ℂ => (1 + t) ^ k) (k * (1 + s) ^ (k - 1)) s := by
  have := (hasDerivAt_zpow k (1 + s) (Or.inl hs)).comp s ((hasDerivAt_id s).const_add 1)
  rw [mul_one] at this
  exact this

theorem exists_norm_one_add_zpow_sub_le (n : ℤ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, ‖t‖ ≤ 1 / 2 →
    ‖(1 + t) ^ n - 1 - n * t‖ ≤ C * ‖t‖ ^ 2 := by
  have hcb : ∀ k : ℤ, ∃ B : ℝ, ∀ s ∈ closedBall (0 : ℂ) (1 / 2), ‖(1 + s) ^ k‖ ≤ B := by
    intro k
    refine (isCompact_closedBall 0 (1 / 2)).exists_bound_of_continuousOn ?_
    intro s hs
    rw [mem_closedBall, dist_zero_right] at hs
    exact ((hasDerivAt_one_add_zpow k (one_add_ne_zero_of_norm_le hs)).continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := hcb (n - 2)
  set L := ‖((n - 1 : ℤ) : ℂ)‖ * max B 0
  have hL : ∀ s : ℂ, ‖s‖ ≤ 1 / 2 → ‖(1 + s) ^ (n - 1) - 1‖ ≤ L * ‖s‖ := by
    intro s hs
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t : ℂ => (1 + t) ^ (n - 1))
      (s := closedBall (0 : ℂ) (1 / 2)) (C := L)
      (fun x hx => (hasDerivAt_one_add_zpow (n - 1) (one_add_ne_zero_of_norm_le
        (by rwa [mem_closedBall, dist_zero_right] at hx))).differentiableAt)
      (fun x hx => by
        rw [(hasDerivAt_one_add_zpow (n - 1) (one_add_ne_zero_of_norm_le
          (by rwa [mem_closedBall, dist_zero_right] at hx))).deriv, norm_mul]
        have : n - 1 - 1 = n - 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left ((hB x hx).trans (le_max_left _ _)) (norm_nonneg _))
      (convex_closedBall 0 _) (mem_closedBall_self (by norm_num))
      (by rwa [mem_closedBall, dist_zero_right])
    simpa using this
  refine ⟨‖(n : ℂ)‖ * L, by positivity, fun t ht => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun s : ℂ => (1 + s) ^ n - 1 - n * s) (s := closedBall (0 : ℂ) ‖t‖)
    (C := ‖(n : ℂ)‖ * L * ‖t‖)
    (fun x hx => by
      have hx' : ‖x‖ ≤ 1 / 2 := by
        rw [mem_closedBall, dist_zero_right] at hx; linarith
      exact (((hasDerivAt_one_add_zpow n (one_add_ne_zero_of_norm_le hx')).sub_const 1).sub
        ((hasDerivAt_id x).const_mul (n : ℂ))).differentiableAt)
    (fun x hx => by
      have hx0 : ‖x‖ ≤ ‖t‖ := by rwa [mem_closedBall, dist_zero_right] at hx
      have hx' : ‖x‖ ≤ 1 / 2 := hx0.trans ht
      have hd : HasDerivAt (fun s : ℂ => (1 + s) ^ n - 1 - n * s)
          ((n : ℂ) * ((1 + x) ^ (n - 1) - 1)) x := by
        have := ((hasDerivAt_one_add_zpow n (one_add_ne_zero_of_norm_le hx')).sub_const 1).sub
          ((hasDerivAt_id x).const_mul (n : ℂ))
        have hfun : (fun s : ℂ => (1 + s) ^ n - 1 - n * s) =
            ((fun x => (1 + x) ^ n - 1) - fun y => (n : ℂ) * id y) := by
          funext s; simp
        rw [hfun]
        convert this using 1; ring
      rw [hd.deriv, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hL x hx').trans (by gcongr)) (norm_nonneg _))
    (convex_closedBall 0 _) (mem_closedBall_self (norm_nonneg _))
    (by rw [mem_closedBall, dist_zero_right])
  simpa [pow_two, mul_assoc] using this


/-- trilinear evaluation -/
def tri3 (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (a b c : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  ∑ u, ∑ v, ∑ x, τ u v x * a u * b v * c x

theorem transform_eq_tri3 (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (p q r : Idx m₁ m₂ m₃) :
    transform τ G p q r = tri3 τ (fun u => G u p) (fun v => G v q) (fun x => G x r) := rfl

theorem norm_tri3_le (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) {β A B C : ℝ}
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hτ : ∀ u v x, ‖τ u v x‖ ≤ β) (a b c : Idx m₁ m₂ m₃ → ℂ) (ha : ∀ u, ‖a u‖ ≤ A)
    (hb : ∀ u, ‖b u‖ ≤ B) (hc : ∀ u, ‖c u‖ ≤ C) :
    ‖tri3 τ a b c‖ ≤ (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (β * A * B * C) := by
  simp only [tri3]
  calc ‖∑ u, ∑ v, ∑ x, τ u v x * a u * b v * c x‖
      ≤ ∑ u, ∑ v, ∑ x, ‖τ u v x * a u * b v * c x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun v _ => norm_sum_le _ _))
    _ ≤ ∑ _u : Idx m₁ m₂ m₃, ∑ _v : Idx m₁ m₂ m₃, ∑ _x : Idx m₁ m₂ m₃, β * A * B * C :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => by
          rw [norm_mul, norm_mul, norm_mul]
          gcongr
          · exact hτ u v x
          · exact ha u
          · exact hb v
          · exact hc x
    _ = (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (β * A * B * C) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem tri3_sub (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (a b c a' b' c' : Idx m₁ m₂ m₃ → ℂ) :
    tri3 τ a b c - tri3 τ a' b' c' =
      tri3 τ (a - a') b c + tri3 τ a' (b - b') c + tri3 τ a' b' (c - c') := by
  simp only [tri3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- `J` on vectors each supported in one list -/
theorem tri3_Jform (a b c : Idx m₁ m₂ m₃ → ℂ) {la lb lc : Fin 3}
    (ha : ∀ u, listOf u ≠ la → a u = 0) (hb : ∀ u, listOf u ≠ lb → b u = 0)
    (hc : ∀ u, listOf u ≠ lc → c u = 0) :
    tri3 (Jform (F := ℂ)) a b c = leviCivita la lb lc * (∑ u, a u) * (∑ v, b v) * (∑ x, c x) := by
  have e : leviCivita la lb lc * (∑ u, a u) * (∑ v, b v) * (∑ x, c x) =
      ∑ u, ∑ v, ∑ x, leviCivita la lb lc * a u * b v * c x := by
    symm
    calc ∑ u, ∑ v, ∑ x, leviCivita la lb lc * a u * b v * c x
        = ∑ u, ∑ v, (leviCivita la lb lc * a u * b v) * ∑ x, c x :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
            (Finset.mul_sum _ _ _).symm
      _ = ∑ u, (leviCivita la lb lc * a u) * (∑ v, b v) * ∑ x, c x :=
          Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = leviCivita la lb lc * (∑ u, a u) * (∑ v, b v) * (∑ x, c x) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [e]
  simp only [tri3, Jform_eq]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun x _ => ?_
  by_cases hu : listOf u = la
  · by_cases hv : listOf v = lb
    · by_cases hx : listOf x = lc
      · rw [hu, hv, hx]
      · rw [hc x hx]; ring
    · rw [hb v hv]; ring
  · rw [ha u hu]; ring

/-- `τ_{1+t} = J + t S + R₂` with `R₂ = O(t²)` -/
theorem tauZ_one_add (T : Trio m₁ m₂ m₃) (t : ℂ) (u v x : Idx m₁ m₂ m₃) :
    T.tauZ (1 + t) u v x = Jform u v x + t * T.Sneg u v x +
      altExtend (fun i j k => (1 + t) ^ (-(T.K i j k)) - 1 - ((-(T.K i j k) : ℤ) : ℂ) * t) u v x := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases x with i'' | j'' | k'' <;>
    simp only [Trio.tauZ, Jform, Trio.Sneg, altExtend] <;> push_cast <;> ring

theorem norm_altExtend_le (g : Fin m₁ → Fin m₂ → Fin m₃ → ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hg : ∀ i j k, ‖g i j k‖ ≤ β) (u v x : Idx m₁ m₂ m₃) : ‖altExtend g u v x‖ ≤ β := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases x with i'' | j'' | k'' <;>
    simp only [altExtend, norm_neg, norm_zero] <;> first | exact hβ | exact hg _ _ _

theorem width_le_mass {m : ℕ} {xs ys : Fin m → ℝ} (hpos : ∀ i, xs i < ys i) (i : Fin m) :
    ys i - xs i ≤ mass xs ys :=
  Finset.single_le_sum (f := fun j => ys j - xs j) (fun j _ => (sub_pos.mpr (hpos j)).le)
    (Finset.mem_univ i)

theorem expB_apply {m : ℕ} (xs ys : Fin m → ℝ) (w : ℂ) (i α : Fin m) :
    expB xs ys w i α = (1 : Matrix (Fin m) (Fin m) ℂ) i α +
      (Complex.exp (mass xs ys * w) - 1) / mass xs ys * widths xs ys i := by
  simp [expB, Bmat, vecMulVec_apply]

theorem projE_apply {m : ℕ} (xs ys : Fin m → ℝ) (i α : Fin m) :
    projE xs ys i α = (1 : Matrix (Fin m) (Fin m) ℂ) i α - 1 / mass xs ys * widths xs ys i := by
  simp [projE, Bmat, vecMulVec_apply]

/-- the columns of `W(t) e^{wB}` for one list -/
theorem col_facts {m : ℕ} {xs ys : Fin m → ℝ} (hpos : ∀ i, xs i < ys i) (ha0 : 0 < mass xs ys)
    (ha1 : mass xs ys ≤ 1) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) {W : Matrix (Fin m) (Fin m) ℂ} {w : ℂ}
    (hre : w.re ≤ 0)
    (hW : ∀ i j, ‖W i j - (1 : Matrix (Fin m) (Fin m) ℂ) i j‖ ≤ K₁ * ‖Complex.exp w‖)
    (α : Fin m) :
    (∀ i, ‖(W * expB xs ys w) i α‖ ≤ 3 + 3 * m * K₁) ∧
    ‖∑ i, (W * expB xs ys w) i α - Complex.exp (mass xs ys * w)‖ ≤
      3 * m * m * K₁ * ‖Complex.exp w‖ ∧
    ∀ i, ‖(W * expB xs ys w) i α - projE xs ys i α‖ ≤
      (1 + 3 * m * K₁) * Real.exp (mass xs ys * w.re) := by
  set a := mass xs ys
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hwle : ∀ i, ‖widths xs ys i‖ ≤ a := fun i => by
    simp only [widths, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (hpos i))]
    exact width_le_mass hpos i
  have hlam : ‖Complex.exp (a * w)‖ = Real.exp (a * w.re) := by
    rw [Complex.norm_exp]; simp
  have hρ1 : Real.exp (a * w.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have ht : ‖Complex.exp w‖ ≤ Real.exp (a * w.re) := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by nlinarith)
  have ht1 : ‖Complex.exp w‖ ≤ 1 := ht.trans hρ1
  -- entries of `e^{wB}`
  have hE : ∀ k, ‖expB xs ys w k α‖ ≤ 3 := by
    intro k
    rw [expB_apply]
    have h1 : ‖(1 : Matrix (Fin m) (Fin m) ℂ) k α‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have h2 : ‖(Complex.exp (a * w) - 1) / a * widths xs ys k‖ ≤ 2 := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
      have h3 : ‖Complex.exp (a * w) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (a * w) - 1‖ ≤ ‖Complex.exp (a * w)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [hlam, norm_one]; linarith
      calc ‖Complex.exp (a * w) - 1‖ / a * ‖widths xs ys k‖ ≤ 2 / a * a := by
            gcongr; exact hwle k
        _ = 2 := by field_simp
    calc _ ≤ ‖(1 : Matrix (Fin m) (Fin m) ℂ) k α‖ +
          ‖(Complex.exp (a * w) - 1) / a * widths xs ys k‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  -- the correction `(W − 1) e^{wB}`
  have hsplit : ∀ i, (W * expB xs ys w) i α =
      expB xs ys w i α + ∑ k, (W i k - (1 : Matrix (Fin m) (Fin m) ℂ) i k) * expB xs ys w k α := by
    intro i
    rw [Matrix.mul_apply]
    simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hrest : ∀ i, ‖∑ k, (W i k - (1 : Matrix (Fin m) (Fin m) ℂ) i k) * expB xs ys w k α‖ ≤
      3 * m * K₁ * ‖Complex.exp w‖ := by
    intro i
    calc _ ≤ ∑ k, ‖(W i k - (1 : Matrix (Fin m) (Fin m) ℂ) i k) * expB xs ys w k α‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin m, K₁ * ‖Complex.exp w‖ * 3 := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul (hW i k) (hE k) (norm_nonneg _) (by positivity)
      _ = 3 * m * K₁ * ‖Complex.exp w‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · rw [hsplit]
    calc _ ≤ ‖expB xs ys w i α‖ + ‖∑ k, (W i k - (1 : Matrix (Fin m) (Fin m) ℂ) i k) *
          expB xs ys w k α‖ := norm_add_le _ _
      _ ≤ 3 + 3 * m * K₁ * 1 := by
          gcongr
          · exact hE i
          · exact (hrest i).trans (by gcongr)
      _ = 3 + 3 * m * K₁ := by ring
  · have hsumE : ∑ i, expB xs ys w i α = Complex.exp (a * w) := by
      simp only [expB_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hw : ∑ i, widths xs ys i = (a : ℂ) := by
        simp [widths, a, mass, Complex.ofReal_sum]
      simp only [Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hw]
      have e : ((mass xs ys : ℝ) : ℂ) = (a : ℂ) := rfl
      simp only [e]
      field_simp; ring
    simp only [hsplit, Finset.sum_add_distrib, hsumE, add_sub_cancel_left]
    calc _ ≤ ∑ i, ‖∑ k, (W i k - (1 : Matrix (Fin m) (Fin m) ℂ) i k) * expB xs ys w k α‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, 3 * m * K₁ * ‖Complex.exp w‖ := Finset.sum_le_sum fun i _ => hrest i
      _ = 3 * m * m * K₁ * ‖Complex.exp w‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · rw [hsplit, expB_apply, projE_apply]
    have e : (1 : Matrix (Fin m) (Fin m) ℂ) i α + (Complex.exp (a * w) - 1) / a * widths xs ys i +
        ∑ k, (W i k - (1 : Matrix (Fin m) (Fin m) ℂ) i k) * expB xs ys w k α -
        ((1 : Matrix (Fin m) (Fin m) ℂ) i α - 1 / a * widths xs ys i) =
        Complex.exp (a * w) / a * widths xs ys i +
          ∑ k, (W i k - (1 : Matrix (Fin m) (Fin m) ℂ) i k) * expB xs ys w k α := by
      field_simp; ring
    rw [e]
    have h1 : ‖Complex.exp (a * w) / a * widths xs ys i‖ ≤ Real.exp (a * w.re) := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, hlam]
      calc Real.exp (a * w.re) / a * ‖widths xs ys i‖ ≤ Real.exp (a * w.re) / a * a := by
            gcongr; exact hwle i
        _ = Real.exp (a * w.re) := by field_simp
    calc _ ≤ ‖Complex.exp (a * w) / a * widths xs ys i‖ +
          ‖∑ k, (W i k - (1 : Matrix (Fin m) (Fin m) ℂ) i k) * expB xs ys w k α‖ := norm_add_le _ _
      _ ≤ Real.exp (a * w.re) + 3 * m * K₁ * Real.exp (a * w.re) := by
          gcongr
          exact (hrest i).trans (by gcongr)
      _ = (1 + 3 * m * K₁) * Real.exp (a * w.re) := by ring

theorem le_sum3 {f : Fin m₁ → Fin m₂ → Fin m₃ → ℝ} (hf : ∀ i j k, 0 ≤ f i j k)
    (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : f i j k ≤ ∑ i, ∑ j, ∑ k, f i j k :=
  (Finset.single_le_sum (f := fun k => f i j k) (fun k _ => hf i j k) (Finset.mem_univ k)).trans <|
    (Finset.single_le_sum (f := fun j => ∑ k, f i j k)
      (fun j _ => Finset.sum_nonneg fun k _ => hf i j k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, f i j k)
      (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hf i j k)
      (Finset.mem_univ i))

theorem norm_leviCivita_le (l l' l'' : Fin 3) : ‖leviCivita l l' l''‖ ≤ 1 := by
  fin_cases l <;> fin_cases l' <;> fin_cases l'' <;> simp [leviCivita]

theorem tri3_smul (c : ℂ) (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ)
    (x y z : Idx m₁ m₂ m₃ → ℂ) : tri3 (c • τ) x y z = c * tri3 τ x y z := by
  simp only [tri3, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem tri3_add3 (τ₁ τ₂ τ₃ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) (c : ℂ)
    (x y z : Idx m₁ m₂ m₃ → ℂ) :
    tri3 (fun u v w => τ₁ u v w + c * τ₂ u v w + τ₃ u v w) x y z =
      tri3 τ₁ x y z + c * tri3 τ₂ x y z + tri3 τ₃ x y z := by
  simp only [tri3, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem norm_prod3_sub_le {s₁ s₂ s₃ lam : ℂ} {ρ κ τ : ℝ} (hlam : ‖lam‖ = ρ) (hρ : ρ ≤ 1)
    (hτρ : τ ≤ ρ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (h₁ : ‖s₁ - lam‖ ≤ κ * τ) (h₂ : ‖s₂ - lam‖ ≤ κ * τ) (h₃ : ‖s₃ - lam‖ ≤ κ * τ) :
    ‖s₁ * s₂ * s₃ - lam ^ 3‖ ≤ 3 * κ * (1 + κ) ^ 2 * τ * ρ := by
  have hρ0 : 0 ≤ ρ := hlam ▸ norm_nonneg _
  have hs : ∀ s : ℂ, ‖s - lam‖ ≤ κ * τ → ‖s‖ ≤ (1 + κ) * ρ := fun s h => by
    calc ‖s‖ = ‖(s - lam) + lam‖ := by ring_nf
      _ ≤ ‖s - lam‖ + ‖lam‖ := norm_add_le _ _
      _ ≤ κ * ρ + ρ := by rw [hlam]; gcongr; exact h.trans (by gcongr)
      _ = (1 + κ) * ρ := by ring
  have e : s₁ * s₂ * s₃ - lam ^ 3 =
      (s₁ - lam) * s₂ * s₃ + lam * (s₂ - lam) * s₃ + lam ^ 2 * (s₃ - lam) := by ring
  rw [e]
  have hk1 : 1 ≤ 1 + κ := by linarith
  have hρρ : ρ * ρ ≤ ρ := by nlinarith
  calc _ ≤ ‖(s₁ - lam) * s₂ * s₃‖ + ‖lam * (s₂ - lam) * s₃‖ + ‖lam ^ 2 * (s₃ - lam)‖ :=
        norm_add₃_le
    _ ≤ (κ * τ) * ((1 + κ) * ρ) * ((1 + κ) * ρ) + ρ * (κ * τ) * ((1 + κ) * ρ) +
          ρ ^ 2 * (κ * τ) := by
        simp only [norm_mul, norm_pow, hlam]
        gcongr
        · exact hs _ h₂
        · exact hs _ h₃
        · exact hs _ h₃
    _ ≤ 3 * κ * (1 + κ) ^ 2 * τ * ρ := by
        have hκτ : 0 ≤ κ * τ := mul_nonneg hκ hτ
        have a1 : (κ * τ) * ((1 + κ) * ρ) * ((1 + κ) * ρ) ≤ κ * (1 + κ) ^ 2 * τ * ρ := by
          have : (κ * τ) * ((1 + κ) * ρ) * ((1 + κ) * ρ) = κ * τ * (1 + κ) ^ 2 * (ρ * ρ) := by ring
          rw [this]
          have := mul_le_mul_of_nonneg_left hρρ (by positivity : 0 ≤ κ * τ * (1 + κ) ^ 2)
          linarith
        have a2 : ρ * (κ * τ) * ((1 + κ) * ρ) ≤ κ * (1 + κ) ^ 2 * τ * ρ := by
          have : ρ * (κ * τ) * ((1 + κ) * ρ) = κ * τ * (1 + κ) * (ρ * ρ) := by ring
          rw [this]
          have h1 := mul_le_mul_of_nonneg_left hρρ (by positivity : 0 ≤ κ * τ * (1 + κ))
          have h2 : κ * τ * (1 + κ) * ρ ≤ κ * τ * (1 + κ) ^ 2 * ρ := by
            have := mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ κ * τ * (1 + κ) * ρ)
            nlinarith
          nlinarith
        have a3 : ρ ^ 2 * (κ * τ) ≤ κ * (1 + κ) ^ 2 * τ * ρ := by
          have : ρ ^ 2 * (κ * τ) = κ * τ * (ρ * ρ) := by ring
          rw [this]
          have h1 := mul_le_mul_of_nonneg_left hρρ hκτ
          have h2 : 1 ≤ (1 + κ) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ κ * τ * ρ)
          nlinarith
        linarith

/-- the core estimate for a frame `G` with column data -/
theorem expansion_core (T : Trio m₁ m₂ m₃) (G P : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)
    {t lam : ℂ} {ρ N E κ βS CR : ℝ} (ht0 : t ≠ 0) (hlam : ‖lam‖ = ρ) (hρ1 : ρ ≤ 1) (htρ : ‖t‖ ≤ ρ)
    (hN : 0 ≤ N) (hE : 0 ≤ E) (hκ : 0 ≤ κ) (hβ : 0 ≤ βS) (hCR : 0 ≤ CR)
    (hsupp : ∀ u p, listOf u ≠ listOf p → G u p = 0)
    (hG : ∀ u p, ‖G u p‖ ≤ N) (hP : ∀ u p, ‖P u p‖ ≤ N)
    (hsum : ∀ p, ‖∑ u, G u p - lam‖ ≤ κ * ‖t‖)
    (hGP : ∀ u p, ‖G u p - P u p‖ ≤ E * ρ)
    (hS : ∀ u v x, ‖T.Sneg (F := ℂ) u v x‖ ≤ βS)
    (hR : ∀ u v x, ‖altExtend (fun i j k => (1 + t) ^ (-(T.K i j k)) - 1 -
      ((-(T.K i j k) : ℤ) : ℂ) * t) u v x‖ ≤ CR * ‖t‖ ^ 2)
    (p q r : Idx m₁ m₂ m₃) :
    ‖transform (t⁻¹ • T.tauZ (1 + t)) G p q r - (t⁻¹ * lam ^ 3 * Jform p q r +
        transform (T.Sneg (F := ℂ)) P p q r)‖ ≤
      (3 * κ * (1 + κ) ^ 2 + 3 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (βS * N * N * E) +
        (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (CR * N * N * N)) * ρ := by
  set n := (Fintype.card (Idx m₁ m₂ m₃) : ℝ)
  set g : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun p u => G u p
  set π : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := fun p u => P u p
  set R : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ := altExtend (fun i j k =>
    (1 + t) ^ (-(T.K i j k)) - 1 - ((-(T.K i j k) : ℤ) : ℂ) * t)
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have hρ0 : 0 ≤ ρ := htpos.le.trans htρ
  have hτ : T.tauZ (1 + t) = fun u v x => Jform u v x + t * T.Sneg u v x + R u v x := by
    funext u v x; exact tauZ_one_add T t u v x
  have hF : transform (t⁻¹ • T.tauZ (1 + t)) G p q r =
      t⁻¹ * (tri3 Jform (g p) (g q) (g r) + t * tri3 (T.Sneg (F := ℂ)) (g p) (g q) (g r) +
        tri3 R (g p) (g q) (g r)) := by
    rw [transform_eq_tri3, tri3_smul, hτ, tri3_add3]
  have hJ : tri3 Jform (g p) (g q) (g r) =
      leviCivita (listOf p) (listOf q) (listOf r) * (∑ u, G u p) * (∑ u, G u q) * (∑ u, G u r) :=
    tri3_Jform _ _ _ (fun u hu => hsupp u p hu) (fun u hu => hsupp u q hu)
      (fun u hu => hsupp u r hu)
  have hSP : transform (T.Sneg (F := ℂ)) P p q r = tri3 (T.Sneg (F := ℂ)) (π p) (π q) (π r) := rfl
  have hJf : (Jform (F := ℂ)) p q r = leviCivita (listOf p) (listOf q) (listOf r) := Jform_eq p q r
  have e : transform (t⁻¹ • T.tauZ (1 + t)) G p q r - (t⁻¹ * lam ^ 3 * Jform p q r +
        transform (T.Sneg (F := ℂ)) P p q r) =
      t⁻¹ * leviCivita (listOf p) (listOf q) (listOf r) *
          ((∑ u, G u p) * (∑ u, G u q) * (∑ u, G u r) - lam ^ 3) +
        (tri3 (T.Sneg (F := ℂ)) (g p - π p) (g q) (g r) +
          tri3 (T.Sneg (F := ℂ)) (π p) (g q - π q) (g r) +
          tri3 (T.Sneg (F := ℂ)) (π p) (π q) (g r - π r)) +
        t⁻¹ * tri3 R (g p) (g q) (g r) := by
    rw [hF, hJ, hSP, hJf, ← tri3_sub]
    field_simp
    ring
  rw [e]
  have hgd : ∀ p u, ‖(g p - π p) u‖ ≤ E * ρ := fun p u => hGP u p
  have hEρ : 0 ≤ E * ρ := mul_nonneg hE hρ0
  have t1 : ‖t⁻¹ * leviCivita (listOf p) (listOf q) (listOf r) *
      ((∑ u, G u p) * (∑ u, G u q) * (∑ u, G u r) - lam ^ 3)‖ ≤ 3 * κ * (1 + κ) ^ 2 * ρ := by
    rw [norm_mul, norm_mul, norm_inv]
    have hp3 := norm_prod3_sub_le hlam hρ1 htρ hκ htpos.le (hsum p) (hsum q) (hsum r)
    calc ‖t‖⁻¹ * ‖leviCivita (listOf p) (listOf q) (listOf r)‖ *
          ‖(∑ u, G u p) * (∑ u, G u q) * (∑ u, G u r) - lam ^ 3‖
        ≤ ‖t‖⁻¹ * 1 * (3 * κ * (1 + κ) ^ 2 * ‖t‖ * ρ) := by
          gcongr; exact norm_leviCivita_le _ _ _
      _ = 3 * κ * (1 + κ) ^ 2 * ρ := by field_simp
  have t2 : ‖tri3 (T.Sneg (F := ℂ)) (g p - π p) (g q) (g r) +
          tri3 (T.Sneg (F := ℂ)) (π p) (g q - π q) (g r) +
          tri3 (T.Sneg (F := ℂ)) (π p) (π q) (g r - π r)‖ ≤
      3 * n ^ 3 * (βS * N * N * E) * ρ := by
    have a1 := norm_tri3_le _ hβ hEρ hN hS (g p - π p) (g q) (g r) (hgd p)
      (fun u => hG u q) (fun u => hG u r)
    have a2 := norm_tri3_le _ hβ hN hEρ hS (π p) (g q - π q) (g r) (fun u => hP u p)
      (hgd q) (fun u => hG u r)
    have a3 := norm_tri3_le _ hβ hN hN hS (π p) (π q) (g r - π r) (fun u => hP u p)
      (fun u => hP u q) (hgd r)
    calc _ ≤ _ := norm_add₃_le
      _ ≤ n ^ 3 * (βS * (E * ρ) * N * N) + n ^ 3 * (βS * N * (E * ρ) * N) +
          n ^ 3 * (βS * N * N * (E * ρ)) := add_le_add_three a1 a2 a3
      _ = 3 * n ^ 3 * (βS * N * N * E) * ρ := by ring
  have t3 : ‖t⁻¹ * tri3 R (g p) (g q) (g r)‖ ≤ n ^ 3 * (CR * N * N * N) * ρ := by
    have hCR' : 0 ≤ CR * ‖t‖ ^ 2 := by positivity
    have a := norm_tri3_le _ hCR' hN hN hR (g p) (g q) (g r) (fun u => hG u p)
      (fun u => hG u q) (fun u => hG u r)
    rw [norm_mul, norm_inv]
    calc ‖t‖⁻¹ * ‖tri3 R (g p) (g q) (g r)‖ ≤ ‖t‖⁻¹ * (n ^ 3 * (CR * ‖t‖ ^ 2 * N * N * N)) := by
          gcongr
      _ = n ^ 3 * (CR * N * N * N) * ‖t‖ := by field_simp
      _ ≤ n ^ 3 * (CR * N * N * N) * ρ := by gcongr
  calc _ ≤ _ := norm_add₃_le
    _ ≤ 3 * κ * (1 + κ) ^ 2 * ρ + 3 * n ^ 3 * (βS * N * N * E) * ρ +
        n ^ 3 * (CR * N * N * N) * ρ := add_le_add_three t1 t2 t3
    _ = _ := by ring

/-- column data of one list -/
def ColOK {m : ℕ} (G P : Matrix (Fin m) (Fin m) ℂ) (N d e : ℝ) (lam : ℂ) : Prop :=
  ∀ α, (∀ i, ‖G i α‖ ≤ N) ∧ (∀ i, ‖P i α‖ ≤ N) ∧ ‖∑ i, G i α - lam‖ ≤ d ∧
    ∀ i, ‖G i α - P i α‖ ≤ e

theorem blk3_colOK {GA PA : Matrix (Fin m₁) (Fin m₁) ℂ} {GB PB : Matrix (Fin m₂) (Fin m₂) ℂ}
    {GC PC : Matrix (Fin m₃) (Fin m₃) ℂ} {N d e : ℝ} {lam : ℂ} (hN : 0 ≤ N) (he : 0 ≤ e)
    (hA : ColOK GA PA N d e lam) (hB : ColOK GB PB N d e lam) (hC : ColOK GC PC N d e lam) :
    (∀ u p, listOf u ≠ listOf p → blk3 GA GB GC u p = 0) ∧
    (∀ u p, ‖blk3 GA GB GC u p‖ ≤ N) ∧ (∀ u p, ‖blk3 PA PB PC u p‖ ≤ N) ∧
    (∀ p, ‖∑ u, blk3 GA GB GC u p - lam‖ ≤ d) ∧
    ∀ u p, ‖blk3 GA GB GC u p - blk3 PA PB PC u p‖ ≤ e := by
  refine ⟨fun u p h => ?_, fun u p => ?_, fun u p => ?_, fun p => ?_, fun u p => ?_⟩
  · rcases u with i | j | k <;> rcases p with i' | j' | k' <;> simp_all [blk3, listOf]
  · rcases u with i | j | k <;> rcases p with i' | j' | k' <;>
      simp [blk3, hN, (hA _).1, (hB _).1, (hC _).1]
  · rcases u with i | j | k <;> rcases p with i' | j' | k' <;>
      simp [blk3, hN, (hA _).2.1, (hB _).2.1, (hC _).2.1]
  · rcases p with i' | j' | k' <;> simp [blk3, Fintype.sum_sum_type, (hA _).2.2.1, (hB _).2.2.1,
      (hC _).2.2.1]
  · rcases u with i | j | k <;> rcases p with i' | j' | k' <;>
      simp [blk3, he, (hA _).2.2.2, (hB _).2.2.2, (hC _).2.2.2]

theorem colOK_of {m n : ℕ} {xs ys : Fin m → ℝ} (hpos : ∀ i, xs i < ys i) {a : ℝ}
    (hm : mass xs ys = a) (ha0 : 0 < a) (ha1 : a ≤ 1) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hmn : m ≤ n)
    {W : Matrix (Fin m) (Fin m) ℂ} {w : ℂ} (hre : w.re ≤ 0)
    (hW : ∀ i j, ‖W i j - (1 : Matrix (Fin m) (Fin m) ℂ) i j‖ ≤ K₁ * ‖Complex.exp w‖) :
    ColOK (W * expB xs ys w) (projE xs ys) (3 + 3 * n * K₁ + (1 + 3 * n * K₁))
      (3 * n * n * K₁ * ‖Complex.exp w‖) ((1 + 3 * n * K₁) * Real.exp (a * w.re))
      (Complex.exp (a * w)) := by
  subst hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hρ1 : Real.exp (mass xs ys * w.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  intro α
  obtain ⟨h1, h2, h3⟩ := col_facts hpos ha0 ha1 hK₁ hre hW α
  have hb1 : 3 + 3 * m * K₁ ≤ 3 + 3 * n * K₁ := by gcongr
  have hb3 : (1 + 3 * m * K₁) * Real.exp (mass xs ys * w.re) ≤
      (1 + 3 * n * K₁) * Real.exp (mass xs ys * w.re) := by gcongr
  have hnK : 0 ≤ 1 + 3 * (n : ℝ) * K₁ := by positivity
  refine ⟨fun i => (h1 i).trans (by linarith), fun i => ?_,
    h2.trans (by gcongr), fun i => (h3 i).trans hb3⟩
  calc ‖projE xs ys i α‖ = ‖(W * expB xs ys w) i α - ((W * expB xs ys w) i α - projE xs ys i α)‖ :=
        by ring_nf
    _ ≤ ‖(W * expB xs ys w) i α‖ + ‖(W * expB xs ys w) i α - projE xs ys i α‖ := norm_sub_le _ _
    _ ≤ (3 + 3 * n * K₁) + (1 + 3 * n * K₁) * 1 := by
        gcongr
        · exact (h1 i).trans hb1
        · exact (h3 i).trans (hb3.trans (by gcongr))
    _ = _ := by ring

/-- **B2.3d**: the expansion (4). -/
theorem expansion_at_one (T : Trio m₁ m₂ m₃) {a : ℝ} (hA : T.A.mass = a) (hB : T.B.mass = a)
    (hC : T.C.mass = a) (ha0 : 0 < a) (ha1 : a < 1)
    (WA : ℂ → Matrix (Fin m₁) (Fin m₁) ℂ) (WB : ℂ → Matrix (Fin m₂) (Fin m₂) ℂ)
    (WC : ℂ → Matrix (Fin m₃) (Fin m₃) ℂ) {c₁ K₁ : ℝ}
    (hWA : ∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j, ‖WA t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖)
    (hWB : ∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j, ‖WB t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖)
    (hWC : ∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j, ‖WC t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖) :
    ∃ c K : ℝ, c ≤ c₁ ∧ c < 0 ∧ ∀ w : ℂ, w.re < c → ∀ p q r : Idx m₁ m₂ m₃,
      ‖transform ((Complex.exp w)⁻¹ • T.tauZ (1 + Complex.exp w))
          (blk3 (WA (Complex.exp w) * expB T.A.b T.A.e w) (WB (Complex.exp w) * expB T.B.b T.B.e w)
            (WC (Complex.exp w) * expB T.C.b T.C.e w)) p q r -
        (Complex.exp (-((1 - 3 * a : ℝ) : ℂ) * w) * Jform p q r + SD T p q r)‖ ≤
        K * Real.exp (a * w.re) := by
  classical
  set n : ℕ := m₁ + m₂ + m₃
  set Kp := max K₁ 0
  have hKp : 0 ≤ Kp := le_max_right _ _
  set N : ℝ := 3 + 3 * n * Kp + (1 + 3 * n * Kp)
  set E : ℝ := 1 + 3 * n * Kp
  set κ : ℝ := 3 * n * n * Kp
  have hN : 0 ≤ N := by positivity
  have hE : 0 ≤ E := by positivity
  have hκ : 0 ≤ κ := by positivity
  -- bound on `S`
  set βS : ℝ := ∑ i, ∑ j, ∑ k, ‖algebraMap ℝ ℂ (-(T.K i j k : ℝ))‖
  have hβ : 0 ≤ βS := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS : ∀ u v x, ‖T.Sneg (F := ℂ) u v x‖ ≤ βS := fun u v x =>
    norm_altExtend_le _ hβ (fun i j k => le_sum3 (f := fun i j k =>
      ‖algebraMap ℝ ℂ (-(T.K i j k : ℝ))‖) (fun _ _ _ => norm_nonneg _) i j k) u v x
  -- Taylor constants
  choose Cf hCf0 hCf using fun (ijk : Fin m₁ × Fin m₂ × Fin m₃) =>
    exists_norm_one_add_zpow_sub_le (-(T.K ijk.1 ijk.2.1 ijk.2.2))
  set CR : ℝ := ∑ i, ∑ j, ∑ k, Cf (i, j, k)
  have hCR : 0 ≤ CR := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hCf0 _
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min c₁ (-Real.log 2), 3 * κ * (1 + κ) ^ 2 +
    3 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (βS * N * N * E) +
    (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ^ 3 * (CR * N * N * N), min_le_left _ _,
    (min_le_right _ _).trans_lt (by linarith), fun w hw p q r => ?_⟩
  set t := Complex.exp w
  have hwc₁ : w.re < c₁ := hw.trans_le (min_le_left _ _)
  have hwl : w.re < -Real.log 2 := hw.trans_le (min_le_right _ _)
  have hre : w.re ≤ 0 := by linarith
  have htn : ‖t‖ = Real.exp w.re := Complex.norm_exp w
  have ht0 : t ≠ 0 := Complex.exp_ne_zero w
  have htc : ‖t‖ < Real.exp c₁ := by rw [htn]; exact Real.exp_lt_exp.mpr hwc₁
  have ht2 : ‖t‖ ≤ 1 / 2 := by
    rw [htn]
    have := Real.exp_lt_exp.mpr hwl
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
    linarith
  have hρ1 : Real.exp (a * w.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have htρ : ‖t‖ ≤ Real.exp (a * w.re) := by
    rw [htn]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hlam : ‖Complex.exp (a * w)‖ = Real.exp (a * w.re) := by
    rw [Complex.norm_exp]; simp
  have hR : ∀ u v x, ‖altExtend (fun i j k => (1 + t) ^ (-(T.K i j k)) - 1 -
      ((-(T.K i j k) : ℤ) : ℂ) * t) u v x‖ ≤ CR * ‖t‖ ^ 2 := fun u v x =>
    norm_altExtend_le _ (by positivity) (fun i j k => (hCf (i, j, k) t ht2).trans
      (by gcongr; exact le_sum3 (f := fun i j k => Cf (i, j, k)) (fun _ _ _ => hCf0 _) i j k)) u v x
  have hWl : ∀ {mm : ℕ} (W : ℂ → Matrix (Fin mm) (Fin mm) ℂ),
      (∀ t : ℂ, ‖t‖ < Real.exp c₁ → ∀ i j, ‖W t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K₁ * ‖t‖) →
      ∀ i j, ‖W t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ Kp * ‖t‖ := fun W h i j =>
    (h t htc i j).trans (by gcongr; exact le_max_left _ _)
  have ha1' : a ≤ 1 := ha1.le
  have cA := colOK_of T.A.pos hA ha0 ha1' hKp (by omega : m₁ ≤ n) hre (hWl WA hWA)
  have cB := colOK_of T.B.pos hB ha0 ha1' hKp (by omega : m₂ ≤ n) hre (hWl WB hWB)
  have cC := colOK_of T.C.pos hC ha0 ha1' hKp (by omega : m₃ ≤ n) hre (hWl WC hWC)
  obtain ⟨hsupp, hG, hP, hsum, hGP⟩ := blk3_colOK hN (by positivity) cA cB cC
  have core := expansion_core T _ _ ht0 hlam hρ1 htρ hN hE hκ hβ hCR hsupp hG hP
    (fun p => (hsum p).trans (le_of_eq (by ring))) hGP hS hR p q r
  have hexp : Complex.exp (-((1 - 3 * a : ℝ) : ℂ) * w) = t⁻¹ * Complex.exp (a * w) ^ 3 := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp]
  exact core

end Fuchs
