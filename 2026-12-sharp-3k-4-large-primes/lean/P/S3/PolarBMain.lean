import P.S3.PolarBDeriv

/-!
# S3/PolarBMain — **B3.14 (iii) on the generic kernel: `PolarIIbH`**

`polarIIb_gen T hm Rsp₀ hR hsc Rsp : PolarIIbH T Rsp` for any trio with nonempty lists, a line response `Rsp₀`
(`hR`, entering through `kernel_sums`) and the named input `hsc : T.ScalarTest` (rank of `M̄` = generic rank of `ω`;
source: Lemma `w2-response` with `eq:rk`); `polarIIbH_of MM S3 hsc Rsp` for a matched minimum with its §3 data.
Every `Rsp` is allowed (the hypothesis on the list sums forces the response of `Rsp` to be proportional to that of
`Rsp₀` on the kernel).

Proof (source: w2-a6.tex, proof of `lem:w2-polar`(b), l.878–901, in matrix form on a principal block):
1. `J` with `|J| = rank ω = rank M̄`, `det M̄_J ≠ 0`, `det ω_J ≠ 0` (`exists_J`);
2. `A = ω_J⁻¹ τ(Y')_J`, so `χ(μ) = det ω_J · charpoly A`; `s A = (ω_J/s)⁻¹ τ(Y')_J` is regular with reduction
   `M̄_J⁻¹ (ι_{Ȳ} J)_J = g B₀`, `B₀ = M̄_J⁻¹ (ι_k J)_J`, `k = Ȳ/g` (`regRed_omega_div`, `regRed_tauY`, `mreg_inv`);
3. `B₀² = B₀`, `rank B₀ = 2` (`B0_idem`: derivative of `M̄ k = 0` in `t`, and the kernel sums of `M̄`);
4. the coefficient conditions (`polar_coeffs`).
-/

open MvPolynomial Circle Matrix

noncomputable section

namespace S3.PB

open PV PII PI

variable {m₁ m₂ m₃ : ℕ}

local notation "Ks" => Kst m₁ m₂ m₃
local notation "Kv" => Kvt m₁ m₂ m₃

/-- the rows of a nonsingular principal block of size `rank M` cut out the kernel -/
theorem rows_cut {F : Type*} [Field F] {D : Type*} [Fintype D] [DecidableEq D] (M : Matrix D D F) (J : Finset D)
    (hdet : (M.submatrix (Subtype.val : J → D) Subtype.val).det ≠ 0) (hrk : J.card = M.rank) (z : D → F)
    (hz : M.submatrix (Subtype.val : J → D) id *ᵥ z = 0) : M *ᵥ z = 0 := by
  set Mr := M.submatrix (Subtype.val : J → D) id with hMr
  have hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker Mr.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    ext a
    have := congrFun hx a.1
    simpa [Mr, Matrix.mulVec, dotProduct] using this
  have hrMr : Mr.rank = J.card := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_height Mr
    · have hE : Mr * (1 : Matrix D D F).submatrix id (Subtype.val : J → D) =
          M.submatrix (Subtype.val : J → D) Subtype.val := by
        ext a b; simp [Mr, Matrix.mul_apply, Matrix.one_apply]
      have h1 := Matrix.rank_mul_le_left Mr ((1 : Matrix D D F).submatrix id (Subtype.val : J → D))
      rw [hE, Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)),
        Fintype.card_coe] at h1
      exact h1
  have heq : LinearMap.ker M.mulVecLin = LinearMap.ker Mr.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker Mr.mulVecLin
    rw [Matrix.finrank_range_mulVecLin] at h1 h2
    omega
  have : z ∈ LinearMap.ker Mr.mulVecLin := by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hz
  rw [← heq, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  exact this

theorem two_ne_zero_Kv : (2 : Kv) ≠ 0 := by
  have : (2 : Kv) = algebraMap ℂ Kv 2 := (map_ofNat _ 2).symm
  rw [this, Ne, map_eq_zero_iff _ (algebraMap ℂ Kv).injective]
  norm_num

/-- `(ι_v J) v = 0` -/
theorem contractJ_self (v : Idx m₁ m₂ m₃ → Kv) : contract Jform v *ᵥ v = 0 := by
  funext a
  simp only [Matrix.mulVec, dotProduct, contract, Pi.zero_apply, Finset.sum_mul]
  have h : ∑ b, ∑ u, v u * (Jform : Idx m₁ m₂ m₃ → _ → _ → Kv) u a b * v b =
      -∑ b, ∑ u, v u * (Jform : Idx m₁ m₂ m₃ → _ → _ → Kv) u a b * v b := by
    calc ∑ b, ∑ u, v u * (Jform : Idx m₁ m₂ m₃ → _ → _ → Kv) u a b * v b
        = ∑ u, ∑ b, v u * (Jform : Idx m₁ m₂ m₃ → _ → _ → Kv) u a b * v b := Finset.sum_comm
      _ = -∑ b, ∑ u, v u * (Jform : Idx m₁ m₂ m₃ → _ → _ → Kv) u a b * v b := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Jform_swap13 x a y]
        ring
  have h2 : (2 : Kv) * ∑ b, ∑ u, v u * (Jform : Idx m₁ m₂ m₃ → _ → _ → Kv) u a b * v b = 0 := by
    linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero_Kv

/-- the list-sum matrix -/
def Umat : Matrix (Fin 3) (Idx m₁ m₂ m₃) Kv := fun l x => if listOf x = l then 1 else 0

theorem Umat_mulVec (z : Idx m₁ m₂ m₃ → Kv) (l : Fin 3) : (Umat *ᵥ z) l = listSum l z := by
  simp [Umat, Matrix.mulVec, dotProduct, Circle.listSum_apply, Finset.sum_filter]

/-- **the reduced operator is idempotent of rank two** -/
theorem B0_idem (T : Trio m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (Rsp₀ : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp₀) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (J : Finset (Idx m₁ m₂ m₃)) (hJd : (blkA J (MbK T)).det ≠ 0) (hJr : J.card = (MbK T).rank)
    (k : Idx m₁ m₂ m₃ → Kv) (hk : MbK T *ᵥ k = 0) (hks : ∀ l, listSum l k = rRespE T Rsp l) :
    ((blkA J (MbK T))⁻¹ * blkA J (contract Jform k)) * ((blkA J (MbK T))⁻¹ * blkA J (contract Jform k)) =
      (blkA J (MbK T))⁻¹ * blkA J (contract Jform k) ∧
    ((blkA J (MbK T))⁻¹ * blkA J (contract Jform k)).rank = 2 := by
  classical
  obtain ⟨Dt, hDt⟩ := exists_dt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  set M := MbK T with hMdef
  set r : Fin 3 → Kv := fun l => rRespE T Rsp l with hrdef
  set Y : Matrix (Idx m₁ m₂ m₃) (Fin 3) Kv := fun x l => Dt l (k x) with hYdef
  -- derivative of `M k = 0`
  have hMY : ∀ a l, (M * Y) a l = -∑ c, contract Jform (fun u => algebraMap ℂ Kv (eVec l u)) a c * k c := by
    intro a l
    have h0 := congrArg (Dt l) (congrFun hk a)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_zero, map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib] at h0
    have e1 : (M * Y) a l = ∑ c, M a c * Dt l (k c) := by rw [Matrix.mul_apply]
    have e2 : ∑ c, contract Jform (fun u => algebraMap ℂ Kv (eVec l u)) a c * k c =
        ∑ c, k c * Dt l (M a c) :=
      Finset.sum_congr rfl fun c _ => by rw [hMdef, dt_Mbar hDt]; ring
    rw [e1, e2]
    linear_combination h0
  -- `M Y U = ι_k J`
  have hMYU : (M * Y * (Umat : Matrix (Fin 3) (Idx m₁ m₂ m₃) Kv) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Kv) =
      contract Jform k := by
    refine Matrix.ext fun a b => ?_
    change ∑ l, (M * Y) a l * Umat l b = _
    rw [Finset.sum_eq_single (listOf b) (fun l _ hl => by simp [Umat, Ne.symm hl]) (by simp),
      show (Umat : Matrix (Fin 3) (Idx m₁ m₂ m₃) Kv) (listOf b) b = 1 by simp [Umat], mul_one, hMY]
    simp only [contract]
    rw [← Finset.sum_neg_distrib]
    calc ∑ c, -((∑ u, algebraMap ℂ Kv (eVec (listOf b) u) * Jform u a c) * k c)
        = ∑ c, k c * ∑ u, algebraMap ℂ Kv (eVec (listOf b) u) * Jform c a u := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Jform_swap13 u a c]; ring
      _ = ∑ c, k c * Jform c a b := Finset.sum_congr rfl fun c _ => by rw [sum_eVec_J3 hm]
  -- the hypotheses of `idem_B0`
  have hUY : (Umat : Matrix (Fin 3) (Idx m₁ m₂ m₃) Kv) * Y = 1 := by
    refine Matrix.ext fun l m => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ x, Umat l x * Y x m = Dt m (listSum l k) := by
      rw [Circle.listSum_apply, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Umat, hYdef]; split_ifs <;> simp
    rw [this, hks, dt_rResp hDt]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hr : r ≠ 0 := fun h => rRespE_ne_zero T Rsp 0 (congrFun h 0)
  -- `r v` with sums `r`
  set rv : Idx m₁ m₂ m₃ → Kv := fun u => r (listOf u) * algebraMap ℂ Kv (eVec (listOf u) u)
  have hrv : Umat *ᵥ rv = r := by
    ext l
    rw [Umat_mulVec, Circle.listSum_apply]
    obtain ⟨a₀, ha₀⟩ := hm l
    have hh : ∀ u ∈ Finset.univ.filter (fun u : Idx m₁ m₂ m₃ => listOf u = l),
        rv u = r l * algebraMap ℂ Kv (eVec l u) := fun u hu => by
      simp only [rv]; rw [(Finset.mem_filter.1 hu).2]
    rw [Finset.sum_congr rfl hh, ← Finset.mul_sum, ← map_sum, sum_eVec ha₀, map_one, mul_one]
  have hYr : M *ᵥ (Y *ᵥ r) = 0 := by
    rw [← hrv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMYU]
    have : contract Jform k = contract Jform rv := by
      ext a b
      exact contract_J_congr _ _ (fun l => by
        rw [hks l]; have := congrFun hrv l; rw [Umat_mulVec] at this; exact this.symm) a b
    rw [this, contractJ_self]
  -- kernel sums (the line response of `S3`)
  have hksum := kernel_sums T Rsp₀ hR hm k (fun a => congrFun hk a)
  obtain ⟨g0, hg0⟩ := hksum
  have hg0ne : g0 ≠ 0 := by
    rintro rfl
    have := hg0 0
    rw [mul_zero, ← Circle.listSum_apply, hks] at this
    exact rRespE_ne_zero T Rsp 0 this
  have hker : ∀ z, M *ᵥ z = 0 → ∃ c : Kv, Umat *ᵥ z = c • r := by
    intro z hz
    obtain ⟨g', hg'⟩ := kernel_sums T Rsp₀ hR hm z (fun a => congrFun hz a)
    refine ⟨g' / g0, ?_⟩
    ext l
    rw [Umat_mulVec, Circle.listSum_apply, hg' l, Pi.smul_apply, smul_eq_mul]
    have h1 := hg0 l
    rw [← Circle.listSum_apply, hks] at h1
    simp only [hrdef]
    rw [h1]
    field_simp
  have hrow := rows_cut M J hJd hJr
  have hN : IsUnit (M.submatrix (Subtype.val : J → Idx m₁ m₂ m₃) Subtype.val).det := isUnit_iff_ne_zero.2 hJd
  obtain ⟨h1, h2⟩ := idem_B0 M Umat Y J hN hrow r hr hker hUY hYr
  rw [hMYU] at h1 h2
  exact ⟨h1, h2⟩

end S3.PB
