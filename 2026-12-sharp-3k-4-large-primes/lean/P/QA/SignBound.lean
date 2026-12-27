import P.QA.PvalDet
import P.QA.NVGen

/-!
# QA/SignBound — `𝒫(σ_z)(x, y, ·, ·)` is a compressed determinant at every point of maximal rank

* `bonKer_le_bD`: at a point `x` of maximal rank of `ι_x τ_z` (over `ℂ`), every combination of second forms of
  directions in single lists has rank `≤ b_D` (the generic minors `QA.minors_D` vanish).
* **`maxRank_det`**: at such a point and for **all** directions `y`, `𝒫(σ_z)(x, y, U, W) = det(Uᵀ B W)` for one `B`
  of rank `≤ q = (2r + b_D)ν` whose left kernel lies in `ker(ι_x τ_z)ᵀ ⊗ ℂ^ν`.
-/

open Matrix Circle Module

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

theorem bonKer_le_bD {z : ℂ} (hz : z ≠ 0) {x : Idx m₁ m₂ m₃ → ℂ} (hx : (contract (T.tauZ z) x).rank = twoR T)
    {N : ℕ} (il : Fin N → Fin 3) {p q : Fin N → Idx m₁ m₂ m₃ → ℂ} (hp : ∀ α, p α ∈ onList (il α))
    (hq : ∀ α, q α ∈ onList (il α)) {Z : Fin N → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hd : ThetaData (tri (T.tauZ z)) ⊤ ⊤ x p q Z) :
    finrank ℂ (LinearMap.range (BonKer (tri (T.tauZ z)) ⊤ x p Z)) ≤ bDs T := by
  have h1 := rank_ThM_D T hz hx hd
  by_contra hlt
  push Not at hlt
  have h4 : (N + 2) * twoR T + bDs T <
      (ThM (MP T z x) (fun α => MP T z (p α)) fun α => MP T z (q α)).rank := by rw [h1]; omega
  obtain ⟨r₁, c₁, h5⟩ := Matrix.exists_submatrix_det_ne_zero
    (ThM (MP T z x) (fun α => MP T z (p α)) fun α => MP T z (q α))
  have h6 := minors_D T z x il p q h4 r₁ c₁
  have e4 : ∀ α, onL (il α) (p α) = p α := fun α => onL_eq_self (hp α)
  have e5 : ∀ α, onL (il α) (q α) = q α := fun α => onL_eq_self (hq α)
  simp only [e4, e5] at h6
  exact h5 h6

theorem prjV_mem (i : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ) : Fuchs.prjV i v ∈ onList i := fun u hu => by
  simp only [Fuchs.prjV, lst_eq_listOf, hu, if_false]

/-- a matrix with injective `mulVec` between index types of the same size is invertible -/
theorem exists_inv_of_inj {F n m : Type*} [Field F] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (P : Matrix n m F) (hc : Fintype.card m = Fintype.card n) (hinj : ∀ v, P *ᵥ v = 0 → v = 0) :
    ∃ P' : Matrix m n F, P * P' = 1 ∧ P' * P = 1 := by
  classical
  obtain e : m ≃ n := Fintype.equivOfCardEq hc
  set S : Matrix n n F := P.submatrix id e.symm
  have hS : S.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hv0 ?_
    have : P *ᵥ (v ∘ e) = 0 := by
      rw [← hv]; funext i
      simp only [mulVec, dotProduct, S, submatrix_apply, id]
      exact (Fintype.sum_equiv e.symm _ _ (fun j => by simp)).symm
    have h2 := hinj _ this
    funext i
    have := congrFun h2 (e.symm i)
    simpa using this
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  refine ⟨S⁻¹.submatrix e id, ?_, ?_⟩
  · have : P * S⁻¹.submatrix e id = S * S⁻¹ := by
      ext i j
      simp only [Matrix.mul_apply, S, submatrix_apply, id]
      exact Fintype.sum_equiv e _ _ (fun k => by simp)
    rw [this, mul_nonsing_inv _ hSu]
  · have h1 : S⁻¹ * S = 1 := nonsing_inv_mul _ hSu
    ext i j
    have := congrFun (congrFun h1 (e i)) (e j)
    simp only [Matrix.mul_apply, S, submatrix_apply, id, Matrix.one_apply, Equiv.symm_apply_apply,
      EmbeddingLike.apply_eq_iff_eq] at this ⊢
    exact this

theorem vecMul_of_mulVec {n k : Type*} [Fintype n] [Fintype k] {R : Type*} [CommRing R] (V : Matrix n k R) (d : k → R)
    {l : Type*} (N : Matrix n l R) : (V *ᵥ d) ᵥ* N = d ᵥ* (Vᵀ * N) := by
  rw [← vecMul_transpose, vecMul_vecMul]

theorem inj_fromCols_left {h r : ℕ} (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (H : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ)
    (V Z : Matrix (Idx m₁ m₂ m₃) (Fin r) ℂ) (hH : ∀ w, H *ᵥ w = 0 → w = 0) (hHL : Hᵀ * M = 0)
    (hA : IsUnit (Vᵀ * M * Z).det) : ∀ v, fromCols H V *ᵥ v = 0 → v = 0 := by
  intro v hv
  rw [← Sum.elim_comp_inl_inr v, fromCols_mulVec_sumElim] at hv
  have h1 : (v ∘ Sum.inr) ᵥ* (Vᵀ * M * Z) = 0 := by
    have e : V *ᵥ (v ∘ Sum.inr) = -(H *ᵥ (v ∘ Sum.inl)) := eq_neg_of_add_eq_zero_right hv
    rw [Matrix.mul_assoc, ← vecMul_of_mulVec, e, neg_vecMul, vecMul_of_mulVec, ← Matrix.mul_assoc, hHL,
      Matrix.zero_mul, vecMul_zero, neg_zero]
  have hd : v ∘ Sum.inr = 0 := by
    have := congrArg (fun w => w ᵥ* (Vᵀ * M * Z)⁻¹) h1
    simp only [vecMul_vecMul, mul_nonsing_inv _ hA, vecMul_one, zero_vecMul] at this
    exact this
  rw [hd, mulVec_zero, add_zero] at hv
  have hc := hH _ hv
  funext i; rcases i with i | i
  · exact congrFun hc i
  · exact congrFun hd i

theorem inj_fromCols_right {h r : ℕ} (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (H : Matrix (Idx m₁ m₂ m₃) (Fin h) ℂ)
    (V Z : Matrix (Idx m₁ m₂ m₃) (Fin r) ℂ) (hH : ∀ w, H *ᵥ w = 0 → w = 0) (hHR : M * H = 0)
    (hA : IsUnit (Vᵀ * M * Z).det) : ∀ v, fromCols H Z *ᵥ v = 0 → v = 0 := by
  intro v hv
  rw [← Sum.elim_comp_inl_inr v, fromCols_mulVec_sumElim] at hv
  have h1 : (Vᵀ * M * Z) *ᵥ (v ∘ Sum.inr) = 0 := by
    have e : Z *ᵥ (v ∘ Sum.inr) = -(H *ᵥ (v ∘ Sum.inl)) := eq_neg_of_add_eq_zero_right hv
    rw [← mulVec_mulVec, e, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc, hHR, Matrix.mul_zero, zero_mulVec,
      neg_zero]
  have hd : v ∘ Sum.inr = 0 := by
    have := congrArg (fun w => (Vᵀ * M * Z)⁻¹ *ᵥ w) h1
    simp only [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec, mulVec_zero] at this
    exact this
  rw [hd, mulVec_zero, add_zero] at hv
  have hc := hH _ hv
  funext i; rcases i with i | i
  · exact congrFun hc i
  · exact congrFun hd i

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`𝒫(σ_z)(x, y, ·, ·)` is a compressed determinant at every point of maximal rank** -/
theorem maxRank_det {z : ℂ} (hz : 0 < z.im) {x : Idx m₁ m₂ m₃ → ℂ} (hx : (contract (T.tauZ z) x).rank = twoR T)
    {n₀ : ℕ} (il : Fin n₀ → Fin 3) {q : ℕ} (hq : q = twoR T * 2 ^ n₀ + bDs T * 2 ^ n₀)
    (y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ) :
    ∃ B : Matrix (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) ℂ, B.rank ≤ q ∧
      (∀ Y, Bᵀ *ᵥ Y = 0 → ∀ e, (fun a => Y (a, e)) ᵥ* contract (T.tauZ z) x = 0) ∧
      ∀ U W : Matrix (Idx m₁ m₂ m₃ × Fuchs.Ax n₀) (Fin q) ℂ,
        Fuchs.Pval il (2 * (bDs T * 2 ^ n₀)) (Fuchs.sig T z) (Fuchs.kOf x y U W) = (Uᵀ * B * W).det := by
  classical
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set c : ℂ := (z - 1)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (sub_ne_zero.mpr fun h => by simp [h] at hz)
  set M₀ := contract (T.tauZ z) x
  have hsig : ∀ y, Fuchs.ctrS (Fuchs.sig T z) y = c • contract (T.tauZ z) y := fun y => by
    rw [Fuchs.sig, Fuchs.ctrS_smul, Fuchs.ctrS_eq_contract]
  have hrk0 : (Fuchs.ctrS (Fuchs.sig T z) x).rank = twoR T := by
    rw [hsig, Fuchs.rank_smul_ne_zero hc, hx]
  obtain ⟨f, g, hfg⟩ := Fuchs.exists_det_submatrix_ne_zero (Fuchs.ctrS (Fuchs.sig T z) x) _ hrk0.ge
  have hA : IsUnit ((Fuchs.selI f)ᵀ * Fuchs.ctrS (Fuchs.sig T z) x * Fuchs.selI g).det := by
    rw [Fuchs.selI_conj]; exact isUnit_iff_ne_zero.mpr hfg
  -- a basis of the radical
  set 𝓛 := tri (T.tauZ z)
  set K := LinearMap.ker (resU 𝓛 ⊤ x)
  have : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
  let b : Basis (Fin (finrank ℂ K)) ℂ K := Module.finBasis ℂ K
  set H : Matrix (Idx m₁ m₂ m₃) (Fin (finrank ℂ K)) ℂ := fun u i => (b i).1.1 u
  have hsk : ∀ a a', 𝓛 x a a' = -𝓛 x a' a := fun a a' => tri_skew _ x a a'
  have hbK : ∀ i, ∀ y, 𝓛 x (b i).1.1 y = 0 := fun i y =>
    LinearMap.congr_fun (LinearMap.mem_ker.mp (b i).2) ⟨y, trivial⟩
  have hHL : ∀ i, (fun u => H u i) ᵥ* M₀ = 0 := fun i => by
    funext u
    have := hbK i (Pi.single u 1)
    rw [tri_apply, dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this
  have hHR : ∀ i, M₀ *ᵥ (fun u => H u i) = 0 := fun i => by
    funext u
    have := hbK i (Pi.single u 1)
    rw [hsk, tri_apply, single_one_dotProduct, neg_eq_zero] at this
    exact this
  have hL : Hᵀ * Fuchs.ctrS (Fuchs.sig T z) x = 0 := by
    rw [hsig, Matrix.mul_smul]
    refine smul_eq_zero_of_right _ ?_
    ext i u
    exact congrFun (hHL i) u
  have hR : Fuchs.ctrS (Fuchs.sig T z) x * H = 0 := by
    rw [hsig, Matrix.smul_mul]
    refine smul_eq_zero_of_right _ ?_
    ext u i
    exact congrFun (hHR i) u
  -- the dimension of the radical
  have hdim : finrank ℂ K + twoR T = Fintype.card (Idx m₁ m₂ m₃) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (resU 𝓛 ⊤ x)
    rw [finrank_resU_top 𝓛 x M₀ (fun a b => tri_apply _ _ _ _), hx, finrank_top, Module.finrank_pi] at h1
    change twoR T + finrank ℂ K = _ at h1
    omega
  have hcol : LinearIndependent ℂ fun i u => H u i := by
    have h1 := b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have h2 := h1.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    exact h2
  have hHind : ∀ w : Fin (finrank ℂ K) → ℂ, H *ᵥ w = 0 → w = 0 := by
    intro w hw
    have h1 : ∑ i, w i • (fun u => H u i) = 0 := by
      rw [← hw]; funext u; simp [mulVec, dotProduct, mul_comm]
    exact funext fun i => (Fintype.linearIndependent_iff.mp hcol) w h1 i
  have hcard : Fintype.card (Fin (finrank ℂ K) ⊕ Fin (twoR T)) = Fintype.card (Idx m₁ m₂ m₃) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim]
  obtain ⟨PL', hPL, hPL'⟩ := exists_inv_of_inj _ hcard
    (inj_fromCols_left _ H (Fuchs.selI f) (Fuchs.selI g) hHind hL hA)
  obtain ⟨PR', hPR, hPR'⟩ := exists_inv_of_inj _ hcard
    (inj_fromCols_right _ H (Fuchs.selI f) (Fuchs.selI g) hHind hR hA)
  -- the sign blocks
  set p : Fin n₀ → Idx m₁ m₂ m₃ → ℂ := fun α => Fuchs.prjV (il α) (y (α, 0))
  set q' : Fin n₀ → Idx m₁ m₂ m₃ → ℂ := fun α => Fuchs.prjV (il α) (y (α, 1))
  have hp : ∀ α, p α ∈ onList (il α) := fun α => prjV_mem _ _
  have hq' : ∀ α, q' α ∈ onList (il α) := fun α => prjV_mem _ _
  have MF : MaxFam (tri (T.tauZ z)) ⊤ ⊤ x := by
    refine ⟨trivial, fun ξ a b => tri_skew _ ξ a b, fun ξ _ => ?_⟩
    rw [finrank_resU_top _ ξ (contract (T.tauZ z) ξ) (fun a b => tri_apply _ _ _ _),
      finrank_resU_top _ x (contract (T.tauZ z) x) (fun a b => tri_apply _ _ _ _), hx]
    exact rank_tauZ_le_gen T hz0 ξ
  obtain ⟨Z, hd⟩ := MF.thetaData p q' (fun _ => trivial) (fun _ => trivial)
  have hblk : ∀ e, (Fuchs.Gsign il (Fuchs.sig T z) x y (Fuchs.selI f) (Fuchs.selI g) H H e).rank ≤ bDs T := by
    intro e
    have hKU : ∀ i, (b i).1.1 ∈ HU 𝓛 ⊤ x := fun i =>
      ⟨trivial, fun u _ => by rw [hsk, hbK, neg_zero]⟩
    have hde : ThetaData (tri (T.tauZ z)) ⊤ ⊤ x (fun α => (sgn e α : ℂ) • p α) q' Z :=
      ⟨hd.hUW, hd.skew, fun α h hh h' hh' => by
        rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hd.killp α h hh h' hh', smul_zero],
        hd.memZ, hd.solZ⟩
    have hent : ∀ i j, Fuchs.Gsign il (Fuchs.sig T z) x y (Fuchs.selI f) (Fuchs.selI g) H H e i j =
        c * BonKer 𝓛 ⊤ x (fun α => (sgn e α : ℂ) • p α) Z (b i) (b j) := by
      intro i j
      rw [BonKer_apply, Finset.mul_sum, Fuchs.Gsign, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      have h1 : Fuchs.Cab il (Fuchs.sig T z) x y (Fuchs.selI f) (Fuchs.selI g) H H (α, 0) (α, 1) i j =
          c * 𝓛 (p α) (b i).1.1 (Z α (b j).1.1) := by
        have hw := second_eq (Fuchs.ctrS (Fuchs.sig T z) x) (c • contract (T.tauZ z) (q' α))
          (c • contract (T.tauZ z) (p α)) (Fuchs.selI f) (Fuchs.selI g) hA hrk0.le (fun u => H u i)
          (fun u => H u j) (Z α fun u => H u j) (by
            rw [hsig, smul_mulVec, smul_mulVec]
            congr 1
            funext u
            have := hd.solZ α _ (show (fun u => H u j) ∈ KW 𝓛 ⊤ ⊤ x from hKU j) (Pi.single u 1) trivial
            rw [tri_apply, tri_apply, single_one_dotProduct, single_one_dotProduct] at this
            exact this) (fun k hk => by
            rw [smul_mulVec, dotProduct_smul, ← tri_apply]
            have hk' : k ∈ HU 𝓛 ⊤ x := by
              refine ⟨trivial, fun u _ => ?_⟩
              rw [tri_apply]
              rw [hsig, smul_mulVec] at hk
              rw [(smul_eq_zero.mp hk).resolve_left hc, dotProduct_zero]
            rw [show tri (T.tauZ z) (p α) (fun u => H u i) k = 0 from hd.killp α _ (hKU i) _ hk', smul_zero])
        rw [smul_mulVec, dotProduct_smul, ← tri_apply, smul_eq_mul] at hw
        refine Eq.trans ?_ hw.symm
        simp only [Fuchs.Cab, hsig]
        have := entry_dot H H (c • contract (T.tauZ z) (p α) * Fuchs.selI g *
          ((Fuchs.selI f)ᵀ * (c • contract (T.tauZ z) x) * Fuchs.selI g)⁻¹ *
          ((Fuchs.selI f)ᵀ * (c • contract (T.tauZ z) (q' α)))) i j
        simp only [Matrix.mul_assoc, ← mulVec_mulVec] at this ⊢
        exact this
      rw [Matrix.smul_apply, h1, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
      simp only [sgn, smul_eq_mul]
      ring
    have hrkB := bonKer_le_bD T hz0 hx il (fun α => Submodule.smul_mem _ _ (hp α)) hq' hde
    rw [← rank_BonKer_basis 𝓛 ⊤ x (fun α => (sgn e α : ℂ) • p α) Z b] at hrkB
    have hG : Fuchs.Gsign il (Fuchs.sig T z) x y (Fuchs.selI f) (Fuchs.selI g) H H e =
        c • Matrix.of (fun i j => BonKer 𝓛 ⊤ x (fun α => (sgn e α : ℂ) • p α) Z (b i) (b j)) := by
      ext i j; rw [hent, Matrix.smul_apply, of_apply, smul_eq_mul]
    rw [hG, Fuchs.rank_smul_ne_zero hc]; exact hrkB
  obtain ⟨B, hB, hker, hdet⟩ := Fuchs.pval_eq_det il (Fuchs.sig T z) x y (Fuchs.selI f) (Fuchs.selI g) hA
    (Fuchs.rank_sig_le_twoR T hz) H H hL hR PL' PR' hPL hPL' hPR hPR' hblk hq
  refine ⟨B, hB, fun Y hY e => ?_, hdet⟩
  obtain ⟨v, hv⟩ := hker Y hY
  have e1 : (fun a => Y (a, e)) = H *ᵥ fun i => v (i, e) := by
    funext a
    rw [hv]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e1, vecMul_of_mulVec]
  have : Hᵀ * M₀ = 0 := by
    ext i u; exact congrFun (hHL i) u
  rw [this, vecMul_zero]

end QA
