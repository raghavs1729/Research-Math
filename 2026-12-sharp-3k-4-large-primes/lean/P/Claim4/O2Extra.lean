import P.Claim4.AdaptedBlock
import P.Grid.MinorOrder
import P.Poly.GenericRank

/-!
# The extra order of (O2), abstractly (paper w1-second.tex, (O2), second half)

Let `M₀(T) = (T − ξ) N₁(T)` and `M(T) = (T − ξ) M₁(T)` be polynomial matrices (`N₁` alternating) and `D` an adapted
basis of the pencil `M₀ + δ M` over `ℂ(T)`, `β = rank Γ`, `q = r + β`, and `𝒫_{I,J}` polynomials whose images are
the order-`q` minors of `𝓛_*` (`hP`; for the grid pencil these are `minorP`, SixBase.lean). If `N₁(ξ)` has a
principal block `c` (of size `m`) with `det N₁(ξ)_{cc} ≠ 0` and `rank M₀ ≤ m` over `ℂ(T)` (**constant rank at `ξ`**),
then (`minor_dvd_extra`)

  `(T − ξ)^{q + β − γ} ∣ 𝒫_{I,J}`,   `γ = rank ΓB(N₁(ξ), M₁(ξ))`

(`ΓB = d³ Γ` of the explicit adapted basis at `ξ`, AdaptedBlock.lean). Proof: the explicit adapted basis `D₁` of the
same pencil over `ℂ(T)` has the same `r`, `rank Γ` (both are determined by the pencil: `Adapted.r_eq_rank`,
`Adapted.r_add_rank_add`) and the same `δ^{2β}`-coefficients, so the same minors of `𝓛_*` (`Adapted.minor_eq`); its
`d⁵ 𝓛_*` is the polynomial matrix `NB(M₀, M) = (T − ξ)^{5m+1} NB(N₁, M₁)` (`NB_smul`), whose rank at `ξ` is at most
`m + γ` (`rank_NB_le`); `Grid.pow_dvd_minor_of_rank` gives the order, and `d(ξ) ≠ 0` removes the factor `d^{5q}`.

Also `exists_principal_block` (an alternating matrix of rank `k` over a field has a nonsingular principal `k`-block)
and `rank_eval_le` (rank at a point `≤` rank over `ℂ(T)`).
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Claim4

/-! ### facts about adapted bases -/

section adapted

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {M₀ M : Matrix ι ι K}

theorem Adapted.r_eq_rank (D : Adapted M₀ M) : M₀.rank = D.r := by
  have e := D.back M₀
  rw [D.h₀] at e
  have h := congrArg Matrix.rank e
  rw [h, D.rank_conj, rank_fromBlocks_unit _ D.hA, Matrix.rank_zero, add_zero]

theorem Adapted.r_add_rank_add (D : Adapted M₀ M) :
    D.r + D.Γ.rank + finrank K (Circle.radSpace M₀ M) = Fintype.card ι := by
  have h1 := LinearMap.finrank_range_add_finrank_ker D.lstar.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, D.rank_lstar, Module.finrank_fintype_fun_eq_card] at h1
  have h2 : LinearMap.ker D.lstar.mulVecLin = Circle.radSpace M₀ M := by
    ext Y; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact D.mulVec_lstar_eq_zero_iff Y
  rw [h2] at h1
  exact h1

theorem Adapted.rank_Γ_eq (D D' : Adapted M₀ M) : D.Γ.rank = D'.Γ.rank := by
  have h1 := D.r_add_rank_add
  have h2 := D'.r_add_rank_add
  have h3 := D.r_eq_rank
  have h4 := D'.r_eq_rank
  omega

/-- two adapted bases of the same pencil give the same minors of `𝓛_*` -/
theorem Adapted.minor_eq (D D' : Adapted M₀ M) {q : ℕ} (hq : q = D.r + D.Γ.rank) (I J : Fin q → ι) :
    (D.lstar.submatrix I J).det = (D'.lstar.submatrix I J).det := by
  have hq' : q = D'.r + D.Γ.rank := by rw [hq, ← D.r_eq_rank, ← D'.r_eq_rank]
  obtain ⟨u, hu, hu0⟩ := D.lead_minor_adapted hq le_rfl I J
  obtain ⟨u', hu', hu0'⟩ := D'.lead_minor_adapted hq' (le_of_eq (D.rank_Γ_eq D').symm) I J
  rw [hu] at hu'
  have : u = u' := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hu'
  rw [← hu0, ← hu0', this]

/-- first-order vanishing from an adapted basis -/
theorem Adapted.first_order (D : Adapted M₀ M) (z z' : ι → K) (hz : M₀ *ᵥ z = 0) (hz' : M₀ *ᵥ z' = 0) :
    z ⬝ᵥ (M *ᵥ z') = 0 := by
  rw [D.mulVec_M₀_eq_zero_iff] at hz hz'
  rw [D.dot_conj, D.h₁]
  set v := D.H *ᵥ z
  set v' := D.H *ᵥ z'
  have hv : v = Sum.elim (0 : Fin D.r → K) (v ∘ Sum.inr) := by
    funext i; rcases i with i | i
    · exact congrFun hz i
    · rfl
  have hv' : v' = Sum.elim (0 : Fin D.r → K) (v' ∘ Sum.inr) := by
    funext i; rcases i with i | i
    · exact congrFun hz' i
    · rfl
  rw [hv, hv', fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type]

end adapted

/-! ### homogeneity of the polynomial formula -/

section homog

variable {R : Type*} [CommRing R] {m s : ℕ} (u : R) (N M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) R)

theorem dB_smul : dB (u • N) = u ^ m * dB N := by
  rw [dB, dB, show (u • N).toBlocks₁₁ = u • N.toBlocks₁₁ from rfl, det_smul, Fintype.card_fin]

theorem adj_smul_mul (A : Matrix (Fin m) (Fin m) R) {k : Type*} (B : Matrix (Fin m) k R) :
    (u • A).adjugate * (u • B) = u ^ m • (A.adjugate * B) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact i.elim0
  · rw [adjugate_smul, Fintype.card_fin, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ,
      Nat.sub_add_cancel hm]

theorem ZB_smul : ZB (u • N) = u ^ m • ZB N := by
  rw [ZB, ZB, show (u • N).toBlocks₁₁ = u • N.toBlocks₁₁ from rfl,
    show (u • N).toBlocks₁₂ = u • N.toBlocks₁₂ from rfl, adj_smul_mul, smul_neg]

theorem bB_smul : bB (u • N) (u • M) = u ^ (m + 1) • bB N M := by
  rw [bB, bB, ZB_smul, dB_smul, show (u • M).toBlocks₁₁ = u • M.toBlocks₁₁ from rfl,
    show (u • M).toBlocks₁₂ = u • M.toBlocks₁₂ from rfl]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, pow_succ]
  congr 2 <;> ring

theorem cB_smul : cB (u • N) (u • M) = u ^ (m + 1) • cB N M := by
  rw [cB, cB, ZB_smul, dB_smul, show (u • M).toBlocks₁₁ = u • M.toBlocks₁₁ from rfl,
    show (u • M).toBlocks₂₁ = u • M.toBlocks₂₁ from rfl, transpose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, pow_succ]
  congr 2 <;> ring

theorem ΓB_smul : ΓB (u • N) (u • M) = u ^ (3 * m + 1) • ΓB N M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i j
    simp [ΓB, Matrix.mul_apply]
  rw [ΓB, ΓB, bB_smul, cB_smul, show (u • N).toBlocks₁₁ = u • N.toBlocks₁₁ from rfl, adjugate_smul,
    Fintype.card_fin]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_neg]
  congr 2
  rw [← pow_add, ← pow_add]
  congr 1; omega

theorem HB_smul : HB (u • N) = u ^ m • HB N := by
  rw [HB, HB, ZB_smul, dB_smul, fromBlocks_smul]
  simp [smul_smul, smul_neg]

theorem NB_smul : NB (u • N) (u • M) = u ^ (5 * m + 1) • NB N M := by
  rw [NB, NB, HB_smul, ΓB_smul, dB_smul, show (u • N).toBlocks₁₁ = u • N.toBlocks₁₁ from rfl]
  have e : fromBlocks ((u ^ m * dB N) ^ 3 • (u • N.toBlocks₁₁)) 0 0 (u ^ (3 * m + 1) • ΓB N M) =
      u ^ (3 * m + 1) • fromBlocks (dB N ^ 3 • N.toBlocks₁₁) 0 0 (ΓB N M) := by
    rw [fromBlocks_smul, smul_zero, smul_zero, smul_smul, smul_smul]
    congr 2; ring
  rw [e]
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← pow_add, ← pow_add]; congr 1; omega

end homog

/-! ### principal blocks and specialization -/

section principal

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem injective_of_det_ne_zero {k : ℕ} (B : Matrix ι ι F) (r c : Fin k → ι) (h : (B.submatrix r c).det ≠ 0) :
    Function.Injective c := by
  intro a b hab
  by_contra hne
  apply h
  apply Matrix.det_zero_of_column_eq hne
  intro i; simp [hab]

/-- **an alternating matrix has a nonsingular principal block of size its rank** -/
theorem exists_principal_block (B : Matrix ι ι F) (hB : Bᵀ = -B) :
    ∃ c : Fin B.rank → ι, (B.submatrix c c).det ≠ 0 := by
  classical
  obtain ⟨r, c, h⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero B
  refine ⟨c, fun h0 => ?_⟩
  have hc := injective_of_det_ne_zero B r c h
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set E : (Fin B.rank → F) →ₗ[F] (ι → F) := Matrix.mulVecLin ((1 : Matrix ι ι F).submatrix id c)
  have hE : ∀ w' a, E w' (c a) = w' a := fun w' a => by
    simp [E, Matrix.mulVec, dotProduct, Matrix.one_apply, hc.eq_iff]
  have hEB : ∀ w', B *ᵥ E w' = (B.submatrix id c) *ᵥ w' := fun w' => by
    simp only [E, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    congr 1; ext i a; simp [Matrix.mul_apply, Matrix.one_apply]
  -- `range E ⊓ ker B = ⊥`
  have hinf : LinearMap.range E ⊓ LinearMap.ker B.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf] at hv
    obtain ⟨⟨w', rfl⟩, hv⟩ := hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hEB] at hv
    have : (B.submatrix r c) *ᵥ w' = 0 := funext fun a => by
      have := congrFun hv (r a); simpa [Matrix.mulVec, dotProduct] using this
    rw [Matrix.eq_zero_of_mulVec_eq_zero h this, map_zero]; exact Submodule.zero_mem _
  have hEinj : Function.Injective E := fun w₁ w₂ h12 => funext fun a => by
    rw [← hE w₁ a, ← hE w₂ a, h12]
  have hdimE : finrank F (LinearMap.range E) = B.rank := by
    rw [LinearMap.finrank_range_of_inj hEinj, Module.finrank_fin_fun]
  have hsup : LinearMap.range E ⊔ LinearMap.ker B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range E) (LinearMap.ker B.mulVecLin)
    have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Matrix.finrank_range_mulVecLin] at h2
    rw [hinf, finrank_bot] at h1
    omega
  -- `B (E w)` is orthogonal to everything
  have hperp : ∀ z, z ⬝ᵥ (B *ᵥ E w) = 0 := by
    intro z
    have hz : z ∈ LinearMap.range E ⊔ LinearMap.ker B.mulVecLin := hsup ▸ Submodule.mem_top
    obtain ⟨y, ⟨w', rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 hz
    rw [add_dotProduct]
    have h1 : E w' ⬝ᵥ (B *ᵥ E w) = 0 := by
      have hvS : ∀ v : ι → F, v ᵥ* ((1 : Matrix ι ι F).submatrix id c) = fun a => v (c a) := by
        intro v; funext a; simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
      rw [dotProduct_comm]
      show (B *ᵥ E w) ⬝ᵥ (((1 : Matrix ι ι F).submatrix id c) *ᵥ w') = 0
      rw [Matrix.dotProduct_mulVec, hvS, hEB]
      have h3 : (fun a => ((B.submatrix id c) *ᵥ w) (c a)) = 0 := by
        funext a
        have := congrFun hw a
        simpa [Matrix.mulVec, dotProduct] using this
      rw [h3, zero_dotProduct]
    have h2 : k ⬝ᵥ (B *ᵥ E w) = 0 := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hk
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, Matrix.neg_mulVec, hk, neg_zero,
        zero_dotProduct]
    rw [h1, h2, add_zero]
  have hBE : B *ᵥ E w = 0 := funext fun i => by
    have := hperp (Pi.single i 1)
    simpa using this
  have hmem : E w ∈ LinearMap.range E ⊓ LinearMap.ker B.mulVecLin :=
    Submodule.mem_inf.2 ⟨⟨w, rfl⟩, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hBE⟩
  rw [hinf] at hmem
  exact hw0 (hEinj (by rw [(Submodule.mem_bot F).1 hmem, map_zero]))

/-- the block coordinates of an injective `c` -/
def blockEquiv {m : ℕ} (c : Fin m → ι) (hc : Function.Injective c) :
    Fin m ⊕ Fin (Fintype.card {i // i ∉ Set.range c}) ≃ ι :=
  (Equiv.sumCongr (Equiv.ofInjective c hc) (Fintype.equivFin {i // i ∉ Set.range c}).symm).trans
    (Equiv.sumCompl fun i => i ∈ Set.range c)

theorem blockEquiv_inl {m : ℕ} (c : Fin m → ι) (hc : Function.Injective c) (a : Fin m) :
    blockEquiv c hc (Sum.inl a) = c a := by
  simp [blockEquiv]

theorem toBlocks₁₁_blockEquiv {R : Type*} {m : ℕ} (c : Fin m → ι) (hc : Function.Injective c)
    (B : Matrix ι ι R) : (B.submatrix (blockEquiv c hc) (blockEquiv c hc)).toBlocks₁₁ = B.submatrix c c := by
  ext a b; simp [toBlocks₁₁, blockEquiv_inl]

end principal

theorem rank_eval_le {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Matrix ι κ ℂ[X]) (ξ : ℂ) :
    (P.map (Polynomial.eval ξ)).rank ≤ (P.map (algebraMap ℂ[X] (FractionRing ℂ[X]))).rank := by
  obtain ⟨r, c, h⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero (P.map (Polynomial.eval ξ))
  apply CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ r c
  have e1 : Polynomial.eval ξ (P.submatrix r c).det = ((P.map (Polynomial.eval ξ)).submatrix r c).det :=
    RingHom.map_det (Polynomial.evalRingHom ξ) (P.submatrix r c)
  have e2 : ((P.map (algebraMap ℂ[X] (FractionRing ℂ[X]))).submatrix r c).det =
      algebraMap ℂ[X] (FractionRing ℂ[X]) (P.submatrix r c).det := by
    rw [RingHom.map_det]; rfl
  rw [e2]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => h ?_
  rw [← e1, h0, Polynomial.eval_zero]

/-! ### the exact rank of `NB` -/

theorem rank_NB_eq {K : Type*} [Field K] {m s : ℕ} (N M : Matrix (Fin m ⊕ Fin s) (Fin m ⊕ Fin s) K)
    (hd : dB N ≠ 0) : (NB N M).rank = m + (ΓB N M).rank := by
  have hH : IsUnit (HB N).det := by
    rw [HB, det_fromBlocks_zero₂₁, det_smul, det_smul, det_one, det_one, mul_one, mul_one]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hd))
  have hHt : IsUnit (HB N)ᵀ.det := by rw [det_transpose]; exact hH
  have hA : IsUnit (dB N ^ 3 • N.toBlocks₁₁).det := by
    rw [det_smul, Fintype.card_fin]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hd)) hd)
  rw [NB, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hH, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hHt,
    rank_fromBlocks_unit _ hA]

/-! ### the extra order -/

local notation "Kt" => FractionRing ℂ[X]

local notation "φ" => algebraMap ℂ[X] (FractionRing ℂ[X])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **the polynomial identity behind the extra order**: `𝒫 d₁^{5q} = (T − ξ)^q det NB(N₁, M₁)_{I,J}` in block
coordinates (for `count`: with `γ = β` it writes `𝒫 = (T − ξ)^q c` with `c(ξ)` the minors of a rank-`q` matrix) -/
theorem minor_identity_extra (N₁ M₁ : Matrix ι ι ℂ[X]) (ξ : ℂ) (hN₁ : N₁ᵀ = -N₁) {M₀ M : Matrix ι ι Kt}
    (D : Adapted M₀ M) (hM₀ : M₀ = ((X - C ξ) • N₁).map φ) (hM : M = ((X - C ξ) • M₁).map φ)
    {m : ℕ} (c : Fin m → ι) (hc : Function.Injective c) (hdet : ((N₁.submatrix c c).map (eval ξ)).det ≠ 0)
    (hrank : M₀.rank ≤ m)
    {q : ℕ} (hq : q = D.r + D.Γ.rank) (P : ℂ[X]) (I J : Fin q → ι) (hP : φ P = (D.lstar.submatrix I J).det) :
    P * (dB (N₁.submatrix (blockEquiv c hc) (blockEquiv c hc))) ^ (5 * q) =
      (X - C ξ) ^ q * ((NB (N₁.submatrix (blockEquiv c hc) (blockEquiv c hc))
        (M₁.submatrix (blockEquiv c hc) (blockEquiv c hc))).submatrix ((blockEquiv c hc).symm ∘ I)
          ((blockEquiv c hc).symm ∘ J)).det := by
  classical
  subst hM₀ hM
  set σ := blockEquiv c hc
  have hu0 : (X - C ξ) ≠ 0 := X_sub_C_ne_zero ξ
  set N₁' := N₁.submatrix σ σ
  set M₁' := M₁.submatrix σ σ
  set d₁ : ℂ[X] := dB N₁'
  have hd₁ : d₁.eval ξ ≠ 0 := by
    have e : d₁.eval ξ = ((N₁.submatrix c c).map (eval ξ)).det := by
      rw [show d₁ = (N₁.submatrix c c).det by simp only [d₁, dB, N₁', σ, toBlocks₁₁_blockEquiv],
        ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
    rw [e]; exact hdet
  have hd₁0 : d₁ ≠ 0 := fun h => hd₁ (by rw [h, eval_zero])
  -- the pencil over `ℂ(T)` in block coordinates
  set N' : Matrix (Fin m ⊕ Fin _) (Fin m ⊕ Fin _) Kt := (((X - C ξ) • N₁).map φ).submatrix σ σ
  set M' : Matrix (Fin m ⊕ Fin _) (Fin m ⊕ Fin _) Kt := (((X - C ξ) • M₁).map φ).submatrix σ σ
  have hN'pol : N' = (((X - C ξ) • N₁').map φ) := rfl
  have hM'pol : M' = (((X - C ξ) • M₁').map φ) := rfl
  have hN'alt : N'ᵀ = -N' := by
    rw [hN'pol]; ext i j
    have := congrFun (congrFun hN₁ (σ j)) (σ i)
    simp only [transpose_apply, neg_apply] at this
    simp [N₁', this]
  have hdN' : dB N' = φ ((X - C ξ) ^ m * d₁) := by
    rw [hN'pol, dB_map, dB_smul]
  have hA' : IsUnit N'.toBlocks₁₁.det := by
    rw [isUnit_iff_ne_zero]
    show dB N' ≠ 0
    rw [hdN']
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (mul_ne_zero (pow_ne_zero _ hu0) hd₁0)
  have hrank' : N'.rank ≤ m := by
    rw [show N' = Matrix.reindex σ.symm σ.symm (((X - C ξ) • N₁).map φ) from rfl, Matrix.rank_reindex]
    exact hrank
  have hfirst' : ∀ z z', N' *ᵥ z = 0 → N' *ᵥ z' = 0 → z ⬝ᵥ (M' *ᵥ z') = 0 := by
    intro z z' hz hz'
    have e1 : ∀ v, N' *ᵥ v = 0 → ((((X - C ξ) • N₁).map φ) *ᵥ (v ∘ σ.symm)) = 0 := by
      intro v hv; funext i
      have := congrFun hv (σ.symm i)
      rw [Matrix.submatrix_mulVec_equiv] at this
      simpa using this
    have := D.first_order _ _ (e1 z hz) (e1 z' hz')
    rw [show M' = (((X - C ξ) • M₁).map φ).submatrix σ σ from rfl, Matrix.submatrix_mulVec_equiv]
    rw [← this]
    simp only [dotProduct, Function.comp_apply]
    exact (Equiv.sum_comp σ.symm _).symm.trans (by simp)
  -- the explicit adapted basis of the same pencil
  set D₁ := (adaptedBlock M' hN'alt hA' hrank' hfirst').reindex σ
  have hne : dB N' ≠ 0 := isUnit_iff_ne_zero.1 hA'
  have hlstar : D₁.lstar = (dB N' ^ 5)⁻¹ • (NB N' M').submatrix σ.symm σ.symm := by
    rw [Adapted.reindex_lstar, ← lstar_adaptedBlock M' hN'alt hA' hrank' hfirst']
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
  have hNB : NB N' M' = ((X - C ξ) ^ (5 * m + 1) • NB N₁' M₁').map φ := by
    rw [hN'pol, hM'pol, NB_map, NB_smul]
  -- the minor identity in `ℂ[T]`
  set I' := σ.symm ∘ I
  set J' := σ.symm ∘ J
  have h1 : φ P = ((dB N' ^ 5)⁻¹) ^ q * ((NB N' M').submatrix I' J').det := by
    rw [hP, D.minor_eq D₁ hq I J, hlstar,
      show ((dB N' ^ 5)⁻¹ • (NB N' M').submatrix σ.symm σ.symm).submatrix I J =
        (dB N' ^ 5)⁻¹ • (NB N' M').submatrix I' J' from rfl, det_smul, Fintype.card_fin]
  have h2 : ((NB N' M').submatrix I' J').det = φ (((X - C ξ) ^ (5 * m + 1)) ^ q * ((NB N₁' M₁').submatrix I' J').det) := by
    rw [hNB, show (((X - C ξ) ^ (5 * m + 1) • NB N₁' M₁').map φ).submatrix I' J' =
        (((X - C ξ) ^ (5 * m + 1) • NB N₁' M₁').submatrix I' J').map φ from rfl, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det,
      show ((X - C ξ) ^ (5 * m + 1) • NB N₁' M₁').submatrix I' J' = (X - C ξ) ^ (5 * m + 1) • (NB N₁' M₁').submatrix I' J' from rfl,
      det_smul, Fintype.card_fin]
  have hd5 : dB N' ^ (5 * q) * ((dB N' ^ 5)⁻¹) ^ q = 1 := by
    rw [inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ hne)]
  have hpol : P * ((X - C ξ) ^ m * d₁) ^ (5 * q) = ((X - C ξ) ^ (5 * m + 1)) ^ q * ((NB N₁' M₁').submatrix I' J').det := by
    apply IsFractionRing.injective ℂ[X] Kt
    rw [map_mul, h1, map_pow, ← hdN', ← h2]
    calc ((dB N' ^ 5)⁻¹) ^ q * ((NB N' M').submatrix I' J').det * dB N' ^ (5 * q)
        = (dB N' ^ (5 * q) * ((dB N' ^ 5)⁻¹) ^ q) * ((NB N' M').submatrix I' J').det := by ring
      _ = _ := by rw [hd5, one_mul]
  have hpol' : P * d₁ ^ (5 * q) = (X - C ξ) ^ q * ((NB N₁' M₁').submatrix I' J').det := by
    have e : ((X - C ξ) ^ (5 * m + 1)) ^ q = (X - C ξ) ^ (5 * m * q) * (X - C ξ) ^ q := by rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e, mul_pow, ← pow_mul, mul_assoc] at hpol
    rw [show P * (((X - C ξ) ^ (m * (5 * q))) * d₁ ^ (5 * q)) = (X - C ξ) ^ (5 * m * q) * (P * d₁ ^ (5 * q)) by
      rw [show m * (5 * q) = 5 * m * q by ring]; ring] at hpol
    exact mul_left_cancel₀ (pow_ne_zero _ hu0) hpol
  exact hpol'

/-- **the extra order of (O2), abstractly** -/
theorem minor_dvd_extra (N₁ M₁ : Matrix ι ι ℂ[X]) (ξ : ℂ) (hN₁ : N₁ᵀ = -N₁) {M₀ M : Matrix ι ι Kt}
    (D : Adapted M₀ M) (hM₀ : M₀ = ((X - C ξ) • N₁).map φ) (hM : M = ((X - C ξ) • M₁).map φ)
    {m : ℕ} (c : Fin m → ι) (hc : Function.Injective c) (hdet : ((N₁.submatrix c c).map (eval ξ)).det ≠ 0)
    (hrank : M₀.rank ≤ m)
    {q : ℕ} (hq : q = D.r + D.Γ.rank) (P : ℂ[X]) (I J : Fin q → ι) (hP : φ P = (D.lstar.submatrix I J).det) :
    (X - C ξ) ^ (q + D.Γ.rank -
      (ΓB ((N₁.submatrix (blockEquiv c hc) (blockEquiv c hc)).map (eval ξ))
        ((M₁.submatrix (blockEquiv c hc) (blockEquiv c hc)).map (eval ξ))).rank) ∣ P := by
  classical
  subst hM₀ hM
  set σ := blockEquiv c hc
  have hu0 : (X - C ξ) ≠ 0 := X_sub_C_ne_zero ξ
  set N₁' := N₁.submatrix σ σ
  set M₁' := M₁.submatrix σ σ
  set d₁ : ℂ[X] := dB N₁'
  have hd₁ : d₁.eval ξ ≠ 0 := by
    have e : d₁.eval ξ = ((N₁.submatrix c c).map (eval ξ)).det := by
      rw [show d₁ = (N₁.submatrix c c).det by simp only [d₁, dB, N₁', σ, toBlocks₁₁_blockEquiv],
        ← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
    rw [e]; exact hdet
  have hd₁0 : d₁ ≠ 0 := fun h => hd₁ (by rw [h, eval_zero])
  -- the pencil over `ℂ(T)` in block coordinates
  set N' : Matrix (Fin m ⊕ Fin _) (Fin m ⊕ Fin _) Kt := (((X - C ξ) • N₁).map φ).submatrix σ σ
  set M' : Matrix (Fin m ⊕ Fin _) (Fin m ⊕ Fin _) Kt := (((X - C ξ) • M₁).map φ).submatrix σ σ
  have hN'pol : N' = (((X - C ξ) • N₁').map φ) := rfl
  have hM'pol : M' = (((X - C ξ) • M₁').map φ) := rfl
  have hN'alt : N'ᵀ = -N' := by
    rw [hN'pol]; ext i j
    have := congrFun (congrFun hN₁ (σ j)) (σ i)
    simp only [transpose_apply, neg_apply] at this
    simp [N₁', this]
  have hdN' : dB N' = φ ((X - C ξ) ^ m * d₁) := by
    rw [hN'pol, dB_map, dB_smul]
  have hA' : IsUnit N'.toBlocks₁₁.det := by
    rw [isUnit_iff_ne_zero]
    show dB N' ≠ 0
    rw [hdN']
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (mul_ne_zero (pow_ne_zero _ hu0) hd₁0)
  have hrank' : N'.rank ≤ m := by
    rw [show N' = Matrix.reindex σ.symm σ.symm (((X - C ξ) • N₁).map φ) from rfl, Matrix.rank_reindex]
    exact hrank
  have hfirst' : ∀ z z', N' *ᵥ z = 0 → N' *ᵥ z' = 0 → z ⬝ᵥ (M' *ᵥ z') = 0 := by
    intro z z' hz hz'
    have e1 : ∀ v, N' *ᵥ v = 0 → ((((X - C ξ) • N₁).map φ) *ᵥ (v ∘ σ.symm)) = 0 := by
      intro v hv; funext i
      have := congrFun hv (σ.symm i)
      rw [Matrix.submatrix_mulVec_equiv] at this
      simpa using this
    have := D.first_order _ _ (e1 z hz) (e1 z' hz')
    rw [show M' = (((X - C ξ) • M₁).map φ).submatrix σ σ from rfl, Matrix.submatrix_mulVec_equiv]
    rw [← this]
    simp only [dotProduct, Function.comp_apply]
    exact (Equiv.sum_comp σ.symm _).symm.trans (by simp)
  -- the explicit adapted basis of the same pencil
  set D₁ := (adaptedBlock M' hN'alt hA' hrank' hfirst').reindex σ
  have hne : dB N' ≠ 0 := isUnit_iff_ne_zero.1 hA'
  have hlstar : D₁.lstar = (dB N' ^ 5)⁻¹ • (NB N' M').submatrix σ.symm σ.symm := by
    rw [Adapted.reindex_lstar, ← lstar_adaptedBlock M' hN'alt hA' hrank' hfirst']
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
  have hNB : NB N' M' = ((X - C ξ) ^ (5 * m + 1) • NB N₁' M₁').map φ := by
    rw [hN'pol, hM'pol, NB_map, NB_smul]
  -- the minor identity in `ℂ[T]`
  set I' := σ.symm ∘ I
  set J' := σ.symm ∘ J
  have h1 : φ P = ((dB N' ^ 5)⁻¹) ^ q * ((NB N' M').submatrix I' J').det := by
    rw [hP, D.minor_eq D₁ hq I J, hlstar,
      show ((dB N' ^ 5)⁻¹ • (NB N' M').submatrix σ.symm σ.symm).submatrix I J =
        (dB N' ^ 5)⁻¹ • (NB N' M').submatrix I' J' from rfl, det_smul, Fintype.card_fin]
  have h2 : ((NB N' M').submatrix I' J').det = φ (((X - C ξ) ^ (5 * m + 1)) ^ q * ((NB N₁' M₁').submatrix I' J').det) := by
    rw [hNB, show (((X - C ξ) ^ (5 * m + 1) • NB N₁' M₁').map φ).submatrix I' J' =
        (((X - C ξ) ^ (5 * m + 1) • NB N₁' M₁').submatrix I' J').map φ from rfl, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det,
      show ((X - C ξ) ^ (5 * m + 1) • NB N₁' M₁').submatrix I' J' = (X - C ξ) ^ (5 * m + 1) • (NB N₁' M₁').submatrix I' J' from rfl,
      det_smul, Fintype.card_fin]
  have hd5 : dB N' ^ (5 * q) * ((dB N' ^ 5)⁻¹) ^ q = 1 := by
    rw [inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ hne)]
  have hpol : P * ((X - C ξ) ^ m * d₁) ^ (5 * q) = ((X - C ξ) ^ (5 * m + 1)) ^ q * ((NB N₁' M₁').submatrix I' J').det := by
    apply IsFractionRing.injective ℂ[X] Kt
    rw [map_mul, h1, map_pow, ← hdN', ← h2]
    calc ((dB N' ^ 5)⁻¹) ^ q * ((NB N' M').submatrix I' J').det * dB N' ^ (5 * q)
        = (dB N' ^ (5 * q) * ((dB N' ^ 5)⁻¹) ^ q) * ((NB N' M').submatrix I' J').det := by ring
      _ = _ := by rw [hd5, one_mul]
  have hpol' : P * d₁ ^ (5 * q) = (X - C ξ) ^ q * ((NB N₁' M₁').submatrix I' J').det := by
    have e : ((X - C ξ) ^ (5 * m + 1)) ^ q = (X - C ξ) ^ (5 * m * q) * (X - C ξ) ^ q := by rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e, mul_pow, ← pow_mul, mul_assoc] at hpol
    rw [show P * (((X - C ξ) ^ (m * (5 * q))) * d₁ ^ (5 * q)) = (X - C ξ) ^ (5 * m * q) * (P * d₁ ^ (5 * q)) by
      rw [show m * (5 * q) = 5 * m * q by ring]; ring] at hpol
    exact mul_left_cancel₀ (pow_ne_zero _ hu0) hpol
  -- the rank at `ξ`
  set γ := (ΓB (N₁'.map (eval ξ)) (M₁'.map (eval ξ))).rank
  have hrk : ((NB N₁' M₁').map (eval ξ)).rank ≤ m + γ := by
    rw [← Polynomial.coe_evalRingHom, ← NB_map]
    exact rank_NB_le _ _
  have hord := Circle.Grid.pow_dvd_minor_of_rank (NB N₁' M₁') ξ (m + γ) (by simpa using hrk) I' J'
  -- the counts
  have hm : D.r = m := by
    rw [← D.r_eq_rank]
    refine le_antisymm hrank ?_
    have e : (((X - C ξ) • N₁).map φ).submatrix c c = N'.toBlocks₁₁ := by
      ext a b; simp [N', toBlocks₁₁, σ, blockEquiv_inl]
    exact CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ c c (by rw [e]; exact isUnit_iff_ne_zero.1 hA')
  have hcop : IsCoprime ((X - C ξ) ^ (q + (q - (m + γ)))) (d₁ ^ (5 * q)) := by
    refine IsCoprime.pow ((Polynomial.irreducible_X_sub_C ξ).coprime_iff_not_dvd.2 ?_)
    rw [Polynomial.dvd_iff_isRoot]; exact hd₁
  have hdvd : (X - C ξ) ^ (q + (q - (m + γ))) ∣ P * d₁ ^ (5 * q) := by
    rw [hpol', pow_add]; exact mul_dvd_mul_left _ hord
  exact (pow_dvd_pow (X - C ξ) (by omega)).trans (hcop.dvd_of_dvd_mul_right hdvd)

end Claim4
