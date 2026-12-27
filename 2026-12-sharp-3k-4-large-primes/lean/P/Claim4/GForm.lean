import P.Claim4.SecondForms
import P.Pfaffian.Alternating

/-!
# Second forms as one polynomial matrix (for `g ≤ b`, secondsections.md l.169–173)

For a square matrix `M` and a nonsingular block `M_{rc}` (`r, c : k → n`), with `δ = det M_{rc}` and
`A = E_c adj(M_{rc}) E_rᵀ` (`E_c` the coordinate embedding of the columns `c`):
* `K = δ I − A M` has its columns in `ker M` when `rank M = |k|` (`mul_blkK`), and `K h = δ h` on `ker M`;
* for `φ ⊥ ker M`, `Mᵀ (Aᵀ φ) = δ φ` (`blk_response`): responses are `Aᵀ φ / δ`;
* `gMat M r c coef Φ Ψ = −Kᵀ (∑ₐ coefₐ Φₐ A Ψₐᵀ) K` is `δ` times the combination `∑ₐ coefₐ βₐ` of the second
  forms in directions `(Φₐ, Ψₐ)`, written in the spanning family `K e_j` of `ker M` (`gMat_apply`).

`gMat` is a polynomial in the entries, so it commutes with ring homomorphisms (`gMat_map`), and its rank is the rank
of the combination of second forms (`rank_gMat`). Consequences for `Claim4.bMax`: `rank_gMat_le_bMax`,
`exists_rank_gMat_eq_bMax`. This replaces the kernel basis and the specialization bookkeeping of the source
(l.169–173) by statements about the ranks of one matrix.
-/

open Matrix Module

noncomputable section

namespace Claim4

section ring

variable {R S : Type*} [CommRing R] [CommRing S] {n k m : Type*} [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k] [Fintype m]

/-- `A = E_c adj(M_{rc}) E_rᵀ` -/
def blkA (M : Matrix n n R) (r c : k → n) : Matrix n n R :=
  (1 : Matrix n n R).submatrix id c * (M.submatrix r c).adjugate * (1 : Matrix n n R).submatrix r id

/-- `K = δ I − A M`, `δ = det M_{rc}` -/
def blkK (M : Matrix n n R) (r c : k → n) : Matrix n n R :=
  (M.submatrix r c).det • (1 : Matrix n n R) - blkA M r c * M

/-- the combination of second forms as one matrix: `−Kᵀ (∑ₐ coefₐ Φₐ A Ψₐᵀ) K` -/
def gMat (M : Matrix n n R) (r c : k → n) (coef : m → R) (Φ Ψ : m → Matrix n n R) : Matrix n n R :=
  -((blkK M r c)ᵀ * (∑ a, coef a • (Φ a * blkA M r c * (Ψ a)ᵀ)) * blkK M r c)

omit [Fintype n] in
theorem one_submatrix_map (f : R →+* S) {a b : Type*} (x : a → n) (y : b → n) :
    ((1 : Matrix n n R).submatrix x y).map f = (1 : Matrix n n S).submatrix x y := by
  ext i j; simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.one_apply]; split_ifs <;> simp

omit [Fintype n] in
theorem blkA_map (f : R →+* S) (M : Matrix n n R) (r c : k → n) :
    (blkA M r c).map f = blkA (M.map f) r c := by
  have h := f.map_adjugate (M.submatrix r c)
  simp only [RingHom.mapMatrix_apply] at h
  simp only [blkA, Matrix.map_mul, h, Matrix.submatrix_map, one_submatrix_map]

theorem blkK_map (f : R →+* S) (M : Matrix n n R) (r c : k → n) :
    (blkK M r c).map f = blkK (M.map f) r c := by
  have hd : f (M.submatrix r c).det = ((M.map f).submatrix r c).det := by
    rw [RingHom.map_det]; rfl
  have e : ∀ N : Matrix n n R, N.map f = f.mapMatrix N := fun _ => rfl
  rw [blkK, blkK, e, map_sub, ← e, ← e, Matrix.map_mul, blkA_map, Matrix.map_smul' _ _ _ (map_mul f), hd,
    Matrix.map_one _ f.map_zero f.map_one]

theorem gMat_map (f : R →+* S) (M : Matrix n n R) (r c : k → n) (coef : m → R) (Φ Ψ : m → Matrix n n R) :
    (gMat M r c coef Φ Ψ).map f = gMat (M.map f) r c (f ∘ coef) (fun a => (Φ a).map f)
      (fun a => (Ψ a).map f) := by
  have e : ∀ N : Matrix n n R, N.map f = f.mapMatrix N := fun _ => rfl
  rw [gMat, gMat, e, map_neg, map_mul, map_mul, map_sum]
  simp only [← e, Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, blkA_map, blkK_map,
    Matrix.transpose_map, Function.comp_apply]

/-- scaling all matrices by a unit multiplies `gMat` by a unit -/
theorem gMat_smul (s : R) (hs : IsUnit s) (M : Matrix n n R) (r c : k → n) (coef : m → R)
    (Φ Ψ : m → Matrix n n R) :
    ∃ u : R, IsUnit u ∧ gMat (s • M) r c coef (fun a => s • Φ a) (fun a => s • Ψ a) =
      u • gMat M r c coef Φ Ψ := by
  rcases isEmpty_or_nonempty k with hk | hk
  · have hA : ∀ N : Matrix n n R, blkA N r c = 0 := fun N => by
      ext i j; simp [blkA, Matrix.mul_apply]
    refine ⟨1, isUnit_one, ?_⟩
    simp only [gMat, hA, Matrix.mul_zero, Matrix.zero_mul, smul_zero, Finset.sum_const_zero, one_smul]
  · have hp : 1 ≤ Fintype.card k := Fintype.card_pos
    have hsub : (s • M).submatrix r c = s • M.submatrix r c := rfl
    have hA : blkA (s • M) r c = s ^ (Fintype.card k - 1) • blkA M r c := by
      simp only [blkA, hsub, adjugate_smul, Matrix.mul_smul, Matrix.smul_mul]
    have hK : blkK (s • M) r c = s ^ Fintype.card k • blkK M r c := by
      have hpow : s ^ (Fintype.card k - 1) * s = s ^ Fintype.card k := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      simp only [blkK, hsub, det_smul, hA, smul_sub, smul_smul, Matrix.smul_mul, Matrix.mul_smul]
      rw [mul_comm s, hpow]
    refine ⟨s ^ Fintype.card k * (s * s ^ (Fintype.card k - 1) * s) * s ^ Fintype.card k, by
      simp only [IsUnit.mul_iff, IsUnit.pow, hs, and_self], ?_⟩
    simp only [gMat, hA, hK, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Finset.smul_sum, smul_neg]
    have hsum : ∑ x, (coef x * (s * (s ^ (Fintype.card k - 1) * s))) • (Φ x * blkA M r c * (Ψ x)ᵀ) =
        (s * s ^ (Fintype.card k - 1) * s) • ∑ a, coef a • (Φ a * blkA M r c * (Ψ a)ᵀ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul]; congr 1; ring
    rw [hsum, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 2
    ring

end ring

section field

variable {K : Type*} [Field K] {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m]

theorem one_submatrix_mul_eq (M : Matrix n n K) (r : k → n) :
    (1 : Matrix n n K).submatrix r id * M = M.submatrix r id := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

theorem mul_one_submatrix_eq (M : Matrix n n K) (c : k → n) :
    M * (1 : Matrix n n K).submatrix id c = M.submatrix id c := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply]

variable {M : Matrix n n K} {r c : k → n}

/-- every row of `M` is a combination of the rows `r` when `M_{rc}` is nonsingular and `rank M = |k|` -/
theorem exists_rowComb (hδ : (M.submatrix r c).det ≠ 0) (hrk : M.rank = Fintype.card k) :
    ∃ C : Matrix n k K, M = C * M.submatrix r id := by
  have hli : LinearIndependent K (fun i => M (r i)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hv : a ᵥ* M.submatrix r c = 0 := by
      funext j
      have := congr_fun ha (c j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simpa [Matrix.vecMul, dotProduct] using this
    exact congr_fun (eq_zero_of_vecMul_eq_zero hδ hv)
  set V := Submodule.span K (Set.range M)
  have hle : Submodule.span K (Set.range fun i => M (r i)) ≤ V :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨r i, rfl⟩)
  have heq : Submodule.span K (Set.range fun i => M (r i)) = V := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, ← hrk, ← Matrix.finrank_span_range_row]; rfl
  have hmem : ∀ i, ∃ f : k → K, ∑ j, f j • M (r j) = M i := fun i => by
    have : M i ∈ Submodule.span K (Set.range fun i => M (r i)) := heq ▸ Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun K).1 this
  choose C hC using hmem
  refine ⟨Matrix.of C, ?_⟩
  ext i v
  rw [← hC i]
  simp [Matrix.mul_apply, Finset.sum_apply]

/-- **the key identity** `M A M = δ M` -/
theorem mul_blkA_mul (hδ : (M.submatrix r c).det ≠ 0) (hrk : M.rank = Fintype.card k) :
    M * blkA M r c * M = (M.submatrix r c).det • M := by
  obtain ⟨C, hC⟩ := exists_rowComb hδ hrk
  have hc : M.submatrix id c = C * M.submatrix r c := by
    conv_lhs => rw [hC]
    ext i j; simp [Matrix.mul_apply]
  have e1 : M * blkA M r c * M = M.submatrix id c * (M.submatrix r c).adjugate * M.submatrix r id := by
    simp only [blkA, Matrix.mul_assoc, one_submatrix_mul_eq]
    rw [← Matrix.mul_assoc M, mul_one_submatrix_eq]
  rw [e1, hc, Matrix.mul_assoc C, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hC]

theorem mul_blkK (hδ : (M.submatrix r c).det ≠ 0) (hrk : M.rank = Fintype.card k) :
    M * blkK M r c = 0 := by
  rw [blkK, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, mul_blkA_mul hδ hrk,
    sub_self]

theorem blkK_mulVec_of_ker {h : n → K} (hh : M *ᵥ h = 0) :
    blkK M r c *ᵥ h = (M.submatrix r c).det • h := by
  rw [blkK, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hh,
    Matrix.mulVec_zero, sub_zero]

/-- **responses**: `Mᵀ (Aᵀ φ) = δ φ` for `φ ⊥ ker M` -/
theorem blk_response (hδ : (M.submatrix r c).det ≠ 0) (hrk : M.rank = Fintype.card k) (φ : n → K)
    (hφ : ∀ v, M *ᵥ v = 0 → φ ⬝ᵥ v = 0) :
    Mᵀ *ᵥ ((blkA M r c)ᵀ *ᵥ φ) = (M.submatrix r c).det • φ := by
  have hKt : (blkK M r c)ᵀ *ᵥ φ = 0 := by
    funext j
    have hcol : M *ᵥ (blkK M r c *ᵥ Pi.single j 1) = 0 := by
      rw [Matrix.mulVec_mulVec, mul_blkK hδ hrk, Matrix.zero_mulVec]
    have := hφ _ hcol
    rw [Matrix.mulVec_single_one] at this
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using this
  have e : Mᵀ *ᵥ ((blkA M r c)ᵀ *ᵥ φ) = (blkA M r c * M)ᵀ *ᵥ φ := by
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul]
  have e2 : blkA M r c * M = (M.submatrix r c).det • (1 : Matrix n n K) - blkK M r c := by
    rw [blkK, sub_sub_cancel]
  rw [e, e2, Matrix.transpose_sub, Matrix.sub_mulVec, hKt, sub_zero, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]

end field

section forms

variable {K : Type*} [Field K] {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  [Fintype m] {X : Type*} [AddCommGroup X] [Module K X]

/-- precomposition with a surjection keeps the rank of a bilinear form -/
theorem finrank_range_compl₁₂_of_surjective {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] [FiniteDimensional K V] (f : W →ₗ[K] V) (hf : Function.Surjective f)
    (β : LinearMap.BilinForm K V) :
    finrank K (LinearMap.range (β.compl₁₂ f f)) = finrank K (LinearMap.range β) := by
  have hfac : β.compl₁₂ f f = f.dualMap ∘ₗ β ∘ₗ f := LinearMap.ext fun a => LinearMap.ext fun b => rfl
  rw [hfac, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hf)]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (LinearMap.dualMap_injective_of_surjective hf) _)).symm

theorem finrank_range_toLinearMap₂' (G : Matrix n n K) :
    finrank K (LinearMap.range (Matrix.toLinearMap₂' K (S₁ := K) (S₂ := K) G)) = G.rank := by
  rw [← CommutingOps.rank_altGram_basis (K := K) (D := n → K) _ (Pi.basisFun K n)]
  congr 1
  ext i j
  simp [Matrix.altGram, Matrix.toLinearMap₂'_apply', Matrix.mulVec_single_one]

variable (L : X →ₗ[K] (n → K) →ₗ[K] (n → K) →ₗ[K] K) (Lm : X → Matrix n n K)
  (hLm : ∀ ξ, L ξ = Matrix.toLinearMap₂' K (Lm ξ))

include hLm in
theorem mem_ker_iff {ξ₀ : X} (halt : (Lm ξ₀)ᵀ = -Lm ξ₀) (w : n → K) :
    L ξ₀ w = 0 ↔ Lm ξ₀ *ᵥ w = 0 := by
  constructor
  · intro h
    have : (Lm ξ₀)ᵀ *ᵥ w = 0 := by
      funext v
      have := LinearMap.congr_fun h (Pi.single v 1)
      rw [hLm, Matrix.toLinearMap₂'_apply', Matrix.mulVec_single_one] at this
      simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using this
    rwa [halt, Matrix.neg_mulVec, neg_eq_zero] at this
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [hLm, Matrix.toLinearMap₂'_apply', LinearMap.zero_apply, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, halt, Matrix.neg_mulVec, h, neg_zero, zero_dotProduct]

include hLm in
/-- **`gMat` computes the combination of second forms**: `rank gMat = rank (∑ coefₐ βₐ)` -/
theorem rank_gMat {ξ₀ : X} (r c : k → n) (hδ : ((Lm ξ₀).submatrix r c).det ≠ 0)
    (hrk : (Lm ξ₀).rank = Fintype.card k) (halt : (Lm ξ₀)ᵀ = -Lm ξ₀)
    (hkill : ∀ ξ (h l : n → K), L ξ₀ h = 0 → L ξ₀ l = 0 → L ξ h l = 0)
    (p q : m → X) (coef : m → K) (β : m → LinearMap.BilinForm K (LinearMap.ker (L ξ₀)))
    (hβ : ∀ a, IsSecond L ξ₀ (p a) (q a) (β a)) :
    (gMat (Lm ξ₀) r c coef (fun a => Lm (p a)) (fun a => Lm (q a))).rank =
      finrank K (LinearMap.range (∑ a, coef a • β a)) := by
  set M := Lm ξ₀
  set δ := (M.submatrix r c).det
  set A := blkA M r c
  set Kb := blkK M r c
  have hker : ∀ w, L ξ₀ w = 0 ↔ M *ᵥ w = 0 := mem_ker_iff L Lm hLm halt
  have hLv : ∀ ξ (w v : n → K), L ξ w v = w ⬝ᵥ (Lm ξ *ᵥ v) := fun ξ w v => by
    rw [hLm, Matrix.toLinearMap₂'_apply']
  -- the spanning map onto the kernel
  have hKker : ∀ u, L ξ₀ (Kb *ᵥ u) = 0 := fun u => by
    rw [hker, Matrix.mulVec_mulVec, mul_blkK hδ hrk, Matrix.zero_mulVec]
  let κ : (n → K) →ₗ[K] LinearMap.ker (L ξ₀) :=
    { toFun := fun u => ⟨Kb *ᵥ u, hKker u⟩
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun s u => Subtype.ext (Matrix.mulVec_smul _ _ _) }
  have hκ : Function.Surjective κ := by
    intro h
    refine ⟨δ⁻¹ • (h : n → K), Subtype.ext ?_⟩
    show Kb *ᵥ (δ⁻¹ • (h : n → K)) = h
    rw [Matrix.mulVec_smul, blkK_mulVec_of_ker ((hker _).1 h.2), smul_smul, inv_mul_cancel₀ hδ, one_smul]
  -- responses
  have hL0 : ∀ (w v : n → K), L ξ₀ w v = w ⬝ᵥ (M *ᵥ v) := hLv ξ₀
  have key : ∀ (B : Matrix n n K) (h z : n → K), (Bᵀ *ᵥ h) ⬝ᵥ z = h ⬝ᵥ (B *ᵥ z) := fun B h z => by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have key' : ∀ (B : Matrix n n K) (h z : n → K), h ⬝ᵥ (Bᵀ *ᵥ z) = (B *ᵥ h) ⬝ᵥ z := fun B h z => by
    rw [dotProduct_comm, key, dotProduct_comm]
  have hφ : ∀ (ξ : X) (h : LinearMap.ker (L ξ₀)) v, M *ᵥ v = 0 →
      ((Lm ξ)ᵀ *ᵥ (h : n → K)) ⬝ᵥ v = 0 := fun ξ h v hv => by
    rw [key, ← hLv]
    exact hkill ξ h v h.2 ((hker v).2 hv)
  have hresp : ∀ (ξ : X) (h : LinearMap.ker (L ξ₀)),
      L ξ₀ (δ⁻¹ • (A ᵀ *ᵥ ((Lm ξ)ᵀ *ᵥ (h : n → K)))) = L ξ h := by
    intro ξ h
    have hR : Mᵀ *ᵥ (Aᵀ *ᵥ ((Lm ξ)ᵀ *ᵥ (h : n → K))) = δ • ((Lm ξ)ᵀ *ᵥ (h : n → K)) :=
      blk_response hδ hrk _ (hφ ξ h)
    refine LinearMap.ext fun v => ?_
    rw [hL0, hLv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_smul, hR, smul_smul,
      inv_mul_cancel₀ hδ, one_smul, key]
  have hβval : ∀ a (h l : LinearMap.ker (L ξ₀)),
      β a h l = -δ⁻¹ * ((h : n → K) ⬝ᵥ ((Lm (p a) * A * (Lm (q a))ᵀ) *ᵥ (l : n → K))) := by
    intro a h l
    rw [hβ a h l _ _ (hresp (p a) h) (hresp (q a) l)]
    have hR : Mᵀ *ᵥ (Aᵀ *ᵥ ((Lm (q a))ᵀ *ᵥ (l : n → K))) = δ • ((Lm (q a))ᵀ *ᵥ (l : n → K)) :=
      blk_response hδ hrk _ (hφ (q a) l)
    rw [halt, Matrix.neg_mulVec] at hR
    have hR' : M *ᵥ (Aᵀ *ᵥ ((Lm (q a))ᵀ *ᵥ (l : n → K))) = -(δ • ((Lm (q a))ᵀ *ᵥ (l : n → K))) := by
      rw [← hR, neg_neg]
    rw [hL0, Matrix.mulVec_smul, hR', smul_neg, smul_smul, inv_mul_cancel₀ hδ, one_smul, dotProduct_neg,
      smul_dotProduct, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, key, Matrix.mulVec_mulVec,
      smul_eq_mul, ← neg_mul]
  have hκu : ∀ u, ((κ u : LinearMap.ker (L ξ₀)) : n → K) = Kb *ᵥ u := fun _ => rfl
  -- the identity `toLinearMap₂' gMat = δ • (∑ coefₐ βₐ) ∘ κ`
  have hid : Matrix.toLinearMap₂' K (gMat M r c coef (fun a => Lm (p a)) (fun a => Lm (q a))) =
      δ • (∑ a, coef a • β a).compl₁₂ κ κ := by
    refine LinearMap.ext fun u => LinearMap.ext fun u' => ?_
    rw [Matrix.toLinearMap₂'_apply', LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.compl₁₂_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hβval, hκu]
    simp only [gMat, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, key', Matrix.sum_mulVec,
      Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp
    rfl
  rw [← finrank_range_toLinearMap₂', hid]
  have hsm : LinearMap.range (δ • (∑ a, coef a • β a).compl₁₂ κ κ) =
      LinearMap.range ((∑ a, coef a • β a).compl₁₂ κ κ) :=
    LinearMap.range_smul _ _ hδ
  rw [hsm, finrank_range_compl₁₂_of_surjective κ hκ]

variable [CharZero K]

include hLm in
/-- **lower bound for `bMax`** by the rank of `gMat` for direction pairs in `Dir` -/
theorem rank_gMat_le_bMax {ξ₀ : X} (hL : ∀ ξ u, L ξ u u = 0) (hmax : IsMaxPoint L ξ₀) (Dir : Set (X × X))
    (r c : k → n) (hδ : ((Lm ξ₀).submatrix r c).det ≠ 0) (hrk : (Lm ξ₀).rank = Fintype.card k)
    (halt : (Lm ξ₀)ᵀ = -Lm ξ₀) (p q : m → X) (hpq : ∀ a, (p a, q a) ∈ Dir) (coef : m → K) :
    (gMat (Lm ξ₀) r c coef (fun a => Lm (p a)) (fun a => Lm (q a))).rank ≤ bMax L ξ₀ Dir := by
  choose β hβ using fun a => exists_isSecond hL hmax (p a) (q a)
  rw [rank_gMat L Lm hLm r c hδ hrk halt (fun ξ h l hh hl => family_kills hL hmax ξ hh hl) p q coef β hβ]
  exact le_bMax L ξ₀ Dir (Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p a, q a), hpq a, hβ a⟩))

include hLm in
/-- **`bMax` is attained by `gMat`** for finitely many direction pairs in `Dir` -/
theorem exists_rank_gMat_eq_bMax {ξ₀ : X} (hL : ∀ ξ u, L ξ u u = 0) (hmax : IsMaxPoint L ξ₀)
    (Dir : Set (X × X)) (r c : k → n) (hδ : ((Lm ξ₀).submatrix r c).det ≠ 0)
    (hrk : (Lm ξ₀).rank = Fintype.card k) (halt : (Lm ξ₀)ᵀ = -Lm ξ₀) :
    ∃ (N : ℕ) (p q : Fin N → X) (coef : Fin N → K), (∀ a, (p a, q a) ∈ Dir) ∧
      (gMat (Lm ξ₀) r c coef (fun a => Lm (p a)) (fun a => Lm (q a))).rank = bMax L ξ₀ Dir := by
  obtain ⟨β₀, hβ₀, hrank⟩ := exists_eq_bMax L ξ₀ Dir
  obtain ⟨N, coef, g, hsum⟩ := Submodule.mem_span_set'.1 hβ₀
  choose pq hpq hsec using fun a => (g a).2
  refine ⟨N, fun a => (pq a).1, fun a => (pq a).2, coef, hpq, ?_⟩
  rw [rank_gMat L Lm hLm r c hδ hrk halt (fun ξ h l hh hl => family_kills hL hmax ξ hh hl) _ _ coef
    (fun a => (g a : LinearMap.BilinForm K (LinearMap.ker (L ξ₀)))) hsec, hsum, hrank]

end forms

end Claim4
