import P.S45.BranchLibQBase
import P.Claim4.GLeBProof
import P.Claim4.Planner
import P.S45.BranchLibQRankBound

/-!
# `b_D` bounds the second forms at every point of maximal rank (B3.3, transfer step)

focalpole.md l.93–96, w2-a6.tex proof of Lemma `w2-product` ("Conclusion"): at every complex point `(z, x)`,
`z ≠ 0`, at which `ι_x τ_z` has its maximal rank `2r`, every combination of second forms with direction
pairs in one list has rank at most `b_D`, the value at the generic point.

* `genRank_le_bDs`: the generic rank of the polynomial matrix `Trio.genG` (`Claim4/GLeBProof.lean`) is at most `b_D`
  (step 2 of `g ≤ b_D`, with the block size `2r` instead of the scalar test);
* `gMat_rank_le_bDs`: specialization of `genG` at a complex point;
* `gram_le_bDs`: Gram form: `n` vectors in the kernel with responses `ρ`, `ρ'` and a nonsingular
  `n × n` matrix `Σ_a c_a ι_x τ(ρ_{a,i}, ρ'_{a,j})` force `n ≤ b_D`;
* `gram_le_bDs_exp`: the same for `L_t`, by the start shift.
-/

open Matrix Circle Fuchs Module
open Circle.Trio (RG DV)

noncomputable section

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- step 2 of `Trio.gGen_le_bGen`, for a block of the size `2r` of the generic rank -/
theorem genRank_le_bDs {N : ℕ} (l : Fin N → Fin 3) (r c : Fin (twoR T) → Idx m₁ m₂ m₃)
    (hδ : ((T.matG N).submatrix r c).det ≠ 0) :
    ((T.genG l r c).map (algebraMap _ (FractionRing (RG m₁ m₂ m₃ N)))).rank ≤ bDs T := by
  rw [← T.bGen_eq_bDs]
  obtain ⟨r', c', h'⟩ := Claim4.exists_det_ne_zero_of_rank_fraction (T.genG l r c)
  obtain ⟨c₀, hc₀⟩ := Trio.exists_spec_ne_zero (mul_ne_zero h' hδ)
  set ψ : RG m₁ m₂ m₃ N →+* K1 m₁ m₂ m₃ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (K1 m₁ m₂ m₃)) (Sum.elim c₀ fun o => genPt o)
  have hX : ∀ o, ψ (MvPolynomial.X o) = Sum.elim c₀ (fun o => genPt o) o := fun o =>
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [map_mul] at hc₀
  have hG' := left_ne_zero_of_mul hc₀
  have hM' := right_ne_zero_of_mul hc₀
  set z : K1 m₁ m₂ m₃ := zGen
  have hz : IsUnit (z ^ T.Kmax) := (isUnit_iff_ne_zero.2 zGen_ne_zero).pow _
  set dirK : Fin N → Bool → Idx m₁ m₂ m₃ → K1 m₁ m₂ m₃ :=
    fun a b v => if listOf v = l a then c₀ (Sum.inl (a, b, v)) else 0
  have hdirK : ∀ a b, dirK a b ∈ onList (l a) := fun a b v hv => by simp [dirK, hv]
  have hMψ : (T.matG N).map ψ = z ^ T.Kmax • contract (T.tauZ z) xGen := by
    rw [Trio.matG, contr_map, ← T.contract_tauPow zGen_ne_zero]
    simp only [Trio.map_tauPow, hX]
    rfl
  have hNψ : ∀ a b, (contr (T.tauPow (MvPolynomial.X (Sum.inr none))) (Trio.dirG l a b)).map ψ =
      z ^ T.Kmax • contract (T.tauZ z) (dirK a b) := by
    intro a b
    rw [contr_map, ← T.contract_tauPow zGen_ne_zero]
    simp only [Trio.map_tauPow, hX]
    congr 1
    funext v
    simp only [Trio.dirG, dirK]
    split_ifs
    · rw [hX]; rfl
    · exact map_zero ψ
  have hGψ : (T.genG l r c).map ψ = Claim4.gMat (z ^ T.Kmax • contract (T.tauZ z) xGen) r c
      (fun a => c₀ (Sum.inr a)) (fun a => z ^ T.Kmax • contract (T.tauZ z) (dirK a false))
      (fun a => z ^ T.Kmax • contract (T.tauZ z) (dirK a true)) := by
    rw [Trio.genG, Claim4.gMat_map, hMψ]
    simp only [hNψ, Function.comp_def, hX]
    rfl
  obtain ⟨u, hu, hgu⟩ := Claim4.gMat_smul (z ^ T.Kmax) hz (contract (T.tauZ z) xGen) r c
    (fun a => c₀ (Sum.inr a)) (fun a => contract (T.tauZ z) (dirK a false))
    (fun a => contract (T.tauZ z) (dirK a true))
  have hδz : ((contract (T.tauZ z) xGen).submatrix r c).det ≠ 0 := by
    intro h0
    apply hM'
    rw [Trio.det_submatrix_map, hMψ,
      show (z ^ T.Kmax • contract (T.tauZ z) xGen).submatrix r c =
        z ^ T.Kmax • (contract (T.tauZ z) xGen).submatrix r c from rfl, Matrix.det_smul, h0, mul_zero]
  have hrk : (contract (T.tauZ z) xGen).rank = Fintype.card (Fin (twoR T)) := by
    rw [Fintype.card_fin]; rfl
  calc _ ≤ ((T.genG l r c).map ψ).rank := Claim4.le_rank_map_of_det ψ _ r' c' hG'
    _ = (Claim4.gMat (contract (T.tauZ z) xGen) r c (fun a => c₀ (Sum.inr a))
          (fun a => contract (T.tauZ z) (dirK a false)) (fun a => contract (T.tauZ z) (dirK a true))).rank := by
        rw [hGψ, hgu, Claim4.rank_smul_of_isUnit hu]
    _ ≤ Claim4.bMax (tri (T.tauZ z)) xGen pairsD :=
        Claim4.rank_gMat_le_bMax (tri (T.tauZ z)) (contract (T.tauZ z)) (fun ξ => rfl)
          (fun ξ u => tri_altExtend_self₂₃ _ ξ u) T.isMax_tauZ_gen pairsD r c hδz hrk
          (contr_altE_transpose _ _) (fun a => dirK a false) (fun a => dirK a true)
          (fun a => ⟨l a, hdirK a false, hdirK a true⟩) _
    _ = T.bGen := rfl

/-- **the second forms at a complex point of maximal rank**: `rank gMat ≤ b_D` -/
theorem gMat_rank_le_bDs {z : ℂ} (hz : z ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ) {N : ℕ} (l : Fin N → Fin 3)
    (p q : Fin N → Idx m₁ m₂ m₃ → ℂ) (hp : ∀ a, p a ∈ onList (l a)) (hq : ∀ a, q a ∈ onList (l a))
    (coef : Fin N → ℂ) (r c : Fin (twoR T) → Idx m₁ m₂ m₃)
    (hδ : ((contract (T.tauZ z) x).submatrix r c).det ≠ 0) :
    (Claim4.gMat (contract (T.tauZ z) x) r c coef (fun a => contract (T.tauZ z) (p a))
      (fun a => contract (T.tauZ z) (q a))).rank ≤ bDs T := by
  set val : DV m₁ m₂ m₃ N ⊕ Option (Idx m₁ m₂ m₃) → ℂ :=
    Sum.elim (Sum.elim (fun d => if d.2.1 then q d.1 d.2.2 else p d.1 d.2.2) coef)
      (fun o => Option.elim o z x)
  set ψ : RG m₁ m₂ m₃ N →+* ℂ := MvPolynomial.eval val
  have hX : ∀ o, ψ (MvPolynomial.X o) = val o := fun o => MvPolynomial.eval_X _
  have hzu : IsUnit (z ^ T.Kmax) := (isUnit_iff_ne_zero.2 hz).pow _
  have hMψ : (T.matG N).map ψ = z ^ T.Kmax • contract (T.tauZ z) x := by
    rw [Trio.matG, contr_map, ← T.contract_tauPow hz]
    simp only [Trio.map_tauPow, hX]
    rfl
  have hNψ : ∀ a b, (contr (T.tauPow (MvPolynomial.X (Sum.inr none))) (Trio.dirG l a b)).map ψ =
      z ^ T.Kmax • contract (T.tauZ z) (if b then q a else p a) := by
    intro a b
    rw [contr_map, ← T.contract_tauPow hz]
    simp only [Trio.map_tauPow, hX]
    congr 1
    funext v
    simp only [Trio.dirG]
    split_ifs with h1 h2 h2
    · rw [hX]; simp [val, h2]
    · rw [hX]; simp [val, h2]
    · rw [map_zero, hq a v h1]
    · rw [map_zero, hp a v h1]
  have hGψ : (T.genG l r c).map ψ = Claim4.gMat (z ^ T.Kmax • contract (T.tauZ z) x) r c
      coef (fun a => z ^ T.Kmax • contract (T.tauZ z) (p a))
      (fun a => z ^ T.Kmax • contract (T.tauZ z) (q a)) := by
    rw [Trio.genG, Claim4.gMat_map, hMψ]
    simp only [hNψ, Function.comp_def, hX]
    rfl
  obtain ⟨u, hu, hgu⟩ := Claim4.gMat_smul (z ^ T.Kmax) hzu (contract (T.tauZ z) x) r c
    coef (fun a => contract (T.tauZ z) (p a)) (fun a => contract (T.tauZ z) (q a))
  have hδG : ((T.matG N).submatrix r c).det ≠ 0 := by
    intro h0
    have h1 := Trio.det_submatrix_map ψ (T.matG N) r c
    rw [h0, map_zero, hMψ, show (z ^ T.Kmax • contract (T.tauZ z) x).submatrix r c =
        z ^ T.Kmax • (contract (T.tauZ z) x).submatrix r c from rfl, Matrix.det_smul] at h1
    exact (mul_ne_zero (pow_ne_zero _ hzu.ne_zero) hδ) h1.symm
  calc _ = ((T.genG l r c).map ψ).rank := by rw [hGψ, hgu, Claim4.rank_smul_of_isUnit hu]
    _ ≤ _ := Claim4.rank_map_le_rank_fraction ψ _
    _ ≤ bDs T := genRank_le_bDs T l r c hδG

/-- a point of maximal rank is a maximal point of the family `ξ ↦ ι_ξ τ_z` -/
theorem isMaxPoint_of_rank {z : ℂ} (hz : z ≠ 0) {x : Idx m₁ m₂ m₃ → ℂ}
    (hx : (contract (T.tauZ z) x).rank = twoR T) : Claim4.IsMaxPoint (tri (T.tauZ z)) x := by
  intro ξ
  rw [Trio.tri_eq_toLin, Trio.tri_eq_toLin, Claim4.finrank_range_toLinearMap₂',
    Claim4.finrank_range_toLinearMap₂', hx]
  exact rank_contract_tauZ_le_twoR T hz ξ

/-- a nonsingular Gram matrix bounds the rank of a bilinear form from below -/
theorem le_finrank_range_of_gram {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (β : LinearMap.BilinForm ℂ V) {n : ℕ} (h h' : Fin n → V)
    (hdet : (Matrix.of fun i j => β (h i) (h' j)).det ≠ 0) : n ≤ finrank ℂ (LinearMap.range β) := by
  have hli : LinearIndependent ℂ (fun i => (⟨β (h i), h i, rfl⟩ : LinearMap.range β)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hv : g ᵥ* (Matrix.of fun i j => β (h i) (h' j)) = 0 := by
      funext j
      have := congrArg (fun φ : LinearMap.range β => (φ : Module.Dual ℂ V) (h' j)) hg
      simpa [Matrix.vecMul, dotProduct] using this
    exact congr_fun (eq_zero_of_vecMul_eq_zero hdet hv)
  simpa using hli.fintype_card_le_finrank

/-- **Gram form of the transfer** at a complex point of maximal rank -/
theorem gram_le_bDs {z : ℂ} (hz : z ≠ 0) {x : Idx m₁ m₂ m₃ → ℂ}
    (hx : (contract (T.tauZ z) x).rank = twoR T) {N n : ℕ} (l : Fin N → Fin 3)
    (p q : Fin N → Idx m₁ m₂ m₃ → ℂ) (hp : ∀ a, p a ∈ onList (l a)) (hq : ∀ a, q a ∈ onList (l a))
    (coef : Fin N → ℂ) (h h' : Fin n → Idx m₁ m₂ m₃ → ℂ)
    (hh : ∀ i, tri (T.tauZ z) x (h i) = 0) (hh' : ∀ i, tri (T.tauZ z) x (h' i) = 0)
    (ρ ρ' : Fin N → Fin n → Idx m₁ m₂ m₃ → ℂ)
    (hρ : ∀ a i, tri (T.tauZ z) x (ρ a i) = tri (T.tauZ z) (p a) (h i))
    (hρ' : ∀ a i, tri (T.tauZ z) x (ρ' a i) = tri (T.tauZ z) (q a) (h' i))
    (hdet : (Matrix.of fun i j => ∑ a, coef a * tri (T.tauZ z) x (ρ a i) (ρ' a j)).det ≠ 0) :
    n ≤ bDs T := by
  have hL : ∀ ξ u, tri (T.tauZ z) ξ u u = 0 := fun ξ u => tri_altExtend_self₂₃ _ ξ u
  have hmax := isMaxPoint_of_rank T hz hx
  obtain ⟨r, c, hδ⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (contract (T.tauZ z) x)
  revert r c
  rw [hx]
  intro r c hδ
  choose β hβ using fun a => Claim4.exists_isSecond hL hmax (p a) (q a)
  have h1 := gMat_rank_le_bDs T hz x l p q hp hq coef r c hδ
  rw [Claim4.rank_gMat (tri (T.tauZ z)) (contract (T.tauZ z)) (fun ξ => rfl) r c hδ
    (by rw [hx, Fintype.card_fin]) (contr_altE_transpose _ _)
    (fun ξ h l hh hl => Claim4.family_kills hL hmax ξ hh hl) p q coef β hβ] at h1
  let k : Fin n → LinearMap.ker (tri (T.tauZ z) x) := fun i => ⟨h i, hh i⟩
  let k' : Fin n → LinearMap.ker (tri (T.tauZ z) x) := fun i => ⟨h' i, hh' i⟩
  have hent : ∀ i j, (∑ a, coef a • β a) (k i) (k' j) =
      ∑ a, coef a * tri (T.tauZ z) x (ρ a i) (ρ' a j) := by
    intro i j
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      hβ a (k i) (k' j) _ _ (hρ a i) (hρ' a j)]
  refine le_trans (le_finrank_range_of_gram _ k k' ?_) h1
  have e : (Matrix.of fun i j => (∑ a, coef a • β a) (k i) (k' j)) =
      Matrix.of fun i j => ∑ a, coef a * tri (T.tauZ z) x (ρ a i) (ρ' a j) := by
    ext i j; exact hent i j
  rw [e]; exact hdet

/-! ### the exponential tensor -/

/-- the start shift on vectors -/
def shV (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ := fun a => shift T t a * y a

theorem shV_mem_onList (t : ℂ) {y : Idx m₁ m₂ m₃ → ℂ} {l : Fin 3} (hy : y ∈ onList l) :
    shV T t y ∈ onList l := fun v hv => by rw [shV, hy v hv, mul_zero]

theorem tri_tauExp_eq (t : ℂ) (x u v : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) x u v = tri (T.tauZ (Complex.exp t)) (shV T t x) (shV T t u) (shV T t v) := by
  rw [tri_apply', tri_apply']
  simp only [tauExp_eq_shift, shV]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
    ring

theorem shV_surj (t : ℂ) (u : Idx m₁ m₂ m₃ → ℂ) : ∃ v, shV T t v = u :=
  ⟨fun a => (shift T t a)⁻¹ * u a, funext fun a => by
    rw [shV, ← mul_assoc, mul_inv_cancel₀ (by exact Complex.exp_ne_zero _), one_mul]⟩

/-- **Gram form of the transfer for `L_t`** -/
theorem gram_le_bDs_exp (t : ℂ) {x : Idx m₁ m₂ m₃ → ℂ}
    (hx : (T.Lt t x).rank = twoR T) {N n : ℕ} (l : Fin N → Fin 3)
    (p q : Fin N → Idx m₁ m₂ m₃ → ℂ) (hp : ∀ a, p a ∈ onList (l a)) (hq : ∀ a, q a ∈ onList (l a))
    (coef : Fin N → ℂ) (h h' : Fin n → Idx m₁ m₂ m₃ → ℂ)
    (hh : ∀ i, tri (T.tauExp t) x (h i) = 0) (hh' : ∀ i, tri (T.tauExp t) x (h' i) = 0)
    (ρ ρ' : Fin N → Fin n → Idx m₁ m₂ m₃ → ℂ)
    (hρ : ∀ a i, tri (T.tauExp t) x (ρ a i) = tri (T.tauExp t) (p a) (h i))
    (hρ' : ∀ a i, tri (T.tauExp t) x (ρ' a i) = tri (T.tauExp t) (q a) (h' i))
    (hdet : (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp t) x (ρ a i) (ρ' a j)).det ≠ 0) :
    n ≤ bDs T := by
  have hz := Complex.exp_ne_zero t
  have hx' : (contract (T.tauZ (Complex.exp t)) (shV T t x)).rank = twoR T := by
    rw [← hx, Lt_eq_conj, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_shift T t),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_shift T t)]
    rfl
  have hext : ∀ {φ ψ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ}, (∀ v, φ (shV T t v) = ψ (shV T t v)) → φ = ψ :=
    fun h => LinearMap.ext fun u => by obtain ⟨v, rfl⟩ := shV_surj T t u; exact h v
  refine gram_le_bDs T hz hx' l (fun a => shV T t (p a)) (fun a => shV T t (q a))
    (fun a => shV_mem_onList T t (hp a)) (fun a => shV_mem_onList T t (hq a)) coef
    (fun i => shV T t (h i)) (fun i => shV T t (h' i)) (fun i => hext fun v => ?_)
    (fun i => hext fun v => ?_) (fun a i => shV T t (ρ a i)) (fun a i => shV T t (ρ' a i))
    (fun a i => hext fun v => ?_) (fun a i => hext fun v => ?_) ?_
  · rw [← tri_tauExp_eq, hh]; rfl
  · rw [← tri_tauExp_eq, hh']; rfl
  · rw [← tri_tauExp_eq, ← tri_tauExp_eq, hρ]
  · rw [← tri_tauExp_eq, ← tri_tauExp_eq, hρ']
  · simpa only [← tri_tauExp_eq] using hdet

end S3Q
