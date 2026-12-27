import P.Claim4.CountL2b
import P.Claim4.CountGenRad

/-!
# `count`, step (c), at the run roots: kernels of the sign patterns lie in `E` (generically, when `g > b_E`)

* `rank_fromRows_le_of_ker`, `ker_of_rank_fromRows_le`: a row block `U` vanishes on `ker A` iff stacking it does not
  raise the rank;
* `Trio.rank_SU_le`: the universal stacked matrix `[GU_σ ; U · blkK(baseS)]` (`U` the three list sums) has rank `≤ g`
  over the fraction field (specialize keeping a minor of size `≥ g` of `GU_σ`: there `rank = g` and `gen_rad` applies);
* **`Trio.generic_simker`**: generically in the inputs, at every run root, for every sign pattern, the kernel of
  `gMat(B(V,P), σ_ε, …)` is mapped by `blkK(B(V,P))` into `E`.
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

theorem rank_fromRows_le_of_ker {F : Type*} [Field F] {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (A : Matrix n n F) (U : Matrix ι n F) (h : ∀ w, A *ᵥ w = 0 → U *ᵥ w = 0) :
    (Matrix.fromRows A U).rank ≤ A.rank := by
  have h1 := (Matrix.fromRows A U).mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  have hle : LinearMap.ker A.mulVecLin ≤ LinearMap.ker (Matrix.fromRows A U).mulVecLin := fun w hw => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
    rw [Matrix.fromRows_mulVec, hw, h w hw]; ext (_ | _) <;> rfl
  have h3 := Submodule.finrank_mono hle
  rw [Matrix.finrank_range_mulVecLin] at h1 h2
  omega

theorem ker_of_rank_fromRows_le {F : Type*} [Field F] {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (A : Matrix n n F) (U : Matrix ι n F) (h : (Matrix.fromRows A U).rank ≤ A.rank) (w : n → F)
    (hw : A *ᵥ w = 0) : U *ᵥ w = 0 := by
  have h1 := (Matrix.fromRows A U).mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  have hle : LinearMap.ker (Matrix.fromRows A U).mulVecLin ≤ LinearMap.ker A.mulVecLin := fun v hv => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have := congrArg (fun z => z ∘ Sum.inl) hv
    rw [Matrix.fromRows_mulVec] at this
    exact this
  rw [Matrix.finrank_range_mulVecLin] at h1 h2
  have heq : LinearMap.ker (Matrix.fromRows A U).mulVecLin = LinearMap.ker A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hw' : w ∈ LinearMap.ker (Matrix.fromRows A U).mulVecLin := by rw [heq]; exact hw
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec] at hw'
  exact congrArg (fun z => z ∘ Sum.inr) hw'

namespace Trio

variable (T : Trio m₁ m₂ m₃) {N : ℕ}

/-- the list-sum rows -/
def Ulist (A : Type*) [Zero A] [One A] : Matrix (Fin 3) (Idx m₁ m₂ m₃) A := Matrix.of fun l v => if listOf v = l then 1 else 0

theorem Ulist_map {A B : Type*} [Zero A] [One A] [Zero B] [One B] (f : A → B) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    (Ulist (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) A).map f = Ulist B := by
  ext l v; simp only [Ulist, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp [h0, h1]

theorem Ulist_mulVec {F : Type*} [Field F] (y : Idx m₁ m₂ m₃ → F) :
    Ulist (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) F *ᵥ y = fun l => listSum l y := by
  funext l
  simp only [Matrix.mulVec, dotProduct, Ulist, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

theorem Ulist_mulVec_eq_zero {F : Type*} [Field F] (y : Idx m₁ m₂ m₃ → F) :
    Ulist (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) F *ᵥ y = 0 ↔ y ∈ (zeroSum : Submodule F _) := by
  have key : y ∈ (zeroSum : Submodule F _) ↔ ∀ l, listSum l y = 0 := by
    simp [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
  rw [key, Ulist_mulVec, funext_iff]
  rfl

/-- the universal stacked matrix -/
def SU (lj : Fin N → Fin 3) (σ : Fin N → ℂ) (r₀ c₀ : Fin (T.Mg).rank → Idx m₁ m₂ m₃) :
    Matrix (Idx m₁ m₂ m₃ ⊕ Fin 3) (Idx m₁ m₂ m₃) (RS m₁ m₂ m₃ N) :=
  Matrix.fromRows (T.GU lj σ r₀ c₀) (Ulist (RS m₁ m₂ m₃ N) * Claim4.blkK (T.baseS (N := N)) r₀ c₀)

/-- `baseS` at a generic point (for any trio) -/
theorem baseS_map_gen' (c₁ : SVar m₁ m₂ m₃ N → KE m₁ m₂ m₃) :
    (T.baseS (N := N)).map (MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)) =
      T.Mg := by
  set gen := MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)
  set genA : RS m₁ m₂ m₃ N →ₐ[ℂ] KE m₁ m₂ m₃ := MvPolynomial.aeval (Sum.elim c₁ fun o => genPt o)
  have hgenA : (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) = gen := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp [genA, gen]
  rw [baseS, BP]
  ext a b
  simp only [contr, Matrix.map_apply, Matrix.add_apply, map_add, map_sum, map_mul, Mg, contract]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [show gen (MvPolynomial.C (T.Sexp (F := ℂ) u a b)) = T.Sexp u a b by
      simp only [gen, MvPolynomial.eval₂Hom_C]; exact algebraMap_Sexp T u a b]
    congr 1
    rw [← hgenA, RingHom.coe_coe, show genA (projEP (fun v => (MvPolynomial.X (Sum.inr v) : RS m₁ m₂ m₃ N)) u) =
      projEP (fun v => genA (MvPolynomial.X (Sum.inr v))) u from congrFun (projEP_map genA _) u]
    simp only [genA, MvPolynomial.aeval_X, Sum.elim_inr]
    rw [projEP_eq_projE4, ← genE4_eq_projE]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [show gen (MvPolynomial.C (Jform u a b : ℂ)) = Jform u a b by
      simp only [gen, MvPolynomial.eval₂Hom_C]; exact algebraMap_Jform u a b]
    simp [gen]

/-- `dirS` at a generic point -/
theorem dirS_map_gen (lj : Fin N → Fin 3) (c₁ : SVar m₁ m₂ m₃ N → KE m₁ m₂ m₃) (j : Fin N) (k : Fin 2) :
    (T.dirS lj j k).map (MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)) =
      T.Bg (projE4 (restr (lj j) fun v => c₁ (j, k, false, v))) (restr (lj j) fun v => c₁ (j, k, true, v)) := by
  set gen := MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)
  set genA : RS m₁ m₂ m₃ N →ₐ[ℂ] KE m₁ m₂ m₃ := MvPolynomial.aeval (Sum.elim c₁ fun o => genPt o)
  have hgenA : (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) = gen := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp [genA, gen]
  have hBPg : ∀ e p : Idx m₁ m₂ m₃ → RS m₁ m₂ m₃ N, (T.BP e p).map gen =
      contract (T.Sexp (F := KE m₁ m₂ m₃)) (fun v => gen (e v)) + contract Jform (fun v => gen (p v)) := by
    intro e p
    rw [BP]
    ext a b
    simp only [contr, contract, Matrix.map_apply, Matrix.add_apply, map_add, map_sum, map_mul]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      simp only [gen, MvPolynomial.eval₂Hom_C]; exact algebraMap_Sexp T u a b
    · refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      simp only [gen, MvPolynomial.eval₂Hom_C]; exact algebraMap_Jform u a b
  rw [dirS, hBPg, ← hgenA]
  rw [show (fun v => (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) (projEP (restr (lj j)
      (fun v => (MvPolynomial.X (Sum.inl (j, k, false, v)) : RS m₁ m₂ m₃ N))) v)) =
    fun v => genA (projEP (restr (lj j) (fun v => (MvPolynomial.X (Sum.inl (j, k, false, v)) :
      RS m₁ m₂ m₃ N))) v) from rfl, projEP_map genA, restr_map _ (map_zero _),
    show (fun v => (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) (restr (lj j)
      (fun v => (MvPolynomial.X (Sum.inl (j, k, true, v)) : RS m₁ m₂ m₃ N)) v)) =
    fun v => genA (restr (lj j) (fun v => (MvPolynomial.X (Sum.inl (j, k, true, v)) :
      RS m₁ m₂ m₃ N)) v) from rfl, restr_map _ (map_zero _)]
  simp only [genA, MvPolynomial.aeval_X, Sum.elim_inl]
  rw [projEP_eq_projE4]
  rfl

/-- **the universal stacked matrix has rank `≤ g`** (when `g > b_E`) -/
theorem rank_SU_le (hc1 : twoR T = twoK T + 2) (hsc : T.ScalarTest) (hleaf : T.LeafFacts)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hbg : T.bEGen < T.gGen) (lj : Fin N → Fin 3)
    (r₀ c₀ : Fin (T.Mg).rank → Idx m₁ m₂ m₃) (hδ : ((T.Mg).submatrix r₀ c₀).det ≠ 0) (σ : Fin N → ℂ)
    (hGU : T.gGen ≤ ((T.GU lj σ r₀ c₀).map (algebraMap (RS m₁ m₂ m₃ N) (FractionRing (RS m₁ m₂ m₃ N)))).rank) :
    ((T.SU lj σ r₀ c₀).map (algebraMap (RS m₁ m₂ m₃ N) (FractionRing (RS m₁ m₂ m₃ N)))).rank ≤ T.gGen := by
  classical
  obtain ⟨rS, cS, hmS⟩ := Claim4.exists_det_ne_zero_of_rank_fraction (T.SU lj σ r₀ c₀)
  obtain ⟨rG, cG, hmG⟩ := Claim4.exists_det_ne_zero_of_rank_fraction (T.GU lj σ r₀ c₀)
  set d := ((T.baseS (N := N)).submatrix r₀ c₀).det
  have hd : d ≠ 0 := by
    intro h0; apply hδ
    set gen := MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃))
      (Sum.elim (fun _ : SVar m₁ m₂ m₃ N => (0 : KE m₁ m₂ m₃)) fun o => genPt o)
    have h1 : gen d = (((T.baseS (N := N)).map gen).submatrix r₀ c₀).det := RingHom.map_det _ _
    rw [h0, map_zero, baseS_map_gen'] at h1
    exact h1.symm
  obtain ⟨c₁, hc₁⟩ := exists_spec_ne_zero_gen (mul_ne_zero (mul_ne_zero hmS hmG) hd)
  set gen : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)
  rw [map_mul, map_mul] at hc₁
  have hS' := left_ne_zero_of_mul (left_ne_zero_of_mul hc₁)
  have hG' := right_ne_zero_of_mul (left_ne_zero_of_mul hc₁)
  have hd' := right_ne_zero_of_mul hc₁
  refine (Claim4.le_rank_map_of_det gen _ rS cS hS').trans ?_
  -- the directions at the generic point
  set vD : Fin N → Fin 2 → Idx m₁ m₂ m₃ → KE m₁ m₂ m₃ :=
    fun j k => (if k = 0 then (1 : KE m₁ m₂ m₃) else -1) • projE4 (restr (lj j) fun v => c₁ (j, k, false, v))
  set wD : Fin N → Fin 2 → Idx m₁ m₂ m₃ → KE m₁ m₂ m₃ :=
    fun j k => (if k = 0 then (1 : KE m₁ m₂ m₃) else -1) • restr (lj j) fun v => c₁ (j, k, true, v)
  have hvE : ∀ j k, vD j k ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _) := fun j k =>
    Submodule.smul_mem _ _ (projE_mem _)
  have hvL : ∀ j k, vD j k ∈ onList (lj j) := fun j k => Submodule.smul_mem _ _ (projE4_restr_onList _ _)
  have hwL : ∀ j k, wD j k ∈ onList (lj j) := fun j k => Submodule.smul_mem _ _ (fun v hv => if_neg hv)
  have hGg : (T.GU lj σ r₀ c₀).map gen = Claim4.gMat T.Mg r₀ c₀ (fun j => algebraMap ℂ (KE m₁ m₂ m₃) (σ j))
      (fun j => T.Bg (vD j 0) (wD j 0)) (fun j => T.Bg (vD j 1) (wD j 1)) := by
    rw [GU, Claim4.gMat_map, baseS_map_gen']
    congr 1
    · funext j; simp [gen]
    · funext j; rw [dirS_map_gen]; simp [vD, wD]
    · funext j
      rw [Claim4.mapR_neg, dirS_map_gen]
      simp only [vD, wD, if_neg (show (1 : Fin 2) ≠ 0 by decide), neg_smul, one_smul, Bg, contract_neg, neg_add]
  -- `rank = g` there
  have hge : T.gGen ≤ ((T.GU lj σ r₀ c₀).map gen).rank := hGU.trans (Claim4.le_rank_map_of_det gen _ rG cG hG')
  have hle : ((T.GU lj σ r₀ c₀).map gen).rank ≤ T.gGen := by
    rw [hGg]
    set Lm : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) →
        Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (KE m₁ m₂ m₃) :=
      fun ξ => contract T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) + contract Jform ξ.2
    have hLm : ∀ ξ, T.simFamily ξ = Matrix.toLinearMap₂' (KE m₁ m₂ m₃) (Lm ξ) := fun ξ => by rw [map_add]; rfl
    have hL : ∀ ξ (u : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃), T.simFamily ξ u u = 0 := fun ξ u => T.simFamily_alt ξ u
    set ξ₀ : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) := (xE, genPt)
    have hM₀ : Lm ξ₀ = T.Mg := rfl
    have hδ' : ((Lm ξ₀).submatrix r₀ c₀).det ≠ 0 := by rw [hM₀]; exact hδ
    have hrk' : (Lm ξ₀).rank = Fintype.card (Fin (T.Mg).rank) := by rw [hM₀, Fintype.card_fin]
    have halt' : (Lm ξ₀)ᵀ = -Lm ξ₀ := by rw [hM₀]; exact T.Mg_alt
    set p' : Fin N → ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) :=
      fun a => (⟨vD a 0, hvE a 0⟩, wD a 0)
    set q' : Fin N → ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) :=
      fun a => (⟨vD a 1, hvE a 1⟩, wD a 1)
    have hpq : ∀ a, (p' a, q' a) ∈ (pairsG : Set ((ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)) ×
        (ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)))) :=
      fun a => ⟨lj a, hvL a 0, hwL a 0, hvL a 1, hwL a 1⟩
    exact Claim4.rank_gMat_le_bMax (L := T.simFamily) (Lm := Lm) (ξ₀ := ξ₀) (k := Fin (T.Mg).rank)
      (n := Idx m₁ m₂ m₃) (K := KE m₁ m₂ m₃) (X := ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃))
      hLm hL T.isMax_simFamily pairsG r₀ c₀ hδ' hrk' halt' p' q' hpq (fun j => algebraMap ℂ (KE m₁ m₂ m₃) (σ j))
  have hrkg : (Claim4.gMat T.Mg r₀ c₀ (fun j => algebraMap ℂ (KE m₁ m₂ m₃) (σ j))
      (fun j => T.Bg (vD j 0) (wD j 0)) (fun j => T.Bg (vD j 1) (wD j 1))).rank = T.gGen := by
    rw [← hGg]; exact le_antisymm hle hge
  -- the stacked matrix there
  have hSg : (T.SU lj σ r₀ c₀).map gen = Matrix.fromRows ((T.GU lj σ r₀ c₀).map gen)
      (Ulist (KE m₁ m₂ m₃) * Claim4.blkK T.Mg r₀ c₀) := by
    rw [SU, Matrix.fromRows_map]
    congr 1
    refine (Matrix.map_mul (f := gen)).trans ?_
    rw [Ulist_map (⇑gen) (map_zero gen) (map_one gen), Claim4.blkK_map]
    exact congrArg (fun M => Ulist (KE m₁ m₂ m₃) * Claim4.blkK M r₀ c₀) (baseS_map_gen' T c₁)
  rw [hSg]
  refine (rank_fromRows_le_of_ker _ _ fun u hu => ?_).trans hle
  rw [hGg] at hu
  rw [show (Ulist (KE m₁ m₂ m₃) * Claim4.blkK T.Mg r₀ c₀) *ᵥ u =
    Ulist (KE m₁ m₂ m₃) *ᵥ (Claim4.blkK T.Mg r₀ c₀ *ᵥ u) from (Matrix.mulVec_mulVec _ _ _).symm,
    Ulist_mulVec_eq_zero]
  exact T.gen_rad hc1 hsc hleaf h₁ h₂ h₃ hbg lj r₀ c₀ hδ _ vD wD hvE hvL hwL hrkg u hu

section root

variable (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ) (lj : Fin N → Fin 3)

/-- the universal base at the root data -/
theorem baseS_map_valS (c : SecVar Q R (digits MM Q) N → ℂ) (s : ZMod Q) (hs : s ∈ Srun Q R) :
    (MM.T.baseS (N := N)).map (((MvPolynomial.aeval (valS MM Q R lj c s) : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ)) :
      RS m₁ m₂ m₃ N →+* ℂ) = Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s) := by
  have hV0 : rootV MM Q R c s ∈ zeroSum := Grid.Vz_mem_zeroSum Q MM _
    (fun l u hu => (coefs_W MM Q R _ l (baseIn_mem Q MM R c l)).1 u hu)
    (fun l => (coefs_W MM Q R _ l (baseIn_mem Q MM R c l)).2 s hs)
  show (MM.T.baseS (N := N)).map (MvPolynomial.aeval (valS MM Q R lj c s) : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) = _
  rw [baseS_map_eval]
  simp only [valS, Sum.elim_inr]
  rw [Grid.projE'_add, Grid.projE'_sub, Grid.projE'_of_mem hV0, Grid.projE'_of_mem (Grid.projE'_mem _), sub_self,
    add_zero]
  refine Grid.Btest_eq_of_sub_mem MM.T _ ?_
  rw [show rootV MM Q R c s + (rootP MM Q R c s - projE' (rootP MM Q R c s)) - rootP MM Q R c s =
    rootV MM Q R c s - projE' (rootP MM Q R c s) by abel]
  exact Submodule.sub_mem _ hV0 (Grid.projE'_mem _)

/-- the universal combination at the root data -/
theorem GU_map_valS (c : SecVar Q R (digits MM Q) N → ℂ) (s : ZMod Q) (hs : s ∈ Srun Q R) (σ : Fin N → ℂ)
    (r₀ c₀ : Fin (MM.T.Mg).rank → Idx m₁ m₂ m₃) :
    (MM.T.GU lj σ r₀ c₀).map (((MvPolynomial.aeval (valS MM Q R lj c s) : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ)) :
      RS m₁ m₂ m₃ N →+* ℂ) = Claim4.gMat (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀ σ
        (fun j => Grid.Btest MM.T (rootVd MM Q R lj c s j 0) (rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (rootVd MM Q R lj c s j 1) (rootPd MM Q R lj c s j 1)) := by
  set evR : RS m₁ m₂ m₃ N →+* ℂ :=
    ((MvPolynomial.aeval (valS MM Q R lj c s) : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) with hevR
  have hbase := baseS_map_valS MM Q R lj c s hs
  have hdcy := dirCoefs_supp MM Q R lj _ (dirIn_mem Q MM R lj c)
  have hdcs := fun j k => dirCoefs_run MM Q R lj _ (dirIn_mem Q MM R lj c) j k s hs
  have hdir : ∀ j k, (MM.T.dirS lj j k).map evR =
      Grid.Btest MM.T (rootVd MM Q R lj c s j k) (rootPd MM Q R lj c s j k) := by
    intro j k
    show (MM.T.dirS lj j k).map (MvPolynomial.aeval (valS MM Q R lj c s) : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) = _
    rw [dirS_map_eval]
    simp only [valS, Sum.elim_inl, if_true, if_false, Bool.false_eq_true]
    have h1 : rootVd MM Q R lj c s j k ∈ zeroSum := Grid.Vz_mem_zeroSum Q MM _ (hdcy j k) (hdcs j k)
    have h2 : rootVd MM Q R lj c s j k ∈ (onList (lj j) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
      Vz_dir_onList _ Q lj _ j k _
    have h3 : rootPd MM Q R lj c s j k ∈ (onList (lj j) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
      Pz_dir_onList _ Q lj _ j k _
    rw [show (fun v => rootVd MM Q R lj c s j k v) = rootVd MM Q R lj c s j k from rfl,
      show (fun v => rootPd MM Q R lj c s j k v) = rootPd MM Q R lj c s j k from rfl,
      projE'_restr_of_mem h1 h2, restr_of_onList h3]
  simp only [GU, Claim4.gMat_map, hbase]
  congr 1
  · funext j; simp [evR]
  · funext j; exact hdir j 0
  · funext j; rw [Claim4.mapR_neg, hdir j 1]

/-- **at generic inputs, at every run root, every sign pattern has rank `≥ g` and its kernel goes into `E`** -/
theorem generic_simker (hc1 : twoR MM.T = twoK MM.T + 2) (hsc : MM.T.ScalarTest) (hleaf : MM.T.LeafFacts)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hbg : MM.T.bEGen < MM.T.gGen)
    (hsurj : ∀ s ∈ Srun Q R, ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
      ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) R) ∧
        Grid.Vz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s) = e ∧
        ∀ l, listSum l (Grid.Pz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s)) = listSum l p)
    (r₀ c₀ : Fin (MM.T.Mg).rank → Idx m₁ m₂ m₃) (hδ : ((MM.T.Mg).submatrix r₀ c₀).det ≠ 0)
    (hGU : ∀ ε : Aux N, MM.T.gGen ≤ ((MM.T.GU lj (Claim4.sgnAux ε) r₀ c₀).map
      (algebraMap (RS m₁ m₂ m₃ N) (FractionRing (RS m₁ m₂ m₃ N)))).rank) :
    Generically fun c : SecVar Q R (digits MM Q) N → ℂ => ∀ s ∈ Srun Q R,
      ((Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)).submatrix r₀ c₀).det ≠ 0 ∧
      ∀ ε : Aux N, MM.T.gGen ≤ (Claim4.gMat (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀
        (Claim4.sgnAux ε) (fun j => Grid.Btest MM.T (rootVd MM Q R lj c s j 0) (rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (rootVd MM Q R lj c s j 1) (rootPd MM Q R lj c s j 1))).rank ∧
      ∀ u : Idx m₁ m₂ m₃ → ℂ, Claim4.gMat (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀
        (Claim4.sgnAux ε) (fun j => Grid.Btest MM.T (rootVd MM Q R lj c s j 0) (rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (rootVd MM Q R lj c s j 1) (rootPd MM Q R lj c s j 1)) *ᵥ u = 0 →
        Claim4.blkK (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀ *ᵥ u ∈ zeroSum := by
  refine (generic_simdata MM Q R lj hsurj r₀ c₀ hδ hGU).mono fun c hc s hs => ⟨(hc s hs).1, fun ε =>
    ⟨(hc s hs).2 ε, fun u hu => ?_⟩⟩
  set evR : RS m₁ m₂ m₃ N →+* ℂ :=
    ((MvPolynomial.aeval (valS MM Q R lj c s) : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ)
  have hSU := MM.T.rank_SU_le hc1 hsc hleaf h₁ h₂ h₃ hbg lj r₀ c₀ hδ (Claim4.sgnAux ε) (hGU ε)
  have hSev : (MM.T.SU lj (Claim4.sgnAux ε) r₀ c₀).map evR = Matrix.fromRows
      (Claim4.gMat (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀
        (Claim4.sgnAux ε) (fun j => Grid.Btest MM.T (rootVd MM Q R lj c s j 0) (rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (rootVd MM Q R lj c s j 1) (rootPd MM Q R lj c s j 1)))
      (Ulist ℂ * Claim4.blkK (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀) := by
    rw [SU, Matrix.fromRows_map, GU_map_valS MM Q R lj c s hs]
    congr 1
    refine (Matrix.map_mul (f := evR)).trans ?_
    rw [Ulist_map (⇑evR) (map_zero evR) (map_one evR), Claim4.blkK_map]
    exact congrArg (fun M => Ulist ℂ * Claim4.blkK M r₀ c₀) (baseS_map_valS MM Q R lj c s hs)
  have hrk : (Matrix.fromRows (Claim4.gMat (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀
        (Claim4.sgnAux ε) (fun j => Grid.Btest MM.T (rootVd MM Q R lj c s j 0) (rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (rootVd MM Q R lj c s j 1) (rootPd MM Q R lj c s j 1)))
      (Ulist ℂ * Claim4.blkK (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀)).rank ≤
      (Claim4.gMat (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀
        (Claim4.sgnAux ε) (fun j => Grid.Btest MM.T (rootVd MM Q R lj c s j 0) (rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (rootVd MM Q R lj c s j 1) (rootPd MM Q R lj c s j 1))).rank := by
    rw [← hSev]
    exact ((Claim4.rank_map_le_rank_fraction evR _).trans hSU).trans ((hc s hs).2 ε)
  have h0 := ker_of_rank_fromRows_le _ _ hrk u hu
  rw [show (Ulist ℂ * Claim4.blkK (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀) *ᵥ u =
    Ulist ℂ *ᵥ (Claim4.blkK (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀ *ᵥ u) from
      (Matrix.mulVec_mulVec _ _ _).symm, Ulist_mulVec_eq_zero] at h0
  exact h0

end root

end Trio

end Circle
