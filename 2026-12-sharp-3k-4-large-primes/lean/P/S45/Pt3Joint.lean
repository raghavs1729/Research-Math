import P.S45.Pt3Pt
import P.S45.Pt3Spec
import P.S45.JointDecomp

/-!
# S45/Pt3Joint — (J⁺): the pointwise joint spaces of a specialization

`ptJointData_of_spec`: `PtJointData T Sp.V (fun t => Sp.KptF (b t) (hb t))` for a specialization whose subalgebra
contains `z⁻¹`, the values `λ_t(e_a)`, a basis `hk` of `kerF` with representing matrices, the inverse of one
maximal minor of each `b t`, of `hk` and of `ω`, and the inverses of separating differences `λ_s(hk j) − λ_s'(hk j)`.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}


/-- rows with a nonvanishing maximal minor are linearly independent -/
theorem li_of_minor {F : Type*} [Field F] {n : Type*} {r : ℕ} (v : Fin r → n → F) (e : Fin r → n)
    (hdet : (Matrix.of fun i j => v i (e j)).det ≠ 0) : LinearIndependent F v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : g ᵥ* (Matrix.of fun i j => v i (e j)) = 0 := by
    funext j
    have := congrFun hg (e j)
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
  have h2 := Matrix.eq_zero_of_vecMul_eq_zero hdet h1
  exact fun i => congrFun h2 i

/-- rank–nullity for a square matrix -/
theorem finrank_ker_add_rank {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n F) :
    finrank F (LinearMap.ker M.mulVecLin) + M.rank = Fintype.card n := by
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [finrank_fintype_fun_eq_card] at this
  rw [← Matrix.finrank_range_mulVecLin, add_comm]; exact this

theorem lin_eq_sum (L : (Idx m₁ m₂ m₃ → (Kbar m₁ m₂ m₃)) →ₗ[(Kbar m₁ m₂ m₃)] (Kbar m₁ m₂ m₃)) (h : Idx m₁ m₂ m₃ → (Kbar m₁ m₂ m₃)) :
    L h = ∑ a, h a * L (fun b => if a = b then 1 else 0) := by
  rw [LinearMap.pi_apply_eq_sum_univ L h]; rfl

section Val

variable {k : ℕ} {f : Fin k → (Kbar m₁ m₂ m₃)} (Sp : Spec f) {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V)

theorem lin_mem {L : (Idx m₁ m₂ m₃ → (Kbar m₁ m₂ m₃)) →ₗ[(Kbar m₁ m₂ m₃)] (Kbar m₁ m₂ m₃)} (hL : ∀ a, L (fun b => if a = b then 1 else 0) ∈ specAlg f)
    {h : Idx m₁ m₂ m₃ → (Kbar m₁ m₂ m₃)} (hh : ∀ a, h a ∈ specAlg f) : L h ∈ specAlg f := by
  rw [lin_eq_sum]; exact Subalgebra.sum_mem _ fun a _ => mul_mem (hh a) (hL a)

/-- the specialization of a functional whose coefficients lie in the subalgebra -/
def Spec.lamPt (L : (Idx m₁ m₂ m₃ → (Kbar m₁ m₂ m₃)) →ₗ[(Kbar m₁ m₂ m₃)] (Kbar m₁ m₂ m₃)) (hL : ∀ a, L (fun b => if a = b then 1 else 0) ∈ specAlg f) :
    (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ where
  toFun d := ∑ a, d a * Sp.val hp (L (fun b => if a = b then 1 else 0)) (hL a)
  map_add' d d' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c d := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem Spec.val_lin {L : (Idx m₁ m₂ m₃ → (Kbar m₁ m₂ m₃)) →ₗ[(Kbar m₁ m₂ m₃)] (Kbar m₁ m₂ m₃)} (hL : ∀ a, L (fun b => if a = b then 1 else 0) ∈ specAlg f)
    {h : Idx m₁ m₂ m₃ → (Kbar m₁ m₂ m₃)} (hh : ∀ a, h a ∈ specAlg f) :
    Sp.val hp (L h) (lin_mem hL hh) = Sp.lamPt hp L hL (Sp.valV hp h hh) := by
  rw [Sp.val_congr hp (lin_eq_sum L h) _ (Subalgebra.sum_mem _ fun a _ => mul_mem (hh a) (hL a))]
  refine (Sp.val_sum hp Finset.univ (fun a => h a * L (fun b => if a = b then 1 else 0))
    (fun a => mul_mem (hh a) (hL a))).trans ?_
  exact Finset.sum_congr rfl fun a _ => Sp.val_mul hp _ _ (hh a) (hL a)

/-- values of rows with a maximal minor invertible in the subalgebra are linearly independent -/
theorem Spec.li_val {r : ℕ} (v : Fin r → Idx m₁ m₂ m₃ → (Kbar m₁ m₂ m₃)) (hv : ∀ j a, v j a ∈ specAlg f)
    (e : Fin r → Idx m₁ m₂ m₃) (hdet : (Matrix.of fun i j => v i (e j)).det ≠ 0)
    (hinv : (Matrix.of fun i j => v i (e j)).det⁻¹ ∈ specAlg f) :
    LinearIndependent ℂ fun j => Sp.valV hp (v j) (hv j) := by
  refine li_of_minor _ e ?_
  have hN : ∀ i j, (Matrix.of fun i j => v i (e j)) i j ∈ specAlg f := fun i j => hv i (e j)
  have h1 := Sp.val_ne_zero_of_inv hp _ (det_mem _ hN) hdet hinv
  rw [Sp.val_det hp _ hN] at h1
  exact h1

/-- the value of a kernel vector lies in the pointwise kernel -/
theorem Spec.valV_mem_ptKer (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {h : Idx m₁ m₂ m₃ → (Kbar m₁ m₂ m₃)}
    (hh : ∀ a, h a ∈ specAlg f) (hk : h ∈ kerF (Kbar m₁ m₂ m₃) T) :
    Sp.valV hp h hh ∈ ptKer T (p none) (fun a => p (some a)) := by
  have h0 : contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T) *ᵥ h = 0 := hk
  have h1 := Sp.valW_mulVec hp (contract_mem hzi (xF_mem (T := T))) hh
  rw [Sp.valW_congr hp h0 _ (fun _ => zero_mem _), Sp.valM_contract hp hzi (xF_mem (T := T)), Sp.valV_xF] at h1
  rw [ptKer, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · rfl
  · funext a; exact Sp.val_zero hp

end Val

section Joint

variable {k : ℕ} {f : Fin k → (Kbar m₁ m₂ m₃)} (Sp : Spec f) {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V)

set_option maxHeartbeats 1600000 in
/-- **specialization of the joint condition**: the value of a vector of the joint space of `L` lies in the
pointwise joint space of the specialized functional -/
theorem Spec.valV_mem_ptJoint (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f)
    (L : (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) →ₗ[Kbar m₁ m₂ m₃] Kbar m₁ m₂ m₃)
    (hL : ∀ a, L (fun b => if a = b then 1 else 0) ∈ specAlg f)
    {r₀ : ℕ} (hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hkm : ∀ j a, hk j a ∈ specAlg f)
    (hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) T)
    (A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hA : ∀ j i l, A j i l ∈ specAlg f)
    (hArep : ∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (hk j) (Matrix.toLin' (A j)))
    (hspan : ptKer T (p none) (fun a => p (some a)) ≤
      Submodule.span ℂ (Set.range fun j => Sp.valV hp (hk j) (hkm j)))
    (hmax : ∀ y, finrank ℂ (LinearMap.range (T3pt T (p none) y)) ≤
      finrank ℂ (LinearMap.range (T3pt T (p none) fun a => p (some a))))
    {d : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} (hd : ∀ a, d a ∈ specAlg f)
    (hdJ : d ∈ jointSpace (Kbar m₁ m₂ m₃) T L) :
    Sp.valV hp d hd ∈ ptJoint T (p none) (fun a => p (some a)) (Sp.lamPt hp L hL) := by
  classical
  rw [mem_ptJoint]
  intro h hh A' hA'
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan hh)
  let C : Fin r₀ → Kbar m₁ m₂ m₃ := fun j => algebraMap ℂ _ (c j)
  have hCm : ∀ j, C j ∈ specAlg f := fun j => Subalgebra.algebraMap_mem _ _
  let hcv : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃ := fun a => ∑ j, C j * hk j a
  have hcvm : ∀ a, hcv a ∈ specAlg f := fun a => Subalgebra.sum_mem _ fun j _ => mul_mem (hCm j) (hkm j a)
  have hcv_eq : hcv = ∑ j, C j • hk j := by funext a; simp [hcv, Finset.sum_apply]
  have hcvK : hcv ∈ kerF (Kbar m₁ m₂ m₃) T := by
    rw [hcv_eq]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hkK j)
  have hval : Sp.valV hp hcv hcvm = h := by
    rw [← hc]; funext a
    refine (Sp.val_sum hp Finset.univ (fun j => C j * hk j a) (fun j => mul_mem (hCm j) (hkm j a))).trans ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (Sp.val_mul hp _ _ (hCm j) (hkm j a)).trans ?_
    rw [show Sp.val hp (C j) (hCm j) = c j from Sp.val_algebraMap hp (c j)]; rfl
  let Ac : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) := fun i l => ∑ j, C j * A j i l
  have hAc_eq : Ac = ∑ j, C j • A j := by ext i l; simp [Ac, Matrix.sum_apply]
  have hrep : RepresentsF (Kbar m₁ m₂ m₃) T hcv (Matrix.toLin' Ac) := by
    intro z q
    rw [← T3_eq_tauF, ← T3_eq_tauF, hAc_eq, hcv_eq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T3_eq_tauF, T3_eq_tauF, hArep j z q]
  let lamc : Kbar m₁ m₂ m₃ := L hcv
  have hlamm : lamc ∈ specAlg f := lin_mem hL hcvm
  have hvlam : Sp.val hp lamc hlamm = Sp.lamPt hp L hL h := by
    rw [← hval]; exact Sp.val_lin hp hL hcvm
  let M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) :=
    fun i l => Ac i l - lamc * (if i = l then 1 else 0)
  have hMm : ∀ i l, M i l ∈ specAlg f := fun i l =>
    sub_mem (Subalgebra.sum_mem _ fun j _ => mul_mem (hCm j) (hA j i l))
      (mul_mem hlamm (by split_ifs; exacts [one_mem _, zero_mem _]))
  have hMlin : (Matrix.toLin' Ac - lamc • LinearMap.id :
      Module.End (Kbar m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)) = Matrix.toLin' M := by
    have : M = Ac - lamc • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) := by
      ext i l; simp [M, Matrix.one_apply]
    rw [this, map_sub, map_smul, Matrix.toLin'_one]
  have J := hdJ hcv hcvK (Matrix.toLin' Ac) hrep
  rw [hMlin] at J
  have h1 := Sp.valV_mem_ptKer hp hzi (pow_apply_mem hMm hd _) J
  have h2 := Sp.valW_pow hp hMm hd (Fintype.card (Idx m₁ m₂ m₃))
  have h3 : (Matrix.toLin' (Sp.valM hp M hMm) ^ Fintype.card (Idx m₁ m₂ m₃)) (Sp.valV hp d hd) ∈
      ptKer T (p none) (fun a => p (some a)) := by
    have h2' : Sp.valV hp _ (pow_apply_mem hMm hd (Fintype.card (Idx m₁ m₂ m₃))) =
        (Matrix.toLin' (Sp.valM hp M hMm) ^ Fintype.card (Idx m₁ m₂ m₃)) (Sp.valV hp d hd) := h2
    rw [← h2']; exact h1
  obtain ⟨B₀, hB₀⟩ : ∃ B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ),
      B = Matrix.toLin' (Sp.valM hp M hMm) + Sp.lamPt hp L hL h • LinearMap.id := ⟨_, rfl⟩
  have key : (T3pt T (p none) (fun a => p (some a))).comp B₀ = T3pt T (p none) h := by
    refine (Pi.basisFun ℂ _).ext fun j => (Pi.basisFun ℂ _).ext fun c' => ?_
    rw [LinearMap.comp_apply, Pi.basisFun_apply, Pi.basisFun_apply]
    have E : tauF (Kbar m₁ m₂ m₃) T (xF (Kbar m₁ m₂ m₃) T) (M *ᵥ Pi.single j 1) (Pi.single c' 1) =
        tauF (Kbar m₁ m₂ m₃) T hcv (Pi.single j 1) (Pi.single c' 1) -
          lamc * tauF (Kbar m₁ m₂ m₃) T (xF (Kbar m₁ m₂ m₃) T) (Pi.single j 1) (Pi.single c' 1) := by
      have r := hrep (Pi.single j 1) (Pi.single c' 1)
      have e1 : Matrix.toLin' Ac (Pi.single j 1) = M *ᵥ Pi.single j 1 + lamc • Pi.single j 1 := by
        have : Matrix.toLin' M (Pi.single j 1) = M *ᵥ Pi.single j 1 := rfl
        rw [← this, ← hMlin]; simp
      rw [e1, ← T3_eq_tauF, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, T3_eq_tauF,
        T3_eq_tauF, smul_eq_mul] at r
      rw [← r]; ring
    have hs : ∀ (i : Idx m₁ m₂ m₃) (a : Idx m₁ m₂ m₃),
        (Pi.single i (1 : Kbar m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) a ∈ specAlg f := fun i => single_mem i
    have hMs : ∀ a, (M *ᵥ Pi.single j 1) a ∈ specAlg f := mulVec_mem hMm (hs j)
    have hx : ∀ a, xF (Kbar m₁ m₂ m₃) T a ∈ specAlg f := xF_mem (T := T)
    have V := Sp.val_congr hp E (tauF_mem hzi hx hMs (hs c'))
      (sub_mem (tauF_mem hzi hcvm (hs j) (hs c')) (mul_mem hlamm (tauF_mem hzi hx (hs j) (hs c'))))
    rw [Sp.val_tauF hp hzi hx hMs (hs c'), Sp.val_sub hp _ _ (tauF_mem hzi hcvm (hs j) (hs c'))
      (mul_mem hlamm (tauF_mem hzi hx (hs j) (hs c'))), Sp.val_mul hp _ _ hlamm (tauF_mem hzi hx (hs j) (hs c')),
      Sp.val_tauF hp hzi hcvm (hs j) (hs c'), Sp.val_tauF hp hzi hx (hs j) (hs c'), Sp.valV_xF, Sp.valV_single, Sp.valV_single, hval, hvlam] at V
    have W : Sp.valV hp (M *ᵥ Pi.single j 1) hMs = Matrix.toLin' (Sp.valM hp M hMm) (Pi.single j 1) := by
      have := Sp.valW_mulVec hp hMm (hs j)
      rw [show Sp.valW hp (Pi.single j 1) (hs j) = Pi.single j 1 from Sp.valV_single hp j] at this
      exact this
    rw [W] at V
    rw [hB₀, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, T3pt_eq_tauPt, T3pt_eq_tauPt,
      T3pt_eq_tauPt, V, smul_eq_mul]
    ring
  have hB₀rep : ∀ u, T3pt T (p none) (fun a => p (some a)) (B₀ u) = T3pt T (p none) h u :=
    fun u => congrArg (fun g => g u) key
  have hh' : h ∈ LinearMap.ker (T3pt T (p none) fun a => p (some a)) := by rw [← ptKer_eq]; exact hh
  have hd0 : ((B₀ - Sp.lamPt hp L hL h • LinearMap.id : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) ^
      Fintype.card (Idx m₁ m₂ m₃)) (Sp.valV hp d hd) ∈ LinearMap.ker (T3pt T (p none) fun a => p (some a)) := by
    rw [hB₀, add_sub_cancel_right, ← ptKer_eq]
    exact h3
  have fin := CommutingOps.pow_mem_ker_of_rep (T3pt_isAlt3 T (p none)) hmax h hh' B₀ A' hB₀rep
    ((ptRep_iff T _ _ h A').1 hA') (Sp.lamPt hp L hL h) _ _ hd0
  rw [← ptKer_eq] at fin
  exact fin

/-- every element of the pointwise kernel has a representing operator (the operator `B₀` of `valV_mem_ptJoint`) -/
theorem Spec.exists_ptRep (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f)
    (L : (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) →ₗ[Kbar m₁ m₂ m₃] Kbar m₁ m₂ m₃)
    (hL : ∀ a, L (fun b => if a = b then 1 else 0) ∈ specAlg f)
    {r₀ : ℕ} (hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hkm : ∀ j a, hk j a ∈ specAlg f)
    (hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) T)
    (A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hA : ∀ j i l, A j i l ∈ specAlg f)
    (hArep : ∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (hk j) (Matrix.toLin' (A j)))
    (hspan : ptKer T (p none) (fun a => p (some a)) ≤
      Submodule.span ℂ (Set.range fun j => Sp.valV hp (hk j) (hkm j)))
    {h : Idx m₁ m₂ m₃ → ℂ} (hh : h ∈ ptKer T (p none) (fun a => p (some a))) :
    ∃ B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ), PtRep T (p none) (fun a => p (some a)) h B := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan hh)
  let C : Fin r₀ → Kbar m₁ m₂ m₃ := fun j => algebraMap ℂ _ (c j)
  have hCm : ∀ j, C j ∈ specAlg f := fun j => Subalgebra.algebraMap_mem _ _
  let hcv : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃ := fun a => ∑ j, C j * hk j a
  have hcvm : ∀ a, hcv a ∈ specAlg f := fun a => Subalgebra.sum_mem _ fun j _ => mul_mem (hCm j) (hkm j a)
  have hcv_eq : hcv = ∑ j, C j • hk j := by funext a; simp [hcv, Finset.sum_apply]
  have hcvK : hcv ∈ kerF (Kbar m₁ m₂ m₃) T := by
    rw [hcv_eq]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hkK j)
  have hval : Sp.valV hp hcv hcvm = h := by
    rw [← hc]; funext a
    refine (Sp.val_sum hp Finset.univ (fun j => C j * hk j a) (fun j => mul_mem (hCm j) (hkm j a))).trans ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (Sp.val_mul hp _ _ (hCm j) (hkm j a)).trans ?_
    rw [show Sp.val hp (C j) (hCm j) = c j from Sp.val_algebraMap hp (c j)]; rfl
  let Ac : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) := fun i l => ∑ j, C j * A j i l
  have hAc_eq : Ac = ∑ j, C j • A j := by ext i l; simp [Ac, Matrix.sum_apply]
  have hrep : RepresentsF (Kbar m₁ m₂ m₃) T hcv (Matrix.toLin' Ac) := by
    intro z q
    rw [← T3_eq_tauF, ← T3_eq_tauF, hAc_eq, hcv_eq]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T3_eq_tauF, T3_eq_tauF, hArep j z q]
  let lamc : Kbar m₁ m₂ m₃ := L hcv
  have hlamm : lamc ∈ specAlg f := lin_mem hL hcvm
  have hvlam : Sp.val hp lamc hlamm = Sp.lamPt hp L hL h := by
    rw [← hval]; exact Sp.val_lin hp hL hcvm
  let M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) :=
    fun i l => Ac i l - lamc * (if i = l then 1 else 0)
  have hMm : ∀ i l, M i l ∈ specAlg f := fun i l =>
    sub_mem (Subalgebra.sum_mem _ fun j _ => mul_mem (hCm j) (hA j i l))
      (mul_mem hlamm (by split_ifs; exacts [one_mem _, zero_mem _]))
  have hMlin : (Matrix.toLin' Ac - lamc • LinearMap.id :
      Module.End (Kbar m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)) = Matrix.toLin' M := by
    have : M = Ac - lamc • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) := by
      ext i l; simp [M, Matrix.one_apply]
    rw [this, map_sub, map_smul, Matrix.toLin'_one]
  obtain ⟨B₀, hB₀⟩ : ∃ B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ),
      B = Matrix.toLin' (Sp.valM hp M hMm) + Sp.lamPt hp L hL h • LinearMap.id := ⟨_, rfl⟩
  have key : (T3pt T (p none) (fun a => p (some a))).comp B₀ = T3pt T (p none) h := by
    refine (Pi.basisFun ℂ _).ext fun j => (Pi.basisFun ℂ _).ext fun c' => ?_
    rw [LinearMap.comp_apply, Pi.basisFun_apply, Pi.basisFun_apply]
    have E : tauF (Kbar m₁ m₂ m₃) T (xF (Kbar m₁ m₂ m₃) T) (M *ᵥ Pi.single j 1) (Pi.single c' 1) =
        tauF (Kbar m₁ m₂ m₃) T hcv (Pi.single j 1) (Pi.single c' 1) -
          lamc * tauF (Kbar m₁ m₂ m₃) T (xF (Kbar m₁ m₂ m₃) T) (Pi.single j 1) (Pi.single c' 1) := by
      have r := hrep (Pi.single j 1) (Pi.single c' 1)
      have e1 : Matrix.toLin' Ac (Pi.single j 1) = M *ᵥ Pi.single j 1 + lamc • Pi.single j 1 := by
        have : Matrix.toLin' M (Pi.single j 1) = M *ᵥ Pi.single j 1 := rfl
        rw [← this, ← hMlin]; simp
      rw [e1, ← T3_eq_tauF, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, T3_eq_tauF,
        T3_eq_tauF, smul_eq_mul] at r
      rw [← r]; ring
    have hs : ∀ (i : Idx m₁ m₂ m₃) (a : Idx m₁ m₂ m₃),
        (Pi.single i (1 : Kbar m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) a ∈ specAlg f := fun i => single_mem i
    have hMs : ∀ a, (M *ᵥ Pi.single j 1) a ∈ specAlg f := mulVec_mem hMm (hs j)
    have hx : ∀ a, xF (Kbar m₁ m₂ m₃) T a ∈ specAlg f := xF_mem (T := T)
    have V := Sp.val_congr hp E (tauF_mem hzi hx hMs (hs c'))
      (sub_mem (tauF_mem hzi hcvm (hs j) (hs c')) (mul_mem hlamm (tauF_mem hzi hx (hs j) (hs c'))))
    rw [Sp.val_tauF hp hzi hx hMs (hs c'), Sp.val_sub hp _ _ (tauF_mem hzi hcvm (hs j) (hs c'))
      (mul_mem hlamm (tauF_mem hzi hx (hs j) (hs c'))), Sp.val_mul hp _ _ hlamm (tauF_mem hzi hx (hs j) (hs c')),
      Sp.val_tauF hp hzi hcvm (hs j) (hs c'), Sp.val_tauF hp hzi hx (hs j) (hs c'), Sp.valV_xF, Sp.valV_single, Sp.valV_single, hval, hvlam] at V
    have W : Sp.valV hp (M *ᵥ Pi.single j 1) hMs = Matrix.toLin' (Sp.valM hp M hMm) (Pi.single j 1) := by
      have := Sp.valW_mulVec hp hMm (hs j)
      rw [show Sp.valW hp (Pi.single j 1) (hs j) = Pi.single j 1 from Sp.valV_single hp j] at this
      exact this
    rw [W] at V
    rw [hB₀, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, T3pt_eq_tauPt, T3pt_eq_tauPt,
      T3pt_eq_tauPt, V, smul_eq_mul]
    ring
  have hB₀rep : ∀ u, T3pt T (p none) (fun a => p (some a)) (B₀ u) = T3pt T (p none) h u :=
    fun u => congrArg (fun g => g u) key
  exact ⟨B₀, (ptRep_iff T _ _ h B₀).2 hB₀rep⟩

set_option maxHeartbeats 1600000 in
/-- **the pointwise facts behind (J⁺)**, with distinctness also on the pairs `PtIdx` (for the corrected
`PtJointData`), with the explicit functionals `Sp.lamPt hq (ED.lam t) (hlam t)`:
rank maximality at the point, `dim Kpt (b t) = rt t`, `dim ptKer = r₀`, distinctness on the kernel, `Kpt (b t)` is
the pointwise joint space, and the dimension count -/
theorem ptJoint_facts_of_spec_P {ED : EigenData T} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f)
    (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f)
    (hlam : ∀ t a, ED.lam t (fun b => if a = b then 1 else 0) ∈ specAlg f)
    (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hb : ∀ t j a, b t j a ∈ specAlg f) (hbK : ∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t))
    (hbsp : ∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t)))
    (hbm : ∀ t, ∃ e : Fin (rt t) → Idx m₁ m₂ m₃, (Matrix.of fun i j => b t i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => b t i (e j)).det⁻¹ ∈ specAlg f)
    {r₀ : ℕ} (hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hkm : ∀ j a, hk j a ∈ specAlg f)
    (hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) T)
    (hksp : kerF (Kbar m₁ m₂ m₃) T ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range hk))
    (hkmin : ∃ e : Fin r₀ → Idx m₁ m₂ m₃, (Matrix.of fun i j => hk i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => hk i (e j)).det⁻¹ ∈ specAlg f)
    (A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hA : ∀ j i l, A j i l ∈ specAlg f)
    (hArep : ∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (hk j) (Matrix.toLin' (A j)))
    (hω : ∃ e₁ e₂ : Fin (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank → Idx m₁ m₂ m₃,
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det ≠ 0 ∧
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det⁻¹ ∈ specAlg f)
    (hdist : ∀ s s', s ≠ s' → ∃ j, ED.lam s (hk j) ≠ ED.lam s' (hk j) ∧
      (ED.lam s (hk j) - ED.lam s' (hk j))⁻¹ ∈ specAlg f)
    (htop : ⨆ s, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s) = ⊤) :
    ∀ q (hq : q ∈ Sp.V),
    (∀ y, finrank ℂ (LinearMap.range (T3pt T (q none) y)) ≤
      finrank ℂ (LinearMap.range (T3pt T (q none) fun a => q (some a)))) ∧
    (∀ t, finrank ℂ (Sp.Kpt (b t) (hb t) hq) = rt t) ∧
    finrank ℂ (ptKer T (q none) fun a => q (some a)) = r₀ ∧
    (∀ t t', (∀ h ∈ ptKer T (q none) (fun a => q (some a)),
      Sp.lamPt hq (ED.lam t) (hlam t) h = Sp.lamPt hq (ED.lam t') (hlam t') h) → t = t') ∧
    (∀ t t', (∀ i : PtIdx T (q none) (fun a => q (some a)),
      Sp.lamPt hq (ED.lam t) (hlam t) i.1.1 = Sp.lamPt hq (ED.lam t') (hlam t') i.1.1) → t = t') ∧
    (∀ t, Sp.Kpt (b t) (hb t) hq =
      ptJoint T (q none) (fun a => q (some a)) (Sp.lamPt hq (ED.lam t) (hlam t))) ∧
    ∑ t, rt t + r₀ = Fintype.card (Idx m₁ m₂ m₃) + ED.n * r₀ := by
  classical
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T) := ⟨_, rfl⟩
  rw [← hωdef] at hω
  have hkli : LinearIndependent (Kbar m₁ m₂ m₃) hk := by
    obtain ⟨e, h1, _⟩ := hkmin; exact li_of_minor hk e h1
  have hkspan : Submodule.span (Kbar m₁ m₂ m₃) (Set.range hk) = kerF (Kbar m₁ m₂ m₃) T :=
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hkK j)) hksp
  have hr₀ : finrank (Kbar m₁ m₂ m₃) (kerF (Kbar m₁ m₂ m₃) T) = r₀ := by
    rw [← hkspan, finrank_span_eq_card hkli, Fintype.card_fin]
  have hrt : ∀ t, finrank (Kbar m₁ m₂ m₃) (jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t)) = rt t := fun t => by
    obtain ⟨e, h1, _⟩ := hbm t
    have hsp : Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t)) = jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) :=
      le_antisymm (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hbK t j)) (hbsp t)
    rw [← hsp, finrank_span_eq_card (li_of_minor (b t) e h1), Fintype.card_fin]
  have hρ : r₀ + ω.rank = Fintype.card (Idx m₁ m₂ m₃) := by
    rw [← hr₀, hωdef]; exact finrank_ker_add_rank _
  have hgen : Fintype.card (Idx m₁ m₂ m₃) + ED.n * r₀ ≤ ∑ t, rt t + r₀ := by
    have := CommutingOps.sum_finrank_ge_of_iSup (kerF (Kbar m₁ m₂ m₃) T)
      (fun s => jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s)) (fun s => ker_le_joint ED s) htop
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin, hr₀] at this
    simp only [hrt] at this
    exact this
  have hωm : ∀ i j, ω i j ∈ specAlg f := by rw [hωdef]; exact contract_mem hzi (xF_mem (T := T))
  intro q hq
  have hz : q none ≠ 0 := by
    have := Sp.val_ne_zero_of_inv hq _ (gco_mem f none) (gco_ne_zero none) hzi
    rwa [Sp.val_gco] at this
  have hKt : ∀ t, finrank ℂ (Sp.Kpt (b t) (hb t) hq) = rt t := fun t => by
    obtain ⟨e, h1, h2⟩ := hbm t
    rw [Spec.Kpt, finrank_span_eq_card (Sp.li_val hq (b t) (hb t) e h1 h2), Fintype.card_fin]
  have hωq : Sp.valM hq ω hωm = contract (T.tauZ (q none)) (fun a => q (some a)) := by
    subst hωdef
    rw [Sp.valM_contract hq hzi (xF_mem (T := T)), Sp.valV_xF]
  have hrank : ω.rank ≤ (contract (T.tauZ (q none)) fun a => q (some a)).rank := by
    obtain ⟨e₁, e₂, h1, h2⟩ := hω
    rw [← hωq]
    refine (le_rank_iff_minor _ _).2 ⟨e₁, e₂, ?_⟩
    have hs : ∀ i j, (ω.submatrix e₁ e₂) i j ∈ specAlg f := fun i j => hωm _ _
    have := Sp.val_ne_zero_of_inv hq _ (Spec.det_mem _ hs) h1 h2
    rw [Sp.val_det hq _ hs] at this
    exact this
  have hrank' : (contract (T.tauZ (q none)) fun a => q (some a)).rank ≤ ω.rank := by
    rw [← hωq]; exact Sp.rank_val_le hq ω hωm
  have hker : finrank ℂ (ptKer T (q none) fun a => q (some a)) = r₀ := by
    have h1 : finrank ℂ (ptKer T (q none) fun a => q (some a)) +
        (contract (T.tauZ (q none)) fun a => q (some a)).rank = Fintype.card (Idx m₁ m₂ m₃) :=
      finrank_ker_add_rank _
    omega
  have hmax := T3pt_maximal T (q none) hz (fun a => q (some a)) (by rw [← hωdef]; exact hrank)
  have hkv : LinearIndependent ℂ fun j => Sp.valV hq (hk j) (hkm j) := by
    obtain ⟨e, h1, h2⟩ := hkmin; exact Sp.li_val hq hk hkm e h1 h2
  have hspan : ptKer T (q none) (fun a => q (some a)) ≤
      Submodule.span ℂ (Set.range fun j => Sp.valV hq (hk j) (hkm j)) := by
    have hle : Submodule.span ℂ (Set.range fun j => Sp.valV hq (hk j) (hkm j)) ≤
        ptKer T (q none) (fun a => q (some a)) :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact Sp.valV_mem_ptKer hq hzi (hkm j) (hkK j))
    exact (Submodule.eq_of_le_of_finrank_le hle
      (by rw [finrank_span_eq_card hkv, Fintype.card_fin, hker])).ge
  have hle : ∀ t, Sp.Kpt (b t) (hb t) hq ≤
      ptJoint T (q none) (fun a => q (some a)) (Sp.lamPt hq (ED.lam t) (hlam t)) := fun t =>
    Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      exact Sp.valV_mem_ptJoint hq hzi (ED.lam t) (hlam t) hk hkm hkK A hA hArep hspan hmax (hb t j) (hbK t j))
  have hdis : ∀ t t', (∀ h ∈ ptKer T (q none) (fun a => q (some a)),
      Sp.lamPt hq (ED.lam t) (hlam t) h = Sp.lamPt hq (ED.lam t') (hlam t') h) → t = t' := by
    intro t t' H
    by_contra hne
    obtain ⟨j, h1, h2⟩ := hdist t t' hne
    have e := H _ (Sp.valV_mem_ptKer hq hzi (hkm j) (hkK j))
    rw [← Sp.val_lin hq (hlam t) (hkm j), ← Sp.val_lin hq (hlam t') (hkm j)] at e
    have := Sp.val_ne_zero_of_inv hq _ (sub_mem (lin_mem (hlam t) (hkm j)) (lin_mem (hlam t') (hkm j)))
      (sub_ne_zero.2 h1) h2
    rw [Sp.val_sub hq _ _ (lin_mem (hlam t) (hkm j)) (lin_mem (hlam t') (hkm j)), e, sub_self] at this
    exact this rfl
  have hdisP : ∀ t t', (∀ i : PtIdx T (q none) (fun a => q (some a)),
      Sp.lamPt hq (ED.lam t) (hlam t) i.1.1 = Sp.lamPt hq (ED.lam t') (hlam t') i.1.1) → t = t' := by
    intro t t' H
    refine hdis t t' fun h hh => ?_
    obtain ⟨B, hB⟩ := Sp.exists_ptRep hq hzi (ED.lam t) (hlam t) hk hkm hkK A hA hArep hspan hh
    exact H ⟨(h, B), hh, hB⟩
  have hcount : ∑ t, finrank ℂ (ptJoint T (q none) (fun a => q (some a)) (Sp.lamPt hq (ED.lam t) (hlam t))) +
      r₀ ≤ Fintype.card (Idx m₁ m₂ m₃) + ED.n * r₀ := by
    have := CommutingOps.sum_finrank_absJoint_le (T3pt_isAlt3 T (q none)) hmax (Fintype.card (Idx m₁ m₂ m₃))
      (fun t => (Sp.lamPt hq (ED.lam t) (hlam t) : (Idx m₁ m₂ m₃ → ℂ) → ℂ))
      (by intro t t' H; exact hdis t t' (by rw [ptKer_eq]; exact H))
    rw [finrank_fintype_fun_eq_card, ← ptKer_eq, hker, Fintype.card_fin] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [ptJoint_eq]
  have hsum : ∑ t, finrank ℂ (ptJoint T (q none) (fun a => q (some a)) (Sp.lamPt hq (ED.lam t) (hlam t))) ≤
      ∑ t, rt t := Nat.le_of_add_le_add_right (hcount.trans hgen)
  have hge : ∀ t, rt t ≤
      finrank ℂ (ptJoint T (q none) (fun a => q (some a)) (Sp.lamPt hq (ED.lam t) (hlam t))) := fun t => by
    rw [← hKt t]; exact Submodule.finrank_mono (hle t)
  have hfin : ∀ t, finrank ℂ (ptJoint T (q none) (fun a => q (some a)) (Sp.lamPt hq (ED.lam t) (hlam t))) =
      rt t := by
    intro t
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun i _ => hge i) ⟨t, Finset.mem_univ t, lt_of_le_of_ne (hge t) (Ne.symm hne)⟩
    omega
  refine ⟨hmax, hKt, hker, hdis, hdisP, fun t => Submodule.eq_of_le_of_finrank_le (hle t) (by rw [hfin t, hKt t]), ?_⟩
  refine le_antisymm ?_ hgen
  simp only [hfin] at hcount
  exact hcount

/-- **the pointwise facts behind (J⁺)**, with the explicit functionals `Sp.lamPt hq (ED.lam t) (hlam t)`:
rank maximality at the point, `dim Kpt (b t) = rt t`, `dim ptKer = r₀`, distinctness on the kernel, `Kpt (b t)` is
the pointwise joint space, and the dimension count -/
theorem ptJoint_facts_of_spec {ED : EigenData T} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f)
    (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f)
    (hlam : ∀ t a, ED.lam t (fun b => if a = b then 1 else 0) ∈ specAlg f)
    (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hb : ∀ t j a, b t j a ∈ specAlg f) (hbK : ∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t))
    (hbsp : ∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t)))
    (hbm : ∀ t, ∃ e : Fin (rt t) → Idx m₁ m₂ m₃, (Matrix.of fun i j => b t i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => b t i (e j)).det⁻¹ ∈ specAlg f)
    {r₀ : ℕ} (hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hkm : ∀ j a, hk j a ∈ specAlg f)
    (hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) T)
    (hksp : kerF (Kbar m₁ m₂ m₃) T ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range hk))
    (hkmin : ∃ e : Fin r₀ → Idx m₁ m₂ m₃, (Matrix.of fun i j => hk i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => hk i (e j)).det⁻¹ ∈ specAlg f)
    (A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hA : ∀ j i l, A j i l ∈ specAlg f)
    (hArep : ∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (hk j) (Matrix.toLin' (A j)))
    (hω : ∃ e₁ e₂ : Fin (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank → Idx m₁ m₂ m₃,
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det ≠ 0 ∧
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det⁻¹ ∈ specAlg f)
    (hdist : ∀ s s', s ≠ s' → ∃ j, ED.lam s (hk j) ≠ ED.lam s' (hk j) ∧
      (ED.lam s (hk j) - ED.lam s' (hk j))⁻¹ ∈ specAlg f)
    (htop : ⨆ s, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s) = ⊤) :
    ∀ q (hq : q ∈ Sp.V),
    (∀ y, finrank ℂ (LinearMap.range (T3pt T (q none) y)) ≤
      finrank ℂ (LinearMap.range (T3pt T (q none) fun a => q (some a)))) ∧
    (∀ t, finrank ℂ (Sp.Kpt (b t) (hb t) hq) = rt t) ∧
    finrank ℂ (ptKer T (q none) fun a => q (some a)) = r₀ ∧
    (∀ t t', (∀ h ∈ ptKer T (q none) (fun a => q (some a)),
      Sp.lamPt hq (ED.lam t) (hlam t) h = Sp.lamPt hq (ED.lam t') (hlam t') h) → t = t') ∧
    (∀ t, Sp.Kpt (b t) (hb t) hq =
      ptJoint T (q none) (fun a => q (some a)) (Sp.lamPt hq (ED.lam t) (hlam t))) ∧
    ∑ t, rt t + r₀ = Fintype.card (Idx m₁ m₂ m₃) + ED.n * r₀ := fun q hq => by
  obtain ⟨a1, a2, a3, a4, -, a5, a6⟩ := ptJoint_facts_of_spec_P Sp hzi hlam rt b hb hbK hbsp hbm hk hkm hkK hksp hkmin A hA hArep hω hdist htop q hq
  exact ⟨a1, a2, a3, a4, a5, a6⟩

set_option maxHeartbeats 1600000 in
/-- **(J⁺) for a specialization**: the spans of the values of bases of the joint spaces are the pointwise joint
spaces of the specialized eigenforms, of constant dimension, with the dimension count -/
theorem ptJointData_of_spec {ED : EigenData T} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f)
    (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f)
    (hlam : ∀ t a, ED.lam t (fun b => if a = b then 1 else 0) ∈ specAlg f)
    (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hb : ∀ t j a, b t j a ∈ specAlg f) (hbK : ∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t))
    (hbsp : ∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t)))
    (hbm : ∀ t, ∃ e : Fin (rt t) → Idx m₁ m₂ m₃, (Matrix.of fun i j => b t i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => b t i (e j)).det⁻¹ ∈ specAlg f)
    {r₀ : ℕ} (hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hkm : ∀ j a, hk j a ∈ specAlg f)
    (hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) T)
    (hksp : kerF (Kbar m₁ m₂ m₃) T ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range hk))
    (hkmin : ∃ e : Fin r₀ → Idx m₁ m₂ m₃, (Matrix.of fun i j => hk i (e j)).det ≠ 0 ∧
      (Matrix.of fun i j => hk i (e j)).det⁻¹ ∈ specAlg f)
    (A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hA : ∀ j i l, A j i l ∈ specAlg f)
    (hArep : ∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (hk j) (Matrix.toLin' (A j)))
    (hω : ∃ e₁ e₂ : Fin (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank → Idx m₁ m₂ m₃,
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det ≠ 0 ∧
      ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det⁻¹ ∈ specAlg f)
    (hdist : ∀ s s', s ≠ s' → ∃ j, ED.lam s (hk j) ≠ ED.lam s' (hk j) ∧
      (ED.lam s (hk j) - ED.lam s' (hk j))⁻¹ ∈ specAlg f)
    (htop : ⨆ s, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s) = ⊤) :
    PtJointData T Sp.V (fun t => Sp.KptF (b t) (hb t)) := by
  have pt := ptJoint_facts_of_spec_P Sp hzi hlam rt b hb hbK hbsp hbm hk hkm hkK hksp hkmin A hA hArep hω hdist htop
  refine ⟨fun t q hq q' hq' => ?_, fun q hq => ?_⟩
  · rw [Sp.KptF_eq _ _ hq, Sp.KptF_eq _ _ hq', (pt q hq).2.1 t, (pt q' hq').2.1 t]
  · obtain ⟨-, hKt, hker, -, hdis, heq, hcnt⟩ := pt q hq
    refine ⟨fun t => Sp.lamPt hq (ED.lam t) (hlam t), hdis, fun t => ?_, ?_⟩
    · rw [Sp.KptF_eq _ _ hq]; exact heq t
    · have e : ∀ t, finrank ℂ (Sp.KptF (b t) (hb t) q) = rt t := fun t => by
        rw [Sp.KptF_eq _ _ hq]; exact hKt t
      rw [Finset.sum_congr rfl fun t _ => e t, hker, finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact hcnt

end Joint

end S45

end Circle
