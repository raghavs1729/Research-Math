import P.S45.Pt3Joint
import P.S45.ChartOneVal

/-!
# S45/ChartOnePtJ — the pointwise joint spaces for ONE branch homomorphism

`ptJoint_facts_of_hom`: the conclusion of `ptJoint_facts_of_spec` (`Pt3Joint`) at the point of a
single `ℂ`-algebra map `φ : specAlg f → ℂ` (no specialization on an open set is used there: only values).
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- the value of a functional with coefficients in the subalgebra, under `φ` -/
def lamPtH {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (φ : specAlg f →ₐ[ℂ] ℂ)
    (L : (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) →ₗ[Kbar m₁ m₂ m₃] Kbar m₁ m₂ m₃)
    (hL : ∀ a, L (fun b => if a = b then 1 else 0) ∈ specAlg f) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ where
  toFun d := ∑ a, d a * φ ⟨L (fun b => if a = b then 1 else 0), hL a⟩
  map_add' d d' := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c d := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]


section PVJ

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ}
  (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o)

theorem pv_sub (r s : Kbar m₁ m₂ m₃) (hr : r ∈ specAlg f) (hs : s ∈ specAlg f) :
    pv φ (r - s) (sub_mem hr hs) = pv φ r hr - pv φ s hs := by
  rw [pv, pv, pv, ← map_sub]; rfl

theorem pv_ne_zero_of_inv (r : Kbar m₁ m₂ m₃) (hr : r ∈ specAlg f) (hr0 : r ≠ 0) (hri : r⁻¹ ∈ specAlg f) :
    pv φ r hr ≠ 0 := by
  intro h0
  have := pv_mul φ r r⁻¹ hr hri
  rw [pv_congr φ (mul_inv_cancel₀ hr0) _ (one_mem _), pv_one, h0, zero_mul] at this
  exact one_ne_zero this

/-- values of a vector indexed by any type -/
def pvW {n : Type*} (v : n → Kbar m₁ m₂ m₃) (hv : ∀ a, v a ∈ specAlg f) : n → ℂ := fun a => pv φ (v a) (hv a)

/-- values of a matrix -/
def pvM {m n : Type*} (M : Matrix m n (Kbar m₁ m₂ m₃)) (hM : ∀ i j, M i j ∈ specAlg f) : Matrix m n ℂ :=
  fun i j => pv φ (M i j) (hM i j)

theorem pv_det {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m (Kbar m₁ m₂ m₃))
    (hM : ∀ i j, M i j ∈ specAlg f) : pv φ M.det (Spec.det_mem M hM) = (pvM φ M hM).det := by
  set M' : Matrix m m (specAlg f) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : ((M'.det : specAlg f) : Kbar m₁ m₂ m₃) = M.det := by
    have := RingHom.map_det (specAlg f).val.toRingHom M'
    exact this.trans (congrArg Matrix.det (Matrix.ext fun i j => rfl))
  have h2 : φ.toRingHom M'.det = (φ.toRingHom.mapMatrix M').det := RingHom.map_det _ _
  rw [pv]
  have : (⟨M.det, Spec.det_mem M hM⟩ : specAlg f) = M'.det := Subtype.ext h1.symm
  rw [this]
  exact h2

theorem rank_pv_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n (Kbar m₁ m₂ m₃)) (hM : ∀ i j, M i j ∈ specAlg f) : (pvM φ M hM).rank ≤ M.rank := by
  obtain ⟨e₁, e₂, hdet⟩ := (le_rank_iff_minor (pvM φ M hM) _).1 le_rfl
  refine (le_rank_iff_minor M _).2 ⟨e₁, e₂, ?_⟩
  have hsub : ∀ i j, (M.submatrix e₁ e₂) i j ∈ specAlg f := fun i j => hM _ _
  intro h0
  apply hdet
  have := pv_det φ _ hsub
  rw [pv_congr φ h0 _ (zero_mem _), pv_zero] at this
  exact this.symm

theorem pvV_single (c : Idx m₁ m₂ m₃) : pvV φ (Pi.single c 1) (single_mem c) = Pi.single c 1 := by
  funext a
  simp only [pvV]
  by_cases h : a = c
  · subst h; simp only [Pi.single_eq_same]; exact pv_one φ
  · rw [pv_congr φ (Pi.single_eq_of_ne h 1) _ (zero_mem _), pv_zero, Pi.single_eq_of_ne h]

theorem pvW_congr {n : Type*} {v w : n → Kbar m₁ m₂ m₃} (h : v = w) (hv : ∀ a, v a ∈ specAlg f)
    (hw : ∀ a, w a ∈ specAlg f) : pvW φ v hv = pvW φ w hw := by subst h; rfl

theorem pvW_mulVec {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n (Kbar m₁ m₂ m₃)} (hM : ∀ i j, M i j ∈ specAlg f)
    {v : n → Kbar m₁ m₂ m₃} (hv : ∀ a, v a ∈ specAlg f) :
    pvW φ (M *ᵥ v) (mulVec_mem hM hv) = pvM φ M hM *ᵥ pvW φ v hv := by
  funext a
  refine (pv_sum φ Finset.univ (fun j => M a j * v j) (fun j => mul_mem (hM a j) (hv j))).trans ?_
  exact Finset.sum_congr rfl fun j _ => pv_mul φ _ _ (hM a j) (hv j)

theorem pvW_pow {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n (Kbar m₁ m₂ m₃)}
    (hM : ∀ i j, M i j ∈ specAlg f) {v : n → Kbar m₁ m₂ m₃} (hv : ∀ a, v a ∈ specAlg f) (N : ℕ) :
    pvW φ ((Matrix.toLin' M ^ N) v) (pow_apply_mem hM hv N) =
      (Matrix.toLin' (pvM φ M hM) ^ N) (pvW φ v hv) := by
  induction N with
  | zero => exact pvW_congr φ (by simp) _ hv
  | succ N ih =>
    have e : (Matrix.toLin' M ^ (N + 1)) v = M *ᵥ ((Matrix.toLin' M ^ N) v) := by
      rw [pow_succ', mul_apply_eq_comp]; rfl
    rw [pvW_congr φ e _ (mulVec_mem hM (pow_apply_mem hM hv N)), pvW_mulVec φ hM (pow_apply_mem hM hv N), ih,
      pow_succ', mul_apply_eq_comp]
    rfl

include hφ in
theorem pvM_contract (hi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {a : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃}
    (ha : ∀ i, a i ∈ specAlg f) :
    pvM φ (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) a) (contract_mem hi ha) =
      contract (T.tauZ (p none)) (pvV φ a ha) := by
  ext v w
  refine (pv_sum φ Finset.univ (fun u => a u * T.tauZ (zF (Kbar m₁ m₂ m₃) T) u v w)
    (fun u => mul_mem (ha u) (tauZ_mem hi u v w))).trans ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pv_mul φ _ _ (ha u) (tauZ_mem hi u v w), pv_tauZ φ hφ hi]
  rfl

theorem pv_lin {L : (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) →ₗ[Kbar m₁ m₂ m₃] Kbar m₁ m₂ m₃}
    (hL : ∀ a, L (fun b => if a = b then 1 else 0) ∈ specAlg f)
    {h : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} (hh : ∀ a, h a ∈ specAlg f) :
    pv φ (L h) (lin_mem hL hh) = lamPtH φ L hL (pvV φ h hh) := by
  rw [pv_congr φ (lin_eq_sum L h) _ (Subalgebra.sum_mem _ fun a _ => mul_mem (hh a) (hL a))]
  refine (pv_sum φ Finset.univ (fun a => h a * L (fun b => if a = b then 1 else 0))
    (fun a => mul_mem (hh a) (hL a))).trans ?_
  exact Finset.sum_congr rfl fun a _ => pv_mul φ _ _ (hh a) (hL a)

theorem li_pv {r : ℕ} (v : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hv : ∀ j a, v j a ∈ specAlg f)
    (e : Fin r → Idx m₁ m₂ m₃) (hdet : (Matrix.of fun i j => v i (e j)).det ≠ 0)
    (hinv : (Matrix.of fun i j => v i (e j)).det⁻¹ ∈ specAlg f) :
    LinearIndependent ℂ fun j => pvV φ (v j) (hv j) := by
  refine li_of_minor _ e ?_
  have hN : ∀ i j, (Matrix.of fun i j => v i (e j)) i j ∈ specAlg f := fun i j => hv i (e j)
  have h1 := pv_ne_zero_of_inv φ _ (Spec.det_mem _ hN) hdet hinv
  rw [pv_det φ _ hN] at h1
  exact h1

include hφ in
theorem pvV_mem_ptKer (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {h : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃}
    (hh : ∀ a, h a ∈ specAlg f) (hk : h ∈ kerF (Kbar m₁ m₂ m₃) T) :
    pvV φ h hh ∈ ptKer T (p none) (fun a => p (some a)) := by
  have h0 : contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T) *ᵥ h = 0 := hk
  have h1 := pvW_mulVec φ (contract_mem hzi (xF_mem (T := T))) hh
  rw [pvW_congr φ h0 _ (fun _ => zero_mem _), pvM_contract φ hφ hzi (xF_mem (T := T)), pvV_xF φ hφ] at h1
  rw [ptKer, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · rfl
  · funext a; exact pv_zero φ

end PVJ

section PVJ2

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ}
  (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o)

set_option maxHeartbeats 1600000 in
include hφ in
theorem pvV_mem_ptJoint (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f)
    (L : (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) →ₗ[Kbar m₁ m₂ m₃] Kbar m₁ m₂ m₃)
    (hL : ∀ a, L (fun b => if a = b then 1 else 0) ∈ specAlg f)
    {r₀ : ℕ} (hk : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hkm : ∀ j a, hk j a ∈ specAlg f)
    (hkK : ∀ j, hk j ∈ kerF (Kbar m₁ m₂ m₃) T)
    (A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hA : ∀ j i l, A j i l ∈ specAlg f)
    (hArep : ∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (hk j) (Matrix.toLin' (A j)))
    (hspan : ptKer T (p none) (fun a => p (some a)) ≤
      Submodule.span ℂ (Set.range fun j => pvV φ (hk j) (hkm j)))
    (hmax : ∀ y, finrank ℂ (LinearMap.range (T3pt T (p none) y)) ≤
      finrank ℂ (LinearMap.range (T3pt T (p none) fun a => p (some a))))
    {d : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃} (hd : ∀ a, d a ∈ specAlg f)
    (hdJ : d ∈ jointSpace (Kbar m₁ m₂ m₃) T L) :
    pvV φ d hd ∈ ptJoint T (p none) (fun a => p (some a)) (lamPtH φ L hL) := by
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
  have hval : pvV φ hcv hcvm = h := by
    rw [← hc]; funext a
    refine (pv_sum φ Finset.univ (fun j => C j * hk j a) (fun j => mul_mem (hCm j) (hkm j a))).trans ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (pv_mul φ _ _ (hCm j) (hkm j a)).trans ?_
    rw [show pv φ (C j) (hCm j) = c j from pv_algebraMap φ (c j)]; rfl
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
  have hvlam : pv φ lamc hlamm = lamPtH φ L hL h := by
    rw [← hval]; exact pv_lin φ hL hcvm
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
  have h1 := pvV_mem_ptKer φ hφ hzi (pow_apply_mem hMm hd _) J
  have h2 := pvW_pow φ hMm hd (Fintype.card (Idx m₁ m₂ m₃))
  have h3 : (Matrix.toLin' (pvM φ M hMm) ^ Fintype.card (Idx m₁ m₂ m₃)) (pvV φ d hd) ∈
      ptKer T (p none) (fun a => p (some a)) := by
    have h2' : pvV φ _ (pow_apply_mem hMm hd (Fintype.card (Idx m₁ m₂ m₃))) =
        (Matrix.toLin' (pvM φ M hMm) ^ Fintype.card (Idx m₁ m₂ m₃)) (pvV φ d hd) := h2
    rw [← h2']; exact h1
  obtain ⟨B₀, hB₀⟩ : ∃ B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ),
      B = Matrix.toLin' (pvM φ M hMm) + lamPtH φ L hL h • LinearMap.id := ⟨_, rfl⟩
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
    have V := pv_congr φ E (tauF_mem hzi hx hMs (hs c'))
      (sub_mem (tauF_mem hzi hcvm (hs j) (hs c')) (mul_mem hlamm (tauF_mem hzi hx (hs j) (hs c'))))
    rw [pv_tauF φ hφ hzi hx hMs (hs c'), pv_sub φ _ _ (tauF_mem hzi hcvm (hs j) (hs c'))
      (mul_mem hlamm (tauF_mem hzi hx (hs j) (hs c'))), pv_mul φ _ _ hlamm (tauF_mem hzi hx (hs j) (hs c')),
      pv_tauF φ hφ hzi hcvm (hs j) (hs c'), pv_tauF φ hφ hzi hx (hs j) (hs c'), pvV_xF φ hφ, pvV_single φ, pvV_single φ, hval, hvlam] at V
    have W : pvV φ (M *ᵥ Pi.single j 1) hMs = Matrix.toLin' (pvM φ M hMm) (Pi.single j 1) := by
      have := pvW_mulVec φ hMm (hs j)
      rw [show pvW φ (Pi.single j 1) (hs j) = Pi.single j 1 from pvV_single φ j] at this
      exact this
    rw [W] at V
    rw [hB₀, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, T3pt_eq_tauPt, T3pt_eq_tauPt,
      T3pt_eq_tauPt, V, smul_eq_mul]
    ring
  have hB₀rep : ∀ u, T3pt T (p none) (fun a => p (some a)) (B₀ u) = T3pt T (p none) h u :=
    fun u => congrArg (fun g => g u) key
  have hh' : h ∈ LinearMap.ker (T3pt T (p none) fun a => p (some a)) := by rw [← ptKer_eq]; exact hh
  have hd0 : ((B₀ - lamPtH φ L hL h • LinearMap.id : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) ^
      Fintype.card (Idx m₁ m₂ m₃)) (pvV φ d hd) ∈ LinearMap.ker (T3pt T (p none) fun a => p (some a)) := by
    rw [hB₀, add_sub_cancel_right, ← ptKer_eq]
    exact h3
  have fin := CommutingOps.pow_mem_ker_of_rep (T3pt_isAlt3 T (p none)) hmax h hh' B₀ A' hB₀rep
    ((ptRep_iff T _ _ h A').1 hA') (lamPtH φ L hL h) _ _ hd0
  rw [← ptKer_eq] at fin
  exact fin

end PVJ2


set_option maxHeartbeats 1600000 in
theorem ptJoint_facts_of_hom {ED : EigenData T} {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃}
    (φ : specAlg f →ₐ[ℂ] ℂ) {q : ZX m₁ m₂ m₃ → ℂ} (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = q o)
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
    (∀ y, finrank ℂ (LinearMap.range (T3pt T (q none) y)) ≤
      finrank ℂ (LinearMap.range (T3pt T (q none) fun a => q (some a)))) ∧
    ptKer T (q none) (fun a => q (some a)) =
        Submodule.span ℂ (Set.range fun j => fun a => φ ⟨hk j a, hkm j a⟩) ∧
      ∀ t, Submodule.span ℂ (Set.range fun j => fun a => φ ⟨b t j a, hb t j a⟩) =
        ptJoint T (q none) (fun a => q (some a)) (lamPtH φ (ED.lam t) (hlam t)) := by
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
  have hz : q none ≠ 0 := by
    have := pv_ne_zero_of_inv φ _ (gco_mem f none) (gco_ne_zero none) hzi
    rwa [pv_gco φ hφ] at this
  have hKt : ∀ t, finrank ℂ (Submodule.span ℂ (Set.range fun j => pvV φ (b t j) (hb t j))) = rt t := fun t => by
    obtain ⟨e, h1, h2⟩ := hbm t
    rw [finrank_span_eq_card (li_pv φ (b t) (hb t) e h1 h2), Fintype.card_fin]
  have hωq : pvM φ ω hωm = contract (T.tauZ (q none)) (fun a => q (some a)) := by
    subst hωdef
    rw [pvM_contract φ hφ hzi (xF_mem (T := T)), pvV_xF φ hφ]
  have hrank : ω.rank ≤ (contract (T.tauZ (q none)) fun a => q (some a)).rank := by
    obtain ⟨e₁, e₂, h1, h2⟩ := hω
    rw [← hωq]
    refine (le_rank_iff_minor _ _).2 ⟨e₁, e₂, ?_⟩
    have hs : ∀ i j, (ω.submatrix e₁ e₂) i j ∈ specAlg f := fun i j => hωm _ _
    have := pv_ne_zero_of_inv φ _ (Spec.det_mem _ hs) h1 h2
    rw [pv_det φ _ hs] at this
    exact this
  have hrank' : (contract (T.tauZ (q none)) fun a => q (some a)).rank ≤ ω.rank := by
    rw [← hωq]; exact rank_pv_le φ ω hωm
  have hker : finrank ℂ (ptKer T (q none) fun a => q (some a)) = r₀ := by
    have h1 : finrank ℂ (ptKer T (q none) fun a => q (some a)) +
        (contract (T.tauZ (q none)) fun a => q (some a)).rank = Fintype.card (Idx m₁ m₂ m₃) :=
      finrank_ker_add_rank _
    omega
  have hmax := T3pt_maximal T (q none) hz (fun a => q (some a)) (by rw [← hωdef]; exact hrank)
  have hkv : LinearIndependent ℂ fun j => pvV φ (hk j) (hkm j) := by
    obtain ⟨e, h1, h2⟩ := hkmin; exact li_pv φ hk hkm e h1 h2
  have hspan : ptKer T (q none) (fun a => q (some a)) ≤
      Submodule.span ℂ (Set.range fun j => pvV φ (hk j) (hkm j)) := by
    have hle : Submodule.span ℂ (Set.range fun j => pvV φ (hk j) (hkm j)) ≤
        ptKer T (q none) (fun a => q (some a)) :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact pvV_mem_ptKer φ hφ hzi (hkm j) (hkK j))
    exact (Submodule.eq_of_le_of_finrank_le hle
      (by rw [finrank_span_eq_card hkv, Fintype.card_fin, hker])).ge
  have hle : ∀ t, Submodule.span ℂ (Set.range fun j => pvV φ (b t j) (hb t j)) ≤
      ptJoint T (q none) (fun a => q (some a)) (lamPtH φ (ED.lam t) (hlam t)) := fun t =>
    Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      exact pvV_mem_ptJoint φ hφ hzi (ED.lam t) (hlam t) hk hkm hkK A hA hArep hspan hmax (hb t j) (hbK t j))
  have hdis : ∀ t t', (∀ h ∈ ptKer T (q none) (fun a => q (some a)),
      lamPtH φ (ED.lam t) (hlam t) h = lamPtH φ (ED.lam t') (hlam t') h) → t = t' := by
    intro t t' H
    by_contra hne
    obtain ⟨j, h1, h2⟩ := hdist t t' hne
    have e := H _ (pvV_mem_ptKer φ hφ hzi (hkm j) (hkK j))
    rw [← pv_lin φ (hlam t) (hkm j), ← pv_lin φ (hlam t') (hkm j)] at e
    have := pv_ne_zero_of_inv φ _ (sub_mem (lin_mem (hlam t) (hkm j)) (lin_mem (hlam t') (hkm j)))
      (sub_ne_zero.2 h1) h2
    rw [pv_sub φ _ _ (lin_mem (hlam t) (hkm j)) (lin_mem (hlam t') (hkm j)), e, sub_self] at this
    exact this rfl
  have hcount : ∑ t, finrank ℂ (ptJoint T (q none) (fun a => q (some a)) (lamPtH φ (ED.lam t) (hlam t))) +
      r₀ ≤ Fintype.card (Idx m₁ m₂ m₃) + ED.n * r₀ := by
    have := CommutingOps.sum_finrank_absJoint_le (T3pt_isAlt3 T (q none)) hmax (Fintype.card (Idx m₁ m₂ m₃))
      (fun t => (lamPtH φ (ED.lam t) (hlam t) : (Idx m₁ m₂ m₃ → ℂ) → ℂ))
      (by intro t t' H; exact hdis t t' (by rw [ptKer_eq]; exact H))
    rw [finrank_fintype_fun_eq_card, ← ptKer_eq, hker, Fintype.card_fin] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [ptJoint_eq]
  have hsum : ∑ t, finrank ℂ (ptJoint T (q none) (fun a => q (some a)) (lamPtH φ (ED.lam t) (hlam t))) ≤
      ∑ t, rt t := Nat.le_of_add_le_add_right (hcount.trans hgen)
  have hge : ∀ t, rt t ≤
      finrank ℂ (ptJoint T (q none) (fun a => q (some a)) (lamPtH φ (ED.lam t) (hlam t))) := fun t => by
    rw [← hKt t]; exact Submodule.finrank_mono (hle t)
  have hfin : ∀ t, finrank ℂ (ptJoint T (q none) (fun a => q (some a)) (lamPtH φ (ED.lam t) (hlam t))) =
      rt t := by
    intro t
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun i _ => hge i) ⟨t, Finset.mem_univ t, lt_of_le_of_ne (hge t) (Ne.symm hne)⟩
    omega
  refine ⟨hmax, le_antisymm hspan (Submodule.span_le.2 (by
    rintro _ ⟨j, rfl⟩; exact pvV_mem_ptKer φ hφ hzi (hkm j) (hkK j))), fun t =>
    Submodule.eq_of_le_of_finrank_le (hle t) (by rw [hfin t]; exact (hKt t).ge)⟩

end S45

end Circle
