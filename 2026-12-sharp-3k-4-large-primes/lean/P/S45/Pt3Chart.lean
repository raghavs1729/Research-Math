import P.S45.Pt3Pt
import P.S45.Pt2Cover

/-!
# S45/Pt3Chart — the pointwise joint space of the distinguished eigenform at a chart point

* `ptKer_scl`: `ptKer T (e^t) (e^{tb} a) = e^{tb} ker L_t(a)`.
* `ptJoint_eq_K_aux`, `ChartOpen.ptJoint_eq_K`: at a chart point `x = e^{tb}(y + w)` with `PtFacts`,
  `ker L_t(y + w) = H₀ ⊕ ℂw` and maximal rank, the pointwise joint space of a functional `μ` with
  `μ(e^{tb}(h₀ + c w)) = c` is `e^{tb} K_y`.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- `τ_{e^t}(e^{tb}a, h, c) = τ(t)(a, e^{-tb}h, e^{-tb}c)` -/
theorem tauPt_scl_left (T : Trio m₁ m₂ m₃) (t : ℂ) (a h c : Idx m₁ m₂ m₃ → ℂ) :
    tauPt T (Complex.exp t) (scl T t a) h c = tri (T.tauExp t) a (scl T (-t) h) (scl T (-t) c) := by
  rw [← S3.tau3_eq_tri, tau3_scl, scl_scl_neg, scl_scl_neg]

theorem mem_ptKer_scl (T : Trio m₁ m₂ m₃) (t : ℂ) (a h : Idx m₁ m₂ m₃ → ℂ) :
    h ∈ ptKer T (Complex.exp t) (scl T t a) ↔ scl T (-t) h ∈ LinearMap.ker (T.Lt t a).mulVecLin := by
  rw [ptKer_eq, LinearMap.mem_ker, S3.mem_ker_iff]
  constructor
  · intro H
    refine LinearMap.ext fun q => ?_
    have h1 := tauPt_scl_left T t a h (scl T t q)
    rw [scl_neg_scl, ← T3pt_eq_tauPt, H] at h1
    rw [← h1]; rfl
  · intro H
    refine LinearMap.ext fun c => ?_
    rw [T3pt_eq_tauPt, tauPt_scl_left, H]; rfl

/-- `ptKer T (e^t) (e^{tb} a) = e^{tb} ker L_t(a)` -/
theorem ptKer_scl (T : Trio m₁ m₂ m₃) (t : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) :
    ptKer T (Complex.exp t) (scl T t a) = (LinearMap.ker (T.Lt t a).mulVecLin).map (scl T t) := by
  ext h
  rw [mem_ptKer_scl, Submodule.mem_map]
  constructor
  · intro H; exact ⟨_, H, scl_scl_neg T t h⟩
  · rintro ⟨k, hk, rfl⟩; rwa [scl_neg_scl]

/-- powers of the conjugated operator -/
theorem conj_pow_apply (T : Trio m₁ m₂ m₃) (t : ℂ) (A : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) :
    ∀ (n : ℕ) (κ : Idx m₁ m₂ m₃ → ℂ),
      (((scl T (-t)) ∘ₗ A ∘ₗ (scl T t) : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) ^ n) κ =
        scl T (-t) ((A ^ n) (scl T t κ))
  | 0, κ => by simp [scl_neg_scl]
  | n + 1, κ => by
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, conj_pow_apply T t A n]
    simp only [LinearMap.comp_apply, scl_scl_neg]

theorem ptJoint_eq_K_aux {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v w : Idx m₁ m₂ m₃ → ℂ}
    {ρ : ℂ} (F : PtFacts G T t v ρ) (hw : w ∈ G.Kker T t v)
    (hker : ∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w)
    (hmax : ∀ y, Module.finrank ℂ (LinearMap.range (T3pt T (Complex.exp t) y)) ≤
      Module.finrank ℂ (LinearMap.range (T3pt T (Complex.exp t) (scl T t (G.y t v + w)))))
    (μ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)
    (hμ : ∀ h₀ ∈ G.H0 T t v, ∀ c : ℂ, μ (scl T t (h₀ + c • w)) = c) :
    ptJoint T (Complex.exp t) (scl T t (G.y t v + w)) μ =
      (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin).map (scl T t) := by
  have hAlt := T3pt_isAlt3 T (Complex.exp t)
  ext d
  rw [mem_ptJoint, Submodule.mem_map]
  constructor
  · intro H
    have hh : scl T t (G.y t v) ∈ ptKer T (Complex.exp t) (scl T t (G.y t v + w)) := by
      rw [mem_ptKer_scl, scl_neg_scl]
      have := F.ker_ge hw F.yH 0
      rwa [zero_smul, add_zero] at this
    have hμ0 : μ (scl T t (G.y t v)) = 0 := by
      have := hμ _ F.yH 0
      rwa [zero_smul, add_zero] at this
    have hh2 : scl T t (G.y t v) ∈ LinearMap.ker (T3pt T (Complex.exp t) (scl T t (G.y t v + w))) := by
      rw [← ptKer_eq]; exact hh
    obtain ⟨A, hA⟩ := CommutingOps.exists_rep (T := T3pt T (Complex.exp t)) hAlt hmax _ hh2
    have hA' : PtRep T (Complex.exp t) (scl T t (G.y t v + w)) (scl T t (G.y t v)) A := (ptRep_iff _ _ _ _ _).2 hA
    have h1 := H _ hh A hA'
    rw [hμ0, zero_smul, sub_zero, mem_ptKer_scl] at h1
    have hB : ∀ z q, tri (T.tauExp t) (G.y t v + w) (((scl T (-t)) ∘ₗ A ∘ₗ (scl T t) :
        Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) z) q = tri (T.tauExp t) (G.y t v) z q := by
      intro z q
      rw [← S3.tau3_eq_tri, ← S3.tau3_eq_tri, tau3_scl, tau3_scl]
      simp only [LinearMap.comp_apply, scl_scl_neg]
      exact hA' _ _
    have h2 : scl T (-t) d ∈ G.Kker T t v := by
      refine F.mem_K_of_pow hw hB (Fintype.card (Idx m₁ m₂ m₃)) _ ?_
      rw [conj_pow_apply, scl_scl_neg]
      obtain ⟨h₀, h₀H, c, e⟩ := (hker _).1 h1
      rw [e]
      show T.Lt t (G.y t v) *ᵥ (h₀ + c • w) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, show T.Lt t (G.y t v) *ᵥ h₀ = 0 from h₀H.1,
        show T.Lt t (G.y t v) *ᵥ w = 0 from hw, smul_zero, add_zero]
    exact ⟨_, h2, scl_scl_neg T t d⟩
  · rintro ⟨k, hk, rfl⟩ h hh A hA
    have hk' : k ∈ G.Kker T t v := hk
    have hh1 := hh
    rw [mem_ptKer_scl] at hh1
    obtain ⟨h₀, h₀H, β, e⟩ := (hker _).1 hh1
    have hh' : h = scl T t (h₀ + β • w) := by rw [← e, scl_scl_neg]
    subst hh'
    rw [hμ h₀ h₀H β]
    have hstep : (A - β • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) (scl T t k) ∈
        ptKer T (Complex.exp t) (scl T t (G.y t v + w)) := by
      rw [mem_ptKer_scl, S3.mem_ker_iff]
      refine LinearMap.ext fun q => ?_
      have h1 : tri (T.tauExp t) (G.y t v + w) (scl T (-t) (A (scl T t k))) q =
          β * tri (T.tauExp t) (G.y t v + w) k q := by
        rw [← F.eigen_K h₀H hk' β q, ← S3.tau3_eq_tri, ← S3.tau3_eq_tri, tau3_scl, tau3_scl, scl_scl_neg]
        exact hA _ _
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
        scl_neg_scl, h1, smul_eq_mul, sub_self, LinearMap.zero_apply]
    rcases Nat.eq_zero_or_pos (Fintype.card (Idx m₁ m₂ m₃)) with h0 | hpos
    · have : IsEmpty (Idx m₁ m₂ m₃) := Fintype.card_eq_zero_iff.1 h0
      rw [Subsingleton.elim (((A - β • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) ^
        Fintype.card (Idx m₁ m₂ m₃)) (scl T t k)) 0]
      exact Submodule.zero_mem _
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm, pow_succ, mul_apply_eq_comp]
      obtain ⟨Cc, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3pt T (Complex.exp t) (scl T t (G.y t v + w))))
      rw [ptKer_eq] at hh hstep ⊢
      exact (CommutingOps.quotient_pow hAlt hmax hC ⟨_, hh⟩ A ((ptRep_iff _ _ _ _ _).1 hA) β m).1 _ hstep

/-- at a chart point the pointwise joint space of a functional that reads off the `w`-coefficient on the kernel
is the rescaled `K_y` -/
theorem ChartOpen.ptJoint_eq_K {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    {e : Fin 3 → Idx m₁ m₂ m₃} {ED : EigenData T} {Δ : Set (Fin ED.n)}
    {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ) {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ C.U)
    {ρ : ℂ} (F : PtFacts G T (C.tt p) (C.vv p) ρ)
    (hmax : ∀ y, Module.finrank ℂ (LinearMap.range (T3pt T (p none) y)) ≤
      Module.finrank ℂ (LinearMap.range (T3pt T (p none) fun a => p (some a))))
    (μ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)
    (hμ : ∀ h₀ ∈ G.H0 T (C.tt p) (C.vv p), ∀ c : ℂ, μ (scl T (C.tt p) (h₀ + c • C.ww p)) = c) :
    ptJoint T (p none) (fun a => p (some a)) μ =
      (LinearMap.ker (T.Lt (C.tt p) (G.y (C.tt p) (C.vv p))).mulVecLin).map (scl T (C.tt p)) := by
  have hz := C.hz p hp
  have hx := C.hx p hp
  rw [hz, hx] at hmax ⊢
  exact ptJoint_eq_K_aux F (C.hwK p hp) (C.hker p hp) hmax μ hμ

end S45

end Circle
