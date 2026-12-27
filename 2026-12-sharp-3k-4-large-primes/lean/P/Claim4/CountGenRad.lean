import P.Claim4.CountDimH
import P.Claim4.GFormKer

/-!
# `count`, step (c): at the generic point, `gMat w = 0 ⇒ blkK w ∈ E` when `g = rank gMat > b_E`

`Trio.gen_rad`: at `(genE4, genPt)`, for directions in `E_{lj j} × D_{lj j}` whose combination of second forms has rank
`g > b_E`, every `w` in the kernel of `gMat` gives `blkK w ∈ E` (`gMat_rad`: `blkK w` is in the radical of the
combination; `rad_mem_zeroSum` with `hdim_gen`).
-/

open Module Matrix Claim4 CommutingOps

noncomputable section

namespace Circle.Trio

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

local notation "KE'" => KE m₁ m₂ m₃

theorem gen_rad (hc1 : twoR T = twoK T + 2) (hsc : T.ScalarTest) (hleaf : T.LeafFacts)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hbg : T.bEGen < T.gGen) {N : ℕ} (lj : Fin N → Fin 3)
    (r₀ c₀ : Fin (T.Mg).rank → Idx m₁ m₂ m₃) (hδ : ((T.Mg).submatrix r₀ c₀).det ≠ 0)
    (σ : Fin N → KE') (v w : Fin N → Fin 2 → Idx m₁ m₂ m₃ → KE')
    (hvE : ∀ j k, v j k ∈ (zeroSum : Submodule KE' _)) (hvL : ∀ j k, v j k ∈ onList (lj j))
    (hwL : ∀ j k, w j k ∈ onList (lj j))
    (hrk : (gMat T.Mg r₀ c₀ σ (fun j => T.Bg (v j 0) (w j 0)) (fun j => T.Bg (v j 1) (w j 1))).rank = T.gGen)
    (u : Idx m₁ m₂ m₃ → KE')
    (hu : gMat T.Mg r₀ c₀ σ (fun j => T.Bg (v j 0) (w j 0)) (fun j => T.Bg (v j 1) (w j 1)) *ᵥ u = 0) :
    blkK T.Mg r₀ c₀ *ᵥ u ∈ (zeroSum : Submodule KE' _) := by
  classical
  set Lm : ESp KE' m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE') → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) KE' :=
    fun ξ => contract T.Sexp (ξ.1 : Idx m₁ m₂ m₃ → KE') + contract Jform ξ.2
  have hLm : ∀ ξ, T.simFamily ξ = Matrix.toLinearMap₂' KE' (Lm ξ) := fun ξ => by rw [map_add]; rfl
  have hL : ∀ ξ (u : Idx m₁ m₂ m₃ → KE'), T.simFamily ξ u u = 0 := fun ξ u => T.simFamily_alt ξ u
  set ξ₀ : ESp KE' m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE') := (xE, genPt)
  have hM₀ : Lm ξ₀ = T.Mg := rfl
  have hδ' : ((Lm ξ₀).submatrix r₀ c₀).det ≠ 0 := by rw [hM₀]; exact hδ
  have hrk' : (Lm ξ₀).rank = Fintype.card (Fin (T.Mg).rank) := by rw [hM₀, Fintype.card_fin]
  have halt' : (Lm ξ₀)ᵀ = -Lm ξ₀ := by rw [hM₀]; exact T.Mg_alt
  have hmax := T.isMax_simFamily
  set p : Fin N → ESp KE' m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE') := fun a => (⟨v a 0, hvE a 0⟩, w a 0)
  set q : Fin N → ESp KE' m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → KE') := fun a => (⟨v a 1, hvE a 1⟩, w a 1)
  choose β hβ using fun a => exists_isSecond hL hmax (p a) (q a)
  have hkill : ∀ ξ (h l : Idx m₁ m₂ m₃ → KE'), T.simFamily ξ₀ h = 0 → T.simFamily ξ₀ l = 0 →
      T.simFamily ξ h l = 0 := fun ξ h l hh hl => family_kills hL hmax ξ hh hl
  have hG : gMat (Lm ξ₀) r₀ c₀ σ (fun a => Lm (p a)) (fun a => Lm (q a)) =
      gMat T.Mg r₀ c₀ σ (fun j => T.Bg (v j 0) (w j 0)) (fun j => T.Bg (v j 1) (w j 1)) := rfl
  have hrange := rank_gMat (T.simFamily (F := KE')) Lm hLm r₀ c₀ hδ' hrk' halt' hkill p q σ β hβ
  rw [hG, hrk] at hrange
  have hspan : (∑ a, σ a • β a) ∈ secondSpan T.simFamily ξ₀ (pairsG (F := KE') (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(p a, q a), ⟨lj a, hvL a 0, hwL a 0, hvL a 1, hwL a 1⟩, hβ a⟩)
  have hKu : T.simFamily ξ₀ (blkK (Lm ξ₀) r₀ c₀ *ᵥ u) = 0 := by
    rw [mem_ker_iff (T.simFamily (F := KE')) Lm hLm halt', Matrix.mulVec_mulVec, mul_blkK hδ' hrk',
      Matrix.zero_mulVec]
  have hrad := gMat_rad (T.simFamily (F := KE')) Lm hLm r₀ c₀ hδ' hrk' halt' hkill p q σ β hβ u (by rw [hG]; exact hu)
    hKu
  have hdim := T.hdim_gen hc1 hsc hleaf h₁ h₂ h₃
  exact T.rad_mem_zeroSum xE genPt T.isMax_famE hmax hleaf hdim _ hspan
    (by rw [← hrange]; exact hbg) ⟨_, hKu⟩ hrad

end Circle.Trio
