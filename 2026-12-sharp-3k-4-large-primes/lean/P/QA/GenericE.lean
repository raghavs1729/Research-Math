import P.QA.BCore
import P.QA.NVGen

/-!
# QA/GenericE — the generic point of `E` and generic directions (input 1 of `QA.QuarterPInput`, genericity)

For `ι : Idx ⊕ Par N → σ` injective, put `x = (genPt ∘ ι ∘ inl)` over `ℂ(σ)`, `v = π x` (`π = pwL`, projection
along the widths) and directions `p_α = π (onL (il α) y_α)`, `q_α = π (onL (il α) y'_α)` with generic `y, y'`.
If `il` is good for `b_E` (`QA.GoodE`), then `v` is a point of maximal rank (`generic_maxPt`) and, for every
sign pattern `e` and every `Z` solving the `Θ` data, `dim H = b_E + dim R(e)` (`generic_rank_sgn`).

Method: the ranks are minors of polynomial matrices (`ME`, `ThM`), nonzero at the point of `GoodE`, hence
nonzero as polynomials, hence nonzero at the generic point after any change of signs (`signPoly`).
-/

open Matrix Circle Module

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

section rankME

variable {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L]

/-- the rank of `ME` is the rank of `ι_{πx} S` on `E` -/
theorem rank_ME (x : Idx m₁ m₂ m₃ → L) :
    (ME T x).rank = restrictRank (contract (T.Sexp (F := L)) (πE x)) zeroSum := by
  have hsurj : Function.Surjective ((πE (L := L) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)).codRestrict
      (EL m₁ m₂ m₃ L) πE_mem) := fun y => ⟨y, Subtype.ext (πE_of_mem y.2)⟩
  refine (rank_of_surj (resU (S3 T) (EL m₁ m₂ m₃ L) (πE x)) _ _ hsurj hsurj (ME T x) fun i j => ?_).trans
    (finrank_range_res _ (πE x) _)
  rw [ME_entry]; rfl

end rankME

variable {N : ℕ} {σ : Type} (ι : Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → σ)

/-- the generic values -/
def gc : Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → GenField σ ℂ := fun t => genPt (ι t)

theorem aeval_gc_ne_zero (hι : Function.Injective ι) {f : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃) ℂ}
    (hf : f ≠ 0) : MvPolynomial.aeval (gc ι) f ≠ 0 := by
  have e : (MvPolynomial.aeval (gc ι) : _ →ₐ[ℂ] GenField σ ℂ) =
      (IsScalarTower.toAlgHom ℂ (MvPolynomial σ ℂ) (GenField σ ℂ)).comp (MvPolynomial.rename ι) := by
    refine MvPolynomial.algHom_ext fun t => ?_
    simp [gc, genPt]
  rw [e, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ne_eq,
    (injective_iff_map_eq_zero' _).mp (IsFractionRing.injective (MvPolynomial σ ℂ) (GenField σ ℂ))]
  exact fun h => hf (MvPolynomial.rename_injective ι hι (h.trans (map_zero _).symm))

/-- the width projection over a `ℂ`-algebra -/
def pwR (R : Type*) [CommRing R] [Algebra ℂ R] : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R := (pwM T).map (algebraMap ℂ R)

theorem pwR_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    (y : Idx m₁ m₂ m₃ → R) : (fun u => f ((pwR T R *ᵥ y) u)) = pwR T S *ᵥ fun u => f (y u) := by
  funext u
  simp only [pwR, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, AlgHom.commutes]

variable (il : Fin N → Fin 3)

/-- the polynomial matrix of `Θ` at `π x`, directions `π (onL y)` -/
def MGp : Matrix (TI (Idx m₁ m₂ m₃) N) (TI (Idx m₁ m₂ m₃) N) (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃) ℂ) :=
  ThM (ME T (pwR T _ *ᵥ fun u => MvPolynomial.X (Sum.inl u)))
    (fun α => ME T (pwR T _ *ᵥ onL (il α) fun u => MvPolynomial.X (Sum.inr (α, true, u))))
    fun α => ME T (pwR T _ *ᵥ onL (il α) fun u => MvPolynomial.X (Sum.inr (α, false, u)))

/-- the polynomial matrix of `ι_{πx} S` on `E` -/
def M0p : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃) ℂ) :=
  ME T (pwR T _ *ᵥ fun u => MvPolynomial.X (Sum.inl u))

theorem M0p_map {R : Type*} [CommRing R] [Algebra ℂ R] (a : Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → R) :
    (M0p T (N := N)).map (MvPolynomial.aeval a) = ME T (pwR T R *ᵥ fun u => a (Sum.inl u)) := by
  rw [M0p, ME_map, pwR_map]; simp

theorem MGp_map {R : Type*} [CommRing R] [Algebra ℂ R] (a : Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → R) :
    (MGp T il).map (MvPolynomial.aeval a) =
      ThM (ME T (pwR T R *ᵥ fun u => a (Sum.inl u)))
        (fun α => ME T (pwR T R *ᵥ onL (il α) fun u => a (Sum.inr (α, true, u))))
        fun α => ME T (pwR T R *ᵥ onL (il α) fun u => a (Sum.inr (α, false, u))) := by
  change (MGp T il).map (MvPolynomial.aeval a : _ →ₐ[ℂ] R).toRingHom = _
  rw [MGp, ThM_map]
  have h : ∀ y : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃) ℂ,
      (ME T (pwR T _ *ᵥ y)).map (MvPolynomial.aeval a : _ →ₐ[ℂ] R).toRingHom =
        ME T (pwR T R *ᵥ fun u => MvPolynomial.aeval a (y u)) := fun y => by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ME_map, pwR_map]
  simp only [h]
  have h2 : ∀ (j : Fin 3) (g : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃) ℂ),
      (fun u => MvPolynomial.aeval a (onL j g u)) = onL j fun u => MvPolynomial.aeval a (g u) :=
    fun j g => onL_map (MvPolynomial.aeval a : _ →ₐ[ℂ] R).toRingHom j g
  simp only [h2, MvPolynomial.aeval_X]

section point

variable {L : Type} [Field L] [Algebra ℂ L]

theorem pwR_eq : pwR T L = pwL T L := rfl

/-- the minors at the point of `GoodE` -/
theorem goodE_minors (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2) (hg : GoodE T il) :
    ∃ (a₀ : Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → Kx m₁ m₂ m₃)
      (r c : Fin ((N + 2) * twoK T + bEs T) → TI (Idx m₁ m₂ m₃) N) (r' c' : Fin (twoK T) → Idx m₁ m₂ m₃),
      MvPolynomial.aeval a₀ ((MGp T il).submatrix r c).det ≠ 0 ∧
      MvPolynomial.aeval a₀ ((M0p T (N := N)).submatrix r' c').det ≠ 0 := by
  obtain ⟨p₀, q₀, Z₀, hp₀, hq₀, hd₀, hr₀⟩ := hg
  set a₀ : Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → Kx m₁ m₂ m₃ :=
    Sum.elim genE fun t => if t.2.1 then p₀ t.1 t.2.2 else q₀ t.1 t.2.2 with ha₀
  have M := maxPt_genE T h₁ h₂ h₃ hr
  have hb : pwR T (Kx m₁ m₂ m₃) *ᵥ (fun u => a₀ (Sum.inl u)) = genE := pwL_of_mem M.mem
  have e1 : ∀ α, pwR T (Kx m₁ m₂ m₃) *ᵥ onL (il α) (fun u => a₀ (Sum.inr (α, true, u))) = p₀ α := fun α => by
    have : onL (il α) (fun u => a₀ (Sum.inr (α, true, u))) = p₀ α := by
      simpa [ha₀] using onL_eq_self (hp₀ α).1
    rw [this]; exact pwL_of_mem (hp₀ α).2
  have e2 : ∀ α, pwR T (Kx m₁ m₂ m₃) *ᵥ onL (il α) (fun u => a₀ (Sum.inr (α, false, u))) = q₀ α := fun α => by
    have : onL (il α) (fun u => a₀ (Sum.inr (α, false, u))) = q₀ α := by
      simpa [ha₀] using onL_eq_self (hq₀ α).1
    rw [this]; exact pwL_of_mem (hq₀ α).2
  have hm := MGp_map T il a₀
  rw [hb] at hm
  simp only [e1, e2] at hm
  have hrk : (N + 2) * twoK T + bEs T ≤ ((MGp T il).map (MvPolynomial.aeval a₀)).rank := by
    rw [hm, rank_ThME, πE_of_mem M.mem, show (fun α => πE (p₀ α)) = p₀ from funext fun α => πE_of_mem (hp₀ α).2,
      show (fun α => πE (q₀ α)) = q₀ from funext fun α => πE_of_mem (hq₀ α).2,
      rank_Theta_max (maxFam_E T M) hd₀, finrank_resU_E T M]
    exact Nat.add_le_add_left hr₀ _
  obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero _ _ hrk
  have hm0 := M0p_map T (N := N) a₀
  rw [hb] at hm0
  have hrk0 : twoK T ≤ ((M0p T (N := N)).map (MvPolynomial.aeval a₀)).rank := by
    rw [hm0, rank_ME, πE_of_mem M.mem, M.max]
  obtain ⟨r', c', hrc'⟩ := Fuchs.exists_det_submatrix_ne_zero _ _ hrk0
  refine ⟨a₀, r, c, r', c', ?_, ?_⟩
  · rw [AlgHom.map_det]; exact hrc
  · rw [AlgHom.map_det]; exact hrc'

end point

section generic

variable {T}

/-- the generic base point `π x` -/
def vg : Idx m₁ m₂ m₃ → GenField σ ℂ := pwL T (GenField σ ℂ) *ᵥ fun u => gc ι (Sum.inl u)

/-- the generic directions `π (onL y)` -/
def dg (b : Bool) (α : Fin N) : Idx m₁ m₂ m₃ → GenField σ ℂ :=
  pwL T (GenField σ ℂ) *ᵥ onL (il α) fun u => gc ι (Sum.inr (α, b, u))

variable (T)

theorem generic_ranks (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2) (hg : GoodE T il)
    (hι : Function.Injective ι) :
    twoK T ≤ (ME T (vg (T := T) ι)).rank ∧ ∀ e : Fin N → Fin 2, (N + 2) * twoK T + bEs T ≤
      (ThM (ME T (vg (T := T) ι)) (fun α => ME T ((sgn e α : GenField σ ℂ) • dg (T := T) ι il true α))
        fun α => ME T (dg (T := T) ι il false α)).rank := by
  obtain ⟨a₀, r, c, r', c', hmm, hm0⟩ := goodE_minors T il h₁ h₂ h₃ hr hg
  set mm := ((MGp T il).submatrix r c).det
  set m0 := ((M0p T (N := N)).submatrix r' c').det
  have hm0' : m0 ≠ 0 := fun h => hm0 (by rw [h, map_zero])
  have hF := aeval_gc_ne_zero ι hι (mul_ne_zero hm0' (prod_signPoly_ne_zero mm a₀ hmm))
  rw [map_mul, map_prod] at hF
  constructor
  · have h1 := Fuchs.le_rank_of_det_submatrix_ne_zero ((M0p T (N := N)).map (MvPolynomial.aeval (gc ι))) r' c'
      (by rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]; exact left_ne_zero_of_mul hF)
    rwa [M0p_map] at h1
  · intro e
    have he : MvPolynomial.aeval (signPt e (gc ι)) mm ≠ 0 := by
      rw [← aeval_signPoly]
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hF) e (Finset.mem_univ e)
    have h1 := Fuchs.le_rank_of_det_submatrix_ne_zero ((MGp T il).map (MvPolynomial.aeval (signPt e (gc ι)))) r c
      (by rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]; exact he)
    rw [MGp_map] at h1
    have e1 : ∀ α, pwR T (GenField σ ℂ) *ᵥ onL (il α) (fun u => signPt e (gc ι) (Sum.inr (α, true, u))) =
        (sgn e α : GenField σ ℂ) • dg (T := T) ι il true α := fun α => by
      have : (fun u => signPt e (gc ι) (Sum.inr (α, true, u))) =
          (sgn e α : GenField σ ℂ) • fun u => gc ι (Sum.inr (α, true, u)) := by
        funext u; simp [signPt]
      rw [this, dg, ← mulVec_smul, pwR_eq]
      congr 1
      funext u; simp only [onL, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
    exact h1.trans_eq (by simp only [e1]; rfl)

/-- **the generic point of `E` has maximal rank** -/
theorem generic_maxPt (hT : MassPos T) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2)
    (hg : GoodE T il) (hι : Function.Injective ι) : MaxPt T (vg (T := T) ι) := by
  have hmem : vg (T := T) ι ∈ EL m₁ m₂ m₃ (GenField σ ℂ) := pwL_mem hT _
  refine ⟨h₁, h₂, h₃, hr, hmem, le_antisymm (restrictRank_le_twoK_gen h₁ h₂ h₃ hr hmem) ?_⟩
  have h := (generic_ranks T ι il h₁ h₂ h₃ hr hg hι).1
  rwa [rank_ME, πE_of_mem hmem] at h

/-- **every sign pattern of the generic directions has rank `b_E`** -/
theorem generic_rank_sgn (hT : MassPos T) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2)
    (hg : GoodE T il) (hι : Function.Injective ι)
    (Z : Fin N → (Idx m₁ m₂ m₃ → GenField σ ℂ) →ₗ[GenField σ ℂ] (Idx m₁ m₂ m₃ → GenField σ ℂ))
    (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ (GenField σ ℂ)) ⊤ (vg (T := T) ι) (dg (T := T) ι il true)
      (dg (T := T) ι il false) Z) (e : Fin N → Fin 2) :
    finrank (GenField σ ℂ) (HL T (vg (T := T) ι)) = bEs T +
      finrank (GenField σ ℂ) (Rset T (vg (T := T) ι) (fun α => (sgn e α : GenField σ ℂ) • dg (T := T) ι il true α) Z) := by
  have M := generic_maxPt T ι il hT h₁ h₂ h₃ hr hg hι
  set pe : Fin N → Idx m₁ m₂ m₃ → (GenField σ ℂ) := fun α => (sgn e α : (GenField σ ℂ)) • dg (T := T) ι il true α
  have hdir : ∀ b α, dg (T := T) ι il b α ∈ onList (il α) ⊓ EL m₁ m₂ m₃ (GenField σ ℂ) := fun b α =>
    ⟨pwL_onList hT (onL_mem _ _), pwL_mem hT _⟩
  have hpe : ∀ α, pe α ∈ onList (il α) ⊓ EL m₁ m₂ m₃ (GenField σ ℂ) := fun α => Submodule.smul_mem _ _ (hdir true α)
  have hde : ThetaData (S3 T) (EL m₁ m₂ m₃ (GenField σ ℂ)) ⊤ (vg (T := T) ι) pe (dg (T := T) ι il false) Z :=
    ⟨hd.hUW, hd.skew, fun α h hh h' hh' => by
      simp only [pe]
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hd.killp α h hh h' hh', smul_zero],
      hd.memZ, hd.solZ⟩
  refine le_antisymm (M.rank_le_bE hde il hpe (hdir false)) ?_
  have hdE := hde.mono (le_refl (EL m₁ m₂ m₃ (GenField σ ℂ))) le_top
  have h1 := hdE.finrank_range
  have h3 := finrank_HU (𝓛 := S3 T) (U := EL m₁ m₂ m₃ (GenField σ ℂ)) (ξ₀ := vg (T := T) ι) (fun ξ a b => S_swap23 ξ a b)
  rw [finrank_resU_E T M, HU_eq] at h3
  rw [HU_eq] at h1
  change _ + finrank (GenField σ ℂ) (Rset T (vg (T := T) ι) pe Z) + _ = _ at h1
  have h2 := (generic_ranks T ι il h₁ h₂ h₃ hr hg hι).2 e
  rw [rank_ThME, πE_of_mem M.mem, show (fun α => πE (pe α)) = pe from funext fun α => πE_of_mem (hpe α).2,
    show (fun α => πE (dg (T := T) ι il false α)) = dg (T := T) ι il false from
      funext fun α => πE_of_mem (hdir false α).2] at h2
  have h4 : (N + 1) * finrank (GenField σ ℂ) (EL m₁ m₂ m₃ (GenField σ ℂ)) =
      (N + 1) * twoK T + (N + 1) * finrank (GenField σ ℂ) (HL T (vg (T := T) ι)) := by rw [← h3]; ring
  have h5 : (N + 2) * twoK T = (N + 1) * twoK T + twoK T := by ring
  omega

end generic

end QA
