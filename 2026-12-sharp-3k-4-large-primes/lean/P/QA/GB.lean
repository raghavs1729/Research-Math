import P.QA.Forms

/-!
# QA/GB — `lem:w3-gb`, `b_E ≤ b_D` at the quarter (w3-second.tex l.90–118)

* `MaxPt.rank_le_bD`: at a point `v` of maximal rank, every combination `𝖡 = Σ_α B_{p_α,q_α}` (pairs in one `E_i`
  each) has rank at most `b_D` on `H`: `dim H ≤ b_D + dim R`. Proof as in `QA.five_at`: the second forms of the
  simultaneous test at `(v, c)` agree with `𝖡` on `H × rad`, and their rank on `rad = H ⊕ L λ` is `≤ b_D`
  (`rank_simul_le`); restriction to `H` does not increase the rank.
* `bE_le_bD`: `bEs T ≤ bDs T` for every trio with `r ≤ k + 1` (in particular at the quarter, `QA.quarterUnitaryRankBound`).
-/

open Matrix Module Circle

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L]
  {T : Trio m₁ m₂ m₃} {v : Idx m₁ m₂ m₃ → L}

/-- **combinations of second forms have rank `≤ b_D` on `H`** -/
theorem MaxPt.rank_le_bD (M : MaxPt T v) {N : ℕ} {i : Fin N → Fin 3} {p q : Fin N → Idx m₁ m₂ m₃ → L}
    {Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}
    (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) :
    finrank L (HL T v) ≤ bDs T + finrank L (Rset T v p Z) := by
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  obtain ⟨lam, hlam, hu⟩ := M.exists_lifts
  obtain ⟨c, hc⟩ := exists_c M hlam hu (0 : Fin 3)
  have MF := maxFam_S M hlam hu hc
  set ξ₀ : (Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L) := (v, c + bmul T v) with hξ₀
  set p'' : Fin N → (Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L) := fun α => (p α, bmul T (p α))
  set q'' : Fin N → (Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L) := fun α => (q α, bmul T (q α))
  have hp'' : ∀ α, p'' α ∈ (EL m₁ m₂ m₃ L).prod ⊤ := fun α => ⟨(hp α).2, trivial⟩
  have hq'' : ∀ α, q'' α ∈ (EL m₁ m₂ m₃ L).prod ⊤ := fun α => ⟨(hq α).2, trivial⟩
  obtain ⟨Z'', hd''⟩ := MF.thetaData p'' q'' hp'' hq''
  have hΘ : finrank L (LinearMap.range (Theta (famS T) ⊤ ⊤ ξ₀ p'' q'')) ≤
      (N + 2) * twoR T + bDs T := by
    have hent : ∀ (ξ : (Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L)) (a b : Idx m₁ m₂ m₃),
        CJ T ξ.1 ξ.2 a b = famS T ξ (LinearMap.id (R := L) (Pi.single a 1))
          (LinearMap.id (R := L) (Pi.single b 1)) := fun ξ a b => by
      rw [LinearMap.id_apply, LinearMap.id_apply, famS_mat]; simp
    rw [← rank_ThM (famS T) ⊤ LinearMap.id (fun _ => trivial) (fun _ _ => rfl) ξ₀ p'' q''
      (CJ T v (c + bmul T v)) (fun α => CJ T (p α) (bmul T (p α)))
      (fun α => CJ T (q α) (bmul T (q α))) (hent ξ₀) (fun α => hent (p'' α)) (fun α => hent (q'' α))]
    exact rank_simul_le T v (c + bmul T v) M.mem i p (fun α => bmul T (p α)) q
      (fun α => bmul T (q α)) (fun α => ⟨(hp α).2, (hp α).1⟩) (fun α => bmul_onList (hp α).1)
      (fun α => ⟨(hq α).2, (hq α).1⟩) (fun α => bmul_onList (hq α).1)
  have h1 := hd''.finrank_range
  have h2 := finrank_HU (𝓛 := famS T) (U := ⊤) (ξ₀ := ξ₀) famS_skew
  have h3 := rank_radS M hlam hu hc
  set a := finrank L (LinearMap.range (resU (famS T) ⊤ ξ₀))
  set H2 := finrank L (HU (famS T) ⊤ ξ₀)
  set Kb := finrank L (Kbeta (famS T) ⊤ ⊤ ξ₀ p'' Z'')
  have hbound : H2 ≤ bDs T + Kb := by
    have e1 : (N + 1) * finrank L (⊤ : Submodule L (Idx m₁ m₂ m₃ → L)) = (N + 1) * a + (N + 1) * H2 := by
      rw [← h2]; ring
    have e2 : (N + 2) * twoR T ≤ (N + 2) * a := Nat.mul_le_mul_left _ (M.hr.trans h3)
    have e3 : (N + 2) * a = (N + 1) * a + a := by ring
    omega
  have hrel : ∀ h ∈ HL T v, ∀ l ∈ HU (famS T) ⊤ ξ₀,
      Bform (famS T) p'' Z'' h l = Bform (S3 T) p Z h l := by
    intro h hh l hl
    have hlK : l ∈ KL T v := radS_le_K M hlam hu hc hl
    rw [Bform_apply, Bform_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [famS_dir (hp α).2]
    have hK : Z'' α l - Z α l ∈ KL T v := by
      intro e he
      have e1 : S3 T v e (Z'' α l) = S3 T (q α) e l := by
        rw [← famS_E_left M hlam hu hc he, ← famS_dir (hq α).2]
        exact hd''.solZ α l hl e trivial
      rw [S_swap23, map_sub, e1, hd.solK M α hlK he, sub_self, neg_zero]
    have := M.HKE hh hK (hp α).2
    rw [← S_cyc, map_sub, sub_eq_zero] at this
    exact this
  have hHrad : HL T v ≤ HU (famS T) ⊤ ξ₀ := H_le_radS M hlam hu hc
  -- `H ∩ Kβ'' ≤ R`
  have hle : HL T v ⊓ Kbeta (famS T) ⊤ ⊤ ξ₀ p'' Z'' ≤ Rset T v p Z := by
    rintro x ⟨hxH, hx1, hx2⟩
    exact mem_Rset.mpr ⟨hxH, fun h hh => by rw [← hrel h hh x hx1]; exact hx2 h (hHrad hh)⟩
  have hKrad : Kbeta (famS T) ⊤ ⊤ ξ₀ p'' Z'' ≤ HU (famS T) ⊤ ξ₀ := fun x hx => hx.1
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (HL T v) (Kbeta (famS T) ⊤ ⊤ ξ₀ p'' Z'')
  have hsup : finrank L ↥(HL T v ⊔ Kbeta (famS T) ⊤ ⊤ ξ₀ p'' Z'') ≤ H2 :=
    Submodule.finrank_mono (sup_le hHrad hKrad)
  have hinf := Submodule.finrank_mono hle
  omega

/-- **`lem:w3-gb`**: `b_E ≤ b_D` -/
theorem bE_le_bD (T : Trio m₁ m₂ m₃) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2) :
    bEs T ≤ bDs T := by
  have hcz : CharZero (Kx m₁ m₂ m₃) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have M : MaxPt T (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) := maxPt_genE T h₁ h₂ h₃ hr
  have MF := maxFam_E T M
  haveI : Infinite (Kx m₁ m₂ m₃) := Infinite.of_injective (Nat.cast : ℕ → Kx m₁ m₂ m₃) Nat.cast_injective
  have hDir : ∀ (p q : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) (c : Kx m₁ m₂ m₃),
      (p, q) ∈ pairsIn (zeroSum : Submodule (Kx m₁ m₂ m₃) _) →
      (c • p, q) ∈ pairsIn (zeroSum : Submodule (Kx m₁ m₂ m₃) _) := by
    rintro p q c ⟨l, hp, hq⟩
    exact ⟨l, Submodule.smul_mem _ c hp, hq⟩
  have hS : ∀ (p q : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃),
      (p, q) ∈ pairsIn (zeroSum : Submodule (Kx m₁ m₂ m₃) _) →
      p ∈ EL m₁ m₂ m₃ (Kx m₁ m₂ m₃) ∧ q ∈ EL m₁ m₂ m₃ (Kx m₁ m₂ m₃) := by
    rintro p q ⟨l, hp, hq⟩; exact ⟨hp.2, hq.2⟩
  obtain ⟨N, p, q, Z, hpq, hdE, hrk⟩ := exists_bMax MF (pairsIn zeroSum) hDir hS
  have hbE : Circle.bMax (resU (S3 T) (EL m₁ m₂ m₃ (Kx m₁ m₂ m₃))) genE (pairsIn zeroSum) = bEs T := rfl
  rw [hbE] at hrk
  choose i hi using hpq
  have hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ (Kx m₁ m₂ m₃) := fun α => (hi α).1
  have hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ (Kx m₁ m₂ m₃) := fun α => (hi α).2
  obtain ⟨Z', hd'⟩ := M.exists_Z (fun α => (hp α).2) (fun α => (hq α).2)
  have h1 := finrank_BonKer MF p Z
  rw [hrk] at h1
  -- the two radicals agree
  have hR : Kbeta (S3 T) (EL m₁ m₂ m₃ (Kx m₁ m₂ m₃)) (EL m₁ m₂ m₃ (Kx m₁ m₂ m₃)) genE p Z =
      Rset T genE p Z' := by
    have hZ : ∀ α, ∀ l ∈ HL T (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃), Z α l - Z' α l ∈ HL T genE := by
      intro α l hl
      have hlE : l ∈ KW (S3 T) (EL m₁ m₂ m₃ (Kx m₁ m₂ m₃)) (EL m₁ m₂ m₃ (Kx m₁ m₂ m₃)) genE := by
        rw [KW_E_eq]; exact hl
      have hlK : l ∈ KL T (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) := HL_le_KL hl
      refine mem_HL.mpr ⟨Submodule.sub_mem _ (hdE.memZ α l hlE) (hd'.memK α l hlK), fun e he => ?_⟩
      have a1 := hdE.solZ α l hlE e he
      have a2 := hd'.solK M α hlK he
      rw [S_swap23, map_sub, a1, a2, sub_self, neg_zero]
    have hB : ∀ h ∈ HL T (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃), ∀ l ∈ HL T genE,
        Bform (S3 T) p Z h l = Bform (S3 T) p Z' h l := by
      intro h hh l hl
      rw [Bform_apply, Bform_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [← map_sub]
      exact M.killE (hp α).2 hh (hZ α l hl)
    ext l
    rw [mem_Rset]
    constructor
    · rintro ⟨hl, h⟩
      have hl' : l ∈ HL T (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) := by rw [← KW_E_eq]; exact hl
      exact ⟨hl', fun h' hh => by rw [← hB h' hh l hl']; exact h h' (by rw [HU_eq]; exact hh)⟩
    · rintro ⟨hl, h⟩
      refine ⟨by rw [KW_E_eq]; exact hl, fun h' hh => ?_⟩
      rw [HU_eq] at hh
      rw [hB h' hh l hl]; exact h h' hh
  have h2 := M.rank_le_bD hd' hp hq
  rw [← hR, ← HU_eq] at h2
  omega

end QA
