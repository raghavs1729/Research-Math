import P.QA.Bounds

/-!
# QA/Forms — Q13 (5)–(7) at a point of maximal rank (quarter/second.md l.100–158; w3-second.tex
`lem:w3-first` (i)–(iii))

Throughout: `v ∈ E` of maximal rank over `L`, pairs `(p_α, q_α)` in `E_{i(α)}`, `𝖡 = Bform (S3 T) p Z`,
`R = {r ∈ H : 𝖡(H, r) = 0}`, and the hypotheses `b_D = b_E + 1`, `dim H = b_E + dim R`.

(5) `five`: the simultaneous test `ι_v S + ι_c J` at the three points with `u(c) − g = e_i`
(`g` the vector of the skew form `S(v, ·, ·)` on `K/H ≅ L³`); its radical is `H ⊕ L λ_i` (`λ_i` a lift of
`e_i`), it has maximal rank `2k + 2`, its second forms agree with `𝖡` on `H × (H ⊕ L λ_i)`, and their rank is
`≤ b_D` (`rank_simul_le`). A value `𝖡(r, λ_i) ≠ 0` with `r ∈ R` would give rank `b_E + 2`.
-/

open Module Matrix Circle

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L]
  {T : Trio m₁ m₂ m₃} {v : Idx m₁ m₂ m₃ → L}

variable (T) in
/-- the simultaneous family `(x, c) ↦ ι_x S_neg + ι_c J` -/
def famS : ((Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L)) →ₗ[L]
    (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] L :=
  tri (T.Sneg (F := L)) ∘ₗ LinearMap.fst L _ _ + tri Jform ∘ₗ LinearMap.snd L _ _

theorem famS_apply (x c a b : Idx m₁ m₂ m₃ → L) :
    famS T (x, c) a b = tri (T.Sneg (F := L)) x a b + tri Jform c a b := rfl

variable (T) in
/-- `b · x` -/
def bmul (x : Idx m₁ m₂ m₃ → L) : Idx m₁ m₂ m₃ → L := fun u => algebraMap ℝ L (T.bvec u) * x u

theorem tri_J (c a b : Idx m₁ m₂ m₃ → L) : tri Jform c a b = uvec c ⬝ᵥ (uvec a ⨯₃ uvec b) := by
  rw [tri_apply, dot_contract_Jform]

theorem famS_eq {x : Idx m₁ m₂ m₃ → L} (hx : x ∈ EL m₁ m₂ m₃ L) (c a b : Idx m₁ m₂ m₃ → L) :
    famS T (x, c + bmul T x) a b = S3 T x a b + tri Jform c a b := by
  rw [famS_apply, tri_apply, tri_apply, tri_apply, tri_apply, ← dotProduct_add, ← add_mulVec,
    ← dotProduct_add, ← add_mulVec, T.contract_Sexp_add x c hx]
  rfl

theorem famS_dir {p : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) (a b : Idx m₁ m₂ m₃ → L) :
    famS T (p, bmul T p) a b = S3 T p a b := by
  have := famS_eq (T := T) hp 0 a b
  rw [zero_add] at this
  rw [this, tri_J, map_zero, zero_dotProduct, add_zero]

theorem famS_skew (ξ : (Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L)) (a b : Idx m₁ m₂ m₃ → L) :
    famS T ξ a b = -famS T ξ b a := by
  obtain ⟨x, c⟩ := ξ
  rw [famS_apply, famS_apply]
  have h1 := tri_swap23 (fun i j k => algebraMap ℝ L (-(T.K i j k : ℝ))) x a b
  have h2 := tri_swap23 (fun (_ : Fin m₁) (_ : Fin m₂) (_ : Fin m₃) => (1 : L)) c a b
  change tri (T.Sneg (F := L)) x a b = -tri (T.Sneg (F := L)) x b a at h1
  change tri Jform c a b = -tri Jform c b a at h2
  rw [h1, h2]; ring

theorem bmul_onList {i : Fin 3} {p : Idx m₁ m₂ m₃ → L} (hp : p ∈ onList i) : bmul T p ∈ onList i :=
  fun u hu => by simp [bmul, hp u hu]

theorem uvec_eq_listSum (x : Idx m₁ m₂ m₃ → L) (j : Fin 3) : uvec x j = listSum j x := rfl

theorem mem_E_iff_uvec {x : Idx m₁ m₂ m₃ → L} : x ∈ EL m₁ m₂ m₃ L ↔ uvec x = 0 := by
  rw [EL, zeroSum_eq_ker, LinearMap.mem_ker]

/-- the matrix of the family -/
theorem famS_mat (ξ : (Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L)) (a b : Idx m₁ m₂ m₃ → L) :
    famS T ξ a b = a ⬝ᵥ (CJ T ξ.1 ξ.2 *ᵥ b) := by
  obtain ⟨x, y⟩ := ξ
  rw [famS_apply, tri_apply, tri_apply, CJ, add_mulVec, dotProduct_add]

theorem MaxPt.finrank_H_add (M : MaxPt T v) : finrank L (HL T v) + twoK T + 3 = Fintype.card (Idx m₁ m₂ m₃) := by
  have h1 := finrank_zeroSum (F := L) M.h₁ M.h₂ M.h₃
  have h2 := M.max
  have h3 : finrank L (HL T v) ≤ finrank L (EL m₁ m₂ m₃ L) := Submodule.finrank_mono (HL_le_EL)
  change finrank L (EL m₁ m₂ m₃ L) - finrank L (HL T v) = twoK T at h2
  change finrank L (EL m₁ m₂ m₃ L) + 3 = _ at h1
  omega

section Five

variable (M : MaxPt T v)
include M

/-- lifts of the unit vectors to `K` -/
theorem MaxPt.exists_lifts : ∃ lam : Fin 3 → Idx m₁ m₂ m₃ → L,
    (∀ i, lam i ∈ KL T v) ∧ ∀ i, uvec (lam i) = Pi.single i 1 := by
  choose lam hlam hu using fun i : Fin 3 => M.exists_sum (Pi.single i 1)
  exact ⟨lam, hlam, fun i => funext fun j => hu i j⟩

variable {lam : Fin 3 → Idx m₁ m₂ m₃ → L} (hlam : ∀ i, lam i ∈ KL T v)
  (hu : ∀ i, uvec (lam i) = Pi.single i 1)
include hlam hu

theorem uvec_sum_lam (d : Idx m₁ m₂ m₃ → L) : uvec (∑ i, uvec d i • lam i) = uvec d := by
  rw [map_sum]; simp only [map_smul, hu]
  funext j; simp [Finset.sum_apply, Pi.single_apply]

theorem sub_lam_mem_E (d : Idx m₁ m₂ m₃ → L) : d - ∑ i, uvec d i • lam i ∈ EL m₁ m₂ m₃ L := by
  rw [mem_E_iff_uvec, map_sub, uvec_sum_lam M hlam hu, sub_self]

theorem sum_lam_mem_K (c : Fin 3 → L) : ∑ i, c i • lam i ∈ KL T v :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hlam i)

theorem sub_lam_mem_H {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) :
    l - ∑ i, uvec l i • lam i ∈ HL T v :=
  mem_K_and_E.mp ⟨Submodule.sub_mem _ hl (sum_lam_mem_K M hlam hu _), sub_lam_mem_E M hlam hu l⟩

/-- the vector of the skew form `S(v, ·, ·)` on `K/H` -/
def gv (v : Idx m₁ m₂ m₃ → L) (lam : Fin 3 → Idx m₁ m₂ m₃ → L) : Fin 3 → L :=
  ![S3 T v (lam 1) (lam 2), S3 T v (lam 2) (lam 0), S3 T v (lam 0) (lam 1)]

/-- `S(v, l, d) = g · (u(l) × u(d))` for `l ∈ K` -/
theorem S_K_eq {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) (d : Idx m₁ m₂ m₃ → L) :
    S3 T v l d = gv (T := T) v lam ⬝ᵥ (uvec l ⨯₃ uvec d) := by
  have hd : S3 T v l d = ∑ j, uvec d j * S3 T v l (lam j) := by
    have := hl _ (sub_lam_mem_E M hlam hu d)
    rw [map_sub, map_sum, sub_eq_zero] at this
    rw [this]; simp only [map_smul, smul_eq_mul]
  have hl' : ∀ j, S3 T v l (lam j) = ∑ i, uvec l i * S3 T v (lam i) (lam j) := by
    intro j
    have h0 := M.rad_zero (sub_lam_mem_H M hlam hu hl) (lam j)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply] at h0
    rw [h0]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hdiag : ∀ i, S3 T v (lam i) (lam i) = 0 := fun i => S_self23 v _
  have hsk : ∀ i j, S3 T v (lam j) (lam i) = -S3 T v (lam i) (lam j) := fun i j => S_swap23 v _ _
  rw [hd]
  simp only [hl', Fin.sum_univ_three, gv, cross_apply, dotProduct, hdiag, hsk 0 1, hsk 0 2,
    hsk 1 2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring


/-- the point `(v, c)` of the simultaneous family for the index `i₀` -/
theorem exists_c (i₀ : Fin 3) : ∃ c : Idx m₁ m₂ m₃ → L,
    uvec c = Pi.single i₀ 1 - gv (T := T) v lam := by
  obtain ⟨c, hc⟩ := uvec_surjective (F := L) M.h₁ M.h₂ M.h₃ (Pi.single i₀ 1 - gv (T := T) v lam)
  exact ⟨c, hc⟩

variable {i₀ : Fin 3} {c : Idx m₁ m₂ m₃ → L} (hc : uvec c = Pi.single i₀ 1 - gv (T := T) v lam)
include hc

theorem famS_K {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) (d : Idx m₁ m₂ m₃ → L) :
    famS T (v, c + bmul T v) l d = (Pi.single i₀ 1 : Fin 3 → L) ⬝ᵥ (uvec l ⨯₃ uvec d) := by
  rw [famS_eq M.mem, S_K_eq M hlam hu hl, tri_J, hc, ← add_dotProduct]
  congr 1; abel

theorem famS_E_left {a : Idx m₁ m₂ m₃ → L} (ha : a ∈ EL m₁ m₂ m₃ L) (d : Idx m₁ m₂ m₃ → L) :
    famS T (v, c + bmul T v) a d = S3 T v a d := by
  rw [famS_eq M.mem, tri_J, mem_E_iff_uvec.mp ha]; simp

/-- radical of the simultaneous family at `(v, c)` -/
abbrev radS (T : Trio m₁ m₂ m₃) (v c : Idx m₁ m₂ m₃ → L) : Submodule L (Idx m₁ m₂ m₃ → L) :=
  HU (famS T) ⊤ (v, c + bmul T v)

theorem H_le_radS : HL T v ≤ radS T v c := by
  intro h hh
  refine ⟨trivial, fun a _ => ?_⟩
  rw [famS_skew, famS_E_left M hlam hu hc (HL_le_EL hh), M.rad_zero hh, neg_zero]

theorem lam_mem_radS : lam i₀ ∈ radS T v c := by
  refine ⟨trivial, fun a _ => ?_⟩
  rw [famS_skew, famS_K M hlam hu hc (hlam i₀), hu]
  simp [cross_apply, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  fin_cases i₀ <;> simp

theorem radS_le_K : radS T v c ≤ KL T v := by
  intro l hl e he
  have := hl.2 e trivial
  rw [famS_E_left M hlam hu hc he] at this
  rw [S_swap23, this, neg_zero]

theorem radS_le : radS T v c ≤ HL T v ⊔ L ∙ lam i₀ := by
  intro l hl
  have hK := radS_le_K M hlam hu hc hl
  have hz : ∀ j, j ≠ i₀ → uvec l j = 0 := by
    intro j hj
    obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ i₀ ∧ k ≠ j := by
      fin_cases i₀ <;> fin_cases j <;> first | exact absurd rfl hj | decide
    have h0 := hl.2 (lam k) trivial
    rw [famS_skew, famS_K M hlam hu hc hK, hu, neg_eq_zero] at h0
    fin_cases i₀ <;> fin_cases j <;> fin_cases k <;>
      simp_all [cross_apply, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  have hsum : ∑ i, uvec l i • lam i = uvec l i₀ • lam i₀ := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by rw [hz j hj, zero_smul]) (by simp)]
  have h1 := sub_lam_mem_H M hlam hu hK
  rw [hsum] at h1
  have : l = (l - uvec l i₀ • lam i₀) + uvec l i₀ • lam i₀ := by abel
  rw [this]
  exact Submodule.add_mem_sup h1 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem lam_not_mem_H : lam i₀ ∉ HL T v := fun h => by
  have := congrFun (mem_E_iff_uvec.mp (HL_le_EL h)) i₀
  rw [hu] at this; simp at this

theorem finrank_H_lt : finrank L (HL T v) < finrank L (radS T v c) := by
  have h1 : HL T v < HL T v ⊔ L ∙ lam i₀ :=
    lt_of_le_of_ne le_sup_left fun h => lam_not_mem_H M hlam hu hc (h ▸
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have h2 : HL T v ⊔ L ∙ lam i₀ ≤ radS T v c :=
    sup_le (H_le_radS M hlam hu hc) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (lam_mem_radS M hlam hu hc))
  exact (Submodule.finrank_lt_finrank_of_lt h1).trans_le (Submodule.finrank_mono h2)

theorem finrank_radS_le : finrank L (radS T v c) ≤ finrank L (HL T v) + 1 :=
  (Submodule.finrank_mono (radS_le M hlam hu hc)).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add le_rfl ((finrank_span_le_card _).trans (by simp))))

/-- rank of the family at `(v, c)` -/
theorem rank_radS : twoK T + 2 ≤ finrank L (LinearMap.range (resU (famS T) ⊤ (v, c + bmul T v))) := by
  have h1 := finrank_HU (𝓛 := famS T) (U := ⊤) (ξ₀ := (v, c + bmul T v)) famS_skew
  have h2 : finrank L (HU (famS T) ⊤ (v, c + bmul T v)) ≤ finrank L (HL T v) + 1 :=
    finrank_radS_le M hlam hu hc
  have h3 := M.finrank_H_add
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- the family is maximal at `(v, c)` on `E × D` -/
theorem maxFam_S : MaxFam (famS T) ⊤ ((EL m₁ m₂ m₃ L).prod ⊤) (v, c + bmul T v) := by
  refine ⟨⟨M.mem, trivial⟩, famS_skew, fun ξ hξ => ?_⟩
  refine le_trans ?_ (rank_radS M hlam hu hc)
  rw [finrank_resU_top _ ξ (CJ T ξ.1 ξ.2) (famS_mat ξ)]
  have h := T.contract_Sexp_add ξ.1 (ξ.2 - bmul T ξ.1) hξ.1
  have e : ξ.2 - bmul T ξ.1 + (fun u => algebraMap ℝ L (T.bvec u) * ξ.1 u) = ξ.2 := by
    funext u; simp [bmul]
  rw [e] at h
  rw [CJ, ← h]
  exact (localTest_le_twoR_gen_proof T ξ.1 _ hξ.1).trans M.hr

variable {N : ℕ} {i : Fin N → Fin 3} {p q : Fin N → Idx m₁ m₂ m₃ → L}
  {Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}

/-- (5) for the lift `λ_{i₀}` -/
theorem five_at (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (hb : bDs T = bEs T + 1) (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z))
    {r : Idx m₁ m₂ m₃ → L} (hr : r ∈ Rset T v p Z) : Bform (S3 T) p Z (lam i₀) r = 0 := by
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have MF := maxFam_S M hlam hu hc
  set ξ₀ : (Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L) := (v, c + bmul T v) with hξ₀
  set p'' : Fin N → (Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L) := fun α => (p α, bmul T (p α))
  set q'' : Fin N → (Idx m₁ m₂ m₃ → L) × (Idx m₁ m₂ m₃ → L) := fun α => (q α, bmul T (q α))
  have hp'' : ∀ α, p'' α ∈ (EL m₁ m₂ m₃ L).prod ⊤ := fun α => ⟨(hp α).2, trivial⟩
  have hq'' : ∀ α, q'' α ∈ (EL m₁ m₂ m₃ L).prod ⊤ := fun α => ⟨(hq α).2, trivial⟩
  obtain ⟨Z'', hd''⟩ := MF.thetaData p'' q'' hp'' hq''
  have hp' : ∀ α, p α ∈ EL m₁ m₂ m₃ L := fun α => (hp α).2
  have hq' : ∀ α, q α ∈ EL m₁ m₂ m₃ L := fun α => (hq α).2
  -- the rank of `Θ''`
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
  -- `𝖡''` agrees with `𝖡` on `H × rad`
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
  have hsymm'' : ∀ h ∈ HU (famS T) ⊤ ξ₀, ∀ l ∈ HU (famS T) ⊤ ξ₀,
      Bform (famS T) p'' Z'' h l = Bform (famS T) p'' Z'' l h := fun h hh l hl =>
    MF.symm_Bform hd'' hp'' hq'' hh hl
  have hHrad : HL T v ≤ HU (famS T) ⊤ ξ₀ := H_le_radS M hlam hu hc
  have hlamrad : lam i₀ ∈ HU (famS T) ⊤ ξ₀ := lam_mem_radS M hlam hu hc
  obtain ⟨hrH, hrR⟩ := mem_Rset.mp hr
  by_contra hne
  have hne'' : Bform (famS T) p'' Z'' r (lam i₀) ≠ 0 := by
    rw [hrel r hrH _ hlamrad, M.Bform_symm hd hp' hq' hrH (hlam i₀)]; exact hne
  -- `Kβ'' < R`
  have hle : Kbeta (famS T) ⊤ ⊤ ξ₀ p'' Z'' ≤ Rset T v p Z := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨h₁, hh₁, y, hy, rfl⟩ := Submodule.mem_sup.mp (radS_le M hlam hu hc hx1)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have e0 := hx2 r (hHrad hrH)
    rw [map_add, map_smul, hrel r hrH h₁ (hHrad hh₁), M.Bform_symm hd hp' hq' hrH (HL_le_KL hh₁),
      hrR h₁ hh₁, zero_add, smul_eq_mul] at e0
    have ht : t = 0 := (mul_eq_zero.mp e0).resolve_right hne''
    rw [ht, zero_smul, add_zero] at hx1 hx2 ⊢
    refine mem_Rset.mpr ⟨hh₁, fun h hh => ?_⟩
    rw [← hrel h hh h₁ (hHrad hh₁)]
    exact hx2 h (hHrad hh)
  have hlt : Kbeta (famS T) ⊤ ⊤ ξ₀ p'' Z'' < Rset T v p Z := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hr'' : r ∈ Kbeta (famS T) ⊤ ⊤ ξ₀ p'' Z'' := heq ▸ hr
    apply hne''
    rw [hsymm'' r (hHrad hrH) _ hlamrad]
    exact hr''.2 _ hlamrad
  have h4 := Submodule.finrank_lt_finrank_of_lt hlt
  have h5 := finrank_H_lt M hlam hu hc
  change finrank L (HL T v) < H2 at h5
  omega

end Five

/-- **(5)** `𝖡(K, R) = 0` -/
theorem MaxPt.five (M : MaxPt T v) {N : ℕ} {i : Fin N → Fin 3} {p q : Fin N → Idx m₁ m₂ m₃ → L}
    {Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}
    (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (hb : bDs T = bEs T + 1) (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z))
    {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) {r : Idx m₁ m₂ m₃ → L} (hr : r ∈ Rset T v p Z) :
    Bform (S3 T) p Z l r = 0 := by
  obtain ⟨lam, hlam, hu⟩ := M.exists_lifts
  have hi : ∀ i₀, Bform (S3 T) p Z (lam i₀) r = 0 := fun i₀ => by
    obtain ⟨c, hc⟩ := exists_c M hlam hu i₀
    exact five_at M hlam hu hc hd hp hq hb hrank hr
  have hH := sub_lam_mem_H M hlam hu hl
  have e : l = (l - ∑ j, uvec l j • lam j) + ∑ j, uvec l j • lam j := by abel
  rw [e, map_add, LinearMap.add_apply, (mem_Rset.mp hr).2 _ hH, zero_add, map_sum,
    LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, LinearMap.smul_apply, hi j, smul_zero]

end QA

-- ===== (6) =====
/-!
# QA/Forms2 — Q13 (6) at a point of maximal rank (quarter/second.md l.113–130; w3-second.tex
`lem:w3-first` (ii))

(6a) `six`: for `l₀ ∈ K` with `𝖡(l₀, H) = 0` and any pair `(p₀, q₀)` in one `E_i`, `𝓛_{p₀}(l₀, Z₀ r) = 0` for
`r ∈ R`: the combination `𝖡 + s B_{p₀q₀}` has rank `b_E` on `H` for all but finitely many `s`, (5) applies to
it, so the form `𝖡_s` on `(H ⊕ L l₀) × H` has rank `≤ b_E` for all `s` (`rank_line`), and `core_pair` gives the
first-order term. (6b) `exists_l0`: such `l₀` exist with any sums.
-/

open Module Matrix Circle

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

section Cons

variable {F : Type*} [Field F] {X D : Type*} [AddCommGroup X] [Module F X] [AddCommGroup D] [Module F D]
  [FiniteDimensional F D] {𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F} {U W : Submodule F D} {ξ : X} {N : ℕ}

theorem Bform_cons (p₀ : X) (p : Fin N → X) (Z₀ : D →ₗ[F] D) (Z : Fin N → D →ₗ[F] D) :
    Bform 𝓛 (Fin.cons p₀ p) (Fin.cons Z₀ Z : Fin (N + 1) → D →ₗ[F] D) =
      (𝓛 p₀).compl₂ Z₀ + Bform 𝓛 p Z := by
  refine LinearMap.ext fun h => LinearMap.ext fun l => ?_
  rw [Bform_apply, Fin.sum_univ_succ, LinearMap.add_apply, LinearMap.add_apply, Bform_apply]
  simp

theorem ThetaData.cons {p q : Fin N → X} {Z : Fin N → D →ₗ[F] D} (hd : ThetaData 𝓛 U W ξ p q Z)
    {p₀ q₀ : X} {Z₀ : D →ₗ[F] D}
    (k₀ : ∀ h ∈ HU 𝓛 U ξ, ∀ h' ∈ HU 𝓛 U ξ, 𝓛 p₀ h h' = 0)
    (m₀ : ∀ l ∈ KW 𝓛 U W ξ, Z₀ l ∈ U) (s₀ : ∀ l ∈ KW 𝓛 U W ξ, ∀ a ∈ U, 𝓛 ξ a (Z₀ l) = 𝓛 q₀ a l) :
    ThetaData 𝓛 U W ξ (Fin.cons p₀ p) (Fin.cons q₀ q) (Fin.cons Z₀ Z : Fin (N + 1) → D →ₗ[F] D) := by
  refine ⟨hd.hUW, hd.skew, fun α => ?_, fun α => ?_, fun α => ?_⟩ <;>
    refine Fin.cases ?_ (fun β => ?_) α
  · simpa using k₀
  · simpa using hd.killp β
  · simpa using m₀
  · simpa using hd.memZ β
  · simpa using s₀
  · simpa using hd.solZ β

end Cons

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L]
  {T : Trio m₁ m₂ m₃} {v : Idx m₁ m₂ m₃ → L} {N : ℕ}

/-- `𝖡` on `H × H` -/
def FH (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → L) {N : ℕ} (p : Fin N → Idx m₁ m₂ m₃ → L)
    (Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)) : HL T v →ₗ[L] HL T v →ₗ[L] L :=
  (Bform (S3 T) p Z).compl₁₂ (HL T v).subtype (HL T v).subtype

/-- `𝖡` on `(H ⊕ L l₀) × H` -/
def GH (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → L) (l₀ : Idx m₁ m₂ m₃ → L) {N : ℕ}
    (p : Fin N → Idx m₁ m₂ m₃ → L) (Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)) :
    ↥(HL T v ⊔ L ∙ l₀) →ₗ[L] HL T v →ₗ[L] L :=
  (Bform (S3 T) p Z).compl₁₂ (HL T v ⊔ L ∙ l₀).subtype (HL T v).subtype

/-- rank of a form through its right kernel, mapped into the ambient space -/
theorem finrank_range_of_ker {V : Submodule L (Idx m₁ m₂ m₃ → L)} {V' : Type*} [AddCommGroup V']
    [Module L V'] [FiniteDimensional L V'] (B : V' →ₗ[L] V →ₗ[L] L) (R : Submodule L (Idx m₁ m₂ m₃ → L))
    (hR : (LinearMap.ker B.flip).map V.subtype = R) :
    finrank L (LinearMap.range B) + finrank L R = finrank L V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.flip
  rw [finrank_range_flip] at h1
  rw [← hR, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).symm]
  exact h1

theorem finrank_FH (p : Fin N → Idx m₁ m₂ m₃ → L)
    (Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)) :
    finrank L (LinearMap.range (FH T v p Z)) + finrank L (Rset T v p Z) = finrank L (HL T v) := by
  refine finrank_range_of_ker _ _ ?_
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine mem_Rset.mpr ⟨y.2, fun h hh => ?_⟩
    exact congrArg (fun f => f ⟨h, hh⟩) (LinearMap.mem_ker.mp hy)
  · intro hy
    obtain ⟨hyH, hyR⟩ := mem_Rset.mp hy
    exact ⟨⟨y, hyH⟩, LinearMap.ext fun h => hyR h h.2, rfl⟩

theorem finrank_GH {l₀ : Idx m₁ m₂ m₃ → L} (p : Fin N → Idx m₁ m₂ m₃ → L)
    (Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L))
    (h0 : ∀ r ∈ Rset T v p Z, Bform (S3 T) p Z l₀ r = 0) :
    finrank L (LinearMap.range (GH T v l₀ p Z)) + finrank L (Rset T v p Z) = finrank L (HL T v) := by
  refine finrank_range_of_ker _ _ ?_
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine mem_Rset.mpr ⟨y.2, fun h hh => ?_⟩
    exact congrArg (fun f => f ⟨h, Submodule.mem_sup_left hh⟩) (LinearMap.mem_ker.mp hy)
  · intro hy
    obtain ⟨hyH, hyR⟩ := mem_Rset.mp hy
    refine ⟨⟨y, hyH⟩, LinearMap.ext fun x => ?_, rfl⟩
    obtain ⟨h, hh, z, hz, hx⟩ := Submodule.mem_sup.mp x.2
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    change Bform (S3 T) p Z x y = 0
    rw [← hx, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hyR h hh, h0 y hy,
      smul_zero, add_zero]

section Six

variable (M : MaxPt T v)
include M

/-- the second-form operator for one pair -/
theorem MaxPt.exists_Z₀ {p₀ q₀ : Idx m₁ m₂ m₃ → L} (hp₀ : p₀ ∈ EL m₁ m₂ m₃ L)
    (hq₀ : q₀ ∈ EL m₁ m₂ m₃ L) : ∃ Z₀ : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L),
      (∀ l ∈ KL T v, Z₀ l ∈ EL m₁ m₂ m₃ L) ∧
      ∀ l ∈ KL T v, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (Z₀ l) = S3 T q₀ a l := by
  obtain ⟨Z, hd⟩ := M.exists_Z (p := ![p₀]) (q := ![q₀]) (fun _ => by simpa using hp₀)
    (fun _ => by simpa using hq₀)
  exact ⟨Z 0, fun l hl => hd.memK 0 l hl, fun l hl a ha => by simpa using hd.solK M 0 hl ha⟩

variable {i : Fin N → Fin 3} {p q : Fin N → Idx m₁ m₂ m₃ → L}
  {Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}

/-- **(6a)** -/
theorem MaxPt.six (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (hb : bDs T = bEs T + 1) (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z))
    {l₀ : Idx m₁ m₂ m₃ → L} (hl₀ : l₀ ∈ KL T v) (h0 : ∀ h ∈ HL T v, Bform (S3 T) p Z l₀ h = 0)
    {i₀ : Fin 3} {p₀ q₀ : Idx m₁ m₂ m₃ → L} (hp₀ : p₀ ∈ onList i₀ ⊓ EL m₁ m₂ m₃ L)
    (hq₀ : q₀ ∈ onList i₀ ⊓ EL m₁ m₂ m₃ L) {Z₀ : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}
    (hZ₀ : ∀ l ∈ KL T v, Z₀ l ∈ EL m₁ m₂ m₃ L)
    (hZ₀' : ∀ l ∈ KL T v, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (Z₀ l) = S3 T q₀ a l)
    {r : Idx m₁ m₂ m₃ → L} (hr : r ∈ Rset T v p Z) : S3 T p₀ l₀ (Z₀ r) = 0 := by
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  set ps : L → Fin (N + 1) → Idx m₁ m₂ m₃ → L := fun s => Fin.cons (s • p₀) p
  set qs : Fin (N + 1) → Idx m₁ m₂ m₃ → L := Fin.cons q₀ q
  set Zs : Fin (N + 1) → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) := Fin.cons Z₀ Z
  set is : Fin (N + 1) → Fin 3 := Fin.cons i₀ i
  have hps : ∀ s α, ps s α ∈ onList (is α) ⊓ EL m₁ m₂ m₃ L := fun s α => by
    refine Fin.cases ?_ (fun β => ?_) α
    · simpa [ps, is] using Submodule.smul_mem _ s hp₀
    · simpa [ps, is] using hp β
  have hqs : ∀ α, qs α ∈ onList (is α) ⊓ EL m₁ m₂ m₃ L := fun α => by
    refine Fin.cases ?_ (fun β => ?_) α
    · simpa [qs, is] using hq₀
    · simpa [qs, is] using hq β
  have hds : ∀ s, ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v (ps s) qs Zs := fun s => by
    refine hd.cons (fun h hh h' hh' => ?_) (fun l hl => hZ₀ l (by rwa [KW_top_eq] at hl))
      (fun l hl a ha => hZ₀' l (by rwa [KW_top_eq] at hl) a ha)
    rw [HU_eq] at hh hh'
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, M.killE hp₀.2 hh hh', smul_zero]
  set B₁ := (S3 T p₀).compl₂ Z₀
  have hB : ∀ s, Bform (S3 T) (ps s) Zs = s • B₁ + Bform (S3 T) p Z := fun s => by
    rw [Bform_cons, map_smul]
    congr 1
  -- the forms on `H × H` and on `(H ⊕ L l₀) × H`
  set F₀ := FH T v p Z
  set F₁ := B₁.compl₁₂ (HL T v).subtype (HL T v).subtype
  set G₀ := GH T v l₀ p Z
  set G₁ := B₁.compl₁₂ (HL T v ⊔ L ∙ l₀).subtype (HL T v).subtype
  have hF : ∀ s, FH T v (ps s) Zs = F₀ + s • F₁ := fun s => by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [FH, LinearMap.compl₁₂_apply, hB, LinearMap.add_apply, LinearMap.smul_apply, F₀, F₁]
    ring
  have hG : ∀ s, GH T v l₀ (ps s) Zs = G₀ + s • G₁ := fun s => by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [GH, LinearMap.compl₁₂_apply, hB, LinearMap.add_apply, LinearMap.smul_apply, G₀, G₁]
    ring
  have hF0 : finrank L (LinearMap.range F₀) = bEs T := by
    have : finrank L (LinearMap.range F₀) + finrank L (Rset T v p Z) = finrank L (HL T v) :=
      finrank_FH p Z
    omega
  have hR0 : ∀ r ∈ Rset T v p Z, Bform (S3 T) p Z l₀ r = 0 := fun r hr => h0 r (mem_Rset.mp hr).1
  have hG0 : finrank L (LinearMap.range G₀) = bEs T := by
    have : finrank L (LinearMap.range G₀) + finrank L (Rset T v p Z) = finrank L (HL T v) :=
      finrank_GH p Z hR0
    omega
  -- good values of `s`
  have hfin := finite_rank_lt F₀ F₁ (bEs T) hF0.ge
  have hgood : ∀ s : L, ¬ finrank L (LinearMap.range (F₀ + s • F₁)) < bEs T →
      finrank L (LinearMap.range (F₀ + s • F₁)) ≤ bEs T ∧
        finrank L (LinearMap.range (G₀ + s • G₁)) ≤ bEs T := by
    intro s hs
    have e1 := finrank_FH (T := T) (v := v) (ps s) Zs
    rw [hF] at e1
    have e2 := M.rank_le_bE (hds s) is (hps s) hqs
    have hrk : finrank L (HL T v) = bEs T + finrank L (Rset T v (ps s) Zs) := by omega
    have h5 : ∀ r ∈ Rset T v (ps s) Zs, Bform (S3 T) (ps s) Zs l₀ r = 0 := fun r hr =>
      M.five (hds s) (hps s) hqs hb hrk hl₀ hr
    have e3 := finrank_GH (T := T) (v := v) (ps s) Zs h5
    rw [hG] at e3
    omega
  have hall : ∀ s : L, finrank L (LinearMap.range (G₀ + s • G₁)) ≤ finrank L (LinearMap.range G₀) := by
    rw [hG0]
    refine rank_line G₀ G₁ _ ?_
    refine (hfin.infinite_compl).mono fun s hs => (hgood s hs).2
  -- first-order term
  have hx : G₀ ⟨l₀, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩ = 0 :=
    LinearMap.ext fun y => h0 y y.2
  have hy : G₀.flip ⟨r, (mem_Rset.mp hr).1⟩ = 0 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨h, hh, z, hz, hxe⟩ := Submodule.mem_sup.mp x.2
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    change Bform (S3 T) p Z x r = 0
    rw [← hxe, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      (mem_Rset.mp hr).2 h hh, hR0 r hr, smul_zero, add_zero]
  have := core_pair G₀ G₁ hall hx hy
  exact this

/-- **(6b)** lifts `l₀` with `𝖡(l₀, H) = 0` and any sums -/
theorem MaxPt.exists_l0 (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (hb : bDs T = bEs T + 1) (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z))
    (σ : Fin 3 → L) : ∃ l₀ ∈ KL T v, (∀ h ∈ HL T v, Bform (S3 T) p Z l₀ h = 0) ∧
      ∀ j, listSum j l₀ = σ j := by
  obtain ⟨l, hl, hsum⟩ := M.exists_sum σ
  set φ : Module.Dual L (HL T v) := (Bform (S3 T) p Z l).comp (HL T v).subtype
  have hφ : φ ∈ LinearMap.range (FH T v p Z) := by
    have e := LinearMap.dualAnnihilator_ker_eq_range_flip (B := (FH T v p Z).flip)
    rw [LinearMap.flip_flip] at e
    rw [← e, Submodule.mem_dualAnnihilator]
    intro y hy
    have hyR : (y : Idx m₁ m₂ m₃ → L) ∈ Rset T v p Z := mem_Rset.mpr ⟨y.2, fun h hh =>
      congrArg (fun f => f ⟨h, hh⟩) (LinearMap.mem_ker.mp hy)⟩
    exact M.five hd hp hq hb hrank hl hyR
  obtain ⟨h₀, hh₀⟩ := hφ
  refine ⟨l - h₀, Submodule.sub_mem _ hl (HL_le_KL h₀.2), fun h hh => ?_, fun j => ?_⟩
  · have := congrArg (fun f => f ⟨h, hh⟩) hh₀
    simp only [FH, LinearMap.compl₁₂_apply, Submodule.subtype_apply, φ, LinearMap.comp_apply] at this
    rw [map_sub, LinearMap.sub_apply, this, sub_self]
  · have h1 : listSum j (h₀ : Idx m₁ m₂ m₃ → L) = 0 := congrFun (mem_E_iff_uvec.mp (HL_le_EL h₀.2)) j
    rw [map_sub, h1, sub_zero, hsum]

end Six

end QA

-- ===== (7) =====
/-!
# QA/Forms3 — Q13 (7) at a point of maximal rank (quarter/second.md l.130–158; w3-second.tex
`lem:w3-first` (iii))

`Σ_α S(l, A_r p_α, A_{r'} q_α) = 0` for `r, r' ∈ R`, `l ∈ K` (this is `Σ ω(A_r p_α, A_l A_{r'} q_α)`).

* `sevenH` (`l ∈ H`): the family `Θ` on `E` along `v + s l` has rank `≤ (N+2)·2k + b_E` everywhere
  (`rank_ThetaE_le`) and equality at `s = 0`; `core_pair` with a left kernel vector over `r` and a right one over
  `r'` gives `Σ S(l, Y_α r, Z_α r') = 0`.
* `sevenK` (`l₀ ∉ E` with `𝖡(l₀, H) = 0`): the same with `W = E + L l₀` along `v + s r'`; the rank bound off
  finitely many `s` comes from (5) at the points `v + s r'` (which are of maximal rank, with combinations of
  rank `b_E`, off finitely many `s`).
-/

open Module Matrix Circle

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L]
  {T : Trio m₁ m₂ m₃} {v : Idx m₁ m₂ m₃ → L} {N : ℕ}

/-- a functional on `W ≥ E` vanishing on `K ∩ W` is `S(v, a, ·)` with `a ∈ E` -/
theorem exists_a {W : Submodule L (Idx m₁ m₂ m₃ → L)} (ψ : (Idx m₁ m₂ m₃ → L) →ₗ[L] L)
    (hψ : ∀ l ∈ W, (∀ u ∈ EL m₁ m₂ m₃ L, S3 T v u l = 0) → ψ l = 0) :
    ∃ a ∈ EL m₁ m₂ m₃ L, ∀ l ∈ W, S3 T v a l = ψ l := by
  set B : W →ₗ[L] EL m₁ m₂ m₃ L →ₗ[L] L :=
    (S3 T v).flip.compl₁₂ W.subtype (EL m₁ m₂ m₃ L).subtype
  have e := LinearMap.dualAnnihilator_ker_eq_range_flip (B := B)
  have hmem : ψ.comp W.subtype ∈ (LinearMap.ker B).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro l hl
    exact hψ l l.2 fun u hu => congrArg (fun f => f ⟨u, hu⟩) (LinearMap.mem_ker.mp hl)
  rw [e] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a, a.2, fun l hl => congrArg (fun f => f ⟨l, hl⟩) ha⟩

theorem Theta_line {W : Submodule L (Idx m₁ m₂ m₃ → L)} (p q : Fin N → Idx m₁ m₂ m₃ → L)
    (ξ ξ' : Idx m₁ m₂ m₃ → L) (s : L) :
    Theta (S3 T) (EL m₁ m₂ m₃ L) W ξ p q + s • Theta (S3 T) (EL m₁ m₂ m₃ L) W ξ' 0 0 =
      Theta (S3 T) (EL m₁ m₂ m₃ L) W (ξ + s • ξ') p q := by
  have := Theta_add (S3 T) (EL m₁ m₂ m₃ L) W ξ ξ' p 0 q 0 s
  simp only [smul_zero, add_zero] at this
  exact this.symm

section Seven

variable (M : MaxPt T v)
include M

theorem MaxPt.exists_Y {p₀ : Idx m₁ m₂ m₃ → L} (hp₀ : p₀ ∈ EL m₁ m₂ m₃ L) {r : Idx m₁ m₂ m₃ → L}
    (hr : r ∈ HL T v) : ∃ y ∈ EL m₁ m₂ m₃ L, ∀ z ∈ EL m₁ m₂ m₃ L, S3 T v y z = -S3 T p₀ r z := by
  obtain ⟨y, hy, hy'⟩ := exists_rep_one (T := T) (v := v) (-(S3 T p₀ r)) (fun h hh => by
    rw [LinearMap.neg_apply, M.killE hp₀ hr hh, neg_zero])
  exact ⟨y, hy, fun z hz => by rw [hy' z hz, LinearMap.neg_apply]⟩

variable {i : Fin N → Fin 3} {p q : Fin N → Idx m₁ m₂ m₃ → L}
  {Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}

/-- the rank of `Θ` on `E` at `v` -/
theorem MaxPt.rank_ThetaE (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z)) :
    finrank L (LinearMap.range (Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) v p q)) =
      (N + 2) * twoK T + bEs T := by
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have h1 := (hd.mono (le_refl (EL m₁ m₂ m₃ L)) le_top).finrank_range
  rw [HU_eq] at h1
  change _ + finrank L (Rset T v p Z) + _ = _ at h1
  have h3 := M.max
  change finrank L (EL m₁ m₂ m₃ L) - finrank L (HL T v) = twoK T at h3
  have h4 : finrank L (HL T v) ≤ finrank L (EL m₁ m₂ m₃ L) := Submodule.finrank_mono HL_le_EL
  have e1 : finrank L (EL m₁ m₂ m₃ L) = twoK T + finrank L (HL T v) := by omega
  rw [e1] at h1
  have e2 : (N + 1) * (twoK T + finrank L (HL T v)) =
      (N + 1) * twoK T + (N + 1) * finrank L (HL T v) := by ring
  have e3 : (N + 2) * twoK T = (N + 1) * twoK T + twoK T := by ring
  omega

/-- the left kernel vector over `r` -/
theorem MaxPt.left_vec {W : Submodule L (Idx m₁ m₂ m₃ → L)}
    (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z) (_hW : EL m₁ m₂ m₃ L ≤ W)
    (hp : ∀ α, p α ∈ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ EL m₁ m₂ m₃ L)
    {r : Idx m₁ m₂ m₃ → L} (hr : r ∈ Rset T v p Z)
    (hWK : ∀ l ∈ W, l ∈ KL T v → Bform (S3 T) p Z l r = 0)
    {Y : Fin N → Idx m₁ m₂ m₃ → L} (hY : ∀ α, Y α ∈ EL m₁ m₂ m₃ L)
    (hY' : ∀ α, ∀ z ∈ EL m₁ m₂ m₃ L, S3 T v (Y α) z = -S3 T (p α) r z) :
    ∃ x : LS (EL m₁ m₂ m₃ L) N, (∀ α, (x.2.1 α : Idx m₁ m₂ m₃ → L) = Y α) ∧
      (x.2.2 : Idx m₁ m₂ m₃ → L) = r ∧ Theta (S3 T) (EL m₁ m₂ m₃ L) W v p q x = 0 := by
  obtain ⟨hrH, hrR⟩ := mem_Rset.mp hr
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : (Idx m₁ m₂ m₃ → L) →ₗ[L] L, ψ = ∑ α, S3 T (q α) (Y α) := ⟨_, rfl⟩
  have hψ : ∀ l ∈ W, (∀ u ∈ EL m₁ m₂ m₃ L, S3 T v u l = 0) → ψ l = 0 := by
    intro l hl hl'
    have hlK : l ∈ KL T v := fun e he => by rw [S_swap23, hl' e he, neg_zero]
    have e1 : ∀ α, S3 T (q α) (Y α) l = -S3 T (p α) r (Z α l) := fun α => by
      rw [← hd.solK M α hlK (hY α)]
      exact hY' α _ (hd.memK α l hlK)
    have e2 : ψ l = -Bform (S3 T) p Z r l := by
      rw [hψdef, LinearMap.sum_apply, Bform_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ => e1 α
    rw [e2, M.Bform_symm hd hp hq hrH hlK, hWK l hl hlK, neg_zero]
  obtain ⟨a, ha, ha'⟩ := exists_a (T := T) (v := v) (W := W) ψ hψ
  obtain ⟨x, hxa, hxY, hxr⟩ : ∃ x : LS (EL m₁ m₂ m₃ L) N, (x.1 : Idx m₁ m₂ m₃ → L) = a ∧
      (∀ α, (x.2.1 α : Idx m₁ m₂ m₃ → L) = Y α) ∧ (x.2.2 : Idx m₁ m₂ m₃ → L) = r :=
    ⟨(⟨a, ha⟩, fun α => ⟨Y α, hY α⟩, ⟨r, HL_le_EL hrH⟩), rfl, fun α => rfl, rfl⟩
  refine ⟨x, hxY, hxr, ?_⟩
  have h1 : ∀ l ∈ W, S3 T v (x.1 : Idx m₁ m₂ m₃ → L) l =
      ∑ α, S3 T (q α) (x.2.1 α : Idx m₁ m₂ m₃ → L) l := by
    intro l hl
    rw [hxa, ha' l hl, hψdef, LinearMap.sum_apply]
    simp only [hxY]
  have h2 : ∀ α, ∀ z ∈ EL m₁ m₂ m₃ L, S3 T v (x.2.1 α : Idx m₁ m₂ m₃ → L) z +
      S3 T (p α) (x.2.2 : Idx m₁ m₂ m₃ → L) z = 0 := by
    intro α z hz
    rw [hxY, hxr, hY' α z hz, neg_add_cancel]
  have h3 : ∀ w ∈ EL m₁ m₂ m₃ L, S3 T v (x.2.2 : Idx m₁ m₂ m₃ → L) w = 0 := fun w hw => by
    rw [hxr]; exact (mem_HL.mp hrH).2 w hw
  have key := @mem_kerL L _ (Idx m₁ m₂ m₃ → L) (Idx m₁ m₂ m₃ → L) _ _ _ _ (S3 T) (EL m₁ m₂ m₃ L) W N v p q x h1 h2 h3
  exact key

/-- **(7) for `l ∈ H`** -/
theorem MaxPt.sevenH (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z))
    {r r' : Idx m₁ m₂ m₃ → L} (hr : r ∈ Rset T v p Z) (hr' : r' ∈ Rset T v p Z)
    {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ HL T v)
    {Y : Fin N → Idx m₁ m₂ m₃ → L} (hY : ∀ α, Y α ∈ EL m₁ m₂ m₃ L)
    (hY' : ∀ α, ∀ z ∈ EL m₁ m₂ m₃ L, S3 T v (Y α) z = -S3 T (p α) r z) :
    ∑ α, S3 T l (Y α) (Z α r') = 0 := by
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hp' : ∀ α, p α ∈ EL m₁ m₂ m₃ L := fun α => (hp α).2
  have hq' : ∀ α, q α ∈ EL m₁ m₂ m₃ L := fun α => (hq α).2
  have hdE := hd.mono (le_refl (EL m₁ m₂ m₃ L)) le_top
  set f₀ := Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) v p q
  set f₁ := Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) l 0 0
  have hmax : ∀ s : L, finrank L (LinearMap.range (f₀ + s • f₁)) ≤ finrank L (LinearMap.range f₀) := by
    intro s
    rw [Theta_line, M.rank_ThetaE hd hrank]
    exact rank_ThetaE_le M.h₁ M.h₂ M.h₃ M.hr
      (Submodule.add_mem _ M.mem (Submodule.smul_mem _ s (HL_le_EL hl))) i hp hq
  obtain ⟨x, hx1, hx2, hx⟩ := M.left_vec hd le_rfl hp' hq' hr (fun l' _ hl'K => by
    have hl'H : l' ∈ HL T v := mem_K_and_E.mp ⟨hl'K, ‹_›⟩
    exact (mem_Rset.mp hr).2 l' hl'H) hY hY'
  obtain ⟨y, hy, hy1, hy2⟩ := hdE.exists_right (l := r') (by
    change r' ∈ Rset T v p Z; exact hr')
  have c := core_pair f₀ f₁ hmax hx hy
  rw [Theta_apply] at c
  simp only [Pi.zero_apply, map_zero, LinearMap.zero_apply, sub_zero, add_zero, hy1, hy2, hx1, hx2] at c
  have hr'K : r' ∈ KL T v := HL_le_KL (mem_Rset.mp hr').1
  have hrK : r ∈ KL T v := HL_le_KL (mem_Rset.mp hr).1
  have e1 : S3 T l (x.1 : Idx m₁ m₂ m₃ → L) r' = 0 := by rw [S_swap23, M.HKE hl hr'K x.1.2, neg_zero]
  have e2 : S3 T l r (y.2.2 : Idx m₁ m₂ m₃ → L) = 0 := M.HKE hl hrK y.2.2.2
  rw [e1, e2, zero_add, sub_zero] at c
  exact c

/-- rank of `Θ` on `E` at a point of maximal rank, in general -/
theorem MaxPt.rank_ThetaE' (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z) :
    finrank L (LinearMap.range (Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) v p q)) +
      finrank L (Rset T v p Z) = (N + 2) * twoK T + finrank L (HL T v) := by
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have h1 := (hd.mono (le_refl (EL m₁ m₂ m₃ L)) le_top).finrank_range
  rw [HU_eq] at h1
  change _ + finrank L (Rset T v p Z) + _ = _ at h1
  have h3 := M.max
  change finrank L (EL m₁ m₂ m₃ L) - finrank L (HL T v) = twoK T at h3
  have h4 : finrank L (HL T v) ≤ finrank L (EL m₁ m₂ m₃ L) := Submodule.finrank_mono HL_le_EL
  have e1 : finrank L (EL m₁ m₂ m₃ L) = twoK T + finrank L (HL T v) := by omega
  rw [e1] at h1
  have e2 : (N + 1) * (twoK T + finrank L (HL T v)) =
      (N + 1) * twoK T + (N + 1) * finrank L (HL T v) := by ring
  have e3 : (N + 2) * twoK T = (N + 1) * twoK T + twoK T := by ring
  omega

theorem MaxPt.finrank_H_eq : finrank L (HL T v) + twoK T = finrank L (EL m₁ m₂ m₃ L) := by
  have h3 := M.max
  change finrank L (EL m₁ m₂ m₃ L) - finrank L (HL T v) = twoK T at h3
  have h4 : finrank L (HL T v) ≤ finrank L (EL m₁ m₂ m₃ L) := Submodule.finrank_mono HL_le_EL
  omega

theorem resU_line (ξ ξ' : Idx m₁ m₂ m₃ → L) (s : L) :
    resU (S3 T) (EL m₁ m₂ m₃ L) ξ + s • resU (S3 T) (EL m₁ m₂ m₃ L) ξ' =
      resU (S3 T) (EL m₁ m₂ m₃ L) (ξ + s • ξ') :=
  LinearMap.ext fun a => LinearMap.ext fun b => by
    simp only [resU, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply, map_add,
      map_smul]

/-- the points `v + s r'` are of maximal rank off a finite set -/
theorem MaxPt.perturb {r' : Idx m₁ m₂ m₃ → L} (hr' : r' ∈ HL T v) {s : L}
    (hs : ¬ finrank L (LinearMap.range (resU (S3 T) (EL m₁ m₂ m₃ L) (v + s • r'))) < twoK T) :
    MaxPt T (v + s • r') := by
  have hmem : v + s • r' ∈ EL m₁ m₂ m₃ L :=
    Submodule.add_mem _ M.mem (Submodule.smul_mem _ s (HL_le_EL hr'))
  refine ⟨M.h₁, M.h₂, M.h₃, M.hr, hmem, ?_⟩
  have h : finrank L (LinearMap.range (resU (S3 T) (EL m₁ m₂ m₃ L) (v + s • r'))) =
      restrictRank (contract (T.Sexp (F := L)) (v + s • r')) zeroSum := finrank_range_res _ _ _
  have h2 := restrictRank_le_twoK_gen M.h₁ M.h₂ M.h₃ M.hr hmem
  omega

/-- **(7) for `l₀ ∉ E` with `𝖡(l₀, H) = 0`** -/
theorem MaxPt.sevenK (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (hb : bDs T = bEs T + 1) (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z))
    {r r' : Idx m₁ m₂ m₃ → L} (hr : r ∈ Rset T v p Z) (hr' : r' ∈ Rset T v p Z)
    {l₀ : Idx m₁ m₂ m₃ → L} (hl₀ : l₀ ∈ KL T v) (hl₀E : l₀ ∉ EL m₁ m₂ m₃ L)
    (h0 : ∀ h ∈ HL T v, Bform (S3 T) p Z l₀ h = 0)
    {Y : Fin N → Idx m₁ m₂ m₃ → L} (hY : ∀ α, Y α ∈ EL m₁ m₂ m₃ L)
    (hY' : ∀ α, ∀ z ∈ EL m₁ m₂ m₃ L, S3 T v (Y α) z = -S3 T (p α) r z) :
    ∑ α, S3 T r' (Y α) (Z α l₀) = 0 := by
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hp' : ∀ α, p α ∈ EL m₁ m₂ m₃ L := fun α => (hp α).2
  have hq' : ∀ α, q α ∈ EL m₁ m₂ m₃ L := fun α => (hq α).2
  obtain ⟨hrH, hrR⟩ := mem_Rset.mp hr
  obtain ⟨hr'H, -⟩ := mem_Rset.mp hr'
  set W : Submodule L (Idx m₁ m₂ m₃ → L) := EL m₁ m₂ m₃ L ⊔ L ∙ l₀ with hWdef
  have hEW : EL m₁ m₂ m₃ L ≤ W := le_sup_left
  have hl₀W : l₀ ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hdW := hd.mono hEW le_top
  set f₀ := Theta (S3 T) (EL m₁ m₂ m₃ L) W v p q
  set f₁ := Theta (S3 T) (EL m₁ m₂ m₃ L) W r' (0 : Fin N → Idx m₁ m₂ m₃ → L) 0
  have hKW : ∀ l ∈ W, l ∈ KL T v → ∃ h ∈ HL T v, ∃ t : L, l = h + t • l₀ := by
    intro l hl hlK
    obtain ⟨e, he, y, hy, rfl⟩ := Submodule.mem_sup.mp hl
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨e, mem_K_and_E.mp ⟨?_, he⟩, t, rfl⟩
    have : e = (e + t • l₀) - t • l₀ := by abel
    rw [this]; exact Submodule.sub_mem _ hlK (Submodule.smul_mem _ t hl₀)
  -- the two kernel vectors
  obtain ⟨x, hx1, hx2, hx⟩ := M.left_vec hd hEW hp' hq' hr (fun l hl hlK => by
    obtain ⟨h, hh, t, rfl⟩ := hKW l hl hlK
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hrR h hh, h0 r hrH,
      smul_zero, add_zero]) hY hY'
  have hl₀β : l₀ ∈ Kbeta (S3 T) (EL m₁ m₂ m₃ L) W v p Z := by
    refine ⟨⟨hl₀W, fun u hu => by rw [S_swap23, hl₀ u hu, neg_zero]⟩, fun h hh => ?_⟩
    rw [HU_eq] at hh
    rw [M.Bform_symm hd hp' hq' hh hl₀, h0 h hh]
  obtain ⟨y, hy, hy1, hy2⟩ := hdW.exists_right hl₀β
  -- the rank at `s = 0`
  have hrank0 := hdW.finrank_range
  rw [HU_eq] at hrank0
  have hKβ0 : finrank L (Kbeta (S3 T) (EL m₁ m₂ m₃ L) W v p Z) ≤ finrank L (Rset T v p Z) + 1 := by
    have hle : Kbeta (S3 T) (EL m₁ m₂ m₃ L) W v p Z ≤ Rset T v p Z ⊔ L ∙ l₀ := by
      rintro l ⟨⟨hlW, hlK'⟩, hlB⟩
      have hlK : l ∈ KL T v := fun e he => by rw [S_swap23, hlK' e he, neg_zero]
      obtain ⟨h, hh, t, rfl⟩ := hKW l hlW hlK
      refine Submodule.mem_sup.mpr ⟨h, mem_Rset.mpr ⟨hh, fun h' hh' => ?_⟩, t • l₀,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
      have := hlB h' (by rw [HU_eq]; exact hh')
      rw [map_add, map_smul, M.Bform_symm hd hp' hq' hh' hl₀, h0 h' hh', smul_zero, add_zero] at this
      exact this
    exact (Submodule.finrank_mono hle).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add le_rfl ((finrank_span_le_card _).trans (by simp))))
  -- good values of `s`
  have hfin1 : {s : L | finrank L (LinearMap.range (resU (S3 T) (EL m₁ m₂ m₃ L) (v + s • r'))) <
      twoK T}.Finite := by
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ↥(EL m₁ m₂ m₃ L) →ₗ[L] ↥(EL m₁ m₂ m₃ L) →ₗ[L] L,
      g₀ = resU (S3 T) (EL m₁ m₂ m₃ L) v := ⟨_, rfl⟩
    obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ↥(EL m₁ m₂ m₃ L) →ₗ[L] ↥(EL m₁ m₂ m₃ L) →ₗ[L] L,
      g₁ = resU (S3 T) (EL m₁ m₂ m₃ L) r' := ⟨_, rfl⟩
    have h0 : twoK T ≤ finrank L (LinearMap.range g₀) := by rw [hg₀, finrank_resU_E T M]
    have := finite_rank_lt g₀ g₁ (twoK T) h0
    refine this.subset fun s hs => ?_
    have e : g₀ + s • g₁ = resU (S3 T) (EL m₁ m₂ m₃ L) (v + s • r') := by rw [hg₀, hg₁, resU_line M]
    have hs' : finrank L (LinearMap.range (resU (S3 T) (EL m₁ m₂ m₃ L) (v + s • r'))) < twoK T := hs
    rw [← e] at hs'; exact hs'
  have hfin2 : {s : L | finrank L (LinearMap.range (Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L)
      (v + s • r') p q)) < (N + 2) * twoK T + bEs T}.Finite := by
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : LS (EL m₁ m₂ m₃ L) N →ₗ[L] RS (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) N →ₗ[L] L,
      g₀ = Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) v p q := ⟨_, rfl⟩
    obtain ⟨g₁, hg₁⟩ : ∃ g₁ : LS (EL m₁ m₂ m₃ L) N →ₗ[L] RS (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) N →ₗ[L] L,
      g₁ = Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) r' 0 0 := ⟨_, rfl⟩
    have h0 : (N + 2) * twoK T + bEs T ≤ finrank L (LinearMap.range g₀) := by
      rw [hg₀, M.rank_ThetaE hd hrank]
    have := finite_rank_lt g₀ g₁ _ h0
    refine this.subset fun s hs => ?_
    have e : g₀ + s • g₁ = Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) (v + s • r') p q := by
      rw [hg₀, hg₁, Theta_line]
    have hs' : finrank L (LinearMap.range (Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L)
      (v + s • r') p q)) < (N + 2) * twoK T + bEs T := hs
    rw [← e] at hs'; exact hs'
  have hgood : ∀ s : L, s ∈ ({s : L | finrank L (LinearMap.range (resU (S3 T) (EL m₁ m₂ m₃ L)
      (v + s • r'))) < twoK T} ∪ {s : L | finrank L (LinearMap.range (Theta (S3 T) (EL m₁ m₂ m₃ L)
      (EL m₁ m₂ m₃ L) (v + s • r') p q)) < (N + 2) * twoK T + bEs T})ᶜ →
      finrank L (LinearMap.range (f₀ + s • f₁)) ≤ finrank L (LinearMap.range f₀) := by
    intro s hs
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hs
    have M' := M.perturb hr'H hs.1
    obtain ⟨Zs, hds⟩ := M'.exists_Z hp' hq'
    have e1 := M'.rank_le_bE hds i hp hq
    have e2 := M'.rank_ThetaE' hds
    have e3 : (N + 2) * twoK T + bEs T ≤ finrank L (LinearMap.range (Theta (S3 T) (EL m₁ m₂ m₃ L)
        (EL m₁ m₂ m₃ L) (v + s • r') p q)) := not_lt.mp hs.2
    have hrank_s : finrank L (HL T (v + s • r')) = bEs T + finrank L (Rset T (v + s • r') p Zs) := by
      omega
    have hl₀s : l₀ ∈ KL T (v + s • r') := fun e he => by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, hl₀ e he, M.HKE hr'H hl₀ he, smul_zero, add_zero]
    have h5 : ∀ r'' ∈ Rset T (v + s • r') p Zs, Bform (S3 T) p Zs l₀ r'' = 0 := fun r'' hr'' =>
      M'.five hds hp hq hb hrank_s hl₀s hr''
    -- the correction `h_s`
    obtain ⟨hs', hhs'⟩ : ∃ hs' : HL T (v + s • r'), ∀ h ∈ HL T (v + s • r'),
        Bform (S3 T) p Zs h hs' = Bform (S3 T) p Zs h l₀ := by
      have e := LinearMap.dualAnnihilator_ker_eq_range_flip (B := FH T (v + s • r') p Zs)
      have hφ : ((Bform (S3 T) p Zs).flip l₀).comp (HL T (v + s • r')).subtype ∈
          LinearMap.range (FH T (v + s • r') p Zs).flip := by
        rw [← e, Submodule.mem_dualAnnihilator]
        intro x hx
        have hxK : (x : Idx m₁ m₂ m₃ → L) ∈ KL T (v + s • r') := HL_le_KL x.2
        have hxR : (x : Idx m₁ m₂ m₃ → L) ∈ Rset T (v + s • r') p Zs := by
          refine mem_Rset.mpr ⟨x.2, fun h hh => ?_⟩
          rw [M'.Bform_symm hds hp' hq' hh hxK]
          exact congrArg (fun f => f ⟨h, hh⟩) (LinearMap.mem_ker.mp hx)
        change Bform (S3 T) p Zs x l₀ = 0
        rw [M'.Bform_symm hds hp' hq' x.2 hl₀s]
        exact h5 _ hxR
      obtain ⟨hs', hhs'⟩ := hφ
      exact ⟨hs', fun h hh => congrArg (fun f => f ⟨h, hh⟩) hhs'⟩
    have hβs : Rset T (v + s • r') p Zs ⊔ L ∙ (l₀ - hs') ≤
        Kbeta (S3 T) (EL m₁ m₂ m₃ L) W (v + s • r') p Zs := by
      refine sup_le (fun r'' hr'' => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      · obtain ⟨hH, hB⟩ := mem_Rset.mp hr''
        refine ⟨⟨hEW (HL_le_EL hH), fun u hu => ?_⟩, fun h hh => ?_⟩
        · rw [S_swap23, (mem_HL.mp hH).2 u hu, neg_zero]
        · rw [HU_eq] at hh; exact hB h hh
      · refine ⟨⟨Submodule.sub_mem _ hl₀W (hEW (HL_le_EL hs'.2)), fun u hu => ?_⟩, fun h hh => ?_⟩
        · rw [map_sub, S_swap23, hl₀s u hu, S_swap23 _ u, (mem_HL.mp hs'.2).2 u hu]; simp
        · rw [HU_eq] at hh
          rw [map_sub, hhs' h hh, sub_self]
    have hnot : l₀ - hs' ∉ Rset T (v + s • r') p Zs := fun h => hl₀E (by
      have h1 := HL_le_EL (mem_Rset.mp h).1
      have : l₀ = (l₀ - hs') + hs' := by abel
      rw [this]; exact Submodule.add_mem _ h1 (HL_le_EL hs'.2))
    have hdim : finrank L (Rset T (v + s • r') p Zs) + 1 ≤
        finrank L (Kbeta (S3 T) (EL m₁ m₂ m₃ L) W (v + s • r') p Zs) := by
      have hlt : Rset T (v + s • r') p Zs < Rset T (v + s • r') p Zs ⊔ L ∙ (l₀ - hs') :=
        lt_of_le_of_ne le_sup_left fun h => hnot (h ▸
          Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_le (Submodule.finrank_mono hβs)
    have hrank_sW := (hds.mono hEW le_top).finrank_range
    rw [HU_eq] at hrank_sW
    have hH : finrank L (HL T (v + s • r')) = finrank L (HL T v) := by
      have a1 := M.finrank_H_eq; have a2 := M'.finrank_H_eq; omega
    rw [hH] at hrank_sW hrank_s
    have eΘ : f₀ + s • f₁ = Theta (S3 T) (EL m₁ m₂ m₃ L) W (v + s • r') p q := Theta_line p q v r' s
    rw [eΘ]
    have A1 : finrank L (LinearMap.range f₀) + finrank L (Kbeta (S3 T) (EL m₁ m₂ m₃ L) W v p Z) +
        (N + 1) * finrank L (HL T v) = finrank L W + (N + 1) * finrank L (EL m₁ m₂ m₃ L) := hrank0
    have A2 := hrank_sW
    have A3 := hKβ0
    have A4 := hdim
    have A5 := hrank
    have A6 := hrank_s
    clear_value f₀ f₁
    omega
  have hmax : ∀ s : L, finrank L (LinearMap.range (f₀ + s • f₁)) ≤ finrank L (LinearMap.range f₀) :=
    rank_line f₀ f₁ _ ((hfin1.union hfin2).infinite_compl.mono fun s hs => hgood s hs)
  have c := core_pair f₀ f₁ hmax hx hy
  rw [Theta_apply] at c
  simp only [Pi.zero_apply, map_zero, LinearMap.zero_apply, sub_zero, add_zero, hy1, hy2, hx1,
    hx2] at c
  have hrK : r ∈ KL T v := HL_le_KL hrH
  have e1 : S3 T r' (x.1 : Idx m₁ m₂ m₃ → L) l₀ = 0 := by
    rw [S_swap23, M.HKE hr'H hl₀ x.1.2, neg_zero]
  have e2 : S3 T r' r (y.2.2 : Idx m₁ m₂ m₃ → L) = 0 := M.HKE hr'H hrK y.2.2.2
  rw [e1, e2, zero_add, sub_zero] at c
  exact c

omit M in
theorem RepL.mem_H_sub {r : Idx m₁ m₂ m₃ → L} {A : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}
    (hA : RepL T v r A) {p₀ : Idx m₁ m₂ m₃ → L} (hp₀ : p₀ ∈ EL m₁ m₂ m₃ L) {Y : Idx m₁ m₂ m₃ → L}
    (hY : Y ∈ EL m₁ m₂ m₃ L) (hY' : ∀ z ∈ EL m₁ m₂ m₃ L, S3 T v Y z = -S3 T p₀ r z) :
    A p₀ - Y ∈ HL T v := by
  refine mem_HL.mpr ⟨Submodule.sub_mem _ (hA p₀ hp₀).1 hY, fun z hz => ?_⟩
  rw [map_sub, LinearMap.sub_apply, (hA p₀ hp₀).2 z hz, hY' z hz, S_swap12 r p₀ z]; ring

theorem RepL.mem_H_add (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z) {l : Idx m₁ m₂ m₃ → L}
    (hl : l ∈ KL T v) {A : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)} (hA : RepL T v l A)
    (hq : ∀ α, q α ∈ EL m₁ m₂ m₃ L) (α : Fin N) : A (q α) + Z α l ∈ HL T v := by
  refine mem_HL.mpr ⟨Submodule.add_mem _ (hA (q α) (hq α)).1 (hd.memK α l hl), fun e he => ?_⟩
  rw [map_add, LinearMap.add_apply, (hA (q α) (hq α)).2 e he, S_swap23 v (Z α l) e,
    hd.solK M α hl he, S_cyc l (q α) e]; ring

/-- `S(h, A_l a, b) = S(l, A_h a, b)` -/
theorem MaxPt.swapA {h l : Idx m₁ m₂ m₃ → L} (hh : h ∈ HL T v) (hl : l ∈ KL T v)
    {Ah Al : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)} (hAh : RepL T v h Ah)
    (hAl : RepL T v l Al) {a b : Idx m₁ m₂ m₃ → L} (ha : a ∈ EL m₁ m₂ m₃ L)
    (hb : b ∈ EL m₁ m₂ m₃ L) : S3 T h (Al a) b = S3 T l (Ah a) b := by
  rw [← (hAh _ (hAl a ha).1).2 b hb, ← (hAl _ (hAh a ha).1).2 b hb]
  have := (mem_HL.mp (M.comm hh hl hAh hAl ha)).2 b hb
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
  exact this

theorem MaxPt.expand {h Y W d1 d2 : Idx m₁ m₂ m₃ → L} (hh : h ∈ HL T v) (hY : Y ∈ EL m₁ m₂ m₃ L)
    (hW : W ∈ EL m₁ m₂ m₃ L) (hd1 : d1 ∈ HL T v) (hd2 : d2 ∈ HL T v) :
    S3 T h (Y + d1) (-W + d2) = -S3 T h Y W := by
  have k1 : S3 T h Y d2 = 0 := by rw [S_swap23, M.HKE hh (HL_le_KL hd2) hY, neg_zero]
  have k2 : S3 T h d1 (-W + d2) = 0 :=
    M.HKE hh (HL_le_KL hd1) (Submodule.add_mem _ (Submodule.neg_mem _ hW) (HL_le_EL hd2))
  have k3 : S3 T h d1 W = 0 := M.HKE hh (HL_le_KL hd1) hW
  have k4 : S3 T h d1 d2 = 0 := M.HKE hh (HL_le_KL hd1) (HL_le_EL hd2)
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, k1, k3, k4]
  ring

/-- **(7)** -/
theorem MaxPt.seven (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (hb : bDs T = bEs T + 1) (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z))
    {r r' : Idx m₁ m₂ m₃ → L} (hr : r ∈ Rset T v p Z) (hr' : r' ∈ Rset T v p Z)
    {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v)
    {Ar Ar' Al : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)} (hAr : RepL T v r Ar)
    (hAr' : RepL T v r' Ar') (hAl : RepL T v l Al) :
    ∑ α, S3 T v (Ar (p α)) (Al (Ar' (q α))) = 0 := by
  have hp' : ∀ α, p α ∈ EL m₁ m₂ m₃ L := fun α => (hp α).2
  have hq' : ∀ α, q α ∈ EL m₁ m₂ m₃ L := fun α => (hq α).2
  obtain ⟨hrH, -⟩ := mem_Rset.mp hr
  obtain ⟨hr'H, -⟩ := mem_Rset.mp hr'
  choose Y hY hY' using fun α => M.exists_Y (hp' α) hrH
  have hArp : ∀ α, Ar (p α) ∈ EL m₁ m₂ m₃ L := fun α => (hAr _ (hp' α)).1
  have hAr'q : ∀ α, Ar' (q α) ∈ EL m₁ m₂ m₃ L := fun α => (hAr' _ (hq' α)).1
  set τ : (Idx m₁ m₂ m₃ → L) → L := fun w' => ∑ α, S3 T w' (Ar (p α)) (Ar' (q α)) with hτ
  -- expression is `τ l`
  have e0 : ∑ α, S3 T v (Ar (p α)) (Al (Ar' (q α))) = τ l := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [S_swap23, (hAl _ (hAr'q α)).2 _ (hArp α), S_swap23 l]; ring
  rw [e0]
  have hd1 : ∀ α, Ar (p α) - Y α ∈ HL T v := fun α => hAr.mem_H_sub (hp' α) (hY α) (hY' α)
  -- `τ` on `H`
  have hτH : ∀ h ∈ HL T v, τ h = 0 := by
    intro h hh
    have key := M.sevenH hd hp hq hrank hr hr' hh hY hY'
    have hd2 : ∀ α, Ar' (q α) + Z α r' ∈ HL T v := fun α =>
      hAr'.mem_H_add M hd (HL_le_KL hr'H) hq' α
    have e : ∀ α, S3 T h (Ar (p α)) (Ar' (q α)) = -S3 T h (Y α) (Z α r') := by
      intro α
      have a1 : Ar (p α) = Y α + (Ar (p α) - Y α) := by abel
      have a2 : Ar' (q α) = -Z α r' + (Ar' (q α) + Z α r') := by abel
      rw [a1, a2]
      exact M.expand hh (hY α) (hd.memK α r' (HL_le_KL hr'H)) (hd1 α) (hd2 α)
    simp only [hτ, e, Finset.sum_neg_distrib, key, neg_zero]
  -- `τ` at a lift `l₀ ∉ E`
  have hτK : ∀ l₀ ∈ KL T v, l₀ ∉ EL m₁ m₂ m₃ L → (∀ h ∈ HL T v, Bform (S3 T) p Z l₀ h = 0) →
      τ l₀ = 0 := by
    intro l₀ hl₀ hl₀E h0
    have key := M.sevenK hd hp hq hb hrank hr hr' hl₀ hl₀E h0 hY hY'
    obtain ⟨A₀, hA₀⟩ := M.exists_A hl₀
    have hd3 : ∀ α, A₀ (q α) + Z α l₀ ∈ HL T v := fun α => hA₀.mem_H_add M hd hl₀ hq' α
    have e : ∀ α, S3 T l₀ (Ar (p α)) (Ar' (q α)) = -S3 T r' (Y α) (Z α l₀) := by
      intro α
      rw [S_swap23, ← M.swapA hr'H hl₀ hAr' hA₀ (hq' α) (hArp α), S_swap23 r']
      have a1 : Ar (p α) = Y α + (Ar (p α) - Y α) := by abel
      have a2 : A₀ (q α) = -Z α l₀ + (A₀ (q α) + Z α l₀) := by abel
      rw [a1, a2, neg_neg]
      exact M.expand hr'H (hY α) (hd.memK α l₀ hl₀) (hd1 α) (hd3 α)
    simp only [hτ, e, Finset.sum_neg_distrib, key, neg_zero]
  -- decomposition
  by_cases hlE : l ∈ EL m₁ m₂ m₃ L
  · exact hτH l (mem_K_and_E.mp ⟨hl, hlE⟩)
  obtain ⟨l₀, hl₀, h0, hsum⟩ := M.exists_l0 hd hp hq hb hrank (fun j => listSum j l)
  have hdiff : l - l₀ ∈ HL T v := by
    refine mem_K_and_E.mp ⟨Submodule.sub_mem _ hl hl₀, ?_⟩
    simp only [EL, zeroSum, Submodule.mem_iInf, LinearMap.mem_ker, map_sub, hsum, sub_self,
      implies_true]
  have hl₀E : l₀ ∉ EL m₁ m₂ m₃ L := fun h => hlE (by
    have : l = (l - l₀) + l₀ := by abel
    rw [this]; exact Submodule.add_mem _ (HL_le_EL hdiff) h)
  have hlin : τ l = τ l₀ + τ (l - l₀) := by
    simp only [hτ, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]; ring
  rw [hlin, hτK l₀ hl₀ hl₀E h0, hτH _ hdiff, add_zero]

end Seven

end QA
