import P.QA.BRank
import P.QA.BChange

/-!
# QA/BCore — `prop:w3-bounded` at a point of maximal rank, formally

At a point `v` of maximal rank over `L`, with base `x = av v l` (`l ∈ K`, `u(l)₀ ≠ 0`) and constant directions on lists,
for every formal form `Φ` satisfying the expansion of `lem:w3-expansion` (`Fhat_av`), the rank bound (`Fhat_minors`) and
alternation, the `δ^{2 b_D ν}`-coefficient of every compressed `q`-minor of `ℒ_Φ(δ)` is divisible by `X^q`,
`q = (2r + b_D) ν` (`core_dvd`), provided `b_E < b_D` and, if `b_D = b_E + 1`, every sign pattern of the pairs has rank
`b_E` on `H`.
-/

open Matrix Circle PowerSeries Module

open scoped Kronecker

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L] {T : Trio m₁ m₂ m₃}

theorem fromCols_conj {O n a b : Type*} [CommRing O] [Fintype n] (P : Matrix n a O) (Q : Matrix n b O)
    (M : Matrix n n O) : (fromCols P Q)ᵀ * M * fromCols P Q = fromBlocks (Pᵀ * M * P) (Pᵀ * M * Q) (Qᵀ * M * P) (Qᵀ * M * Q) := by
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]

theorem cv_eq_av (h : MassPos T) (y : Idx m₁ m₂ m₃ → L) :
    av T (pwL T L *ᵥ y) (y - pwL T L *ᵥ y) = cv y := by
  have e : pwL T L *ᵥ (y - pwL T L *ᵥ y) = 0 := by rw [mulVec_sub, mulVec_mulVec, pwL_sq h, sub_self]
  funext k
  simp [av, cv, e]

omit [Algebra ℝ L] [CharZero L] in
theorem pwL_onList (h : MassPos T) {i : Fin 3} {y : Idx m₁ m₂ m₃ → L} (hy : y ∈ onList i) : pwL T L *ᵥ y ∈ onList i := by
  intro u hu
  have e : pwL T L *ᵥ y = (pwM T).map (algebraMap ℂ L) *ᵥ y := rfl
  rw [e]
  simp only [mulVec, dotProduct, Matrix.map_apply]
  refine Finset.sum_eq_zero fun u' _ => ?_
  by_cases hu' : listOf u' = i
  · have : pwM T u u' = 0 := by
      rcases u with u | u | u <;> rcases u' with u' | u' | u' <;> simp_all [pwM, Fuchs.blk3, listOf]
    rw [this, map_zero, zero_mul]
  · rw [hy u' hu', mul_zero]

theorem coeff_K {O R : Type*} [Field O] [Fintype R] {C K Cv : Matrix R R O⟦X⟧} (hCK : C = (X : O⟦X⟧) • K)
    (h : DvdM ((X : O⟦X⟧) ^ 3) (C - Cv)) (r r' : R) :
    constantCoeff (K r r') = coeff 1 (Cv r r') ∧ coeff 1 (K r r') = coeff 2 (Cv r r') := by
  have h1 := X_pow_dvd_iff.mp (h r r')
  have e : C r r' = X * K r r' := by rw [hCK]; rfl
  have c1 := h1 1 (by norm_num)
  have c2 := h1 2 (by norm_num)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero, e] at c1 c2
  rw [coeff_succ_X_mul] at c1 c2
  exact ⟨by rw [← coeff_zero_eq_constantCoeff_apply]; exact c1, c2⟩

theorem J_same_list (h : MassPos T) {i : Fin 3} {y y' l : Idx m₁ m₂ m₃ → L} (hy : y ∈ onList i) (hy' : y' ∈ onList i) :
    tri Jform (y - pwL T L *ᵥ y) l (y' - pwL T L *ᵥ y') = 0 := by
  rw [tri_J, uvec_sub_pwL h, uvec_sub_pwL h]
  have hu : ∀ z : Idx m₁ m₂ m₃ → L, z ∈ onList i → uvec z = Pi.single i (uvec z i) := by
    intro z hz
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj, uvec_apply]
      refine Finset.sum_eq_zero fun u hu => hz u ?_
      rw [(Finset.mem_filter.mp hu).2]; exact hj
  rw [hu y hy, hu y' hy']
  fin_cases i <;> simp [crossProduct, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;> ring

theorem cf_two (a b : L) : coeff 1 ((X : L⟦X⟧) * C a + X ^ 2 * C b) = a ∧
    coeff 2 ((X : L⟦X⟧) * C a + X ^ 2 * C b) = b := by
  constructor
  · simp [coeff_X_pow_mul', coeff_succ_X_mul, coeff_C]
  · rw [map_add, show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul, coeff_X_pow_mul']
    simp [coeff_C]

theorem cf_sq (b : L) : coeff 1 ((X : L⟦X⟧) ^ 2 * C b) = 0 ∧ coeff 2 ((X : L⟦X⟧) ^ 2 * C b) = b := by
  constructor <;> simp [coeff_X_pow_mul', coeff_C]

theorem lst_eq_listOf' (u : Idx m₁ m₂ m₃) : Fuchs.lst u = listOf u := by
  rcases u with u | u | u <;> rfl

omit [Algebra ℝ L] [CharZero L] in
theorem prjV_cv {i : Fin 3} {y : Idx m₁ m₂ m₃ → L} (hy : y ∈ onList i) : Fuchs.prjV i (cv y) = cv y := by
  funext a
  simp only [Fuchs.prjV, lst_eq_listOf']
  split_ifs with h
  · rfl
  · simp [cv, hy a h]

variable {Φ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L⟦X⟧}

/-- **`prop:w3-bounded`, formally, at a point of maximal rank** -/
theorem core_dvd (h : MassPos T) {v l : Idx m₁ m₂ m₃ → L} (M : MaxPt T v) (hr2 : twoR T = twoK T + 2)
    (hΦ : ∀ p₁ p₂ p₃ : Idx m₁ m₂ m₃ → L, p₁ ∈ EL m₁ m₂ m₃ L → p₂ ∈ EL m₁ m₂ m₃ L → p₃ ∈ EL m₁ m₂ m₃ L →
      ∀ q₁ q₂ q₃, MX 3 (tR Φ (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃)) (ev3 T p₁ q₁ p₂ q₂ p₃ q₃))
    (hskew : ∀ a b d, Φ a d b = -Φ a b d)
    (hmin : ∀ (x : Idx m₁ m₂ m₃ → L⟦X⟧) (t : ℕ), twoR T < t → ∀ r c : Fin t → Idx m₁ m₂ m₃,
      ((Fuchs.ctrS Φ x).submatrix r c).det = 0)
    (hl : l ∈ KL T v) (hσ0 : uvec l 0 ≠ 0) {n₀ : ℕ} (il : Fin n₀ → Fin 3)
    (yv : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → L) (hyv : ∀ α, yv α ∈ onList (il α.1))
    (Z : Fin n₀ → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L))
    (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v (fun j => pwL T L *ᵥ yv (j, 0)) (fun j => pwL T L *ᵥ yv (j, 1)) Z)
    (hbE : bEs T < bDs T)
    (hgen : bDs T = bEs T + 1 → ∀ e : Fin n₀ → Fin 2,
      finrank L (HL T v) = bEs T + finrank L (Rset T v (sgnF e (fun j => pwL T L *ᵥ yv (j, 0))) Z))
    {q : ℕ} (hq : q = twoR T * 2 ^ n₀ + bDs T * 2 ^ n₀) (k : Fuchs.PIn n₀ q → Idx m₁ m₂ m₃ → L⟦X⟧)
    (hk0 : k (Sum.inl ()) = av T v l) (hk1 : ∀ α, k (Sum.inr (Sum.inl α)) = cv (yv α)) :
    (X : L⟦X⟧) ^ q ∣ Fuchs.Pval il (2 * (bDs T * 2 ^ n₀)) Φ k := by
  classical
  -- the adapted basis
  obtain ⟨hb, wb, hhb, hwb, hspan, hind⟩ := exists_basisE M
  have hgram := M.det_gram_ne_zero hhb hwb hspan hind
  obtain ⟨lam, hlam, hu⟩ := M.exists_lifts
  obtain ⟨Ω, hA⟩ := blocks_ABlk (Φ := Φ) hΦ M hl hwb hlam h rfl hσ0 hu hgram
  obtain ⟨yc, hyW, hyU, hR⟩ := radical_correct (Pr0 T hb l) (PWm T wb) (PUm T lam) hA
    (blocks_g (Φ := Φ) hΦ M hl hhb hwb hlam)
  obtain ⟨Θi0, hΘ0, hΘ0'⟩ := blocks_inv (l := l) (lam := lam) hhb hwb h rfl hσ0 hu hind M.finrank_H_add
  set PW := PWm T wb
  set PU := PUm T lam
  set PY := fromCols PW PU
  set P0 := Pr0 T hb l
  set Pr := P0 - PY * yc
  set G := Fuchs.ctrS Φ (av T v l)
  set A := PYᵀ * G * PY
  -- the corrected basis and its inverse
  set Ub : Matrix ((Fin (finrank L (HL T v)) ⊕ Unit) ⊕ (Fin (twoK T) ⊕ Fin 2))
    ((Fin (finrank L (HL T v)) ⊕ Unit) ⊕ (Fin (twoK T) ⊕ Fin 2)) L⟦X⟧ := fromBlocks 1 0 (-yc) 1
  set Ubi : Matrix ((Fin (finrank L (HL T v)) ⊕ Unit) ⊕ (Fin (twoK T) ⊕ Fin 2))
    ((Fin (finrank L (HL T v)) ⊕ Unit) ⊕ (Fin (twoK T) ⊕ Fin 2)) L⟦X⟧ := fromBlocks 1 0 yc 1
  have hUU : Ub * Ubi = 1 := by
    simp only [Ub, Ubi, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.neg_mul, neg_add_cancel]
    exact fromBlocks_one
  have hUU' : Ubi * Ub = 1 := by
    simp only [Ub, Ubi, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.neg_mul, add_neg_cancel]
    exact fromBlocks_one
  have hfc : fromCols Pr PY = fromCols P0 PY * Ub := by
    simp only [Ub, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Pr,
      sub_eq_add_neg]
  set Θi := Ubi * Θi0
  have hΘ : fromCols Pr PY * Θi = 1 := by
    rw [hfc, Matrix.mul_assoc, ← Matrix.mul_assoc Ub, hUU, Matrix.one_mul, hΘ0]
  have hΘ' : Θi * fromCols Pr PY = 1 := by
    rw [hfc, Matrix.mul_assoc, ← Matrix.mul_assoc Θi0, hΘ0', Matrix.one_mul, hUU']
  -- the exact facts
  set K₀ := FractionRing L⟦X⟧
  have : Infinite K₀ := Infinite.of_injective _ (IsFractionRing.injective L⟦X⟧ K₀ |>.comp
    (PowerSeries.C_injective (R := L)) |>.comp (algebraMap ℂ L).injective)
  have hinj : Function.Injective (algebraMap L⟦X⟧ K₀) := IsFractionRing.injective _ _
  have hskG : Gᵀ = -G := ctrS_skew hskew _
  have hAdet : A.det ≠ 0 := hA.det_ne_zero
  have hL : Prᵀ * G * PY = 0 := by
    have := congrArg transpose hR
    rw [transpose_mul, transpose_mul, transpose_transpose, hskG, transpose_zero] at this
    simpa [Matrix.mul_assoc] using this
  have hcard : Fintype.card (Fin (twoK T) ⊕ Fin 2) = twoR T := by simp [hr2]
  have hrk : ∀ (x y : Idx m₁ m₂ m₃ → L⟦X⟧), ∀ Mm ∈ ({Fuchs.ctrS Φ x, Fuchs.ctrS Φ y, Fuchs.ctrS Φ x + Fuchs.ctrS Φ y} :
      Set (Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L⟦X⟧)), ∀ ε : K₀,
      (G.map (algebraMap L⟦X⟧ K₀) + ε • Mm.map (algebraMap L⟦X⟧ K₀)).rank ≤ Fintype.card (Fin (twoK T) ⊕ Fin 2) := by
    intro x y Mm hMm ε
    rw [hcard]
    rcases hMm with rfl | rfl | rfl
    · exact rank_K0_le hmin _ _ ε
    · exact rank_K0_le hmin _ _ ε
    · have e : Fuchs.ctrS Φ x + Fuchs.ctrS Φ y = Fuchs.ctrS Φ ((1 : L⟦X⟧) • x + (1 : L⟦X⟧) • y) := by
        rw [ctrS_lin, one_smul, one_smul]
      rw [e]; exact rank_K0_le hmin _ _ ε
  have hGG := exact_facts hinj G G G Pr PY hAdet hL hR (hrk (av T v l) (av T v l)) 0 0
    (by rw [Matrix.mul_zero, hR]) (by rw [Matrix.mul_zero, hR])
  have hGPr : G * Pr = 0 := by
    have h1 : (fromCols Pr PY)ᵀ * (G * Pr) = 0 := by
      rw [transpose_fromCols, fromRows_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGG.1, hR, fromRows_zero]
    have h2 : Θiᵀ * (fromCols Pr PY)ᵀ = 1 := by rw [← transpose_mul, hΘ, transpose_one]
    calc G * Pr = Θiᵀ * (fromCols Pr PY)ᵀ * (G * Pr) := by rw [h2, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
  -- the directions
  set pE : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → L := fun α => pwL T L *ᵥ yv α
  set nE : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → L := fun α => yv α - pwL T L *ᵥ yv α
  have hpE : ∀ α, pE α ∈ onList (il α.1) ⊓ EL m₁ m₂ m₃ L := fun α => ⟨pwL_onList h (hyv α), pwL_mem h _⟩
  have hnE : ∀ α, nE α ∈ onList (il α.1) := fun α => Submodule.sub_mem _ (hyv α) (pwL_onList h (hyv α))
  set N : Fin n₀ × Fin 2 → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L⟦X⟧ :=
    fun α => Fuchs.ctrS Φ (av T (pE α) (nE α))
  have hNcv : ∀ α, N α = Fuchs.ctrS Φ (cv (yv α)) := fun α => by simp only [N, pE, nE, cv_eq_av h]
  have hdvdγ : ∀ α, DvdM X (rowW (PYᵀ * N α * Pr)) := by
    intro α
    have e : rowW (PYᵀ * N α * Pr) = PWᵀ * N α * P0 - (PWᵀ * N α * PY) * yc := by
      have e1 : rowW (PYᵀ * N α * Pr) = PWᵀ * N α * Pr := by
        refine Matrix.ext fun i j => ?_
        simp [rowW, PY, transpose_fromCols, fromRows_mul]
      rw [e1, Matrix.mul_sub, Matrix.mul_assoc (PWᵀ * N α) PY yc]
    rw [e]
    exact DvdM.sub (dvd_W_left hΦ hwb (hpE α).2 P0 (adapted_Pr0 hhb))
      (DvdM.mul_right (dvd_W_left hΦ hwb (hpE α).2 PY (adapted_PY hwb)) _)
  choose tt htt using fun α => exists_t hA (PYᵀ * N α * Pr) (hdvdγ α)
  have hex : ∀ α α', Prᵀ * N α * Pr = 0 ∧ Prᵀ * N α * PY * tt α' = -(Prᵀ * N α' * PY * tt α) := fun α α' =>
    exact_facts hinj G (N α) (N α') Pr PY hAdet hL hR (hrk _ _) (tt α) (tt α') (htt α) (htt α')
  -- the pairs
  set p : Fin n₀ → Idx m₁ m₂ m₃ → L := fun j => pE (j, 0)
  set qq : Fin n₀ → Idx m₁ m₂ m₃ → L := fun j => pE (j, 1)
  set n : Fin n₀ → Idx m₁ m₂ m₃ → L := fun j => nE (j, 0)
  set n' : Fin n₀ → Idx m₁ m₂ m₃ → L := fun j => nE (j, 1)
  have hp : ∀ j, p j ∈ onList (il j) ⊓ EL m₁ m₂ m₃ L := fun j => hpE (j, 0)
  have hqq : ∀ j, qq j ∈ onList (il j) ⊓ EL m₁ m₂ m₃ L := fun j => hpE (j, 1)
  set z : Fin n₀ → Fin (finrank L (HL T v)) → Idx m₁ m₂ m₃ → L := fun j b => Z j (hb b)
  have hz : ∀ j b, z j b ∈ EL m₁ m₂ m₃ L := fun j b => hd.memK j _ (HL_le_KL (hhb b))
  have hzs : ∀ j b, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (z j b) = S3 T (qq j) a (hb b) :=
    fun j b a ha => hd.solK M j (HL_le_KL (hhb b)) ha
  have hwex : ∀ j b, ∃ w ∈ EL m₁ m₂ m₃ L, ∀ a ∈ EL m₁ m₂ m₃ L,
      S3 T v a w = S3 T (n' j) a (hb b) - S3 T l a (z j b) := by
    intro j b
    obtain ⟨w, hw, hw'⟩ := exists_rep_one (T := T) (v := v)
      ((S3 T l).flip (z j b) - (S3 T (n' j)).flip (hb b)) (fun h₀ hh₀ => by
        have a1 : S3 T l h₀ (z j b) = 0 := by rw [S_cyc, S_swap23, M.HKE hh₀ hl (hz j b), neg_zero]
        have a2 : S3 T (n' j) h₀ (hb b) = 0 := by rw [S_swap12, M.S_HDH hh₀ (hhb b), neg_zero]
        simp [a1, a2])
    refine ⟨w, hw, fun a ha => ?_⟩
    have := hw' a ha
    simp only [LinearMap.sub_apply, LinearMap.flip_apply] at this
    rw [S_swap23, this]; ring
  choose w hw hws using hwex
  have hzlex : ∀ j, ∃ zl ∈ EL m₁ m₂ m₃ L, ∀ a ∈ EL m₁ m₂ m₃ L,
      S3 T v a zl = S3 T (qq j) a l + S3 T v a (n' j) := by
    intro j
    obtain ⟨zl, hzl, hzl'⟩ := exists_rep_one (T := T) (v := v)
      (-((S3 T (qq j)).flip l + (S3 T v).flip (n' j))) (fun h₀ hh₀ => by
        have a1 : S3 T (qq j) h₀ l = 0 := by rw [S_cyc, M.HKE hh₀ hl (hqq j).2]
        have a2 : S3 T v h₀ (n' j) = 0 := M.rad_zero hh₀ _
        simp [a1, a2])
    refine ⟨zl, hzl, fun a ha => ?_⟩
    have := hzl' a ha
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.flip_apply] at this
    rw [S_swap23, this]; ring
  choose zl hzl hzls using hzlex
  have hJ : ∀ j, tri Jform (n j) l (n' j) = 0 := fun j => J_same_list h (hyv (j, 0)) (hyv (j, 1))
  have hC : ∀ j, DvdM ((X : L⟦X⟧) ^ 3) (Prᵀ * N (j, 0) * PY * tt (j, 1) -
      Cval hb l (p j) (n j) (n' j) (z j) (w j) (zl j) T) := fun j =>
    pair_C hΦ M hl hhb hwb hlam yc hyW hyU (hp j).2 (hqq j).2 (hJ j) (hz j) (hzs j) (hw j) (hws j) (hzl j) (hzls j)
      Θi hΘ hΘ' hskG hGPr (hex (j, 0) (j, 0)).1 (hex (j, 1) (j, 1)).1 hA (tt (j, 1)) (htt (j, 1))
  -- `X ∣ C_j`
  have hXC : ∀ j r r', (X : L⟦X⟧) ∣ (Prᵀ * N (j, 0) * PY * tt (j, 1)) r r' := by
    intro j r r'
    have h1 := (dvd_pow_self (X : L⟦X⟧) (by norm_num : 3 ≠ 0)).trans (hC j r r')
    have h2 : (X : L⟦X⟧) ∣ Cval hb l (p j) (n j) (n' j) (z j) (w j) (zl j) T r r' := by
      rcases r with a | _ <;> rcases r' with b | _ <;> simp only [Cval, of_apply, Sum.elim_inl, Sum.elim_inr]
      · exact dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right (dvd_pow_self _ two_ne_zero) _)
      · exact Dvd.dvd.mul_right (dvd_pow_self _ two_ne_zero) _
      · exact Dvd.dvd.mul_right (dvd_pow_self _ two_ne_zero) _
      · exact dvd_zero _
    have := dvd_add h1 h2
    rwa [Matrix.sub_apply, sub_add_cancel] at this
  choose Kf hKf using hXC
  set K : Fin n₀ → Matrix (Fin (finrank L (HL T v)) ⊕ Unit) (Fin (finrank L (HL T v)) ⊕ Unit) L⟦X⟧ :=
    fun j => Matrix.of fun r r' => Kf j r r'
  have hK : ∀ j, (Prᵀ * N (j, 0) * PY) * tt (j, 1) = (X : L⟦X⟧) • K j := fun j =>
    Matrix.ext fun r r' => by rw [hKf j r r']; rfl
  -- symmetry
  have hNskew : ∀ α, (N α)ᵀ = -N α := fun α => ctrS_skew hskew _
  have hAskew : Aᵀ = -A := by
    simp only [A, transpose_mul, transpose_transpose, hskG, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hCt : ∀ α β, ((Prᵀ * N α * PY) * tt β)ᵀ = -((Prᵀ * N β * PY) * tt α) := by
    intro α β
    have e1 : (Prᵀ * N α * PY)ᵀ = -(A * tt α) := by
      rw [htt α]; simp only [transpose_mul, transpose_transpose, hNskew, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc]
    have e2 : (tt β)ᵀ * A = Prᵀ * N β * PY := by
      have := congrArg transpose (htt β)
      rw [transpose_mul, hAskew, Matrix.mul_neg] at this
      have e3 : (PYᵀ * N β * Pr)ᵀ = -(Prᵀ * N β * PY) := by
        simp only [transpose_mul, transpose_transpose, hNskew, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [e3, neg_inj] at this
      exact this
    rw [transpose_mul, e1, Matrix.mul_neg, ← Matrix.mul_assoc, e2]
  have hsym : ∀ j, (K j)ᵀ = K j := by
    intro j
    have h1 : ((X : L⟦X⟧) • K j)ᵀ = (X : L⟦X⟧) • K j := by
      rw [← hK, hCt, ← (hex (j, 0) (j, 1)).2]
    refine Matrix.ext fun r r' => ?_
    have h2 := congrFun (congrFun h1 r) r'
    simp only [transpose_apply, Matrix.smul_apply, smul_eq_mul] at h2
    exact mul_left_cancel₀ PowerSeries.X_ne_zero h2
  -- the constant and first-order terms
  have hKc : ∀ j, (K j).map (constantCoeff (R := L)) = Kc T hb p Z j := by
    intro j
    refine Matrix.ext fun r r' => ?_
    rw [Matrix.map_apply, (coeff_K (hK j) (hC j) r r').1]
    rcases r with a | _ <;> rcases r' with b | _ <;> simp only [Cval, Kc, of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact (cf_two _ _).1
    · exact (cf_sq _).1
    · exact (cf_sq _).1
    · simp
  have hK1 : ∀ j, (K j).map (coeff 1) = K1 T hb l p n n' Z w zl j := by
    intro j
    refine Matrix.ext fun r r' => ?_
    rw [Matrix.map_apply, (coeff_K (hK j) (hC j) r r').2]
    rcases r with a | _ <;> rcases r' with b | _ <;> simp only [Cval, K1, of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact (cf_two _ _).2
    · exact (cf_sq _).2
    · exact (cf_sq _).2
    · simp
  have hrkK : ∀ e : Fuchs.Ax n₀, (sgnSum (fun j => (K j).map (constantCoeff (R := L))) e).rank ≤ bEs T := by
    intro e
    simp only [hKc]
    exact rank_sgn_le M hhb hind hd hp hqq e
  have h1K : bDs T = bEs T + 1 → ∀ (e : Fuchs.Ax n₀) (u w' : Fin (finrank L (HL T v)) ⊕ Unit → L),
      sgnSum (fun j => (K j).map (constantCoeff (R := L))) e *ᵥ u = 0 →
      sgnSum (fun j => (K j).map (constantCoeff (R := L))) e *ᵥ w' = 0 →
      u ⬝ᵥ (sgnSum (fun j => (K j).map (coeff 1)) e *ᵥ w') = 0 := by
    intro hb1 e u w' hu hw'
    simp only [hKc] at hu hw'
    simp only [hK1]
    exact first_sgn_zero M hhb hind hd hp hqq hl (fun j => hnE (j, 0)) (fun j => hnE (j, 1)) hw hws hzl hzls hb1 e
      (hgen hb1 e) u w' hu hw'
  -- the change of basis and the count
  have hG' : (fromCols Pr PY)ᵀ * Fuchs.ctrS Φ (k (Sum.inl ())) * fromCols Pr PY = fromBlocks 0 0 0 A := by
    rw [hk0, fromCols_conj, hGG.1, hL, hR]
  have hN' : ∀ α : Fin n₀ × Fin 2, (fromCols Pr PY)ᵀ * Fuchs.ctrS Φ (Fuchs.prjV (il α.1) (k (Sum.inr (Sum.inl α)))) *
      fromCols Pr PY = fromBlocks 0 (Prᵀ * N α * PY) (PYᵀ * N α * Pr) (PYᵀ * N α * PY) := by
    intro α
    rw [hk1, prjV_cv (hyv α), ← hNcv, fromCols_conj, (hex α α).1]
  rw [Fuchs.Pval, det_Lmat_change il Φ k (fromCols Pr PY) Θi hΘ A (fun α => Prᵀ * N α * PY) (fun α => PYᵀ * N α * Pr)
    (fun α => PYᵀ * N α * PY) hG' hN']
  have hq' : q = Fintype.card (Fin (twoK T) ⊕ Fin 2) * 2 ^ n₀ + bDs T * 2 ^ n₀ := by rw [hcard, hq]
  refine coeff_tensor_dvd hbE (w := twoK T) (by simp) hq' A _ _ _ tt (by simpa using hA.X_pow_dvd) htt
    (fun α α' => (hex α α').2) K hK hsym hrkK h1K _ _

end QA
