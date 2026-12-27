import P.QE.Q38

/-!
# QE/Q38Main — **`Circle.QB.Q38Det3` proved** (the field `q38det` of `QuarterOpenHyps`)

See `QE/Q38.lean` for the plan. Statement verbatim: `Circle.QE.q38Det3_proof : Circle.QB.Q38Det3`.
-/

open Matrix Finset Polynomial Module

noncomputable section

namespace Circle.QE

open Circle Circle.S5 Circle.S5c Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- `ω(t^Q, X(t))` is alternating -/
theorem omegaT_isAlt (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) :
    (omegaT T Q x t).IsAltMat :=
  ⟨(contract_altExtend_alt (fun i j k => (t ^ Q) ^ (-(T.K i j k))) (evalArr T Q x t)).1,
    (contract_altExtend_alt (fun i j k => (t ^ Q) ^ (-(T.K i j k))) (evalArr T Q x t)).2⟩

/-- **Q38 (`lem:w3-detH`), the field `q38det`, proved** -/
theorem q38Det3_proof : Q38Det3 := by
  intro _ m₁ m₂ m₃ QM S3 l _
  classical
  obtain ⟨q₁, hq₁, hgrid⟩ := exists_grid QM.T QM.rational
  refine ⟨4 * q₁, 1, by positivity, fun Q hQ _ x tm hmd => ?_⟩
  obtain ⟨hQpos, hdvd⟩ := hQ
  have hgr := hgrid Q (dvd_trans (dvd_mul_left _ _) hdvd)
  have h4 : 4 ∣ Q := dvd_trans (dvd_mul_right _ _) hdvd
  set T := QM.T with hT
  set p := Fintype.card (Idx m₁ m₂ m₃) - twoR T with hp_def
  set r := twoR T / 2 with hr_def
  have hr2 : twoR T = 2 * r := twoR_eq_two_mul T
  have hp2 : 2 ≤ p := pH_ge_two QM
  have hcard : Fintype.card (Idx m₁ m₂ m₃) = p + 2 * r := by omega
  -- integer windows
  set L : Idx m₁ m₂ m₃ → ℤ := fun v => ⌈(Q : ℝ) * T.startOf v⌉ with hL
  set U : Idx m₁ m₂ m₃ → ℤ := fun v => ⌊(Q : ℝ) * T.endOf v⌋ with hU
  have hLr : ∀ v, (L v : ℝ) = Q * T.startOf v := fun v => (hgr v).1
  have hUr : ∀ v, (U v : ℝ) = Q * T.endOf v := fun v => (hgr v).2
  set sB : ℤ := ∑ v, L v with hsB
  have hQ4 : (((Q / 4 : ℕ) : ℤ) : ℝ) = Q / 4 := by
    rw [Int.cast_natCast, Nat.cast_div h4 (by norm_num)]; norm_num
  have hmass := quarter_total_mass QM
  -- orderings
  have hIc : ∀ I : Finset (Idx m₁ m₂ m₃), I.card = p → Iᶜ.card = 2 * r := fun I hI => by
    rw [card_compl, hI]; omega
  let ordE : ∀ I : Finset (Idx m₁ m₂ m₃), I.card = p → Fin p ≃ I := fun I hI =>
    (I.equivFin.trans (finCongr hI)).symm
  let compE : ∀ I : Finset (Idx m₁ m₂ m₃), I.card = p → Fin (2 * r) ≃ {v // v ∉ I} := fun I hI =>
    ((Iᶜ.equivFin.trans (finCongr (hIc I hI))).symm).trans
      (Equiv.subtypeEquivRight fun v => Finset.mem_compl)
  let πE : ∀ I : Finset (Idx m₁ m₂ m₃), I.card = p → Fin p ⊕ Fin (2 * r) ≃ Idx m₁ m₂ m₃ :=
    fun I hI => ((ordE I hI).sumCongr (compE I hI)).trans (Equiv.sumCompl (· ∈ I))
  let eI : ∀ I : Finset (Idx m₁ m₂ m₃), I.card = p → Fin (2 * r) → Idx m₁ m₂ m₃ :=
    fun I hI k => πE I hI (Sum.inr k)
  have heI : ∀ I hI k, eI I hI k = (compE I hI k : Idx m₁ m₂ m₃) := fun I hI k => rfl
  have heI_inj : ∀ I hI, Function.Injective (eI I hI) := fun I hI k k' h =>
    (compE I hI).injective (Subtype.ext h)
  have heI_range : ∀ I hI, Set.range (eI I hI) = {v | v ∉ I} := by
    intro I hI
    ext v
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨k, rfl⟩; exact (compE I hI k).2
    · intro hv; exact ⟨(compE I hI).symm ⟨v, hv⟩, by rw [heI]; simp⟩
  have hsumE : ∀ I hI (f : Idx m₁ m₂ m₃ → ℝ), ∑ k, f (eI I hI k) = ∑ v ∈ Iᶜ, f v := by
    intro I hI f
    rw [Fintype.sum_equiv (compE I hI) (fun k => f (eI I hI k)) (fun v => f v) (fun k => rfl)]
    rw [← Finset.sum_subtype (Iᶜ) (fun v => by simp)]
  -- the coordinates
  have key : ∀ I (hI : I.card = p), ∃ h : ℂ → ℂ, LP h (∑ i ∈ I, L i) (∑ i ∈ I, U i) ∧
      ∀ t : ℂ, t ≠ 0 → (t ^ Q - 1) ^ (r - 1) * (∏ ξ, (t - tm ξ)) * h t =
        t ^ sB * pf ((omegaT T Q x t).submatrix (eI I hI) (eI I hI)) := by
    intro I hI
    obtain ⟨G, hG, hGw⟩ := psi_poly_window T QM.liftAvoid r (eI I hI)
    set s : ℤ := sB - Q * (kMax T).toNat * r with hs
    have hsumB : ∑ v, T.startOf v = ∑ v ∈ I, T.startOf v + ∑ v ∈ Iᶜ, T.startOf v :=
      (Finset.sum_add_sum_compl I _).symm
    have hsumEnd : ∑ v, T.endOf v = ∑ v ∈ I, T.endOf v + ∑ v ∈ Iᶜ, T.endOf v :=
      (Finset.sum_add_sum_compl I _).symm
    have hsBr : (sB : ℝ) = Q * ∑ v, T.startOf v := by
      rw [hsB]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => hLr v
    have hLP : LP (fun t => t ^ s * evalAt T Q x t G) (∑ i ∈ I, L i)
        (∑ i ∈ I, U i + ((Q / 4 : ℕ) : ℤ)) := by
      refine lp_evalAt T Q x G s _ _ fun c hc => ?_
      obtain ⟨hlo, hup⟩ := hGw c hc
      rw [hsumE I hI] at hlo hup
      have hQr : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
      have e1 : ((∑ a, (c (some a) : ℤ) * L a : ℤ) : ℝ) = Q * ∑ a, (c (some a) : ℝ) * T.startOf a := by
        push_cast; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [hLr a]; ring
      have e2 : ((∑ a, (c (some a) : ℤ) * U a : ℤ) : ℝ) = Q * ∑ a, (c (some a) : ℝ) * T.endOf a := by
        push_cast; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [hUr a]; ring
      have e3 : ((∑ i ∈ I, L i : ℤ) : ℝ) = Q * ∑ i ∈ I, T.startOf i := by
        push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => hLr v
      have e4 : ((∑ i ∈ I, U i : ℤ) : ℝ) = Q * ∑ i ∈ I, T.endOf i := by
        push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => hUr v
      have es : (s : ℝ) = Q * ∑ v, T.startOf v - Q * (kMax T).toNat * r := by rw [hs]; push_cast; rw [hsBr]
      have hsI : ∑ v, T.startOf v = ∑ v ∈ I, T.startOf v + ∑ v ∈ Iᶜ, T.startOf v := hsumB
      have hm : ∑ v, T.endOf v - ∑ v, T.startOf v = 3 / 4 := by
        rw [← Finset.sum_sub_distrib]; exact hmass
      have hsIQ : (Q : ℝ) * ∑ v, T.startOf v = Q * ∑ v ∈ I, T.startOf v + Q * ∑ v ∈ Iᶜ, T.startOf v := by
        rw [hsI]; ring
      have heQ : (Q : ℝ) * ∑ v, T.endOf v = Q * ∑ v ∈ I, T.endOf v + Q * ∑ v ∈ Iᶜ, T.endOf v := by
        rw [hsumEnd]; ring
      have hmQ : (Q : ℝ) * ∑ v, T.endOf v - Q * ∑ v, T.startOf v = Q * (3 / 4) := by
        rw [← mul_sub, hm]
      have hlo' := mul_le_mul_of_nonneg_left hlo hQr
      have hup' := mul_le_mul_of_nonneg_left hup hQr
      constructor
      · have key : ((∑ i ∈ I, L i : ℤ) : ℝ) ≤
            (s : ℝ) + Q * (c none : ℝ) + ((∑ a, (c (some a) : ℤ) * L a : ℤ) : ℝ) := by
          rw [e1, es, e3]
          linarith
        exact_mod_cast key
      · have key : (s : ℝ) + Q * (c none : ℝ) + ((∑ a, (c (some a) : ℤ) * U a : ℤ) : ℝ) ≤
            ((∑ i ∈ I, U i : ℤ) : ℝ) + (((Q / 4 : ℕ) : ℤ) : ℝ) := by
          rw [e2, es, e4, hQ4]
          linarith
        exact_mod_cast key
    have hz : ∀ ξ, (tm ξ) ^ s * evalAt T Q x (tm ξ) G = 0 := by
      intro ξ
      have hid := pf_eval_identity T Q x (eI I hI) G hG (hmd.ne_zero ξ)
      have hpf : pf ((omegaT T Q x (tm ξ)).submatrix (eI I hI) (eI I hI)) = 0 := by
        refine pf_eq_zero_of_rank_lt ((omegaT_isAlt T Q x (tm ξ)).submatrix _) ?_
        have h1 := rank_submatrix_le (omegaT T Q x (tm ξ)) (eI I hI) (eI I hI)
        have h2 := hmd.rank_drop ξ
        rw [← hT, hr2] at h2
        change (omegaT T Q x (tm ξ)).rank < 2 * r at h2
        omega
      rw [hpf, mul_zero] at hid
      have hne : (tm ξ ^ Q - 1) ^ (r - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (hmd.off_grid ξ))
      rw [(mul_eq_zero.1 hid.symm).resolve_left hne, mul_zero]
    obtain ⟨h, hh, hdiv⟩ := lp_div_prod tm hmd.inj hmd.ne_zero hLP hz
    refine ⟨h, hh, fun t ht => ?_⟩
    have hid := pf_eval_identity T Q x (eI I hI) G hG ht
    have e1 : t ^ sB = t ^ s * ((t ^ Q) ^ (kMax T).toNat) ^ r := by
      rw [← pow_mul, ← pow_mul, ← zpow_natCast, ← zpow_add₀ ht, hs]
      congr 1; push_cast; ring
    have hd : t ^ s * evalAt T Q x t G = (∏ ξ, (t - tm ξ)) * h t := hdiv t ht
    rw [e1, mul_assoc (t ^ s), hid,
      show t ^ s * ((t ^ Q - 1) ^ (r - 1) * evalAt T Q x t G) =
        (t ^ Q - 1) ^ (r - 1) * (t ^ s * evalAt T Q x t G) by ring, hd]
    ring
  choose hfun hLPf hrel using key
  -- the signs
  have e0 : Fintype.card (Fin p ⊕ Fin (2 * r)) = Fintype.card (Idx m₁ m₂ m₃) := by simp [hcard]
  set e : Idx m₁ m₂ m₃ ≃ Fin p ⊕ Fin (2 * r) := (Fintype.equivOfCardEq e0).symm
  have hsg : ∀ I (hI : I.card = p), ∃ s : ℤˣ, ∀ B : Matrix (Idx m₁ m₂ m₃) (Fin p) ℂ,
      plk e B (eMat (eI I hI)) = ((s : ℤ) : ℂ) * (Matrix.of fun a b => B (ordE I hI a) b).det :=
    fun I hI => plk_sign e (πE I hI)
  choose sg hsg using hsg
  have hsg2 : ∀ I hI, ((sg I hI : ℤ) : ℂ) * ((sg I hI : ℤ) : ℂ) = 1 := by
    intro I hI
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  set Sig : Finset (Idx m₁ m₂ m₃) → ℂ → ℂ := fun I t =>
    if hI : I.card = p then ((sg I hI : ℤ) : ℂ) * hfun I hI t else 0 with hSig
  have hSigI : ∀ I (hI : I.card = p) t, Sig I t = ((sg I hI : ℤ) : ℂ) * hfun I hI t := by
    intro I hI t; simp only [hSig, dif_pos hI]
  -- a principal minor that is generically nonzero
  obtain ⟨t₀, ht₀, hrk₀⟩ := hmd.generic_rank
  have hrk₀' : (omegaT T Q x t₀).rank = 2 * r := by rw [omegaT, hrk₀, hr2]
  obtain ⟨a, ha, hdeta⟩ := exists_principal_minor_ne_zero (omegaT T Q x t₀)
    (omegaT_isAlt T Q x t₀).2
  set a2 : Fin (2 * r) → Idx m₁ m₂ m₃ := a ∘ Fin.cast hrk₀'.symm with ha2
  have ha2i : Function.Injective a2 := ha.comp (Fin.cast_injective _)
  have hdet2 : ((omegaT T Q x t₀).submatrix a2 a2).det ≠ 0 := by
    have : (omegaT T Q x t₀).submatrix a2 a2 = ((omegaT T Q x t₀).submatrix a a).submatrix
        (finCongr hrk₀'.symm) (finCongr hrk₀'.symm) := by ext i j; simp [a2]
    rw [this, det_submatrix_equiv_self]; exact hdeta
  set I0 : Finset (Idx m₁ m₂ m₃) := (univ.image a2)ᶜ with hI0def
  have hI0 : I0.card = p := by
    rw [hI0def, card_compl, card_image_of_injective _ ha2i, card_univ, Fintype.card_fin]; omega
  have hrange0 : Set.range (eI I0 hI0) = Set.range a2 := by
    rw [heI_range]
    ext v; simp [hI0def]
  have hdetI0 : ∀ t, ((omegaT T Q x t).submatrix (eI I0 hI0) (eI I0 hI0)).det =
      ((omegaT T Q x t).submatrix a2 a2).det := fun t =>
    det_submatrix_of_range_eq _ ha2i (heI_inj I0 hI0) hrange0
  have hLF : LaurentFn fun t => ((omegaT T Q x t).submatrix (eI I0 hI0) (eI I0 hI0)).det :=
    LaurentFn.det fun i j => omegaT_laurentFn T Q x _ _
  obtain ⟨Sd, hSd⟩ := hLF.finite_zeros ht₀ (by rw [hdetI0]; exact hdet2)
  set S : Finset ℂ := Sd ∪ nthRootsFinset Q (1 : ℂ) ∪ univ.image tm with hSdef
  have hgood : ∀ t : ℂ, t ≠ 0 → t ∉ S →
      ((omegaT T Q x t).submatrix (eI I0 hI0) (eI I0 hI0)).det ≠ 0 ∧ t ^ Q ≠ 1 ∧ ∀ ξ, t ≠ tm ξ := by
    intro t ht htS
    simp only [hSdef, mem_union, not_or, mem_image, mem_univ, true_and, not_exists] at htS
    refine ⟨hSd t ht htS.1.1, fun h => htS.1.2 ((mem_nthRootsFinset hQpos _).2 h),
      fun ξ h => htS.2 ξ h.symm⟩
  have hD : ∀ t : ℂ, t ≠ 0 → t ∉ S → (t ^ Q - 1) ^ (r - 1) * ∏ ξ, (t - tm ξ) ≠ 0 := by
    intro t ht htS
    obtain ⟨-, h1, h2⟩ := hgood t ht htS
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h1))
      (Finset.prod_ne_zero_iff.2 fun ξ _ => sub_ne_zero.2 (h2 ξ))
  have hpf0 : ∀ t : ℂ, t ≠ 0 → t ∉ S →
      pf ((omegaT T Q x t).submatrix (eI I0 hI0) (eI I0 hI0)) ≠ 0 := by
    intro t ht htS h0
    apply (hgood t ht htS).1
    rw [← pf_sq ((omegaT_isAlt T Q x t).submatrix _), h0]; ring
  refine ⟨ordE, Sig, fun I hI => ?_, ?_, ⟨S, fun t ht htS => ?_⟩⟩
  · -- windows
    refine (((LP.const _).mul (hLPf I hI)).congr fun t _ => (hSigI I hI t).symm).mono ?_ ?_ |>.laurentOn
    · simp [L]
    · simp [U]
  · -- not identically zero
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) S)
    have ht0 : t ≠ 0 := fun h => ht (h ▸ mem_insert_self _ _)
    have htS : t ∉ S := fun h => ht (mem_insert_of_mem h)
    refine ⟨I0, t, hI0, ht0, ?_⟩
    rw [hSigI I0 hI0]
    refine mul_ne_zero (by exact_mod_cast (sg I0 hI0).ne_zero) fun h0 => ?_
    have := hrel I0 hI0 t ht0
    rw [h0, mul_zero] at this
    exact mul_ne_zero (zpow_ne_zero _ ht0) (hpf0 t ht0 htS) this.symm
  · -- the kernel basis
    set ω := omegaT T Q x t with hω
    have halt := omegaT_isAlt T Q x t
    have hrank : ω.rank = 2 * r := by
      refine le_antisymm ?_ ?_
      · rw [← hr2]; exact Fuchs.rank_contract_le_twoR T (pow_ne_zero Q ht) _
      · exact Fuchs.le_rank_of_det_submatrix_ne_zero ω _ _ (hgood t ht htS).1
    have hker : finrank ℂ (LinearMap.ker ω.mulVecLin) = p := by
      have h := LinearMap.finrank_range_add_finrank_ker ω.mulVecLin
      rw [Matrix.finrank_range_mulVecLin, hrank, Module.finrank_fintype_fun_eq_card, hcard] at h
      omega
    let bV := Module.finBasisOfFinrankEq ℂ (LinearMap.ker ω.mulVecLin) hker
    let B0 : Matrix (Idx m₁ m₂ m₃) (Fin p) ℂ := Matrix.of fun i k => (bV k : _ → _) i
    have hB0col : ∀ k, ω *ᵥ (fun i => B0 i k) = 0 := by
      intro k
      have h := (bV k).2
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
      exact h
    have hB : ω * B0 = 0 := by
      ext i k
      have := congrFun (hB0col k) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have hBinj : ∀ c : Fin p → ℂ, B0 *ᵥ c = 0 → c = 0 := by
      intro c hc
      have h1 : ((∑ k, c k • bV k : LinearMap.ker ω.mulVecLin) : Idx m₁ m₂ m₃ → ℂ) = 0 := by
        rw [← hc]
        ext i
        simp [B0, Matrix.mulVec, dotProduct, mul_comm]
      have h2 : ∑ k, c k • bV k = 0 := Subtype.ext h1
      funext k
      exact Fintype.linearIndependent_iff.mp bV.linearIndependent c h2 k
    obtain ⟨c, hc0, hpl⟩ := pf_plucker e halt B0 hB hBinj (eI I0 hI0) (hpf0 t ht htS)
    set μ : ℂ := t ^ sB * c / ((t ^ Q - 1) ^ (r - 1) * ∏ ξ, (t - tm ξ)) with hμ
    set k0 : Fin p := ⟨0, by omega⟩
    set B : Matrix (Idx m₁ m₂ m₃) (Fin p) ℂ := fun i k => if k = k0 then μ * B0 i k else B0 i k
    refine ⟨B, fun k => ?_, fun I hI => ?_⟩
    · by_cases hk : k = k0
      · have : (fun i => B i k) = μ • fun i => B0 i k := by
          funext i; simp [B, hk]
        rw [this, Matrix.mulVec_smul, hB0col, smul_zero]
      · have : (fun i => B i k) = fun i => B0 i k := by
          funext i; simp [B, hk]
        rw [this, hB0col]
    · have hdetB : (Matrix.of fun a b => B (ordE I hI a) b).det =
          μ * (Matrix.of fun a b => B0 (ordE I hI a) b).det := by
        have : (Matrix.of fun a b => B (ordE I hI a) b) =
            (Matrix.of fun a b => B0 (ordE I hI a) b).updateCol k0
              (μ • fun a => B0 (ordE I hI a) k0) := by
          ext a b
          by_cases hb : b = k0
          · subst hb; simp [B]
          · simp [B, hb]
        rw [this, det_updateCol_smul]
        congr 2
        ext a b
        by_cases hb : b = k0
        · subst hb; simp
        · simp [Matrix.updateCol_ne hb]
      have hrelI := hrel I hI t ht
      rw [hpl, hsg I hI] at hrelI
      have hDt := hD t ht htS
      set det0 := (Matrix.of fun a b => B0 (ordE I hI a) b).det with hdet0
      have hh : hfun I hI t = t ^ sB * (c * (((sg I hI : ℤ) : ℂ) * det0)) /
          ((t ^ Q - 1) ^ (r - 1) * ∏ ξ, (t - tm ξ)) := by
        rw [eq_div_iff hDt, ← hrelI]; ring
      rw [hSigI I hI, hdetB, hμ]
      calc ((sg I hI : ℤ) : ℂ) * hfun I hI t
          = ((sg I hI : ℤ) : ℂ) * (t ^ sB * (c * (((sg I hI : ℤ) : ℂ) * det0)) /
              ((t ^ Q - 1) ^ (r - 1) * ∏ ξ, (t - tm ξ))) := by rw [hh]
        _ = (((sg I hI : ℤ) : ℂ) * ((sg I hI : ℤ) : ℂ)) *
              (t ^ sB * c / ((t ^ Q - 1) ^ (r - 1) * ∏ ξ, (t - tm ξ))) * det0 := by ring
        _ = t ^ sB * c / ((t ^ Q - 1) ^ (r - 1) * ∏ ξ, (t - tm ξ)) * det0 := by
          rw [hsg2, one_mul]

end Circle.QE
