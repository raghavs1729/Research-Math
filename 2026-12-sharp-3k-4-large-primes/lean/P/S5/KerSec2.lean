import P.S5.KerSec1

/-!
# S5/KerSec2 — B5.9, first half (`KernelSectionHyp`) from the library fact `SaturatedSection'`

graphroots.md l.176–207; w2-a89.tex "A kernel section". `SaturatedSection'` is `SaturatedSection`
in complementary Plücker coordinates (`det[B | e_J]` is, up to sign, the Plücker coordinate of the
column space of `B` at the complement of `J`). The section is
`Σ_I = T^{b*} Ψ_I(T^Q, X(T)) / ∏_s (T − t_s)`: by `pf_plucker` it is a fixed multiple of the Plücker
vector of `ker ω(T^Q, X(T))`; by `pf_omegaT_identity` and `psi_window'` it is a polynomial with the
right exponent window, divisible by `∏ (T − t_s)` because all `2r`-Pfaffians vanish at the `t_s`.
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- **library fact** (vector bundles on `P¹`: a saturated subbundle of degree `≥ 0` of a split bundle
has a nonzero global section; Grothendieck's splitting theorem), in complementary Plücker
coordinates: if a nonzero multiple `c` of the Plücker vector of `V = colspace B ⊆ ℂ(T)^n` has
polynomial coordinates, the coordinate at the complement `I` of `J` supported in
`[Σ_{v∈I} L_v, Σ_{v∈I} U_v]`, then `V` contains a nonzero polynomial vector with coordinate `v`
supported in `[L_v, U_v]`. -/
def SaturatedSection' : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (p q : ℕ) (e : n ≃ Fin p ⊕ Fin q)
    (B : Matrix n (Fin p) (RatFunc ℂ)), (∀ a : Fin p → RatFunc ℂ, B *ᵥ a = 0 → a = 0) →
    ∀ (L U : n → ℕ) (c : RatFunc ℂ), c ≠ 0 →
    (∀ J : Fin q → n, Function.Injective J → ∃ g : ℂ[X],
      c * plk e B (eMat J) = algebraMap ℂ[X] (RatFunc ℂ) g ∧
      ∀ k, g.coeff k ≠ 0 → ∑ v ∈ (Finset.univ.image J)ᶜ, L v ≤ k ∧
        k ≤ ∑ v ∈ (Finset.univ.image J)ᶜ, U v) →
    0 < p →
    ∃ y : n → ℂ[X], (∃ v, y v ≠ 0) ∧ (∀ v k, (y v).coeff k ≠ 0 → L v ≤ k ∧ k ≤ U v) ∧
      ∃ a : Fin p → RatFunc ℂ, (fun v => algebraMap ℂ[X] (RatFunc ℂ) (y v)) = B *ᵥ a

/-- division by `∏ (T − t_s)` keeping the window -/
theorem div_prod_window {m : ℕ} (t : Fin m → ℂ) (ht : Function.Injective t) (ht0 : ∀ s, t s ≠ 0)
    (G : ℂ[X]) (hG : ∀ s, G.eval (t s) = 0) (lw up : ℕ) (hw : Win lw (m + up) G) :
    ∃ H : ℂ[X], G = (∏ s, (X - C (t s))) * H ∧ Win lw up H := by
  classical
  set P := ∏ s, (X - C (t s)) with hP
  have hPd : P ∣ G := by
    refine Finset.prod_dvd_of_coprime (fun s _ s' _ hss => ?_) (fun s _ => ?_)
    · exact Polynomial.pairwise_coprime_X_sub_C ht hss
    · exact dvd_iff_isRoot.mpr (hG s)
  obtain ⟨H, hH⟩ := hPd
  refine ⟨H, hH, ?_, ?_⟩
  · have hcop : IsCoprime (X ^ lw : ℂ[X]) P := by
      refine IsCoprime.pow_left (IsCoprime.prod_right fun s _ => ?_)
      have := Polynomial.pairwise_coprime_X_sub_C (s := fun b : Bool => if b then (0 : ℂ) else t s)
        (fun b b' h => by
          cases b <;> cases b' <;> simp_all [eq_comm]) (show true ≠ false by decide)
      simpa [Function.onFun] using this
    exact hcop.dvd_of_dvd_mul_left (hH ▸ hw.1)
  · have hPm : P.Monic := monic_prod_of_monic _ _ fun s _ => monic_X_sub_C (t s)
    have hPdeg : P.natDegree = m := by
      rw [hP, natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C (t s)]
      simp
    by_cases hH0 : H = 0
    · simp [hH0]
    · have := hw.2
      rw [hH, natDegree_mul hPm.ne_zero hH0, hPdeg] at this
      omega

/-- the window of `T^b f(T^Q, X(T))` from termwise bounds -/
theorem win_shifted (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Xf : Idx m₁ m₂ m₃ → ℂ[X])
    (pl pu : Idx m₁ m₂ m₃ → ℕ) (hX : ∀ a, Win (pl a) (pu a) (Xf a)) (b L U : ℕ)
    (hL : ∀ c ∈ f.support, (L : ℝ) ≤ b + wt Q pl c)
    (hU : ∀ c ∈ f.support, (b : ℝ) + wt Q pu c ≤ U) : Win L U (X ^ b * rootPoly Q f Xf) := by
  by_cases hf : f = 0
  · subst hf
    simp only [rootPoly, map_zero, mul_zero]
    exact win_zero L U
  obtain ⟨c0, hc0⟩ := MvPolynomial.ne_zero_iff.mp hf
  have hbU : b ≤ U := by
    have := hU c0 (MvPolynomial.mem_support_iff.mpr hc0)
    have : (b : ℝ) ≤ U := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) this
    exact_mod_cast this
  have hw := win_rootPoly Q f Xf pl pu (fun c _ a _ => hX a) (L - b) (U - b)
    (fun c hc => by
      have h := hL c hc
      have h' : L ≤ b + wt Q pl c := by exact_mod_cast h
      omega)
    (fun c hc => by
      have h := hU c hc
      have h' : b + wt Q pu c ≤ U := by exact_mod_cast h
      omega)
  exact (Win.mul ⟨dvd_rfl, natDegree_X_pow_le b⟩ hw).mono (by omega) (by omega)

theorem pf_submatrix_smul {R : Type*} [CommRing R] {n : Type*} (c : R) (M : Matrix n n R) (r : ℕ)
    (e : Fin (2 * r) → n) : pf ((c • M).submatrix e e) = c ^ r * pf (M.submatrix e e) := by
  have : (c • M).submatrix e e = c • M.submatrix e e := by ext; simp
  rw [this, pf_smul]
  congr 2
  omega

/-- the vanishing of the `2r`-Pfaffians at a point of rank `≤ 2r − 2` -/
theorem pf_omegaT_eval_zero (T : Trio m₁ m₂ m₃) (Q : ℕ) (Xf : Idx m₁ m₂ m₃ → ℂ[X]) (r : ℕ)
    (hr1 : 1 ≤ r) (τ : ℂ) (hτ : τ ≠ 0) (hrk : (omegaAt T (τ ^ Q) (evalFamily Xf τ)).rank ≤ 2 * r - 2)
    (e' : Fin (2 * r) → Idx m₁ m₂ m₃) :
    (pf ((omegaT T Q Xf).submatrix e' e')).eval τ = 0 := by
  have h1 := pf_map (Polynomial.evalRingHom τ) ((omegaT T Q Xf).submatrix e' e')
  rw [← Matrix.submatrix_map, omegaT_eval T Q Xf τ hτ, pf_submatrix_smul] at h1
  rw [← coe_evalRingHom, ← h1]
  have hs := (contract_altExtend_alt (fun i j k => (τ ^ Q) ^ (-(T.K i j k))) (evalFamily Xf τ))
  have halt : ((omegaAt T (τ ^ Q) (evalFamily Xf τ)).submatrix e' e').IsAltMat :=
    ⟨fun k => hs.1 _, fun k l => hs.2 _ _⟩
  rw [pf_eq_zero_of_rank_lt halt (lt_of_le_of_lt (rank_submatrix_le _ e' e') (by omega)), mul_zero]

/-- **one coordinate of the section**: `T^{b*} Ψ_I(T^Q, X(T)) / ((T^Q − 1)^{r−1}·∏(T − t_s))` times the
Pfaffian is a polynomial with powers in `[Σ_{v∈I} L_v, Σ_{v∈I} (U_v − 1)]` -/
theorem section_coord (MM : MatchedMinimum m₁ m₂ m₃) (hpos : ∀ a, 0 ≤ MM.T.startOf a) (Q : ℕ)
    (hQ : 0 < Q) {m : ℕ} (t : Fin m → ℂ) (htinj : Function.Injective t) (ht0 : ∀ s, t s ≠ 0)
    (htQ : ∀ s, t s ^ Q ≠ 1) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (hlo : ∀ a, 0 ≤ loW MM.T Q a) (hwin : ∀ a, loW MM.T Q a ≤ hiW MM.T Q a)
    (r : ℕ) (hr1 : 1 ≤ r)
    (hrk : ∀ s, (omegaAt MM.T (t s ^ Q)
      (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ) (t s))).rank ≤ 2 * r - 2)
    (p : ℕ) (hp : Fintype.card (Idx m₁ m₂ m₃) = p + 2 * r)
    (hmbig : (Q : ℝ) * (1 - ∑ v, (MM.T.endOf v - MM.T.startOf v)) + 1 + 3 * p ≤ m)
    (I : Finset (Idx m₁ m₂ m₃)) (hI : Iᶜ.card = 2 * r) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (N : ℕ)
    (hf : psiCoord MM.T r I hI * genPt (none : ZX m₁ m₂ m₃) ^ N = algebraMap _ _ f)
    (hfw : ∀ c ∈ f.support,
      ∑ v ∈ I, MM.T.startOf v - ∑ v, MM.T.startOf v ≤
          ((c none : ℝ) - N) + ∑ a, (c (some a) : ℝ) * MM.T.startOf a ∧
        ((c none : ℝ) - N) + ∑ a, (c (some a) : ℝ) * MM.T.endOf a ≤
          ∑ v ∈ I, MM.T.endOf v - ∑ v, MM.T.startOf v +
            (1 - ∑ v, (MM.T.endOf v - MM.T.startOf v))) :
    ∃ H : ℂ[X],
      algebraMap ℂ[X] (RatFunc ℂ) (X ^ (⌈(Q : ℝ) * ∑ v, MM.T.startOf v⌉₊ + p)) /
          (algebraMap ℂ[X] (RatFunc ℂ) ((X ^ Q - 1) ^ (r - 1)) *
            algebraMap ℂ[X] (RatFunc ℂ) (∏ s, (X - C (t s)))) *
          pf ((omegaRat MM.T Q (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ)).submatrix
            (compEmb I hI) (compEmb I hI)) = algebraMap ℂ[X] (RatFunc ℂ) H ∧
      Win (∑ v ∈ I, (loW MM.T Q v).toNat) (∑ v ∈ I, (hiW MM.T Q v - 1).toNat) H := by
  classical
  set lo := loW MM.T Q with hlo_def
  set hi := hiW MM.T Q with hhi_def
  set Xf := digitFamily lo hi ξ with hXf
  set Bs : ℝ := ∑ v, MM.T.startOf v with hBs
  set κ : ℝ := 1 - ∑ v, (MM.T.endOf v - MM.T.startOf v) with hκ
  set bs : ℕ := ⌈(Q : ℝ) * Bs⌉₊ + p with hbs
  set F := rootPoly Q f Xf with hF
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun v _ => hpos v
  have hcardI : I.card = p := by
    have := Finset.card_add_card_compl I
    rw [hp, hI] at this; omega
  -- the window of `T^{b*} F`
  have hlov : ∀ v, (Q : ℝ) * MM.T.startOf v ≤ ((lo v).toNat : ℝ) := by
    intro v
    rw [show ((lo v).toNat : ℝ) = ((lo v : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg (hlo v)]
    exact Int.le_ceil _
  have hlov' : ∀ v, ((lo v).toNat : ℝ) ≤ (Q : ℝ) * MM.T.startOf v + 1 := by
    intro v
    rw [show ((lo v).toNat : ℝ) = ((lo v : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg (hlo v)]
    exact (Int.ceil_lt_add_one _).le
  have hhiv : ∀ v, ((hi v).toNat : ℝ) ≤ (Q : ℝ) * MM.T.endOf v := by
    intro v
    rw [show ((hi v).toNat : ℝ) = ((hi v : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg (le_trans (hlo v) (hwin v))]
    exact Int.floor_le _
  have hhiv' : ∀ v, (Q : ℝ) * MM.T.endOf v - 2 ≤ ((hi v - 1).toNat : ℝ) := by
    intro v
    have h1 : ((hi v - 1 : ℤ) : ℝ) ≤ ((hi v - 1).toNat : ℝ) := by exact_mod_cast Int.self_le_toNat _
    have h2 := Int.sub_one_lt_floor ((Q : ℝ) * MM.T.endOf v)
    push_cast at h1
    simp only [hi, hiW] at h1 ⊢
    linarith
  have hbs1 : (Q : ℝ) * Bs + p ≤ bs := by
    simp only [hbs]; push_cast; linarith [Nat.le_ceil ((Q : ℝ) * Bs)]
  have hbs2 : (bs : ℝ) ≤ (Q : ℝ) * Bs + 1 + p := by
    simp only [hbs]; push_cast
    linarith [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg Q) hBs0)]
  have hQr : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hW : Win (Q * N + ∑ v ∈ I, (lo v).toNat) (Q * N + (m + ∑ v ∈ I, (hi v - 1).toNat))
      (X ^ bs * F) := by
    refine win_shifted Q f Xf (fun v => (lo v).toNat) (fun v => (hi v).toNat)
      (fun a => win_digitFamily' lo hi ξ a (hlo a)) bs _ _ (fun c hc => ?_) (fun c hc => ?_)
    · obtain ⟨h1, -⟩ := hfw c hc
      have hs : (Q : ℝ) * ∑ a, (c (some a) : ℝ) * MM.T.startOf a ≤
          ∑ a, (c (some a) : ℝ) * ((lo a).toNat : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => by nlinarith [hlov a, (c (some a)).cast_nonneg (α := ℝ)]
      have hL : ((∑ v ∈ I, (lo v).toNat : ℕ) : ℝ) ≤ (Q : ℝ) * ∑ v ∈ I, MM.T.startOf v + p := by
        push_cast
        calc ∑ v ∈ I, ((lo v).toNat : ℝ) ≤ ∑ v ∈ I, ((Q : ℝ) * MM.T.startOf v + 1) :=
              Finset.sum_le_sum fun v _ => hlov' v
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [hcardI]
      simp only [wt]
      push_cast at hL ⊢
      nlinarith [mul_le_mul_of_nonneg_left h1 hQr, hs, hL, hbs1]
    · obtain ⟨-, h2⟩ := hfw c hc
      have hs : ∑ a, (c (some a) : ℝ) * ((hi a).toNat : ℝ) ≤
          (Q : ℝ) * ∑ a, (c (some a) : ℝ) * MM.T.endOf a := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => by nlinarith [hhiv a, (c (some a)).cast_nonneg (α := ℝ)]
      have hU : (Q : ℝ) * ∑ v ∈ I, MM.T.endOf v - 2 * p ≤
          ((∑ v ∈ I, (hi v - 1).toNat : ℕ) : ℝ) := by
        push_cast
        calc (Q : ℝ) * ∑ v ∈ I, MM.T.endOf v - 2 * p = ∑ v ∈ I, ((Q : ℝ) * MM.T.endOf v - 2) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [hcardI]; ring
          _ ≤ _ := Finset.sum_le_sum fun v _ => hhiv' v
      simp only [wt]
      push_cast at hU ⊢
      nlinarith [mul_le_mul_of_nonneg_left h2 hQr, hs, hU, hbs2, hmbig]
  -- `G`
  obtain ⟨G, hG⟩ : X ^ (Q * N) ∣ X ^ bs * F := (pow_dvd_pow X (Nat.le_add_right _ _)).trans hW.1
  have hX0 : (X ^ (Q * N) : ℂ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hGw : Win (∑ v ∈ I, (lo v).toNat) (m + ∑ v ∈ I, (hi v - 1).toNat) G := by
    refine ⟨?_, ?_⟩
    · have h := hW.1
      rw [hG, pow_add] at h
      exact (mul_dvd_mul_iff_left hX0).mp h
    · by_cases hG0 : G = 0
      · simp [hG0]
      · have h := hW.2
        rw [hG, natDegree_mul hX0 hG0, natDegree_X_pow] at h
        omega
  -- the identity of `KerSec1`
  have hid : pf ((omegaT MM.T Q Xf).submatrix (compEmb I hI) (compEmb I hI)) * (X ^ Q) ^ N =
      (X ^ Q) ^ ((kMax MM.T).toNat * r) * (X ^ Q - 1) ^ (r - 1) * F :=
    pf_omegaT_identity MM.T r I hI f N hf Q Xf
  have hFt : ∀ s, F.eval (t s) = 0 := by
    intro s
    have h := congrArg (Polynomial.eval (t s)) hid
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one] at h
    rw [pf_omegaT_eval_zero MM.T Q Xf r hr1 (t s) (ht0 s) (hrk s) (compEmb I hI), zero_mul] at h
    have h1 : (t s ^ Q) ^ ((kMax MM.T).toNat * r) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (ht0 s))
    have h2 : (t s ^ Q - 1) ^ (r - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (htQ s))
    exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero h1 h2)
  have hGt : ∀ s, G.eval (t s) = 0 := by
    intro s
    have h := congrArg (Polynomial.eval (t s)) hG
    simp only [eval_mul, eval_pow, eval_X, hFt s, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (ht0 s))
  obtain ⟨H, hH, hHw⟩ := div_prod_window t htinj ht0 G hGt _ _ hGw
  refine ⟨H, ?_, hHw⟩
  -- the identity in `ℂ(T)`
  set φ := algebraMap ℂ[X] (RatFunc ℂ)
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hpfR : φ (pf ((omegaT MM.T Q Xf).submatrix (compEmb I hI) (compEmb I hI))) =
      (((RatFunc.X : RatFunc ℂ) ^ Q) ^ (kMax MM.T).toNat) ^ r *
        pf ((omegaRat MM.T Q Xf).submatrix (compEmb I hI) (compEmb I hI)) := by
    rw [← pf_map, ← Matrix.submatrix_map, omegaT_map, pf_submatrix_smul]
  have hXR : φ X = RatFunc.X := RatFunc.algebraMap_X
  have hid' := congrArg φ hid
  rw [map_mul, hpfR] at hid'
  simp only [map_mul, map_pow, map_sub, map_one, hXR] at hid'
  have hG' := congrArg φ hG
  simp only [map_mul, map_pow, hXR] at hG'
  rw [hH, map_mul] at hG'
  have hZ : (RatFunc.X : RatFunc ℂ) ^ Q ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hD1 : φ ((X ^ Q - 1) ^ (r - 1)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    refine pow_ne_zero _ fun h => ?_
    have := congrArg (Polynomial.eval 0) h
    simp [zero_pow hQ.ne'] at this
  have hD2 : φ (∏ s, (X - C (t s))) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact (monic_prod_of_monic _ _ fun s _ => monic_X_sub_C (t s)).ne_zero
  have hD1' : φ ((X ^ Q - 1) ^ (r - 1)) = ((RatFunc.X : RatFunc ℂ) ^ Q - 1) ^ (r - 1) := by
    simp only [map_pow, map_sub, map_one, hXR]
  rw [hD1'] at hD1 ⊢
  simp only [map_pow, hXR]
  set Pf := pf ((omegaRat MM.T Q Xf).submatrix (compEmb I hI) (compEmb I hI))
  have hPf : Pf = ((RatFunc.X : RatFunc ℂ) ^ Q - 1) ^ (r - 1) * φ F /
      ((RatFunc.X : RatFunc ℂ) ^ Q) ^ N := by
    have hK : (((RatFunc.X : RatFunc ℂ) ^ Q) ^ (kMax MM.T).toNat) ^ r ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ hZ)
    field_simp
    have h3 : (((RatFunc.X : RatFunc ℂ) ^ Q) ^ (kMax MM.T).toNat) ^ r =
        ((RatFunc.X : RatFunc ℂ) ^ Q) ^ ((kMax MM.T).toNat * r) := by rw [← pow_mul]
    rw [h3] at hid'
    apply mul_left_cancel₀ (pow_ne_zero ((kMax MM.T).toNat * r) hZ)
    linear_combination hid'
  rw [hPf]
  field_simp
  linear_combination hG'

theorem sum_width_eq (MM : MatchedMinimum m₁ m₂ m₃) :
    ∑ v, (MM.T.endOf v - MM.T.startOf v) = 3 * MM.T.A.mass := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun v : Idx m₁ m₂ m₃ => listOf v)]
  simp only [Fin.sum_univ_three]
  rw [listMass_eq MM.T MM.balanced 0, listMass_eq MM.T MM.balanced 1,
    listMass_eq MM.T MM.balanced 2]
  ring

/-- **B5.9, first half** (`KernelSectionHyp`) from the library fact `SaturatedSection'`, the window
`psi_window'` and `2 ≤ 2r` -/
theorem kernelSectionHyp_of (MM : MatchedMinimum m₁ m₂ m₃) (hpos : ∀ a, 0 ≤ MM.T.startOf a)
    (h2 : 2 ≤ twoR MM.T) (hsat : SaturatedSection') : KernelSectionHyp MM := by
  classical
  intro D' hD
  obtain ⟨hr2, hp1, -, hwinΨ⟩ := psi_window' MM
  set r := twoR MM.T / 2 with hr_def
  have hr1 : 1 ≤ r := by omega
  set p := Fintype.card (Idx m₁ m₂ m₃) - twoR MM.T with hp_def
  have hp : Fintype.card (Idx m₁ m₂ m₃) = p + 2 * r := by omega
  set κ : ℝ := 1 - ∑ v, (MM.T.endOf v - MM.T.startOf v) with hκ
  have hκD : κ < D' := by rw [hκ, sum_width_eq]; exact hD
  set Q₅ := ⌈∑ v, 2 / (MM.T.endOf v - MM.T.startOf v)⌉₊ with hQ₅
  set Q₆ := ⌈(3 + 3 * (p : ℝ)) / (D' - κ)⌉₊ with hQ₆
  refine ⟨Q₅ + Q₆ + 1, fun Q hQp hQ m hm t ξ htinj ht0 htQ hrk hgen => ?_⟩
  have hQpos : 0 < Q := hQp.pos
  -- windows
  have hQ2 : ∀ v, 2 ≤ (Q : ℝ) * (MM.T.endOf v - MM.T.startOf v) := by
    intro v
    have hev := sub_pos.mpr (startOf_lt_endOf MM.T v)
    have h1' : 2 / (MM.T.endOf v - MM.T.startOf v) ≤ ∑ v, 2 / (MM.T.endOf v - MM.T.startOf v) :=
      Finset.single_le_sum (f := fun v => 2 / (MM.T.endOf v - MM.T.startOf v))
        (fun v _ => div_nonneg (by norm_num) (sub_pos.mpr (startOf_lt_endOf MM.T v)).le)
        (Finset.mem_univ v)
    have h2' := Nat.le_ceil (∑ v, 2 / (MM.T.endOf v - MM.T.startOf v))
    have h3 : (Q₅ : ℝ) ≤ Q := by exact_mod_cast (show Q₅ ≤ Q by omega)
    rw [← div_le_iff₀ hev]
    linarith
  have hwinN : ∀ l, WindowNear MM.T Q l 1 (loW MM.T Q) (hiW MM.T Q) :=
    windowNear_loW MM.T hpos Q hQ2
  have hlo : ∀ a, 0 ≤ loW MM.T Q a := fun a => (hwinN (listOf a) a rfl).1
  have hwin : ∀ a, loW MM.T Q a ≤ hiW MM.T Q a := fun a => (hwinN (listOf a) a rfl).2.1
  have hmbig : (Q : ℝ) * κ + 1 + 3 * p ≤ m := by
    have h1 := Nat.le_ceil ((3 + 3 * (p : ℝ)) / (D' - κ))
    have h3 : (Q₆ : ℝ) ≤ Q := by exact_mod_cast (show Q₆ ≤ Q by omega)
    have h4 : (3 + 3 * (p : ℝ)) / (D' - κ) ≤ Q := le_trans h1 h3
    rw [div_le_iff₀ (sub_pos.mpr hκD)] at h4
    nlinarith
  -- the kernel and its basis
  set Xf := digitFamily (loW MM.T Q) (hiW MM.T Q) ξ with hXf
  set ω := omegaRat MM.T Q Xf with hω
  have hωs := contract_altExtend_alt (fun i j k => ((RatFunc.X : RatFunc ℂ) ^ Q) ^ (-(MM.T.K i j k)))
    (fun a => algebraMap ℂ[X] (RatFunc ℂ) (Xf a))
  have hωalt : ω.IsAltMat := ⟨fun v => hωs.1 v, fun v w => hωs.2 v w⟩
  have hrank : ω.rank = 2 * r := by rw [← hr2]; exact hgen
  have hker : Module.finrank (RatFunc ℂ) (LinearMap.ker ω.mulVecLin) = p := by
    have h := LinearMap.finrank_range_add_finrank_ker ω.mulVecLin
    have hr' : Module.finrank (RatFunc ℂ) (LinearMap.range ω.mulVecLin) = 2 * r := by
      rw [Matrix.finrank_range_mulVecLin]; exact hrank
    rw [hr', Module.finrank_fintype_fun_eq_card, hp] at h
    omega
  let bV := Module.finBasisOfFinrankEq (RatFunc ℂ) (LinearMap.ker ω.mulVecLin) hker
  let B : Matrix (Idx m₁ m₂ m₃) (Fin p) (RatFunc ℂ) := Matrix.of fun i k => (bV k : _ → _) i
  have hB : ω * B = 0 := by
    ext i k
    have h := (bV k).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
    have := congrFun h i
    simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hBinj : ∀ a : Fin p → RatFunc ℂ, B *ᵥ a = 0 → a = 0 := by
    intro a ha
    have h1 : ((∑ k, a k • bV k : LinearMap.ker ω.mulVecLin) : Idx m₁ m₂ m₃ → RatFunc ℂ) = 0 := by
      rw [← ha]
      ext i
      simp [B, Matrix.mulVec, dotProduct, mul_comm]
    have h2 : ∑ k, a k • bV k = 0 := Subtype.ext h1
    funext k
    exact Fintype.linearIndependent_iff.mp bV.linearIndependent a h2 k
  -- a nonzero principal Pfaffian
  obtain ⟨e0, -, he0⟩ := exists_principal_minor_ne_zero ω (fun v w => hωalt.2 v w)
  let J0 : Fin (2 * r) → Idx m₁ m₂ m₃ := fun k => e0 (finCongr hrank.symm k)
  have hJ0 : pf (ω.submatrix J0 J0) ≠ 0 := by
    have hd : (ω.submatrix J0 J0).det ≠ 0 := by
      have : ω.submatrix J0 J0 = (ω.submatrix e0 e0).submatrix (finCongr hrank.symm)
          (finCongr hrank.symm) := rfl
      rw [this, det_submatrix_equiv_self]; exact he0
    intro h0
    apply hd
    rw [← pf_sq (hωalt.submatrix J0), h0]; ring
  have hcard : Fintype.card (Fin p ⊕ Fin (2 * r)) = Fintype.card (Idx m₁ m₂ m₃) := by
    simp [hp]
  let e : Idx m₁ m₂ m₃ ≃ Fin p ⊕ Fin (2 * r) := (Fintype.equivOfCardEq hcard).symm
  obtain ⟨c0, hc0, hpl⟩ := pf_plucker e hωalt B hB hBinj J0 hJ0
  -- the multiplier
  set φ := algebraMap ℂ[X] (RatFunc ℂ)
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  set bs := ⌈(Q : ℝ) * ∑ v, MM.T.startOf v⌉₊ + p
  set W : RatFunc ℂ := φ (X ^ bs) / (φ ((X ^ Q - 1) ^ (r - 1)) * φ (∏ s, (X - C (t s))))
  have hW : W ≠ 0 := by
    refine div_ne_zero ?_ (mul_ne_zero ?_ ?_) <;> rw [Ne, map_eq_zero_iff _ hinj]
    · exact pow_ne_zero _ X_ne_zero
    · refine pow_ne_zero _ fun h => ?_
      have := congrArg (Polynomial.eval 0) h
      simp [zero_pow hQpos.ne'] at this
    · exact (monic_prod_of_monic _ _ fun s _ => monic_X_sub_C (t s)).ne_zero
  have hrk' : ∀ s, (omegaAt MM.T (t s ^ Q) (evalFamily Xf (t s))).rank ≤ 2 * r - 2 := fun s => by
    rw [← hr2]; exact hrk s
  -- the coordinates of the section
  have hJ : ∀ J : Fin (2 * r) → Idx m₁ m₂ m₃, Function.Injective J → ∃ g : ℂ[X],
      (c0 * W) * plk e B (eMat J) = φ g ∧
      ∀ k, g.coeff k ≠ 0 → ∑ v ∈ (Finset.univ.image J)ᶜ, (loW MM.T Q v).toNat ≤ k ∧
        k ≤ ∑ v ∈ (Finset.univ.image J)ᶜ, (hiW MM.T Q v - 1).toNat := by
    intro J hJinj
    set I := (Finset.univ.image J)ᶜ with hI_def
    have hI : Iᶜ.card = 2 * r := by
      rw [hI_def, compl_compl, Finset.card_image_of_injective _ hJinj, Finset.card_univ,
        Fintype.card_fin]
    obtain ⟨f, N, hf, hfw⟩ := hwinΨ I hI
    obtain ⟨H, hHeq, hHw⟩ := section_coord MM hpos Q hQpos t htinj ht0 htQ ξ hlo hwin r hr1 hrk' p hp
      hmbig I hI f N hf hfw
    -- `J` is a permutation of the ordering of `Iᶜ`
    have hJmem : ∀ k, J k ∈ Iᶜ := fun k => by
      rw [hI_def, compl_compl]; exact Finset.mem_image_of_mem J (Finset.mem_univ k)
    let σf : Fin (2 * r) → Fin (2 * r) := fun k => (Iᶜ.equivFin ⟨J k, hJmem k⟩).cast hI
    have hσ : ∀ k, compEmb I hI (σf k) = J k := by
      intro k
      simp [compEmb, σf]
    have hσinj : Function.Injective σf := fun k l h => hJinj (by rw [← hσ k, ← hσ l, h])
    let σ := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσinj)
    have hsub : ω.submatrix J J = (ω.submatrix (compEmb I hI) (compEmb I hI)).submatrix σ σ := by
      ext k l; simp [σ, hσ]
    have hpfJ : pf (ω.submatrix J J) =
        (Equiv.Perm.sign σ : ℤ) * pf (ω.submatrix (compEmb I hI) (compEmb I hI)) := by
      rw [hsub, pf_submatrix_perm (hωalt.submatrix _)]
    refine ⟨C ((Equiv.Perm.sign σ : ℤ) : ℂ) * H, ?_, fun k hk => ?_⟩
    · rw [mul_comm c0 W, mul_assoc, ← hpl J, hpfJ, map_mul, ← hHeq, RatFunc.algebraMap_C]
      simp only [RatFunc.C, RingHom.coe_comp, Function.comp_apply, map_intCast]
      ring
    · rw [coeff_C_mul] at hk
      exact hHw.coeff (right_ne_zero_of_mul hk)
  obtain ⟨y, hyne, hyw, a, hya⟩ := hsat p (2 * r) e B hBinj (fun v => (loW MM.T Q v).toNat)
    (fun v => (hiW MM.T Q v - 1).toNat) (c0 * W) (mul_ne_zero hc0 hW) hJ (by omega)
  refine ⟨y, hyne, fun v k hk => ?_, fun τ hτ => ?_⟩
  · obtain ⟨h1, h2⟩ := hyw v k hk
    have e1 := Int.toNat_of_nonneg (hlo v)
    constructor
    · have : ((loW MM.T Q v).toNat : ℤ) ≤ k := by exact_mod_cast h1
      omega
    · have h3 : (k : ℤ) ≤ ((hiW MM.T Q v - 1).toNat : ℤ) := by exact_mod_cast h2
      have h4 := Int.toNat_of_nonneg (show 0 ≤ hiW MM.T Q v - 1 by
        have := hwin v; have := hlo v; by_contra hc; push Not at hc
        -- `hi v = 0`: then `(hi − 1).toNat = 0` and `k = 0 ≤ hi − 1` fails only if `lo = hi = 0`
        have h0 : hiW MM.T Q v = 0 := by omega
        have := hwinN (listOf v) v rfl
        have hQe := hQ2 v
        have hc1 := Int.sub_one_lt_floor ((Q : ℝ) * MM.T.endOf v)
        have hc2 := Int.le_ceil ((Q : ℝ) * MM.T.startOf v)
        have hc3 : ((hiW MM.T Q v : ℤ) : ℝ) = 0 := by rw [h0]; simp
        have hc4 : (0 : ℝ) ≤ ((loW MM.T Q v : ℤ) : ℝ) := by exact_mod_cast hlo v
        simp only [hiW, loW] at hc3 hc4
        nlinarith [hpos v])
      omega
  · -- the section is in the kernel at every `τ ≠ 0`
    have hyK : ω *ᵥ (fun v => φ (y v)) = 0 := by
      rw [hya, mulVec_mulVec, hB, zero_mulVec]
    have hyP : omegaT MM.T Q Xf *ᵥ y = 0 := by
      funext i
      apply hinj
      rw [Pi.zero_apply, map_zero, RingHom.map_mulVec, omegaT_map, smul_mulVec]
      show (_ • (ω *ᵥ fun v => φ (y v))) i = 0
      rw [hyK, smul_zero, Pi.zero_apply]
    funext i
    have h1 := RingHom.map_mulVec (Polynomial.evalRingHom τ) (omegaT MM.T Q Xf) y i
    rw [hyP, Pi.zero_apply, map_zero, omegaT_eval MM.T Q Xf τ hτ, smul_mulVec, Pi.smul_apply,
      smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (pow_ne_zero _ hτ))

end Circle.S5c
