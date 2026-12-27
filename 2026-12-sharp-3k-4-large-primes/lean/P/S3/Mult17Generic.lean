import P.S3.Mult17Det
import P.S3.GridDet
import P.S3.OrbitCount

/-!
# S3/Mult17Generic — `InputsGeneric` (w2-a6.tex, Lemma `lem:w2-inputs`(a)–(b), used at l.766–768)

Source (Lemma w2-inputs(a)): `det G_i = T^{Σ B_α} Δ(T)` with `Δ(0) ≠ 0` and `deg Δ ≤ L_i`; `Δ` vanishes at the `L_i`
points `T_n` where the input sums vanish, so these zeros are simple. (b): a simple zero forces corank one, so
`G_i(T_n)ᵀ` has image `E_i`. Hence the response denominators `den_l(x(T_s, p))` are not identically zero in `p`.

Here, for the whole block diagonal matrix at once (`IK.NPoly`, columns divided by `T^{B_a}`):
* at `c = ζ^n` the vectors `w_l = (c^{B_a} [a ∈ l])_a`, for the lists `l` whose input sums vanish at `T_n`, lie in
  `ker N(c)` (`kerVec_mem`), and are independent (`card_cond_le`);
* `dim ker N(c) ≤ mult_c det N` (`Mult17Det.pow_finrank_ker_dvd_det`); `Σ_n mult ≤ deg det N ≤ Σ_l (N_l − m_l)`
  (column degrees, digits of an arc form an integer interval), and `Σ_{n<Q} #{l : vanishing at n} ≥ Σ_l (N_l − m_l)`;
  so `dim ker N(ζ^n)` is exactly the number of those lists (`finrank_ker_le`);
* at a point where all three input sums vanish, `p ↦ x(T_s, p)` therefore maps onto `E` (`exists_preimage`);
* with `IsLineResponse` (a point of `E` where every `den_l ≠ 0`): `rDen(s, l) ≠ 0` (`inputsGeneric_of`).
-/

open MvPolynomial Matrix Module Finset Circle
open scoped Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.M17

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (closed : Fin 3 → Bool)
  (hne : ∀ a, (T.digitsOfArc Q closed a).Nonempty)

local notation "ζ" => zeta Q

/-- number of digits of list `l` -/
def Ncard (l : Fin 3) : ℕ := (T.digitsOfList Q closed l).card

/-- number of arcs of list `l` -/
def mcount (_T : Trio m₁ m₂ m₃) (l : Fin 3) : ℕ := (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l).card

/-- the input sums of list `l` vanish at `T_n` by Lagrange interpolation (`IK.lsum_xAt_eq_zero`), and `l` has an arc -/
def Cond (n : ℕ) (l : Fin 3) : Prop :=
  (∃ a : Idx m₁ m₂ m₃, listOf a = l) ∧
    ∀ a' : Idx m₁ m₂ m₃, listOf a' = l → jIndex a' + n + 1 < Ncard T Q closed l

noncomputable instance (n : ℕ) : DecidablePred (Cond T Q closed n) := fun _ => Classical.dec _

/-- `N(c)` -/
def Nev (c : ℂ) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := (IK.NPoly T Q closed hne).map (Polynomial.eval c)

theorem zeta_zpow_ne_zero (s : ℕ) : (ζ ^ (s : ℤ)) ≠ 0 := zpow_ne_zero _ zeta_ne_zero'

/-- `g_{a'a}(T_s) = N_{a'a}(ζ^s) (ζ^s)^{B_a}` -/
theorem gAt_eq (s : ℕ) (a' a : Idx m₁ m₂ m₃) :
    T.gAt Q closed s a' a = Nev T Q closed hne (ζ ^ (s : ℤ)) a' a *
      (ζ ^ (s : ℤ)) ^ IK.firstDigit T Q closed hne a := by
  simp only [Trio.gAt, Nev, Matrix.map_apply, IK.NPoly]
  split_ifs with h
  · rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc,
      ← zpow_natCast, ← zpow_add₀ (zeta_zpow_ne_zero Q s)]
    have := IK.firstDigit_le T Q closed hne hu
    rw [Int.toNat_of_nonneg (by omega)]
    rw [show u - IK.firstDigit T Q closed hne a + IK.firstDigit T Q closed hne a = u by ring]
    ring
  · simp

/-- coefficient extraction from the vanishing input sums -/
theorem sum_gAt_eq_zero (n : ℕ) (l : Fin 3) (hc : Cond T Q closed n l) (a' : Idx m₁ m₂ m₃) :
    ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), T.gAt Q closed n a' a = 0 := by
  classical
  have h0 := IK.lsum_xAt_eq_zero T Q closed l n hc.2
  have h1 := congrArg (MvPolynomial.eval (Pi.single a' (1 : ℂ))) h0
  simp only [lsum, Trio.xAt, map_sum, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X, map_mul] at h1
  simpa [Pi.single_apply] using h1

/-- the kernel vector of list `l` -/
def kerVec (c : ℂ) (l : Fin 3) : Idx m₁ m₂ m₃ → ℂ := fun a =>
  if listOf a = l then c ^ IK.firstDigit T Q closed hne a else 0

theorem kerVec_mem (n : ℕ) (l : Fin 3) (hc : Cond T Q closed n l) :
    Nev T Q closed hne (ζ ^ (n : ℤ)) *ᵥ kerVec T Q closed hne (ζ ^ (n : ℤ)) l = 0 := by
  classical
  funext a'
  simp only [mulVec, dotProduct, kerVec, Pi.zero_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← sum_gAt_eq_zero T Q closed n l hc a']
  exact Finset.sum_congr rfl fun a _ => (gAt_eq T Q closed hne n a' a).symm

/-- the vanishing lists give independent kernel vectors -/
theorem card_cond_le (n : ℕ) :
    (univ.filter fun l => Cond T Q closed n l).card ≤
      finrank ℂ (LinearMap.ker (Nev T Q closed hne (ζ ^ (n : ℤ))).mulVecLin) := by
  classical
  set c := ζ ^ (n : ℤ)
  let ι := {l : Fin 3 // Cond T Q closed n l}
  let w : ι → Idx m₁ m₂ m₃ → ℂ := fun l => kerVec T Q closed hne c l.1
  have hli : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    obtain ⟨a, ha⟩ := l.2.1
    have := congrFun hg a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, kerVec] at this
    rw [Finset.sum_eq_single l] at this
    · rw [_root_.if_pos ha] at this
      exact (mul_eq_zero.1 this).resolve_right (zpow_ne_zero _ (zeta_zpow_ne_zero Q n))
    · intro l' _ hl'
      rw [_root_.if_neg]; · simp
      intro h; exact hl' (Subtype.ext (ha.symm.trans h).symm |>.symm ▸ rfl)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hle : Submodule.span ℂ (Set.range w) ≤ LinearMap.ker (Nev T Q closed hne c).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact kerVec_mem T Q closed hne n l.1 l.2
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli] at this
  rwa [Fintype.card_subtype] at this

include hne in
theorem NPoly_det_ne_zero : (IK.NPoly T Q closed hne).det ≠ 0 := by
  intro h
  apply IK.cMat_det_ne_zero T Q closed hne
  rw [← IK.NPoly_eval_zero]
  have e2 : ((IK.NPoly T Q closed hne).map (Polynomial.evalRingHom (0 : ℂ))).det =
      Polynomial.evalRingHom (0 : ℂ) (IK.NPoly T Q closed hne).det := (RingHom.map_det _ _).symm
  rw [e2, h, map_zero]

theorem finrank_ker_le_mult (c : ℂ) :
    finrank ℂ (LinearMap.ker (Nev T Q closed hne c).mulVecLin) ≤
      Polynomial.rootMultiplicity c (IK.NPoly T Q closed hne).det :=
  (Polynomial.le_rootMultiplicity_iff (NPoly_det_ne_zero T Q closed hne)).2
    (pow_finrank_ker_dvd_det _ c)

/-! ## degree of `det N` -/

/-- the digits of an arc form an integer interval -/
theorem digit_interval {a : Idx m₁ m₂ m₃} {u v w : ℤ} (hu : u ∈ T.digitsOfArc Q closed a)
    (hw : w ∈ T.digitsOfArc Q closed a) (h1 : u ≤ v) (h2 : v ≤ w) : v ∈ T.digitsOfArc Q closed a := by
  unfold Trio.digitsOfArc at *
  split_ifs at * with h
  · rw [Finset.mem_Icc] at *; omega
  · rw [Finset.mem_Ioo] at *; omega

theorem toNat_le_card {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q closed a) :
    (u - IK.firstDigit T Q closed hne a).toNat ≤ (T.digitsOfArc Q closed a).card - 1 := by
  have hB := IK.firstDigit_mem T Q closed hne a
  have hBu := IK.firstDigit_le T Q closed hne hu
  have hsub : Finset.Icc (IK.firstDigit T Q closed hne a) u ⊆ T.digitsOfArc Q closed a := fun v hv => by
    rw [Finset.mem_Icc] at hv; exact digit_interval T Q closed hB hu hv.1 hv.2
  have := Finset.card_le_card hsub
  rw [Int.card_Icc] at this
  omega

theorem natDegree_NPoly_le (a' a : Idx m₁ m₂ m₃) :
    (IK.NPoly T Q closed hne a' a).natDegree ≤ (T.digitsOfArc Q closed a).card - 1 := by
  simp only [IK.NPoly]
  split_ifs
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (toNat_le_card T Q closed hne hu)
  · simp

theorem card_digitsOfList_eq (l : Fin 3) :
    Ncard T Q closed l = ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (T.digitsOfArc Q closed a).card := by
  unfold Ncard Trio.digitsOfList
  rw [Finset.card_biUnion (IK.digits_disjoint T Q closed l)]

include hne in
theorem sum_card_sub (l : Fin 3) :
    ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), ((T.digitsOfArc Q closed a).card - 1) =
      Ncard T Q closed l - mcount T l := by
  have h : ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), ((T.digitsOfArc Q closed a).card - 1) +
      mcount T l = Ncard T Q closed l := by
    rw [card_digitsOfList_eq, mcount, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (Finset.card_pos.2 (hne a))
  omega

theorem natDegree_det_le' :
    (IK.NPoly T Q closed hne).det.natDegree ≤ ∑ l : Fin 3, (Ncard T Q closed l - mcount T l) := by
  refine (natDegree_det_le _ _ (natDegree_NPoly_le T Q closed hne)).trans (le_of_eq ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (g := listOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun l _ => sum_card_sub T Q closed hne l

/-! ## counting -/

theorem zeta_pow_injOn : Set.InjOn (fun n : ℕ => ζ ^ (n : ℤ)) (Finset.range Q) := by
  intro n hn n' hn' h
  simp only [Finset.coe_range, Set.mem_Iio] at hn hn'
  have h1 : ζ ^ ((n : ℤ) - n') = 1 := by
    rw [zpow_sub₀ zeta_ne_zero']; simp only at h; rw [h, div_self (zpow_ne_zero _ zeta_ne_zero')]
  have hd := (zeta_zpow_eq_one_iff _).1 h1
  have : |(n : ℤ) - n'| < Q := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd this
  omega

theorem Ncard_le (l : Fin 3) : Ncard T Q closed l ≤ Q := by
  unfold Ncard
  have hinj : Set.InjOn (fun u : ℤ => (u % (Q : ℤ)).toNat) (T.digitsOfList Q closed l) := by
    intro u hu u' hu' h
    have hQ : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    simp only at h
    have e : u % Q = u' % Q := by
      have h1 := Int.emod_nonneg u hQ.ne'; have h2 := Int.emod_nonneg u' hQ.ne'; omega
    apply IK.zeta_injOn T Q closed l hu hu'
    simp only
    have hd : (Q : ℤ) ∣ u - u' := Int.ModEq.dvd e.symm
    have : ζ ^ (u - u') = 1 := (zeta_zpow_eq_one_iff _).2 hd
    rw [zpow_sub₀ zeta_ne_zero', div_eq_one_iff_eq (zpow_ne_zero _ zeta_ne_zero')] at this
    exact this
  have hmaps : ∀ u ∈ T.digitsOfList Q closed l, (fun u : ℤ => (u % (Q : ℤ)).toNat) u ∈ Finset.range Q := by
    intro u _
    show (u % (Q : ℤ)).toNat ∈ Finset.range Q
    rw [Finset.mem_range]
    have hQ : (0 : ℤ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have := Int.emod_lt_of_pos u hQ; have := Int.emod_nonneg u hQ.ne'; omega
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_range] at this

theorem jIndex_lt (a : Idx m₁ m₂ m₃) : jIndex a < mcount T (listOf a) := by
  obtain ⟨s0, s1, s2⟩ := IK.sum_filter_list (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (M := ℕ) (fun _ => 1)
  rcases a with i | i | i
  · change i.val < (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = 0).card
    rw [Finset.card_eq_sum_ones, s0]; simp
  · change i.val < (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = 1).card
    rw [Finset.card_eq_sum_ones, s1]; simp
  · change i.val < (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = 2).card
    rw [Finset.card_eq_sum_ones, s2]; simp

theorem cond_of_lt (n : ℕ) (l : Fin 3) (hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (h : n + mcount T l < Ncard T Q closed l) : Cond T Q closed n l := by
  refine ⟨hl, fun a' ha' => ?_⟩
  have := jIndex_lt T a'
  rw [ha'] at this
  omega

theorem sum_card_cond_ge :
    ∑ l : Fin 3, (Ncard T Q closed l - mcount T l) ≤
      ∑ n ∈ Finset.range Q, (univ.filter fun l => Cond T Q closed n l).card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l
  · calc Ncard T Q closed l - mcount T l = ∑ n ∈ Finset.range (Ncard T Q closed l - mcount T l), 1 := by simp
      _ ≤ ∑ n ∈ Finset.range Q, if Cond T Q closed n l then 1 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        rw [Finset.mem_range] at hn
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := Ncard_le T Q closed l; omega, cond_of_lt T Q closed n l hl (by omega)⟩
  · have : mcount T l = 0 := by
      rw [mcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun a _ h => hl ⟨a, h⟩
    have h2 : Ncard T Q closed l = 0 := by
      rw [card_digitsOfList_eq]
      refine Finset.sum_eq_zero fun a ha => absurd ⟨a, (Finset.mem_filter.1 ha).2⟩ hl
    rw [h2, Nat.zero_sub]; exact Nat.zero_le _

/-- **the kernel of `N(ζ^n)` is spanned by the vectors of the vanishing lists** (dimension count) -/
theorem finrank_ker_le (n : ℕ) (hn : n < Q) :
    finrank ℂ (LinearMap.ker (Nev T Q closed hne (ζ ^ (n : ℤ))).mulVecLin) ≤
      (univ.filter fun l => Cond T Q closed n l).card := by
  have hba : ∀ n, (univ.filter fun l => Cond T Q closed n l).card ≤
      finrank ℂ (LinearMap.ker (Nev T Q closed hne (ζ ^ (n : ℤ))).mulVecLin) :=
    fun n => card_cond_le T Q closed hne n
  have hsum : ∑ n ∈ Finset.range Q, finrank ℂ (LinearMap.ker (Nev T Q closed hne (ζ ^ (n : ℤ))).mulVecLin) ≤
      ∑ n ∈ Finset.range Q, (univ.filter fun l => Cond T Q closed n l).card := by
    calc ∑ n ∈ Finset.range Q, finrank ℂ (LinearMap.ker (Nev T Q closed hne (ζ ^ (n : ℤ))).mulVecLin)
        ≤ ∑ n ∈ Finset.range Q, Polynomial.rootMultiplicity (ζ ^ (n : ℤ)) (IK.NPoly T Q closed hne).det :=
          Finset.sum_le_sum fun n _ => finrank_ker_le_mult T Q closed hne _
      _ = ∑ c ∈ (Finset.range Q).image (fun n : ℕ => ζ ^ (n : ℤ)),
            Polynomial.rootMultiplicity c (IK.NPoly T Q closed hne).det :=
          (Finset.sum_image (f := fun c => Polynomial.rootMultiplicity c (IK.NPoly T Q closed hne).det)
            (zeta_pow_injOn Q)).symm
      _ ≤ (IK.NPoly T Q closed hne).det.natDegree := sum_rootMultiplicity_le _ _
      _ ≤ ∑ l : Fin 3, (Ncard T Q closed l - mcount T l) := natDegree_det_le' T Q closed hne
      _ ≤ ∑ n ∈ Finset.range Q, (univ.filter fun l => Cond T Q closed n l).card := sum_card_cond_ge T Q closed
  by_contra hlt
  rw [not_le] at hlt
  have := Finset.sum_lt_sum (fun i _ => hba i) ⟨n, Finset.mem_range.2 hn, hlt⟩
  omega

/-! ## the input family maps onto `E` -/

/-- the list sums -/
def listSums : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.pi fun l => ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), LinearMap.proj a

theorem listSums_apply (w : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) :
    listSums w l = ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), w a := by
  simp [listSums]

theorem listSums_surjective (hl : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    Function.Surjective (listSums (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
  classical
  choose al hal using hl
  intro t
  refine ⟨fun a => if a = al (listOf a) then t (listOf a) else 0, funext fun l => ?_⟩
  rw [listSums_apply, Finset.sum_eq_single (al l)]
  · rw [hal l]; simp
  · intro a ha hne'
    rw [(Finset.mem_filter.1 ha).2, if_neg hne']
  · intro h; exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hal l⟩)).elim

theorem finrank_ker_listSums (hl : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    finrank ℂ (LinearMap.ker (listSums (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))) + 3 =
      Fintype.card (Idx m₁ m₂ m₃) := by
  have h := LinearMap.finrank_range_add_finrank_ker (listSums (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
  rw [LinearMap.range_eq_top.2 (listSums_surjective hl), finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- `x(T_s, p) = G(T_s)ᵀ p` -/
theorem eval_xAt (s : ℕ) (p : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    MvPolynomial.eval p (T.xAt Q closed s a) =
      ((Matrix.of fun a' a => T.gAt Q closed s a' a)ᵀ *ᵥ p) a := by
  simp [Trio.xAt, mulVec, dotProduct]

include hne in
/-- **Lemma w2-inputs(b)**: where all three input sums vanish, `p ↦ x(T_s, p)` maps onto `E` -/
theorem exists_preimage (s : ℕ) (hall : ∀ l, Cond T Q closed s l) (w : Idx m₁ m₂ m₃ → ℂ)
    (hw : ∀ l, ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), w a = 0) :
    ∃ p : Idx m₁ m₂ m₃ → ℂ, ∀ a, MvPolynomial.eval p (T.xAt Q closed s a) = w a := by
  classical
  have hsQ : s < Q := by
    obtain ⟨a, ha⟩ := (hall 0).1
    have h1 := (hall 0).2 a ha
    have h2 := Ncard_le T Q closed 0
    omega
  set c := ζ ^ (s : ℤ) with hc
  set G : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := Matrix.of fun a' a => T.gAt Q closed s a' a
  have hG : G = Nev T Q closed hne c * diagonal (fun a => c ^ IK.firstDigit T Q closed hne a) := by
    ext a' a
    rw [Matrix.mul_diagonal]
    exact gAt_eq T Q closed hne s a' a
  have hdu : IsUnit (diagonal (fun a => c ^ IK.firstDigit T Q closed hne a)).det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (zeta_zpow_ne_zero Q s))
  have hrank : Gᵀ.rank = Fintype.card (Idx m₁ m₂ m₃) -
      finrank ℂ (LinearMap.ker (Nev T Q closed hne c).mulVecLin) := by
    rw [rank_transpose, hG, rank_mul_eq_left_of_isUnit_det _ _ hdu, ← finrank_range_mulVecLin]
    have := LinearMap.finrank_range_add_finrank_ker (Nev T Q closed hne c).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  have hker := finrank_ker_le T Q closed hne s hsQ
  rw [← hc] at hker
  rw [Finset.filter_true_of_mem (fun l _ => hall l), Finset.card_univ, Fintype.card_fin] at hker
  have hl : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l := fun l => (hall l).1
  have hE := finrank_ker_listSums hl
  have hle : LinearMap.range Gᵀ.mulVecLin ≤ LinearMap.ker (listSums (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.mem_ker]
    funext l
    rw [listSums_apply, Pi.zero_apply]
    have h0 := congrArg (MvPolynomial.eval p) (IK.lsum_xAt_eq_zero T Q closed l s (hall l).2)
    simp only [lsum, map_sum, map_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [eval_xAt]; rfl
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_range_mulVecLin, hrank]; omega)
  have hwmem : w ∈ LinearMap.ker (listSums (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
    rw [LinearMap.mem_ker]; funext l; rw [listSums_apply, hw l, Pi.zero_apply]
  rw [← heq] at hwmem
  obtain ⟨p, hp⟩ := hwmem
  exact ⟨p, fun a => by rw [eval_xAt]; exact congrFun hp a⟩

/-! ## response denominators -/

theorem sum_projE' (x : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) (hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), projE' x a = 0 := by
  have hc : ((univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l).card : ℂ) ≠ 0 := by
    obtain ⟨a, ha⟩ := hl
    exact Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩).ne'
  rw [Finset.sum_congr rfl fun a ha => by rw [projE', (Finset.mem_filter.1 ha).2], Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc, sub_self]

theorem eval_aeval' (p : Idx m₁ m₂ m₃ → ℂ) (f : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (q : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    MvPolynomial.eval p (aeval f q) = MvPolynomial.eval (fun i => MvPolynomial.eval p (f i)) q := by
  rw [aeval_eq_bind₁]; exact eval₂Hom_bind₁ _ _ _ _

include hne in
/-- **the response denominators are not identically zero** where all three input sums vanish -/
theorem rDen_ne_zero (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) (s : ℕ)
    (hall : ∀ l, Cond T Q closed s l) (l : Fin 3) : T.rDen Rsp Q closed s l ≠ 0 := by
  obtain ⟨g, hg0, hg⟩ := hR
  obtain ⟨xp, hxp⟩ : ∃ xp, MvPolynomial.eval xp g ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (MvPolynomial.funext fun xp => by rw [h xp, map_zero])
  have hden := (hg xp hxp).1 l
  set v := projE' (fun a => xp (Sum.inl a))
  obtain ⟨p, hp⟩ := exists_preimage T Q closed hne s hall v fun l' => sum_projE' _ l' (hall l').1
  intro h0
  have := congrArg (MvPolynomial.eval p) h0
  rw [Trio.rDen, eval_aeval', map_zero] at this
  have hv : (fun i => MvPolynomial.eval p (T.xAt Q closed s i)) = v := funext hp
  rw [hv] at this
  exact hden this

/-- in the band `1 ≤ s ≤ ⌊aQ⌋ − L` all three input sums vanish (the arithmetic of `IK.inputs_vanish`) -/
theorem cond_of_band (hQ : IK.QInt T Q) (hbal : T.Balanced) (hcnt : 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ m₃) {L : ℕ}
    (hL : 2 * m₃ + 1 ≤ L) {n : ℕ} (hn : n ∈ Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L)) (l : Fin 3) :
    Cond T Q IK.cl n l := by
  refine ⟨?_, fun a' ha' => ?_⟩
  · fin_cases l
    exacts [⟨Sum.inl ⟨0, by omega⟩, rfl⟩, ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩,
      ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩]
  show _ < (T.digitsOfList Q IK.cl l).card
  rw [Finset.mem_Icc] at hn
  have hn1 : (n : ℝ) + L ≤ T.A.mass * Q := by
    have h1 : n + L ≤ ⌊T.A.mass * Q⌋₊ := by omega
    have h2 : (⌊T.A.mass * Q⌋₊ : ℝ) ≤ T.A.mass * Q :=
      Nat.floor_le (mul_nonneg (Finset.sum_nonneg fun i _ => (T.A.width_pos i).le) (Nat.cast_nonneg _))
    have : ((n + L : ℕ) : ℝ) ≤ ⌊T.A.mass * Q⌋₊ := by exact_mod_cast h1
    push_cast at this; linarith
  have hL' : (2 * m₃ + 1 : ℝ) ≤ L := by exact_mod_cast hL
  have hcard := IK.card_digitsOfList T Q hQ l
  obtain ⟨s0, s1, s2⟩ := IK.sum_filter_list (M := ℝ) (fun a : Idx m₁ m₂ m₃ =>
    Q * (T.endOf a - T.startOf a) + (if IK.cl l then 1 else -1))
  obtain ⟨hab, hbc⟩ := hbal
  suffices hR : ((jIndex a' + n + 1 : ℕ) : ℝ) < ((T.digitsOfList Q IK.cl l).card : ℝ) by exact_mod_cast hR
  rw [hcard]
  push_cast
  rcases a' with i | i | i <;> simp only [listOf] at ha' <;> subst ha'
  · rw [s0]
    simp only [Trio.endOf, Trio.startOf, jIndex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show IK.cl 0 = true from rfl, if_pos rfl]
    have hi : (i.val : ℝ) + 1 ≤ m₁ := by exact_mod_cast i.isLt
    have : ∑ x : Fin m₁, (T.A.e x - T.A.b x) = T.A.mass := rfl
    rw [this]; nlinarith
  · rw [s1]
    simp only [Trio.endOf, Trio.startOf, jIndex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show IK.cl 1 = true from rfl, if_pos rfl]
    have hi : (i.val : ℝ) + 1 ≤ m₂ := by exact_mod_cast i.isLt
    have : ∑ x : Fin m₂, (T.B.e x - T.B.b x) = T.B.mass := rfl
    rw [this, ← hab]; nlinarith
  · rw [s2]
    simp only [Trio.endOf, Trio.startOf, jIndex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show IK.cl 2 = false from rfl, if_neg (by decide)]
    have hi : (i.val : ℝ) + 1 ≤ m₃ := by exact_mod_cast i.isLt
    have : ∑ x : Fin m₃, (T.C.e x - T.C.b x) = T.C.mass := rfl
    rw [this, ← hbc, ← hab]; nlinarith

end S3.M17

namespace S3.Orb

/-- **`InputsGeneric` PROVED** (Lemma w2-inputs(a)–(b) with `IsLineResponse`), for every band `L ≥ 2m₃ + 1` -/
theorem inputsGeneric_of {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (L : ℕ)
    (hL : 2 * m₃ + 1 ≤ L) : InputsGeneric MM S3 L := by
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  obtain ⟨Q₂, hQ₂⟩ := exists_big MM.T
  refine ⟨D, Q₂, hD, fun Q _ hQ hA => ?_⟩
  have hQint := hDQ Q hA.2
  have hne := digits_nonempty MM.T Q IK.cl hQint (hQ₂ Q hQ)
  have hcnt : 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ m₃ := ⟨by have := MM.counts.1; omega,
    by have := MM.counts.2.1; omega, by have := MM.counts.2.2; omega⟩
  refine Finset.prod_ne_zero_iff.2 fun s hs => Finset.prod_ne_zero_iff.2 fun l _ => ?_
  exact M17.rDen_ne_zero MM.T Q IK.cl hne S3.Rsp S3.hR s
    (fun l' => M17.cond_of_band MM.T Q hQint MM.balanced hcnt hL hs l') l

/-- **B3.11 rests on (O) alone**: `OutputsInput` from the rank clause of (O) for some band `L ≥ 2m₃ + 1` -/
theorem outputsInput_of
    (hO : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T),
      ∃ L, 2 * m₃ + 1 ≤ L ∧ OutputsHyp MM S3 L) : OutputsInput := by
  intro m₁ m₂ m₃ MM S3
  obtain ⟨L, hL, h⟩ := hO MM S3
  exact ⟨L, hL, h, inputsGeneric_of MM S3 L hL⟩

end S3.Orb
