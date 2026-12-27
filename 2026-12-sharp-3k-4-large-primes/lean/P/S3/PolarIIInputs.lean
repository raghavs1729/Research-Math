import P.S3.PolarIIVdm

/-!
# S3/PolarIIInputs — the input matrices `G_l(T)` (Lemma `lem:w2-inputs`(a),(b))

Source: w2-a6.tex, Lemma `lem:w2-inputs`, l.672–725. In the encoding (PositivePlane.lean) the input of arc `a` is
`x_a(T,p) = Σ_{a'} p_{a'} Σ_{u ∈ digits a} ζ^{j(a')u} T^u / D'(u)`; per list `l` this is `G_l(T)ᵀ p` with
`G_l(T)_{a'a} = Σ_u γ(a',a,u) T^u` (`Gx`). Proved here:
* `det_Gx`: `det G_l(x) = x^{Σ B_a} Δ_l(x)` with `Δ_l ∈ ℂ[X]` (`Del`), `Δ_l(0) ≠ 0` (Vandermonde at the first digits),
  `deg Δ_l ≤ Σ (E_a − B_a) = N_l − m_l`;
* `Del_roots`: `Δ_l(ζ^s) = 0` whenever `s + m_l < N_l` (the input sums vanish there, `lsum_xAt_eq_zero`);
* `Del_simple`: for such `n`, `Δ_l = (X − ζ^n) Δ'` with `Δ'(ζ^n) ≠ 0` (a simple zero).
(Lean's `G` is the source's `G(qT)`; its zeros are `ζ^s`, `0 ≤ s < N_l − m_l`.)
-/

open MvPolynomial Circle Finset

noncomputable section

namespace S3.PII

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- the arcs of list `l` -/
abbrev Al (m₁ m₂ m₃ : ℕ) (l : Fin 3) := {a : Idx m₁ m₂ m₃ // listOf a = l}

/-- first and last digit of an arc -/
def Bd (a : Idx m₁ m₂ m₃) : ℤ :=
  if IK.cl (listOf a) then ⌈(Q : ℝ) * T.startOf a⌉ else ⌊(Q : ℝ) * T.startOf a⌋ + 1
def Ed (a : Idx m₁ m₂ m₃) : ℤ :=
  if IK.cl (listOf a) then ⌊(Q : ℝ) * T.endOf a⌋ else ⌈(Q : ℝ) * T.endOf a⌉ - 1

theorem digits_Icc (a : Idx m₁ m₂ m₃) : T.digitsOfArc Q IK.cl a = Icc (Bd T Q a) (Ed T Q a) := by
  unfold Trio.digitsOfArc Bd Ed
  split_ifs
  · rfl
  · exact Ioo_eq_Icc' _ _

/-- the coefficient `γ(a', a, u) = ζ^{j(a')u} / D'_l(u)` -/
def gam (a' a : Idx m₁ m₂ m₃) (u : ℤ) : ℂ :=
  zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q IK.cl (listOf a) u

/-- `G_l(x)` over a field `K ⊇ ℂ` -/
def Gx {K : Type*} [Field K] [Algebra ℂ K] (x : K) (l : Fin 3) : Matrix (Al m₁ m₂ m₃ l) (Al m₁ m₂ m₃ l) K :=
  fun a' a => ∑ u ∈ T.digitsOfArc Q IK.cl a.1, algebraMap ℂ K (gam T Q a'.1 a.1 u) * x ^ u

/-- the polynomial matrix `G_l(X) diag(X^{-B_a})` -/
def P0 (l : Fin 3) : Matrix (Al m₁ m₂ m₃ l) (Al m₁ m₂ m₃ l) (Polynomial ℂ) :=
  fun a' a => ∑ u ∈ T.digitsOfArc Q IK.cl a.1,
    Polynomial.C (gam T Q a'.1 a.1 u) * Polynomial.X ^ (u - Bd T Q a.1).toNat

/-- `Δ_l` -/
def Del (l : Fin 3) : Polynomial ℂ := (P0 T Q l).det

theorem det_Gx {K : Type*} [Field K] [Algebra ℂ K] {x : K} (hx : x ≠ 0) (l : Fin 3) :
    (Gx T Q x l).det = (∏ a : Al m₁ m₂ m₃ l, x ^ Bd T Q a.1) * Polynomial.aeval x (Del T Q l) := by
  have e : Gx T Q x l = ((Polynomial.aeval x).toRingHom.mapMatrix (P0 T Q l)) *
      Matrix.diagonal fun a => x ^ Bd T Q a.1 := by
    ext a' a
    simp only [Gx, P0, Matrix.mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [digits_Icc, mem_Icc] at hu
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hx, Int.toNat_of_nonneg (by omega), sub_add_cancel]
  rw [e, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, mul_comm]
  rfl

/-! ## arcs of a list and their positions -/

theorem arcs_enum (l : Fin 3) : ∃ (n : ℕ) (f : Fin n → Al m₁ m₂ m₃ l), Function.Bijective f ∧
    ∀ i, jIndex (f i).1 = i.val := by
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
  rcases hl with rfl | rfl | rfl
  · refine ⟨m₁, fun i => ⟨Sum.inl i, rfl⟩, ⟨fun i j h => by have := congrArg Subtype.val h; simpa using this, ?_⟩, fun i => rfl⟩
    rintro ⟨a, ha⟩
    rcases a with i | i | i
    · exact ⟨i, rfl⟩
    · simp [listOf] at ha
    · simp [listOf] at ha
  · refine ⟨m₂, fun i => ⟨Sum.inr (Sum.inl i), rfl⟩, ⟨fun i j h => by have := congrArg Subtype.val h; simpa using this, ?_⟩, fun i => rfl⟩
    rintro ⟨a, ha⟩
    rcases a with i | i | i
    · simp [listOf] at ha
    · exact ⟨i, rfl⟩
    · simp [listOf] at ha
  · refine ⟨m₃, fun i => ⟨Sum.inr (Sum.inr i), rfl⟩, ⟨fun i j h => by have := congrArg Subtype.val h; simpa using this, ?_⟩, fun i => rfl⟩
    rintro ⟨a, ha⟩
    rcases a with i | i | i
    · simp [listOf] at ha
    · simp [listOf] at ha
    · exact ⟨i, rfl⟩

theorem jIndex_lt_card {l : Fin 3} (a : Al m₁ m₂ m₃ l) : jIndex a.1 < Fintype.card (Al m₁ m₂ m₃ l) := by
  obtain ⟨n, f, hf, hj⟩ := arcs_enum (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l
  obtain ⟨i, rfl⟩ := hf.2 a
  rw [hj, ← Fintype.card_of_bijective hf, Fintype.card_fin]; exact i.2

theorem exists_jIndex {l : Fin 3} {k : ℕ} (hk : k < Fintype.card (Al m₁ m₂ m₃ l)) :
    ∃ a : Al m₁ m₂ m₃ l, jIndex a.1 = k := by
  obtain ⟨n, f, hf, hj⟩ := arcs_enum (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l
  rw [← Fintype.card_of_bijective hf, Fintype.card_fin] at hk
  exact ⟨f ⟨k, hk⟩, hj _⟩

theorem jIndex_inj {l : Fin 3} {a b : Al m₁ m₂ m₃ l} (h : jIndex a.1 = jIndex b.1) : a = b := by
  obtain ⟨n, f, hf, hj⟩ := arcs_enum (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l
  obtain ⟨i, rfl⟩ := hf.2 a
  obtain ⟨j, rfl⟩ := hf.2 b
  rw [hj, hj] at h
  rw [Fin.ext h]

/-! ## `Δ_l(0) ≠ 0` -/

theorem vdm_aux_mem {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q IK.cl a) :
    u ∈ T.digitsOfList Q IK.cl (listOf a) := mem_digitsOfList_of hu

theorem Dprime_ne_zero {l : Fin 3} {u : ℤ} (hu : u ∈ T.digitsOfList Q IK.cl l) : T.Dprime Q IK.cl l u ≠ 0 := by
  rw [Trio.Dprime, prod_ne_zero_iff]
  intro u' hu' h
  rw [sub_eq_zero] at h
  exact (ne_of_mem_erase hu') (IK.zeta_injOn T Q IK.cl l hu (mem_of_mem_erase hu') h).symm

theorem Bd_mem {a : Idx m₁ m₂ m₃} (hne : (T.digitsOfArc Q IK.cl a).Nonempty) :
    Bd T Q a ∈ T.digitsOfArc Q IK.cl a := by
  rw [digits_Icc] at hne ⊢
  obtain ⟨u, hu⟩ := hne
  rw [mem_Icc] at hu ⊢; omega

theorem P0_eval_zero (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) (l : Fin 3) (a' a : Al m₁ m₂ m₃ l) :
    (P0 T Q l a' a).eval 0 = gam T Q a'.1 a.1 (Bd T Q a.1) := by
  rw [P0, Polynomial.eval_finsetSum, sum_eq_single (Bd T Q a.1)]
  · simp
  · intro u hu hne'
    rw [digits_Icc, mem_Icc] at hu
    have : (u - Bd T Q a.1).toNat ≠ 0 := by omega
    simp [Polynomial.eval_pow, zero_pow this]
  · intro h; exact absurd (Bd_mem T Q (hne a.1)) h

theorem Del_eval_zero (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) (l : Fin 3) : (Del T Q l).eval 0 ≠ 0 := by
  classical
  rw [Del, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hc0
  -- `Σ_a ζ^{j(a') B_a} c_a / D'(B_a) = 0` for all `a'`
  have hD : ∀ a : Al m₁ m₂ m₃ l, T.Dprime Q IK.cl l (Bd T Q a.1) ≠ 0 := fun a => by
    have := Dprime_ne_zero T Q (l := l) (u := Bd T Q a.1)
      (by have := vdm_aux_mem T Q (Bd_mem T Q (hne a.1)); rwa [a.2] at this)
    exact this
  have key : ∀ a : Al m₁ m₂ m₃ l, c a / T.Dprime Q IK.cl l (Bd T Q a.1) = 0 := by
    have := vdm_zero (Finset.univ : Finset (Al m₁ m₂ m₃ l)) (fun a => zeta Q ^ Bd T Q a.1)
      (by
        intro a _ b _ h
        have hb := IK.zeta_injOn T Q IK.cl l (by have := vdm_aux_mem T Q (Bd_mem T Q (hne a.1)); rwa [a.2] at this)
          (by have := vdm_aux_mem T Q (Bd_mem T Q (hne b.1)); rwa [b.2] at this) h
        by_contra hab
        have hab' : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
        have hd := IK.digits_disjoint T Q IK.cl l (by simp [a.2]) (by simp [b.2]) hab'
        exact Finset.disjoint_left.1 hd (Bd_mem T Q (hne a.1)) (hb ▸ Bd_mem T Q (hne b.1)))
      (fun a _ => zpow_ne_zero _ zeta_ne_zero')
      (fun a => c a / T.Dprime Q IK.cl l (Bd T Q a.1) / zeta Q ^ Bd T Q a.1)
      (by
        intro k hk
        rw [card_univ] at hk
        obtain ⟨a', ha'⟩ := exists_jIndex hk
        have := congrFun hc a'
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Polynomial.coe_evalRingHom,
          P0_eval_zero T Q hne, Pi.zero_apply, gam, a'.2] at this
        rw [← this]
        refine sum_congr rfl fun a _ => ?_
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom, P0_eval_zero T Q hne, gam, ha',
          a.2, Algebra.algebraMap_self, RingHom.id_apply]
        have hz : zeta Q ^ Bd T Q a.1 ≠ 0 := zpow_ne_zero _ zeta_ne_zero'
        rw [show zeta Q ^ ((k : ℤ) * Bd T Q a.1) = (zeta Q ^ Bd T Q a.1) ^ k by
          rw [← zpow_natCast, ← zpow_mul, mul_comm]]
        field_simp
        ring)
    intro a
    have h1 := this a (mem_univ _)
    rwa [div_eq_zero_iff, or_iff_left (zpow_ne_zero _ zeta_ne_zero')] at h1
  funext a
  have := key a
  rwa [div_eq_zero_iff, or_iff_left (hD a)] at this

/-! ## degree and zeros of `Δ_l` -/

theorem natDegree_P0_le (l : Fin 3) (a' a : Al m₁ m₂ m₃ l) :
    (P0 T Q l a' a).natDegree ≤ (Ed T Q a.1 - Bd T Q a.1).toNat := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u hu => ?_
  rw [digits_Icc, mem_Icc] at hu
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

theorem natDegree_Del_le (l : Fin 3) :
    (Del T Q l).natDegree ≤ ∑ a : Al m₁ m₂ m₃ l, (Ed T Q a.1 - Bd T Q a.1).toNat := by
  classical
  rw [Del, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun g _ => ?_
  calc (Equiv.Perm.sign g • ∏ i, P0 T Q l (g i) i).natDegree ≤ (∏ i, P0 T Q l (g i) i).natDegree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with sg | sg
        · rw [sg, one_smul]
        · rw [sg, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
    _ ≤ ∑ i, (P0 T Q l (g i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => natDegree_P0_le T Q l (g i) i

/-- `N_l = Σ (E_a − B_a) + m_l` -/
theorem card_digitsOfList_eq (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) (l : Fin 3) :
    (T.digitsOfList Q IK.cl l).card =
      ∑ a : Al m₁ m₂ m₃ l, (Ed T Q a.1 - Bd T Q a.1).toNat + Fintype.card (Al m₁ m₂ m₃ l) := by
  classical
  unfold Trio.digitsOfList
  rw [card_biUnion (IK.digits_disjoint T Q IK.cl l)]
  rw [Finset.sum_subtype (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l) (p := fun a => listOf a = l)
    (by simp) (fun a => (T.digitsOfArc Q IK.cl a).card)]
  rw [Fintype.card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [digits_Icc, Int.card_Icc]
  have := hne a.1
  rw [digits_Icc] at this
  obtain ⟨u, hu⟩ := this
  rw [mem_Icc] at hu
  omega

/-- the column sums of `G_l(ζ^s)` vanish (input sums, `lsum_xAt_eq_zero`) -/
theorem Gx_mulVec_one {l : Fin 3} {s : ℕ}
    (hs : ∀ a' : Idx m₁ m₂ m₃, listOf a' = l → jIndex a' + s + 1 < (T.digitsOfList Q IK.cl l).card) :
    (Gx T Q (zeta Q ^ s : ℂ) l).mulVec (fun _ => 1) = 0 := by
  classical
  have h0 := IK.lsum_xAt_eq_zero T Q IK.cl l s hs
  funext a'
  have h1 := congrArg (fun p : MvPolynomial (Idx m₁ m₂ m₃) ℂ => p.coeff (Finsupp.single a'.1 1)) h0
  simp only [lsum, Trio.xAt, coeff_sum, coeff_C_mul, coeff_X] at h1
  rw [show (0 : MvPolynomial (Idx m₁ m₂ m₃) ℂ).coeff (Finsupp.single a'.1 1) = 0 from rfl] at h1
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [← h1]
  rw [Finset.sum_subtype (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l) (p := fun a => listOf a = l)
    (by simp)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a'.1]
  · rw [if_pos rfl, mul_one, Trio.gAt, if_pos (a'.2.trans a.2.symm), Gx]
    refine sum_congr rfl fun u _ => ?_
    rw [gam, Algebra.algebraMap_self, RingHom.id_apply, a.2]
    rw [show (zeta Q ^ s) ^ u = (zeta Q ^ (s : ℤ)) ^ u by rw [zpow_natCast]]
    ring
  · intro b _ hb
    rw [if_neg (fun h => hb (Finsupp.single_left_injective one_ne_zero h).symm), mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem Del_root (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) {l : Fin 3} {s : ℕ}
    (hs : s + Fintype.card (Al m₁ m₂ m₃ l) < (T.digitsOfList Q IK.cl l).card) :
    (Del T Q l).eval (zeta Q ^ s) = 0 := by
  have hs' : ∀ a' : Idx m₁ m₂ m₃, listOf a' = l → jIndex a' + s + 1 < (T.digitsOfList Q IK.cl l).card := by
    intro a' ha'
    have h1 : jIndex a' < Fintype.card (Al m₁ m₂ m₃ l) := jIndex_lt_card (⟨a', ha'⟩ : Al m₁ m₂ m₃ l)
    omega
  have hpos : 0 < Fintype.card (Al m₁ m₂ m₃ l) := by
    by_contra h0
    push Not at h0
    have h0' : Fintype.card (Al m₁ m₂ m₃ l) = 0 := by omega
    have hc := card_digitsOfList_eq T Q hne l
    haveI : IsEmpty (Al m₁ m₂ m₃ l) := Fintype.card_eq_zero_iff.1 h0'
    rw [h0', add_zero, Finset.univ_eq_empty, Finset.sum_empty] at hc
    omega
  obtain ⟨a₁⟩ := Fintype.card_pos_iff.1 hpos
  have hdet : (Gx T Q (zeta Q ^ s : ℂ) l).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun _ => 1, fun h => one_ne_zero (congrFun h a₁), Gx_mulVec_one T Q hs'⟩
  rw [det_Gx T Q (pow_ne_zero _ zeta_ne_zero') l, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    Algebra.algebraMap_self, Polynomial.map_id] at hdet
  exact (mul_eq_zero.1 hdet).resolve_left (prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (pow_ne_zero _ zeta_ne_zero'))

theorem card_digitsOfList_le_Q (l : Fin 3) : (T.digitsOfList Q IK.cl l).card ≤ Q := by
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  calc (T.digitsOfList Q IK.cl l).card ≤ (Polynomial.nthRootsFinset Q (1 : ℂ)).card := by
        refine Finset.card_le_card_of_injOn (fun u => zeta Q ^ u) (fun u _ => ?_) (IK.zeta_injOn T Q IK.cl l)
        rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset hQ, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
          zpow_natCast, zeta_pow_self, one_zpow]
    _ = Q := zeta_isPrimitiveRoot.card_nthRootsFinset

/-- **`Δ_l` has a simple zero at `ζ^n`** (`n + m_l < N_l`) -/
theorem Del_simple (hne : ∀ a, (T.digitsOfArc Q IK.cl a).Nonempty) {l : Fin 3} {n : ℕ}
    (hn : n + Fintype.card (Al m₁ m₂ m₃ l) < (T.digitsOfList Q IK.cl l).card) :
    ∃ D' : Polynomial ℂ, Del T Q l = (Polynomial.X - Polynomial.C (zeta Q ^ n)) * D' ∧
      D'.eval (zeta Q ^ n) ≠ 0 := by
  classical
  set N := (T.digitsOfList Q IK.cl l).card
  set L' := ∑ a : Al m₁ m₂ m₃ l, (Ed T Q a.1 - Bd T Q a.1).toNat
  have hNL : N = L' + Fintype.card (Al m₁ m₂ m₃ l) := card_digitsOfList_eq T Q hne l
  have hNQ : N ≤ Q := card_digitsOfList_le_Q T Q l
  have hD0 : Del T Q l ≠ 0 := fun h => Del_eval_zero T Q hne l (by rw [h, Polynomial.eval_zero])
  refine ⟨Del T Q l /ₘ (Polynomial.X - Polynomial.C (zeta Q ^ n)),
    (Polynomial.mul_divByMonic_eq_iff_isRoot.2 (Del_root T Q hne hn)).symm, fun h0 => ?_⟩
  set D' := Del T Q l /ₘ (Polynomial.X - Polynomial.C (zeta Q ^ n))
  have hfac : Del T Q l = (Polynomial.X - Polynomial.C (zeta Q ^ n)) * D' :=
    (Polynomial.mul_divByMonic_eq_iff_isRoot.2 (Del_root T Q hne hn)).symm
  have hD'0 : D' ≠ 0 := fun h => hD0 (by rw [hfac, h, mul_zero])
  have hroots : ∀ i : Fin L', D'.eval (zeta Q ^ (i : ℕ)) = 0 := by
    intro i
    by_cases hi : (i : ℕ) = n
    · rw [hi]; exact h0
    · have h1 := Del_root T Q hne (l := l) (s := i) (by omega)
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
      refine (mul_eq_zero.1 h1).resolve_left fun h2 => hi ?_
      exact zeta_isPrimitiveRoot.pow_inj (by omega) (by omega) (sub_eq_zero.1 h2)
  have hdeg : D'.natDegree < L' := by
    have h1 := natDegree_Del_le T Q l
    rw [hfac, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hD'0, Polynomial.natDegree_X_sub_C] at h1
    omega
  have := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero D' (f := fun i : Fin L' => zeta Q ^ (i : ℕ))
    (fun i j h => Fin.ext (zeta_isPrimitiveRoot.pow_inj (by omega) (by omega) h)) hroots
    (by rw [Fintype.card_fin]; exact hdeg)
  exact hD'0 this

end S3.PII
