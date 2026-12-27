import P.QB.KernelFull
import P.QB.Q37Rows

/-!
# QB/KernelLaurent — Q36, last assertion, in the Laurent convention of `QuarterMarkedData`

`kernel_eq_line_full` is stated for polynomial families with natural windows. Here it is transported
to Laurent families on the full digits `[⌈Q b_v⌉, ⌊Q e_v⌋]` (any signs) by the shift `X_v ↦ T^N X_v`
(`shiftFam`): `f` is homogeneous of degree `n` in `x`, so `f(T^Q, T^N X) = T^{nN} f(T^Q, X)` and
`J_{T^N X}(T^N Y) = T^{nN} J_X(Y)` (`eval_smul_homog`).

**`kernel_all_of_inj`**: if `J_X` is injective on tuples on the full digits of list `l` (Q35 at `x`), and `P`
has at least `Q·w(f)` nonzero roots (`w = width T 1 f`), then a tuple whose `J_X` vanishes at all nonzero roots
of `P` is a constant multiple of `X` on the full digits of `l`. No simplicity hypothesis: only the number of
roots is used (as in `eq_C_mul_of_window`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

open Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- `g(z, s x) = s^k g(z, x)` for `g` homogeneous of degree `k` in `x` -/
lemma eval_smul_homog {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {k : ℕ}
    (hk : ∀ c ∈ g.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = k) (z s : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    eval (fun o => Option.elim o z (s • x)) g = s ^ k * eval (fun o => Option.elim o z x) g := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp only [Fintype.prod_option, Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk c hc]
  ring

/-- `Polynomial.eval` of an `aeval` -/
lemma polyEval_aeval {σ : Type*} (t : ℂ) (g : σ → Polynomial ℂ) (p : MvPolynomial σ ℂ) :
    (aeval g p).eval t = eval (fun i => (g i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- `X_v ↦ T^N X_v` as polynomials -/
def shiftFam (T : Trio m₁ m₂ m₃) (Q N : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (v : Idx m₁ m₂ m₃) :
    Polynomial ℂ :=
  ∑ u ∈ fullDigits T Q v, Polynomial.C (x v u) * Polynomial.X ^ (u + N).toNat

/-- shifted windows -/
def plN (T : Trio m₁ m₂ m₃) (Q N : ℕ) (v : Idx m₁ m₂ m₃) : ℕ := (⌈(Q : ℝ) * T.startOf v⌉ + N).toNat
def puN (T : Trio m₁ m₂ m₃) (Q N : ℕ) (v : Idx m₁ m₂ m₃) : ℕ := (⌊(Q : ℝ) * T.endOf v⌋ + N).toNat

/-- a shift making all full digits nonnegative -/
def shiftN (T : Trio m₁ m₂ m₃) (Q : ℕ) : ℕ := ∑ v, (-⌈(Q : ℝ) * T.startOf v⌉).toNat + 1

lemma shiftN_ge (T : Trio m₁ m₂ m₃) (Q : ℕ) (v : Idx m₁ m₂ m₃) :
    1 ≤ ⌈(Q : ℝ) * T.startOf v⌉ + shiftN T Q := by
  have h1 : ((-⌈(Q : ℝ) * T.startOf v⌉).toNat : ℤ) ≤ ∑ w, ((-⌈(Q : ℝ) * T.startOf w⌉).toNat : ℤ) :=
    Finset.single_le_sum (f := fun w => ((-⌈(Q : ℝ) * T.startOf w⌉).toNat : ℤ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ v)
  have h2 := Int.self_le_toNat (-⌈(Q : ℝ) * T.startOf v⌉)
  simp only [shiftN]; push_cast; omega

lemma digit_shift_nonneg (T : Trio m₁ m₂ m₃) (Q : ℕ) {v : Idx m₁ m₂ m₃} {u : ℤ}
    (hu : u ∈ fullDigits T Q v) : 1 ≤ u + shiftN T Q := by
  have := shiftN_ge T Q v
  rw [fullDigits, Finset.mem_Icc] at hu
  omega

lemma eval_shiftFam (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) {t : ℂ} (ht : t ≠ 0)
    (v : Idx m₁ m₂ m₃) :
    (shiftFam T Q (shiftN T Q) x v).eval t = t ^ shiftN T Q * evalArr T Q x t v := by
  simp only [shiftFam, evalArr, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h0 := digit_shift_nonneg T Q hu
  have : t ^ (u + shiftN T Q).toNat = t ^ u * t ^ shiftN T Q := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ ht, zpow_natCast]
  rw [this]; ring

lemma coeff_shiftFam (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (v : Idx m₁ m₂ m₃)
    (k : ℕ) : (shiftFam T Q (shiftN T Q) x v).coeff k =
      if ((k : ℤ) - shiftN T Q) ∈ fullDigits T Q v then x v ((k : ℤ) - shiftN T Q) else 0 := by
  simp only [shiftFam, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ((k : ℤ) - shiftN T Q)]
    · have hk : k = ((k : ℤ) - shiftN T Q + shiftN T Q).toNat := by simp
      rw [if_pos hk, mul_one]
    · intro u hu hne
      have := digit_shift_nonneg T Q hu
      rw [if_neg, mul_zero]
      intro hk; apply hne; omega
    · intro hn; exact absurd h hn
  · refine Finset.sum_eq_zero fun u hu => ?_
    rw [if_neg, mul_zero]
    intro hk
    have := digit_shift_nonneg T Q hu
    apply h
    have : (k : ℤ) - shiftN T Q = u := by omega
    rw [this]; exact hu

lemma window_of_coeff {T : Trio m₁ m₂ m₃} {Q : ℕ} {v : Idx m₁ m₂ m₃} {k : ℕ}
    (h : ((k : ℤ) - shiftN T Q) ∈ fullDigits T Q v) :
    plN T Q (shiftN T Q) v ≤ k ∧ k ≤ puN T Q (shiftN T Q) v := by
  rw [fullDigits, Finset.mem_Icc] at h
  have := shiftN_ge T Q v
  simp only [plN, puN]
  constructor <;> omega

lemma mem_of_window {T : Trio m₁ m₂ m₃} {Q : ℕ} {v : Idx m₁ m₂ m₃} {k : ℕ}
    (h : plN T Q (shiftN T Q) v ≤ k ∧ k ≤ puN T Q (shiftN T Q) v) :
    ((k : ℤ) - shiftN T Q) ∈ fullDigits T Q v := by
  rw [fullDigits, Finset.mem_Icc]
  have := shiftN_ge T Q v
  simp only [plN, puN] at h
  constructor <;> omega

lemma win_shiftFam (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (v : Idx m₁ m₂ m₃) :
    Win (plN T Q (shiftN T Q) v) (puN T Q (shiftN T Q) v) (shiftFam T Q (shiftN T Q) x v) := by
  have hw : ∀ k, (shiftFam T Q (shiftN T Q) x v).coeff k ≠ 0 →
      plN T Q (shiftN T Q) v ≤ k ∧ k ≤ puN T Q (shiftN T Q) v := by
    intro k hk
    rw [coeff_shiftFam] at hk
    split_ifs at hk with h
    · exact window_of_coeff h
    · exact absurd rfl hk
  refine ⟨Polynomial.X_pow_dvd_iff.2 fun d hd => ?_, Polynomial.natDegree_le_iff_coeff_eq_zero.2
    fun k hk => ?_⟩
  · by_contra h; have := (hw d h).1; omega
  · by_contra h; have := (hw k h).2; omega

/-- a polynomial family with coefficients in the shifted windows is a shifted family -/
lemma eq_shiftFam {T : Trio m₁ m₂ m₃} {Q : ℕ} {Y : Polynomial ℂ} {v : Idx m₁ m₂ m₃}
    (hY : ∀ k, Y.coeff k ≠ 0 → plN T Q (shiftN T Q) v ≤ k ∧ k ≤ puN T Q (shiftN T Q) v) :
    Y = shiftFam T Q (shiftN T Q) (fun _ u => Y.coeff (u + shiftN T Q).toNat) v := by
  ext k
  rw [coeff_shiftFam]
  split_ifs with h
  · simp
  · by_contra hk
    exact h (mem_of_window (hY k hk))

lemma eval_rootPoly_shift (T : Trio m₁ m₂ m₃) (Q : ℕ) {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {k : ℕ}
    (hk : ∀ c ∈ g.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = k) (x : Idx m₁ m₂ m₃ → ℤ → ℂ)
    {t : ℂ} (ht : t ≠ 0) :
    (rootPoly Q g (shiftFam T Q (shiftN T Q) x)).eval t =
      (t ^ shiftN T Q) ^ k * evalAt T Q x t g := by
  rw [rootPoly, polyEval_aeval, evalAt, ← eval_smul_homog hk]
  refine congrArg (fun p => eval p g) (funext fun o => ?_)
  rcases o with _ | v
  · simp
  · simp [eval_shiftFam T Q x ht]

lemma pderiv_homog {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {n : ℕ}
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n) (v : Idx m₁ m₂ m₃) :
    ∀ c ∈ (pderiv (some v) f).support, (∑ a : Idx m₁ m₂ m₃, c (some a)) + 1 = n := by
  classical
  intro c hc
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hc
  have h := hn _ (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hc))
  rw [← h]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
    Option.some.injEq]
  simp

lemma eval_jacPoly_shift (T : Trio m₁ m₂ m₃) (Q : ℕ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}
    {n : ℕ} (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    (x y : Idx m₁ m₂ m₃ → ℤ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (jacPoly Q f l (shiftFam T Q (shiftN T Q) x) (shiftFam T Q (shiftN T Q) y)).eval t =
      (t ^ shiftN T Q) ^ n * ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
        evalAt T Q x t (pderiv (some v) f) * evalArr T Q y t v := by
  rw [jacPoly, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Polynomial.eval_mul, eval_shiftFam T Q y ht]
  by_cases h0 : pderiv (some v) f = 0
  · simp [h0, evalAt, rootPoly]
  · obtain ⟨c, hc⟩ := MvPolynomial.support_nonempty.2 h0
    have h1 := pderiv_homog hn v c hc
    have hk : ∀ c ∈ (pderiv (some v) f).support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n - 1 :=
      fun c' hc' => by have := pderiv_homog hn v c' hc'; omega
    rw [eval_rootPoly_shift T Q hk x ht]
    have hn1 : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn1]
    ring

lemma wt_puN_le (T : Trio m₁ m₂ m₃) (Q : ℕ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {n : ℕ}
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n) {c : ZX m₁ m₂ m₃ →₀ ℕ}
    (hc : c ∈ f.support) :
    (wt Q (puN T Q (shiftN T Q)) c : ℝ) ≤ Q * monoWeight T.endOf 1 c + n * shiftN T Q := by
  have hpu : ∀ a, ((puN T Q (shiftN T Q) a : ℕ) : ℝ) ≤ Q * T.endOf a + shiftN T Q := by
    intro a
    have h1 := shiftN_ge T Q a
    have h2 : ⌈(Q : ℝ) * T.startOf a⌉ ≤ ⌊(Q : ℝ) * T.endOf a⌋ + 1 := by
      have := Int.ceil_le_floor_add_one ((Q : ℝ) * T.startOf a)
      have h3 : ⌊(Q : ℝ) * T.startOf a⌋ ≤ ⌊(Q : ℝ) * T.endOf a⌋ :=
        Int.floor_mono (mul_le_mul_of_nonneg_left (startOf_le_endOf T a) (Nat.cast_nonneg Q))
      omega
    have h4 : ((puN T Q (shiftN T Q) a : ℕ) : ℝ) = ((⌊(Q : ℝ) * T.endOf a⌋ + shiftN T Q : ℤ) : ℝ) := by
      rw [puN, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h4]; push_cast
    linarith [Int.floor_le ((Q : ℝ) * T.endOf a)]
  rw [wt, monoWeight]
  push_cast
  have hsum : (∑ a, (c (some a) : ℝ) * (puN T Q (shiftN T Q) a : ℝ)) ≤
      ∑ a, (c (some a) : ℝ) * (Q * T.endOf a + shiftN T Q) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpu a) (Nat.cast_nonneg _)
  have hn' : (∑ a, (c (some a) : ℝ)) = n := by exact_mod_cast hn c hc
  have : ∑ a, (c (some a) : ℝ) * (Q * T.endOf a + shiftN T Q) =
      Q * ∑ a, (c (some a) : ℝ) * T.endOf a + (∑ a, (c (some a) : ℝ)) * shiftN T Q := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this, hn'] at hsum
  nlinarith

lemma le_wt_plN (T : Trio m₁ m₂ m₃) (Q : ℕ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {n : ℕ}
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n) {c : ZX m₁ m₂ m₃ →₀ ℕ}
    (hc : c ∈ f.support) :
    (Q : ℝ) * monoWeight T.startOf 1 c + n * shiftN T Q ≤ (wt Q (plN T Q (shiftN T Q)) c : ℝ) := by
  have hpl : ∀ a, (Q : ℝ) * T.startOf a + shiftN T Q ≤ ((plN T Q (shiftN T Q) a : ℕ) : ℝ) := by
    intro a
    have h1 := shiftN_ge T Q a
    have h4 : ((plN T Q (shiftN T Q) a : ℕ) : ℝ) = ((⌈(Q : ℝ) * T.startOf a⌉ + shiftN T Q : ℤ) : ℝ) := by
      rw [plN, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h4]; push_cast
    linarith [Int.le_ceil ((Q : ℝ) * T.startOf a)]
  rw [wt, monoWeight]
  push_cast
  have hsum : ∑ a, (c (some a) : ℝ) * (Q * T.startOf a + shiftN T Q) ≤
      (∑ a, (c (some a) : ℝ) * (plN T Q (shiftN T Q) a : ℝ)) :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpl a) (Nat.cast_nonneg _)
  have hn' : (∑ a, (c (some a) : ℝ)) = n := by exact_mod_cast hn c hc
  have : ∑ a, (c (some a) : ℝ) * (Q * T.startOf a + shiftN T Q) =
      Q * ∑ a, (c (some a) : ℝ) * T.startOf a + (∑ a, (c (some a) : ℝ)) * shiftN T Q := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this, hn'] at hsum
  nlinarith

/-- **Q36, last assertion, Laurent convention**: from injectivity of `J_X` on the full digits of `l` and at
least `Q·w(f)` nonzero roots of `P` -/
theorem kernel_all_of_inj (T : Trio m₁ m₂ m₃) {Q : ℕ} {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}
    (hf : OnlyList l f) {n : ℕ} (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    {x : Idx m₁ m₂ m₃ → ℤ → ℂ}
    (hinj : ∀ y : Idx m₁ m₂ m₃ → ℤ → ℂ,
      (∀ t : ℂ, t ≠ 0 → ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
        evalAt T Q x t (pderiv (some v) f) * evalArr T Q y t v = 0) →
      ∀ v, listOf v = l → ∀ u ∈ fullDigits T Q v, y v u = 0)
    {v₀ : Idx m₁ m₂ m₃} (hv₀ : listOf v₀ = l) {u₀ : ℤ} (hu₀ : u₀ ∈ fullDigits T Q v₀)
    (rs : Finset ℂ) (hrs : ∀ t, t ∈ rs ↔ t ≠ 0 ∧ evalAt T Q x t f = 0)
    (hcardW : (Q : ℝ) * width T 1 f ≤ rs.card) :
    ∀ y : Idx m₁ m₂ m₃ → ℤ → ℂ,
      (∀ t : ℂ, t ≠ 0 → evalAt T Q x t f = 0 →
        ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
          evalAt T Q x t (pderiv (some v) f) * evalArr T Q y t v = 0) →
      ∃ c : ℂ, ∀ v, listOf v = l → ∀ u ∈ fullDigits T Q v, y v u = c * x v u := by
  classical
  set N := shiftN T Q with hNdef
  set Xf := shiftFam T Q N x with hXf
  -- `n ≠ 0`
  have hn0 : n ≠ 0 := by
    intro h0
    have hd : ∀ v, pderiv (some v) f = 0 := fun v => by
      by_contra hne
      obtain ⟨c, hc⟩ := MvPolynomial.support_nonempty.2 hne
      have := pderiv_homog hn v c hc
      omega
    have := hinj (fun v u => if v = v₀ ∧ u = u₀ then 1 else 0) (fun t _ => by simp [hd, evalAt])
      v₀ hv₀ u₀ hu₀
    simp at this
  -- `P ≠ 0` and its nonzero roots
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset (insert 0 rs)
  have ht₁0 : t₁ ≠ 0 := fun h => ht₁ (by rw [h]; exact Finset.mem_insert_self _ _)
  have ht₁r : evalAt T Q x t₁ f ≠ 0 := fun h =>
    ht₁ (Finset.mem_insert_of_mem ((hrs t₁).2 ⟨ht₁0, h⟩))
  have hP0 : rootPoly Q f Xf ≠ 0 := by
    intro h
    have := eval_rootPoly_shift T Q hn x ht₁0
    rw [← hXf, h, Polynomial.eval_zero] at this
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht₁0)) ht₁r this.symm
  have hnz : nzRoots (rootPoly Q f Xf) = rs := by
    ext t
    constructor
    · intro ht
      obtain ⟨-, h1, h2⟩ := mem_nzRoots ht
      rw [hXf, eval_rootPoly_shift T Q hn x h2] at h1
      exact (hrs t).2 ⟨h2, (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ h2))⟩
    · intro ht
      obtain ⟨h2, h1⟩ := (hrs t).1 ht
      simp only [nzRoots, Finset.mem_filter, Multiset.mem_toFinset]
      refine ⟨(Polynomial.mem_roots hP0).2 ?_, h2⟩
      rw [Polynomial.IsRoot, hXf, eval_rootPoly_shift T Q hn x h2, h1, mul_zero]
  have hs : f.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at h
    exact hP0 (by simp [h, rootPoly])
  set pl := plN T Q N
  set pu := puN T Q N
  set L := f.support.inf' hs (wt Q pl) with hLdef
  set U := f.support.sup' hs (wt Q pu) with hUdef
  have hL : ∀ c ∈ f.support, L ≤ wt Q pl c := fun c hc => Finset.inf'_le _ hc
  have hU : ∀ c ∈ f.support, wt Q pu c ≤ U := fun c hc => Finset.le_sup' _ hc
  have hUL : (U : ℝ) - L ≤ Q * width T 1 f := by
    obtain ⟨cU, hcU, hcU'⟩ := Finset.exists_mem_eq_sup' hs (wt Q pu)
    obtain ⟨cL, hcL, hcL'⟩ := Finset.exists_mem_eq_inf' hs (wt Q pl)
    rw [width, dif_pos hs, hUdef, hLdef, hcU', hcL']
    have h1 := wt_puN_le T Q hn hcU
    have h2 := le_wt_plN T Q hn hcL
    have h3 : monoWeight T.endOf 1 cU ≤ f.support.sup' hs (monoWeight T.endOf 1) := Finset.le_sup' _ hcU
    have h4 : f.support.inf' hs (monoWeight T.startOf 1) ≤ monoWeight T.startOf 1 cL :=
      Finset.inf'_le _ hcL
    have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    nlinarith [mul_le_mul_of_nonneg_left h3 hQ, mul_le_mul_of_nonneg_left h4 hQ]
  have hcard : U - L ≤ (nzRoots (rootPoly Q f Xf)).card := by
    rw [hnz]
    by_cases hle : U ≤ L
    · omega
    · have : ((U - L : ℕ) : ℝ) ≤ rs.card := by
        rw [Nat.cast_sub (by omega)]; linarith
      exact_mod_cast this
  -- injectivity in the polynomial convention
  have hinj' : ∀ Y ∈ fullAdm l pl pu, jacPoly Q f l Xf Y = 0 → ∀ a, listOf a = l → Y a = 0 := by
    intro Y hY hJ a ha
    set y : Idx m₁ m₂ m₃ → ℤ → ℂ := fun v u => (Y v).coeff (u + N).toNat
    have hYe : ∀ v, listOf v = l → Y v = shiftFam T Q N y v := fun v hv => eq_shiftFam (hY v hv)
    have hJ' : jacPoly Q f l Xf (shiftFam T Q N y) = 0 := by
      rw [← hJ]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [hYe v (Finset.mem_filter.1 hv).2]
    have h0 := hinj y fun t ht => by
      have := eval_jacPoly_shift T Q (l := l) hn x y ht
      rw [← hXf, hJ', Polynomial.eval_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (pow_ne_zero _ ht))
    rw [hYe a ha, shiftFam]
    exact Finset.sum_eq_zero fun u hu => by rw [h0 a ha u hu, map_zero, zero_mul]
  -- the conclusion
  intro y hy
  have hXw : ∀ a, listOf a = l → Win (pl a) (pu a) (Xf a) := fun a _ => win_shiftFam T Q x a
  have hYadm : shiftFam T Q N y ∈ fullAdm l pl pu := fun a _ k hk => (win_shiftFam T Q y a).coeff hk
  obtain ⟨c, hc⟩ := kernel_eq_line_full Q hf hn0 hn pl pu hXw hL hU hP0 hcard hinj' hYadm
    fun t ht => by
      rw [hnz] at ht
      obtain ⟨h2, h1⟩ := (hrs t).1 ht
      rw [hXf, eval_jacPoly_shift T Q hn x y h2, hy t h2 h1, mul_zero]
  refine ⟨c, fun v hv u hu => ?_⟩
  have h := congrArg (fun p : Polynomial ℂ => p.coeff (u + N).toNat) (hc v hv)
  rw [Polynomial.coeff_C_mul, hXf, hNdef, coeff_shiftFam, coeff_shiftFam] at h
  have hmem : (((u + shiftN T Q).toNat : ℕ) : ℤ) - shiftN T Q = u := by
    have := digit_shift_nonneg T Q hu; omega
  rw [hmem, if_pos hu, if_pos hu] at h
  exact h

end Circle.QB
