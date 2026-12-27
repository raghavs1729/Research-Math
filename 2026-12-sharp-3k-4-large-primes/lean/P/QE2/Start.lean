import P.QE2.Blocks
import P.QE2.Interp
import P.S5.MarkedInit
import P.S5.MarkedA
import P.S5.JacInj
import P.S5.DigitsDistinct
import P.S5.UpperGlue

/-!
# QE2/Start — **Block (A)**: starts at the marked grid points exist, generic on `E`

Proof: the quarter windows are shifted by `N = Q k` to nonnegative exponents (`t^N = 1` at the grid points), the
`R = Q/4` trimmed digits of each list are distinct modulo `Q` and exactly `R` in number, so interpolation at
`q^1, …, q^R` works (consecutive Vandermonde, `interpOK_consec`), and `exists_initial` gives the start;
the root derivative is transported by `sum_pderiv_pert` (the extra term is `N ξ^{-1} B(X(ξ)) u(X(ξ)) = 0`).
-/

open Polynomial Finset

noncomputable section

namespace Circle.QE2

open Circle Circle.S5 Circle.S5c Circle.QB Circle.QE

variable {m₁ m₂ m₃ : ℕ}

theorem gp_eq (Q : ℕ) [NeZero Q] (n : Fin (Q / 4)) : gp Q n = gpZ Q (Q / 4) n := by
  rw [gp, gpZ, zeta, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem gpZ_pow (Q m : ℕ) [NeZero Q] (s : Fin m) : gpZ Q m s ^ Q = 1 := by
  rw [gpZ, ← pow_mul, mul_comm, pow_mul, (zeta_isPrimitiveRoot Q).pow_eq_one, one_pow]

theorem gpZ_ne_zero (Q m : ℕ) [NeZero Q] (s : Fin m) : gpZ Q m s ≠ 0 :=
  pow_ne_zero _ ((zeta_isPrimitiveRoot Q).ne_zero (NeZero.ne Q))

/-! ### digits -/

theorem loW_near (T : Trio m₁ m₂ m₃) (Q : ℕ) (a : Idx m₁ m₂ m₃) :
    |((loW T Q a : ℤ) : ℝ) - Q * T.startOf a| ≤ 1 ∧ |((hiW T Q a : ℤ) : ℝ) - Q * T.endOf a| ≤ 1 := by
  have h1 := Int.le_ceil ((Q : ℝ) * T.startOf a)
  have h2 := Int.ceil_lt_add_one ((Q : ℝ) * T.startOf a)
  have h3 := Int.floor_le ((Q : ℝ) * T.endOf a)
  have h4 := Int.sub_one_lt_floor ((Q : ℝ) * T.endOf a)
  simp only [loW, hiW]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem dd_of_arcs (T : Trio m₁ m₂ m₃) (l : Fin 3) {m : ℕ} (X : ArcList m)
    (ι : Fin m → Idx m₁ m₂ m₃) (hι : ∀ a, listOf a = l → ∃ i, ι i = a)
    (hb : ∀ i, T.startOf (ι i) = X.b i) (he : ∀ i, T.endOf (ι i) = X.e i) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ a a' (n n' : ℤ), listOf a = l → listOf a' = l →
      loW T Q a ≤ n → n < hiW T Q a → loW T Q a' ≤ n' → n' < hiW T Q a' → n ≡ n' [ZMOD Q] →
        a = a' ∧ n = n' := by
  obtain ⟨Q₀, hQ₀⟩ := digits_distinct X 1
  refine ⟨Q₀, fun Q hQ a a' n n' ha ha' h1 h2 h3 h4 hmod => ?_⟩
  obtain ⟨i, rfl⟩ := hι a ha
  obtain ⟨j, rfl⟩ := hι a' ha'
  have hw : ∀ k, |((loW T Q (ι k) : ℤ) : ℝ) - Q * X.b k| ≤ 1 ∧
      |((hiW T Q (ι k) : ℤ) : ℝ) - Q * X.e k| ≤ 1 := by
    intro k; rw [← hb k, ← he k]; exact loW_near T Q (ι k)
  obtain ⟨hij, hnn⟩ := hQ₀ Q hQ (fun k => loW T Q (ι k)) (fun k => hiW T Q (ι k)) hw i j n n'
    h1 h2 h3 h4 hmod
  subst hij
  exact ⟨rfl, hnn⟩

/-- **the full digits of one list are distinct modulo `Q`** (trimmed: last digit excluded) -/
theorem digits_distinct_list (T : Trio m₁ m₂ m₃) (l : Fin 3) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ a a' (n n' : ℤ), listOf a = l → listOf a' = l →
      loW T Q a ≤ n → n < hiW T Q a → loW T Q a' ≤ n' → n' < hiW T Q a' → n ≡ n' [ZMOD Q] →
        a = a' ∧ n = n' := by
  fin_cases l
  · refine dd_of_arcs T 0 T.A (fun i => Sum.inl i) ?_ (fun _ => rfl) (fun _ => rfl)
    rintro (i | j | k) h
    · exact ⟨i, rfl⟩
    · simp [listOf] at h
    · simp [listOf] at h
  · refine dd_of_arcs T 1 T.B (fun j => Sum.inr (Sum.inl j)) ?_ (fun _ => rfl) (fun _ => rfl)
    rintro (i | j | k) h
    · simp [listOf] at h
    · exact ⟨j, rfl⟩
    · simp [listOf] at h
  · refine dd_of_arcs T 2 T.C (fun k => Sum.inr (Sum.inr k)) ?_ (fun _ => rfl) (fun _ => rfl)
    rintro (i | j | k) h
    · simp [listOf] at h
    · simp [listOf] at h
    · exact ⟨k, rfl⟩

/-- each list has mass `1/4` -/
theorem quarter_listMass (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (QM.T.endOf a - QM.T.startOf a) =
      1 / 4 := by
  have hA := QM.massA
  have hB := QM.massB
  have hC := QM.massC
  simp only [ArcList.mass, Finset.sum_sub_distrib] at hA hB hC
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  fin_cases l <;> simp [listOf, Trio.endOf, Trio.startOf, Finset.sum_sub_distrib] <;> linarith

/-! ### the shift -/

/-- the shift count `k` with `k ≥ −b_v` for all arcs -/
def shiftK (T : Trio m₁ m₂ m₃) : ℕ := ∑ v, ⌈|T.startOf v|⌉₊

theorem shiftK_ge (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃) : -T.startOf v ≤ shiftK T := by
  have h1 : -T.startOf v ≤ |T.startOf v| := neg_le_abs _
  have h2 := Nat.le_ceil |T.startOf v|
  have h3 : (⌈|T.startOf v|⌉₊ : ℝ) ≤ shiftK T := by
    unfold shiftK
    exact_mod_cast Finset.single_le_sum (f := fun v => ⌈|T.startOf v|⌉₊) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)
  linarith

theorem evalArr_shift (T : Trio m₁ m₂ m₃) (Q : ℕ) (N : ℤ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ)
    (ht : t ≠ 0) (htN : t ^ N = 1) (hlo : ∀ a, 0 ≤ loW T Q a + N) :
    evalArr T Q (fun a u => ξ0 a (u + N)) t =
      evalFamily (digitFamily (fun a => loW T Q a + N) (fun a => hiW T Q a + N) ξ0) t := by
  funext a
  simp only [evalArr, evalFamily, digitFamily, fullDigits, Polynomial.eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X]
  rw [← Finset.map_add_right_Icc, Finset.sum_map]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [addRightEmbedding_apply]
  congr 1
  have h0 : 0 ≤ u + N := le_trans (hlo a) (by have := (Finset.mem_Icc.mp hu).1; show loW T Q a + N ≤ u + N; exact add_le_add_left this N)
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_add₀ ht, htN, mul_one]

theorem deriv_digitFamily (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) (a : Idx m₁ m₂ m₃) (t : ℂ) :
    (digitFamily lo hi ξ a).derivative.eval t =
      ∑ u ∈ Finset.Icc (lo a) (hi a), ξ a u * (u.toNat : ℂ) * t ^ (u.toNat - 1) := by
  simp only [digitFamily, derivative_sum, derivative_C_mul_X_pow, Polynomial.eval_finsetSum, eval_C,
    eval_mul, eval_pow, eval_X]

theorem deriv_shift (T : Trio m₁ m₂ m₃) (Q : ℕ) (N : ℤ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ)
    (ht : t ≠ 0) (htN : t ^ N = 1) (hlo : ∀ a, 0 ≤ loW T Q a + N) (a : Idx m₁ m₂ m₃) :
    (digitFamily (fun a => loW T Q a + N) (fun a => hiW T Q a + N) ξ0 a).derivative.eval t =
      evalArrD T Q (fun a u => ξ0 a (u + N)) t a +
        (N : ℂ) * t⁻¹ * evalArr T Q (fun a u => ξ0 a (u + N)) t a := by
  rw [deriv_digitFamily]
  simp only [evalArrD, evalArr, fullDigits, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [← Finset.map_add_right_Icc, Finset.sum_map]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [addRightEmbedding_apply]
  have h0 : 0 ≤ u + N := le_trans (hlo a) (by have := (Finset.mem_Icc.mp hu).1; show loW T Q a + N ≤ u + N; exact add_le_add_left this N)
  have key : ((u + N).toNat : ℂ) * t ^ ((u + N).toNat - 1) = ((u : ℂ) + N) * t ^ (u - 1) := by
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]; simp only [Int.toNat_zero, Nat.cast_zero, zero_mul]
      have : (u : ℂ) + N = 0 := by exact_mod_cast h.symm
      rw [this, zero_mul]
    · have hc : (((u + N).toNat : ℕ) : ℂ) = (u : ℂ) + N := by
        rw [show (((u + N).toNat : ℕ) : ℂ) = (((u + N).toNat : ℤ) : ℂ) by norm_cast,
          Int.toNat_of_nonneg h0]; push_cast; ring
      rw [hc]
      congr 1
      rw [← zpow_natCast]
      have : (((u + N).toNat - 1 : ℕ) : ℤ) = u - 1 + N := by
        have := Int.toNat_of_nonneg h0; omega
      rw [this, zpow_add₀ ht, htN, mul_one]
  have hinv : t⁻¹ * t ^ u = t ^ (u - 1) := by
    rw [zpow_sub₀ ht, zpow_one, div_eq_mul_inv, mul_comm]
  calc ξ0 a (u + N) * ((u + N).toNat : ℂ) * t ^ ((u + N).toNat - 1)
      = ξ0 a (u + N) * (((u + N).toNat : ℂ) * t ^ ((u + N).toNat - 1)) := by ring
    _ = ξ0 a (u + N) * (((u : ℂ) + N) * t ^ (u - 1)) := by rw [key]
    _ = ξ0 a (u + N) * (u : ℂ) * t ^ (u - 1) + (N : ℂ) * t⁻¹ * (ξ0 a (u + N) * t ^ u) := by
      rw [show (N : ℂ) * t⁻¹ * (ξ0 a (u + N) * t ^ u) = (N : ℂ) * ξ0 a (u + N) * (t⁻¹ * t ^ u) by ring,
        hinv]; ring

/-! ### Block (A) -/

/-- **interpolation on the trimmed quarter digits** at `q^1, …, q^R`, after the shift `N = Q k` -/
theorem quarter_interp (QM : QuarterModel m₁ m₂ m₃) :
    ∃ Q₀ : ℕ, ∀ Q, QGrid QM.T Q → Q₀ ≤ Q →
      (∀ a, 0 ≤ loW QM.T Q a + ((Q * shiftK QM.T : ℕ) : ℤ)) ∧
      (∀ a, loW QM.T Q a ≤ hiW QM.T Q a) ∧
      ∀ l, InterpOK (fun a => loW QM.T Q a + ((Q * shiftK QM.T : ℕ) : ℤ))
        (fun a => hiW QM.T Q a + ((Q * shiftK QM.T : ℕ) : ℤ)) (gpZ Q (Q / 4)) l := by
  classical
  obtain ⟨Q0, hQ0⟩ := digits_distinct_list QM.T 0
  obtain ⟨Q1, hQ1⟩ := digits_distinct_list QM.T 1
  obtain ⟨Q2, hQ2⟩ := digits_distinct_list QM.T 2
  have hdd : ∀ l : Fin 3, ∀ Q : ℕ, Q0 + Q1 + Q2 ≤ Q → ∀ a a' (n n' : ℤ), listOf a = l → listOf a' = l →
      loW QM.T Q a ≤ n → n < hiW QM.T Q a → loW QM.T Q a' ≤ n' → n' < hiW QM.T Q a' →
        n ≡ n' [ZMOD Q] → a = a' ∧ n = n' := by
    intro l Q hQ; fin_cases l
    · exact hQ0 Q (by omega)
    · exact hQ1 Q (by omega)
    · exact hQ2 Q (by omega)
  refine ⟨Q0 + Q1 + Q2, fun Q hgr hQ => ?_⟩
  obtain ⟨hQpos, h4, hex⟩ := hgr
  have : NeZero Q := ⟨hQpos.ne'⟩
  set R := Q / 4 with hR
  set N : ℤ := ((Q * shiftK QM.T : ℕ) : ℤ) with hN
  set lo' : Idx m₁ m₂ m₃ → ℤ := fun a => loW QM.T Q a + N
  set hi' : Idx m₁ m₂ m₃ → ℤ := fun a => hiW QM.T Q a + N
  have hlo : ∀ a, 0 ≤ loW QM.T Q a + N := by
    intro a
    have h1 : (0 : ℝ) ≤ ((loW QM.T Q a : ℤ) : ℝ) + (N : ℝ) := by
      rw [(hex a).1, hN]; push_cast
      have := shiftK_ge QM.T a
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h1
  have hle : ∀ a, loW QM.T Q a ≤ hiW QM.T Q a := by
    intro a
    have h1 : ((loW QM.T Q a : ℤ) : ℝ) ≤ ((hiW QM.T Q a : ℤ) : ℝ) := by
      rw [(hex a).1, (hex a).2]
      have := startOf_lt_endOf QM.T a
      have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos
      nlinarith
    exact_mod_cast h1
  have hlo' : ∀ a, 0 ≤ lo' a := hlo
  have hwin : ∀ a, lo' a ≤ hi' a := fun a => by simp only [lo', hi']; linarith [hle a]
  have hres : ∀ l : Fin 3, Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo' hi') := by
    intro l ⟨a, n⟩ hd ⟨a', n'⟩ hd' heq
    obtain ⟨hal, hn1, hn2⟩ := mem_digitSet.mp hd
    obtain ⟨hal', hn1', hn2'⟩ := mem_digitSet.mp hd'
    simp only at hn1 hn2 hn1' hn2' heq
    have e1 := Int.toNat_le.mp hn1
    have e2 := Int.lt_toNat.mp hn2
    have e1' := Int.toNat_le.mp hn1'
    have e2' := Int.lt_toNat.mp hn2'
    simp only [lo', hi'] at e1 e2 e1' e2'
    have hmod : (n : ℤ) - N ≡ (n' : ℤ) - N [ZMOD Q] := by
      have : (n : ℤ) ≡ (n' : ℤ) [ZMOD Q] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simpa using heq
      exact Int.ModEq.sub_right _ this
    obtain ⟨haa, hnn⟩ := hdd l Q hQ a a' _ _ hal hal' (by omega) (by omega) (by omega) (by omega) hmod
    subst haa
    simp only [Prod.mk.injEq, true_and]
    omega
  have hm : ∀ l : Fin 3, R ≤ (digitSet l lo' hi').card := by
    intro l
    have hc := card_digitSet l lo' hi' (fun a _ => ⟨hlo' a, hwin a⟩)
    have hsum : (((digitSet l lo' hi').card : ℤ) : ℝ) = Q / 4 := by
      rw [hc, Int.cast_sum]
      have : ∀ a, (((hi' a - lo' a : ℤ)) : ℝ) = Q * (QM.T.endOf a - QM.T.startOf a) := by
        intro a; simp only [lo', hi']; push_cast; rw [(hex a).1, (hex a).2]; ring
      rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum, quarter_listMass]; ring
    have hR' : ((R : ℕ) : ℝ) = Q / 4 := by
      rw [hR, Nat.cast_div h4 (by norm_num)]; norm_num
    have : ((R : ℕ) : ℝ) ≤ ((digitSet l lo' hi').card : ℝ) := by
      rw [hR']; rw [← hsum]; norm_cast
    exact_mod_cast this
  have hint : ∀ l, InterpOK lo' hi' (gpZ Q R) l := fun l => interpOK_consec Q lo' hi' l (hres l) (hm l)
  exact ⟨hlo, hle, hint⟩


theorem blockStart : BlockStart := by
  intro m₁ m₂ m₃ QM S3 B hB q hq
  classical
  obtain ⟨vs, hvs, hqv⟩ := hq
  obtain ⟨Q0, hQ0⟩ := digits_distinct_list QM.T 0
  obtain ⟨Q1, hQ1⟩ := digits_distinct_list QM.T 1
  obtain ⟨Q2, hQ2⟩ := digits_distinct_list QM.T 2
  have hdd : ∀ l : Fin 3, ∀ Q : ℕ, Q0 + Q1 + Q2 ≤ Q → ∀ a a' (n n' : ℤ), listOf a = l → listOf a' = l →
      loW QM.T Q a ≤ n → n < hiW QM.T Q a → loW QM.T Q a' ≤ n' → n' < hiW QM.T Q a' →
        n ≡ n' [ZMOD Q] → a = a' ∧ n = n' := by
    intro l Q hQ; fin_cases l
    · exact hQ0 Q (by omega)
    · exact hQ1 Q (by omega)
    · exact hQ2 Q (by omega)
  obtain ⟨hc₁, hc₂, hc₃⟩ := QM.counts
  have hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l := by
    intro l; fin_cases l
    · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
  refine ⟨Q0 + Q1 + Q2, fun Q hgr hQ => ?_⟩
  obtain ⟨hQpos, h4, hex⟩ := hgr
  have : NeZero Q := ⟨hQpos.ne'⟩
  set R := Q / 4 with hR
  set N : ℤ := ((Q * shiftK QM.T : ℕ) : ℤ) with hN
  set lo' : Idx m₁ m₂ m₃ → ℤ := fun a => loW QM.T Q a + N
  set hi' : Idx m₁ m₂ m₃ → ℤ := fun a => hiW QM.T Q a + N
  have hlo : ∀ a, 0 ≤ loW QM.T Q a + N := by
    intro a
    have h1 : (0 : ℝ) ≤ ((loW QM.T Q a : ℤ) : ℝ) + (N : ℝ) := by
      rw [(hex a).1, hN]; push_cast
      have := shiftK_ge QM.T a
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h1
  have hle : ∀ a, loW QM.T Q a ≤ hiW QM.T Q a := by
    intro a
    have h1 : ((loW QM.T Q a : ℤ) : ℝ) ≤ ((hiW QM.T Q a : ℤ) : ℝ) := by
      rw [(hex a).1, (hex a).2]
      have := startOf_lt_endOf QM.T a
      have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQpos
      nlinarith
    exact_mod_cast h1
  have hlo' : ∀ a, 0 ≤ lo' a := hlo
  have hwin : ∀ a, lo' a ≤ hi' a := fun a => by simp only [lo', hi']; linarith [hle a]
  have hres : ∀ l : Fin 3, Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet l lo' hi') := by
    intro l ⟨a, n⟩ hd ⟨a', n'⟩ hd' heq
    obtain ⟨hal, hn1, hn2⟩ := mem_digitSet.mp hd
    obtain ⟨hal', hn1', hn2'⟩ := mem_digitSet.mp hd'
    simp only at hn1 hn2 hn1' hn2' heq
    have e1 := Int.toNat_le.mp hn1
    have e2 := Int.lt_toNat.mp hn2
    have e1' := Int.toNat_le.mp hn1'
    have e2' := Int.lt_toNat.mp hn2'
    simp only [lo', hi'] at e1 e2 e1' e2'
    have hmod : (n : ℤ) - N ≡ (n' : ℤ) - N [ZMOD Q] := by
      have : (n : ℤ) ≡ (n' : ℤ) [ZMOD Q] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simpa using heq
      exact Int.ModEq.sub_right _ this
    obtain ⟨haa, hnn⟩ := hdd l Q hQ a a' _ _ hal hal' (by omega) (by omega) (by omega) (by omega) hmod
    subst haa
    simp only [Prod.mk.injEq, true_and]
    omega
  have hm : ∀ l : Fin 3, R ≤ (digitSet l lo' hi').card := by
    intro l
    have hc := card_digitSet l lo' hi' (fun a _ => ⟨hlo' a, hwin a⟩)
    have hsum : (((digitSet l lo' hi').card : ℤ) : ℝ) = Q / 4 := by
      rw [hc, Int.cast_sum]
      have : ∀ a, (((hi' a - lo' a : ℤ)) : ℝ) = Q * (QM.T.endOf a - QM.T.startOf a) := by
        intro a; simp only [lo', hi']; push_cast; rw [(hex a).1, (hex a).2]; ring
      rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.mul_sum, quarter_listMass]; ring
    have hR' : ((R : ℕ) : ℝ) = Q / 4 := by
      rw [hR, Nat.cast_div h4 (by norm_num)]; norm_num
    have : ((R : ℕ) : ℝ) ≤ ((digitSet l lo' hi').card : ℝ) := by
      rw [hR']; rw [← hsum]; norm_cast
    exact_mod_cast this
  have hint : ∀ l, InterpOK lo' hi' (gpZ Q R) l := fun l => interpOK_consec Q lo' hi' l (hres l) (hm l)
  have hroot : ∀ s, gpZ Q R s ^ Q = 1 := gpZ_pow Q R
  have hξ0 : ∀ s, gpZ Q R s ≠ 0 := gpZ_ne_zero Q R
  have hBex : ∀ l, ∃ v : Idx m₁ m₂ m₃ → ℂ, listSum l v = 0 ∧ (∀ a, listOf a ≠ l → v a = 0) ∧
      MvPolynomial.eval v (B l) ≠ 0 := by
    intro l
    obtain ⟨v, hv0, hvB⟩ := exists_ker_list l (hne l) (S3.f l) ((S3.hf l).1.1) (B l) (hB l).1 (hB l).2
    refine ⟨fun a => if listOf a = l then v a else 0, ?_, fun a ha => by simp [ha], hvB⟩
    change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
      (if listOf a = l then v a else 0) = 0
    rw [← hv0]
    exact Finset.sum_congr rfl fun a ha => by rw [if_pos (Finset.mem_filter.mp ha).2]
  obtain ⟨ξ0, hI1, hI2, hI3, hI4⟩ := exists_initial lo' hi' hlo' hwin Q S3.f (gpZ Q R) hroot hξ0 B
    (fun l => (hB l).1) hBex hint q vs hvs hqv
  set x0 : Idx m₁ m₂ m₃ → ℤ → ℂ := fun a u => ξ0 a (u + N)
  have htN : ∀ s, gpZ Q R s ^ N = 1 := by
    intro s
    rw [hN, Nat.cast_mul, zpow_mul, zpow_natCast, zpow_natCast, hroot s, one_pow]
  have heval : ∀ s, evalArr QM.T Q x0 (gp Q s) = evalFamily (digitFamily lo' hi' ξ0) (gpZ Q R s) := by
    intro s; rw [gp_eq]; exact evalArr_shift QM.T Q N ξ0 _ (hξ0 s) (htN s) hlo
  refine ⟨x0, ⟨fun j s => ?_, fun j s => ?_, fun j s => ?_⟩, fun s => ?_⟩
  · rw [heval]; exact hI1 j s
  · rw [heval]; exact hI2 j s
  · have hd := hI3 j s
    have hv := hI1 j s
    rw [← heval] at hv
    have hval := heval s
    rw [gp_eq] at hval ⊢
    simp only [rootDer, basePt] at hd
    rw [← hval] at hd
    simp only [lo', hi'] at hd
    simp only [deriv_shift QM.T Q N ξ0 _ (hξ0 s) (htN s) hlo, mul_add, Finset.sum_add_distrib] at hd
    have hz : ∑ a, evalZX (gpZ Q R s ^ Q, evalArr QM.T Q x0 (gpZ Q R s)) (MvPolynomial.pderiv (some a) (S3.f j)) *
        ((N : ℂ) * (gpZ Q R s)⁻¹ * evalArr QM.T Q x0 (gpZ Q R s) a) = 0 := by
      have := sum_pderiv_pert j (S3.f j) (B j) (hB j).1 (evalArr QM.T Q x0 (gpZ Q R s))
        (by rw [← gp_eq]; exact hv) (fun a => (N : ℂ) * (gpZ Q R s)⁻¹ * evalArr QM.T Q x0 (gpZ Q R s) a)
      rw [hroot s, this]
      have hl : listSum j (fun a => (N : ℂ) * (gpZ Q R s)⁻¹ * evalArr QM.T Q x0 (gpZ Q R s) a) = 0 := by
        have : (fun a => (N : ℂ) * (gpZ Q R s)⁻¹ * evalArr QM.T Q x0 (gpZ Q R s) a) =
            ((N : ℂ) * (gpZ Q R s)⁻¹) • evalArr QM.T Q x0 (gpZ Q R s) := by
          funext a; simp [Pi.smul_apply, smul_eq_mul]
        rw [this, map_smul, ← gp_eq, hv, smul_zero]
      rw [hl, mul_zero]
    rw [hz, add_zero] at hd
    exact hd
  · rw [heval]; exact hI4 s

end Circle.QE2
