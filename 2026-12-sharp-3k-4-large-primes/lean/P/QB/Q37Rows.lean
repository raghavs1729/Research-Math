import P.QB.UpperWidth
import P.QB.Euler
import P.QB.RowReplace

/-!
# QB/Q37Rows — the evaluation rows of `J_X` on the full digits of one list

Objects for Q37 (quarter/roots.md l.149–221; paper part w3-roots, Lemmas `lem:w3-incidence`,
`lem:w3-unmarked`), in the Laurent evaluation convention of `QuarterMarkedData` (`evalArr`, `evalAt`):
* `digIdx T Q l` — the full digits of list `l` (pairs `(v, u)`, `u ∈ [⌈Q b_v⌉, ⌊Q e_v⌋]`), a finset;
  `DV T Q l` — tuples on them (the space of `Y`'s);
* `restr y` — a coefficient array restricted to the full digits of `l`;
* `rowAt T Q f l x t` — the row `Y ↦ J_X(Y)(t) = Σ_{v ∈ l} ∂_v f(t^Q, X(t)) Y_v(t)` as a functional;
* `row_restr` — the row applied to `restr y` is the sum used in `QuarterMarkedData.eq3`;
* `row_self` — Euler: the row at `t` applied to `restr x` is `n · f(t^Q, X(t))`, zero at a root;
* `finrank_DV_le` — `dim DV ≤ Q·mass_l + m_l`.
-/

open MvPolynomial Module

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- the full digits of list `l` -/
def digIdx (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) : Finset (Σ _ : Idx m₁ m₂ m₃, ℤ) :=
  (Finset.univ.filter fun v : Idx m₁ m₂ m₃ => listOf v = l).sigma (fullDigits T Q)

/-- tuples on the full digits of list `l` -/
abbrev DV (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) := digIdx T Q l → ℂ

/-- restriction of a coefficient array to the full digits of list `l` -/
def restr (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (y : Idx m₁ m₂ m₃ → ℤ → ℂ) : DV T Q l :=
  fun p => y p.1.1 p.1.2

/-- the evaluation row of `J_X` at `t` -/
def rowAt (T : Trio m₁ m₂ m₃) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) : Dual ℂ (DV T Q l) :=
  ∑ p : digIdx T Q l, (evalAt T Q x t (pderiv (some p.1.1) f) * t ^ p.1.2) • LinearMap.proj p

lemma rowAt_apply (T : Trio m₁ m₂ m₃) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) (c : DV T Q l) :
    rowAt T Q f l x t c = ∑ p : digIdx T Q l, evalAt T Q x t (pderiv (some p.1.1) f) * t ^ p.1.2 * c p := by
  simp [rowAt, LinearMap.sum_apply]

/-- the row applied to a restricted array is the `J_X` sum of `QuarterMarkedData.eq3` -/
lemma row_restr (T : Trio m₁ m₂ m₃) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (x y : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) :
    rowAt T Q f l x t (restr T Q l y) =
      ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
        evalAt T Q x t (pderiv (some v) f) * evalArr T Q y t v := by
  rw [rowAt_apply]
  simp only [evalArr, Finset.mul_sum]
  rw [Finset.sum_sigma']
  rw [← Finset.sum_coe_sort ((Finset.univ.filter fun v : Idx m₁ m₂ m₃ => listOf v = l).sigma
    (fullDigits T Q))]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [restr]; ring

/-- `g(t^Q, X(t))` for a monomial variable `x_v` -/
lemma evalAt_X (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) (v : Idx m₁ m₂ m₃) :
    evalAt T Q x t (X (some v)) = evalArr T Q x t v := by
  simp [evalAt]

/-- **Euler**: the row at `t` applied to `X` is `n · f(t^Q, X(t))` -/
lemma row_self (T : Trio m₁ m₂ m₃) (Q : ℕ) {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3}
    (hf : OnlyList l f) {n : ℕ} (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) :
    rowAt T Q f l x t (restr T Q l x) = n * evalAt T Q x t f := by
  rw [row_restr]
  have h := congrArg (evalAt T Q x t) (euler_list l f hf n hn)
  simp only [evalAt, map_sum, map_mul, nsmul_eq_mul] at h
  simp only [map_natCast] at h
  simp only [evalAt, ← evalAt_X T Q x t]
  rw [← h]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_comm]

/-- number of arcs of list `l` -/
def mL (l : Fin 3) : ℕ := (Finset.univ.filter fun v : Idx m₁ m₂ m₃ => listOf v = l).card

lemma finrank_DV (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) :
    finrank ℂ (DV T Q l) = (digIdx T Q l).card := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

lemma card_fullDigits_le (T : Trio m₁ m₂ m₃) (Q : ℕ) (v : Idx m₁ m₂ m₃) (hv : T.startOf v ≤ T.endOf v) :
    ((fullDigits T Q v).card : ℝ) ≤ Q * (T.endOf v - T.startOf v) + 1 := by
  rw [fullDigits, Int.card_Icc]
  have h1 := Int.floor_le ((Q : ℝ) * T.endOf v)
  have h2 := Int.le_ceil ((Q : ℝ) * T.startOf v)
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  rcases le_or_gt (⌊(Q : ℝ) * T.endOf v⌋ + 1 - ⌈(Q : ℝ) * T.startOf v⌉) 0 with h | h
  · rw [Int.toNat_of_nonpos h]
    simp only [Nat.cast_zero]
    nlinarith
  · have : ((⌊(Q : ℝ) * T.endOf v⌋ + 1 - ⌈(Q : ℝ) * T.startOf v⌉).toNat : ℝ) =
        ((⌊(Q : ℝ) * T.endOf v⌋ + 1 - ⌈(Q : ℝ) * T.startOf v⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
    rw [this]
    push_cast
    nlinarith

lemma startOf_le_endOf (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃) : T.startOf v ≤ T.endOf v := by
  rcases v with i | i | i
  · exact (T.A.pos i).le
  · exact (T.B.pos i).le
  · exact (T.C.pos i).le

lemma sum_list_eq (T : Trio m₁ m₂ m₃) (l : Fin 3) :
    ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), (T.endOf v - T.startOf v) =
      ![T.A.mass, T.B.mass, T.C.mass] l := by
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  fin_cases l <;> simp [listOf, Trio.endOf, Trio.startOf, ArcList.mass]

/-- `dim DV ≤ Q · mass_l + m_l` -/
lemma finrank_DV_le (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) :
    (finrank ℂ (DV T Q l) : ℝ) ≤ Q * ![T.A.mass, T.B.mass, T.C.mass] l + mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l := by
  rw [finrank_DV, digIdx, Finset.card_sigma, ← sum_list_eq T l, mL, Nat.cast_sum, Finset.mul_sum,
    Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa using card_fullDigits_le T Q v (startOf_le_endOf T v)

end Circle.QB
