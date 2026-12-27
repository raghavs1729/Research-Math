import P.QB.Q38Bundle
import P.Fuchs.GenRank
import P.QA.MaxRankPt

/-!
# QB/Q38Laurent — the elementary parts of `Q38Det`

* `LaurentFn` (`t ↦ t^a P(t)` on `ℂ^×`), closed under sums, products and determinants; a nonzero one has finitely
  many zeros (`LaurentFn.finite_zeros`).
* the entries of `ω(t^Q, X(t))` are Laurent polynomials, with a common window (`omegaT_laurentOn`);
* for data of Q37, the kernel of `ω(t^Q, X(t))` has dimension `|Idx| − 2r` for all but finitely many `t ≠ 0`
  (`omegaT_ker_generic`: rank `≤ 2r` at every point (`Fuchs.rank_contract_le_twoR`), `= 2r` at one point
  ((b) of `QuarterMarkedData`), so a `2r`-minor is a nonzero Laurent polynomial).
`Q38Det2` is `Q38Det` without these two fields, with `p = |Idx| − 2r`; `q38Det_of2 : Q38Det2 → Q38Det`.
-/

open MvPolynomial Matrix Module

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- `g(t) = t^a P(t)` on `ℂ^×` for a polynomial `P` -/
def LaurentFn (g : ℂ → ℂ) : Prop :=
  ∃ (a : ℤ) (P : Polynomial ℂ), ∀ t : ℂ, t ≠ 0 → g t = t ^ a * P.eval t

namespace LaurentFn

lemma const (c : ℂ) : LaurentFn fun _ => c := ⟨0, Polynomial.C c, fun t _ => by simp⟩

lemma zpow (k : ℤ) : LaurentFn fun t => t ^ k := ⟨k, 1, fun t _ => by simp⟩

lemma add {g h : ℂ → ℂ} (hg : LaurentFn g) (hh : LaurentFn h) : LaurentFn fun t => g t + h t := by
  obtain ⟨a, P, hP⟩ := hg
  obtain ⟨b, R, hR⟩ := hh
  refine ⟨min a b, Polynomial.X ^ (a - min a b).toNat * P + Polynomial.X ^ (b - min a b).toNat * R,
    fun t ht => ?_⟩
  dsimp only
  rw [hP t ht, hR t ht]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have e1 : t ^ a = t ^ min a b * t ^ (a - min a b).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ ht]; congr 1; omega
  have e2 : t ^ b = t ^ min a b * t ^ (b - min a b).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ ht]; congr 1; omega
  rw [e1, e2]; ring

lemma mul {g h : ℂ → ℂ} (hg : LaurentFn g) (hh : LaurentFn h) : LaurentFn fun t => g t * h t := by
  obtain ⟨a, P, hP⟩ := hg
  obtain ⟨b, R, hR⟩ := hh
  refine ⟨a + b, P * R, fun t ht => ?_⟩
  dsimp only
  rw [hP t ht, hR t ht, Polynomial.eval_mul, zpow_add₀ ht]; ring

lemma sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} (hg : ∀ i ∈ s, LaurentFn (g i)) :
    LaurentFn fun t => ∑ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self _ _)).add (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

lemma prod {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} (hg : ∀ i ∈ s, LaurentFn (g i)) :
    LaurentFn fun t => ∏ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

lemma det {n : Type*} [Fintype n] [DecidableEq n] {M : ℂ → Matrix n n ℂ}
    (hM : ∀ i j, LaurentFn fun t => M t i j) : LaurentFn fun t => (M t).det := by
  simp only [Matrix.det_apply]
  refine sum _ fun σ _ => ?_
  have hs : LaurentFn fun t => ((Equiv.Perm.sign σ : ℤ) : ℂ) := const _
  have := hs.mul (prod Finset.univ fun i _ => hM (σ i) i)
  have e : (fun t => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M t (σ i) i) =
      fun t => Equiv.Perm.sign σ • ∏ i, M t (σ i) i :=
    funext fun t => by rw [Units.smul_def, zsmul_eq_mul]
  exact e ▸ this

/-- a Laurent function nonzero at one point of `ℂ^×` has finitely many zeros there -/
lemma finite_zeros {g : ℂ → ℂ} (hg : LaurentFn g) {t₀ : ℂ} (ht₀ : t₀ ≠ 0) (hg₀ : g t₀ ≠ 0) :
    ∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S → g t ≠ 0 := by
  classical
  obtain ⟨a, P, hP⟩ := hg
  have hP0 : P ≠ 0 := by
    rintro rfl; rw [hP t₀ ht₀] at hg₀; simp at hg₀
  refine ⟨P.roots.toFinset, fun t ht hS h0 => hS ?_⟩
  rw [hP t ht] at h0
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
  exact (mul_eq_zero.1 h0).resolve_left (zpow_ne_zero _ ht)

/-- a Laurent function is `LaurentOn` some window -/
lemma laurentOn {g : ℂ → ℂ} (hg : LaurentFn g) : ∃ a b : ℤ, LaurentOn g a b := by
  obtain ⟨a, P, hP⟩ := hg
  refine ⟨a, a + P.natDegree, fun k => P.coeff (k - a).toNat, fun t ht => ?_⟩
  rw [hP t ht, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_nbij' (fun i => (i : ℤ) + a) (fun k => (k - a).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro i _; simp
  · intro k hk; rw [Finset.mem_Icc] at hk; show (((k - a).toNat : ℕ) : ℤ) + a = k; omega
  · intro i _
    simp only [add_sub_cancel_right, Int.toNat_natCast]
    rw [zpow_add₀ ht, zpow_natCast]; ring

end LaurentFn

lemma LaurentOn.mono {g : ℂ → ℂ} {a b a' b' : ℤ} (h : LaurentOn g a b) (ha : a' ≤ a) (hb : b ≤ b') :
    LaurentOn g a' b' := by
  classical
  obtain ⟨c, hc⟩ := h
  refine ⟨fun k => if k ∈ Finset.Icc a b then c k else 0, fun t ht => ?_⟩
  rw [hc t ht]
  dsimp only
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc ha hb)]
  · exact Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
  · intro k _ hk; rw [if_neg hk, zero_mul]

lemma LaurentFn.neg {g : ℂ → ℂ} (hg : LaurentFn g) : LaurentFn fun t => -g t := by
  obtain ⟨a, P, hP⟩ := hg
  exact ⟨a, -P, fun t ht => by dsimp only; rw [hP t ht, Polynomial.eval_neg]; ring⟩

lemma evalArr_laurentFn (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (u : Idx m₁ m₂ m₃) :
    LaurentFn fun t => evalArr T Q x t u :=
  LaurentFn.sum _ fun k _ => (LaurentFn.const _).mul (LaurentFn.zpow k)

lemma tauZ_laurentFn (T : Trio m₁ m₂ m₃) (Q : ℕ) (u v w : Idx m₁ m₂ m₃) :
    LaurentFn fun t : ℂ => T.tauZ (t ^ Q) u v w := by
  have hm : ∀ a b c, LaurentFn fun t : ℂ => (t ^ Q) ^ (-(T.K a b c)) := fun a b c =>
    ⟨(Q : ℤ) * -(T.K a b c), 1, fun t _ => by dsimp only; rw [← zpow_natCast, ← _root_.zpow_mul]; simp⟩
  rcases u with u | u | u <;> rcases v with v | v | v <;> rcases w with w | w | w <;>
    simp only [Trio.tauZ, altExtend] <;>
    first
    | exact hm _ _ _
    | exact (hm _ _ _).neg
    | exact LaurentFn.const 0

lemma omegaT_laurentFn (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (v w : Idx m₁ m₂ m₃) :
    LaurentFn fun t => omegaT T Q x t v w := by
  simp only [omegaT, omegaAt, contract]
  exact LaurentFn.sum _ fun u _ => (evalArr_laurentFn T Q x u).mul (tauZ_laurentFn T Q u v w)

/-- the entries of `ω(t^Q, X(t))` are Laurent polynomials with a common window -/
theorem omegaT_laurentOn (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) :
    ∃ a b : ℤ, ∀ v w, LaurentOn (fun t => omegaT T Q x t v w) a b := by
  choose a b h using fun v w => (omegaT_laurentFn T Q x v w).laurentOn
  set M : ℤ := ∑ v, ∑ w, (|a v w| + |b v w|)
  have hM : ∀ v w, |a v w| + |b v w| ≤ M := fun v w => by
    have h1 : |a v w| + |b v w| ≤ ∑ w', (|a v w'| + |b v w'|) :=
      Finset.single_le_sum (f := fun w' => |a v w'| + |b v w'|) (fun _ _ => by positivity)
        (Finset.mem_univ w)
    have h2 : ∑ w', (|a v w'| + |b v w'|) ≤ M :=
      Finset.single_le_sum (f := fun v' => ∑ w', (|a v' w'| + |b v' w'|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ v)
    linarith
  refine ⟨-M, M, fun v w => (h v w).mono ?_ ?_⟩
  · have := hM v w; have := neg_abs_le (a v w); have := abs_nonneg (b v w); linarith
  · have := hM v w; have := le_abs_self (b v w); have := abs_nonneg (a v w); linarith

/-- for data of Q37, the kernel of `ω(t^Q, X(t))` has dimension `|Idx| − 2r` off a finite set -/
theorem omegaT_ker_generic (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) {t₀ : ℂ}
    (ht₀ : t₀ ≠ 0) (hr : (omegaT T Q x t₀).rank = twoR T) :
    ∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S →
      finrank ℂ (LinearMap.ker (omegaT T Q x t).mulVecLin) = Fintype.card (Idx m₁ m₂ m₃) - twoR T := by
  classical
  obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero (omegaT T Q x t₀) (twoR T) hr.ge
  have hg : LaurentFn fun t => ((omegaT T Q x t).submatrix r c).det :=
    LaurentFn.det fun i j => omegaT_laurentFn T Q x (r i) (c j)
  obtain ⟨S, hS⟩ := hg.finite_zeros ht₀ hrc
  refine ⟨S, fun t ht htS => ?_⟩
  have h1 := Fuchs.le_rank_of_det_submatrix_ne_zero _ r c (hS t ht htS)
  have h2 : (omegaT T Q x t).rank ≤ twoR T := Fuchs.rank_contract_le_twoR T (pow_ne_zero Q ht) _
  have h3 := LinearMap.finrank_range_add_finrank_ker (omegaT T Q x t).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h3
  have h4 := (omegaT T Q x t).finrank_range_mulVecLin
  omega

/-- **the section `Σ` of `det ℋ` at the quarter** (`lem:w3-detH`), with `p_H = |Idx| − 2r ≥ 2` -/
def Q38Det2 : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → Q₀ ≤ Q →
      ∀ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ), QuarterMarkedData QM S3 l Q x tm →
        2 ≤ Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T ∧
        ∃ (ord : ∀ I : Finset (Idx m₁ m₂ m₃), I.card = Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T →
            Fin (Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T) ≃ I)
          (Sig : Finset (Idx m₁ m₂ m₃) → ℂ → ℂ),
          (∀ I, I.card = Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T →
            LaurentOn (Sig I) (∑ i ∈ I, ⌈(Q : ℝ) * QM.T.startOf i⌉) (∑ i ∈ I, ⌊(Q : ℝ) * QM.T.endOf i⌋)) ∧
          (∃ I t, I.card = Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T ∧ t ≠ 0 ∧ Sig I t ≠ 0) ∧
          (∃ S : Finset ℂ, ∀ t, t ≠ 0 → t ∉ S →
            ∃ B : Matrix (Idx m₁ m₂ m₃) (Fin (Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T)) ℂ,
            (∀ k, omegaT QM.T Q x t *ᵥ (fun i => B i k) = 0) ∧
            ∀ I (hI : I.card = Fintype.card (Idx m₁ m₂ m₃) - twoR QM.T),
              Sig I t = (Matrix.of fun a b => B (ord I hI a) b).det)

/-- **`Q38Det` from `Q38Det2`** (Laurent entries and generic kernel dimension proved) -/
theorem q38Det_of2 (h : Q38Det2) : Q38Det := by
  intro hQU m₁ m₂ m₃ QM S3 l hW
  obtain ⟨q₀, Q₀, hq₀, h'⟩ := h hQU QM S3 l hW
  refine ⟨q₀, Q₀, hq₀, fun Q hQ hQ0 x tm hmd => ?_⟩
  obtain ⟨h2, ord, Sig, hS, hne, hP⟩ := h' Q hQ hQ0 x tm hmd
  obtain ⟨t₀, ht₀, hr⟩ := hmd.generic_rank
  exact ⟨_, ord, Sig, h2, omegaT_laurentOn QM.T Q x, omegaT_ker_generic QM.T Q x ht₀ hr, hS, hne, hP⟩

end Circle.QB
