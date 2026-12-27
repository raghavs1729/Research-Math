import P.QD.QSectDefs2
import P.QD.QSectCount1

/-!
# QD/QSectCount — F2: the count of `lem:w3-section` (a) for the substituted system

`siegelSection : SiegelSectionStmt`, from `countCore`, the polynomial model of the substitution (`polyBound`: the
`T`-coefficients of `σ(f)` are polynomials in `p` of degree bounded independently of `Q`) and `siegelNum`.
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

namespace Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

local notation "PP" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)

theorem PolyLp.mono {d d' : ℕ} {g : Lp} (h : PolyLp d g) (hd : d ≤ d') : PolyLp d' g := fun e => by
  obtain ⟨q, hq, hc⟩ := h e; exact ⟨q, hq.trans hd, hc⟩

theorem PolyLp.zero (d : ℕ) : PolyLp d (0 : Lp) := fun e => ⟨0, by simp, by simp⟩

theorem PolyLp.add {d : ℕ} {f g : Lp} (hf : PolyLp d f) (hg : PolyLp d g) : PolyLp d (f + g) := fun e => by
  obtain ⟨q, hq, hc⟩ := hf e
  obtain ⟨q', hq', hc'⟩ := hg e
  refine ⟨q + q', (MvPolynomial.totalDegree_add _ _).trans (max_le hq hq'), ?_⟩
  rw [map_add, ← hc, ← hc']; rfl

theorem PolyLp.sum {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → Lp) (h : ∀ i ∈ s, PolyLp d (f i)) :
    PolyLp d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyLp.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PolyLp.CT (q : PP) (u : ℤ) :
    PolyLp q.totalDegree (LaurentPolynomial.C (algebraMap PP (Fp m₁ m₂ m₃) q) * LaurentPolynomial.T u : Lp) := by
  classical
  intro e
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ⟨q, le_rfl, rfl⟩
  · exact ⟨0, by simp, by simp⟩

theorem PolyLp.mul {d d' : ℕ} {f g : Lp} (hf : PolyLp d f) (hg : PolyLp d' g) : PolyLp (d + d') (f * g) := by
  classical
  choose q hq hc using hf
  choose q' hq' hc' using hg
  have hgrep : g = ∑ u ∈ g.coeff.support, LaurentPolynomial.C (g.coeff u) * LaurentPolynomial.T u := by
    ext e
    rw [coeff_window]
    split_ifs with h
    · rfl
    · exact Finsupp.notMem_support_iff.1 h
  intro e
  refine ⟨∑ u ∈ g.coeff.support, q (e - u) * q' u, ?_, ?_⟩
  · exact MvPolynomial.totalDegree_finsetSum_le fun u _ =>
      (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hq _) (hq' _))
  · conv_lhs => rw [hgrep]
    rw [coeff_mul_window, map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_mul, ← hc, ← hc']

/-- the `T`-coefficients of `σ(f)` are polynomials in `p` of degree bounded independently of `Q` -/
theorem polyBound (T : Trio m₁ m₂ m₃) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ∃ d : ℕ, ∀ (Q : ℕ) [NeZero Q], PolyLp d (QC.sigmaH T Q f) := by
  classical
  have hC : ∀ c : ℂ, PolyLp 0 (LaurentPolynomial.C (algebraMap ℂ (Fp m₁ m₂ m₃) c) : Lp) := by
    intro c
    have h := PolyLp.CT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (MvPolynomial.C c) 0
    rw [LaurentPolynomial.T_zero, mul_one, MvPolynomial.totalDegree_C] at h
    exact h
  have hT : ∀ n : ℤ, PolyLp 0 (LaurentPolynomial.T n : Lp) := by
    intro n
    have h := PolyLp.CT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) 1 n
    rw [map_one, map_one, one_mul, MvPolynomial.totalDegree_one] at h
    exact h
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun Q _ => ?_⟩
    rw [QC.sigmaH_apply, substLaurent, MvPolynomial.aeval_C]
    exact hC c
  | add p q hp hq =>
    obtain ⟨d, hd⟩ := hp
    obtain ⟨d', hd'⟩ := hq
    refine ⟨max d d', fun Q _ => ?_⟩
    rw [map_add]
    exact ((hd Q).mono (le_max_left _ _)).add ((hd' Q).mono (le_max_right _ _))
  | mul_X p o hp =>
    obtain ⟨d, hd⟩ := hp
    refine ⟨d + 1, fun Q _ => ?_⟩
    rw [map_mul]
    refine (hd Q).mul ?_
    cases o with
    | none =>
      have e : QC.sigmaH T Q (MvPolynomial.X none) = LaurentPolynomial.T (Q : ℤ) := by
        rw [QC.sigmaH_apply, substLaurent, MvPolynomial.aeval_X]; rfl
      rw [e]; exact (hT _).mono (Nat.zero_le _)
    | some a =>
      have e : QC.sigmaH T Q (MvPolynomial.X (some a)) = ∑ a', LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃)
          (MvPolynomial.X a' : PP)) * gLaurent T Q a' a := by
        rw [QC.sigmaH_apply, substLaurent, MvPolynomial.aeval_X]; rfl
      rw [e]
      refine PolyLp.sum _ _ fun a' _ => ?_
      have h1 : PolyLp 1 (LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (MvPolynomial.X a' : PP)) : Lp) := by
        have h := PolyLp.CT (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (MvPolynomial.X a') 0
        rw [LaurentPolynomial.T_zero, mul_one, MvPolynomial.totalDegree_X] at h
        exact h
      have h2 : PolyLp 0 (gLaurent T Q a' a) := by
        unfold gLaurent
        split_ifs
        · refine PolyLp.sum _ _ fun u _ => ?_
          have := (hC (zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q (fun _ => true) (listOf a) u)).mul (hT u)
          simpa using this
        · exact PolyLp.zero 0
      simpa using h1.mul h2

/-- **F2** -/
theorem siegelSection : SiegelSectionStmt := by
  classical
  intro m₁ m₂ m₃ QM t n ε hε
  choose d hd using fun (i : Fin t) (a : Idx m₁ m₂ m₃) => polyBound QM.T (n i a)
  set c := ∑ i, ∑ a, d i a with hc
  have hdc : ∀ i a, d i a ≤ c := fun i a =>
    (Finset.single_le_sum (f := fun a => d i a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun i => ∑ a, d i a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  set w : ℝ := ∑ a : Idx m₁ m₂ m₃, |QM.T.endOf a - QM.T.startOf a| with hw
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set s := Fintype.card (Idx m₁ m₂ m₃) with hs
  set ρ : ℝ := ε / (((s : ℝ) + 1) * (w + ε + 1)) with hρ
  have hden : 0 < ((s : ℝ) + 1) * (w + ε + 1) := by positivity
  have hρ0 : 0 < ρ := div_pos hε hden
  obtain ⟨b, hb⟩ := siegelNum s c ρ hρ0
  refine ⟨b, 1, fun Q _ hQ => ?_⟩
  rintro ⟨y₀, hy0, hsol, hwin⟩
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hfl : 0 ≤ ⌊ε * Q⌋ := Int.floor_nonneg.2 (by positivity)
  set k := ⌊ε * Q⌋.toNat with hk
  have hkz : (k : ℤ) = ⌊ε * Q⌋ := Int.toNat_of_nonneg hfl
  set B : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉ with hB
  set E : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ with hE
  set Nn := ∑ a, (Finset.Icc (B a) (E a + k)).card with hNn
  -- `0 < N`
  obtain ⟨a₀, ha₀⟩ : ∃ a, y₀ a ≠ 0 := by
    by_contra h; exact hy0 (funext fun a => not_not.1 (not_exists.1 h a))
  obtain ⟨e₀, he₀⟩ : (y₀ a₀).coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h; apply ha₀; ext n; rw [h]; rfl
  have hN0 : 0 < Nn := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun a => (Finset.Icc (B a) (E a + k)).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a₀))
    refine Finset.card_pos.2 ⟨e₀, ?_⟩
    have := hwin a₀ e₀ he₀
    rw [Finset.mem_Icc]
    exact ⟨this.1, le_trans this.2 (le_add_of_nonneg_right (Int.natCast_nonneg k))⟩
  -- `ρ N ≤ k + 1`
  have hk1 : ε * Q < (k : ℝ) + 1 := by
    have := Int.lt_floor_add_one (ε * Q)
    have e : ((k : ℤ) : ℝ) = (⌊ε * Q⌋ : ℝ) := by rw [hkz]
    rw [← e] at this
    exact_mod_cast this
  have hk2 : (k : ℝ) ≤ ε * Q := by
    have := Int.floor_le (ε * Q)
    have e : ((k : ℤ) : ℝ) = (⌊ε * Q⌋ : ℝ) := by rw [hkz]
    rw [← e] at this
    exact_mod_cast this
  have hcard : ∀ a, ((Finset.Icc (B a) (E a + k)).card : ℝ) ≤
      Q * |QM.T.endOf a - QM.T.startOf a| + (ε * Q + 1) := by
    intro a
    rw [Int.card_Icc]
    have h1 : ((E a : ℤ) : ℝ) ≤ Q * QM.T.endOf a := Int.floor_le _
    have h2 : (Q : ℝ) * QM.T.startOf a ≤ ((B a : ℤ) : ℝ) := Int.le_ceil _
    have h3 : (Q : ℝ) * (QM.T.endOf a - QM.T.startOf a) ≤ Q * |QM.T.endOf a - QM.T.startOf a| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have h4 : (((E a + k + 1 - B a : ℤ)) : ℝ) ≤ Q * |QM.T.endOf a - QM.T.startOf a| + (ε * Q + 1) := by
      push_cast; nlinarith
    have h5 : (0 : ℝ) ≤ Q * |QM.T.endOf a - QM.T.startOf a| + (ε * Q + 1) := by positivity
    rcases le_total 0 (E a + k + 1 - B a) with h | h
    · have : (((E a + k + 1 - B a).toNat : ℤ)) = E a + k + 1 - B a := Int.toNat_of_nonneg h
      have e : (((E a + k + 1 - B a).toNat : ℕ) : ℝ) = ((E a + k + 1 - B a : ℤ) : ℝ) := by
        rw [← this]; push_cast; rfl
      rw [e]; exact h4
    · rw [Int.toNat_of_nonpos h]; simpa using h5
  have hNle : (Nn : ℝ) ≤ Q * w + s * (ε * Q + 1) := by
    rw [hNn, Nat.cast_sum]
    calc ∑ a, ((Finset.Icc (B a) (E a + k)).card : ℝ)
        ≤ ∑ a : Idx m₁ m₂ m₃, (Q * |QM.T.endOf a - QM.T.startOf a| + (ε * Q + 1)) :=
          Finset.sum_le_sum fun a _ => hcard a
      _ = Q * w + s * (ε * Q + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρN : ρ * (Nn : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 : (Nn : ℝ) ≤ Q * (((s : ℝ) + 1) * (w + ε + 1)) := by
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      nlinarith [mul_nonneg hs0 hw0, mul_nonneg hs0 hε.le, mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ Q - 1),
        mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ Q - 1), mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ Q - 1)]
    have h2 : ρ * (Nn : ℝ) ≤ ε * Q := by
      rw [hρ, div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
    push_cast
    linarith
  have hnum := hb Nn (k + 1) hN0 hρN
  obtain ⟨cf, hcf1, hcf2, hcf3, hcf4⟩ := countCore (σ := Idx m₁ m₂ m₃) t (fun i a => QC.sigmaH QM.T Q (n i a)) c b k
    (fun i a => (hd i a Q).mono (hdc i a)) B E hnum y₀ hy0 hsol hwin
  refine ⟨cf, hcf1, fun a u hu => hcf2 a u ?_, hcf3, fun i => ?_⟩
  · rw [Finset.mem_Icc, hkz]; exact hu
  · have := hcf4 i
    rw [hkz] at this
    exact this

end Circle.QSect
