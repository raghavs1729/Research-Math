import P.Poly.CurveModel
import P.Poly.GeometricRun

/-!
# B4.13: the active cover is a power map (spectralcover.md l.1–141), from the named curve hypothesis

Setting: `C : CurveFunctionField F Pt` (the named hypothesis of `CurveModel`), `z ∈ F` nonconstant (the map
`z : C → P¹`), `P_*` a point with `ord_{P_*}(z − 1) = 1` (unramified over `z = 1`). The input of
"The two endpoint fibers" is, for arbitrarily large `Q`, a family `f_k ∈ F` (`k < Q`, the Fourier coefficients
of the polar coefficient `f` on the base change) satisfying (2),
`div f_k + P_* + Σ_P ⌊(k/Q) n_P⌋ P ≥ 0` for `f_k ≠ 0` (`n_P = ord_P z`), with more than `(1 − a)Q` of them
nonzero, `a < 1/2` (l.105–111, via `GeometricRun`). The first two sections of the source (the single polar
point and the Fourier decomposition on the normalized base change) produce this input from the §4 objects,
which are not formalized; they are hypotheses here.

Conclusion `power_cover` (l.112–141): with `d = Σ_P max(n_P, 0)` (the degree of `z`), some `w ∈ F` has
`F = ℂ(w)` (so `C ≅ P¹_w`), `z = w^d` and `w(P_*) = 1` (`ord_{P_*}(w − 1) > 0`).
Steps: (2) has degree `1 − c(k/Q)`, so `c(k/Q) ≤ 1` (`cfrac_le_one_of`); with `b ≥ 3` points over `0, ∞`
the pairing count contradicts the run count (`card_support_le_two`); so `div z = e(P₀ − P_∞)`
(`two_points`); for nonintegral `ek/Q`, (2) has degree `0`, forcing `div f_k = P_∞ − P_* − j(P₀ − P_∞)`
(`divisor_good`), so the `j = ⌊ek/Q⌋` are congruent modulo the order `m` of `[P₀ − P_∞]`; `m ≥ 2` contradicts
the run count (`card_good_le`); hence `P₀ − P_∞ = div w`, and `z/w^e` is constant.
`power_cover_of_run` takes the run in the source's form (residue polynomial `Σ r_k T^k ≠ 0` vanishing at
`N ≥ (1 − a)Q` consecutive `Q`-th roots of unity) and gets the count from `GeometricRun` (`count_of_run`).
-/

open Finset

namespace CirclePlan.Poly

namespace CurveFunctionField

variable {F Pt : Type*} [Field F] [Algebra ℂ F] [DecidableEq F] [DecidableEq Pt] (C : CurveFunctionField F Pt)

omit [DecidableEq F] [DecidableEq Pt] in
theorem divisor_neg {f : F} (hf : f ≠ 0) : C.divisor (-f) = C.divisor f := by
  rw [neg_eq_neg_one_mul, show (-1 : F) = algebraMap ℂ F (-1) by simp,
    C.divisor_algebraMap_mul (by norm_num) hf]

omit [DecidableEq F] in
/-- the sum of the terms of (2) is `1 − c(α)` -/
theorem sum_terms_eq {z f : F} (hz : z ≠ 0) (hf : f ≠ 0) (Ps : Pt) (α : ℝ) :
    ((∑ P ∈ (C.divisor f).support ∪ (C.divisor z).support ∪ {Ps},
      (C.divisor f P + (if P = Ps then 1 else 0) + ⌊α * C.divisor z P⌋) : ℤ) : ℝ) =
      1 - cfrac (fun P : (C.divisor z).support => C.divisor z P) α := by
  set S := (C.divisor f).support ∪ (C.divisor z).support ∪ {Ps}
  have hfS : (C.divisor f).support ⊆ S := fun P hP => by simp [S, hP]
  have hzS : (C.divisor z).support ⊆ S := fun P hP => by simp [S, hP]
  have hPs : Ps ∈ S := by simp [S]
  have h1 : ∑ P ∈ S, (if P = Ps then (1 : ℤ) else 0) = 1 := by simp [hPs]
  rw [sum_add_distrib, sum_add_distrib, C.sum_divisor_eq_zero hf hfS, h1,
    ← sum_subset hzS (fun P _ hP => by rw [Finsupp.notMem_support_iff.mp hP]; simp)]
  have hdeg : ∑ P ∈ (C.divisor z).support, ((C.divisor z P : ℤ) : ℝ) = 0 := by
    exact_mod_cast C.sum_divisor_eq_zero hz subset_rfl
  push_cast
  rw [cfrac, sum_coe_sort (C.divisor z).support (fun P => Int.fract (α * C.divisor z P))]
  have : ∑ P ∈ (C.divisor z).support, ((⌊α * C.divisor z P⌋ : ℤ) : ℝ) =
      α * ∑ P ∈ (C.divisor z).support, ((C.divisor z P : ℤ) : ℝ) -
        ∑ P ∈ (C.divisor z).support, Int.fract (α * C.divisor z P) := by
    rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun P _ => ?_; rw [Int.fract]; ring
  rw [this, hdeg]; ring

omit [DecidableEq F] in
/-- (2) forces `c(α) ≤ 1` -/
theorem cfrac_le_one_of {z f : F} (hz : z ≠ 0) (hf : f ≠ 0) (Ps : Pt) (α : ℝ)
    (h2 : ∀ P, 0 ≤ C.divisor f P + (if P = Ps then 1 else 0) + ⌊α * C.divisor z P⌋) :
    cfrac (fun P : (C.divisor z).support => C.divisor z P) α ≤ 1 := by
  have h := C.sum_terms_eq hz hf Ps α
  have h0 : (0 : ℝ) ≤ ((∑ P ∈ (C.divisor f).support ∪ (C.divisor z).support ∪ {Ps},
      (C.divisor f P + (if P = Ps then 1 else 0) + ⌊α * C.divisor z P⌋) : ℤ) : ℝ) := by
    exact_mod_cast sum_nonneg fun P _ => h2 P
  linarith

/-- with `b ≥ 3` points over `0` and `∞`, the pairing count contradicts the run count -/
theorem card_support_le_two {z : F} (hz : z ≠ 0) (Ps : Pt) {a : ℝ} (ha : a < 1 / 2)
    (hfam : ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ ∃ f : ℕ → F,
      (∀ k < Q, f k ≠ 0 → ∀ P, 0 ≤ C.divisor (f k) P + (if P = Ps then 1 else 0) +
        ⌊(k : ℝ) / Q * C.divisor z P⌋) ∧
      (1 - a) * Q < ((range Q).filter fun k => f k ≠ 0).card) :
    (C.divisor z).support.card ≤ 2 := by
  by_contra hb
  push Not at hb
  set n : (C.divisor z).support → ℤ := fun P => C.divisor z P
  have hn : ∀ P, n P ≠ 0 := fun P => Finsupp.mem_support_iff.mp P.2
  have hcard : 3 ≤ Fintype.card (C.divisor z).support := by rw [Fintype.card_coe]; omega
  set M := ∑ P, (n P).natAbs
  obtain ⟨Q, hQ, f, h2, hcount⟩ := hfam (⌈(M : ℝ) / (1 / 2 - a)⌉₊ + 1)
  have hQ0 : 0 < Q := by omega
  have hsub : ((range Q).filter fun k => f k ≠ 0) ⊆
      (range Q).filter fun k : ℕ => cfrac n ((k : ℝ) / Q) ≤ 1 := by
    intro k hk
    obtain ⟨hkQ, hfk⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hkQ, C.cfrac_le_one_of hz hfk Ps _ (h2 k (mem_range.mp hkQ) hfk)⟩
  have h1 := (card_le_card hsub).trans ((card_cfrac_le_one_le n hcard Q).trans
    (Nat.add_le_add_left (card_exceptional_le n hn hQ0) _))
  have h3 : (((Q - 1) / 2 : ℕ) : ℝ) ≤ Q / 2 := by
    have : (Q - 1) / 2 * 2 ≤ Q := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have : (((Q - 1) / 2 : ℕ) : ℝ) * 2 ≤ Q := by exact_mod_cast this
    linarith
  have h4 : (1 - a) * Q < Q / 2 + M := by
    have : (((range Q).filter fun k => f k ≠ 0).card : ℝ) ≤ ((Q - 1) / 2 : ℕ) + M := by exact_mod_cast h1
    linarith
  have h5 : (M : ℝ) / (1 / 2 - a) < Q := by
    have := Nat.le_ceil ((M : ℝ) / (1 / 2 - a))
    have : (⌈(M : ℝ) / (1 / 2 - a)⌉₊ : ℝ) + 1 ≤ Q := by exact_mod_cast hQ
    linarith
  rw [div_lt_iff₀ (by linarith)] at h5
  nlinarith


omit [DecidableEq F] in
/-- a nonconstant `z` whose divisor has at most two points: `div z = e(P₀ − P₁)` -/
theorem two_points {z : F} (hz : ∀ c : ℂ, z ≠ algebraMap ℂ F c) (hb : (C.divisor z).support.card ≤ 2) :
    ∃ P₀ P₁ : Pt, P₀ ≠ P₁ ∧ ∃ e : ℕ, 0 < e ∧
      C.divisor z = (e : ℤ) • (Finsupp.single P₀ 1 - Finsupp.single P₁ 1) := by
  have hz0 : z ≠ 0 := fun h => hz 0 (by simp [h])
  have hne : C.divisor z ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := C.eq_algebraMap_of_divisor_eq_zero z hz0 h; exact hz c hc
  have hdeg := C.sum_divisor_eq_zero hz0 subset_rfl
  have hpos : 0 < (C.divisor z).support.card := card_pos.mpr (Finsupp.support_nonempty_iff.mpr hne)
  interval_cases h : (C.divisor z).support.card
  · obtain ⟨P, hP⟩ := card_eq_one.mp h
    rw [hP, sum_singleton] at hdeg
    exact absurd hdeg (Finsupp.mem_support_iff.mp (hP ▸ mem_singleton_self P))
  · obtain ⟨P, P', hPP', hS⟩ := card_eq_two.mp h
    rw [hS, sum_pair hPP'] at hdeg
    have hP : C.divisor z P ≠ 0 := Finsupp.mem_support_iff.mp (hS ▸ mem_insert_self _ _)
    have hzero : ∀ R, R ≠ P → R ≠ P' → C.divisor z R = 0 := fun R h1 h2 =>
      Finsupp.notMem_support_iff.mp (by rw [hS]; simp [h1, h2])
    rcases lt_or_gt_of_ne hP with hlt | hgt
    · refine ⟨P', P, hPP'.symm, (-C.divisor z P).toNat, by omega, ?_⟩
      ext R
      by_cases h1 : R = P
      · rw [h1]; simp [hPP']; omega
      · by_cases h2 : R = P'
        · rw [h2]; simp [hPP'.symm]; omega
        · simp [Ne.symm h1, Ne.symm h2, hzero R h1 h2]
    · refine ⟨P, P', hPP', (C.divisor z P).toNat, by omega, ?_⟩
      ext R
      by_cases h1 : R = P
      · rw [h1]; simp [hPP']; omega
      · by_cases h2 : R = P'
        · rw [h2]; simp [hPP'.symm]; omega
        · simp [Ne.symm h1, Ne.symm h2, hzero R h1 h2]

end CurveFunctionField

theorem floor_mul_natCast (e Q k : ℕ) : ⌊(k : ℝ) / Q * ((e : ℤ) : ℝ)⌋ = ((e * k / Q : ℕ) : ℤ) := by
  have : (k : ℝ) / Q * ((e : ℤ) : ℝ) = ((e * k : ℕ) : ℝ) / (Q : ℕ) := by push_cast; ring
  rw [this, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_div]

theorem floor_mul_neg_natCast (e Q k : ℕ) (hQ : 0 < Q) (hdvd : ¬ Q ∣ e * k) :
    ⌊(k : ℝ) / Q * ((-(e : ℤ) : ℤ) : ℝ)⌋ = -((e * k / Q : ℕ) : ℤ) - 1 := by
  have hx : (k : ℝ) / Q * ((e : ℤ) : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
    intro hmem
    have h0 : Int.fract ((k : ℝ) / Q * ((e : ℤ) : ℝ)) = 0 := Int.fract_eq_zero_iff.mpr hmem
    have := dvd_of_fract_eq_zero hQ h0
    apply hdvd
    have h2 := Int.natAbs_dvd_natAbs.mpr this
    rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, mul_comm] at h2
  have : (k : ℝ) / Q * ((-(e : ℤ) : ℤ) : ℝ) = -((k : ℝ) / Q * ((e : ℤ) : ℝ)) := by push_cast; ring
  rw [this, Int.floor_neg, (Int.ceil_eq_floor_add_one_iff_notMem _).mpr hx, floor_mul_natCast]; ring

namespace CurveFunctionField

variable {F Pt : Type*} [Field F] [Algebra ℂ F] [DecidableEq F] [DecidableEq Pt] (C : CurveFunctionField F Pt)

omit [DecidableEq F] in
/-- for nonintegral `ek/Q`, (2) has degree `0`: `div f = P₁ − P_* − j(P₀ − P₁)`, `j = ⌊ek/Q⌋` -/
theorem divisor_good {f : F} (hf : f ≠ 0) (Ps P₀ P₁ : Pt) (hP : P₀ ≠ P₁) (e Q k : ℕ) (hQ : 0 < Q)
    (hdvd : ¬ Q ∣ e * k) (n : Pt →₀ ℤ) (hn : n = (e : ℤ) • (Finsupp.single P₀ 1 - Finsupp.single P₁ 1))
    (h2 : ∀ P, 0 ≤ C.divisor f P + (if P = Ps then 1 else 0) + ⌊(k : ℝ) / Q * n P⌋) :
    C.divisor f = Finsupp.single P₁ 1 - Finsupp.single Ps 1 -
      ((e * k / Q : ℕ) : ℤ) • (Finsupp.single P₀ 1 - Finsupp.single P₁ 1) := by
  set j : ℤ := ((e * k / Q : ℕ) : ℤ)
  have hn0 : n P₀ = e := by simp [hn, hP]
  have hn1 : n P₁ = -e := by simp [hn, hP.symm]
  have hnR : ∀ R, R ≠ P₀ → R ≠ P₁ → n R = 0 := fun R h0 h1 => by
    simp [hn, Ne.symm h0, Ne.symm h1]
  have hg0 : ⌊(k : ℝ) / Q * n P₀⌋ = j := by rw [hn0]; exact floor_mul_natCast e Q k
  have hg1 : ⌊(k : ℝ) / Q * n P₁⌋ = -j - 1 := by rw [hn1]; exact floor_mul_neg_natCast e Q k hQ hdvd
  have hgR : ∀ R, R ≠ P₀ → R ≠ P₁ → ⌊(k : ℝ) / Q * n R⌋ = 0 := fun R h0 h1 => by
    rw [hnR R h0 h1]; simp
  set S := (C.divisor f).support ∪ {P₀, P₁} ∪ {Ps}
  have hfS : (C.divisor f).support ⊆ S := fun P hP => by simp [S, hP]
  have h01S : ({P₀, P₁} : Finset Pt) ⊆ S := fun P hP => by simp only [S, mem_union]; tauto
  have hPs : Ps ∈ S := by simp [S]
  have hsum : ∑ P ∈ S, (C.divisor f P + (if P = Ps then 1 else 0) + ⌊(k : ℝ) / Q * n P⌋) = 0 := by
    have h1 : ∑ P ∈ S, (if P = Ps then (1 : ℤ) else 0) = 1 := by simp [hPs]
    rw [sum_add_distrib, sum_add_distrib, C.sum_divisor_eq_zero hf hfS, h1,
      ← sum_subset h01S (fun P _ hP => by
        simp only [mem_insert, mem_singleton, not_or] at hP; exact hgR P hP.1 hP.2),
      sum_pair hP, hg0, hg1]
    ring
  have hall : ∀ P, C.divisor f P + (if P = Ps then 1 else 0) + ⌊(k : ℝ) / Q * n P⌋ = 0 := by
    intro P
    by_cases hPS : P ∈ S
    · exact (sum_eq_zero_iff_of_nonneg fun P _ => h2 P).mp hsum P hPS
    · have hf0 : C.divisor f P = 0 := Finsupp.notMem_support_iff.mp fun h => hPS (hfS h)
      have hne : P ≠ Ps := fun h => hPS (h ▸ hPs)
      have h0 : P ≠ P₀ := fun h => hPS (h01S (by simp [h]))
      have h1 : P ≠ P₁ := fun h => hPS (h01S (by simp [h]))
      rw [hf0, hgR P h0 h1]; simp [hne]
  ext P
  have hP' := hall P
  by_cases h0 : P = P₀
  · subst h0
    rw [hg0] at hP'
    by_cases hs : P = Ps
    · subst hs; simp [hP] at hP' ⊢; omega
    · simp [hP, hs] at hP' ⊢; omega
  · by_cases h1 : P = P₁
    · subst h1
      rw [hg1] at hP'
      by_cases hs : P = Ps
      · subst hs; simp [h0] at hP' ⊢; omega
      · simp [h0, hs] at hP' ⊢; omega
    · rw [hgR P h0 h1] at hP'
      by_cases hs : P = Ps
      · subst hs; simp [Ne.symm h0, Ne.symm h1] at hP' ⊢; omega
      · simp [Ne.symm h0, Ne.symm h1, hs] at hP' ⊢; omega

omit [DecidableEq F] [DecidableEq Pt] in
/-- if `e(P₀ − P₁)` is principal and `P₀ − P₁` is not, the order `m ≥ 2` of its class divides `e` and every
`t` with `t(P₀ − P₁)` principal -/
theorem exists_order (B : Pt →₀ ℤ) (e : ℕ) (he : 0 < e)
    (hBe : ∃ g : F, g ≠ 0 ∧ C.divisor g = (e : ℤ) • B) (h1 : ¬ ∃ g : F, g ≠ 0 ∧ C.divisor g = B) :
    ∃ m : ℕ, 2 ≤ m ∧ m ∣ e ∧ ∀ t : ℤ, (∃ g : F, g ≠ 0 ∧ C.divisor g = t • B) → (m : ℤ) ∣ t := by
  classical
  have hsub : ∀ s t : ℤ, (∃ g : F, g ≠ 0 ∧ C.divisor g = s • B) → (∃ g : F, g ≠ 0 ∧ C.divisor g = t • B) →
      ∃ g : F, g ≠ 0 ∧ C.divisor g = (s - t) • B := by
    rintro s t ⟨g, hg, hgs⟩ ⟨h, hh, hht⟩
    exact ⟨g / h, div_ne_zero hg hh, by rw [C.divisor_div hg hh, hgs, hht, sub_smul]⟩
  have hmul : ∀ q t : ℤ, (∃ g : F, g ≠ 0 ∧ C.divisor g = t • B) → ∃ g : F, g ≠ 0 ∧ C.divisor g = (q * t) • B := by
    rintro q t ⟨g, hg, hgt⟩
    exact ⟨g ^ q, zpow_ne_zero _ hg, by rw [C.divisor_zpow hg, hgt, smul_smul]⟩
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ g : F, g ≠ 0 ∧ C.divisor g = (m : ℤ) • B := ⟨e, he, hBe⟩
  obtain ⟨hm0, hmP⟩ := Nat.find_spec hex
  have hdvd : ∀ t : ℤ, (∃ g : F, g ≠ 0 ∧ C.divisor g = t • B) → ((Nat.find hex : ℕ) : ℤ) ∣ t := by
    intro t ht
    have hr := hsub t ((t / (Nat.find hex : ℤ)) * (Nat.find hex : ℤ)) ht (hmul _ _ hmP)
    rw [show t - t / (Nat.find hex : ℤ) * (Nat.find hex : ℤ) = t % (Nat.find hex : ℤ) by
      rw [Int.emod_def, mul_comm]] at hr
    have hr0 : 0 ≤ t % (Nat.find hex : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm0.ne')
    have hrm : t % (Nat.find hex : ℤ) < (Nat.find hex : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hm0)
    by_contra hnd
    have hne : t % (Nat.find hex : ℤ) ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
    apply Nat.find_min hex (m := (t % (Nat.find hex : ℤ)).toNat) (by omega)
    refine ⟨by omega, ?_⟩
    rw [show (((t % (Nat.find hex : ℤ)).toNat : ℕ) : ℤ) = t % (Nat.find hex : ℤ) by omega]
    exact hr
  refine ⟨Nat.find hex, ?_, ?_, hdvd⟩
  · by_contra hlt
    have h1' : Nat.find hex = 1 := by omega
    apply h1
    obtain ⟨g, hg, hgB⟩ := hmP
    exact ⟨g, hg, by rw [hgB, h1', Nat.cast_one, one_smul]⟩
  · exact_mod_cast hdvd e hBe

omit [DecidableEq F] [DecidableEq Pt] in
/-- `ord_{P_*}(w₁^e − 1) > 0` gives an `e`-th root of unity `ξ` with `ord_{P_*}(w₁ − ξ) > 0` -/
theorem exists_root_shift {w₁ : F} (hw₁ : ∀ c : ℂ, w₁ ≠ algebraMap ℂ F c) (Ps : Pt) (e : ℕ) (he : 0 < e)
    (hpos : 0 < C.divisor (w₁ ^ e - 1) Ps) :
    ∃ ξ : ℂ, ξ ^ e = 1 ∧ 0 < C.divisor (w₁ - algebraMap ℂ F ξ) Ps := by
  have hprim := Complex.isPrimitiveRoot_exp e he.ne'
  have hfac : w₁ ^ e - 1 = ∏ ξ ∈ Polynomial.nthRootsFinset e (1 : ℂ), (w₁ - algebraMap ℂ F ξ) := by
    have := congrArg (Polynomial.aeval w₁) (Polynomial.X_pow_sub_one_eq_prod he hprim)
    simpa [map_prod] using this
  have hne : ∀ ξ : ℂ, w₁ - algebraMap ℂ F ξ ≠ 0 := fun ξ h => hw₁ ξ (sub_eq_zero.mp h)
  rw [hfac, C.divisor_prod _ _ (fun ξ _ => hne ξ)] at hpos
  replace hpos : 0 < ∑ ξ ∈ Polynomial.nthRootsFinset e (1 : ℂ), C.divisor (w₁ - algebraMap ℂ F ξ) Ps := by
    simpa using hpos
  by_contra hall
  push Not at hall
  exact absurd hpos (not_lt.mpr (sum_nonpos fun ξ hξ => hall ξ ((Polynomial.mem_nthRootsFinset he 1).mp hξ)))

/-- **B4.13** (spectralcover.md l.1–141): the active cover is a power map, `C ≅ P¹_w`, `z = w^d`,
`w(P_*) = 1`; from the named curve hypothesis `C` and the input (2) of "Fourier decomposition" -/
theorem power_cover {z : F} (hz : ∀ c : ℂ, z ≠ algebraMap ℂ F c) (Ps : Pt)
    (hPs : 0 < C.divisor (z - 1) Ps) {a : ℝ} (ha : a < 1 / 2)
    (hfam : ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ ∃ f : ℕ → F,
      (∀ k < Q, f k ≠ 0 → ∀ P, 0 ≤ C.divisor (f k) P + (if P = Ps then 1 else 0) +
        ⌊(k : ℝ) / Q * C.divisor z P⌋) ∧
      (1 - a) * Q < ((range Q).filter fun k => f k ≠ 0).card) :
    ∃ w : F, IntermediateField.adjoin ℂ {w} = ⊤ ∧
      z = w ^ ((C.divisor z).sum fun _ n => n.toNat) ∧ 0 < C.divisor (w - 1) Ps := by
  have hz0 : z ≠ 0 := fun h => hz 0 (by simp [h])
  obtain ⟨P₀, P₁, hP, e, he, hdz⟩ := C.two_points hz (C.card_support_le_two hz0 Ps ha hfam)
  obtain ⟨B, hB⟩ : ∃ B : Pt →₀ ℤ, B = Finsupp.single P₀ 1 - Finsupp.single P₁ 1 := ⟨_, rfl⟩
  rw [← hB] at hdz
  have hd : ((C.divisor z).sum fun _ n => n.toNat) = e := by
    have hsupp : (C.divisor z).support ⊆ {P₀, P₁} := by
      intro R hR
      by_contra hR'
      simp only [mem_insert, mem_singleton, not_or] at hR'
      apply Finsupp.mem_support_iff.mp hR
      rw [hdz, hB]; simp [Ne.symm hR'.1, Ne.symm hR'.2]
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => rfl), sum_pair hP, hdz, hB]
    simp [hP, hP.symm]
  have hprin : ∃ g : F, g ≠ 0 ∧ C.divisor g = B := by
    by_contra h1
    obtain ⟨m, hm2, hme, hmdvd⟩ := C.exists_order B e he ⟨z, hz0, hdz⟩ h1
    obtain ⟨Q, hQ, f, h2, hcount⟩ := hfam (⌈3 * (e : ℝ) / (1 - 2 * a)⌉₊ + 1)
    have hQ0 : 0 < Q := by omega
    have hgood : ∀ k ∈ (range Q).filter (fun k => f k ≠ 0), ¬ Q ∣ e * k →
        C.divisor (f k) = Finsupp.single P₁ 1 - Finsupp.single Ps 1 - ((e * k / Q : ℕ) : ℤ) • B := by
      intro k hk hdvd
      obtain ⟨hkQ, hfk⟩ := mem_filter.mp hk
      rw [hB]
      exact C.divisor_good hfk Ps P₀ P₁ hP e Q k hQ0 hdvd _ (hdz.trans (by rw [hB]))
        (h2 k (mem_range.mp hkQ) hfk)
    have hres : ∃ j₀ : ℕ, ∀ k ∈ (range Q).filter (fun k => f k ≠ 0), ¬ Q ∣ e * k →
        (e * k / Q) % m = j₀ % m := by
      by_cases hex : ∃ k₀ ∈ (range Q).filter (fun k => f k ≠ 0), ¬ Q ∣ e * k₀
      · obtain ⟨k₀, hk₀, hk₀d⟩ := hex
        refine ⟨e * k₀ / Q, fun k hk hkd => ?_⟩
        have hf0 : f k₀ ≠ 0 := (mem_filter.mp hk₀).2
        have hf : f k ≠ 0 := (mem_filter.mp hk).2
        have := hmdvd (((e * k / Q : ℕ) : ℤ) - ((e * k₀ / Q : ℕ) : ℤ)) ⟨f k₀ / f k, div_ne_zero hf0 hf, by
          rw [C.divisor_div hf0 hf, hgood k₀ hk₀ hk₀d, hgood k hk hkd, sub_smul]; abel⟩
        exact (Nat.modEq_iff_dvd.mpr this).symm
      · push Not at hex
        exact ⟨0, fun k hk hkd => absurd (hex k hk) hkd⟩
    obtain ⟨j₀, hj₀⟩ := hres
    have hcard := card_good_le e m Q j₀ hQ0 he hm2 hme _ (filter_subset _ _) hj₀
    have h5 : 3 * (e : ℝ) / (1 - 2 * a) < Q := by
      have := Nat.le_ceil (3 * (e : ℝ) / (1 - 2 * a))
      have : (⌈3 * (e : ℝ) / (1 - 2 * a)⌉₊ : ℝ) + 1 ≤ Q := by exact_mod_cast hQ
      linarith
    rw [div_lt_iff₀ (by linarith)] at h5
    have : (2 * (((range Q).filter fun k => f k ≠ 0).card : ℝ)) ≤ Q + 3 * e := by exact_mod_cast hcard
    nlinarith
  obtain ⟨w₀, hw₀, hw₀B⟩ := hprin
  obtain ⟨c, hc⟩ := C.eq_algebraMap_of_divisor_eq_zero (z / w₀ ^ e) (div_ne_zero hz0 (pow_ne_zero _ hw₀))
    (by rw [C.divisor_div hz0 (pow_ne_zero _ hw₀), C.divisor_pow hw₀, hdz, hw₀B, natCast_zsmul, sub_self])
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, div_eq_zero_iff] at hc
    rcases hc with h | h
    · exact hz0 h
    · exact pow_ne_zero _ hw₀ h
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c he
  have hγ0 : γ ≠ 0 := by rintro rfl; rw [zero_pow he.ne'] at hγ; exact hc0 hγ.symm
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : F, w₁ = algebraMap ℂ F γ * w₀ := ⟨_, rfl⟩
  have hw₁0 : w₁ ≠ 0 := by rw [hw₁]; exact mul_ne_zero ((map_ne_zero _).mpr hγ0) hw₀
  have hw₁B : C.divisor w₁ = B := by rw [hw₁, C.divisor_algebraMap_mul hγ0 hw₀, hw₀B]
  have hzw₁ : z = w₁ ^ e := by
    rw [hw₁, mul_pow, ← map_pow, hγ, ← hc, div_mul_cancel₀ _ (pow_ne_zero _ hw₀)]
  have hB0 : B ≠ 0 := by
    intro h0; have := congrArg (· P₀) h0; simp [hB, hP] at this
  have hw₁nc : ∀ c : ℂ, w₁ ≠ algebraMap ℂ F c := by
    intro c' h
    by_cases hc' : c' = 0
    · rw [hc', map_zero] at h; exact hw₁0 h
    · exact hB0 (by rw [← hw₁B, h, C.divisor_algebraMap c' hc'])
  obtain ⟨ξ, hξ, hξpos⟩ := C.exists_root_shift hw₁nc Ps e he (by rw [← hzw₁]; exact hPs)
  have hξ0 : ξ ≠ 0 := by rintro rfl; rw [zero_pow he.ne'] at hξ; exact zero_ne_one hξ
  refine ⟨algebraMap ℂ F ξ⁻¹ * w₁, ?_, ?_, ?_⟩
  · apply C.adjoin_eq_top_of_divisor _ P₀ P₁ hP
    rw [C.divisor_algebraMap_mul (inv_ne_zero hξ0) hw₁0, hw₁B, hB]
  · rw [hd, mul_pow, ← map_pow, inv_pow, hξ, inv_one, map_one, one_mul, hzw₁]
  · have : algebraMap ℂ F ξ⁻¹ * w₁ - 1 = algebraMap ℂ F ξ⁻¹ * (w₁ - algebraMap ℂ F ξ) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hξ0, map_one]
    rw [this, C.divisor_algebraMap_mul (inv_ne_zero hξ0) (fun h => hw₁nc ξ (sub_eq_zero.mp h))]
    exact hξpos

omit [Algebra ℂ F] [DecidableEq Pt] in
/-- the run count (l.105–111): a nonzero polynomial `Σ r_k T^k` (`k < Q`, `r_k ≠ 0 ⇒ f_k ≠ 0`) vanishing at
`N` consecutive `Q`-th roots of unity has more than `N` nonzero coefficients -/
theorem count_of_run {Q : ℕ} (hQ : 0 < Q) (f : ℕ → F) (R : Polynomial ℂ) (hR : R ≠ 0)
    (hRQ : ∀ k ∈ R.support, k < Q) (hRf : ∀ k ∈ R.support, f k ≠ 0) (s₀ N : ℕ)
    (hvan : ∀ s < N, R.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0) :
    N < ((range Q).filter fun k => f k ≠ 0).card := by
  have hprim := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have h := lt_card_support_of_eval_eq_zero hR (hprim.ne_zero hQ.ne')
    (fun k hk k' hk' hkk => hprim.pow_inj (hRQ k hk) (hRQ k' hk') hkk) s₀ N hvan
  exact h.trans_le (card_le_card fun k hk => mem_filter.mpr ⟨mem_range.mpr (hRQ k hk), hRf k hk⟩)

/-- **B4.13** with the input of "Fourier decomposition" in the source's form: for arbitrarily large `Q`, the
coefficients `f_k` satisfy (2), and the residues `r_k` (coefficients of `R`, `r_k ≠ 0 ⇒ f_k ≠ 0`) form a nonzero
polynomial vanishing on a run of `N ≥ (1 − a)Q` consecutive `Q`-th roots of unity -/
theorem power_cover_of_run {z : F} (hz : ∀ c : ℂ, z ≠ algebraMap ℂ F c) (Ps : Pt)
    (hPs : 0 < C.divisor (z - 1) Ps) {a : ℝ} (ha : a < 1 / 2)
    (hfam : ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ ∃ f : ℕ → F,
      (∀ k < Q, f k ≠ 0 → ∀ P, 0 ≤ C.divisor (f k) P + (if P = Ps then 1 else 0) +
        ⌊(k : ℝ) / Q * C.divisor z P⌋) ∧
      ∃ R : Polynomial ℂ, R ≠ 0 ∧ (∀ k ∈ R.support, k < Q) ∧ (∀ k ∈ R.support, f k ≠ 0) ∧
        ∃ s₀ N : ℕ, (1 - a) * Q ≤ N ∧
          ∀ s < N, R.eval (Complex.exp (2 * Real.pi * Complex.I / Q) ^ (s₀ + s)) = 0) :
    ∃ w : F, IntermediateField.adjoin ℂ {w} = ⊤ ∧
      z = w ^ ((C.divisor z).sum fun _ n => n.toNat) ∧ 0 < C.divisor (w - 1) Ps := by
  refine C.power_cover hz Ps hPs ha fun Q₀ => ?_
  obtain ⟨Q, hQ, hQ0, f, h2, R, hR, hRQ, hRf, s₀, N, hN, hvan⟩ := hfam Q₀
  refine ⟨Q, hQ, f, h2, ?_⟩
  have := count_of_run hQ0 f R hR hRQ hRf s₀ N hvan
  have : (N : ℝ) < ((range Q).filter fun k => f k ≠ 0).card := by exact_mod_cast this
  linarith

end CurveFunctionField

end CirclePlan.Poly
