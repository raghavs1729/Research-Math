import P.S5.UpperA
import P.S5.JacSpecial
import P.S5.DigitsGlue

/-!
# S5/UpperGlue — `upper_width` from B5.7, the corrected B5.8 and the kernel section of B5.9

graphroots.md l.204–217; w2-a89.tex, "Contradiction". Proved here: given the good point of B5.8 and the
nonzero kernel field `Y` of B5.9, `Y_i = 0` (independence of any `M` unmarked roots and tangency (4)),
then all list sums of `Y` vanish at every `Q`-th root of unity (kernel identity, `UpperA`), and Fourier
inversion (digits distinct modulo `Q`) gives `Y = 0`, a contradiction.
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

theorem startOf_lt_endOf (T : Trio m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) : T.startOf a < T.endOf a := by
  rcases a with i | j | k
  · exact T.A.pos i
  · exact T.B.pos j
  · exact T.C.pos k

/-- **Fourier inversion on one list**: digit sums vanishing at all `ζ^k` force `Y = 0` on the list -/
theorem eq_zero_of_listSums (Q : ℕ) [Fact Q.Prime] (j : Fin 3) (lo hi : Idx m₁ m₂ m₃ → ℤ)
    (hres : Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet j lo hi))
    (Y : Idx m₁ m₂ m₃ → ℂ[X]) (hYw : ∀ a n, (Y a).coeff n ≠ 0 → lo a ≤ n ∧ (n : ℤ) ≤ hi a - 1)
    (hs : ∀ k : ℕ, ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = j), (Y a).eval (zeta Q ^ k) = 0) :
    ∀ a, listOf a = j → Y a = 0 := by
  have hzero : ∀ d ∈ digitSet j lo hi, (Y d.1).coeff d.2 = 0 := by
    refine fourier_inj (digitSet j lo hi) Prod.snd hres _ (fun k _ => ?_)
    have h2 := hs k
    rw [sum_eval_eq_digits j lo hi Y hYw] at h2
    rw [← h2]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← pow_mul]
  intro a ha
  ext n
  rw [coeff_zero]
  by_contra hne
  have hw := hYw a n hne
  have hmem : (a, n) ∈ digitSet j lo hi := by
    rw [mem_digitSet]; refine ⟨ha, ?_, ?_⟩
    · rw [Int.toNat_le]; exact hw.1
    · rw [Int.lt_toNat]; show (n : ℤ) < hi a; omega
  exact hne (hzero _ hmem)

/-- **`Y_i = 0`** at a good point (graphroots.md l.207–209) -/
theorem listY_zero (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) (Q m : ℕ)
    (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ) (t : Fin m → ℂ)
    (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ) (hg : GoodPoint MM S3 i Q m ξs ξ0 ε t ξ)
    (Y : Idx m₁ m₂ m₃ → ℂ[X])
    (hYw : ∀ a n, (Y a).coeff n ≠ 0 → loW MM.T Q a ≤ n ∧ (n : ℤ) ≤ hiW MM.T Q a - 1)
    (hker : ∀ τ : ℂ, τ ≠ 0 → omegaAt MM.T (τ ^ Q)
      (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ) τ) *ᵥ evalFamily Y τ = 0)
    (hM : 0 ≤ trimCount MM Q i) : ∀ a, listOf a = i → Y a = 0 := by
  classical
  simp only [GoodPoint] at hg
  obtain ⟨-, -, -, -, -, -, -, -, -, hcnt, hind, hiv⟩ := hg
  set Xf := digitFamily (loW MM.T Q) (hiW MM.T Q) ξ
  set P := rootPoly Q (S3.f i) Xf
  set U := (nzRoots P).filter (fun r => ∀ s, r ≠ t s)
  have hUc : (nzRoots P).card ≤ U.card + m := by
    have h1 : U.card + ((nzRoots P).filter (fun r => ¬ ∀ s, r ≠ t s)).card = (nzRoots P).card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : ((nzRoots P).filter (fun r => ¬ ∀ s, r ≠ t s)).card ≤ m := by
      calc _ ≤ (Finset.univ.image t).card := by
            refine Finset.card_le_card (fun r hr => ?_)
            rw [Finset.mem_filter] at hr
            push Not at hr
            obtain ⟨s, hs⟩ := hr.2
            exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs.symm⟩
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hMU : (trimCount MM Q i).toNat ≤ U.card := by omega
  obtain ⟨R, hRU, hRc⟩ := Finset.exists_subset_card_eq hMU
  let Y' : Idx m₁ m₂ m₃ → ℂ[X] := fun a => if listOf a = i then Y a else 0
  have hY' := hind R (hRU.trans (Finset.filter_subset _ _)) (by rw [hRc]; omega) Y'
    (fun a ha => by simp only [Y', ite_eq_right_iff.mpr (fun h => absurd h ha)])
    (fun a n hn => by
      by_cases ha : listOf a = i
      · simp only [Y', ha, ite_true] at hn; exact hYw a n hn
      · simp only [Y', ite_eq_right_iff.mpr (fun h => absurd h ha), coeff_zero, ne_eq, not_true_eq_false] at hn)
    (fun r hr => by
      have hrU := hRU hr
      rw [Finset.mem_filter] at hrU
      have hr0 : r ≠ 0 := (Finset.mem_filter.mp hrU.1).2
      have h4 := (hiv r hrU.1 hrU.2).2 (evalFamily Y r) (hker r hr0)
      rw [jacPoly, Polynomial.eval_finsetSum]
      rw [← h4]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha' := (Finset.mem_filter.mp ha).2
      rw [eval_mul, eval_rootPoly]
      simp only [Y', ha', ite_true, evalFamily])
  intro a ha
  have := hY' a
  simp only [Y', ha, ite_true] at this
  exact this

/-- the closed-digit windows are within `1` of `[Q b, Q e]`, nonempty for large `Q` -/
theorem windowNear_loW (T : Trio m₁ m₂ m₃) (hpos : ∀ a, 0 ≤ T.startOf a) (Q : ℕ)
    (hQ : ∀ a, 2 ≤ (Q : ℝ) * (T.endOf a - T.startOf a)) (l : Fin 3) :
    WindowNear T Q l 1 (loW T Q) (hiW T Q) := by
  intro a _
  have h1 := Int.ceil_lt_add_one ((Q : ℝ) * T.startOf a)
  have h1' := Int.le_ceil ((Q : ℝ) * T.startOf a)
  have h2 := Int.sub_one_lt_floor ((Q : ℝ) * T.endOf a)
  have h2' := Int.floor_le ((Q : ℝ) * T.endOf a)
  have h3 := hQ a
  refine ⟨Int.ceil_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpos a)), ?_, ?_, ?_⟩
  · have : ((loW T Q a : ℤ) : ℝ) < (hiW T Q a : ℝ) := by
      simp only [loW, hiW]; nlinarith
    exact_mod_cast this.le
  · rw [abs_le]; simp only [loW]; constructor <;> linarith
  · rw [abs_le]; simp only [hiW]; constructor <;> linarith

/-- B5.7 and B5.8 combined, in the form used by the upper step: for large `Q`, a neighbourhood of
B5.7 and a good point of B5.8 in it -/
def MarkedGood (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∀ (i : Fin 3) (D' : ℝ), DWindow MM S3 i D' →
    ∃ Q₀ : ℕ, ∀ Q, Q.Prime → Q₀ ≤ Q → ∀ ξs : Fin ⌊Q * D'⌋₊ → ℂ, Function.Injective ξs →
      (∀ s, ξs s ^ Q = 1) → ∃ (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ) (t : Fin ⌊Q * D'⌋₊ → ℂ)
        (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ), MarkedNbhd MM S3 Q _ ξs ξ0 ε ∧ GoodPoint MM S3 i Q _ ξs ξ0 ε t ξ

theorem markedGood_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hmk : MarkedPointsHyp MM S3) (htg : TangencyHyp MM S3) : MarkedGood MM S3 := by
  intro i D' hD
  obtain ⟨Q₁, hQ₁⟩ := hmk i D' hD
  obtain ⟨Q₂, hQ₂⟩ := htg i D' hD
  refine ⟨Q₁ + Q₂, fun Q hQp hQ ξs hinj hroot => ?_⟩
  obtain ⟨ξ0, ε, hnb⟩ := hQ₁ Q hQp (by omega) ξs hinj hroot
  obtain ⟨t, ξ, hg⟩ := hQ₂ Q hQp (by omega) ξs hinj hroot ξ0 ε hnb ε hnb.1 le_rfl
  exact ⟨ξ0, ε, t, ξ, hnb, hg⟩

/-- **`upper_width`** (outline S45Statements) from B5.7 (`MarkedPointsHyp`, the original statement),
the corrected B5.8 (`TangencyHyp`) and the first half of B5.9 (`KernelSectionHyp`), for a trio with
nonnegative lifted starts (`digitFamily` uses `toNat` of the window ends). -/
theorem upper_width_of_good (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a)
    (hgood : MarkedGood MM S3) (hks : KernelSectionHyp MM) :
    width MM.T 1 (S3.f l) ≤ 1 - 2 * MM.T.A.mass := by
  classical
  by_contra hw
  push Not at hw
  have ha4 := MM.quarter_lt
  have ha3 := MM.le_third
  obtain ⟨hc₁, hc₂, hc₃⟩ := MM.counts
  set a := MM.T.A.mass with ha_def
  set w := width MM.T 1 (S3.f l) with hw_def
  set D' := (1 - 3 * a + min a (w - a)) / 2 with hD'
  have hmin1 : 1 - 3 * a < min a (w - a) := lt_min (by linarith) (by linarith)
  have hD : DWindow MM S3 l D' :=
    ⟨by linarith, by linarith [min_le_left a (w - a)], by linarith [min_le_right a (w - a)]⟩
  have hDpos : 0 < D' := by linarith
  have hD1 : D' < 1 := by linarith [hD.2.1]
  obtain ⟨Q₁, hQ₁⟩ := hgood l D' hD
  obtain ⟨Q₂, -⟩ : ∃ Q₂ : ℕ, True := ⟨0, trivial⟩
  obtain ⟨Q₃, hQ₃⟩ := hks D' hD.1
  obtain ⟨Q₄₀, hQ₄₀⟩ := injOn_digitSet MM.T 0 1
  obtain ⟨Q₄₁, hQ₄₁⟩ := injOn_digitSet MM.T 1 1
  obtain ⟨Q₄₂, hQ₄₂⟩ := injOn_digitSet MM.T 2 1
  set Q₅ := ⌈∑ v, 2 / (MM.T.endOf v - MM.T.startOf v)⌉₊ with hQ₅
  obtain ⟨Q, hQge, hQp⟩ := Nat.exists_infinite_primes (Q₁ + Q₂ + Q₃ + Q₄₀ + Q₄₁ + Q₄₂ + Q₅ + 1)
  have : Fact Q.Prime := ⟨hQp⟩
  have hQ2 : ∀ v, 2 ≤ (Q : ℝ) * (MM.T.endOf v - MM.T.startOf v) := by
    intro v
    have hev := sub_pos.mpr (startOf_lt_endOf MM.T v)
    have h1 : 2 / (MM.T.endOf v - MM.T.startOf v) ≤ ∑ v, 2 / (MM.T.endOf v - MM.T.startOf v) :=
      Finset.single_le_sum (f := fun v => 2 / (MM.T.endOf v - MM.T.startOf v))
        (fun v _ => div_nonneg (by norm_num) (sub_pos.mpr (startOf_lt_endOf MM.T v)).le)
        (Finset.mem_univ v)
    have h2 := Nat.le_ceil (∑ v, 2 / (MM.T.endOf v - MM.T.startOf v))
    have h3 : (Q₅ : ℝ) ≤ Q := by exact_mod_cast (show Q₅ ≤ Q by omega)
    rw [← div_le_iff₀ hev]
    linarith
  have hwin : ∀ j, WindowNear MM.T Q j 1 (loW MM.T Q) (hiW MM.T Q) :=
    windowNear_loW MM.T hpos Q hQ2
  have hres : ∀ j : Fin 3,
      Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q)) (digitSet j (loW MM.T Q) (hiW MM.T Q)) := by
    intro j
    fin_cases j
    · exact hQ₄₀ Q (by omega) _ _ (hwin 0)
    · exact hQ₄₁ Q (by omega) _ _ (hwin 1)
    · exact hQ₄₂ Q (by omega) _ _ (hwin 2)
  have hM : 0 ≤ trimCount MM Q l := Finset.sum_nonneg fun v hv => by
    have := (hwin l v (Finset.mem_filter.mp hv).2).2.1
    omega
  set m := ⌊(Q : ℝ) * D'⌋₊ with hm
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQp.pos
  have hmQ : m < Q := by
    rw [hm, Nat.floor_lt (by positivity)]
    nlinarith
  let ξs : Fin m → ℂ := fun k => zeta Q ^ (k : ℕ)
  have hprim := zeta_isPrimitiveRoot Q
  have hinj : Function.Injective ξs := fun k k' h =>
    Fin.ext (hprim.pow_inj (by omega) (by omega) h)
  have hpowQ : ∀ k : ℕ, (zeta Q ^ k) ^ Q = 1 := fun k => by
    rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
  have hroot : ∀ s, ξs s ^ Q = 1 := fun s => hpowQ s
  obtain ⟨ξ0, ε, t, ξ, hnb, hg⟩ := hQ₁ Q hQp (by omega) ξs hinj hroot
  have hg' := hg
  simp only [GoodPoint] at hg'
  obtain ⟨hsys, hcl, hcl', hoff, htinj, ht0, hi, hii, -⟩ := hg'
  have hc := hnb.2.2.2.2.2 t ξ hsys hcl hcl'
  have hmD : (Q : ℝ) * D' - 1 ≤ m := by
    have := Nat.lt_floor_add_one ((Q : ℝ) * D')
    rw [← hm] at this
    linarith
  obtain ⟨Y, hYne, hYw, hker⟩ := hQ₃ Q hQp (by omega) m hmD t ξ htinj ht0 hoff (fun s => hc s (hoff s)) hii
  have hYl := listY_zero MM S3 l Q m ξs ξ0 ε t ξ hg Y hYw hker hM
  have hsum : ∀ (j : Fin 3) (k : ℕ),
      ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = j), (Y a).eval (zeta Q ^ k) = 0 := by
    intro j k
    have hτ : zeta Q ^ k ≠ 0 := pow_ne_zero _ (hprim.ne_zero hQp.ne_zero)
    have hk := hker _ hτ
    rw [hpowQ k] at hk
    have hyl : listSum l (evalFamily Y (zeta Q ^ k)) = 0 := by
      change ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (Y a).eval (zeta Q ^ k) = 0
      exact Finset.sum_eq_zero fun a ha => by rw [hYl a (Finset.mem_filter.mp ha).2, eval_zero]
    exact listSums_zero_of_kernel MM.T (by omega) (by omega) (by omega) _ _ hk l (hi l _ (hpowQ k))
      hyl j
  obtain ⟨v, hv⟩ := hYne
  exact hv (eq_zero_of_listSums Q (listOf v) _ _ (hres _) Y hYw (hsum _) v rfl)

/-- `upper_width` from B5.7 (`MarkedPointsHyp`), the B5.8 (`TangencyHyp`) and B5.9 (first half) -/
theorem upper_width_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a)
    (hmk : MarkedPointsHyp MM S3) (htg : TangencyHyp MM S3) (hks : KernelSectionHyp MM) :
    width MM.T 1 (S3.f l) ≤ 1 - 2 * MM.T.A.mass :=
  upper_width_of_good MM S3 l hpos (markedGood_of MM S3 hmk htg) hks

end Circle.S5c
