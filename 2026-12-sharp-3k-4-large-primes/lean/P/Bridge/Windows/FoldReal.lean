import P.Bridge.Windows.FoldCount

/-!
# Fold: one stage of w5 Lemma equalspans with explicit errors

Pure integer/real statements for one stage, with scale `K = α p` and error parameter `η`
(windows `[⌈x K⌉, ⌈y K⌉)`). The span of `X` is lifted at `a₀ ≈ u₁ K` and `a₁ ≈ (u₁ + 2) K`
(lifts of the retained side), `Y` is taken in `[b₀, b₁] = [⌈(u₂ - 3η) K⌉, ⌊(u₂ + 2 + 3η) K⌋]`.

* `good_real` ("Missing sums"): if the sumset of the projections modulo `M = a₁ - a₀` misses at most
  `16 η K` residues, the count of `Y` on a window plus the window length is at most the count of `S`
  on the two windows shifted by `0` and by the span, up to `16 η K` and slightly enlarged windows.
* `bad_real` ("Projection modulo the span", Kneser): otherwise both sides have density at most
  `1/2 + 4η` on every window of their spans.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Above.Fold

/-- The points of `P` in `[lo, hi]`, shifted to `[0, hi - lo]`. -/
def XsP (P : ℤ → Prop) [DecidablePred P] (lo hi : ℤ) : Finset ℤ :=
  (Finset.Icc 0 (hi - lo)).filter (fun x => P (x + lo))

theorem mem_XsP {P : ℤ → Prop} [DecidablePred P] {lo hi x : ℤ} :
    x ∈ XsP P lo hi ↔ (0 ≤ x ∧ x ≤ hi - lo) ∧ P (x + lo) := by
  simp [XsP, Finset.mem_Icc]

/-- The sumset of the projections modulo the span. -/
noncomputable def Esum (PA PB : ℤ → Prop) [DecidablePred PA] [DecidablePred PB] (a0 a1 b0 b1 : ℤ) :
    Finset ℤ :=
  BridgePlan.Finite.resid (BridgePlan.Finite.resid (XsP PA a0 a1) (a1 - a0) +
    BridgePlan.Finite.resid (XsP PB b0 b1) (a1 - a0)) (a1 - a0)

lemma le_ceil_of_lt {a : ℤ} {x : ℝ} (h : (a : ℝ) < x) : a ≤ ⌈x⌉ := (Int.lt_ceil.2 h).le

lemma ceil_le_of_lt {a : ℤ} {x : ℝ} (h : x ≤ (a : ℝ) + 1) : ⌈x⌉ ≤ a + 1 := by
  apply Int.ceil_le.2; push_cast; exact h

lemma div_bound {T D ℓ Y c : ℝ} (hD : 0 < D) (hℓ : 0 ≤ ℓ) (h : T * D ≤ ℓ * (D - Y))
    (hY : D * (1 / 2 - c) ≤ Y) : T ≤ ℓ * (1 / 2 + c) := by
  have h1 : ℓ * (D - Y) ≤ ℓ * (D * (1 / 2 + c)) := mul_le_mul_of_nonneg_left (by linarith) hℓ
  have h2 : T * D ≤ ℓ * (1 / 2 + c) * D := by linarith
  exact le_of_mul_le_mul_right h2 hD

section
variable {PA PB PS : ℤ → Prop} [DecidablePred PA] [DecidablePred PB] [DecidablePred PS]

/-- **Good stage.** -/
theorem good_real (hsum : ∀ x y, PA x → PB y → PS (x + y)) {K η u1 u2 u' v' : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hK : 2 ≤ η * K) (hu' : 6 * η ≤ u') (huv : u' ≤ v') (hv' : v' ≤ 2 - 6 * η)
    {a0 a1 : ℤ} (ha0 : PA a0) (ha1 : PA a1) (h0l : (u1 - η) * K ≤ a0) (h0r : (a0 : ℝ) < (u1 + η) * K)
    (h1l : (u1 + 2 - η) * K ≤ a1) (h1r : (a1 : ℝ) < (u1 + 2 + η) * K)
    (hgood : ((a1 - a0 : ℤ) : ℝ) - (Esum PA PB a0 a1 ⌈(u2 - 3 * η) * K⌉ ⌊(u2 + 2 + 3 * η) * K⌋).card ≤
      16 * η * K) :
    (((Finset.Ico ⌈(u2 + u') * K⌉ ⌈(u2 + v') * K⌉).filter PB).card : ℝ) + (v' - u') * K - 1 ≤
      ((Finset.Ico ⌈(u1 + u2 + u' - η) * K⌉ ⌈(u1 + u2 + v' + 2 * η) * K⌉).filter PS).card +
      ((Finset.Ico ⌈(u1 + u2 + 2 + u' - η) * K⌉ ⌈(u1 + u2 + 2 + v' + 2 * η) * K⌉).filter PS).card +
      16 * η * K := by
  have hKpos : 0 < K := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hη.le h; linarith
  have pη : η * K ≤ 1 / 100 * K := mul_le_mul_of_nonneg_right hη1 hKpos.le
  have pu : 6 * η * K ≤ u' * K := mul_le_mul_of_nonneg_right hu' hKpos.le
  have pv : v' * K ≤ (2 - 6 * η) * K := mul_le_mul_of_nonneg_right hv' hKpos.le
  have puv : u' * K ≤ v' * K := mul_le_mul_of_nonneg_right huv hKpos.le
  set b0 := ⌈(u2 - 3 * η) * K⌉
  set b1 := ⌊(u2 + 2 + 3 * η) * K⌋
  have hb0l : (u2 - 3 * η) * K ≤ b0 := Int.le_ceil _
  have hb0r : (b0 : ℝ) < (u2 - 3 * η) * K + 1 := Int.ceil_lt_add_one _
  have hb1l : (b1 : ℝ) ≤ (u2 + 2 + 3 * η) * K := Int.floor_le _
  have hb1r : (u2 + 2 + 3 * η) * K < b1 + 1 := Int.lt_floor_add_one _
  have h01 : a0 < a1 := by
    have : (a0 : ℝ) < a1 := by linarith
    exact_mod_cast this
  have hMb : a1 - a0 ≤ b1 - b0 := by
    have : ((a1 - a0 : ℤ) : ℝ) ≤ ((b1 - b0 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set A := ⌈(u2 + u') * K⌉
  set B := ⌈(u2 + v') * K⌉
  have hAl : (u2 + u') * K ≤ A := Int.le_ceil _
  have hAr : (A : ℝ) < (u2 + u') * K + 1 := Int.ceil_lt_add_one _
  have hBl : (u2 + v') * K ≤ B := Int.le_ceil _
  have hBr : (B : ℝ) < (u2 + v') * K + 1 := Int.ceil_lt_add_one _
  have hAB : A ≤ B := Int.ceil_mono (by linarith)
  have hc1 : b1 - b0 - (a1 - a0) + 1 ≤ A - b0 := by
    have : ((b1 - b0 - (a1 - a0) + 1 : ℤ) : ℝ) ≤ ((A - b0 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hc2 : B - b0 ≤ a1 - a0 := by
    have : ((B - b0 : ℤ) : ℝ) ≤ ((a1 - a0 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have key := fold_missing (X := XsP PA a0 a1) (Y := XsP PB b0 b1) hsum ha0 ha1 h01
    (fun x hx => by rw [mem_XsP] at hx; exact ⟨hx.1.1, hx.1.2, hx.2⟩)
    (fun y hy => by rw [mem_XsP] at hy; exact ⟨hy.1.1, hy.1.2, hy.2⟩) hMb hc1 (by omega) hc2
  -- (1) the count of `Y`
  have h1 : ((Finset.Ico A B).filter PB).card ≤
      ((Finset.Ico (A - b0) (B - b0)).filter (fun c => PB (c + b0))).card :=
    card_filter_le_shift (s := b0) (by omega) (by omega) (fun N _ _ h => by simpa using h)
  -- (2), (3): missing sums
  have hJ : ((Finset.Ico (A - b0) (B - b0)).card : ℤ) = B - A := by
    rw [Int.card_Ico_of_le _ _ (by omega)]; ring
  have n1 := card_filter_add_card_filter_not (s := Finset.Ico (A - b0) (B - b0))
    (fun c => PS (c + a0 + b0))
  have n2 := card_filter_add_card_filter_not (s := Finset.Ico (A - b0) (B - b0))
    (fun c => PS (c + a1 + b0))
  have t1 : ((Finset.Ico (A - b0) (B - b0)).filter (fun c => PS (c + a0 + b0))).card ≤
      ((Finset.Ico ⌈(u1 + u2 + u' - η) * K⌉ ⌈(u1 + u2 + v' + 2 * η) * K⌉).filter PS).card := by
    apply card_filter_le_shift (s := -(a0 + b0))
    · have := Int.ceil_le.2 (show (u1 + u2 + u' - η) * K ≤ ((A + a0 : ℤ) : ℝ) by push_cast; linarith)
      omega
    · have := le_ceil_of_lt (show ((B + a0 : ℤ) : ℝ) < (u1 + u2 + v' + 2 * η) * K by push_cast; linarith)
      omega
    · intro N _ _ h; rwa [show N - -(a0 + b0) = N + a0 + b0 by ring]
  have t2 : ((Finset.Ico (A - b0) (B - b0)).filter (fun c => PS (c + a1 + b0))).card ≤
      ((Finset.Ico ⌈(u1 + u2 + 2 + u' - η) * K⌉ ⌈(u1 + u2 + 2 + v' + 2 * η) * K⌉).filter PS).card := by
    apply card_filter_le_shift (s := -(a1 + b0))
    · have := Int.ceil_le.2
        (show (u1 + u2 + 2 + u' - η) * K ≤ ((A + a1 : ℤ) : ℝ) by push_cast; linarith)
      omega
    · have := le_ceil_of_lt
        (show ((B + a1 : ℤ) : ℝ) < (u1 + u2 + 2 + v' + 2 * η) * K by push_cast; linarith)
      omega
    · intro N _ _ h; rwa [show N - -(a1 + b0) = N + a1 + b0 by ring]
  -- combine (in `ℤ`, then in `ℝ`)
  have hEint : ((a1 - a0 : ℤ) : ℝ) - ((Esum PA PB a0 a1 b0 b1).card : ℤ) ≤ 16 * η * K := by
    push_cast at hgood ⊢; linarith
  have comb : (((Finset.Ico A B).filter PB).card : ℤ) + (B - A) ≤
      (((Finset.Ico ⌈(u1 + u2 + u' - η) * K⌉ ⌈(u1 + u2 + v' + 2 * η) * K⌉).filter PS).card : ℤ) +
      ((Finset.Ico ⌈(u1 + u2 + 2 + u' - η) * K⌉ ⌈(u1 + u2 + 2 + v' + 2 * η) * K⌉).filter PS).card +
      ((a1 - a0) - (Esum PA PB a0 a1 b0 b1).card) := by
    have n1' : (((Finset.Ico (A - b0) (B - b0)).filter (fun c => PS (c + a0 + b0))).card : ℤ) +
        ((Finset.Ico (A - b0) (B - b0)).filter (fun c => ¬ PS (c + a0 + b0))).card = B - A := by
      rw [← hJ]; exact_mod_cast n1
    have n2' : (((Finset.Ico (A - b0) (B - b0)).filter (fun c => PS (c + a1 + b0))).card : ℤ) +
        ((Finset.Ico (A - b0) (B - b0)).filter (fun c => ¬ PS (c + a1 + b0))).card = B - A := by
      rw [← hJ]; exact_mod_cast n2
    have h1' : (((Finset.Ico A B).filter PB).card : ℤ) ≤
        ((Finset.Ico (A - b0) (B - b0)).filter (fun c => PB (c + b0))).card := by exact_mod_cast h1
    have t1' : (((Finset.Ico (A - b0) (B - b0)).filter (fun c => PS (c + a0 + b0))).card : ℤ) ≤
        ((Finset.Ico ⌈(u1 + u2 + u' - η) * K⌉ ⌈(u1 + u2 + v' + 2 * η) * K⌉).filter PS).card := by
      exact_mod_cast t1
    have t2' : (((Finset.Ico (A - b0) (B - b0)).filter (fun c => PS (c + a1 + b0))).card : ℤ) ≤
        ((Finset.Ico ⌈(u1 + u2 + 2 + u' - η) * K⌉ ⌈(u1 + u2 + 2 + v' + 2 * η) * K⌉).filter PS).card := by
      exact_mod_cast t2
    have key' := key
    simp only [Esum] at key' ⊢
    linarith
  have comb' : ((((Finset.Ico A B).filter PB).card : ℤ) : ℝ) + ((B - A : ℤ) : ℝ) ≤
      ((((Finset.Ico ⌈(u1 + u2 + u' - η) * K⌉ ⌈(u1 + u2 + v' + 2 * η) * K⌉).filter PS).card : ℤ) : ℝ) +
      ((((Finset.Ico ⌈(u1 + u2 + 2 + u' - η) * K⌉ ⌈(u1 + u2 + 2 + v' + 2 * η) * K⌉).filter PS).card :
        ℤ) : ℝ) + (((a1 - a0) - (Esum PA PB a0 a1 b0 b1).card : ℤ) : ℝ) := by
    rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_add]; exact_mod_cast comb
  push_cast at comb' hEint ⊢
  linarith

/-- **Bad stage** (Kneser). -/
theorem bad_real {K η u1 u2 : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hK : 10 / η ≤ η * K) {a0 a1 : ℤ}
    (ha0 : PA a0) (h0l : (u1 - η) * K ≤ a0) (h0r : (a0 : ℝ) < (u1 + η) * K)
    (h1l : (u1 + 2 - η) * K ≤ a1) (h1r : (a1 : ℝ) < (u1 + 2 + η) * K)
    (hbad : 16 * η * K <
      ((a1 - a0 : ℤ) : ℝ) - (Esum PA PB a0 a1 ⌈(u2 - 3 * η) * K⌉ ⌊(u2 + 2 + 3 * η) * K⌋).card)
    (hXc : (1 - 3 * η) * K ≤ ((Finset.Ico ⌈(u1 + η) * K⌉ ⌈(u1 + 2 - η) * K⌉).filter PA).card)
    (hYc : (1 - η) * K ≤ ((Finset.Ico ⌈u2 * K⌉ ⌈(u2 + 2) * K⌉).filter PB).card)
    {u' v' : ℝ} (hu' : 6 * η ≤ u') (huv : u' ≤ v') (hv' : v' ≤ 2 - 6 * η) :
    (((Finset.Ico ⌈(u1 + u') * K⌉ ⌈(u1 + v') * K⌉).filter PA).card : ℝ) ≤
        ((v' - u') * K + 1 + 6 / η) * (1 / 2 + 4 * η) ∧
      (((Finset.Ico ⌈(u2 + u') * K⌉ ⌈(u2 + v') * K⌉).filter PB).card : ℝ) ≤
        ((v' - u') * K + 1 + 6 / η) * (1 / 2 + 4 * η) := by
  have hinv : 100 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have e6 : 6 / η = 6 * (1 / η) := by ring
  have e10 : 10 / η = 10 * (1 / η) := by ring
  have hηK : 1000 ≤ η * K := by linarith
  have hKpos : 0 < K := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hη.le h; linarith
  have pη : η * K ≤ 1 / 100 * K := mul_le_mul_of_nonneg_right hη1 hKpos.le
  have pηη : 0 ≤ η * η * K := by positivity
  have pu : 6 * η * K ≤ u' * K := mul_le_mul_of_nonneg_right hu' hKpos.le
  have pv : v' * K ≤ (2 - 6 * η) * K := mul_le_mul_of_nonneg_right hv' hKpos.le
  have puv : u' * K ≤ v' * K := mul_le_mul_of_nonneg_right huv hKpos.le
  set b0 := ⌈(u2 - 3 * η) * K⌉
  set b1 := ⌊(u2 + 2 + 3 * η) * K⌋
  have hb0l : (u2 - 3 * η) * K ≤ b0 := Int.le_ceil _
  have hb0r : (b0 : ℝ) < (u2 - 3 * η) * K + 1 := Int.ceil_lt_add_one _
  have hb1l : (b1 : ℝ) ≤ (u2 + 2 + 3 * η) * K := Int.floor_le _
  have hb1r : (u2 + 2 + 3 * η) * K < b1 + 1 := Int.lt_floor_add_one _
  have hM : 0 < a1 - a0 := by
    have : (0 : ℝ) < ((a1 - a0 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have he : 0 ≤ b1 - b0 - (a1 - a0) := by
    have : (0 : ℝ) ≤ ((b1 - b0 - (a1 - a0) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- sizes
  have hXcard : ((Finset.Ico ⌈(u1 + η) * K⌉ ⌈(u1 + 2 - η) * K⌉).filter PA).card ≤ (XsP PA a0 a1).card := by
    have l1 := le_ceil_of_lt h0r
    have l2 := ceil_le_of_lt (show (u1 + 2 - η) * K ≤ (a1 : ℝ) + 1 by linarith)
    refine le_trans (card_filter_le_shift (c1 := 0) (c2 := a1 - a0 + 1) (s := a0)
      (Q := (· ∈ XsP PA a0 a1)) (by omega) (by omega) ?_) ?_
    · intro N hN1 hN2 hN
      rw [mem_XsP]; exact ⟨⟨by omega, by omega⟩, by simpa using hN⟩
    · exact card_le_card fun x hx => (mem_filter.1 hx).2
  have hYcard : ((Finset.Ico ⌈u2 * K⌉ ⌈(u2 + 2) * K⌉).filter PB).card ≤ (XsP PB b0 b1).card := by
    have l1 : b0 ≤ ⌈u2 * K⌉ := Int.ceil_mono (by linarith)
    have l2 : ⌈(u2 + 2) * K⌉ ≤ b1 + 1 := ceil_le_of_lt (by linarith)
    refine le_trans (card_filter_le_shift (c1 := 0) (c2 := b1 - b0 + 1) (s := b0)
      (Q := (· ∈ XsP PB b0 b1)) (by omega) (by omega) ?_) ?_
    · intro N hN1 hN2 hN
      rw [mem_XsP]; exact ⟨⟨by omega, by omega⟩, by simpa using hN⟩
    · exact card_le_card fun x hx => (mem_filter.1 hx).2
  have hXr : (1 - 3 * η) * K ≤ ((XsP PA a0 a1).card : ℝ) := hXc.trans (by exact_mod_cast hXcard)
  have hYr : (1 - η) * K ≤ ((XsP PB b0 b1).card : ℝ) := hYc.trans (by exact_mod_cast hYcard)
  have hXne : (XsP PA a0 a1).Nonempty :=
    ⟨0, by rw [mem_XsP]; exact ⟨⟨le_rfl, hM.le⟩, by simpa using ha0⟩⟩
  have hYne : (XsP PB b0 b1).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < (XsP PB b0 b1).card := by linarith
    exact_mod_cast this
  have hX : ∀ x ∈ XsP PA a0 a1, 0 ≤ x ∧ x ≤ a1 - a0 := fun x hx => (mem_XsP.1 hx).1
  have hY : ∀ y ∈ XsP PB b0 b1, 0 ≤ y ∧ y ≤ (a1 - a0) + (b1 - b0 - (a1 - a0)) := fun y hy => by
    have := (mem_XsP.1 hy).1; constructor <;> omega
  have hbad' : 16 * η * K < ((a1 - a0 : ℤ) : ℝ) - ((Esum PA PB a0 a1 b0 b1).card : ℤ) := by
    push_cast at hbad ⊢; linarith
  have hlt : ((Esum PA PB a0 a1 b0 b1).card : ℤ) < a1 - a0 := by
    have : (((Esum PA PB a0 a1 b0 b1).card : ℤ) : ℝ) < ((a1 - a0 : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨k, hk, ⟨q, hq⟩, hi, hii, hiii⟩ := fold_kneser hM he hXne hYne hX hY hlt
  have hq0 : 0 < q := by
    by_contra hc; push Not at hc
    have : k * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le hc
    omega
  have hMk : (a1 - a0) / k = q := by rw [hq, Int.mul_ediv_cancel_left _ hk.ne']
  rw [hMk] at hi
  -- `q ≥ η K`, hence `k η ≤ 3`
  have hi' : (((XsP PA a0 a1).card : ℤ) : ℝ) + (((XsP PB b0 b1).card : ℤ) : ℝ) ≤
      (((Esum PA PB a0 a1 b0 b1).card : ℤ) : ℝ) + (q : ℝ) + ((b1 - b0 - (a1 - a0) : ℤ) : ℝ) + 2 := by
    exact_mod_cast hi
  push_cast at hi' hbad'
  have hqr : η * K ≤ (q : ℝ) := by linarith
  have hqM : (k : ℝ) * q = a1 - a0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hq; push_cast at this; linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkη : (k : ℝ) * η ≤ 3 := by
    have h1 : (k : ℝ) * (η * K) ≤ k * q := mul_le_mul_of_nonneg_left hqr hk0.le
    by_contra hc; push Not at hc
    have h2 : 3 * K < (k : ℝ) * η * K := mul_lt_mul_of_pos_right hc hKpos
    linarith
  have hk6 : 2 * (k : ℝ) ≤ 6 / η := by rw [le_div_iff₀ hη]; linarith
  constructor
  · -- side `A`
    set A := ⌈(u1 + u') * K⌉
    set B := ⌈(u1 + v') * K⌉
    have hAl : (u1 + u') * K ≤ A := Int.le_ceil _
    have hBr : (B : ℝ) < (u1 + v') * K + 1 := Int.ceil_lt_add_one _
    have hAB : A ≤ B := Int.ceil_mono (by linarith)
    have l1 : a0 ≤ A := le_ceil_of_lt (by linarith)
    have l2 : B ≤ a1 := by
      have : (B : ℝ) ≤ a1 := by linarith
      exact_mod_cast this
    have hw : ((Finset.Ico A B).filter PA).card ≤
        ((Finset.Ico (A - a0) (B - a0)).filter (· ∈ XsP PA a0 a1)).card := by
      apply card_filter_le_shift (s := a0) (by omega) (by omega)
      intro N hN1 hN2 hN
      rw [mem_XsP]; exact ⟨⟨by omega, by omega⟩, by simpa using hN⟩
    have h2 := hii (A - a0) (B - a0) (by omega)
    have h2' : ((((Finset.Ico (A - a0) (B - a0)).filter (· ∈ XsP PA a0 a1)).card : ℤ) : ℝ) *
        (((a1 - a0) + (b1 - b0 - (a1 - a0)) + 1 + 2 * k : ℤ) : ℝ) ≤
        ((B - a0 - (A - a0) + 2 * k : ℤ) : ℝ) *
        (((a1 - a0) + (b1 - b0 - (a1 - a0)) + 1 + 2 * k - (XsP PB b0 b1).card : ℤ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h2'
    set T : ℝ := ((((Finset.Ico (A - a0) (B - a0)).filter (· ∈ XsP PA a0 a1)).card : ℤ) : ℝ)
    set D : ℝ := (a1 - a0) + (b1 - b0 - (a1 - a0)) + 1 + 2 * k
    set ℓ : ℝ := B - a0 - (A - a0) + 2 * k
    have hDpos : 0 < D := by simp only [D]; linarith
    have hDle : D ≤ (2 + 7 * η) * K := by simp only [D]; linarith
    have hDY : D * (1 / 2 - 4 * η) ≤ ((XsP PB b0 b1).card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hDle (show (0 : ℝ) ≤ 1 / 2 - 4 * η by linarith)
      linarith
    have hℓ0 : 0 ≤ ℓ := by
      simp only [ℓ]; have : (A : ℝ) ≤ B := by exact_mod_cast hAB
      linarith
    have h4 : T ≤ ℓ * (1 / 2 + 4 * η) := div_bound hDpos hℓ0 h2' (by linarith)
    have h5 : ℓ ≤ (v' - u') * K + 1 + 6 / η := by simp only [ℓ]; linarith
    have hw' : (((Finset.Ico A B).filter PA).card : ℝ) ≤ T := by
      simp only [T]; push_cast; exact_mod_cast hw
    calc (((Finset.Ico A B).filter PA).card : ℝ) ≤ ℓ * (1 / 2 + 4 * η) := hw'.trans h4
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by linarith)
  · -- side `B`
    set A := ⌈(u2 + u') * K⌉
    set B := ⌈(u2 + v') * K⌉
    have hAl : (u2 + u') * K ≤ A := Int.le_ceil _
    have hBr : (B : ℝ) < (u2 + v') * K + 1 := Int.ceil_lt_add_one _
    have hAB : A ≤ B := Int.ceil_mono (by linarith)
    have l1 : b0 ≤ A := Int.ceil_mono (by linarith)
    have l2 : B ≤ b1 := by
      have : (B : ℝ) < b1 + 1 := by linarith
      have : B < b1 + 1 := by exact_mod_cast this
      omega
    have hw : ((Finset.Ico A B).filter PB).card ≤
        ((Finset.Ico (A - b0) (B - b0)).filter (· ∈ XsP PB b0 b1)).card := by
      apply card_filter_le_shift (s := b0) (by omega) (by omega)
      intro N hN1 hN2 hN
      rw [mem_XsP]; exact ⟨⟨by omega, by omega⟩, by simpa using hN⟩
    have h2 := hiii (A - b0) (B - b0) (by omega)
    have h2' : ((((Finset.Ico (A - b0) (B - b0)).filter (· ∈ XsP PB b0 b1)).card : ℤ) : ℝ) *
        (((a1 - a0) + 1 + 2 * k : ℤ) : ℝ) ≤ ((B - b0 - (A - b0) + 2 * k : ℤ) : ℝ) *
        (((a1 - a0) + 1 + 2 * k - (XsP PA a0 a1).card : ℤ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h2'
    set T : ℝ := ((((Finset.Ico (A - b0) (B - b0)).filter (· ∈ XsP PB b0 b1)).card : ℤ) : ℝ)
    set D : ℝ := (a1 - a0) + 1 + 2 * k
    set ℓ : ℝ := B - b0 - (A - b0) + 2 * k
    have hDpos : 0 < D := by simp only [D]; linarith
    have hDle : D ≤ (2 + 3 * η) * K := by simp only [D]; linarith
    have hDX : D * (1 / 2 - 4 * η) ≤ ((XsP PA a0 a1).card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hDle (show (0 : ℝ) ≤ 1 / 2 - 4 * η by linarith)
      linarith
    have hℓ0 : 0 ≤ ℓ := by
      simp only [ℓ]; have : (A : ℝ) ≤ B := by exact_mod_cast hAB
      linarith
    have h4 : T ≤ ℓ * (1 / 2 + 4 * η) := div_bound hDpos hℓ0 h2' (by linarith)
    have h5 : ℓ ≤ (v' - u') * K + 1 + 6 / η := by simp only [ℓ]; linarith
    have hw' : (((Finset.Ico A B).filter PB).card : ℝ) ≤ T := by
      simp only [T]; push_cast; exact_mod_cast hw
    calc (((Finset.Ico A B).filter PB).card : ℝ) ≤ ℓ * (1 / 2 + 4 * η) := hw'.trans h4
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by linarith)

end

end BridgePlan.Above.Fold
