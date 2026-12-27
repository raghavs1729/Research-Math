import P.Bridge.Cited.KemKneser

/-!
# Kemperman, residue form: the periodic case

`per_case`: a critical pair `(P, Q)` modulo `n` whose sum is periodic but has a uniquely represented
element `x0 + y0` either has `P + Q = ℤ/n`, or, with `k` the index of the stabilizer of `P + Q`,
`P`, `Q` are full outside the classes of `x0`, `y0` modulo `k`, the images modulo `k` are critical and
the class of `x0 + y0` is uniquely represented (Lev's deduction of Kemperman–Scherk from Kneser).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited

open BridgePlan.Finite

/-- `|X| ≤ (n/k)(|X mod k| − 1) + |X ∩ c0|`, strictly if `X` misses a point of a class `≠ c0` it meets. -/
theorem card_le_split {n k c0 : ℤ} {X : Finset ℤ} (hk : 0 < k) (hkn : k ∣ n) (hn : 0 < n)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < n) (hc0 : c0 ∈ resid X k) :
    (X.card : ℤ) ≤ n / k * ((resid X k).card - 1) + (X.filter (fun x => x % k = c0)).card ∧
    ((∃ x ∈ X, x % k ≠ c0 ∧ ∃ x', 0 ≤ x' ∧ x' < n ∧ x' % k = x % k ∧ x' ∉ X) →
      (X.card : ℤ) < n / k * ((resid X k).card - 1) + (X.filter (fun x => x % k = c0)).card) := by
  have hsum := card_eq_sum_card_image (fun x : ℤ => x % k) X
  change X.card = ∑ c ∈ resid X k, (X.filter (fun x => x % k = c)).card at hsum
  rw [← add_sum_erase _ _ hc0] at hsum
  have hle : ∀ c ∈ (resid X k).erase c0, ((X.filter (fun x => x % k = c)).card : ℤ) ≤ n / k :=
    fun c hc => card_fib_le hk hkn hn hX (resid_bd hk (mem_of_mem_erase hc)).1
      (resid_bd hk (mem_of_mem_erase hc)).2
  have hcard : ((resid X k).erase c0).card = (resid X k).card - 1 := card_erase_of_mem hc0
  have h1 : 1 ≤ (resid X k).card := card_pos.2 ⟨c0, hc0⟩
  have hsumZ : (X.card : ℤ) = (X.filter (fun x => x % k = c0)).card +
      ∑ c ∈ (resid X k).erase c0, ((X.filter (fun x => x % k = c)).card : ℤ) := by
    rw [hsum]; push_cast; ring
  have hbound : ∑ c ∈ (resid X k).erase c0, ((X.filter (fun x => x % k = c)).card : ℤ) ≤
      ∑ c ∈ (resid X k).erase c0, n / k := sum_le_sum hle
  rw [sum_const, hcard, nsmul_eq_mul] at hbound
  push_cast [Nat.cast_sub h1] at hbound
  refine ⟨by linarith, ?_⟩
  rintro ⟨x, hx, hxc, x', h0, h1', hx'k, hx'⟩
  have hmem : x % k ∈ (resid X k).erase c0 := mem_erase.2 ⟨hxc, mem_resid.2 ⟨x, hx, rfl⟩⟩
  have hlt : ((X.filter (fun y => y % k = x % k)).card : ℤ) < n / k := by
    rw [← card_cls hk hkn hn (Int.emod_nonneg _ hk.ne') (Int.emod_lt_of_pos _ hk)]
    refine Nat.cast_lt.2 (card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩)
    · obtain ⟨hy, e⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_Ico.2 (hX y hy), e⟩
    · exact hx' (mem_filter.1 (hsub (mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1'⟩, hx'k⟩))).1
  have hstrict : ∑ c ∈ (resid X k).erase c0, ((X.filter (fun x => x % k = c)).card : ℤ) <
      ∑ c ∈ (resid X k).erase c0, n / k := sum_lt_sum hle ⟨x % k, hmem, hlt⟩
  rw [sum_const, hcard, nsmul_eq_mul] at hstrict
  push_cast [Nat.cast_sub h1] at hstrict
  linarith

/-- A `k`-periodic residue set is the union of its classes. -/
theorem eq_clsU_of_per {n k : ℤ} {S : Finset ℤ} (hk : 0 < k) (hkn : k ∣ n) (hn : 0 < n)
    (hS : ∀ s ∈ S, 0 ≤ s ∧ s < n) (hper : ∀ s ∈ S, (s + k) % n ∈ S) : S = clsU n k S := by
  have hit : ∀ s ∈ S, ∀ j : ℕ, (s + j * k) % n ∈ S := by
    intro s hs j
    induction j with
    | zero => simpa [Int.emod_eq_of_lt (hS s hs).1 (hS s hs).2] using hs
    | succ j ih =>
      have := hper _ ih
      rw [Int.emod_add_emod] at this
      push_cast; convert this using 2; ring
  ext t
  simp only [clsU, mem_filter, mem_Ico]
  constructor
  · intro ht; exact ⟨hS t ht, mem_resid.2 ⟨t, ht, rfl⟩⟩
  · rintro ⟨⟨h0, h1⟩, htr⟩
    obtain ⟨s, hs, e⟩ := mem_resid.1 htr
    have hkd : k ∣ (t - s) % n := by
      have h1 : k ∣ t - s := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, e, sub_self, Int.zero_emod])
      have h2 : k ∣ (t - s) - (t - s) % n := dvd_trans hkn (dvd_sub_emod n (t - s))
      have := dvd_sub h1 h2; simpa using this
    obtain ⟨j, hj⟩ := hkd
    have hj0 : 0 ≤ j := by
      have := Int.emod_nonneg (t - s) hn.ne'
      rw [hj] at this
      exact nonneg_of_mul_nonneg_right (by linarith) hk
    have := hit s hs j.toNat
    rw [Int.toNat_of_nonneg hj0, show s + j * k = s + (t - s) % n by rw [hj]; ring,
      Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt h0 h1] at this
    exact this

set_option maxHeartbeats 1600000 in
/-- **The periodic case.** -/
theorem per_case {n : ℤ} {P Q : Finset ℤ} {x0 y0 : ℤ} (hn : 0 < n)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x < n) (hQ : ∀ y ∈ Q, 0 ≤ y ∧ y < n) (hx0 : x0 ∈ P) (hy0 : y0 ∈ Q)
    (hcr : ((resid (P + Q) n).card : ℤ) + 1 = P.card + Q.card)
    (hnap : ¬ Aper n (resid (P + Q) n)) (hu : UniqRep n P Q x0 y0) :
    ((resid (P + Q) n).card : ℤ) = n ∨
    ∃ k : ℤ, 2 ≤ k ∧ k < n ∧ k ∣ n ∧ FullOut n k P x0 ∧ FullOut n k Q y0 ∧
      ((resid (resid P k + resid Q k) k).card : ℤ) + 1 = (resid P k).card + (resid Q k).card ∧
      (∀ x ∈ P, ∀ y ∈ Q, (x + y) % k = (x0 + y0) % k → x % k = x0 % k ∧ y % k = y0 % k) := by
  set S := resid (P + Q) n with hSdef
  have hSb : ∀ s ∈ S, 0 ≤ s ∧ s < n := fun s hs => resid_bd hn hs
  obtain ⟨k, hk0, hkn, hper, hdiv, hkne⟩ := kneser_holes hn ⟨x0, hx0⟩ ⟨y0, hy0⟩ hP hQ
  unfold Aper at hnap; push Not at hnap
  obtain ⟨g, hg0, hgn, hg⟩ := hnap
  have hkg : k ≤ g := Int.le_of_dvd hg0 (hdiv g hg)
  have hSle : (S.card : ℤ) ≤ n := by
    have := card_le_card (show S ⊆ Ico 0 n from fun s hs => mem_Ico.2 (hSb s hs))
    rw [Int.card_Ico] at this; omega
  have hh : 0 < n / k := Int.ediv_pos_of_pos_of_dvd hn hk0.le hkn
  have hSeq := eq_clsU_of_per hk0 hkn hn hSb hper
  have hScard : (S.card : ℤ) = n / k * (resid S k).card := by
    have := card_clsU (X := S) hk0 hkn hn
    rw [← hSeq] at this; exact this
  rcases eq_or_lt_of_le (show 1 ≤ k by omega) with hk1 | hk2
  · -- `k = 1`: the sum is everything
    left
    subst hk1
    have h1 : ∀ X : Finset ℤ, X.Nonempty → (resid X 1).card = 1 := by
      intro X hX
      rw [card_eq_one]; refine ⟨0, ?_⟩
      ext c; simp only [mem_resid, Int.emod_one, mem_singleton]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨hX.choose, hX.choose_spec, h.symm⟩⟩
    rw [h1 P ⟨x0, hx0⟩, h1 Q ⟨y0, hy0⟩, Int.ediv_one, ← hSdef] at hkne
    push_cast at hkne
    linarith
  right
  have hk2' : 2 ≤ k := by omega
  set h := n / k
  set c0 := x0 % k
  set d0 := y0 % k
  have hx0r : c0 ∈ resid P k := mem_resid.2 ⟨x0, hx0, rfl⟩
  have hy0r : d0 ∈ resid Q k := mem_resid.2 ⟨y0, hy0, rfl⟩
  obtain ⟨sP, sP'⟩ := card_le_split hk0 hkn hn hP hx0r
  obtain ⟨sQ, sQ'⟩ := card_le_split hk0 hkn hn hQ hy0r
  set P0 := P.filter (fun x => x % k = c0)
  set Q0 := Q.filter (fun y => y % k = d0)
  -- `|P0| + |Q0| ≤ h + 1`
  have h00 : (P0.card : ℤ) + Q0.card ≤ h + 1 := by
    set f : ℤ → ℤ := fun x => (x - x0) % n
    set f' : ℤ → ℤ := fun y => (y0 - y) % n
    have hfi : Set.InjOn f (P0 : Set ℤ) := by
      intro a ha b hb e
      have ha' := hP a (mem_filter.1 ha).1; have hb' := hP b (mem_filter.1 hb).1
      have := Int.ModEq.add_right_cancel' (-x0) (show a + -x0 ≡ b + -x0 [ZMOD n] by
        simp only [f, sub_eq_add_neg] at e; exact e)
      rwa [Int.ModEq, Int.emod_eq_of_lt ha'.1 ha'.2, Int.emod_eq_of_lt hb'.1 hb'.2] at this
    have hfi' : Set.InjOn f' (Q0 : Set ℤ) := by
      intro a ha b hb e
      have ha' := hQ a (mem_filter.1 ha).1; have hb' := hQ b (mem_filter.1 hb).1
      have e' : y0 - a ≡ y0 - b [ZMOD n] := e
      have := (e'.sub_left y0)
      simp only [sub_sub_cancel] at this
      rwa [Int.ModEq, Int.emod_eq_of_lt ha'.1 ha'.2, Int.emod_eq_of_lt hb'.1 hb'.2] at this
    have hsub : P0.image f ∪ Q0.image f' ⊆ cls n k 0 := by
      intro t ht
      simp only [cls, mem_filter, mem_Ico]
      rcases mem_union.1 ht with ht | ht
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
        refine ⟨⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, ?_⟩
        rw [emod_emod' hkn, Int.sub_emod, (mem_filter.1 hx).2, sub_self, Int.zero_emod]
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 ht
        refine ⟨⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, ?_⟩
        rw [emod_emod' hkn, Int.sub_emod, (mem_filter.1 hy).2, sub_self, Int.zero_emod]
    have hint : P0.image f ∩ Q0.image f' ⊆ {0} := by
      intro t ht
      obtain ⟨h1, h2⟩ := mem_inter.1 ht
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      obtain ⟨y, hy, e⟩ := mem_image.1 h2
      have e' : y0 - y ≡ x - x0 [ZMOD n] := e
      have hxy : (x + y) % n = (x0 + y0) % n := by
        have := (e'.add_right (x0 + y)).symm
        have h3 : x - x0 + (x0 + y) = x + y := by ring
        have h4 : y0 - y + (x0 + y) = x0 + y0 := by ring
        rw [h3, h4] at this; exact this
      obtain ⟨rfl, -⟩ := hu x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 hxy
      simp [f]
    have hc1 := card_union_add_card_inter (P0.image f) (Q0.image f')
    have hc2 := card_le_card hsub
    have hc3 := card_le_card hint
    rw [card_image_of_injOn hfi, card_image_of_injOn hfi'] at hc1
    have hc4 := card_cls hk0 hkn hn le_rfl hk0
    simp only [card_singleton] at hc3
    push_cast at *
    omega
  -- the chain of inequalities is tight
  have hP0h := card_fib_le (X := P) hk0 hkn hn hP (Int.emod_nonneg x0 hk0.ne') (Int.emod_lt_of_pos x0 hk0)
  have hQ0h := card_fib_le (X := Q) hk0 hkn hn hQ (Int.emod_nonneg y0 hk0.ne') (Int.emod_lt_of_pos y0 hk0)
  have hPeq : ¬ (P.card : ℤ) < h * ((resid P k).card - 1) + P0.card := by
    intro hlt; nlinarith
  have hQeq : ¬ (Q.card : ℤ) < h * ((resid Q k).card - 1) + Q0.card := by
    intro hlt; nlinarith
  have hfP : FullOut n k P x0 := by
    intro x hx hxe x' h0 h1 e
    by_contra hx'
    exact hPeq (sP' ⟨x, hx, hxe, x', h0, h1, e, hx'⟩)
  have hfQ : FullOut n k Q y0 := by
    intro y hy hye y' h0 h1 e
    by_contra hy'
    exact hQeq (sQ' ⟨y, hy, hye, y', h0, h1, e, hy'⟩)
  refine ⟨k, hk2', lt_of_le_of_lt hkg hgn, hkn, hfP, hfQ, ?_, ?_⟩
  · have hres : resid (resid P k + resid Q k) k = resid S k := by
      rw [resid_add, hSdef, resid_resid' _ hkn]
    rw [hres]
    have : h * ((resid S k).card : ℤ) + h = h * (resid P k).card + h * (resid Q k).card := by
      nlinarith
    have : h * (((resid S k).card : ℤ) + 1) = h * ((resid P k).card + (resid Q k).card) := by
      linarith
    exact mul_left_cancel₀ hh.ne' this
  · intro x hx y hy e
    by_contra hne
    by_cases hxe : x % k = x0 % k
    · have hye : y % k ≠ y0 % k := fun h' => hne ⟨hxe, h'⟩
      -- the class of `y` is full: `x0 + y0 − x` lies in it
      have hmem := shift_mem hk0 hkn hn hfQ hy hye (z := x0 + y0 - x) (by
        apply Int.ModEq.eq; apply Int.modEq_of_dvd
        have d1 := (show x ≡ x0 [ZMOD k] from hxe).dvd
        have d2 := (show x + y ≡ x0 + y0 [ZMOD k] from e).dvd
        have : y - (x0 + y0 - x) = (x0 + y0 - (x + y)) * (-1) + 0 := by ring
        rw [show y - (x0 + y0 - x) = -((x0 + y0) - (x + y)) by ring]
        exact (dvd_neg).2 d2)
      have := hu x hx _ hmem (by rw [Int.add_emod_emod]; congr 1; ring)
      apply hye
      rw [← this.2, emod_emod' hkn]
      have d2 := (show x + y ≡ x0 + y0 [ZMOD k] from e).dvd
      apply Int.ModEq.eq; apply Int.modEq_of_dvd
      rw [show x0 + y0 - x - y = x0 + y0 - (x + y) by ring]; exact d2
    · have hmem := shift_mem hk0 hkn hn hfP hx hxe (z := x0 + y0 - y) (by
        apply Int.ModEq.eq; apply Int.modEq_of_dvd
        have d2 := (show x + y ≡ x0 + y0 [ZMOD k] from e).dvd
        rw [show x - (x0 + y0 - y) = -((x0 + y0) - (x + y)) by ring]
        exact (dvd_neg).2 d2)
      have := hu _ hmem y hy (by rw [Int.emod_add_emod]; congr 1; ring)
      apply hxe
      rw [← this.1, emod_emod' hkn]
      apply Int.ModEq.eq; apply Int.modEq_of_dvd
      have d2 := (show x + y ≡ x0 + y0 [ZMOD k] from e).dvd
      rw [show x0 + y0 - y - x = (x0 + y0) - (x + y) by ring]; exact d2

end BridgePlan.Cited
