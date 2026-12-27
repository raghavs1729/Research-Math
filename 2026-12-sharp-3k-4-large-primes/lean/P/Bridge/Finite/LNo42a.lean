import P.Bridge.Finite.LNo4

/-!
# Lemma L, no neighbour, step (iv.2): `N ∈ B`, `2 ∉ B` — setup (w4b l.1181–1191)

`N = l − 1`. Modulo `N`, `|A mod N| = a` and `|B mod N| = a − 1`, so the reduced sumset is full and
`T` loses exactly `a + 1` points: one class `c₀` has one representative more than
`1 + [c ∈ A mod N]`. With indicators `ind S s`, this gives the class identities used for the
recurrence `eq:w4b-rec2`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- A sum of nonnegative integers equal to `1` has exactly one nonzero term. -/
theorem sum_eq_one_unique (S : Finset ℤ) (f : ℤ → ℤ) (h0 : ∀ c ∈ S, 0 ≤ f c)
    (hs : ∑ c ∈ S, f c = 1) : ∃ c0 ∈ S, f c0 = 1 ∧ ∀ c ∈ S, c ≠ c0 → f c = 0 := by
  have : ∃ c0 ∈ S, 1 ≤ f c0 := by
    by_contra hc; push Not at hc
    have : ∑ c ∈ S, f c = 0 := sum_eq_zero (fun c hc' => by have := h0 c hc'; have := hc c hc'; omega)
    omega
  obtain ⟨c0, hc0, hf⟩ := this
  have hsplit := add_sum_erase S f hc0
  have hrest : 0 ≤ ∑ c ∈ S.erase c0, f c := sum_nonneg (fun c hc => h0 c (mem_of_mem_erase hc))
  refine ⟨c0, hc0, by omega, fun c hc hne => ?_⟩
  have hz : ∑ c ∈ S.erase c0, f c = 0 := by omega
  exact (sum_eq_zero_iff_of_nonneg (fun c hc => h0 c (mem_of_mem_erase hc))).1 hz c
    (mem_erase.2 ⟨hne, hc⟩)

/-- Pigeonhole: residue sets with sizes adding to more than `n` have the full reduced sum. -/
theorem full_sum (P Q : Finset ℤ) (n : ℤ) (hn : 0 < n) (hP : ∀ x ∈ P, 0 ≤ x ∧ x < n)
    (hQ : ∀ y ∈ Q, 0 ≤ y ∧ y < n) (h : n < (P.card : ℤ) + Q.card) :
    ∀ r, 0 ≤ r → r < n → r ∈ resid (P + Q) n := by
  intro r hr0 hr1
  set R := Q.image (fun y => (r - y) % n)
  have hRc : R.card = Q.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have hx' := hQ x hx; have hy' := hQ y hy
    simp only at e
    have : n ∣ (r - y) - (r - x) := Int.ModEq.dvd e
    rw [show r - y - (r - x) = x - y by ring] at this
    exact eq_of_dvd_of_bounds hy'.1 hy'.2 hx'.1 hx'.2 (by
      rw [show x - y = -(y - x) by ring, dvd_neg] at this; exact this) |>.symm
  have hne : (R ∩ P).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have hsub : R ∪ P ⊆ Ico 0 n := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨y, -, rfl⟩ := mem_image.1 hx
        exact mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn⟩
      · exact mem_Ico.2 (hP x hx)
    have := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 hc), hRc, Int.card_Ico] at this
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxR, hxP⟩ := mem_inter.1 hx
  obtain ⟨y, hy, e⟩ := mem_image.1 hxR
  refine mem_resid.2 ⟨x + y, add_mem_add hxP hy, ?_⟩
  rw [← e, Int.emod_add_emod, show r - y + y = r by ring, Int.emod_eq_of_lt hr0 hr1]

/-- Two-step induction on an integer interval. -/
theorem two_step_ind (P : ℤ → Prop) (lo hi : ℤ) (h0 : P lo) (h1 : P (lo + 1))
    (hstep : ∀ s, lo + 2 ≤ s → s ≤ hi → P (s - 2) → P s) : ∀ s, lo ≤ s → s ≤ hi → P s := by
  intro s hlo hhi
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s - lo = n := ⟨(s - lo).toNat, by omega⟩
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h2 : lo + 2 ≤ s
    · exact hstep s h2 hhi (ih (n - 2) (by omega) (s - 2) (by omega) (by omega) (by omega))
    · rcases (show s = lo ∨ s = lo + 1 by omega) with rfl | rfl
      · exact h0
      · exact h1

/-- Data of step (iv.2). -/
structure N42 (l m a b p q : ℤ) (A B : Finset ℤ) : Prop where
  n4 : N4 l m a b p q A B
  hNB : l - 1 ∈ B
  h2B : (2 : ℤ) ∉ B

namespace N42

variable {l m a b p q : ℤ} {A B : Finset ℤ} (h : N42 l m a b p q A B)
include h

theorem basics : 25 ≤ l ∧ l = m - 1 ∧ m = 2 * a ∧ b = a ∧ 13 ≤ a := by
  have := h.n4.lpos; have := h.n4.nb.hl; have := h.n4.nb.lq.ld.hm; have := h.n4.ba
  have := h.n4.nb.lq.ld.ha
  exact ⟨by assumption, by assumption, by omega, by assumption, by assumption⟩

theorem Tbd {t : ℤ} (ht : t ∈ A + B) : 0 ≤ t ∧ t ≤ 2 * (l - 1) + 3 := by
  have := h.n4.nb.lq.ld.T_bd ht; have := h.basics; omega

/-- `2 ∈ A`. -/
theorem A2 : (2 : ℤ) ∈ A := by
  obtain ⟨hl, hlm, hm, hba, ha⟩ := h.basics
  have h2 := (h.n4.nb.two_mem h.n4.hbig).1
  obtain ⟨x, hx, y, hy, e⟩ := mem_add.1 h2
  have := h.n4.nb.lq.ld.hA x hx; have := h.n4.nb.lq.ld.hB y hy
  rcases (show (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0) by omega) with
    ⟨-, e2⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
  · exact absurd (e2 ▸ hy) h.h2B
  · exact absurd (e1 ▸ hx) h.n4.A1
  · rwa [← e1]

/-- The class count modulo `N`: `|fib s| = [s ∈ T] + [s + N ∈ T] + [s + 2N ∈ T]`. -/
theorem fib_card {s : ℤ} (h0 : 0 ≤ s) (h1 : s < l - 1) :
    ((fib (A + B) (l - 1) s).card : ℤ) =
      ind (A + B) s + ind (A + B) (s + (l - 1)) + ind (A + B) (s + 2 * (l - 1)) := by
  obtain ⟨hl, hlm, hm, hba, ha⟩ := h.basics
  have e : fib (A + B) (l - 1) s = (A + B) ∩ {s, s + (l - 1), s + 2 * (l - 1)} := by
    ext t
    simp only [fib, mem_filter, mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ht, e⟩
      refine ⟨ht, ?_⟩
      have htb := h.Tbd ht
      have hd : l - 1 ∣ t - s := by rw [← e]; exact dvd_sub_emod _ t
      obtain ⟨k, hk⟩ := hd
      have : k = 0 ∨ k = 1 ∨ k = 2 := by
        have : 0 ≤ k := by by_contra hc; push Not at hc; nlinarith
        have : k ≤ 2 := by by_contra hc; push Not at hc; nlinarith
        omega
      rcases this with rfl | rfl | rfl
      · left; linarith
      · right; left; linarith
      · right; right; linarith
    · rintro ⟨ht, e | e | e⟩
      · exact ⟨ht, by rw [e]; exact Int.emod_eq_of_lt h0 h1⟩
      · exact ⟨ht, by rw [e, Int.add_emod_right]; exact Int.emod_eq_of_lt h0 h1⟩
      · exact ⟨ht, by rw [e, show s + 2 * (l - 1) = s + (l - 1) * 2 by ring,
          Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt h0 h1⟩
  rw [e]
  unfold ind
  have hne1 : s ≠ s + (l - 1) := by omega
  have hne2 : s ≠ s + 2 * (l - 1) := by omega
  have hne3 : s + (l - 1) ≠ s + 2 * (l - 1) := by omega
  by_cases h1 : s ∈ A + B <;> by_cases h2 : s + (l - 1) ∈ A + B <;>
    by_cases h3 : s + 2 * (l - 1) ∈ A + B <;> simp [h1, h2, h3, inter_insert_of_mem,
      inter_insert_of_notMem, hne1, hne2, hne3, card_insert_of_notMem] <;> decide

/-- The single excess class `c₀` modulo `N`. -/
theorem excess : ∃ c0, 0 ≤ c0 ∧ c0 < l - 1 ∧
    ((fib (A + B) (l - 1) c0).card : ℤ) = 2 + ind (resid A (l - 1)) c0 ∧
    ∀ c, 0 ≤ c → c < l - 1 → c ≠ c0 →
      ((fib (A + B) (l - 1) c).card : ℤ) = 1 + ind (resid A (l - 1)) c := by
  obtain ⟨hl, hlm, hm, hba, ha⟩ := h.basics
  set N := l - 1 with hN
  have hNpos : 0 < N := by omega
  have hAb : ∀ x ∈ A, 0 ≤ x ∧ x ≤ l := fun x hx => h.n4.nb.lq.ld.hA x hx
  have hBb : ∀ y ∈ B, 0 ≤ y ∧ y ≤ m := fun y hy => h.n4.nb.lq.ld.hB y hy
  have hA1 := h.n4.A1; have hAl1 : N ∉ A := h.n4.Al1
  -- `|A mod N| = a`
  have hcA : ((resid A N).card : ℤ) = a := by
    rw [resid, card_image_of_injOn, h.n4.nb.lq.ld.hcA]
    intro x hx y hy e
    have hx' := hAb x hx; have hy' := hAb y hy
    simp only at e
    have hd : N ∣ x - y := Int.ModEq.dvd e.symm
    obtain ⟨k, hk⟩ := hd
    have : k = 0 ∨ k = 1 ∨ k = -1 := by
      have : -1 ≤ k := by by_contra hc; push Not at hc; nlinarith
      have : k ≤ 1 := by by_contra hc; push Not at hc; nlinarith
      omega
    rcases this with rfl | rfl | rfl
    · linarith
    · exfalso
      rcases (show (x = N ∧ y = 0) ∨ (x = N + 1 ∧ y = 1) by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact hAl1 (e1 ▸ hx)
      · exact hA1 (e2 ▸ hy)
    · exfalso
      rcases (show (y = N ∧ x = 0) ∨ (y = N + 1 ∧ x = 1) by omega) with ⟨e1, -⟩ | ⟨-, e2⟩
      · exact hAl1 (e1 ▸ hy)
      · exact hA1 (e2 ▸ hx)
  -- `|B mod N| ≥ a − 1`
  have hcB : a - 1 ≤ ((resid B N).card : ℤ) := by
    have hsub : (B.filter (· < N)) ∪ {2} ⊆ resid B N := by
      intro s hs
      rcases mem_union.1 hs with hs | hs
      · obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
        exact mem_resid.2 ⟨s, hs1, Int.emod_eq_of_lt (hBb s hs1).1 hs2⟩
      · rw [mem_singleton.1 hs]
        exact mem_resid.2 ⟨m, h.n4.nb.lq.ld.hmB, by
          rw [show m = 2 + N * 1 by omega, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by norm_num) (by omega)]⟩
    have h2n : (2 : ℤ) ∉ B.filter (· < N) := fun h2 => h.h2B (mem_filter.1 h2).1
    have := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_singleton_right.2 h2n), card_singleton] at this
    have hfc : (a : ℤ) - 2 ≤ (B.filter (· < N)).card := by
      have : (B.erase N).erase m ⊆ B.filter (· < N) := by
        intro y hy
        obtain ⟨hym, hy⟩ := mem_erase.1 hy
        obtain ⟨hyN, hy⟩ := mem_erase.1 hy
        refine mem_filter.2 ⟨hy, ?_⟩
        have := hBb y hy
        by_contra hc
        have : y = N + 1 := by omega
        exact h.n4.nb.hm1B (by rw [show m - 1 = y by omega]; exact hy)
      have h2 := card_le_card this
      rw [card_erase_of_mem (mem_erase.2 ⟨by omega, h.n4.nb.lq.ld.hmB⟩), card_erase_of_mem h.hNB] at h2
      have := h.n4.nb.lq.ld.hcB
      have : 2 ≤ B.card := by
        have := card_le_card (show ({N, m} : Finset ℤ) ⊆ B by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact h.hNB
          · exact h.n4.nb.lq.ld.hmB)
        rwa [card_pair (by omega)] at this
      omega
    push_cast at this; omega
  -- the reduced sum is full
  have hfull : ∀ r, 0 ≤ r → r < N → r ∈ resid (A + B) N := by
    intro r h0 h1
    have := full_sum (resid A N) (resid B N) N hNpos (fun x hx => resid_bd hNpos hx)
      (fun x hx => resid_bd hNpos hx) (by omega) r h0 h1
    rwa [resid_add] at this
  -- lower bounds
  have hlow : ∀ c ∈ Ico 0 N, 1 + ind (resid A N) c ≤ ((fib (A + B) N c).card : ℤ) := by
    intro c hc
    obtain ⟨hc0, hc1⟩ := mem_Ico.1 hc
    by_cases hcA : c ∈ resid A N
    · rw [ind_pos hcA]
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hcA
      have hsub : ({x, x + N} : Finset ℤ) ⊆ fib (A + B) N (x % N) := by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact mem_filter.2 ⟨by simpa using h.n4.nb.lq.ld.mem_T hx h.n4.nb.lq.ld.h0B, rfl⟩
        · rw [mem_singleton.1 hv]
          exact mem_filter.2 ⟨h.n4.nb.lq.ld.mem_T hx h.hNB, Int.add_emod_right _ _⟩
      have := card_le_card hsub
      rw [card_pair (by omega)] at this
      push_cast at this ⊢; omega
    · rw [ind_neg hcA]
      obtain ⟨t, ht, e⟩ := mem_resid.1 (hfull c hc0 hc1)
      have : 0 < (fib (A + B) N c).card := card_pos.2 ⟨t, mem_filter.2 ⟨ht, e⟩⟩
      push_cast at this ⊢; omega
  -- the total
  have hsum : ∑ c ∈ Ico 0 N, ((fib (A + B) N c).card : ℤ) = (A + B).card := by
    have := card_eq_sum_card_fiberwise (s := A + B) (t := Ico 0 N) (f := fun t => t % N)
      (fun t _ => mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hNpos⟩)
    rw [this]; push_cast; rfl
  have hsumL : ∑ c ∈ Ico 0 N, (1 + ind (resid A N) c) = N + a := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    simp only [Int.card_Ico, sub_zero]
    rw [Int.toNat_of_nonneg hNpos.le]
    have : ∑ c ∈ Ico 0 N, ind (resid A N) c = (resid A N).card := by
      unfold ind
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext c; simp only [mem_filter, mem_Ico]
      exact ⟨fun h' => h'.2, fun h' => ⟨resid_bd hNpos h', h'⟩⟩
    rw [this, hcA]
  have hT : ((A + B).card : ℤ) = N + a + 1 := by rw [h.n4.nb.lq.ld.hT]; omega
  obtain ⟨c0, hc0, hf, hrest⟩ := sum_eq_one_unique (Ico 0 N)
    (fun c => ((fib (A + B) N c).card : ℤ) - (1 + ind (resid A N) c))
    (fun c hc => by have := hlow c hc; omega) (by
      rw [sum_sub_distrib, hsum, hsumL, hT]; ring)
  obtain ⟨h0, h1⟩ := mem_Ico.1 hc0
  refine ⟨c0, h0, h1, by omega, fun c hc0' hc1' hne => ?_⟩
  have := hrest c (mem_Ico.2 ⟨hc0', hc1'⟩) hne
  omega

/-- The recurrence `eq:w4b-rec2` for `3 ≤ s ≤ N`, with `c₀` the excess class. -/
theorem rec2 {c0 : ℤ} (hc0 : 0 ≤ c0 ∧ c0 < l - 1)
    (hex : ((fib (A + B) (l - 1) c0).card : ℤ) = 2 + ind (resid A (l - 1)) c0)
    (hrest : ∀ c, 0 ≤ c → c < l - 1 → c ≠ c0 →
      ((fib (A + B) (l - 1) c).card : ℤ) = 1 + ind (resid A (l - 1)) c)
    {s : ℤ} (h3 : 3 ≤ s) (hs : s ≤ l - 1) :
    ind (A + B) s - ind A s = ind (A + B) (s - 2) - ind A (s - 2) + (if q = s - 2 then 1 else 0) +
      (if s % (l - 1) = c0 then 1 else 0) - (if s = 3 then 1 else 0) := by
  obtain ⟨hl, hlm, hm, hba, ha⟩ := h.basics
  set N := l - 1 with hN
  have hLam : ∀ c, 3 ≤ c → c < N → ind (resid A N) c = ind A c := by
    intro c h0 h1
    unfold ind
    congr 1
    apply propext
    constructor
    · intro hc
      obtain ⟨x, hx, e⟩ := mem_resid.1 hc
      have := h.n4.nb.lq.ld.hA x hx
      by_cases hxN : x < N
      · rw [Int.emod_eq_of_lt (by omega) hxN] at e; rwa [← e]
      · exfalso
        rcases (show x = N ∨ x = N + 1 by omega) with e1 | e1
        · rw [e1, Int.emod_self] at e; omega
        · rw [e1, show N + 1 = 1 + N * 1 by ring, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by norm_num) (by omega)] at e; omega
    · intro hc; exact mem_resid.2 ⟨c, hc, Int.emod_eq_of_lt (by omega) h1⟩
  have hfc : ∀ c, 0 ≤ c → c < N → ((fib (A + B) N c).card : ℤ) =
      ind (A + B) c + ind (A + B) (c + N) + ind (A + B) (c + 2 * N) :=
    fun c h0 h1 => h.fib_card (s := c) h0 h1
  have hcls : ∀ c, 0 ≤ c → c < N →
      ((fib (A + B) N c).card : ℤ) = 1 + ind (resid A N) c + (if c = c0 then 1 else 0) := by
    intro c h0 h1
    by_cases hc : c = c0
    · rw [if_pos hc, hc, hex]; ring
    · rw [if_neg hc, hrest c h0 h1 hc]; ring
  have hTmax : ∀ t, 2 * N + 3 < t → ind (A + B) t = 0 := fun t ht =>
    ind_neg (fun hT => by have := h.Tbd hT; omega)
  by_cases hs3 : s = 3
  · subst hs3
    have e1 := hfc 3 (by norm_num) (by omega)
    have e2 := hcls 3 (by norm_num) (by omega)
    have hlm' : 3 + 2 * N ∈ A + B := by
      rw [show 3 + 2 * N = l + m by omega]; exact h.n4.nb.lq.ld.mem_T h.n4.nb.lq.ld.hlA h.n4.nb.lq.ld.hmB
    have e3 := h.n4.modm (u := 1) (by norm_num) (by omega)
    rw [show (1 : ℤ) + m = 3 + N by omega, ind_neg h.n4.T1, ind_neg h.n4.A1] at e3
    rw [ind_pos hlm'] at e1
    rw [hLam 3 le_rfl (by omega)] at e2
    rw [Int.emod_eq_of_lt (by norm_num) (by omega), show (3 : ℤ) - 2 = 1 by norm_num,
      ind_neg h.n4.T1, ind_neg h.n4.A1, if_pos rfl]
    split_ifs at e2 e3 ⊢ <;> omega
  by_cases hsN : s = N
  · rw [hsN, Int.emod_self]
    have e1 := hfc 0 le_rfl (by omega)
    have e2 := hcls 0 le_rfl (by omega)
    have h0R : ind (resid A N) 0 = 1 := ind_pos (mem_resid.2 ⟨0, h.n4.nb.lq.ld.h0A, by simp⟩)
    rw [h0R] at e2
    rw [zero_add, show 0 + 2 * N = 2 * N by ring,
      ind_pos (by simpa using h.n4.nb.lq.ld.mem_T h.n4.nb.lq.ld.h0A h.n4.nb.lq.ld.h0B)] at e1
    have e3 := h.n4.modm (u := N - 2) (by omega) (by omega)
    rw [show N - 2 + m = 2 * N by omega] at e3
    rw [ind_neg h.n4.Al1, if_neg (show N ≠ 3 by omega)]
    split_ifs at e2 e3 ⊢ <;> omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have e1 := hfc s (by omega) (by omega)
    have e2 := hcls s (by omega) (by omega)
    rw [hTmax (s + 2 * N) (by omega)] at e1
    rw [hLam s (by omega) (by omega)] at e2
    have e3 := h.n4.modm (u := s - 2) (by omega) (by omega)
    rw [show s - 2 + m = s + N by omega] at e3
    rw [if_neg hs3]
    split_ifs at e2 e3 ⊢ <;> omega

end N42

end BridgePlan.Finite
