import P.Bridge.Finite.SH5

/-!
# `lem:thshort`, one missing class: both neighbours

`OM.both_false` (w4.tex l.1412–1430): `1, m − 1 ∈ A`, `q` even, so `t = q/2`, `4 ≤ q ≤ m − 2`,
`q + 1 ∉ A`; `z` is the least element of `A` above `q` (`z ≥ q + 2`, `z − 1 ∉ W`). The choice of
`m − 1` is outer (else the hole `q + 1 + m` gives `z − 1 ∈ W`), so `q + 1` is a hole and
`y − 1 ∈ W` for `0 < y < q` in `A`. If `1` is outer (`q − 1 + m ∉ T`), `A ∩ (q, m]` is a final
interval and `A ∩ [0, q)` has run starts only at `0` and `t + 1`: at most three runs. If `1` is
inner, `A ∩ [0, q) = [0, t − 1]`, `2` is outer, `z` is outer, and steps of two from `z`, `z + 1`
give `A ∩ (q, m] = [z, m]`: two runs. Both contradict four runs in direction `1`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Closure of an integer interval under `+1`. -/
theorem interval_up {S : Finset ℤ} {lo hi : ℤ} (hlo : lo ∈ S)
    (hstep : ∀ k, lo ≤ k → k < hi → k ∈ S → k + 1 ∈ S) : ∀ k, lo ≤ k → k ≤ hi → k ∈ S := by
  have key : ∀ n : ℕ, ∀ k, lo ≤ k → k ≤ hi → k - lo ≤ n → k ∈ S := by
    intro n
    induction n with
    | zero => intro k h1 _ h3; rw [show k = lo by push_cast at h3; omega]; exact hlo
    | succ n ih =>
      intro k h1 h2 h3
      rcases (show k = lo ∨ lo + 1 ≤ k by omega) with e | e
      · rw [e]; exact hlo
      · have := hstep (k - 1) (by omega) (by omega) (ih (k - 1) (by omega) (by omega) (by
          push_cast at h3 ⊢; omega))
        rwa [show k - 1 + 1 = k by ring] at this
  intro k h1 h2
  exact key (k - lo).toNat k h1 h2 (by omega)

/-- Closure of an integer interval under `+2`, from two starting points. -/
theorem interval_up2 {S : Finset ℤ} {lo hi : ℤ} (hlo : lo ∈ S) (hlo1 : lo + 1 ≤ hi → lo + 1 ∈ S)
    (hstep : ∀ k, lo ≤ k → k + 2 ≤ hi → k ∈ S → k + 2 ∈ S) : ∀ k, lo ≤ k → k ≤ hi → k ∈ S := by
  have key : ∀ n : ℕ, ∀ k, lo ≤ k → k ≤ hi → k - lo ≤ n → k ∈ S := by
    intro n
    induction n with
    | zero => intro k h1 _ h3; rw [show k = lo by push_cast at h3; omega]; exact hlo
    | succ n ih =>
      intro k h1 h2 h3
      rcases (show k = lo ∨ k = lo + 1 ∨ lo + 2 ≤ k by omega) with e | e | e
      · rw [e]; exact hlo
      · rw [e]; exact hlo1 (by omega)
      · have := hstep (k - 2) (by omega) (by omega) (ih (k - 2) (by omega) (by omega) (by
          push_cast at h3 ⊢; omega))
        rwa [show k - 2 + 2 = k by ring] at this
  intro k h1 h2
  exact key (k - lo).toNat k h1 h2 (by omega)

namespace OM

variable {A : Finset ℤ} {m a q t : ℤ} (h : OM A m a q t)
include h

set_option maxHeartbeats 3200000 in
/-- **Both neighbours present is impossible** (`q` even). -/
theorem both_false (hr : 4 ≤ zruns A 1) (h1A : (1 : ℤ) ∈ A) (hm1A : m - 1 ∈ A)
    (hqe : q % 2 = 0) : False := by
  have hm0 := h.mpos
  have hm := h.hm
  have ha := h.tc.ha
  have hA := h.tc.hA
  have h0A := h.tc.h0
  have hmA := h.tc.hmA
  have hq0 := h.hq0; have hqm := h.hqm
  have ht0 := h.ht0; have htm := h.htm
  set T := A + A with hT
  have memPA := fun {s : ℤ} (h0 : 0 ≤ s) (h1 : s < m) => h.memPA h0 h1
  -- `t = q/2`, `4 ≤ q ≤ m − 2`
  have h2t := h.h2t
  have htq : 2 * t = q := by
    rcases lt_or_ge (2 * t) m with hlt | hge
    · rwa [Int.emod_eq_of_lt (by omega) hlt] at h2t
    · rw [show (2 * t) % m = 2 * t - m from emod_eq_of_dvd (by omega) (by omega) ⟨1, by ring⟩]
        at h2t
      omega
  have q4 : 4 ≤ q := by
    have c0 := h.sum_ne h0A h0A
    have c2 := h.sum_ne h1A h1A
    simp only [add_zero] at c0
    norm_num at c2
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at c0 c2
    omega
  have qm2 : q ≤ m - 2 := by
    have c1 := h.sum_ne h0A hm1A
    rw [zero_add, Int.emod_eq_of_lt (by omega) (by omega)] at c1
    omega
  have hqA : q ∉ A := by
    intro hqA'; have := h.sum_ne hqA' h0A
    rw [add_zero, Int.emod_eq_of_lt hq0 hqm] at this; exact this rfl
  have hq1A : q + 1 ∉ A := by
    intro hA'
    have := h.sum_ne hA' hm1A
    rw [show q + 1 + (m - 1) = q + m * 1 by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt hq0 hqm] at this
    exact this rfl
  have htA : t ∉ A := fun hA' => h.tP ((memPA ht0 htm).2 hA')
  -- the least element `z` of `A` above `q`
  set S := A.filter (fun x => q + 1 ≤ x ∧ x ≤ m - 1) with hS
  have hSne : S.Nonempty := ⟨m - 1, mem_filter.2 ⟨hm1A, by omega, le_rfl⟩⟩
  set z := S.min' hSne with hz
  obtain ⟨hzA, hz1, hz2⟩ := mem_filter.1 (min'_mem S hSne)
  have hzmin : ∀ x ∈ A, q + 1 ≤ x → x ≤ m - 1 → z ≤ x :=
    fun x hx h1 h2 => min'_le S x (mem_filter.2 ⟨hx, h1, h2⟩)
  have hzq2 : q + 2 ≤ z := by
    rcases (show z = q + 1 ∨ q + 2 ≤ z by omega) with e1 | e1
    · exact absurd (e1 ▸ hzA) hq1A
    · exact e1
  have hz1W : ∀ w, w = z - 1 → (w ∉ resid A m ∧ w ≠ t) := by
    intro w hw
    refine ⟨fun hP => ?_, by omega⟩
    have := hzmin w ((memPA (by omega) (by omega)).1 hP) (by omega) (by omega)
    omega
  -- `m − 1` is outer: `q + 1 ∉ T`
  have hq1T : q + 1 ∉ T := by
    intro hq1T
    have hq1P : q + 1 ∉ resid A m := fun hP => hq1A ((memPA (by omega) (by omega)).1 hP)
    have hH : q + 1 + m ∉ T := fun hH => h.hdb (c := q + 1) (by omega) (by omega) hq1P ⟨hq1T, hH⟩
    have hr' := h.hole (H := q + 1 + m) (y := z) (by omega) hH hzA (by omega) (by omega)
    rw [show q - (q + 1 + m) + z = (z - 1) + m * (-1) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)] at hr'
    obtain ⟨h1, h2⟩ := hz1W (z - 1) rfl
    rcases hr' with hr' | hr'
    · exact h1 hr'
    · exact h2 hr'
  -- (o2): `y − 1 ∈ W` for `0 < y < q`
  have o2 : ∀ y ∈ A, 1 ≤ y → y ≤ q - 1 → y - 1 ∈ A ∨ y - 1 = t := by
    intro y hy h1 h2
    have hr' := h.hole (H := q + 1) (y := y) (by omega) hq1T hy (by omega) (by omega)
    rw [show q - (q + 1) + y = y - 1 by ring, Int.emod_eq_of_lt (by omega) (by omega)] at hr'
    rcases hr' with hr' | hr'
    · exact Or.inl ((memPA (by omega) (by omega)).1 hr')
    · exact Or.inr hr'
  -- the run count
  have hruns : ∀ R : Finset ℤ, (∀ x ∈ A, x - 1 ∉ A → x ∈ R) → R.card ≤ 3 → False := by
    intro R hR hRc
    have : A.filter (fun x => x - 1 ∉ A) ⊆ R := fun x hx => hR x (mem_filter.1 hx).1
      (mem_filter.1 hx).2
    have := card_le_card this
    unfold zruns at hr
    omega
  by_cases h1o : q - 1 + m ∈ T
  · -- `1` inner: the hole `q − 1`
    have hq1A' : q - 1 ∉ A := by
      intro hA'
      have := h.sum_ne hA' h1A
      rw [show q - 1 + 1 = q by ring, Int.emod_eq_of_lt hq0 hqm] at this; exact this rfl
    have hq1P : q - 1 ∉ resid A m := fun hP => hq1A' ((memPA (by omega) (by omega)).1 hP)
    have hH : q - 1 ∉ T := fun hH => h.hdb (c := q - 1) (by omega) (by omega) hq1P ⟨hH, by
      rwa [show q - 1 + m = q - 1 + m by ring]⟩
    have i1 : ∀ y ∈ A, y ≤ q - 1 → y + 1 ∈ A ∨ y + 1 = t := by
      intro y hy h2
      have hyb := hA y hy
      have hr' := h.hole (H := q - 1) (y := y) (by omega) hH hy (by omega) (by omega)
      rw [show q - (q - 1) + y = y + 1 by ring, Int.emod_eq_of_lt (by omega) (by omega)] at hr'
      rcases hr' with hr' | hr'
      · exact Or.inl ((memPA (by omega) (by omega)).1 hr')
      · exact Or.inr hr'
    -- `[0, t − 1] ⊆ A`
    have hlow : ∀ k, 0 ≤ k → k ≤ t - 1 → k ∈ A := interval_up h0A (fun k h0 h1 hk => by
      rcases i1 k hk (by omega) with e | e
      · exact e
      · omega)
    -- nothing in `(t, q)`
    have hmid : ∀ y ∈ A, t < y → y ≤ q - 1 → False := by
      intro y hy h1 h2
      set M := A.filter (fun x => t < x ∧ x ≤ q - 1) with hM
      have hMne : M.Nonempty := ⟨y, mem_filter.2 ⟨hy, h1, h2⟩⟩
      obtain ⟨hwA, hw1, hw2⟩ := mem_filter.1 (max'_mem M hMne)
      have hwmax : ∀ x ∈ M, x ≤ M.max' hMne := fun x hx => le_max' M x hx
      rcases i1 _ hwA hw2 with e | e
      · rcases (show M.max' hMne + 1 ≤ q - 1 ∨ M.max' hMne + 1 = q by omega) with e2 | e2
        · have := hwmax _ (mem_filter.2 ⟨e, by omega, e2⟩); omega
        · exact hqA (e2 ▸ e)
      · omega
    -- `2` is outer
    have h2W : (2 : ℤ) ∈ A ∨ (2 : ℤ) = t := by
      rcases (show t = 2 ∨ 3 ≤ t by omega) with e | e
      · exact Or.inr e.symm
      · exact Or.inl (hlow 2 (by omega) (by omega))
    have hq2T : q - 2 ∈ T := by
      have hA' := hlow (t - 1) (by omega) le_rfl
      have := add_mem_add hA' hA'; rwa [show t - 1 + (t - 1) = q - 2 by omega] at this
    have hq2P : q - 2 ∉ resid A m := by
      intro hP
      have hA' := (memPA (by omega) (by omega)).1 hP
      rcases (show q - 2 = t ∨ t < q - 2 by omega) with e | e
      · exact htA (e ▸ hA')
      · exact hmid _ hA' e (by omega)
    have hH2 : q - 2 + m ∉ T := fun hH => h.hdb (c := q - 2) (by omega) (by omega) hq2P ⟨hq2T, hH⟩
    have step2 : ∀ y ∈ A, q + 1 ≤ y → y ≤ m - 3 → y + 2 ∈ A := by
      intro y hy h1 h2
      have hr' := h.hole (H := q - 2 + m) (y := y) (by omega) hH2 hy (by omega) (by omega)
      rw [show q - (q - 2 + m) + y = (y + 2) + m * (-1) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)] at hr'
      rcases hr' with hr' | hr'
      · exact (memPA (by omega) (by omega)).1 hr'
      · omega
    -- `z` is outer
    have hzout : q - z + m ∉ T := by
      intro hzin
      have hcP : q - z + m ∉ resid A m := by
        have := h.tc.notD hq0 hqm h.hqD ((memPA (by omega) (by omega)).2 hzA)
        rwa [show (q - z) % m = q - z + m from emod_eq_of_dvd (by omega) (by omega) ⟨-1, by ring⟩]
          at this
      have hH : q - z + m + m ∉ T := fun hH => h.hdb (c := q - z + m) (by omega) (by omega) hcP
        ⟨hzin, hH⟩
      have hr' := h.hole (H := q - z + m + m) (y := m - 1) (by omega) hH hm1A (by omega) (by omega)
      rw [show q - (q - z + m + m) + (m - 1) = (z - 1) + m * (-1) by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at hr'
      obtain ⟨h1, h2⟩ := hz1W (z - 1) rfl
      rcases hr' with hr' | hr'
      · exact h1 hr'
      · exact h2 hr'
    have hz1A : z + 1 ≤ m - 1 → z + 1 ∈ A := by
      intro hle
      have hr' := h.hole (H := q - z + m) (y := 1) (by omega) hzout h1A (by omega) (by omega)
      rw [show q - (q - z + m) + 1 = (z + 1) + m * (-1) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)] at hr'
      rcases hr' with hr' | hr'
      · exact (memPA (by omega) (by omega)).1 hr'
      · omega
    have hhigh : ∀ k, z ≤ k → k ≤ m - 1 → k ∈ A :=
      interval_up2 hzA hz1A (fun k h1 h2 hk => step2 k hk (by omega) (by omega))
    refine hruns {0, z} (fun x hx hx1 => ?_) (by
      have := card_le_two (a := (0 : ℤ)) (b := z); omega)
    have hxb := hA x hx
    simp only [mem_insert, mem_singleton]
    rcases (show x = 0 ∨ (1 ≤ x ∧ x ≤ t - 1) ∨ x = t ∨ (t < x ∧ x ≤ q - 1) ∨ x = q ∨
        (q + 1 ≤ x ∧ x ≤ m - 1) ∨ x = m by omega) with e | e | e | e | e | e | e
    · exact Or.inl e
    · exact absurd (hlow (x - 1) (by omega) (by omega)) hx1
    · exact absurd (e ▸ hx) htA
    · exact (hmid x hx e.1 e.2).elim
    · exact absurd (e ▸ hx) hqA
    · right
      have := hzmin x hx e.1 e.2
      by_contra hne
      exact hx1 (hhigh (x - 1) (by omega) (by omega))
    · exact absurd (by rw [e]; exact hm1A) hx1
  · -- `1` outer: the hole `q − 1 + m`
    have o1 : ∀ y ∈ A, q + 1 ≤ y → y ≤ m - 2 → y + 1 ∈ A := by
      intro y hy h1 h2
      have hr' := h.hole (H := q - 1 + m) (y := y) (by omega) h1o hy (by omega) (by omega)
      rw [show q - (q - 1 + m) + y = (y + 1) + m * (-1) by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)] at hr'
      rcases hr' with hr' | hr'
      · exact (memPA (by omega) (by omega)).1 hr'
      · omega
    have hhigh : ∀ k, z ≤ k → k ≤ m - 1 → k ∈ A :=
      interval_up hzA (fun k h1 h2 hk => o1 k hk (by omega) (by omega))
    refine hruns {0, t + 1, z} (fun x hx hx1 => ?_) (card_le_three)
    have hxb := hA x hx
    simp only [mem_insert, mem_singleton]
    rcases (show x = 0 ∨ (1 ≤ x ∧ x ≤ q - 1) ∨ x = q ∨ (q + 1 ≤ x ∧ x ≤ m - 1) ∨ x = m by omega)
      with e | e | e | e | e
    · exact Or.inl e
    · rcases o2 x hx e.1 e.2 with e2 | e2
      · exact absurd e2 hx1
      · right; left; omega
    · exact absurd (e ▸ hx) hqA
    · right; right
      have := hzmin x hx e.1 e.2
      by_contra hne
      exact hx1 (hhigh (x - 1) (by omega) (by omega))
    · exact absurd (by rw [e]; exact hm1A) hx1

end OM

end BridgePlan.Finite
