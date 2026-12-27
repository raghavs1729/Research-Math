import P.Bridge.Finite.LTS1

/-!
# The two-singletons lemma: `K + K = K ∪ {α}` (SPLIT)

`sub_finish`: if `U = K ∪ {α}` is closed under addition (a subgroup), the quotient by it separates
`β` (a singleton image against two points). `ts_one`: `K + K = K ∪ {α}`: for `|K| ≥ 3` Kneser on the
quotient by the least period of `K + K` shows that `K` lies in one class, so `U = K + K` is a
subgroup; for `K = {0, x}`, `α = 2x`, either `3x = 0` (subgroup) or the count forces `β = 3x`,
`4x = 0`, and then `γ = x` is not unique.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem eq_of_modEq_bd {n a b : ℤ} (ha : 0 ≤ a ∧ a < n) (hb : 0 ≤ b ∧ b < n) (h : a ≡ b [ZMOD n]) :
    a = b := by
  have := Int.ModEq.dvd h.symm
  exact eq_of_dvd_of_bounds ha.1 ha.2 hb.1 hb.2 this

/-- A subgroup `U = K ∪ {α}` separates `β`. -/
theorem sub_finish {K : Finset ℤ} {n α β : ℤ} (hn : 0 < n) (hKb : ∀ x ∈ K, 0 ≤ x ∧ x < n)
    (h0K : (0 : ℤ) ∈ K) (hαb : 0 ≤ α ∧ α < n) (hα0 : α ≠ 0) (hβb : 0 ≤ β ∧ β < n)
    (hβU : β ∉ insert α K) (hcl : ∀ a ∈ insert α K, ∀ b ∈ insert α K, (a + b) % n ∈ insert α K) :
    ResHeight n (insert α K) (insert β K) := by
  have hUb : ∀ x ∈ insert α K, 0 ≤ x ∧ x < n := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact hαb
    · exact hKb x hx
  have h0U : (0 : ℤ) ∈ insert α K := mem_insert_of_mem h0K
  obtain ⟨P, hP0, hPn', hPn, hPcl, hmin⟩ := min_period hn hUb
    ⟨α, by omega, hαb.2, fun z hz => hcl z hz α (mem_insert_self _ _)⟩
  have hUm : ∀ x ∈ insert α K, x % P = 0 := fun x hx =>
    Int.emod_eq_zero_of_dvd (period_mult hn hUb hP0 hPcl hmin (fun z hz => hcl z hz x hx))
  have hβP : β % P ≠ 0 := fun e =>
    hβU (closed_class hn hP0 hPn hUb hPcl h0U hβb.1 hβb.2 (by rw [e]; simp))
  apply res_pull hPn
  have hU' : ∀ x ∈ resid (insert α K) P, x = 0 := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := mem_resid.1 hx; exact hUm y hy
  refine single_res hU' (fun y hy => resid_bd hP0 hy) ⟨0, mem_resid.2 ⟨0, mem_insert_of_mem h0K, by simp⟩,
    β % P, mem_resid.2 ⟨β, mem_insert_self _ _, rfl⟩, Ne.symm hβP⟩

set_option maxHeartbeats 3200000 in
/-- **Two singletons, `K + K = K ∪ {α}`.** -/
theorem ts_one (hK : KneserRes) {K : Finset ℤ} {n α β : ℤ} (hn : 0 < n)
    (hKb : ∀ x ∈ K, 0 ≤ x ∧ x < n) (h0K : (0 : ℤ) ∈ K) (hαK : α ∉ K) (hβK : β ∉ K)
    (hαb : 0 ≤ α ∧ α < n) (hβb : 0 ≤ β ∧ β < n) (hαβ : α ≠ β)
    (huq : UniqRep n (insert α K) (insert β K) α β)
    (hcard : ((resid (insert α K + insert β K) n).card : ℤ) = 2 * K.card + 1)
    (h2K : ∀ x ∈ K, ∀ y ∈ K, (x + y) % n ∈ insert α K) (hα2 : α ∈ resid (K + K) n) :
    ResHeight n (insert α K) (insert β K) := by
  have hα0 : α ≠ 0 := fun e => hαK (e ▸ h0K)
  have hβU : β ∉ insert α K := by
    simp only [mem_insert, not_or]; exact ⟨Ne.symm hαβ, hβK⟩
  have hS : resid (K + K) n = insert α K := by
    ext z; simp only [mem_resid, mem_add]
    constructor
    · rintro ⟨s, ⟨x, hx, y, hy, rfl⟩, rfl⟩; exact h2K x hx y hy
    · intro hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_resid.1 hα2 |>.elim (fun s hs => ⟨s, mem_add.1 hs.1, hs.2⟩)
      · exact ⟨z + 0, ⟨z, hz, 0, h0K, rfl⟩, by rw [add_zero, Int.emod_eq_of_lt (hKb z hz).1 (hKb z hz).2]⟩
  have hUb : ∀ x ∈ insert α K, 0 ≤ x ∧ x < n := fun x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact hαb
    · exact hKb x hx
  have hSc : (resid (K + K) n).card = K.card + 1 := by rw [hS, card_insert_of_notMem hαK]
  by_cases hk3 : 3 ≤ K.card
  · -- Kneser: `K + K` is periodic
    obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK n K K hn ⟨0, h0K⟩ ⟨0, h0K⟩ hKb hKb
    change ∀ z ∈ resid (K + K) n, (z + n / hk) % n ∈ resid (K + K) n at hkcl
    change (K.card : ℤ) + K.card ≤ (resid (K + K) n).card + hk at hkK
    rw [hSc] at hkK
    have hk2 : 2 ≤ hk := by push_cast at hkK; omega
    obtain ⟨Q, hQe⟩ := hkn
    have hQpos : 0 < Q := by
      rcases lt_trichotomy Q 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hQe; omega
      · exact h'
    have hnQ : n / hk = Q := by rw [hQe]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnQ] at hkcl
    have hSb : ∀ z ∈ resid (K + K) n, 0 ≤ z ∧ z < n := fun z hz => resid_bd hn hz
    obtain ⟨P, hP0, hPn', hPn, hPcl, hmin⟩ := min_period hn hSb ⟨Q, hQpos, by rw [hQe]; nlinarith, hkcl⟩
    obtain ⟨hpre, hcardP, haper⟩ := period_quot hn hSb hP0 hPn hPcl hmin
    rw [resid_resid _ hPn] at hpre hcardP haper
    have hpos : 0 < n / P := Int.ediv_pos_of_pos_of_dvd hn hP0.le hPn
    have h2 : 2 ≤ n / P := by
      by_contra hc; push Not at hc
      have : (n / P) * P ≤ 1 * P := mul_le_mul_of_nonneg_right (by omega) hP0.le
      have := Int.ediv_mul_cancel hPn; omega
    -- Kneser modulo `P`
    have hK' := kneser_aper hK (A := resid K P) (B := resid K P) hP0 (fun x hx => resid_bd hP0 hx)
      (fun x hx => resid_bd hP0 hx) ⟨0, mem_resid.2 ⟨0, h0K, by simp⟩⟩
      ⟨0, mem_resid.2 ⟨0, h0K, by simp⟩⟩ (by rw [resid_add]; exact haper)
    rw [resid_add] at hK'
    have hKt := card_le_hk_mul K P (n / P) n hP0 hpos (Int.mul_ediv_cancel' hPn).symm hKb
    have h0KP : (0 : ℤ) ∈ resid K P := mem_resid.2 ⟨0, h0K, by simp⟩
    have ht1 : (resid K P).card = 1 := by
      have hpos' : 1 ≤ (resid K P).card := card_pos.2 ⟨0, h0KP⟩
      push_cast [hSc] at hcardP
      by_contra hc
      have : 2 ≤ ((resid K P).card : ℤ) := by omega
      nlinarith
    have hK0 : ∀ x ∈ K, x % P = 0 := fun x hx =>
      card_le_one.1 (by omega) _ (mem_resid.2 ⟨x, hx, rfl⟩) _ h0KP
    -- `U = K + K` is the subgroup of multiples of `P`
    have hSm : ∀ z, z ∈ resid (K + K) n ↔ 0 ≤ z ∧ z < n ∧ z % P = 0 := by
      intro z
      constructor
      · intro hz
        obtain ⟨s', hs', rfl⟩ := mem_resid.1 hz
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs'
        refine ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn, ?_⟩
        rw [Int.emod_emod_of_dvd _ hPn, Int.add_emod, hK0 x hx, hK0 y hy]; simp
      · rintro ⟨h0, h1, hz⟩
        exact hpre z h0 h1 (by rw [hz]; exact mem_resid.2 ⟨0 + 0, add_mem_add h0K h0K, by simp⟩)
    apply sub_finish hn hKb h0K hαb hα0 hβb hβU
    intro a' ha' b' hb'
    rw [← hS] at ha' hb' ⊢
    obtain ⟨-, -, ha0⟩ := (hSm a').1 ha'
    obtain ⟨-, -, hb0⟩ := (hSm b').1 hb'
    refine (hSm _).2 ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn, ?_⟩
    rw [Int.emod_emod_of_dvd _ hPn, Int.add_emod, ha0, hb0]; simp
  · -- `K = {0, x}`
    have hk2 : K.card = 2 := by
      have : 2 ≤ K.card := by
        by_contra hc
        have hK1 : K = {0} := eq_singleton_iff_unique_mem.2 ⟨h0K, fun y hy =>
          card_le_one.1 (by omega) y hy 0 h0K⟩
        rw [hK1] at hα2
        obtain ⟨s', hs', e⟩ := mem_resid.1 hα2
        simp at hs'; rw [hs'] at e; simp at e; exact hα0 e.symm
      omega
    obtain ⟨x, hx0, hKx⟩ : ∃ x, x ≠ 0 ∧ K = {0, x} := by
      obtain ⟨a', b', hab', hKab⟩ := card_eq_two.1 hk2
      have h0 : (0 : ℤ) = a' ∨ (0 : ℤ) = b' := by rw [hKab] at h0K; simpa using h0K
      rcases h0 with rfl | rfl
      · exact ⟨b', Ne.symm hab', hKab⟩
      · exact ⟨a', hab', by rw [hKab, pair_comm]⟩
    have hxK : x ∈ K := by rw [hKx]; simp
    have hxb := hKb x hxK
    have hα2x : α = (2 * x) % n := by
      obtain ⟨s', hs', e⟩ := mem_resid.1 hα2
      rw [hKx] at hs'
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := mem_add.1 hs'
      simp only [mem_insert, mem_singleton] at hy1 hy2
      rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl
      · simp at e; exact absurd e.symm hα0
      · rw [zero_add, Int.emod_eq_of_lt hxb.1 hxb.2] at e; exact absurd (e ▸ hxK) hαK
      · rw [add_zero, Int.emod_eq_of_lt hxb.1 hxb.2] at e; exact absurd (e ▸ hxK) hαK
      · rw [← e]; ring_nf
    have hαx : α ≠ x := fun e => hαK (e ▸ hxK)
    by_cases h3 : (3 * x) % n = 0
    · -- `U = {0, x, 2x}` is a subgroup
      apply sub_finish hn hKb h0K hαb hα0 hβb hβU
      have hU3 : insert α K = {α, 0, x} := by rw [hKx]
      rw [hU3]
      intro a' ha' b' hb'
      simp only [mem_insert, mem_singleton] at ha' hb' ⊢
      have e2 : (x + x) % n = α := by rw [hα2x]; ring_nf
      have e3 : (x + α) % n = 0 := by rw [hα2x, Int.add_emod_emod]; rw [← h3]; ring_nf
      have e4 : (α + α) % n = x := by
        rw [hα2x, Int.emod_add_emod, Int.add_emod_emod,
          show 2 * x + 2 * x = x + 3 * x by ring, Int.add_emod, h3, add_zero,
          Int.emod_emod_of_dvd _ (dvd_refl n), Int.emod_eq_of_lt hxb.1 hxb.2]
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
      · right; right; exact e4
      · left; rw [add_zero, Int.emod_eq_of_lt hαb.1 hαb.2]
      · right; left; rw [add_comm]; exact e3
      · left; rw [zero_add, Int.emod_eq_of_lt hαb.1 hαb.2]
      · right; left; simp
      · right; right; rw [zero_add, Int.emod_eq_of_lt hxb.1 hxb.2]
      · right; left; exact e3
      · right; right; rw [add_zero, Int.emod_eq_of_lt hxb.1 hxb.2]
      · left; exact e2
    · -- the count is impossible
      exfalso
      set γ := (α + β) % n
      have hγK : ∀ z ∈ K, γ ≠ z := by
        intro z hz e
        have := huq z (mem_insert_of_mem hz) 0 (mem_insert_of_mem h0K)
          (by rw [add_zero, Int.emod_eq_of_lt (hKb z hz).1 (hKb z hz).2]; exact e.symm)
        exact hαK (this.1 ▸ hz)
      have hx3 : (α + x) % n = (3 * x) % n := by rw [hα2x, Int.emod_add_emod]; ring_nf
      have hγ3 : γ ≠ (3 * x) % n := by
        rw [← hx3]; intro e
        have := huq α (mem_insert_self _ _) x (mem_insert_of_mem hxK) e.symm
        exact hβK (this.2 ▸ hxK)
      have hγα : γ ≠ α := by
        intro e
        apply hβK
        have : (α + β) % n = (α + 0) % n := by rw [add_zero, Int.emod_eq_of_lt hαb.1 hαb.2]; exact e
        have := Int.ModEq.add_left_cancel' α this
        rw [Int.ModEq, Int.emod_eq_of_lt hβb.1 hβb.2] at this
        simp at this; rw [this]; exact h0K
      have h3x : (3 * x) % n ≠ x := by
        intro e; apply hα0
        have a1 : 3 * x ≡ x [ZMOD n] := by
          show (3 * x) % n = x % n; rw [e, Int.emod_eq_of_lt hxb.1 hxb.2]
        have := a1.sub_right x
        rw [show 3 * x - x = 2 * x by ring, sub_self] at this
        rw [hα2x]; exact this
      have h3α : (3 * x) % n ≠ α := by
        intro e; apply hx0
        have a1 : 3 * x ≡ 2 * x [ZMOD n] := by show (3 * x) % n = (2 * x) % n; rw [e, hα2x]
        have := a1.sub_right (2 * x)
        rw [show 3 * x - 2 * x = x by ring, sub_self, Int.ModEq,
          Int.emod_eq_of_lt hxb.1 hxb.2] at this
        simpa using this
      set W : Finset ℤ := {0, x, α, (3 * x) % n, γ}
      have hWc : W.card = 5 := by
        have h1 : γ ∉ ({0, x, α, (3 * x) % n} : Finset ℤ) := by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hγK 0 h0K, hγK x hxK, hγα, hγ3⟩
        have h2 : (3 * x) % n ∉ ({0, x, α} : Finset ℤ) := by
          simp only [mem_insert, mem_singleton, not_or]; exact ⟨h3, h3x, h3α⟩
        have h3' : α ∉ ({0, x} : Finset ℤ) := by
          simp only [mem_insert, mem_singleton, not_or]; exact ⟨hα0, hαx⟩
        have e : W = insert 0 (insert x (insert α (insert ((3 * x) % n) {γ}))) := rfl
        rw [e, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
          card_pair (Ne.symm hγ3)]
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm h3α, hγα.symm⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hαx.symm, Ne.symm h3x, (hγK x hxK).symm⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hx0.symm, hα0.symm, Ne.symm h3, (hγK 0 h0K).symm⟩
      have hWS : W ⊆ resid (insert α K + insert β K) n := by
        intro z hz
        simp only [W, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact mem_resid.2 ⟨0 + 0, add_mem_add (mem_insert_of_mem h0K) (mem_insert_of_mem h0K), by simp⟩
        · exact mem_resid.2 ⟨z + 0, add_mem_add (mem_insert_of_mem hxK) (mem_insert_of_mem h0K),
            by rw [add_zero, Int.emod_eq_of_lt hxb.1 hxb.2]⟩
        · exact mem_resid.2 ⟨z + 0, add_mem_add (mem_insert_self _ _) (mem_insert_of_mem h0K),
            by rw [add_zero, Int.emod_eq_of_lt hαb.1 hαb.2]⟩
        · exact mem_resid.2 ⟨α + x, add_mem_add (mem_insert_self _ _) (mem_insert_of_mem hxK), hx3⟩
        · exact mem_resid.2 ⟨α + β, add_mem_add (mem_insert_self _ _) (mem_insert_self _ _), rfl⟩
      have hWeq : W = resid (insert α K + insert β K) n := eq_of_subset_of_card_le hWS (by
        rw [hk2] at hcard; push_cast at hcard; omega)
      have hβW : β ∈ W := by
        rw [hWeq]
        exact mem_resid.2 ⟨0 + β, add_mem_add (mem_insert_of_mem h0K) (mem_insert_self _ _),
          by rw [zero_add, Int.emod_eq_of_lt hβb.1 hβb.2]⟩
      have hβ3 : β = (3 * x) % n := by
        simp only [W, mem_insert, mem_singleton] at hβW
        rcases hβW with e | e | e | e | e
        · exact absurd (e ▸ h0K) hβK
        · exact absurd (e ▸ hxK) hβK
        · exact absurd e.symm hαβ
        · exact e
        · exfalso
          apply hα0
          have : (α + β) % n = (0 + β) % n := by rw [zero_add, Int.emod_eq_of_lt hβb.1 hβb.2]; exact e.symm
          have := Int.ModEq.add_right_cancel' β this
          rw [Int.ModEq, Int.emod_eq_of_lt hαb.1 hαb.2] at this; simpa using this
      have hxβW : (x + β) % n ∈ W := by
        rw [hWeq]; exact mem_resid.2 ⟨x + β, add_mem_add (mem_insert_of_mem hxK) (mem_insert_self _ _), rfl⟩
      have hx4 : (x + β) % n = (4 * x) % n := by rw [hβ3, Int.add_emod_emod]; ring_nf
      have h4 : (4 * x) % n = 0 := by
        rw [← hx4]
        simp only [W, mem_insert, mem_singleton] at hxβW
        rcases hxβW with e | e | e | e | e
        · exact e
        · exfalso; apply h3
          have a1 : 4 * x ≡ x [ZMOD n] := by
            show (4 * x) % n = x % n; rw [← hx4, e, Int.emod_eq_of_lt hxb.1 hxb.2]
          have := a1.sub_right x
          rw [show 4 * x - x = 3 * x by ring, sub_self] at this; exact this
        · exfalso; apply hα0
          have a1 : 4 * x ≡ 2 * x [ZMOD n] := by show (4 * x) % n = (2 * x) % n; rw [← hx4, e, hα2x]
          have := a1.sub_right (2 * x)
          rw [show 4 * x - 2 * x = 2 * x by ring, sub_self] at this; rw [hα2x]; exact this
        · exfalso; apply hx0
          have a1 : 4 * x ≡ 3 * x [ZMOD n] := by show (4 * x) % n = (3 * x) % n; rw [← hx4, e]
          have := a1.sub_right (3 * x)
          rw [show 4 * x - 3 * x = x by ring, sub_self, Int.ModEq, Int.emod_eq_of_lt hxb.1 hxb.2] at this
          simpa using this
        · exfalso
          have := huq x (mem_insert_of_mem hxK) β (mem_insert_self _ _) e
          exact hαx this.1.symm
      -- then `γ = x`
      apply hγK x hxK
      show (α + β) % n = x
      rw [hα2x, hβ3, Int.emod_add_emod, Int.add_emod_emod, show 2 * x + 3 * x = x + 4 * x by ring,
        Int.add_emod, h4, add_zero, Int.emod_emod_of_dvd _ (dvd_refl n), Int.emod_eq_of_lt hxb.1 hxb.2]

end BridgePlan.Finite
