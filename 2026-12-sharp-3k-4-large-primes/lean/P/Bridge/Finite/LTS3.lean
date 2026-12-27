import P.Bridge.Finite.LTS1

/-!
# The two-singletons lemma: `K + K = K ∪ {α, β}` (SPLIT)

The sums other than `γ` are `3K`, of size `2|K|`. Kneser makes `3K` periodic; with `P` its least
period and `t` the number of classes of `K`, Kneser twice in `ℤ/P` gives `2|K| ≥ (3t − 2)·n/P`, so
`t ≤ 2`. `t = 1` puts `γ` in `3K`; for `t = 2`, `K` is two full classes `0, x`, the class `2x` is
`{α, β}`, `4x ∉ {0, x, 2x, 3x}`, and positions on `{0, x, 2x}` give a height modulo `P`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

theorem four_le {a b c d : ℤ} : ({a, b, c, d} : Finset ℤ).card ≤ 4 := by
  have e1 := card_insert_le a ({b, c, d} : Finset ℤ)
  have e2 := card_insert_le b ({c, d} : Finset ℤ)
  have e3 := card_insert_le c ({d} : Finset ℤ)
  rw [card_singleton] at e3; omega

theorem four_distinct {a b c d : ℤ} (h : ({a, b, c, d} : Finset ℤ).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have three : ∀ x y z : ℤ, ({x, y, z} : Finset ℤ).card ≤ 3 := by
    intro x y z
    have e1 := card_insert_le x ({y, z} : Finset ℤ)
    have e2 := card_insert_le y ({z} : Finset ℤ)
    rw [card_singleton] at e2; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (mem_insert_self _ _)] at h; have := three a c d; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := three b a d; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := three b c a; omega
  · rw [show ({a, b, b, d} : Finset ℤ) = {a, b, d} by ext; simp] at h; have := three a b d; omega
  · rw [show ({a, b, c, b} : Finset ℤ) = {a, b, c} by ext; simp; tauto] at h; have := three a b c; omega
  · rw [show ({a, b, c, c} : Finset ℤ) = {a, b, c} by ext; simp] at h; have := three a b c; omega

set_option maxHeartbeats 6400000 in
theorem ts_two (hK : KneserRes) {K : Finset ℤ} {n α β : ℤ} (hn : 0 < n)
    (hKb : ∀ x ∈ K, 0 ≤ x ∧ x < n) (h0K : (0 : ℤ) ∈ K) (hαK : α ∉ K) (hβK : β ∉ K)
    (hαb : 0 ≤ α ∧ α < n) (hβb : 0 ≤ β ∧ β < n) (hαβ : α ≠ β)
    (huq : UniqRep n (insert α K) (insert β K) α β)
    (hcard : ((resid (insert α K + insert β K) n).card : ℤ) = 2 * K.card + 1)
    (h2K : ∀ x ∈ K, ∀ y ∈ K, (x + y) % n ∈ insert α (insert β K))
    (hα2 : α ∈ resid (K + K) n) (hβ2 : β ∈ resid (K + K) n) :
    ResHeight n (insert α K) (insert β K) := by
  set S2 := resid (K + K) n
  have hS2 : S2 = insert α (insert β K) := by
    ext z; simp only [S2, mem_resid, mem_add]
    constructor
    · rintro ⟨s, ⟨x, hx, y, hy, rfl⟩, rfl⟩; exact h2K x hx y hy
    · intro hz
      simp only [mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact (mem_resid.1 hα2).elim (fun s hs => ⟨s, mem_add.1 hs.1, hs.2⟩)
      · exact (mem_resid.1 hβ2).elim (fun s hs => ⟨s, mem_add.1 hs.1, hs.2⟩)
      · exact ⟨z + 0, ⟨z, hz, 0, h0K, rfl⟩, by rw [add_zero, Int.emod_eq_of_lt (hKb z hz).1 (hKb z hz).2]⟩
  have hS2b : ∀ z ∈ S2, 0 ≤ z ∧ z < n := fun z hz => resid_bd hn hz
  set S3 := resid (S2 + K) n
  set γ := (α + β) % n
  -- `U + V = 3K ∪ {γ}`
  have hUV : resid (insert α K + insert β K) n = insert γ S3 := by
    ext z; rw [mem_insert]; simp only [S3, mem_resid, mem_add]
    constructor
    · rintro ⟨s, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
      · left; rfl
      · right; exact ⟨x + y, ⟨x, by rw [hS2]; exact mem_insert_self _ _, y, hy, rfl⟩, rfl⟩
      · right; exact ⟨y + x, ⟨y, by rw [hS2]; exact mem_insert_of_mem (mem_insert_self _ _), x, hx, rfl⟩,
          by rw [add_comm]⟩
      · right; exact ⟨(x + y) % n + 0, ⟨(x + y) % n, mem_resid.2 ⟨x + y, add_mem_add hx hy, rfl⟩, 0, h0K, rfl⟩,
          by simp⟩
    · rintro (rfl | ⟨s, ⟨x, hx, y, hy, rfl⟩, rfl⟩)
      · exact ⟨α + β, ⟨α, mem_insert_self _ _, β, mem_insert_self _ _, rfl⟩, rfl⟩
      · rw [hS2] at hx
        rcases mem_insert.1 hx with rfl | hx
        · exact ⟨x + y, ⟨x, mem_insert_self _ _, y, mem_insert_of_mem hy, rfl⟩, rfl⟩
        · rcases mem_insert.1 hx with rfl | hx
          · exact ⟨y + x, ⟨y, mem_insert_of_mem hy, x, mem_insert_self _ _, rfl⟩, by rw [add_comm]⟩
          · exact ⟨x + y, ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy, rfl⟩, rfl⟩
  have hγS3 : γ ∉ S3 := by
    intro h'
    obtain ⟨s, hs, e⟩ := mem_resid.1 h'
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
    rw [hS2] at hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hβK ((huq x (mem_insert_self _ _) y (mem_insert_of_mem hy) e).2 ▸ hy)
    · rcases mem_insert.1 hx with rfl | hx
      · have := huq y (mem_insert_of_mem hy) x (mem_insert_self _ _) (by rw [add_comm]; exact e)
        exact hαK (this.1 ▸ hy)
      · have := huq x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) e
        exact hαK (this.1 ▸ hx)
  have hS3c : (S3.card : ℤ) = 2 * K.card := by
    rw [hUV, card_insert_of_notMem hγS3] at hcard; push_cast at hcard; omega
  have hS2c : (S2.card : ℤ) = K.card + 2 := by
    rw [hS2, card_insert_of_notMem (by simp only [mem_insert, not_or]; exact ⟨hαβ, hαK⟩),
      card_insert_of_notMem hβK]; push_cast; ring
  -- Kneser: `3K` is periodic
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK n S2 K hn ⟨0, by rw [hS2]; simp [h0K]⟩ ⟨0, h0K⟩ hS2b hKb
  change ∀ z ∈ S3, (z + n / hk) % n ∈ S3 at hkcl
  change (S2.card : ℤ) + K.card ≤ S3.card + hk at hkK
  have hk2 : 2 ≤ hk := by omega
  obtain ⟨Q, hQe⟩ := hkn
  have hQpos : 0 < Q := by
    rcases lt_trichotomy Q 0 with h' | h' | h'
    · nlinarith
    · rw [h', mul_zero] at hQe; omega
    · exact h'
  have hnQ : n / hk = Q := by rw [hQe]; exact Int.mul_ediv_cancel_left _ (by omega)
  rw [hnQ] at hkcl
  have hS3b : ∀ z ∈ S3, 0 ≤ z ∧ z < n := fun z hz => resid_bd hn hz
  obtain ⟨P, hP0, hPn', hPn, hPcl, hmin⟩ := min_period hn hS3b ⟨Q, hQpos, by rw [hQe]; nlinarith, hkcl⟩
  obtain ⟨hpre, hcardP, haper⟩ := period_quot hn hS3b hP0 hPn hPcl hmin
  have hpos : 0 < n / P := Int.ediv_pos_of_pos_of_dvd hn hP0.le hPn
  have h2 : 2 ≤ n / P := by
    by_contra hc; push Not at hc
    have : (n / P) * P ≤ 1 * P := mul_le_mul_of_nonneg_right (by omega) hP0.le
    have := Int.ediv_mul_cancel hPn; omega
  have hmodP : ∀ t, t % n % P = t % P := fun t => Int.emod_emod_of_dvd t hPn
  -- Kneser twice modulo `P`
  have hS3P : resid S3 P = resid (resid S2 P + resid K P) P := by
    simp only [S3]; rw [resid_resid _ hPn, resid_add]
  have hS2P : resid S2 P = resid (resid K P + resid K P) P := by
    simp only [S2]; rw [resid_resid _ hPn, resid_add]
  have h0KP : (0 : ℤ) ∈ resid K P := mem_resid.2 ⟨0, h0K, by simp⟩
  have hKPb : ∀ x ∈ resid K P, 0 ≤ x ∧ x < P := fun x hx => resid_bd hP0 hx
  have hS2Pb : ∀ x ∈ resid S2 P, 0 ≤ x ∧ x < P := fun x hx => resid_bd hP0 hx
  have h0S2P : (0 : ℤ) ∈ resid S2 P := mem_resid.2 ⟨0, by rw [hS2]; simp [h0K], by simp⟩
  have hk1 := kneser_aper hK hP0 hS2Pb hKPb ⟨0, h0S2P⟩ ⟨0, h0KP⟩ (by rw [← hS3P]; exact haper)
  rw [← hS3P] at hk1
  have hk2' := kneser_aper hK hP0 hKPb hKPb ⟨0, h0KP⟩ ⟨0, h0KP⟩ (by
    intro g hg0 hgP
    by_contra hno; push Not at hno
    obtain ⟨c, hc, hc'⟩ := haper g hg0 hgP
    apply hc'
    rw [hS3P] at hc ⊢
    obtain ⟨w, hw, rfl⟩ := mem_resid.1 hc
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hw
    rw [hS2P] at hu
    have := hno u hu
    refine mem_resid.2 ⟨(u + g) % P + v, add_mem_add (by rw [hS2P]; exact this) hv, ?_⟩
    rw [Int.emod_add_emod, Int.emod_add_emod]; ring_nf)
  rw [← hS2P] at hk2'
  have hKt := card_le_hk_mul K P (n / P) n hP0 hpos (Int.mul_ediv_cancel' hPn).symm hKb
  have ht2 : (resid K P).card ≤ 2 := by
    by_contra hc; push Not at hc
    have h3 : 3 ≤ ((resid K P).card : ℤ) := by exact_mod_cast hc
    have : (n / P) * (3 * ((resid K P).card : ℤ) - 2) ≤ (n / P) * (resid S3 P).card :=
      mul_le_mul_of_nonneg_left (by omega) hpos.le
    nlinarith
  have hαS2 : α ∈ S2 := by rw [hS2]; exact mem_insert_self _ _
  have hβS2 : β ∈ S2 := by rw [hS2]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hS2cls : ∀ z ∈ S2, ∃ x ∈ K, ∃ y ∈ K, z % P = (x % P + y % P) % P := by
    intro z hz
    obtain ⟨s', hs', rfl⟩ := mem_resid.1 hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs'
    exact ⟨x, hx, y, hy, by rw [hmodP, Int.add_emod]⟩
  have h0S3 : (0 : ℤ) ∈ S3 := mem_resid.2 ⟨0 + 0, add_mem_add (by rw [hS2]; simp [h0K]) h0K, by simp⟩
  have hγP : ∀ c, γ % P = c → c ∉ resid S3 P := by
    intro c hc hcS
    exact hγS3 (hpre γ (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn) (by rw [hc]; exact hcS))
  by_cases ht1 : (resid K P).card ≤ 1
  · -- `t = 1`: `γ ∈ 3K`
    exfalso
    have hK0 : ∀ x ∈ K, x % P = 0 := fun x hx =>
      card_le_one.1 ht1 _ (mem_resid.2 ⟨x, hx, rfl⟩) _ h0KP
    have hz0 : ∀ z ∈ S2, z % P = 0 := by
      intro z hz
      obtain ⟨x, hx, y, hy, e⟩ := hS2cls z hz
      rw [e, hK0 x hx, hK0 y hy]; simp
    apply hγP 0 (by rw [hmodP, Int.add_emod, hz0 α hαS2, hz0 β hβS2]; simp)
    exact mem_resid.2 ⟨0, h0S3, by simp⟩
  -- `t = 2`
  have ht : (resid K P).card = 2 := by omega
  obtain ⟨x', hx'K, hx'0⟩ : ∃ x' ∈ resid K P, x' ≠ 0 := by
    by_contra hno; push Not at hno
    have := card_le_card (show resid K P ⊆ {0} from fun y hy => mem_singleton.2 (hno y hy))
    rw [card_singleton] at this; omega
  obtain ⟨x0, hx0K, hx0P⟩ := mem_resid.1 hx'K
  have hKP : resid K P = {0, x'} := by
    symm; apply eq_of_subset_of_card_le
    · intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact h0KP
      · exact hx'K
    · rw [ht, card_pair (Ne.symm hx'0)]
  have hKcls : ∀ y ∈ K, y % P = 0 ∨ y % P = x' := by
    intro y hy
    have : y % P ∈ resid K P := mem_resid.2 ⟨y, hy, rfl⟩
    rw [hKP] at this; simpa using this
  have hx'b := resid_bd hP0 hx'K
  -- sizes: `|K| = 2h'`, `|3K mod P| = 4`
  have hS2P3 : 3 ≤ ((resid S2 P).card : ℤ) := by push_cast [ht] at hk2'; omega
  have hS3P4 : 4 ≤ ((resid S3 P).card : ℤ) := by push_cast [ht] at hk1; omega
  have hkeq : (K.card : ℤ) = 2 * (n / P) := by
    push_cast [ht] at hKt
    have : (n / P) * 4 ≤ (n / P) * (resid S3 P).card := mul_le_mul_of_nonneg_left hS3P4 hpos.le
    have hc3 := hcardP
    rw [hS3c] at hc3
    nlinarith
  -- `K` is the union of the classes `0` and `x'`
  have hKfull : ∀ r, 0 ≤ r → r < n → (r % P = 0 ∨ r % P = x') → r ∈ K := by
    intro r h0 h1 hr
    by_contra hrK
    have hsub : K ⊆ ((Ico 0 n).filter (fun r' => r' % P = 0) ∪
        (Ico 0 n).filter (fun r' => r' % P = x')).erase r := by
      intro y hy
      refine mem_erase.2 ⟨fun e => hrK (e ▸ hy), ?_⟩
      rcases hKcls y hy with e | e
      · exact mem_union.2 (Or.inl (mem_filter.2 ⟨mem_Ico.2 (hKb y hy), e⟩))
      · exact mem_union.2 (Or.inr (mem_filter.2 ⟨mem_Ico.2 (hKb y hy), e⟩))
    have hc := card_le_card hsub
    have hdisj : Disjoint ((Ico 0 n).filter (fun r' => r' % P = 0))
        ((Ico 0 n).filter (fun r' => r' % P = x')) := by
      rw [disjoint_left]; intro z hz hz'
      exact hx'0 ((mem_filter.1 hz).2.symm.trans (mem_filter.1 hz').2).symm
    have hmem : r ∈ (Ico 0 n).filter (fun r' => r' % P = 0) ∪ (Ico 0 n).filter (fun r' => r' % P = x') := by
      rcases hr with e | e
      · exact mem_union.2 (Or.inl (mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, e⟩))
      · exact mem_union.2 (Or.inr (mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, e⟩))
    rw [card_erase_of_mem hmem, card_union_of_disjoint hdisj] at hc
    have c1 := card_class (l := n) hP0 hpos (Int.mul_ediv_cancel' hPn).symm le_rfl hP0
    have c2 := card_class (l := n) hP0 hpos (Int.mul_ediv_cancel' hPn).symm hx'b.1 hx'b.2
    have : 1 ≤ ((Ico 0 n).filter (fun r' => r' % P = 0)).card +
        ((Ico 0 n).filter (fun r' => r' % P = x')).card := by
      have := card_pos.2 ⟨r, hmem⟩
      rw [card_union_of_disjoint hdisj] at this; omega
    push_cast [Nat.cast_sub this] at hc
    omega
  -- the classes of `α`, `β`
  set c2 := (2 * x') % P
  set c3 := (3 * x') % P
  set c4 := (4 * x') % P
  have hcl2 : ∀ z ∈ S2, z ∉ K → z % P = c2 := by
    intro z hz hzK
    obtain ⟨x, hx, y, hy, e⟩ := hS2cls z hz
    have hzb := hS2b z hz
    rcases hKcls x hx with h1 | h1 <;> rcases hKcls y hy with h2 | h2
    · exact absurd (hKfull z hzb.1 hzb.2 (Or.inl (by rw [e, h1, h2]; simp))) hzK
    · exact absurd (hKfull z hzb.1 hzb.2 (Or.inr (by rw [e, h1, h2, zero_add,
        Int.emod_eq_of_lt hx'b.1 hx'b.2]))) hzK
    · exact absurd (hKfull z hzb.1 hzb.2 (Or.inr (by rw [e, h1, h2, add_zero,
        Int.emod_eq_of_lt hx'b.1 hx'b.2]))) hzK
    · rw [e, h1, h2]; simp only [c2]; ring_nf
  have hαP : α % P = c2 := hcl2 α hαS2 hαK
  have hβP : β % P = c2 := hcl2 β hβS2 hβK
  -- the classes of `3K`
  have hS3sub : resid S3 P ⊆ {0, x', c2, c3} := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := mem_resid.1 hc
    obtain ⟨s', hs', rfl⟩ := mem_resid.1 hw
    obtain ⟨z, hz, y, hy, rfl⟩ := mem_add.1 hs'
    rw [hmodP, Int.add_emod]
    simp only [mem_insert, mem_singleton]
    have hzc : z % P = 0 ∨ z % P = x' ∨ z % P = c2 := by
      by_cases hzK : z ∈ K
      · rcases hKcls z hzK with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (hcl2 z hz hzK))
    rcases hzc with h1 | h1 | h1 <;> rcases hKcls y hy with h2 | h2 <;> rw [h1, h2]
    · simp
    · right; left; rw [zero_add, Int.emod_eq_of_lt hx'b.1 hx'b.2]
    · right; left; rw [add_zero, Int.emod_eq_of_lt hx'b.1 hx'b.2]
    · right; right; left; simp only [c2]; ring_nf
    · right; right; left; simp only [c2, add_zero, Int.emod_emod_of_dvd _ (dvd_refl P)]
    · right; right; right; simp only [c2, c3, Int.emod_add_emod]; ring_nf
  have hc4 : ({0, x', c2, c3} : Finset ℤ).card ≤ 4 := four_le
  have hS3eq : resid S3 P = {0, x', c2, c3} := eq_of_subset_of_card_le hS3sub (by omega)
  have hdist : ({0, x', c2, c3} : Finset ℤ).card = 4 := by
    have := hS3P4; rw [hS3eq] at this; omega
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := four_distinct hdist
  have hγc : γ % P = c4 := by
    rw [hmodP, Int.add_emod, hαP, hβP]; simp only [c2, c4, Int.emod_add_emod, Int.add_emod_emod]
    ring_nf
  have hc4n : c4 ∉ ({0, x', c2, c3} : Finset ℤ) := by rw [← hS3eq]; exact hγP c4 hγc
  simp only [mem_insert, mem_singleton, not_or] at hc4n
  obtain ⟨h40, h41, h42, h43⟩ := hc4n
  -- the images of `U`, `V`
  have hx0 : x0 % P = x' := hx0P
  have himg : ∀ (δ : ℤ), δ % P = c2 → resid (insert δ K) P = {0, x', c2} := by
    intro δ hδ
    ext c; simp only [mem_resid, mem_insert, mem_singleton]
    constructor
    · rintro ⟨w, hw | hw, rfl⟩
      · right; right; rw [hw, hδ]
      · rcases hKcls w hw with e | e
        · left; exact e
        · right; left; exact e
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inr h0K, by simp⟩
      · exact ⟨x0, Or.inr hx0K, hx0⟩
      · exact ⟨δ, Or.inl rfl, hδ⟩
  have hX3 : ({0, x', c2} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨d01, d02⟩),
      card_pair d12]
  apply res_pull hPn
  rw [himg α hαP, himg β hβP]
  -- positions along `x'` modulo `P`
  set g0 : ℤ := (Int.gcd x' P : ℤ) with hg0def
  have hg0x : g0 ∣ x' := Int.gcd_dvd_left x' P
  have hg0P : g0 ∣ P := Int.gcd_dvd_right x' P
  have hg0 : 0 < g0 := by
    have : Int.gcd x' P ≠ 0 := by intro h'; rw [Int.gcd_eq_zero_iff] at h'; omega
    omega
  set L := P / g0
  have hL : P = g0 * L := (Int.mul_ediv_cancel' hg0P).symm
  have hLpos : 0 < L := Int.ediv_pos_of_pos_of_dvd hP0 hg0.le hg0P
  have hcop : Int.gcd (x' / g0) L = 1 := Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right (by omega)
  have hd1 : (x' / g0 * Int.gcdA (x' / g0) L) % L = 1 % L := inv_mod hcop
  have hXb : ∀ z ∈ ({0, x', c2} : Finset ℤ), 0 ≤ z ∧ z < P := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · omega
    · exact hx'b
    · exact ⟨Int.emod_nonneg _ hP0.ne', Int.emod_lt_of_pos _ hP0⟩
  have hc2g : c2 % g0 = 0 := by
    simp only [c2]; rw [Int.emod_emod_of_dvd _ hg0P]
    exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hg0x 2)
  have hXc : ∀ z ∈ ({0, x', c2} : Finset ℤ), z % g0 = c2 % g0 := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rw [hc2g]
    rcases hz with rfl | rfl | rfl
    · simp
    · exact Int.emod_eq_zero_of_dvd hg0x
    · exact hc2g
  have hends : ∀ e ∈ cends ({0, x', c2} : Finset ℤ) P x', e = c2 := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.1 he
    simp only [mem_insert, mem_singleton] at he1
    rcases he1 with rfl | rfl | rfl
    · exfalso; apply he2; rw [zero_add, Int.emod_eq_of_lt hx'b.1 hx'b.2]; simp
    · exfalso; apply he2; simp only [mem_insert, mem_singleton]; right; right
      simp only [c2]; ring_nf
    · rfl
  have hL5 : 5 ≤ L := by
    by_contra hc
    have hLx : (L * x') % P = 0 := by
      obtain ⟨q, hq⟩ := hg0x
      rw [Int.emod_eq_zero_of_dvd]
      exact ⟨q, by rw [hL, hq]; ring⟩
    interval_cases L
    · rw [one_mul, Int.emod_eq_of_lt hx'b.1 hx'b.2] at hLx; exact d01 hLx.symm
    · exact d02 hLx.symm
    · exact d03 hLx.symm
    · exact h40 hLx
  exact pos_res_g hg0 hL hd1 hXc hXc
    (fun z hz => ap_index_g hP0 hXb hg0 hg0x hL hd1 hXc hends hz)
    (fun z hz => ap_index_g hP0 hXb hg0 hg0x hL hd1 hXc hends hz)
    (by rw [hX3]; push_cast; omega) (by rw [hX3]; norm_num) hXb

end BridgePlan.Finite
