import P.Bridge.Finite.UqPer2

/-!
# UNEQUAL: Lemma `lem:uneqbig`, the quasi-periodic case of an extended pair

`P' = P ∪ e_A`, `Q' = Q ∪ e_Q` with at most one new point on each side (cases (b) and (c) of the proof),
critical with an aperiodic `D`, and a quasi-period of order `h = m/k` for `(P', Q')` from Kemperman's
theorem. `quasi_ext`: the classes of the new points meet `P`, `Q` (else `P` or `Q` would be periodic, and
`D` with it), so the images are those of `P`, `Q`; if `h ≥ e + 2` (`e` new points) the quotient-lemma step
applies, and if `e ≤ 1`, `h = 2` the second Kemperman step applies (at most two missing points over the
aligned classes).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

theorem resid_union (X Y : Finset ℤ) (n : ℤ) : resid (X ∪ Y) n = resid X n ∪ resid Y n := by
  unfold resid; exact image_union _ _

namespace UD

variable {m l a b : ℤ} {A B : Finset ℤ} (h : UD m l a b A B)
include h

/-- The class of a new point meets the old set (else the old set is periodic). -/
theorem meet_gen {X Y e : Finset ℤ} {k x0 z : ℤ} (hm : 0 < m) (hk0 : 0 < k) (hkm' : k < m) (hkm : k ∣ m)
    (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < m) (he : e.card ≤ 1) (hz : z ∈ e) (hzb : 0 ≤ z ∧ z < m)
    (hap : Aper m (resid (X + Y) m))
    (fP : ∀ x ∈ X ∪ e, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k → x' ∈ X ∪ e) :
    z % k ∈ resid X k := by
  by_contra hzX
  have hne_k : ∀ r, 0 ≤ r → r < m → r % k ≠ z % k → r ∉ e := fun r _ _ hr hre => by
    rw [card_le_one.1 he r hre z hz] at hr; exact hr rfl
  have hzk : z % k = x0 % k := by
    by_contra hne
    have hr0 : 0 ≤ (z + k) % m := Int.emod_nonneg _ hm.ne'
    have hr1 : (z + k) % m < m := Int.emod_lt_of_pos _ hm
    have hrk : (z + k) % m % k = z % k := by
      rw [Int.emod_emod_of_dvd _ hkm, Int.add_emod_right]
    have hrz : (z + k) % m ≠ z := by
      intro e'
      have : (z + k) % m = (z + 0) % m := by rw [e', add_zero, Int.emod_eq_of_lt hzb.1 hzb.2]
      have e2 : k ≡ 0 [ZMOD m] := Int.ModEq.add_left_cancel' z this
      unfold Int.ModEq at e2
      rw [Int.emod_eq_of_lt hk0.le hkm', Int.zero_emod] at e2; omega
    have := fP z (mem_union_right _ hz) hne _ hr0 hr1 hrk
    rcases mem_union.1 this with hX | hE
    · exact hzX (by rw [← hrk]; exact mem_resid.2 ⟨_, hX, rfl⟩)
    · exact hrz (card_le_one.1 he _ hE z hz)
  have hst : ∀ x ∈ resid X m, (x + k) % m ∈ resid X m := by
    intro x hx
    rw [resid_self hXb] at hx ⊢
    have hxk : x % k ≠ z % k := fun e' => hzX (by rw [← e']; exact mem_resid.2 ⟨x, hx, rfl⟩)
    have hr0 : 0 ≤ (x + k) % m := Int.emod_nonneg _ hm.ne'
    have hr1 : (x + k) % m < m := Int.emod_lt_of_pos _ hm
    have hrk : (x + k) % m % k = x % k := by rw [Int.emod_emod_of_dvd _ hkm, Int.add_emod_right]
    have := fP x (mem_union_left _ hx) (by rw [← hzk]; exact hxk) _ hr0 hr1 hrk
    rcases mem_union.1 this with hX | hE
    · exact hX
    · exact absurd hE (hne_k _ hr0 hr1 (by rw [hrk]; exact hxk))
  obtain ⟨c, hc, hc'⟩ := hap k hk0 hkm'
  exact hc' (per_of_stable hm hst c hc)

set_option maxHeartbeats 800000 in
/-- **The quasi-periodic case of an extended pair.** -/
theorem quasi_ext (hKem : KempermanHyp) (hQL : QuotLemmaHyp) (eA eQ : Finset ℤ)
    (heA : eA.card ≤ 1) (heQ : eQ.card ≤ 1)
    (hdA : ∀ z ∈ eA, 0 ≤ z ∧ z < m) (hdQ : ∀ z ∈ eQ, 0 ≤ z ∧ z < m)
    (hap : Aper m (resid (A + B) m)) (hb0 : betaR (A + B) m A = 0)
    (hS'le : ((resid ((A ∪ eA) + (resid B m ∪ eQ)) m).card : ℤ) + 2 ≤ m)
    {k x0 y0 : ℤ} (hk2 : 2 ≤ k) (hkm' : k < m) (hkm : k ∣ m) (hx0 : x0 ∈ A ∪ eA)
    (hy0 : y0 ∈ resid B m ∪ eQ)
    (fP : ∀ x ∈ A ∪ eA, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k → x' ∈ A ∪ eA)
    (fQ : ∀ y ∈ resid B m ∪ eQ, y % k ≠ y0 % k → ∀ y', 0 ≤ y' → y' < m → y' % k = y % k →
      y' ∈ resid B m ∪ eQ)
    (hcr : ((resid (resid (A ∪ eA) k + resid (resid B m ∪ eQ) k) k).card : ℤ) + 1 =
      (resid (A ∪ eA) k).card + (resid (resid B m ∪ eQ) k).card)
    (huq : ∀ x ∈ A ∪ eA, ∀ y ∈ resid B m ∪ eQ, (x + y) % k = (x0 + y0) % k →
      x % k = x0 % k ∧ y % k = y0 % k) :
    (resid (A ∪ eA) k = resid A k ∧ resid (resid B m ∪ eQ) k = resid B k) ∧
      ((eA.card : ℤ) + eQ.card + 2 ≤ m / k → False) ∧
      ((eA.card : ℤ) + eQ.card ≤ 1 → m / k = 2 → False) := by
  classical
  have hm := h.mpos
  have hk0 : 0 < k := by omega
  have hP'b : ∀ x ∈ A ∪ eA, 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact h.Ab x hx
    · exact hdA x hx
  have hQ'b : ∀ x ∈ resid B m ∪ eQ, 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact h.Qb x hx
    · exact hdQ x hx
  have hapQ : Aper m (resid (resid B m + A) m) := by
    rw [add_comm, h.resid_AQ]; exact hap
  have hapA : Aper m (resid (A + resid B m) m) := by rw [h.resid_AQ]; exact hap
  -- the images
  have mA : ∀ z ∈ eA, z % k ∈ resid A k := fun z hz =>
    h.meet_gen hm hk0 hkm' hkm h.Ab heA hz (hdA z hz) hapA fP
  have mQ : ∀ z ∈ eQ, z % k ∈ resid (resid B m) k := fun z hz =>
    h.meet_gen hm hk0 hkm' hkm h.Qb heQ hz (hdQ z hz) hapQ fQ
  have hrQ := h.resid_Q hkm
  have iA : resid (A ∪ eA) k = resid A k := by
    rw [resid_union]; apply union_eq_left.2
    intro w hw; obtain ⟨z, hz, rfl⟩ := mem_resid.1 hw; exact mA z hz
  have iQ : resid (resid B m ∪ eQ) k = resid B k := by
    rw [resid_union, union_eq_left.2, hrQ]
    intro w hw; obtain ⟨z, hz, rfl⟩ := mem_resid.1 hw; exact mQ z hz
  refine ⟨⟨iA, iQ⟩, ?_, ?_⟩ <;> rw [iA, iQ] at hcr
  all_goals
    have hα : x0 % k ∈ resid A k := by rw [← iA]; exact mem_resid.2 ⟨x0, hx0, rfl⟩
    have hβ : y0 % k ∈ resid B k := by rw [← iQ]; exact mem_resid.2 ⟨y0, hy0, rfl⟩
    have huqk : UniqRep k (resid A k) (resid B k) (x0 % k) (y0 % k) := by
      have := huqK (A := A ∪ eA) (B := resid B m ∪ eQ) (n := m) (K := k) hkm (by
        rw [resid_self hP'b, resid_self hQ'b]; exact huq)
      rwa [iA, iQ] at this
    have gA : ∀ x ∈ resid A k, x ≠ x0 % k →
        m / k - eA.card ≤ ((A.filter (fun z => z % k = x)).card : ℤ) := by
      intro x hx hxa
      have hxb := resid_bd hk0 hx
      refine h.fA_ge hk0 hkm hxb.1 hxb.2 eA (fun r h0 h1 hr hrA => ?_)
      obtain ⟨a0, ha0, ha0e⟩ := mem_resid.1 hx
      have := fP a0 (mem_union_left _ ha0) (by rw [ha0e]; exact hxa) r h0 h1 (by rw [hr, ha0e])
      rcases mem_union.1 this with h' | h'
      · exact absurd h' hrA
      · exact h'
    have gQ : ∀ y ∈ resid B k, y ≠ y0 % k →
        m / k - eQ.card ≤ (((resid B m).filter (fun z => z % k = y)).card : ℤ) := by
      intro y hy hyb
      have hyb' := resid_bd hk0 hy
      refine h.fQ_ge hk0 hkm hyb'.1 hyb'.2 eQ (fun r h0 h1 hr hrB => ?_)
      rw [← hrQ] at hy
      obtain ⟨q0, hq0, hq0e⟩ := mem_resid.1 hy
      have := fQ q0 (mem_union_left _ hq0) (by rw [hq0e]; exact hyb) r h0 h1 (by rw [hr, hq0e])
      rcases mem_union.1 this with h' | h'
      · exact absurd h' hrB
      · exact h'
  · -- `h ≥ e + 2`: the quotient-lemma step
    intro hbig
    refine h.engine hQL hk2 hkm hcr hα hβ huqk (fun x hx hxa y hy hyb => ?_)
    have := gA x hx hxa; have := gQ y hy hyb
    omega
  · -- `e ≤ 1`, `h = 2`: the second Kemperman step
    intro he1 hh2
    have hkk : m = (m / k) * k := (Int.ediv_mul_cancel hkm).symm
    have hm2 : m = 2 * k := by rw [hh2] at hkk; linarith
    have hnf : ((resid (resid A k + resid B k) k).card : ℤ) < k := by
      have hle : ((resid (resid A k + resid B k) k).card : ℤ) ≤ k := by
        have := card_le_card (show resid (resid A k + resid B k) k ⊆ Ico 0 k from fun s hs => by
          rw [mem_Ico]; exact resid_bd hk0 hs)
        simp at this; omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have := full_quot (A := A ∪ eA) (B := resid B m ∪ eQ) (n := m) (K := k) hk0 hm2
          (by rw [resid_self hP'b]; exact hx0) (by rw [resid_self hQ'b]; exact hy0)
          (by rw [resid_self hP'b]; exact fP) (by rw [resid_self hQ'b]; exact fQ)
          (by rw [resid_self hP'b, resid_self hQ'b]; exact huq)
          (by rw [← resid_add, iA, iQ]; exact heq)
        omega
    refine h.second hKem hQL hk2 hkm hcr hnf hα hβ huqk ?_
    intro k2 lU lV hk22 hk2k hk2d halign fU fV X hX hXa Y hY hYb
    have hk20 : 0 < k2 := by omega
    have hk2m : k2 ∣ m := dvd_trans hk2d hkm
    have hh4 : 4 ≤ m / k2 := by
      obtain ⟨t, ht⟩ := hk2d
      have ht2 : 2 ≤ t := by
        by_contra hc
        have : t ≤ 1 := by omega
        have : k2 * t ≤ k2 * 1 := mul_le_mul_of_nonneg_left this hk20.le
        omega
      rw [hm2, ht, show 2 * (k2 * t) = k2 * (2 * t) by ring, Int.mul_ediv_cancel_left _ hk20.ne']
      omega
    have hX0 := resid_bd hk20 hX
    have hY0 := resid_bd hk20 hY
    have hx0k := resid_bd hk0 hα
    have hy0k := resid_bd hk0 hβ
    set CA : Finset ℤ := if x0 % k % k2 = X then
      (Ico 0 m).filter (fun r => r % k = x0 % k ∧ r ∉ A ∪ eA) else ∅ with hCA
    set CQ : Finset ℤ := if y0 % k % k2 = Y then
      (Ico 0 m).filter (fun r => r % k = y0 % k ∧ r ∉ resid B m ∪ eQ) else ∅ with hCQ
    have g1 := h.fA_ge hk20 hk2m hX0.1 hX0.2 (eA ∪ CA) (by
      intro r h0 h1 hre hrA
      by_cases hre' : r ∈ eA
      · exact mem_union_left _ hre'
      refine mem_union_right _ ?_
      have hrP : r ∉ A ∪ eA := fun h' => by
        rcases mem_union.1 h' with h' | h'
        · exact hrA h'
        · exact hre' h'
      have hrU : r % k ∈ resid A k := fU X hX hXa (r % k) (Int.emod_nonneg _ hk0.ne')
        (Int.emod_lt_of_pos _ hk0) (by rw [Int.emod_emod_of_dvd _ hk2d]; exact hre)
      by_cases hc : r % k = x0 % k
      · have : x0 % k % k2 = X := by rw [← hc, Int.emod_emod_of_dvd _ hk2d]; exact hre
        rw [hCA, if_pos this]
        exact mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hc, hrP⟩
      · exfalso
        obtain ⟨x, hx, hxe⟩ := mem_resid.1 hrU
        exact hrP (fP x (mem_union_left _ hx) (by rw [hxe]; exact hc) r h0 h1 hxe.symm))
    have g2 := h.fQ_ge hk20 hk2m hY0.1 hY0.2 (eQ ∪ CQ) (by
      intro r h0 h1 hre hrB
      by_cases hre' : r ∈ eQ
      · exact mem_union_left _ hre'
      refine mem_union_right _ ?_
      have hrQ' : r ∉ resid B m ∪ eQ := fun h' => by
        rcases mem_union.1 h' with h' | h'
        · exact hrB h'
        · exact hre' h'
      have hrV : r % k ∈ resid B k := fV Y hY hYb (r % k) (Int.emod_nonneg _ hk0.ne')
        (Int.emod_lt_of_pos _ hk0) (by rw [Int.emod_emod_of_dvd _ hk2d]; exact hre)
      by_cases hc : r % k = y0 % k
      · have : y0 % k % k2 = Y := by rw [← hc, Int.emod_emod_of_dvd _ hk2d]; exact hre
        rw [hCQ, if_pos this]
        exact mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hc, hrQ'⟩
      · exfalso
        rw [← hrQ] at hrV
        obtain ⟨y, hy, hye⟩ := mem_resid.1 hrV
        exact hrQ' (fQ y (mem_union_left _ hy) (by rw [hye]; exact hc) r h0 h1 hye.symm))
    have cA : (CA.card : ℤ) ≤ 1 := by
      rw [hCA]; split_ifs
      · rw [card_miss hm hk0 hkm hx0k.1 hx0k.2 hP'b]
        have : 1 ≤ ((A ∪ eA).filter (fun x => x % k = x0 % k)).card :=
          card_pos.2 ⟨x0, mem_filter.2 ⟨hx0, rfl⟩⟩
        rw [hh2]; omega
      · simp
    have cQ : (CQ.card : ℤ) ≤ 1 := by
      rw [hCQ]; split_ifs
      · rw [card_miss hm hk0 hkm hy0k.1 hy0k.2 hQ'b]
        have : 1 ≤ ((resid B m ∪ eQ).filter (fun x => x % k = y0 % k)).card :=
          card_pos.2 ⟨y0, mem_filter.2 ⟨hy0, rfl⟩⟩
        rw [hh2]; omega
      · simp
    have c2 : (CA.card : ℤ) + CQ.card ≤ 1 := by
      rcases halign with e | e
      · have : CA = ∅ := by rw [hCA, if_neg (by rw [e]; exact Ne.symm hXa)]
        rw [this, card_empty]; omega
      · have : CQ = ∅ := by rw [hCQ, if_neg (by rw [e]; exact Ne.symm hYb)]
        rw [this, card_empty]; omega
    have u1 := card_union_le eA CA
    have u2 := card_union_le eQ CQ
    omega

end UD

end Uq

end BridgePlan.Finite
