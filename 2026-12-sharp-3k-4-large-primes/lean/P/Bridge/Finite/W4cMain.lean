import P.Bridge.Finite.W4cQuot

/-!
# w4c: Lemma `w4c:main` (the configuration left open in Lemma `lem:uneqbig` does not occur)

`w4cConf_proof : KneserRes → KempermanHyp → QuotLemmaHyp → AlignHyp → W4cConf`.

Data of `W4cConf`: `P' = A ∪ {α}`, `Q' = Q ∪ {β}`, a quasi-period `H` of order `h = m/k ∈ {2, 3}` (classes
modulo `k`), `κ_U = x₀ mod k`, `κ_V = y₀ mod k`. (H2) comes from `quasi_ext`. Images `U = A mod k`,
`V = B mod k`.

* Case 1, `U + V = ℤ/k`: `h = 3` (count of `P' + Q'`), the inclusion of Lemma `w4c:quot` with
  `c' = φ(α) + φ(β)` (Lemma `w4c:fibre` = `fib_le`), `|V| ≥ 5` from `b = |Q'| ≤ 3|V|` and `b ≥ 13`
  (this is the patch for `a = 13`: the coset of `β` is counted with `β`), `w4c:quot`, then
  `lem:qlemma`(0) (`QuotLemmaHyp`, first disjunct) modulo `g`.
* Case 2, `U + V ≠ ℤ/k`: `AlignHyp` (Lemma `w4c:align`); `L = Γ` gives an elementary pair (`elem_false`);
  otherwise the quotient-lemma step modulo `g` with fibres of size `≥ m/g − 1` (`engine`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

theorem mod_add_left {g a b : ℤ} (hg : 0 < g) (ha0 : 0 ≤ a) (ha1 : a < g) (hb0 : 0 ≤ b) (hb1 : b < g)
    (e : (a + b) % g = a) : b = 0 := by
  have e2 : (a + b) % g = (a + 0) % g := by rw [e, add_zero, Int.emod_eq_of_lt ha0 ha1]
  have e3 : b ≡ 0 [ZMOD g] := Int.ModEq.add_left_cancel' a e2
  unfold Int.ModEq at e3
  rwa [Int.emod_eq_of_lt hb0 hb1, Int.zero_emod] at e3

set_option maxHeartbeats 4000000 in
/-- **Lemma `w4c:main`**: `W4cConf` holds. -/
theorem w4cConf_proof (hKn : KneserRes) (hKem : KempermanHyp) (hQL : QuotLemmaHyp)
    (hAl : AlignHyp) : W4cConf := by
  classical
  intro m l a b A B h hD hmb hb0 hap α β k x0 y0 hα0 hα1 hαA hβ0 hβ1 hβQ hS' hk2 hkm' hkm hh hx0 hy0
    fP fQ hcr huq
  have hm := h.mpos
  have hk0 : 0 < k := by omega
  have hcA := h.cA; have hcQ := h.cQ; have ha := h.ha; have hab := h.hab
  have hP'b : ∀ x ∈ A ∪ {α}, 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact h.Ab x hx
    · rw [mem_singleton.1 hx]; exact ⟨hα0, hα1⟩
  have hQ'b : ∀ x ∈ resid B m ∪ {β}, 0 ≤ x ∧ x < m := fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact h.Qb x hx
    · rw [mem_singleton.1 hx]; exact ⟨hβ0, hβ1⟩
  -- (H2)
  obtain ⟨⟨iA, iQ⟩, -, -⟩ := h.quasi_ext hKem hQL {α} {β} (by simp) (by simp)
    (fun z hz => by rw [mem_singleton.1 hz]; exact ⟨hα0, hα1⟩)
    (fun z hz => by rw [mem_singleton.1 hz]; exact ⟨hβ0, hβ1⟩) hap hb0 (by omega) hk2 hkm' hkm hx0 hy0
    fP fQ hcr huq
  have hrQ := h.resid_Q hkm
  have hκU : x0 % k ∈ resid A k := by rw [← iA]; exact mem_resid.2 ⟨x0, hx0, rfl⟩
  have hκV : y0 % k ∈ resid B k := by rw [← iQ]; exact mem_resid.2 ⟨y0, hy0, rfl⟩
  rw [iA, iQ] at hcr
  have huqUV : UniqRep k (resid A k) (resid B k) (x0 % k) (y0 % k) := by
    have := huqK (A := A ∪ {α}) (B := resid B m ∪ {β}) (n := m) (K := k) hkm (by
      rw [resid_self hP'b, resid_self hQ'b]; exact huq)
    rwa [iA, iQ] at this
  have hUb : ∀ x ∈ resid A k, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk0 hx
  have hVb : ∀ x ∈ resid B k, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk0 hx
  -- fullness outside the special classes
  have FA : ∀ r, 0 ≤ r → r < m → r % k ∈ resid A k → r % k ≠ x0 % k → r ∈ A ∨ r = α := by
    intro r h0 h1 hr hrk
    rw [← iA] at hr
    obtain ⟨x, hx, hxe⟩ := mem_resid.1 hr
    have := fP x hx (by rw [hxe]; exact hrk) r h0 h1 hxe.symm
    rcases mem_union.1 this with h' | h'
    · exact Or.inl h'
    · exact Or.inr (mem_singleton.1 h')
  have FQ : ∀ r, 0 ≤ r → r < m → r % k ∈ resid B k → r % k ≠ y0 % k → r ∈ resid B m ∨ r = β := by
    intro r h0 h1 hr hrk
    rw [← iQ] at hr
    obtain ⟨x, hx, hxe⟩ := mem_resid.1 hr
    have := fQ x hx (by rw [hxe]; exact hrk) r h0 h1 hxe.symm
    rcases mem_union.1 this with h' | h'
    · exact Or.inl h'
    · exact Or.inr (mem_singleton.1 h')
  have h2 := h.two_pts hk2 hkm
  have hkk : m = k * (m / k) := (Int.mul_ediv_cancel' hkm).symm
  have hmk0 : 0 < m / k := Int.ediv_pos_of_pos_of_dvd hm hk0.le hkm
  have hcP' : ((A ∪ {α}).card : ℤ) = a + 1 := by
    rw [card_union_of_disjoint (disjoint_singleton_right.2 hαA)]; simp; omega
  have hcQ' : ((resid B m ∪ {β}).card : ℤ) = b := by
    rw [card_union_of_disjoint (disjoint_singleton_right.2 hβQ)]; simp; omega
  have hsumb : ((resid (resid A k + resid B k) k).card : ℤ) ≤ k := by
    have := card_le_card (show resid (resid A k + resid B k) k ⊆ Ico 0 k from fun s hs => by
      rw [mem_Ico]; exact resid_bd hk0 hs)
    simp at this; omega
  rcases lt_or_eq_of_le hsumb with hnf | hfull
  · ------------------------------------------------------------------ Case 2
    obtain ⟨g, hg1, hgk, hgd, fU, fV, hcrg, huqg, hg1'⟩ :=
      hAl k (x0 % k) (y0 % k) (resid A k) (resid B k) hk0 hUb hVb h2.1 h2.2 (by rw [resid_add]; rwa [resid_add] at hcr) hκU hκV huqUV
    rcases eq_or_lt_of_le hg1 with hg | hg2
    · have hE := hg1' hg.symm
      exact h.elem_false hk2 hkm hcr hnf hκU hκV huqUV hE
    have hg0 : 0 < g := by omega
    have hgm : g ∣ m := dvd_trans hgd hkm
    have hrA : resid (resid A k) g = resid A g := resid_resid A hgd
    have hrB : resid (resid B k) g = resid B g := resid_resid B hgd
    rw [hrA, hrB] at hcrg huqg
    have hmg4 : 4 ≤ m / g := by
      obtain ⟨t, ht⟩ := hgd
      have ht2 : 2 ≤ t := by
        by_contra hc
        have : t ≤ 1 := by omega
        have : g * t ≤ g * 1 := mul_le_mul_of_nonneg_left this hg0.le
        omega
      have hh2 : 2 ≤ m / k := by omega
      have : m = g * (t * (m / k)) := by
        calc m = k * (m / k) := hkk
          _ = g * (t * (m / k)) := by rw [ht]; ring
      rw [this, Int.mul_ediv_cancel_left _ hg0.ne']
      nlinarith
    refine h.engine hQL (K := g) (α := x0 % k % g) (β := y0 % k % g) (by omega) hgm hcrg
      (by rw [← hrA]; exact mem_resid.2 ⟨_, hκU, rfl⟩) (by rw [← hrB]; exact mem_resid.2 ⟨_, hκV, rfl⟩)
      huqg (fun X hX hXa Y hY hYb => ?_)
    have hXb := resid_bd hg0 hX
    have hY' := resid_bd hg0 hY
    have g1 := h.fA_ge hg0 hgm hXb.1 hXb.2 {α} (by
      intro r h0 h1 hre hrA'
      rw [mem_singleton]
      obtain ⟨x, hx, hxe⟩ := mem_resid.1 (show X ∈ resid A g from hX)
      have hxk : x % k ∈ resid A k := mem_resid.2 ⟨x, hx, rfl⟩
      have hc1 : x % k % g ≠ x0 % k % g := by rw [Int.emod_emod_of_dvd _ hgd, hxe]; exact hXa
      have hrk : r % k ∈ resid A k := fU (x % k) hxk hc1 (r % k) (Int.emod_nonneg _ hk0.ne')
        (Int.emod_lt_of_pos _ hk0) (by rw [Int.emod_emod_of_dvd _ hgd, Int.emod_emod_of_dvd _ hgd, hre, hxe])
      have hrk' : r % k ≠ x0 % k := fun e => hXa (by
        rw [← hre, ← Int.emod_emod_of_dvd r hgd, e])
      exact (FA r h0 h1 hrk hrk').resolve_left hrA')
    have g2 := h.fQ_ge hg0 hgm hY'.1 hY'.2 {β} (by
      intro r h0 h1 hre hrB'
      rw [mem_singleton]
      obtain ⟨y, hy, hye⟩ := mem_resid.1 hY
      have hyk : y % k ∈ resid B k := mem_resid.2 ⟨y, hy, rfl⟩
      have hc1 : y % k % g ≠ y0 % k % g := by rw [Int.emod_emod_of_dvd _ hgd, hye]; exact hYb
      have hrk : r % k ∈ resid B k := fV (y % k) hyk hc1 (r % k) (Int.emod_nonneg _ hk0.ne')
        (Int.emod_lt_of_pos _ hk0) (by rw [Int.emod_emod_of_dvd _ hgd, Int.emod_emod_of_dvd _ hgd, hre, hye])
      have hrk' : r % k ≠ y0 % k := fun e => hYb (by
        rw [← hre, ← Int.emod_emod_of_dvd r hgd, e])
      exact (FQ r h0 h1 hrk hrk').resolve_left hrB')
    rw [card_singleton] at g1 g2
    rw [hb0]
    push_cast at g1 g2
    omega
  · ------------------------------------------------------------------ Case 1
    have hfullset : resid (resid A k + resid B k) k = Ico 0 k := by
      apply eq_of_subset_of_card_le (fun s hs => by rw [mem_Ico]; exact resid_bd hk0 hs)
      simp; omega
    obtain ⟨c, hc⟩ : ∃ c, c = (x0 % k + y0 % k) % k := ⟨_, rfl⟩
    -- every residue outside the class of `c` is in `S' = P' + Q'`
    have hcov : ∀ r, 0 ≤ r → r < m → r % k ≠ c →
        r ∈ resid ((A ∪ {α}) + (resid B m ∪ {β})) m := by
      intro r h0 h1 hrc
      have : r % k ∈ resid (resid A k + resid B k) k := by
        rw [hfullset]; exact mem_Ico.2 ⟨Int.emod_nonneg _ hk0.ne', Int.emod_lt_of_pos _ hk0⟩
      obtain ⟨_, hw, hwe⟩ := mem_resid.1 this
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
      have hxb := hUb x hx; have hyb := hVb y hy
      by_cases hxk : x = x0 % k
      · have hyk : y ≠ y0 % k := fun e => hrc (by rw [← hwe, hxk, e, hc])
        have hx' : x ∈ resid (A ∪ {α}) k := by rw [iA]; exact hx
        obtain ⟨p, hp, hpe⟩ := mem_resid.1 hx'
        set r' := (r - p) % m with hr'
        have hr'0 : 0 ≤ r' := Int.emod_nonneg _ hm.ne'
        have hr'1 : r' < m := Int.emod_lt_of_pos _ hm
        have hr'k : r' % k = y := by
          rw [hr', Int.emod_emod_of_dvd _ hkm, Int.sub_emod, ← hwe, hpe, Int.emod_sub_emod,
            add_sub_cancel_left, Int.emod_eq_of_lt hyb.1 hyb.2]
        have hr'Q : r' ∈ resid B m ∪ {β} := by
          rcases FQ r' hr'0 hr'1 (by rw [hr'k]; exact hy) (by rw [hr'k]; exact hyk) with h' | h'
          · exact mem_union_left _ h'
          · rw [h']; exact mem_union_right _ (mem_singleton_self _)
        refine mem_resid.2 ⟨p + r', add_mem_add hp hr'Q, ?_⟩
        rw [hr', Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt h0 h1]
      · have hy' : y ∈ resid (resid B m ∪ {β}) k := by rw [iQ]; exact hy
        obtain ⟨q, hq, hqe⟩ := mem_resid.1 hy'
        set r' := (r - q) % m with hr'
        have hr'0 : 0 ≤ r' := Int.emod_nonneg _ hm.ne'
        have hr'1 : r' < m := Int.emod_lt_of_pos _ hm
        have hr'k : r' % k = x := by
          rw [hr', Int.emod_emod_of_dvd _ hkm, Int.sub_emod, ← hwe, hqe, Int.emod_sub_emod,
            add_sub_cancel_right, Int.emod_eq_of_lt hxb.1 hxb.2]
        have hr'P : r' ∈ A ∪ {α} := by
          rcases FA r' hr'0 hr'1 (by rw [hr'k]; exact hx) (by rw [hr'k]; exact hxk) with h' | h'
          · exact mem_union_left _ h'
          · rw [h']; exact mem_union_right _ (mem_singleton_self _)
        refine mem_resid.2 ⟨r' + q, add_mem_add hr'P hq, ?_⟩
        rw [hr', Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt h0 h1]
    -- `h = 3`
    have hh3 : m / k = 3 := by
      have hc0 : 0 ≤ c := by rw [hc]; exact Int.emod_nonneg _ hk0.ne'
      have hc1 : c < k := by rw [hc]; exact Int.emod_lt_of_pos _ hk0
      have hcl := card_class (l := m) (c := c) hk0 hmk0 hkk hc0 hc1
      have hS := card_filter_add_card_filter_not (s := Ico 0 m) (fun r => r % k = c)
      have hIco : ((Ico 0 m).card : ℤ) = m := by simp; omega
      set z := (x0 + y0) % m with hz
      have hzS : z ∈ resid ((A ∪ {α}) + (resid B m ∪ {β})) m :=
        mem_resid.2 ⟨x0 + y0, add_mem_add hx0 hy0, rfl⟩
      have hzc : z % k = c := by
        rw [hz, Int.emod_emod_of_dvd _ hkm, hc, ← Int.add_emod]
      have hsub : insert z ((Ico 0 m).filter (fun r => ¬ r % k = c)) ⊆
          resid ((A ∪ {α}) + (resid B m ∪ {β})) m := by
        intro r hr
        rcases mem_insert.1 hr with rfl | hr
        · exact hzS
        · obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
          obtain ⟨h0, h1⟩ := mem_Ico.1 hr1
          exact hcov r h0 h1 hr2
      have := card_le_card hsub
      rw [card_insert_of_notMem (s := (Ico 0 m).filter (fun r => ¬ r % k = c)) (a := z)
        (fun hz' => (mem_filter.1 hz').2 hzc)] at this
      zify at hS this
      omega
    -- the inclusion of `w4c:quot`
    have hinc : ∀ x ∈ resid A k, x ≠ x0 % k → ∀ y ∈ resid B k, y ≠ y0 % k →
        (x + y) % k ∈ resid A k ∨ (x + y) % k = (α % k + β % k) % k := by
      intro x hx hxk y hy hyk
      by_contra hcon
      push Not at hcon
      have hxb := hUb x hx; have hyb := hVb y hy
      have hfib := h.fib_le hk0 hkm hxb hyb (fun s hs e => hcon.1 (by rw [← e]; exact mem_resid.2 ⟨s, hs, rfl⟩))
      rw [hb0] at hfib
      have gA : ∀ E : Finset ℤ, (∀ r, 0 ≤ r → r < m → r % k = x → r ∉ A → r ∈ E) →
          m / k - E.card ≤ ((A.filter (fun z => z % k = x)).card : ℤ) :=
        fun E hE => h.fA_ge hk0 hkm hxb.1 hxb.2 E hE
      have gQ : ∀ E : Finset ℤ, (∀ r, 0 ≤ r → r < m → r % k = y → r ∉ resid B m → r ∈ E) →
          m / k - E.card ≤ (((resid B m).filter (fun z => z % k = y)).card : ℤ) :=
        fun E hE => h.fQ_ge hk0 hkm hyb.1 hyb.2 E hE
      have a1 := gA {α} (fun r h0 h1 hr hrA => by
        rw [mem_singleton]
        exact (FA r h0 h1 (by rw [hr]; exact hx) (by rw [hr]; exact hxk)).resolve_left hrA)
      have b1 := gQ {β} (fun r h0 h1 hr hrB => by
        rw [mem_singleton]
        exact (FQ r h0 h1 (by rw [hr]; exact hy) (by rw [hr]; exact hyk)).resolve_left hrB)
      rw [card_singleton] at a1 b1
      push_cast at a1 b1
      by_cases hxα : x = α % k
      · have hyβ : y ≠ β % k := fun e => hcon.2 (by rw [hxα, e])
        have b0 := gQ ∅ (fun r h0 h1 hr hrB => by
          exfalso
          have := (FQ r h0 h1 (by rw [hr]; exact hy) (by rw [hr]; exact hyk)).resolve_left hrB
          exact hyβ (by rw [← hr, this]))
        rw [card_empty] at b0
        push_cast at b0
        omega
      · have a0 := gA ∅ (fun r h0 h1 hr hrA => by
          exfalso
          have := (FA r h0 h1 (by rw [hr]; exact hx) (by rw [hr]; exact hxk)).resolve_left hrA
          exact hxα (by rw [← hr, this]))
        rw [card_empty] at a0
        push_cast at a0
        omega
    -- sizes
    have hsz : ((resid A k).card : ℤ) + (resid B k).card = k + 1 := by
      omega
    have hV5 : 5 ≤ (resid B k).card := by
      have hsub : resid B m ∪ {β} ⊆ (Ico 0 m).filter (fun r => r % k ∈ resid B k) := by
        intro r hr
        refine mem_filter.2 ⟨mem_Ico.2 (hQ'b r hr), ?_⟩
        rw [← iQ]; exact mem_resid.2 ⟨r, hr, rfl⟩
      have := card_le_card hsub
      have hpre := card_pre (W := resid B k) hm hk0 hkm hVb
      rw [hh3] at hpre
      zify at this
      omega
    obtain ⟨g, hg2, hgd, qV, qZ, qW⟩ := quot_lemma (c' := (α % k + β % k) % k) hKn hk0 hUb hVb hsz
      h2.1 hV5 hκU hκV huqUV hinc
    have hg0 : 0 < g := by omega
    have hgm : g ∣ m := dvd_trans hgd hkm
    have hgk : g ≤ k := Int.le_of_dvd hk0 hgd
    have hrA : resid (resid A k) g = resid A g := resid_resid A hgd
    have hrB : resid (resid B k) g = resid B g := resid_resid B hgd
    have h2g := h.two_pts hg2 hgm
    set cb := (x0 % k + y0 % k) % g with hcb
    -- `κ_V ∉ K`
    have hκVg : y0 % k % g ≠ 0 := by
      intro e
      have : resid B g ⊆ {0} := by
        rw [← hrB]; intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_resid.1 hz
        rw [mem_singleton]
        by_cases hyk : y = y0 % k
        · rw [hyk, e]
        · exact qV y hy hyk
      have := card_le_card this; rw [card_singleton] at this; omega
    -- the images modulo `g`
    have hUg : resid A g = (Ico 0 g).erase cb := by
      ext X
      rw [← hrA, mem_erase, mem_Ico]
      constructor
      · intro hX
        obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
        refine ⟨fun e => ?_, Int.emod_nonneg _ hg0.ne', Int.emod_lt_of_pos _ hg0⟩
        by_cases hxk : x = x0 % k
        · apply hκVg
          rw [hxk, hcb, Int.add_emod] at e
          exact mod_add_left hg0 (Int.emod_nonneg _ hg0.ne') (Int.emod_lt_of_pos _ hg0)
            (Int.emod_nonneg _ hg0.ne') (Int.emod_lt_of_pos _ hg0) e.symm
        · exact qW x hx hxk (by rw [e, hcb])
      · rintro ⟨hXc, hX0, hX1⟩
        have hXk : X < k := lt_of_lt_of_le hX1 hgk
        by_cases hXU : X ∈ resid A k
        · exact mem_resid.2 ⟨X, hXU, Int.emod_eq_of_lt hX0 hX1⟩
        · exfalso; apply hXc
          have := qZ X hX0 hXk hXU
          rw [Int.emod_eq_of_lt hX0 hX1] at this
          rw [hcb]; exact this
    have hVg : resid B g = {0, y0 % k % g} := by
      ext Y
      rw [← hrB, mem_insert, mem_singleton]
      constructor
      · intro hY
        obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
        by_cases hyk : y = y0 % k
        · right; rw [hyk]
        · left; exact qV y hy hyk
      · rintro (rfl | rfl)
        · exact mem_resid.2 ⟨0, mem_resid.2 ⟨0, h.h0B, by simp⟩, by simp⟩
        · exact mem_resid.2 ⟨_, hκV, rfl⟩
    have hcb0 : 0 ≤ cb := by rw [hcb]; exact Int.emod_nonneg _ hg0.ne'
    have hcb1 : cb < g := by rw [hcb]; exact Int.emod_lt_of_pos _ hg0
    have hκUg : x0 % k % g ≠ cb := by
      intro e; apply hκVg
      rw [hcb, Int.add_emod] at e
      exact mod_add_left hg0 (Int.emod_nonneg _ hg0.ne') (Int.emod_lt_of_pos _ hg0)
        (Int.emod_nonneg _ hg0.ne') (Int.emod_lt_of_pos _ hg0) e.symm
    have hsum : resid (resid A g + resid B g) g = Ico 0 g := by
      apply Subset.antisymm (fun s hs => by rw [mem_Ico]; exact resid_bd hg0 hs)
      intro X hX
      obtain ⟨hX0, hX1⟩ := mem_Ico.1 hX
      by_cases hXc : X = cb
      · refine mem_resid.2 ⟨x0 % k % g + y0 % k % g, add_mem_add ?_ ?_, ?_⟩
        · rw [hUg]; exact mem_erase.2 ⟨hκUg, mem_Ico.2 ⟨Int.emod_nonneg _ hg0.ne', Int.emod_lt_of_pos _ hg0⟩⟩
        · rw [hVg]; exact mem_insert_of_mem (mem_singleton_self _)
        · rw [hXc, hcb, ← Int.add_emod]
      · refine mem_resid.2 ⟨X + 0, add_mem_add ?_ ?_, ?_⟩
        · rw [hUg]; exact mem_erase.2 ⟨hXc, hX⟩
        · rw [hVg]; exact mem_insert_self _ _
        · rw [add_zero, Int.emod_eq_of_lt hX0 hX1]
    have hVcard : (resid B g).card = 2 := by
      rw [hVg, card_pair (Ne.symm hκVg)]
    have hUcard : ((resid A g).card : ℤ) = g - 1 := by
      rw [hUg, card_erase_of_mem (mem_Ico.2 ⟨hcb0, hcb1⟩)]; simp; omega
    have hR := hQL g (resid A g) (resid B g) hg0 (fun x hx => resid_bd hg0 hx)
      (fun x hx => resid_bd hg0 hx) h2g.1 (by omega) (by rw [hVg]; exact mem_insert_self _ _)
      (by rw [hsum, hVcard]; simp; omega) (Or.inl (by omega))
    exact h.noheight hg0 hgm hR

end Uq

end BridgePlan.Finite
