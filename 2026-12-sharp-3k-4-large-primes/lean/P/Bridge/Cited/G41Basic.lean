import P.Bridge.Cited.KemProof

/-!
# Grynkiewicz's Theorem 4.1 (arXiv:0710.1041v1): definitions, duality, the quasi-periodic reduction

Finite abelian group `G`, finite sets `A B : Finset G`.

* `Ape S`: `S` is aperiodic; `NonExt A B`: `A` is non-extendible with respect to `B` (eq. (2));
  `E16 A B`: eq. (16), one point added to each side gives a critical pair; `QP A`: `A` is
  quasi-periodic; `Gen A`: `⟨A − A⟩ = G`.
* `e16_of_ext`: an extendible side gives (16).
* `dual` (Proposition 2.4): `−B + (A + B)ᶜ = Aᶜ` for `A` non-extendible.
* `qp_reduce` (Lemma 4.6, in the form used): if `|A + B| = |A| + |B|`, `A + B` is aperiodic,
  `(A, B)` is non-extendible and `A` is quasi-periodic, then `A` and `B` are full outside one coset
  each of a common proper nonzero subgroup. (No maximality of the period is needed: the subgroup is
  taken to be the stabilizer of `A₁ + B`.)
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

set_option linter.unusedSectionVars false

open Trio

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `S` is aperiodic. -/
def Ape (S : Finset G) : Prop := ∀ g ∈ S.addStab, g = 0

/-- `A` is non-extendible with respect to `B`. -/
def NonExt (A B : Finset G) : Prop := ∀ x, x ∉ A → ∃ b ∈ B, x + b ∉ A + B

/-- Eq. (16). -/
def E16 (A B : Finset G) : Prop :=
  ∃ α β : G, (insert α A + insert β B).card + 1 = (insert α A).card + (insert β B).card

/-- `A` is quasi-periodic: full outside one coset of a nonzero subgroup, and meeting another coset. -/
def QP (A : Finset G) : Prop :=
  ∃ H : AddSubgroup G, H ≠ ⊥ ∧ ∃ x0, (∀ a ∈ A, a - x0 ∉ H → ∀ h ∈ H, a + h ∈ A) ∧
    ∃ a ∈ A, a - x0 ∉ H

/-- `A` generates (as `⟨A − A⟩`). -/
def Gen (A : Finset G) : Prop := clo A = ⊤

theorem e16_symm {A B : Finset G} (h : E16 A B) : E16 B A := by
  obtain ⟨α, β, e⟩ := h
  exact ⟨β, α, by rw [add_comm (insert β B)]; omega⟩

/-- An extendible side gives (16). -/
theorem e16_of_ext {A B : Finset G} (hc : (A + B).card = A.card + B.card) (hB : B.Nonempty)
    (h : ¬ NonExt A B) : E16 A B := by
  unfold NonExt at h; push Not at h
  obtain ⟨x, hxA, hx⟩ := h
  obtain ⟨b, hb⟩ := hB
  refine ⟨x, b, ?_⟩
  have e1 : insert b B = B := insert_eq_of_mem hb
  have e2 : insert x A + B = A + B := by
    apply Subset.antisymm _ (add_subset_add_right (subset_insert _ _))
    intro z hz
    obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.1 hz
    rcases mem_insert.1 ha with rfl | ha
    · exact hx b' hb'
    · exact add_mem_add ha hb'
  rw [e1, e2, card_insert_of_notMem hxA]; omega

theorem e16_of_ext' {A B : Finset G} (hc : (A + B).card = A.card + B.card) (hA : A.Nonempty)
    (h : ¬ NonExt B A) : E16 A B :=
  e16_symm (e16_of_ext (by rw [add_comm]; omega) hA h)

/-- **Proposition 2.4**. -/
theorem dual {A B : Finset G} (h : NonExt A B) : -B + (A + B)ᶜ = Aᶜ := by
  ext x
  rw [mem_add, mem_compl]
  constructor
  · rintro ⟨u, hu, c, hc, rfl⟩ hx
    rw [mem_neg] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    rw [mem_compl] at hc
    apply hc
    have := add_mem_add hx hy
    rwa [show -y + c + y = c by abel] at this
  · intro hx
    obtain ⟨b, hb, hxb⟩ := h x hx
    exact ⟨-b, by rw [mem_neg]; exact ⟨b, hb, rfl⟩, x + b, mem_compl.2 hxb, by abel⟩

theorem ape_iff {S : Finset G} (hS : S.Nonempty) (h : Ape S) : S.addStab = {0} := by
  ext g; constructor
  · intro hg; rw [mem_singleton]; exact h g hg
  · intro hg; rw [mem_singleton] at hg; rw [hg]; exact zero_mem_addStab hS

/-- Kneser for an aperiodic sum. -/
theorem kneser_ape {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (h : Ape (A + B)) :
    A.card + B.card ≤ (A + B).card + 1 :=
  add_kneser_of_addStab_eq A B (ape_iff (hA.add hB) h)

/-- A sum invariant under a subgroup `H` forces `H = ⊥` when the sum is aperiodic. -/
theorem bot_of_ape {S : Finset G} (hS : S.Nonempty) (h : Ape S) {H : AddSubgroup G}
    (hH : ∀ s ∈ S, ∀ g ∈ H, s + g ∈ S) : H = ⊥ := by
  rw [eq_bot_iff]; intro g hg
  rw [AddSubgroup.mem_bot]
  exact h g ((mem_addStab' hS).2 fun x hx => by rw [add_comm]; exact hH x hx g hg)

/-- The stabilizer of a set inside one `K`-coset lies in `K`. -/
theorem stab_le_coset {T : Finset G} {K : AddSubgroup G} {c : G} (hT : T.Nonempty)
    (hc : ∀ t ∈ T, t - c ∈ K) : ∀ g ∈ T.addStab, g ∈ K := by
  intro g hg
  obtain ⟨t, ht⟩ := id hT
  have h1 := hc _ ((mem_addStab' hT).1 hg t ht)
  have h2 := hc t ht
  have := K.sub_mem h1 h2
  simpa using this

/-- A set inside one `K`-coset that is not the full coset has a stabilizer of at most half
the order of `K`. -/
theorem stab_half {T : Finset G} {K : AddSubgroup G} {c : G} (hT : T.Nonempty)
    (hc : ∀ t ∈ T, t - c ∈ K) (hnf : ∃ t ∈ T, ∃ k ∈ K, t + k ∉ T) :
    2 * T.addStab.card ≤ (fs K).card := by
  have hsub : T.addStab ⊆ fs K := fun g hg => mem_fs.2 (stab_le_coset hT hc g hg)
  have e : fs K + T.addStab = fs K := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
      exact mem_fs.2 (K.add_mem (mem_fs.1 hu) (mem_fs.1 (hsub hv)))
    · exact subset_add_addStab hT
  have hd := card_addStab_dvd hT (fs K)
  rw [e] at hd
  obtain ⟨q, hq⟩ := hd
  have hpos : 0 < T.addStab.card := card_pos.2 (addStab_nonempty hT)
  have hq1 : q ≠ 1 := by
    rintro rfl
    rw [mul_one] at hq
    have heq : T.addStab = fs K := (eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨t, ht, k, hk, hn⟩ := hnf
    have : k ∈ T.addStab := by rw [heq]; exact mem_fs.2 hk
    exact hn (by rw [add_comm]; exact (mem_addStab' hT).1 this t ht)
  have hq0 : q ≠ 0 := by rintro rfl; have := fs_pos K; omega
  rw [hq]
  have : 2 ≤ q := by omega
  nlinarith

/-- Kneser inside one coset of `K`: `|X + Y| ≥ |X| + |Y| − |K|/2` if `X + Y` is not the full
coset. -/
theorem kneser_coset {X Y : Finset G} {K : AddSubgroup G} {c : G} (hX : X.Nonempty)
    (hY : Y.Nonempty) (hc : ∀ t ∈ X + Y, t - c ∈ K) (hnf : ∃ t ∈ X + Y, ∃ k ∈ K, t + k ∉ X + Y) :
    2 * X.card + 2 * Y.card ≤ 2 * (X + Y).card + (fs K).card := by
  have hT : (X + Y).Nonempty := hX.add hY
  have h1 := stab_half hT hc hnf
  have h2 := add_kneser X Y
  have h3 := card_le_card (subset_add_addStab (X := X) hT)
  have h4 := card_le_card (subset_add_addStab (X := Y) hT)
  omega

section Reduce

variable {A B : Finset G}

set_option maxHeartbeats 1600000 in
/-- **Lemma 4.6** (form used): a quasi-periodic side gives a common proper quasi-period. -/
theorem qp_reduce (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B))
    (hnA : NonExt A B) (hnB : NonExt B A) (hQ : QP A) :
    ∃ K : AddSubgroup G, K ≠ ⊥ ∧ K ≠ ⊤ ∧ QStab K A ∧ QStab K B := by
  classical
  obtain ⟨H, hH, x0, hQA, a1, ha1, ha1x⟩ := hQ
  set A1 := A.filter (fun a => a - x0 ∉ H) with hA1
  set A0 := A.filter (fun a => a - x0 ∈ H) with hA0
  have hBne : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with h | h
    · rw [h, add_empty, card_empty] at hc
      have := card_pos.2 ⟨a1, ha1⟩; omega
    · exact h
  obtain ⟨b00, hb00⟩ := hBne
  have hSne : (A + B).Nonempty := ⟨a1 + b00, add_mem_add ha1 hb00⟩
  have hA1ne : A1.Nonempty := ⟨a1, mem_filter.2 ⟨ha1, ha1x⟩⟩
  have hA1B : (A1 + B).Nonempty := hA1ne.add ⟨b00, hb00⟩
  set K0 := (A1 + B).addStabSubgroup hA1B with hK0
  have memK : ∀ {g}, g ∈ K0 ↔ ∀ s ∈ A1 + B, s + g ∈ A1 + B := by
    intro g
    rw [mem_addStabSubgroup, mem_addStab' hA1B]
    exact ⟨fun h s hs => by rw [add_comm s g]; exact h s hs,
      fun h s hs => by rw [add_comm g s]; exact h s hs⟩
  -- `A1` is `H`-periodic
  have hA1H : ∀ a ∈ A1, ∀ h ∈ H, a + h ∈ A1 := by
    intro a ha h hh
    obtain ⟨haA, hax⟩ := mem_filter.1 ha
    refine mem_filter.2 ⟨hQA a haA hax h hh, fun hc' => hax ?_⟩
    have := H.sub_mem hc' hh
    rwa [show a + h - x0 - h = a - x0 by abel] at this
  have hHK : ∀ h ∈ H, h ∈ K0 := by
    intro h hh
    rw [memK]; intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    rw [show a + b + h = (a + h) + b by abel]
    exact add_mem_add (hA1H a ha h hh) hb
  -- `A` is not `H`-periodic
  have hAnotper : ¬ ∀ a ∈ A, ∀ h ∈ H, a + h ∈ A := by
    intro hper
    apply hH
    refine bot_of_ape hSne hap fun s hs g hg => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    rw [show a + b + g = (a + g) + b by abel]
    exact add_mem_add (hper a ha g hg) hb
  have hA0ne : A0.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    apply hAnotper
    intro a ha h hh
    by_cases hax : a - x0 ∈ H
    · have hmem : a ∈ A0 := mem_filter.2 ⟨ha, hax⟩
      rw [h0] at hmem; exact absurd hmem (notMem_empty a)
    · exact hQA a ha hax h hh
  -- the full coset `x0 + H` inside `A` would make `A` periodic
  have hnotfull : ¬ ∀ h ∈ H, x0 + h ∈ A := by
    intro hfull
    apply hAnotper
    intro a ha h hh
    by_cases hax : a - x0 ∈ H
    · have := hfull (a - x0 + h) (H.add_mem hax hh)
      rwa [show x0 + (a - x0 + h) = a + h by abel] at this
    · exact hQA a ha hax h hh
  -- `A1` is `K0`-periodic
  have hA1K : ∀ a ∈ A1, ∀ k ∈ K0, a + k ∈ A1 := by
    -- every point of `A1 + K0` lies in `A`
    have inA : ∀ a ∈ A1, ∀ k ∈ K0, a + k ∈ A := by
      intro a ha k hk
      by_contra hx
      obtain ⟨b, hb, hxb⟩ := hnA _ hx
      apply hxb
      have : (a + b) + k ∈ A1 + B := memK.1 hk _ (add_mem_add ha hb)
      have hsub : A1 + B ⊆ A + B := add_subset_add_right (filter_subset _ _)
      exact hsub (by rw [show a + k + b = a + b + k by abel]; exact this)
    intro a ha k hk
    by_contra hn
    have hak : a + k ∈ A := inA a ha k hk
    have hax : a + k - x0 ∈ H := by
      by_contra hx; exact hn (mem_filter.2 ⟨hak, hx⟩)
    apply hnotfull
    intro h hh
    have := inA a ha (k + (x0 + h - (a + k))) (K0.add_mem hk (hHK _ ?_))
    · rwa [show a + (k + (x0 + h - (a + k))) = x0 + h by abel] at this
    · have := H.sub_mem hh hax
      rwa [show h - (a + k - x0) = x0 + h - (a + k) by abel] at this
  -- membership in `A0` is membership in the coset `x0 + K0`
  have hA0K : ∀ a ∈ A, (a - x0 ∈ K0 ↔ a - x0 ∈ H) := by
    intro a ha
    constructor
    · intro hk
      by_contra hn
      obtain ⟨a0, ha0⟩ := id hA0ne
      obtain ⟨ha0A, ha0x⟩ := mem_filter.1 ha0
      have hmem := hA1K a (mem_filter.2 ⟨ha, hn⟩) (a0 - a)
        (by have := K0.sub_mem (hHK _ ha0x) hk
            rwa [show a0 - x0 - (a - x0) = a0 - a by abel] at this)
      rw [show a + (a0 - a) = a0 by abel] at hmem
      exact (mem_filter.1 hmem).2 ha0x
    · exact fun h => hHK _ h
  -- `K0 ≠ ⊤`
  have hKtop : K0 ≠ ⊤ := by
    intro htop
    obtain ⟨a0, ha0⟩ := id hA0ne
    have := hA1K a1 (mem_filter.2 ⟨ha1, ha1x⟩) (a0 - a1) (by rw [htop]; trivial)
    rw [show a1 + (a0 - a1) = a0 by abel] at this
    exact (mem_filter.1 this).2 (mem_filter.1 ha0).2
  have hKbot : K0 ≠ ⊥ := by
    intro hb; apply hH; rw [eq_bot_iff]; intro h hh
    have := hHK h hh; rw [hb] at this; exact this
  -- Kneser for `(A1, B)`
  have hkn := add_kneser A1 B
  have hstab : (A1 + B).addStab = fs K0 := by
    ext g; rw [mem_fs, hK0, mem_addStabSubgroup]
  rw [hstab] at hkn
  have hA1fix : A1 + fs K0 = A1 := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨a, ha, k, hk, rfl⟩ := mem_add.1 hz
      exact hA1K a ha k (mem_fs.1 hk)
    · exact subset_add_fs K0 A1
  rw [hA1fix] at hkn
  -- partial elements of `B`
  set Bp := fun b : G => B.filter (fun b' => b' - b ∈ K0) with hBp
  have hsubA : A1 + B ⊆ A + B := add_subset_add_right (filter_subset _ _)
  have hpart_out : ∀ b ∈ B, (∃ k ∈ K0, b + k ∉ B) → ∀ a ∈ A0, ∀ b' ∈ Bp b, a + b' ∉ A1 + B := by
    intro b hb ⟨k, hk, hbk⟩ a ha b' hb' hmem
    obtain ⟨hb'B, hb'b⟩ := mem_filter.1 hb'
    obtain ⟨c, hc', hcb⟩ := hnB _ hbk
    apply hcb
    rw [add_comm (b + k) c, add_comm B A]
    by_cases hcx : c - x0 ∈ H
    · have hg : (c - x0) - (a - x0) + (k - (b' - b)) ∈ K0 :=
        K0.add_mem (K0.sub_mem (hHK _ hcx) (hHK _ (mem_filter.1 ha).2)) (K0.sub_mem hk hb'b)
      have := memK.1 hg _ hmem
      rw [show a + b' + ((c - x0) - (a - x0) + (k - (b' - b))) = c + (b + k) by abel] at this
      exact hsubA this
    · have hc1 : c ∈ A1 := mem_filter.2 ⟨hc', hcx⟩
      have := add_mem_add (hA1K c hc1 k hk) hb
      rw [show c + k + b = c + (b + k) by abel] at this
      exact hsubA this
  have hpart_nf : ∀ b ∈ B, (∃ k ∈ K0, b + k ∉ B) →
      ∃ t ∈ A0 + Bp b, ∃ k ∈ K0, t + k ∉ A0 + Bp b := by
    intro b hb ⟨k, hk, hbk⟩
    obtain ⟨a0, ha0⟩ := id hA0ne
    by_contra hall
    push Not at hall
    obtain ⟨c, hc', hcb⟩ := hnB _ hbk
    apply hcb
    rw [add_comm (b + k) c, add_comm B A]
    by_cases hcx : c - x0 ∈ H
    · have hmem : a0 + b ∈ A0 + Bp b := add_mem_add ha0 (mem_filter.2 ⟨hb, by simp⟩)
      have := hall _ hmem ((c - x0) - (a0 - x0) + k)
        (K0.add_mem (K0.sub_mem (hHK _ hcx) (hHK _ (mem_filter.1 ha0).2)) hk)
      rw [show a0 + b + ((c - x0) - (a0 - x0) + k) = c + (b + k) by abel] at this
      exact add_subset_add (filter_subset _ _) (filter_subset _ _) this
    · have hc1 : c ∈ A1 := mem_filter.2 ⟨hc', hcx⟩
      have := add_mem_add (hA1K c hc1 k hk) hb
      rw [show c + k + b = c + (b + k) by abel] at this
      exact hsubA this
  -- two partial cosets are impossible
  have hone : ∀ b1 ∈ B, (∃ k ∈ K0, b1 + k ∉ B) → ∀ b2 ∈ B, (∃ k ∈ K0, b2 + k ∉ B) →
      b2 - b1 ∈ K0 := by
    intro b1 hb1 hp1 b2 hb2 hp2
    by_contra hne
    obtain ⟨a0, ha0⟩ := id hA0ne
    set B1 := Bp b1; set B2 := Bp b2
    have hB1ne : B1.Nonempty := ⟨b1, mem_filter.2 ⟨hb1, by simp⟩⟩
    have hB2ne : B2.Nonempty := ⟨b2, mem_filter.2 ⟨hb2, by simp⟩⟩
    have k1 := kneser_coset (K := K0) (c := a0 + b1) hA0ne hB1ne (by
      intro t ht; obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
      have h1 : u - a0 ∈ K0 := hHK _ (by
        have := H.sub_mem (mem_filter.1 hu).2 (mem_filter.1 ha0).2
        rwa [show u - x0 - (a0 - x0) = u - a0 by abel] at this)
      have := K0.add_mem h1 (mem_filter.1 hv).2
      rwa [show u - a0 + (v - b1) = u + v - (a0 + b1) by abel] at this) (hpart_nf b1 hb1 hp1)
    have k2 := kneser_coset (K := K0) (c := a0 + b2) hA0ne hB2ne (by
      intro t ht; obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ht
      have h1 : u - a0 ∈ K0 := hHK _ (by
        have := H.sub_mem (mem_filter.1 hu).2 (mem_filter.1 ha0).2
        rwa [show u - x0 - (a0 - x0) = u - a0 by abel] at this)
      have := K0.add_mem h1 (mem_filter.1 hv).2
      rwa [show u - a0 + (v - b2) = u + v - (a0 + b2) by abel] at this) (hpart_nf b2 hb2 hp2)
    -- `B + K0` contains the rest of `B` and the two full cosets
    set Br := B.filter (fun b => b - b1 ∉ K0 ∧ b - b2 ∉ K0) with hBr
    have hBK : Br.card + 2 * (fs K0).card ≤ (B + fs K0).card := by
      have hd1 : Disjoint Br (b1 +ᵥ fs K0) := by
        rw [disjoint_left]; intro z hz hz'
        obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hz'
        exact (mem_filter.1 hz).2.1 (by simpa using mem_fs.1 hg)
      have hd2 : Disjoint (Br ∪ (b1 +ᵥ fs K0)) (b2 +ᵥ fs K0) := by
        rw [disjoint_left]; intro z hz hz'
        obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hz'
        rcases mem_union.1 hz with hz | hz
        · exact (mem_filter.1 hz).2.2 (by simpa using mem_fs.1 hg)
        · obtain ⟨g', hg', e⟩ := mem_vadd_finset.1 hz
          apply hne
          have := K0.sub_mem (mem_fs.1 hg') (mem_fs.1 hg)
          rw [vadd_eq_add, vadd_eq_add] at e
          rwa [show g' - g = b2 - b1 by
            have : b1 + g' - g = b2 := by rw [e]; abel
            rw [← this]; abel] at this
      have hsub : Br ∪ (b1 +ᵥ fs K0) ∪ (b2 +ᵥ fs K0) ⊆ B + fs K0 := by
        intro z hz
        rcases mem_union.1 hz with hz | hz
        · rcases mem_union.1 hz with hz | hz
          · exact subset_add_fs K0 B (mem_filter.1 hz).1
          · obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hz
            exact mem_add.2 ⟨b1, hb1, g, hg, rfl⟩
        · obtain ⟨g, hg, rfl⟩ := mem_vadd_finset.1 hz
          exact mem_add.2 ⟨b2, hb2, g, hg, rfl⟩
      have := card_le_card hsub
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_vadd_finset,
        card_vadd_finset] at this
      omega
    -- `B` splits as `Br ∪ B1 ∪ B2`
    have hBsplit : B.card ≤ Br.card + B1.card + B2.card := by
      have : B ⊆ Br ∪ B1 ∪ B2 := by
        intro b hb
        by_cases h1 : b - b1 ∈ K0
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hb, h1⟩))
        · by_cases h2 : b - b2 ∈ K0
          · exact mem_union_right _ (mem_filter.2 ⟨hb, h2⟩)
          · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hb, h1, h2⟩))
      calc B.card ≤ (Br ∪ B1 ∪ B2).card := card_le_card this
        _ ≤ (Br ∪ B1).card + B2.card := card_union_le _ _
        _ ≤ Br.card + B1.card + B2.card := by have := card_union_le Br B1; omega
    -- `A + B` contains `A1 + B`, `A0 + B1`, `A0 + B2`, disjoint
    have hd1 : Disjoint (A1 + B) (A0 + B1) := by
      rw [disjoint_right]; intro z hz hz'
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
      exact hpart_out b1 hb1 hp1 u hu v hv hz'
    have hd2 : Disjoint (A1 + B ∪ (A0 + B1)) (A0 + B2) := by
      rw [disjoint_right]; intro z hz hz'
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
      rcases mem_union.1 hz' with hz' | hz'
      · exact hpart_out b2 hb2 hp2 u hu v hv hz'
      · obtain ⟨u', hu', v', hv', e⟩ := mem_add.1 hz'
        apply hne
        have h1 := (mem_filter.1 hv).2; have h2 := (mem_filter.1 hv').2
        have h3 := hHK _ (H.sub_mem (mem_filter.1 hu).2 (mem_filter.1 hu').2)
        have := K0.add_mem (K0.sub_mem (K0.add_mem h3 h1) h2) (K0.zero_mem)
        rwa [show u - x0 - (u' - x0) + (v - b2) - (v' - b1) + 0 = b1 - b2 + ((u + v) - (u' + v'))
          by abel, e, sub_self, add_zero, ← neg_sub, neg_mem_iff] at this
    have hsubS : A1 + B ∪ (A0 + B1) ∪ (A0 + B2) ⊆ A + B := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · rcases mem_union.1 hz with hz | hz
        · exact add_subset_add_right (filter_subset _ _) hz
        · exact add_subset_add (filter_subset _ _) (filter_subset _ _) hz
      · exact add_subset_add (filter_subset _ _) (filter_subset _ _) hz
    have hS := card_le_card hsubS
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hS
    have hAsplit : A.card = A1.card + A0.card := by
      rw [hA1, hA0, add_comm]
      exact (card_filter_add_card_filter_not (s := A) (p := fun a => a - x0 ∈ H)).symm
    have : 0 < A0.card := card_pos.2 hA0ne
    omega
  refine ⟨K0, hKbot, hKtop, ⟨x0, fun a ha hax k hk => ?_⟩, ?_⟩
  · have ha1' : a ∈ A1 := mem_filter.2 ⟨ha, fun h => hax (hHK _ h)⟩
    exact (mem_filter.1 (hA1K a ha1' k hk)).1
  · by_cases hex : ∃ b ∈ B, ∃ k ∈ K0, b + k ∉ B
    · obtain ⟨b1, hb1, hp1⟩ := hex
      refine ⟨b1, fun b hb hbb k hk => ?_⟩
      by_contra hn
      exact hbb (hone b1 hb1 hp1 b hb ⟨k, hk, hn⟩)
    · push Not at hex
      exact ⟨0, fun b hb _ k hk => hex b hb k hk⟩

end Reduce

end BridgePlan.Cited.G41
