import P.Bridge.Cited.G41L410c
import P.Bridge.Cited.G41CoreF

/-!
# Lemma 4.10 of the source (with Proposition 4.9): `L410Stmt`

* `prop49s`: Proposition 4.9 for a two-element first set, in coset form (either two pairs in different
  cosets with different partial sums — Case 1 — or the configuration of Case 2);
* `l410_max`: Lemma 4.10 for `P` the maximal `H`-periodic part of `A` and with the bound (30);
* `l410`: **`L410Stmt`**, by induction on `|G| − |H|` (if (30) fails, the stabilizer of `P + B` is larger
  than `H` and `P` grows to a periodic set for it).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio
open scoped Classical

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Proposition 4.9 with `|A| = 2`, coset form. `PB y`: `y` lies in a partial `B`-coset; `PS s`: `s` in a
partial `(A + B)`-coset (both invariant under `H`). -/
theorem prop49s {H : AddSubgroup G} {PB PS : G → Prop} {u v : G}
    (hPS : ∀ s s', s' - s ∈ H → PS s → PS s')
    (h1 : ∃ y, PB y ∧ PS (u + y)) (h2 : ∃ y, PB y ∧ PS (v + y))
    (hB : ∀ y, PB y → PS (u + y) ∨ PS (v + y))
    (hB2 : ∃ y y', PB y ∧ PB y' ∧ y' - y ∉ H)
    (hC : ∀ s, PS s → ∃ y, PB y ∧ (s - (u + y) ∈ H ∨ s - (v + y) ∈ H))
    (hC2 : ∃ s s', PS s ∧ PS s' ∧ s' - s ∉ H) :
    (∃ y y', PB y ∧ PB y' ∧ y' - y ∉ H ∧ PS (u + y) ∧ PS (v + y') ∧ v + y' - (u + y) ∉ H) ∨
    (∃ y1 y2, PB y1 ∧ PB y2 ∧ y2 - y1 ∉ H ∧ PS (u + y1) ∧ PS (u + y2) ∧ v + y1 - (u + y2) ∈ H) ∨
    (∃ y1 y2, PB y1 ∧ PB y2 ∧ y2 - y1 ∉ H ∧ PS (v + y1) ∧ PS (v + y2) ∧ u + y1 - (v + y2) ∈ H) := by
  have sub3 : ∀ {a b c : G}, b - a ∈ H → c - b ∈ H → c - a ∈ H := fun h1 h2 => by
    have := H.add_mem h1 h2; rwa [sub_add_sub_cancel'] at this
  have sym : ∀ {a b : G}, b - a ∈ H → a - b ∈ H := fun h => by
    have := H.neg_mem h; rwa [neg_sub] at this
  -- a pair in different `B`-cosets
  obtain ⟨y, y', hy1, hy2, hyy⟩ : ∃ y y', (PB y ∧ PS (u + y)) ∧ (PB y' ∧ PS (v + y')) ∧ y' - y ∉ H := by
    obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
    by_cases hpq : q - p ∈ H
    · obtain ⟨y0, y0', hb0, hb0', hne⟩ := hB2
      have : y0 - p ∉ H ∨ y0' - p ∉ H := by
        by_contra hn; push Not at hn
        exact hne (sub3 (sym hn.1) hn.2)
      obtain ⟨w, hw, hwp⟩ : ∃ w, PB w ∧ w - p ∉ H := by
        rcases this with h | h
        · exact ⟨y0, hb0, h⟩
        · exact ⟨y0', hb0', h⟩
      rcases hB w hw with h | h
      · exact ⟨w, q, ⟨hw, h⟩, hq, fun h' => hwp (sub3 hpq (sym h'))⟩
      · exact ⟨p, w, hp, ⟨hw, h⟩, hwp⟩
    · exact ⟨p, q, hp, hq, hpq⟩
  by_cases hcc : v + y' - (u + y) ∈ H
  · obtain ⟨s, s', hs, hs', hss⟩ := hC2
    obtain ⟨t, ht, htc⟩ : ∃ t, PS t ∧ t - (u + y) ∉ H := by
      by_cases h : s - (u + y) ∈ H
      · exact ⟨s', hs', fun h' => hss (sub3 (sym h) h')⟩
      · exact ⟨s, hs, h⟩
    obtain ⟨z, hz, hz'⟩ := hC t ht
    rcases hz' with hz' | hz'
    · have hPz : PS (u + z) := hPS t _ (sym hz') ht
      by_cases hzy : y' - z ∈ H
      · -- Case 2 for `(u, v)` with `y₁ = y'`, `y₂ = y`
        right; left
        refine ⟨y', y, hy2.1, hy1.1, fun h => hyy (sym h), hPS _ _ (by
          rw [show u + y' - (u + z) = y' - z by abel]; exact hzy) hPz, hy1.2, hcc⟩
      · left
        exact ⟨z, y', hz, hy2.1, hzy, hPz, hy2.2, fun h => htc (sub3 (sub3 hcc (sym h)) hz')⟩
    · have hPz : PS (v + z) := hPS t _ (sym hz') ht
      by_cases hzy : z - y ∈ H
      · -- Case 2 for `(v, u)` with `y₁ = y`, `y₂ = y'`
        right; right
        refine ⟨y, y', hy1.1, hy2.1, hyy, hPS _ _ (by
          rw [show v + y - (v + z) = y - z by abel]; exact sym hzy) hPz, hy2.2, sym hcc⟩
      · left
        refine ⟨y, z, hy1.1, hz, hzy, hy1.2, hPz, fun h => htc (sub3 h hz')⟩
  · left; exact ⟨y, y', hy1.1, hy2.1, hyy, hy1.2, hy2.2, hcc⟩

theorem sub_trans' {H : AddSubgroup G} {a b c : G} (h1 : b - a ∈ H) (h2 : c - b ∈ H) : c - a ∈ H := by
  have := H.add_mem h1 h2; rwa [sub_add_sub_cancel'] at this

theorem sub_symm' {H : AddSubgroup G} {a b : G} (h : b - a ∈ H) : a - b ∈ H := by
  have := H.neg_mem h; rwa [neg_sub] at this

theorem two_cosets {H : AddSubgroup G} {Q : G → Prop} {a b u v : G}
    (h : ∀ x, Q x → x - a ∈ H ∨ x - b ∈ H) (hu : Q u) (hv : Q v) (huv : v - u ∉ H) :
    ∀ x, Q x → x - u ∈ H ∨ x - v ∈ H := by
  intro x hx
  rcases h u hu with hua | hub <;> rcases h v hv with hva | hvb <;> rcases h x hx with hxa | hxb
  · exact absurd (sub_trans' (sub_symm' hua) hva) huv
  · exact absurd (sub_trans' (sub_symm' hua) hva) huv
  · exact Or.inl (sub_trans' (sub_symm' hua) hxa)
  · exact Or.inr (sub_trans' (sub_symm' hvb) hxb)
  · exact Or.inr (sub_trans' (sub_symm' hva) hxa)
  · exact Or.inl (sub_trans' (sub_symm' hub) hxb)
  · exact absurd (sub_trans' (sub_symm' hub) hvb) huv
  · exact absurd (sub_trans' (sub_symm' hub) hvb) huv

set_option maxHeartbeats 3200000 in
/-- **Lemma 4.10** for the maximal `H`-periodic part `P` of `A`, assuming the bound (30). -/
theorem l410_max {A B P : Finset G} {H : AddSubgroup G} {a1 a2 : G} (hcore : Core A B)
    (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card) (hH : H ≠ ⊥) (hPn : P.Nonempty) (hPA : P ⊆ A)
    (hP : ∀ x ∈ P, ∀ h ∈ H, x + h ∈ P) (hmax : ∀ x ∈ A, (∀ h ∈ H, x + h ∈ A) → x ∈ P)
    (hA : ∀ x ∈ A, x ∉ P → x - a1 ∈ H ∨ x - a2 ∈ H)
    (h30 : P.card + (B + fs H).card ≤ (P + B).card + (fs H).card) :
    E16 A B ∧ NS A ∧ NS B ∧ NS (A + B)ᶜ := by
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  obtain ⟨hgB, hqB, hgC, hqC, hC3, hG⟩ := core_facts hcore hA3 hB3
  set S := A + B with hSdef
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBn : B.Nonempty := card_pos.1 (by omega)
  have hSn : S.Nonempty := hAn.add hBn
  have htopF : H ≠ ⊤ := by
    intro ht
    have hPu : P = univ := univ_of_top hPn (by rw [← ht]; exact hP)
    obtain ⟨b, hb⟩ := hBn
    apply not_ape_univ hG
    have : S = univ := eq_univ_of_forall fun x => by
      have := add_mem_add (hPA (show x - b ∈ P by rw [hPu]; exact mem_univ _)) hb
      rwa [sub_add_cancel] at this
    rw [← this]; exact hap
  have hinc : ∀ {X : Finset G} {w : G}, Gen X → (∀ x ∈ X, x - w ∈ H) → False :=
    fun hg h => htopF (top_of_gen hg h)
  have hperF : (∀ s ∈ S, ∀ h ∈ H, s + h ∈ S) → False := fun h => hH (bot_of_ape hSn hap h)
  have hdP : ∀ x ∈ A, x ∉ P → ∀ p ∈ P, p - x ∉ H := by
    intro x hx hxP p hp hpx
    apply hxP; apply hmax x hx; intro h hh
    have := hPA (hP p hp (x - p + h) (H.add_mem (sub_symm' (by simpa using hpx)) hh))
    rwa [show p + (x - p + h) = x + h by abel] at this
  obtain ⟨u, hu, huP, v, hv, hvP, huv⟩ : ∃ u ∈ A, u ∉ P ∧ ∃ v ∈ A, v ∉ P ∧ v - u ∉ H := by
    by_contra hn; push Not at hn
    by_cases hex : ∃ u ∈ A, u ∉ P
    · obtain ⟨u, hu, huP⟩ := hex
      apply hqA; obtain ⟨p, hp⟩ := hPn
      refine ⟨H, hH, u, fun a ha hau h hh => ?_, p, hPA hp, fun h' => hdP u hu huP p hp h'⟩
      by_cases haP : a ∈ P
      · exact hPA (hP a haP h hh)
      · exact absurd (hn u hu huP a ha haP) hau
    · push Not at hex
      apply hperF; intro s hs h hh
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
      rw [show a + b + h = (a + h) + b by abel]
      exact add_mem_add (hPA (hP a (hex a ha) h hh)) hb
  have hA' : ∀ x ∈ A, x ∉ P → x - u ∈ H ∨ x - v ∈ H := fun x hx hxP =>
    two_cosets (Q := fun x => x ∈ A ∧ x ∉ P) (fun x hx => hA x hx.1 hx.2) ⟨hu, huP⟩ ⟨hv, hvP⟩ huv
      x ⟨hx, hxP⟩
  have hd1 : ∀ x ∈ P, x - u ∉ H := fun x hx h => hdP u hu huP x hx h
  have hd2 : ∀ x ∈ P, x - v ∉ H := fun x hx h => hdP v hv hvP x hx h
  -- partial cosets
  set PB : G → Prop := fun y => y ∈ B ∧ ∃ h ∈ H, y + h ∉ B
  set PS : G → Prop := fun s => (∃ h ∈ H, s + h ∈ S) ∧ ∃ h ∈ H, s + h ∉ S
  have hPS : ∀ s s', s' - s ∈ H → PS s → PS s' := by
    rintro s s' hss ⟨⟨h1, hh1, e1⟩, ⟨h2, hh2, e2⟩⟩
    refine ⟨⟨s - s' + h1, H.add_mem (sub_symm' hss) hh1, by rwa [show s' + (s - s' + h1) = s + h1 by abel]⟩,
      ⟨s - s' + h2, H.add_mem (sub_symm' hss) hh2, by rwa [show s' + (s - s' + h2) = s + h2 by abel]⟩⟩
  have hhole : ∀ x ∈ A, x ∉ P → ∃ y, PB y ∧ PS (x + y) := by
    intro x hx hxP
    obtain ⟨h0, hh0, hx0⟩ : ∃ h ∈ H, x + h ∉ A := by
      by_contra hn; push Not at hn; exact hxP (hmax x hx hn)
    obtain ⟨b, hb, hxb⟩ := hnA _ hx0
    refine ⟨b, ⟨hb, ?_⟩, ⟨0, H.zero_mem, by rw [add_zero]; exact add_mem_add hx hb⟩,
      ⟨h0, hh0, by rwa [show x + b + h0 = x + h0 + b by abel]⟩⟩
    by_contra hn; push Not at hn
    apply hxb; rw [show x + h0 + b = x + (b + h0) by abel]; exact add_mem_add hx (hn h0 hh0)
  have hB : ∀ y, PB y → PS (u + y) ∨ PS (v + y) := by
    rintro y ⟨hy, h0, hh0, hy0⟩
    obtain ⟨a, ha, hya0⟩ := hnB _ hy0
    have hya : y + h0 + a ∉ S := by rw [hSdef, add_comm A B]; exact hya0
    have haP : a ∉ P := fun haP => hya (by
      rw [show y + h0 + a = (a + h0) + y by abel]; exact add_mem_add (hPA (hP a haP h0 hh0)) hy)
    have key : ∀ w, a - w ∈ H → PS (w + y) := fun w hw =>
      ⟨⟨a - w, hw, by rw [show w + y + (a - w) = a + y by abel]; exact add_mem_add ha hy⟩,
        ⟨a - w + h0, H.add_mem hw hh0, by rwa [show w + y + (a - w + h0) = y + h0 + a by abel]⟩⟩
    rcases hA' a ha haP with h | h
    · exact Or.inl (key u h)
    · exact Or.inr (key v h)
  have hB2 : ∃ y y', PB y ∧ PB y' ∧ y' - y ∉ H := by
    by_contra hn; push Not at hn
    by_cases hex : ∃ y, PB y
    · obtain ⟨y0, hy0⟩ := hex
      by_cases hall : ∀ b ∈ B, b - y0 ∈ H
      · exact hinc hgB hall
      · push Not at hall
        obtain ⟨b, hb, hby⟩ := hall
        apply hqB
        refine ⟨H, hH, y0, fun b' hb' hby' h hh => ?_, b, hb, hby⟩
        by_contra hn'
        exact hby' (hn y0 b' hy0 ⟨hb', h, hh, hn'⟩)
    · push Not at hex
      apply hperF; intro s hs h hh
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
      have : b + h ∈ B := by
        by_contra hn'; exact hex b ⟨hb, h, hh, hn'⟩
      rw [show a + b + h = a + (b + h) by abel]; exact add_mem_add ha this
  have hC : ∀ s, PS s → ∃ y, PB y ∧ (s - (u + y) ∈ H ∨ s - (v + y) ∈ H) := by
    rintro s ⟨⟨h1, hh1, e1⟩, ⟨h2, hh2, e2⟩⟩
    obtain ⟨a, ha, b, hb, e⟩ := mem_add.1 e1
    have haP : a ∉ P := fun haP => e2 (by
      have := add_mem_add (hPA (hP a haP (h2 - h1) (H.sub_mem hh2 hh1))) hb
      rwa [show a + (h2 - h1) + b = s + h2 by rw [← sub_eq_zero]; rw [show a + (h2 - h1) + b - (s + h2) =
        a + b - (s + h1) by abel, e, sub_self]] at this)
    have hpb : PB b := ⟨hb, by
      by_contra hn; push Not at hn
      apply e2
      have := add_mem_add ha (hn (h2 - h1) (H.sub_mem hh2 hh1))
      rwa [show a + (b + (h2 - h1)) = s + h2 by rw [← sub_eq_zero]; rw [show a + (b + (h2 - h1)) - (s + h2) =
        a + b - (s + h1) by abel, e, sub_self]] at this⟩
    refine ⟨b, hpb, ?_⟩
    rcases hA' a ha haP with h | h
    · left; have := H.sub_mem h hh1
      rwa [show a - u - h1 = s - (u + b) by rw [← sub_eq_zero]; rw [show a - u - h1 - (s - (u + b)) =
        a + b - (s + h1) by abel, e, sub_self]] at this
    · right; have := H.sub_mem h hh1
      rwa [show a - v - h1 = s - (v + b) by rw [← sub_eq_zero]; rw [show a - v - h1 - (s - (v + b)) =
        a + b - (s + h1) by abel, e, sub_self]] at this
  have hC2 : ∃ s s', PS s ∧ PS s' ∧ s' - s ∉ H := by
    by_contra hn; push Not at hn
    by_cases hex : ∃ s, PS s
    · obtain ⟨s0, hs0⟩ := hex
      have hq : QStab H Sᶜ := by
        refine ⟨s0, fun z hz hzs h hh => ?_⟩
        rw [mem_compl] at hz ⊢; intro hzh
        exact hzs (hn s0 z hs0 ⟨⟨h, hh, hzh⟩, ⟨0, H.zero_mem, by rwa [add_zero]⟩⟩)
      obtain ⟨w, hw⟩ := inCoset_of_notqp hH hq hqC
      exact hinc hgC hw
    · push Not at hex
      apply hperF; intro s hs h hh
      by_contra hn'
      exact hex s ⟨⟨0, H.zero_mem, by rwa [add_zero]⟩, ⟨h, hh, hn'⟩⟩
  rcases prop49s (H := H) hPS (hhole u hu huP) (hhole v hv hvP) hB hB2 hC hC2 with
    ⟨y, y', ⟨hy, -⟩, ⟨hy', -⟩, hyy, ⟨-, hp1⟩, ⟨-, hp2⟩, hcc⟩ |
    ⟨y1, y2, ⟨hy1, -⟩, ⟨hy2, -⟩, hyy, ⟨-, hp1⟩, ⟨-, hp2⟩, hcc⟩ |
    ⟨y1, y2, ⟨hy1, -⟩, ⟨hy2, -⟩, hyy, ⟨-, hp1⟩, ⟨-, hp2⟩, hcc⟩
  · exact (l410_case1 hc hap hdp hH hP hPA hA' hd1 hd2 huv hu hv h30 hy hy' hyy hp1 hp2 hcc).elim
  · exact l410_case2 hc hap hdp hH hP hPA hA' hd1 hd2 huv hu hv h30 hy1 hy2 hyy hp1 hp2 hcc
  · exact l410_case2 hc hap hdp hH hP hPA (fun x hx hxP => (hA' x hx hxP).symm) hd2 hd1
      (fun h => huv (sub_symm' h)) hv hu h30 hy1 hy2 hyy hp1 hp2 hcc

set_option maxHeartbeats 1600000 in
/-- Lemma 4.10 for any periodic part, by induction on `|G| − |H|`. -/
theorem l410_gen {A B : Finset G} (hcore : Core A B) (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card) :
    ∀ (n : ℕ) (H : AddSubgroup G) (P : Finset G) (a1 a2 : G), Fintype.card G - (fs H).card = n →
      H ≠ ⊥ → P.Nonempty → P ⊆ A → (∀ x ∈ P, ∀ h ∈ H, x + h ∈ P) →
      (∀ x ∈ A, x ∉ P → x - a1 ∈ H ∨ x - a2 ∈ H) → E16 A B ∧ NS A ∧ NS B ∧ NS (A + B)ᶜ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H P a1 a2 hn hH hPn hPA hP hA
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  set P' := A.filter (fun x => ∀ h ∈ H, x + h ∈ A) with hP'def
  have hPP' : P ⊆ P' := fun x hx => mem_filter.2 ⟨hPA hx, fun h hh => hPA (hP x hx h hh)⟩
  have hP'A : P' ⊆ A := filter_subset _ _
  have hP'p : ∀ x ∈ P', ∀ h ∈ H, x + h ∈ P' := by
    intro x hx h hh
    obtain ⟨hxA, hx'⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨hx' h hh, fun h' hh' => ?_⟩
    rw [add_assoc]; exact hx' _ (H.add_mem hh hh')
  have hP'max : ∀ x ∈ A, (∀ h ∈ H, x + h ∈ A) → x ∈ P' := fun x hx h => mem_filter.2 ⟨hx, h⟩
  have hP'n : P'.Nonempty := hPn.mono hPP'
  have hA' : ∀ x ∈ A, x ∉ P' → x - a1 ∈ H ∨ x - a2 ∈ H := fun x hx hxP => hA x hx (fun h => hxP (hPP' h))
  have hBn : B.Nonempty := card_pos.1 (by omega)
  have hT : (P' + B).Nonempty := hP'n.add hBn
  set K := (P' + B).addStab
  have hHK : fs H ⊆ K := by
    intro h hh
    rw [mem_addStab' hT]; intro t ht
    rw [add_comm h t]; exact per_add hP'p t ht h (mem_fs.1 hh)
  have kn : (P' + K).card + (B + K).card ≤ (P' + B).card + K.card := add_kneser P' B
  have hP'fix : P' + fs H = P' := by
    apply Subset.antisymm _ (subset_add_fs H P')
    intro z hz; obtain ⟨x, hx, h, hh, rfl⟩ := mem_add.1 hz; exact hP'p x hx h (mem_fs.1 hh)
  by_cases hKH : K.card ≤ (fs H).card
  · have hKe : K = fs H := (eq_of_subset_of_card_le hHK hKH).symm
    rw [hKe, hP'fix] at kn
    exact l410_max hcore hA3 hB3 hH hP'n hP'A hP'p hP'max hA' kn
  · push Not at hKH
    set K0 := (P' + B).addStabSubgroup hT
    have hfsK : fs K0 = K := by ext g; rw [mem_fs, mem_addStabSubgroup]
    have hHK0 : ∀ h ∈ H, h ∈ K0 := fun h hh => by
      rw [mem_addStabSubgroup]; exact hHK (mem_fs.2 hh)
    have hK0 : K0 ≠ ⊥ := by
      intro hb; apply hH; rw [eq_bot_iff]; intro h hh; have := hHK0 h hh; rw [hb] at this; exact this
    have hQA : P' + K ⊆ A := by
      intro x hx
      obtain ⟨p, hp, k, hk, rfl⟩ := mem_add.1 hx
      by_contra hxA
      obtain ⟨b, hb, hxb⟩ := hnA _ hxA
      apply hxb
      have : k + (p + b) ∈ P' + B := (mem_addStab' hT).1 hk _ (add_mem_add hp hb)
      rw [show p + k + b = k + (p + b) by abel]
      exact add_subset_add_right hP'A this
    have hKcard : K.card ≤ Fintype.card G := card_le_univ _
    refine ih (Fintype.card G - K.card) (by omega) K0 (P' + K) a1 a2 (by rw [hfsK]) hK0
      (hP'n.add (addStab_nonempty hT)) hQA ?_ ?_
    · intro x hx k hk
      obtain ⟨p, hp, k', hk', rfl⟩ := mem_add.1 hx
      rw [mem_addStabSubgroup] at hk
      exact mem_add.2 ⟨p, hp, k' + k, add_mem_addStab hT hk' hk, by abel⟩
    · intro x hx hxQ
      have hxP' : x ∉ P' := fun h => hxQ (subset_add_addStab hT h)
      rcases hA' x hx hxP' with h | h
      · exact Or.inl (hHK0 _ h)
      · exact Or.inr (hHK0 _ h)

/-- **Lemma 4.10** (with Proposition 4.9). -/
theorem l410 : L410Stmt := by
  intro G _ _ _ A B P H a1 a2 hcore hA3 hB3 hH hPn hPA hP hA
  obtain ⟨h1, h2, h3, -⟩ := l410_gen hcore hA3 hB3 _ H P a1 a2 rfl hH hPn hPA hP hA
  exact ⟨h1, h2, h3⟩

/-- Lemma 4.10, the complement of the sum (part of the source's conclusion "all six sets"). -/
theorem l410c : L410CStmt := by
  intro G _ _ _ A B P H a1 a2 hcore hA3 hB3 hH hPn hPA hP hA
  exact (l410_gen hcore hA3 hB3 _ H P a1 a2 rfl hH hPn hPA hP hA).2.2.2

end BridgePlan.Cited.G41
