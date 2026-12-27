import P.Bridge.Cited.G41Tools

/-!
# Grynkiewicz's Theorem 4.1: facts in a core pair without (16)

`facts` (source p. 33): for a core pair with admissible sizes and without (16): `A`, `B`, `(A + B)ᶜ` are
not near-structured, `d⊆(Aᶜ, P), d⊆(Bᶜ, P) ≥ 3`, `A + B` is not quasi-periodic, and
`|N₁ᵃ(B, A)| ≤ 1`, `|N₁ᵇ(A, B)| ≤ 1` for all `a ∈ A`, `b ∈ B` (`nu_le`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 1600000 in
/-- `|N₁ᵃ(B, A)| ≤ 1` unless `B` is near-structured. -/
theorem nu_le {A B : Finset G} (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B))
    (hnA : NonExt A B) (hqA : ¬ QP A) (hgB : Gen B) (hA3 : 3 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hC3 : 3 ≤ (A + B)ᶜ.card) (hnsB : ¬ NS B) : ∀ a ∈ A, NU A B a ≤ 1 := by
  intro a ha
  by_contra hlt; push Not at hlt
  set U := B.filter (fun b => ∀ a' ∈ A, ∀ b' ∈ B, a' + b' = a + b → a' = a) with hU
  have hUc : U.card = NU A B a := rfl
  set A' := A.erase a
  have hA'c : A'.card + 1 = A.card := card_erase_add_one ha
  have hBn : B.Nonempty := card_pos.1 (by omega)
  have hA'n : A'.Nonempty := card_pos.1 (by omega)
  have hsub : A' + B ⊆ (A + B) \ U.image (a + ·) := by
    intro z hz
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_add.1 hz
    refine mem_sdiff.2 ⟨add_mem_add (mem_of_mem_erase hx) hb, fun hm => ?_⟩
    obtain ⟨b', hb', e⟩ := mem_image.1 hm
    exact ne_of_mem_erase hx ((mem_filter.1 hb').2 x (mem_of_mem_erase hx) b hb e.symm)
  have hUsub : U.image (a + ·) ⊆ A + B := fun z hz => by
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hz; exact add_mem_add ha (mem_filter.1 hb).1
  have hcard : (A' + B).card + 2 ≤ (A + B).card := by
    have := card_le_card hsub
    rw [card_sdiff_of_subset hUsub, card_image_of_injective _ (add_right_injective a)] at this
    have := card_le_univ (A + B); omega
  have hCc : (A + B)ᶜ.card = Fintype.card G - (A + B).card := card_compl _
  have hSle : (A + B).card ≤ Fintype.card G := card_le_univ _
  by_cases hper : Ape (A' + B)
  · have hk := kneser_ape hA'n hBn hper
    obtain ⟨b0, hb0⟩ := hBn
    exact hnsB (ns_of_crit (X := A') (Y := B) (y0 := b0) (insert_eq_of_mem hb0).symm (by omega)
      hB2 (by omega) (by omega) hper hgB)
  · unfold Ape at hper; push Not at hper
    obtain ⟨k, hk, hk0⟩ := hper
    have hT : (A' + B).Nonempty := hA'n.add hBn
    set H := (A' + B).addStabSubgroup hT
    have hA'per : ∀ x ∈ A', ∀ h ∈ H, x + h ∈ A' := by
      intro x hx h hh
      rw [mem_addStabSubgroup] at hh
      have hin : ∀ b ∈ B, x + h + b ∈ A' + B := fun b hb => by
        have := (mem_addStab' hT).1 hh _ (add_mem_add hx hb)
        rwa [show h + (x + b) = x + h + b by abel] at this
      have hxA : x + h ∈ A := by
        by_contra hn
        obtain ⟨b, hb, hxb⟩ := hnA _ hn
        exact hxb (add_subset_add_right (erase_subset a A) (hin b hb))
      refine mem_erase.2 ⟨fun he => ?_, hxA⟩
      obtain ⟨b, hbU⟩ : U.Nonempty := card_pos.1 (by omega)
      have := hin b (mem_filter.1 hbU).1
      rw [he] at this
      obtain ⟨a', ha', b', hb', e⟩ := mem_add.1 this
      exact ne_of_mem_erase ha' ((mem_filter.1 hbU).2 a' (mem_of_mem_erase ha') b' hb' e)
    apply hqA
    obtain ⟨x, hx⟩ := hA'n
    have hH : H ≠ ⊥ := by
      intro hb; apply hk0
      have : k ∈ H := (mem_addStabSubgroup hT).2 hk
      rw [hb] at this; exact this
    refine ⟨H, hH, a, fun y hy hya h hh => ?_, x, mem_of_mem_erase hx, fun hxa => ?_⟩
    · have hy' : y ∈ A' := mem_erase.2 ⟨fun e => hya (by rw [e, sub_self]; exact H.zero_mem), hy⟩
      exact mem_of_mem_erase (hA'per y hy' h hh)
    · have := hA'per x hx (a - x) (by have := H.neg_mem hxa; rwa [neg_sub] at this)
      rw [show x + (a - x) = a by abel] at this
      exact (notMem_erase a A) this

set_option maxHeartbeats 1600000 in
/-- **Facts** of a core pair without (16) (source p. 33). -/
theorem facts (hL : LstarStmt) (h410 : L410Stmt) {A B : Finset G} (hcore : Core A B) (hadm : Adm A B)
    (hn : ¬ E16 A B) :
    ¬ NS A ∧ ¬ NS B ∧ DP3 Aᶜ ∧ DP3 Bᶜ ∧ ¬ NS (A + B)ᶜ ∧ ¬ QP (A + B) ∧
      (∀ a ∈ A, NU A B a ≤ 1) ∧ (∀ b ∈ B, NU B A b ≤ 1) := by
  obtain ⟨hA3, hB3, hC3, -⟩ := id hadm
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  obtain ⟨hgB, hqB, hgC, hqC, -, hG⟩ := core_facts hcore hA3 hB3
  have hcs := core_swap hcore hA3 hB3
  have hnsA : ¬ NS A := fun h => hn (hL G A B hcore hadm h).1
  have hnsB : ¬ NS B := fun h => hn (e16_symm (hL G B A hcs (adm_swap hadm) h).1)
  have hdA : DP3 Aᶜ := by
    by_contra hd
    obtain ⟨P, H, a1, a2, hH, hPn, hPA, hP, hcov⟩ := l410_shape hd hA3
    exact hn (h410 G A B P H a1 a2 hcore hA3 hB3 hH hPn hPA hP hcov).1
  have hdB : DP3 Bᶜ := by
    by_contra hd
    obtain ⟨P, H, a1, a2, hH, hPn, hPB, hP, hcov⟩ := l410_shape hd hB3
    exact hn (e16_symm (h410 G B A P H a1 a2 hcs hB3 hA3 hH hPn hPB hP hcov).1)
  have hnsC : ¬ NS (A + B)ᶜ := by
    intro h
    obtain ⟨hcd, -⟩ := core_dual hcore hA3 hB3 hdB
    have hcd' := core_swap hcd (by rw [card_neg']; exact hA3) hC3
    have had := adm_swap (adm_dual hc hap hnA hnB hadm)
    have := (hL G _ _ hcd' had h).2
    exact hnsA (ns_neg_iff.1 this)
  have hqS : ¬ QP (A + B) := by
    rintro ⟨H, hH, x0, hfull, a, ha, hax⟩
    have hq : QStab H (A + B)ᶜ := by
      refine ⟨x0, fun z hz hzx h hh => ?_⟩
      rw [mem_compl] at hz ⊢; intro hzh
      apply hz
      have := hfull _ hzh (by
        intro h'; apply hzx; have := H.sub_mem h' hh
        rwa [show z + h - x0 - h = z - x0 by abel] at this) (-h) (H.neg_mem hh)
      rwa [add_neg_cancel_right] at this
    obtain ⟨w, hw⟩ := inCoset_of_notqp hH hq hqC
    have := top_of_gen hgC hw
    exact hax (by rw [this]; trivial)
  refine ⟨hnsA, hnsB, hdA, hdB, hnsC, hqS, ?_, ?_⟩
  · exact nu_le hc hap hnA hqA hgB hA3 (by omega) hC3 hnsB
  · exact nu_le (by rw [add_comm]; omega) (by rwa [add_comm]) hnB hqB hgA hB3 (by omega)
      (by rwa [add_comm]) hnsA

end BridgePlan.Cited.G41
