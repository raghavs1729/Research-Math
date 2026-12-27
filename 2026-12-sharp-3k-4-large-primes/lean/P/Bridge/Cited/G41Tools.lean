import P.Bridge.Cited.G41L410

/-!
# Grynkiewicz's Theorem 4.1: transfer tools

* `ns_of_crit`: in a critical pair with aperiodic sum (not too large), a generating set `Y` with
  `Y' = Y ∪ {y₀}` as one side is near-structured (Kemperman's theorem, `pair_structure`);
* `ns_of_e16'`: step T3 with `d⊆(A + B, P) ≥ 2` and `|(A + B)ᶜ| ≥ 3` in place of `DP3`;
* `l410_shape`: `d⊆(Yᶜ, P) ≤ 2` puts `Y` in the shape of Lemma 4.10;
* `lstar`: **`LstarStmt`** from `L411Stmt`, `L412Stmt`, `L414Stmt`;
* `core_swap`, `core_dual`: the pairs `(B, A)` and `(−A, (A + B)ᶜ)` of a core pair;
* `cor43`: (16) for a core pair gives `NS (A + B)ᶜ` (part of Corollary 4.3).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A side of a critical pair, up to one point, is near-structured when it generates. -/
theorem ns_of_crit {X Y Y' : Finset G} {y0 : G} (hY' : Y' = insert y0 Y) (hX2 : 2 ≤ X.card)
    (hY2 : 2 ≤ Y'.card) (hcr : (X + Y').card + 1 = X.card + Y'.card)
    (hG : (X + Y').card + 2 ≤ Fintype.card G) (hap : Ape (X + Y')) (hgY : Gen Y) : NS Y := by
  rcases pair_structure hX2 hY2 hcr hG hap with ⟨H, hH0, hHt, -, hqY⟩ | ⟨N, i, φ, x, y, hφ, -, hI⟩
  · obtain ⟨w, hw⟩ := hqY
    by_cases hex : ∃ a ∈ Y', a - w ∉ H
    · obtain ⟨a, ha, haw⟩ := hex
      exact ⟨y0, Or.inl ⟨H, hH0, w, by rw [← hY']; exact hw, a, by rw [← hY']; exact ha, haw⟩⟩
    · push Not at hex
      exact absurd (top_of_gen hgY (w := w) fun a ha => hex a (by rw [hY']; exact mem_insert_of_mem ha))
        hHt
  · exact ⟨y0, Or.inr ⟨N, i, φ, y, hφ, by rw [← hY']; exact hI⟩⟩

theorem ns_of_crit' {X Y X' : Finset G} {x0 : G} (hX' : X' = insert x0 X) (hX2 : 2 ≤ X'.card)
    (hY2 : 2 ≤ Y.card) (hcr : (X' + Y).card + 1 = X'.card + Y.card)
    (hG : (X' + Y).card + 2 ≤ Fintype.card G) (hap : Ape (X' + Y)) (hgX : Gen X) : NS X :=
  ns_of_crit hX' hY2 hX2 (by rw [add_comm Y X']; omega) (by rw [add_comm Y X']; omega)
    (by rw [add_comm Y X']; exact hap) hgX

theorem dp3_one {S : Finset G} (h : DP3 S) : ∀ γ, Ape (insert γ S) := fun γ =>
  h _ (subset_insert _ _) (by
    have := card_le_card (show insert γ S \ S ⊆ {γ} from fun z hz => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
      rcases mem_insert.1 h1 with rfl | h1
      · exact mem_singleton_self _
      · exact absurd h1 h2)
    rw [card_singleton] at this; omega)

/-- **Step T3**, with `d⊆(A + B, P) ≥ 2` and `|(A + B)ᶜ| ≥ 3`. -/
theorem ns_of_e16' {A B : Finset G} (hc : (A + B).card = A.card + B.card) (hnA : NonExt A B)
    (hnB : NonExt B A) (hgA : Gen A) (hd1 : ∀ γ, Ape (insert γ (A + B)))
    (hC3 : 3 ≤ (A + B)ᶜ.card) (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card) (h16 : E16 A B) : NS A := by
  obtain ⟨α, β, e⟩ := h16
  have hS : A + B ⊆ insert α A + insert β B := add_subset_add (subset_insert _ _) (subset_insert _ _)
  have hCc : (A + B)ᶜ.card = Fintype.card G - (A + B).card := card_compl _
  have hSle : (A + B).card ≤ Fintype.card G := card_le_univ _
  have hαA : α ∉ A := by
    intro hα
    rw [insert_eq_of_mem hα] at e hS
    by_cases hβ : β ∈ B
    · rw [insert_eq_of_mem hβ] at e; omega
    · rw [card_insert_of_notMem hβ] at e
      have heq : A + insert β B = A + B := (eq_of_subset_of_card_le hS (by omega)).symm
      obtain ⟨a, ha, hab⟩ := hnB β hβ
      apply hab; rw [add_comm B A, ← heq, add_comm β a]
      exact add_mem_add ha (mem_insert_self _ _)
  have hβB : β ∉ B := by
    intro hβ
    rw [insert_eq_of_mem hβ] at e hS
    rw [card_insert_of_notMem hαA] at e
    have heq : insert α A + B = A + B := (eq_of_subset_of_card_le hS (by omega)).symm
    obtain ⟨b, hb, hab⟩ := hnA α hαA
    apply hab; rw [← heq]
    exact add_mem_add (mem_insert_self _ _) hb
  rw [card_insert_of_notMem hαA, card_insert_of_notMem hβB] at e
  have hT1 : (insert α A + insert β B).card = (A + B).card + 1 := by omega
  obtain ⟨γ, hγ⟩ : ∃ γ, insert α A + insert β B = insert γ (A + B) := by
    obtain ⟨γ, hγ⟩ := card_eq_one.1 (show ((insert α A + insert β B) \ (A + B)).card = 1 by
      rw [card_sdiff_of_subset hS]; omega)
    refine ⟨γ, ?_⟩
    rw [← union_sdiff_of_subset hS, hγ, union_comm, ← insert_eq]
  refine ns_of_crit' (X' := insert α A) (Y := insert β B) rfl ?_ ?_
    (by rw [card_insert_of_notMem hαA, card_insert_of_notMem hβB]; omega) (by rw [hT1]; omega) ?_ hgA
  · rw [card_insert_of_notMem hαA]; omega
  · rw [card_insert_of_notMem hβB]; omega
  · rw [hγ]; exact hd1 γ

/-- `d⊆(Yᶜ, P) ≤ 2` gives the shape of Lemma 4.10 for `Y`. -/
theorem l410_shape {Y : Finset G} (hd : ¬ DP3 Yᶜ) (hY3 : 3 ≤ Y.card) :
    ∃ (P : Finset G) (H : AddSubgroup G) (a1 a2 : G), H ≠ ⊥ ∧ P.Nonempty ∧ P ⊆ Y ∧
      (∀ x ∈ P, ∀ h ∈ H, x + h ∈ P) ∧ (∀ x ∈ Y, x ∉ P → x - a1 ∈ H ∨ x - a2 ∈ H) := by
  unfold DP3 at hd; push Not at hd
  obtain ⟨T, hYT, hT2, hTa⟩ := hd
  unfold Ape at hTa; push Not at hTa
  obtain ⟨g, hg, hg0⟩ := hTa
  have hTn : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · rw [h] at hg; simp at hg
    · exact h
  set H := T.addStabSubgroup hTn
  have hHb : H ≠ ⊥ := by
    intro hb; apply hg0
    have : g ∈ H := (mem_addStabSubgroup hTn).2 hg
    rw [hb] at this; exact this
  obtain ⟨a1, a2, h12⟩ : ∃ a1 a2 : G, T \ Yᶜ ⊆ {a1, a2} := by
    rcases Nat.lt_or_ge (T \ Yᶜ).card 2 with h | h
    · rcases Nat.lt_or_ge (T \ Yᶜ).card 1 with h' | h'
      · have : T \ Yᶜ = ∅ := card_eq_zero.1 (by omega)
        exact ⟨0, 0, by rw [this]; exact empty_subset _⟩
      · obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : (T \ Yᶜ).card = 1)
        exact ⟨a, a, by rw [ha]; intro z hz; simp [mem_singleton.1 hz]⟩
    · obtain ⟨a, b, -, hab⟩ := card_eq_two.1 (by omega : (T \ Yᶜ).card = 2)
      exact ⟨a, b, by rw [hab]⟩
  have hPY : Tᶜ ⊆ Y := fun z hz => by
    by_contra h; exact mem_compl.1 hz (hYT (mem_compl.2 h))
  refine ⟨Tᶜ, H, a1, a2, hHb, ?_, hPY, ?_, ?_⟩
  · by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have : Y ⊆ T \ Yᶜ := fun z hz => mem_sdiff.2 ⟨by
      by_contra h; have : z ∈ Tᶜ := mem_compl.2 h; rw [hn] at this; simp at this,
      fun h => mem_compl.1 h hz⟩
    have := card_le_card this; omega
  · intro x hx h hh
    rw [mem_compl] at hx ⊢; intro hxh
    apply hx
    have := (mem_addStab' hTn).1 (neg_mem_addStab hTn ((mem_addStabSubgroup hTn).1 hh)) _ hxh
    rwa [show -h + (x + h) = x by abel] at this
  · intro x hx hxP
    have hxT : x ∈ T \ Yᶜ := mem_sdiff.2 ⟨by simpa using hxP, fun h => mem_compl.1 h hx⟩
    rcases mem_insert.1 (h12 hxT) with rfl | h
    · left; simp
    · rw [mem_singleton.1 h]; right; simp

/-! ### Core pairs: swap and duality -/

theorem core_swap {A B : Finset G} (h : Core A B) (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card) : Core B A := by
  obtain ⟨hgB, hqB, -⟩ := core_facts h hA3 hB3
  obtain ⟨hc, hap, hnA, hnB, -, -, hdp⟩ := h
  exact ⟨by rw [add_comm]; omega, by rwa [add_comm], hnB, hnA, hgB, hqB, by rwa [add_comm]⟩

theorem adm_swap {A B : Finset G} (h : Adm A B) : Adm B A := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h2, h1, by rwa [add_comm], fun e => h4 ⟨e.2, e.1⟩, ?_, ?_⟩ <;> rw [add_comm] <;> tauto

theorem compl_sum_dual {A B : Finset G} (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B))
    (hnA : NonExt A B) (hnB : NonExt B A) (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : (A + B)ᶜ.Nonempty) : -A + (A + B)ᶜ = Bᶜ := (dual_pair hc hap hnA hnB hA hB hC).1

/-- The dual pair `(−A, (A + B)ᶜ)` is a core pair when `d⊆(Bᶜ, P) ≥ 3`. -/
theorem core_dual {A B : Finset G} (h : Core A B) (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card)
    (hdB : DP3 Bᶜ) : Core (-A) (A + B)ᶜ ∧ (-A + (A + B)ᶜ) = Bᶜ := by
  obtain ⟨-, -, -, -, hC3, -⟩ := core_facts h hA3 hB3
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := h
  have hA : A.Nonempty := card_pos.1 (by omega)
  have hB : B.Nonempty := card_pos.1 (by omega)
  have hC : (A + B)ᶜ.Nonempty := card_pos.1 (by omega)
  obtain ⟨e1, hc', hap', hnA', hnB', -⟩ := dual_pair hc hap hnA hnB hA hB hC
  refine ⟨⟨hc', hap', hnA', hnB', ?_, ?_, by rw [e1]; exact hdB⟩, e1⟩
  · unfold Gen; rw [clo_neg]; exact hgA
  · rwa [qp_neg_iff]

theorem adm_dual {A B : Finset G} (hc : (A + B).card = A.card + B.card) (hap : Ape (A + B))
    (hnA : NonExt A B) (hnB : NonExt B A) (h : Adm A B) : Adm (-A) (A + B)ᶜ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hA : A.Nonempty := card_pos.1 (by omega)
  have hB : B.Nonempty := card_pos.1 (by omega)
  have hC : (A + B)ᶜ.Nonempty := card_pos.1 (by omega)
  have e1 := compl_sum_dual hc hap hnA hnB hA hB hC
  have hBB : (-A + (A + B)ᶜ)ᶜ.card = B.card := by rw [e1, compl_compl]
  have hn : (-A).card = A.card := card_neg' A
  refine ⟨by omega, h3, by omega, fun e => h5 ⟨by omega, e.2⟩, fun e => h4 ⟨by omega, by omega⟩,
    fun e => h6 ⟨by omega, e.1⟩⟩

/-! ### L\* and Corollary 4.3 -/

/-- **L\***. -/
theorem lstar (h411 : L411Stmt) (h412 : L412Stmt) (h414 : L414Stmt) : LstarStmt := by
  intro G _ _ _ A B hcore hadm hns
  obtain ⟨x, hx⟩ := hns
  obtain ⟨hA3, hB3, -, h4, -, -⟩ := id hadm
  rcases hx with hq | hap
  · exact h411 G A B x hcore hA3 hB3 (by omega) hq
  · by_cases hxA : x ∈ A
    · rw [insert_eq_of_mem hxA] at hap
      exact h412 G A B hcore hA3 hB3 hap
    · exact h414 G A B x hcore hadm hxA hap

/-- **Corollary 4.3** (complement part): (16) for a core pair gives `NS (A + B)ᶜ`. -/
theorem cor43 (hL : LstarStmt) (hC : L410CStmt) {A B : Finset G} (hcore : Core A B) (hadm : Adm A B)
    (h16 : E16 A B) : NS (A + B)ᶜ := by
  obtain ⟨hA3, hB3, hC3, -⟩ := id hadm
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  have hNA : NS A := ns_of_e16' hc hnA hnB hgA (dp3_one hdp) hC3 (by omega) (by omega) h16
  by_cases hdB : DP3 Bᶜ
  · obtain ⟨hcd, e1⟩ := core_dual hcore hA3 hB3 hdB
    have := (hL G (-A) (A + B)ᶜ hcd (adm_dual hc hap hnA hnB hadm) (ns_neg hNA)).2
    exact this
  · obtain ⟨P, H, a1, a2, hH, hPn, hPB, hP, hcov⟩ := l410_shape hdB hB3
    have := hC G B A P H a1 a2 (core_swap hcore hA3 hB3) hB3 hA3 hH hPn hPB hP hcov
    rwa [add_comm] at this

end BridgePlan.Cited.G41
