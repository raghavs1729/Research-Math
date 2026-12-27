import P.Bridge.Cited.G41L412

/-!
# Grynkiewicz's Theorem 4.1: Lemma 4.13 (`L413Stmt`)

Source: arXiv:0710.1041v1, Lemma 4.13 (p. 26). Under `Core A B`, `|A| ≥ 4`, `|B| ≥ 3`, `c_d(A) = 2`:
either `c_d(B), c_d(A + B) ≤ 2`, or (16) and `NS B`.

Proof (the source's, with `C = A + B`): by Proposition 2.4, `−B + Cᶜ = Aᶜ`; `c_d(Aᶜ) = c_d(A) = 2`.
* If `Aᶜ + {0, d}` is periodic, `A` is its complement (a periodic set) plus the two points of
  `(Aᶜ + {0, d}) \ Aᶜ`: Lemma 4.10 gives (16) and `NS B`. (The source passes through `d⊆(A, QP) = 1` and
  Lemma 4.11; `L410Stmt` already has the conclusion.)
* Otherwise, if `c_d(B) ≥ 3`, Kneser makes `(−B + {0, d}, Cᶜ)` critical (`step_ap`); Kemperman's theorem
  (`pair_structure`, `|A| ≥ 4` excludes type (IV)) gives either a proper quasi-period of `Cᶜ`, impossible as
  `Cᶜ` is generating and not quasi-periodic (Lemma 4.8 for the dual pair), or `Cᶜ` an arithmetic
  progression; then `Aᶜ = Cᶜ + (−B)` is one (`ap_add`, from Lemma 4.12's core), so `A` is one
  (`ap_compl`) and Lemma 4.12 applies to `(A, B)`. (The source derives a contradiction from the hole
  counts here; reaching (16) directly is shorter.)
* If `c_d(C) = c_d(Cᶜ) ≥ 3`, the same with `B` and `Cᶜ` exchanged makes `−B`, hence `B`, a progression, and
  Lemma 4.12 applies to `(B, A)`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem mem_vadd' {d z : G} {X : Finset G} : z ∈ d +ᵥ X ↔ z - d ∈ X := by
  rw [mem_vadd_finset]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa [vadd_eq_add] using hx
  · intro h; exact ⟨z - d, h, by simp [vadd_eq_add]⟩

theorem add_pair (X : Finset G) (d : G) : X + {0, d} = X ∪ (d +ᵥ X) := by
  ext z
  simp only [mem_add, mem_insert, mem_singleton, mem_union, mem_vadd']
  constructor
  · rintro ⟨x, hx, e, he, rfl⟩
    rcases he with rfl | rfl
    · left; simpa
    · right; simpa
  · rintro (h | h)
    · exact ⟨z, h, 0, Or.inl rfl, add_zero z⟩
    · exact ⟨z - d, h, d, Or.inr rfl, by abel⟩

/-- `|X + {0, d}| + |X ∩ (d + X)| = 2 |X|`. -/
theorem card_pair (X : Finset G) (d : G) :
    (X + {0, d}).card + (X ∩ (d +ᵥ X)).card = 2 * X.card := by
  rw [add_pair, card_union_add_card_inter, card_vadd_finset]; ring

/-- `c_d(Xᶜ) = c_d(X)`. -/
theorem card_pair_compl (X : Finset G) (d : G) :
    (Xᶜ + {0, d}).card + X.card = (X + {0, d}).card + Xᶜ.card := by
  have e : Xᶜ ∩ (d +ᵥ Xᶜ) = (X ∪ (d +ᵥ X))ᶜ := by
    ext z; simp only [mem_inter, mem_compl, mem_vadd', mem_union, not_or]
  have h1 := card_pair Xᶜ d
  have h2 := card_pair X d
  rw [e, card_compl] at h1
  have h3 := card_compl X
  have h4 := card_le_univ (X ∪ (d +ᵥ X))
  have h5 := card_le_univ X
  have h6 : (X ∪ (d +ᵥ X)).card + (X ∩ (d +ᵥ X)).card = 2 * X.card := by
    rw [card_union_add_card_inter, card_vadd_finset]; ring
  rw [h3] at h1 ⊢
  omega

/-- `c_d(−X) = c_d(X)`. -/
theorem card_pair_neg (X : Finset G) (d : G) : (-X + {0, d}).card = (X + {0, d}).card := by
  have h1 := card_pair (-X) d
  have h2 := card_pair X d
  have e : ((-X) ∩ (d +ᵥ -X)).card = (X ∩ (d +ᵥ X)).card := by
    apply card_bij' (fun y _ => d - y) (fun z _ => d - z)
    · intro y hy
      simp only [mem_inter, mem_vadd', mem_neg'] at hy ⊢
      exact ⟨by simpa [sub_eq_add_neg, add_comm] using hy.2, by simpa using hy.1⟩
    · intro z hz
      simp only [mem_inter, mem_vadd', mem_neg'] at hz ⊢
      exact ⟨by simpa using hz.2, by simpa [sub_eq_add_neg, add_comm] using hz.1⟩
    · intro y _; abel
    · intro z _; abel
  rw [card_neg'] at h1
  omega

/-- **Kemperman step**: a critical pair `(P + {0, d}, Q)` with aperiodic sum makes `Q` a progression
when `Q` is generating and not quasi-periodic. -/
theorem step_ap {P Q T : Finset G} {d : G} (hPQ : P + Q = T) (hTd : Ape (T + {0, d}))
    (hTc : (T + {0, d}).card = T.card + 2) (hPd : P.card + 3 ≤ (P + {0, d}).card)
    (hc : T.card = P.card + Q.card) (hP : P.Nonempty) (hQ2 : 2 ≤ Q.card)
    (hG : T.card + 4 ≤ Fintype.card G) (hgQ : Gen Q) (hqQ : ¬ QP Q) : IsAP Q := by
  set X := P + {0, d} with hX
  have hXQ : X + Q = T + {0, d} := by rw [hX, add_right_comm, hPQ]
  have hXne : X.Nonempty := hP.add (insert_nonempty _ _)
  have hQne : Q.Nonempty := card_pos.1 (by omega)
  have hk := kneser_ape hXne hQne (hXQ ▸ hTd)
  rw [hXQ] at hk
  have hcr : (X + Q).card + 1 = X.card + Q.card := by rw [hXQ]; omega
  have hG' : (X + Q).card + 2 ≤ Fintype.card G := by rw [hXQ]; omega
  rcases pair_structure (by omega) hQ2 hcr hG' (by rw [hXQ]; exact hTd) with
    ⟨H, hH, hHt, -, hq⟩ | ⟨N, hN, φ, x, y, hbij, -, hQ⟩
  · exfalso
    obtain ⟨w, hw⟩ := inCoset_of_notqp hH hq hqQ
    apply hHt
    have : clo Q ≤ H := clo_le fun a ha a' ha' => by
      have := H.sub_mem (hw a' ha') (hw a ha); rwa [sub_sub_sub_cancel_right] at this
    rw [hgQ] at this
    exact eq_top_iff.2 this
  · exact ⟨N, hN, φ, y, hbij, hQ⟩

/-- The complement of an interval. -/
theorem compl_I {N : ℕ} [NeZero N] (x : ZMod N) {L : ℕ} (hL : L ≤ N) :
    (I x L)ᶜ = I (x + (L : ZMod N)) (N - L) := by
  symm
  apply eq_of_subset_of_card_le
  · intro z hz
    rw [mem_compl]
    intro hz'
    obtain ⟨i, hi, rfl⟩ := mem_I.1 hz
    obtain ⟨j, hj, e⟩ := mem_I.1 hz'
    have e' : ((L + i : ℕ) : ZMod N) = j := by push_cast; linear_combination -e
    have := natCast_inj_lt (N := N) (by omega) (by omega) e'
    omega
  · rw [card_compl, ZMod.card, card_I hL, card_I (by omega)]

/-- The complement of a progression is a progression. -/
theorem ap_compl {X : Finset G} (hX : IsAP X) : IsAP Xᶜ := by
  classical
  obtain ⟨N, hN, φ, x, hbij, himg⟩ := hX
  have hcardG : Fintype.card G = N := by rw [Fintype.card_of_bijective hbij, ZMod.card]
  have hXN : X.card ≤ N := hcardG ▸ card_le_univ X
  refine ⟨N, hN, φ, x + (X.card : ZMod N), hbij, ?_⟩
  have : Xᶜ.image φ = (X.image φ)ᶜ := by
    ext z
    simp only [mem_image, mem_compl]
    obtain ⟨g, rfl⟩ := hbij.2 z
    constructor
    · rintro ⟨g', hg', e⟩ ⟨g'', hg'', e'⟩
      rw [hbij.1 (e'.trans e.symm)] at hg''; exact hg' hg''
    · intro h; exact ⟨g, fun hg => h ⟨g, hg, rfl⟩, rfl⟩
  rw [this, himg, compl_I x hXN, card_compl, hcardG]

/-- A progression plus a set, with `|Q + P| = |Q| + |P|`, `|Q| ≥ 3` and not everything, is a progression. -/
theorem ap_add {Q P : Finset G} (hQ : IsAP Q) (hQ3 : 3 ≤ Q.card) (hP : P.Nonempty)
    (hc : (Q + P).card = Q.card + P.card) (hne : Q + P ≠ univ) : IsAP (Q + P) := by
  classical
  obtain ⟨N, hN, φ, y, hbij, himg⟩ := hQ
  have hinj := hbij.1
  have hcardG : Fintype.card G = N := by rw [Fintype.card_of_bijective hbij, ZMod.card]
  have hPz : (P.image φ).card = P.card := card_image_of_injective _ hinj
  have hsum : (Q + P).image φ = I y Q.card + P.image φ := by rw [image_add φ, himg]
  have hcz : (I y Q.card + P.image φ).card = Q.card + (P.image φ).card := by
    rw [← hsum, card_image_of_injective _ hinj, hc, hPz]
  have hnez : I y Q.card + P.image φ ≠ univ := by
    rw [← hsum]; intro h
    apply hne; ext g; simp only [mem_univ, iff_true]
    have : φ g ∈ (Q + P).image φ := h ▸ mem_univ _
    obtain ⟨g', hg', e⟩ := mem_image.1 this; rwa [hinj e] at hg'
  obtain ⟨z, β', -, hins⟩ := z412 (hP.image φ) hQ3 hcz hnez
  have hle : Q.card + P.card ≤ N := hcardG ▸ hc ▸ card_le_univ (Q + P)
  refine ⟨N, hN, φ, y + z, hbij, ?_⟩
  have hsub : (Q + P).image φ ⊆ I (y + z) (Q.card + P.card) := by
    rw [hsum, show Q.card + P.card = Q.card + (P.card + 1) - 1 by omega,
      ← I_add (by omega) (by omega), ← hPz, ← hins]
    exact add_subset_add_left (subset_insert _ _)
  rw [hc]
  apply eq_of_subset_of_card_le hsub
  rw [card_I hle, card_image_of_injective _ hinj, hc]

/-- `NS` of a progression. -/
theorem ns_of_ap {B : Finset G} (hB : B.Nonempty) (h : IsAP B) : NS B := by
  obtain ⟨b, hb⟩ := hB
  exact ⟨b, Or.inr (by rwa [insert_eq_of_mem hb])⟩

/-- **Lemma 4.13** (`L413Stmt`), from Lemma 4.10. -/
theorem l413 (h410 : L410Stmt) : L413Stmt := by
  intro G _ _ _ A B d hcore hA hB hd hAd
  classical
  have hcore' := hcore
  obtain ⟨hc, hape, hnA, hnB, hgA, hqA, hdp⟩ := hcore
  have h2 : 2 ≤ Fintype.card G := le_trans (by omega) (card_le_univ A)
  set C := A + B with hCdef
  have hC3 : 3 ≤ Cᶜ.card := card_compl_of_dp3 hdp h2
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hBne : B.Nonempty := card_pos.1 (by omega)
  have hCne : Cᶜ.Nonempty := card_pos.1 (by omega)
  have hdual : -B + Cᶜ = Aᶜ := dual hnA
  have cA := card_compl A
  have cC := card_compl C
  have lA := card_le_univ A
  have lC := card_le_univ C
  have hAcd : (Aᶜ + {0, d}).card = Aᶜ.card + 2 := by
    have := card_pair_compl A d; omega
  -- the periodic case: Lemma 4.10
  by_cases hper : Ape (Aᶜ + {0, d})
  swap
  · right
    set S := Aᶜ + {0, d} with hS
    have hSne : S.Nonempty := by
      obtain ⟨a, ha⟩ := card_pos.1 (show 0 < Aᶜ.card by omega)
      exact ⟨a + 0, add_mem_add ha (mem_insert_self _ _)⟩
    set H := S.addStabSubgroup hSne with hH
    have hHne : H ≠ ⊥ := by
      intro hbot; apply hper; intro g hg
      have : g ∈ H := (mem_addStabSubgroup hSne).2 hg
      rw [hbot, AddSubgroup.mem_bot] at this; exact this
    have hAcS : Aᶜ ⊆ S := by
      intro a ha; exact mem_add.2 ⟨a, ha, 0, mem_insert_self _ _, add_zero a⟩
    have hPne : Sᶜ.Nonempty := by
      have := card_compl S; have := card_le_univ S
      exact card_pos.1 (by omega)
    have hPA : Sᶜ ⊆ A := by
      intro x hx; by_contra hxA
      exact (mem_compl.1 hx) (hAcS (mem_compl.2 hxA))
    have hPper : ∀ x ∈ Sᶜ, ∀ h ∈ H, x + h ∈ Sᶜ := by
      intro x hx h hh
      rw [mem_compl] at hx ⊢
      intro hxh
      apply hx
      have hh' : -h ∈ S.addStab := (mem_addStabSubgroup hSne).1 (H.neg_mem hh)
      have := (mem_addStab' hSne).1 hh' (x + h) hxh
      have e : -h + (x + h) = x := by abel
      rwa [e] at this
    have hD : (S \ Aᶜ).card = 2 := by
      have := card_sdiff_add_card_eq_card hAcS; omega
    obtain ⟨a1, a2, -, hD2⟩ := card_eq_two.1 hD
    have hrest : ∀ x ∈ A, x ∉ Sᶜ → x - a1 ∈ H ∨ x - a2 ∈ H := by
      intro x hxA hxP
      have : x ∈ S \ Aᶜ := mem_sdiff.2 ⟨by simpa using hxP, by simpa using hxA⟩
      rw [hD2, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · left; rw [sub_self]; exact H.zero_mem
      · right; rw [sub_self]; exact H.zero_mem
    obtain ⟨h16, -, hns⟩ := h410 G A B Sᶜ H a1 a2 hcore' (by omega) hB hHne hPne hPA hPper hrest
    exact ⟨h16, hns⟩
  -- facts for the dual pair `(−A, Cᶜ)` and for `B`
  obtain ⟨-, dpc, dpa, dpn1, dpn2, -⟩ := dual_pair hc hape hnA hnB hAne hBne hCne
  have hgnA : Gen (-A) := by unfold Gen; rw [clo_neg]; exact hgA
  have hqnA : ¬ QP (-A) := by rw [qp_neg_iff]; exact hqA
  have hgC : Gen Cᶜ := gen_of dpc dpa dpn1 hC3 hgnA hqnA
  have hqC : ¬ QP Cᶜ := notqp_of dpc dpa dpn1 dpn2 hgnA hqnA
  have hgB : Gen B := gen_of hc hape hnA hB hgA hqA
  have hqB : ¬ QP B := notqp_of hc hape hnA hnB hgA hqA
  have hgnB : Gen (-B) := by unfold Gen; rw [clo_neg]; exact hgB
  have hqnB : ¬ QP (-B) := by rw [qp_neg_iff]; exact hqB
  have hcAc : Aᶜ.card = (-B).card + Cᶜ.card := by rw [card_neg']; omega
  have hG : Aᶜ.card + 4 ≤ Fintype.card G := by omega
  have hAcu : Aᶜ ≠ univ := by
    intro h; obtain ⟨a, ha⟩ := hAne
    have : a ∈ Aᶜ := h ▸ mem_univ a
    exact (mem_compl.1 this) ha
  by_cases hB3 : B.card + 3 ≤ (B + {0, d}).card
  · -- `c_d(B) ≥ 3`: `Cᶜ`, then `Aᶜ`, then `A` are progressions
    right
    have hapC := step_ap hdual hper hAcd (by rw [card_pair_neg, card_neg']; exact hB3) hcAc
      (hBne.neg) (by omega) hG hgC hqC
    have hapAc : IsAP Aᶜ := by
      have := ap_add hapC (by omega) hBne.neg (by rw [add_comm, hdual]; omega)
        (by rw [add_comm, hdual]; exact hAcu)
      rwa [add_comm, hdual] at this
    have hapA : IsAP A := by have := ap_compl hapAc; rwa [compl_compl] at this
    exact l412 G A B hcore' (by omega) hB hapA
  by_cases hC3' : C.card + 3 ≤ (C + {0, d}).card
  · -- `c_d(Cᶜ) ≥ 3`: `−B`, hence `B`, is a progression
    right
    have hCd : Cᶜ.card + 3 ≤ (Cᶜ + {0, d}).card := by have := card_pair_compl C d; omega
    have hapB' := step_ap (P := Cᶜ) (Q := -B) (by rw [add_comm]; exact hdual) hper hAcd hCd
      (hcAc.trans (add_comm _ _)) hCne (by rw [card_neg']; omega) hG hgnB hqnB
    have hapB : IsAP B := by have := isAP_neg hapB'; rwa [neg_neg] at this
    have h1 := l412_gen (A := B) (B := A) (by rw [add_comm B A, add_comm B.card]; exact hc) (by rw [add_comm]; exact hape)
      hB hAne hapB
    exact ⟨e16_symm h1.1, ns_of_ap hBne hapB⟩
  · left; omega

end BridgePlan.Cited.G41
