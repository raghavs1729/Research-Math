import P.Bridge.Cited.G41Facts
import P.Bridge.Cited.G41Near1q
import P.Bridge.Cited.G41Near2

/-!
# Grynkiewicz's Theorem 4.1: the induction (source pp. 32–39)

`core_thm`: from the block statements, every core pair with admissible sizes in a finite cyclic group
satisfies (16). Induction on `μ(A, B) = min(|A|, |B|)·(|G| + 1) + (|G| − |A| − |B|)`; in the step
(`step`, `|B| ≤ |A|`): sides or complement of size 3 (`Small3Stmt`); the e-transform with `e` maximal:
Case 1 (`Case1Stmt`), Case 3 (`Case3Stmt`), the critical case and Case 2 (induction hypothesis on
`(A(e), B(e))`, transfer through the complement), Case 4 (`c_d = 2` everywhere by `L413Stmt`; the larger
set is extended — the repair of the source's ordering —, near-periodic completions by `near_one_qstab`
and `near2`, `|(A + B)ᶜ| = 4` by the induction hypothesis on `(−A, (A + B)ᶜ)` or `FinalStmt` on
`(−B, (A + B)ᶜ)`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The induction measure. -/
def mu (A B : Finset G) : ℕ := min A.card B.card * (Fintype.card G + 1) + (Fintype.card G - (A.card + B.card))

theorem mu_symm (A B : Finset G) : mu A B = mu B A := by unfold mu; rw [min_comm, add_comm A.card]

theorem card_eAB (e : G) (A B : Finset G) : (eA e A B).card + (eB e A B).card = A.card + B.card := by
  unfold eA eB; rw [card_union_add_card_inter, card_vadd_finset, add_comm]

theorem eAB_sub (e : G) (A B : Finset G) : eA e A B + eB e A B ⊆ e +ᵥ (A + B) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
  obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
  obtain ⟨b', hb', rfl⟩ := mem_vadd_finset.1 hy1
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 hx
    exact mem_vadd_finset.2 ⟨(e +ᵥ b') + b, add_mem_add hy2 hb, by simp only [vadd_eq_add]; abel⟩
  · exact mem_vadd_finset.2 ⟨x + b', add_mem_add hx hb', by simp only [vadd_eq_add]; abel⟩

theorem ape_vadd {S : Finset G} (t : G) (h : Ape S) : Ape (t +ᵥ S) := by
  intro g hg; apply h g; rwa [addStab_vadd] at hg

theorem dp3_vadd {S : Finset G} (t : G) (h : DP3 S) : DP3 (t +ᵥ S) := by
  intro T hT hc
  have h1 : S ⊆ (-t) +ᵥ T := fun s hs => mem_vadd_finset.2 ⟨t +ᵥ s, hT (vadd_mem_vadd_finset hs), by
    simp⟩
  have h2 : ((-t) +ᵥ T) \ S = (-t) +ᵥ (T \ (t +ᵥ S)) := by
    rw [vadd_finset_sdiff, neg_vadd_vadd]
  have := h _ h1 (by rw [h2, card_vadd_finset]; exact hc)
  have e : t +ᵥ ((-t) +ᵥ T) = T := vadd_neg_vadd t T
  rw [← e]; exact ape_vadd t this

/-- An `e` maximizing `|(e + B) ∩ A|` below `|B|`, with `B(e)` nonempty. -/
theorem exists_maxE {A B : Finset G} (hA : A.Nonempty) (hB2 : 2 ≤ B.card) (hap : Ape (A + B)) :
    ∃ e, MaxE A B e ∧ (eB e A B).Nonempty := by
  have hBn : B.Nonempty := card_pos.1 (by omega)
  obtain ⟨e0, he0, h1⟩ : ∃ e0, (eB e0 A B).card < B.card ∧ 1 ≤ (eB e0 A B).card := by
    by_contra hn; push Not at hn
    obtain ⟨b, hb, b', hb', hbb⟩ := one_lt_card.1 (show 1 < B.card by omega)
    apply hbb
    have : b' - b = 0 := hap (b' - b) (by
      rw [mem_addStab' (hA.add hBn)]; intro s hs
      obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.1 hs
      have key : ∀ a ∈ A, (a - b) +ᵥ B ⊆ A := by
        intro a ha
        have hc1 : 1 ≤ (eB (a - b) A B).card := card_pos.2 ⟨a, mem_inter.2
          ⟨mem_vadd_finset.2 ⟨b, hb, by rw [vadd_eq_add]; abel⟩, ha⟩⟩
        have hge : B.card ≤ (eB (a - b) A B).card := by
          by_contra hlt; push Not at hlt; have := hn _ hlt; omega
        have hsub : eB (a - b) A B ⊆ (a - b) +ᵥ B := inter_subset_left
        have heq : eB (a - b) A B = (a - b) +ᵥ B := eq_of_subset_of_card_le hsub
          (by rw [card_vadd_finset]; exact hge)
        rw [← heq]; exact inter_subset_right
      have := key a ha (mem_vadd_finset.2 ⟨b', hb', rfl⟩)
      rw [vadd_eq_add] at this
      rw [show b' - b + (a + c) = (a - b + b') + c by abel]
      exact add_mem_add this hc)
    exact (sub_eq_zero.1 this).symm
  set E := univ.filter (fun e => (eB e A B).card < B.card)
  have hE : E.Nonempty := ⟨e0, mem_filter.2 ⟨mem_univ _, he0⟩⟩
  obtain ⟨e, he, hmax⟩ := exists_max_image E (fun e => (eB e A B).card) hE
  refine ⟨e, ⟨(mem_filter.1 he).2, fun e' he' => hmax e' (mem_filter.2 ⟨mem_univ _, he'⟩)⟩,
    card_pos.1 (le_trans h1 (hmax e0 (mem_filter.2 ⟨mem_univ _, he0⟩)))⟩

theorem mu_lt_of {A B X Y : Finset G} (hBA : B.card ≤ A.card) (hYX : Y.card ≤ X.card)
    (hY : Y.card < B.card) (hs : A.card + B.card ≤ X.card + Y.card) : mu X Y < mu A B := by
  unfold mu
  rw [min_eq_right hYX, min_eq_right hBA]
  have : Y.card * (Fintype.card G + 1) + (Fintype.card G + 1) ≤ B.card * (Fintype.card G + 1) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hY
  omega

/-- Non-extendibility or near-structure of the complement, for a pair with sum `e + (A + B)`. -/
theorem ext_or {X Y Z : Finset G} {z0 : G} (hZ : (X + Y)ᶜ = Z) (hz0 : z0 ∈ Z)
    (hc : (X + Y).card = X.card + Y.card) (hX2 : 2 ≤ X.card) (hY2 : 2 ≤ Y.card)
    (hG : (X + Y).card + 2 ≤ Fintype.card G) (hap : Ape (X + Y)) (hgZ : Gen Z) (hnsZ : ¬ NS Z) :
    NonExt X Y ∧ NonExt Y X := by
  constructor
  · by_contra hn; unfold NonExt at hn; push Not at hn
    obtain ⟨α, hα, hαY⟩ := hn
    have e1 : insert α X + Y = X + Y := by
      apply Subset.antisymm _ (add_subset_add_right (subset_insert _ _))
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      rcases mem_insert.1 hx with rfl | hx
      · exact hαY y hy
      · exact add_mem_add hx hy
    exact hnsZ (compl_ns_of_crit (X := insert α X) (Y := Y) (γ := z0)
      (by rw [e1, hZ, insert_eq_of_mem hz0]) (by rw [card_insert_of_notMem hα]; omega) hY2
      (by rw [e1, card_insert_of_notMem hα]; omega) (by rw [e1]; exact hG) (by rw [e1]; exact hap) hgZ)
  · by_contra hn; unfold NonExt at hn; push Not at hn
    obtain ⟨β, hβ, hβX⟩ := hn
    have e1 : X + insert β Y = X + Y := by
      apply Subset.antisymm _ (add_subset_add_left (subset_insert _ _))
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      rcases mem_insert.1 hy with rfl | hy
      · have := hβX x hx; rwa [add_comm Y X, add_comm y x] at this
      · exact add_mem_add hx hy
    exact hnsZ (compl_ns_of_crit (X := X) (Y := insert β Y) (γ := z0)
      (by rw [e1, hZ, insert_eq_of_mem hz0]) hX2 (by rw [card_insert_of_notMem hβ]; omega)
      (by rw [e1, card_insert_of_notMem hβ]; omega) (by rw [e1]; exact hG) (by rw [e1]; exact hap) hgZ)

set_option maxHeartbeats 1600000 in
/-- **Case 2** (`A(e) + B(e) = e + A + B`, `|B(e)| ≥ 3`): the induction hypothesis on `(A(e), B(e))`. -/
theorem case_full3 (hL : LstarStmt) (hC : L410CStmt) {A B : Finset G} {e : G}
    (IH : ∀ X Y : Finset G, mu X Y < mu A B → Core X Y → Adm X Y → E16 X Y)
    (hcore : Core A B) (hA4 : 4 ≤ A.card) (hB4 : 4 ≤ B.card) (hBA : B.card ≤ A.card)
    (hC4 : 4 ≤ (A + B)ᶜ.card) (hnsC : ¬ NS (A + B)ᶜ) (hmax : MaxE A B e)
    (hY3 : 3 ≤ (eB e A B).card) (hfull : eA e A B + eB e A B = e +ᵥ (A + B)) : False := by
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  obtain ⟨hgB, hqB, hgC, hqC, -, hG2⟩ := core_facts hcore (by omega) (by omega)
  set X := eA e A B; set Y := eB e A B
  have hXY : X.card + Y.card = A.card + B.card := card_eAB e A B
  have hYB : Y.card < B.card := hmax.1
  have hc' : (X + Y).card = X.card + Y.card := by rw [hfull, card_vadd_finset]; omega
  set Z := e +ᵥ (A + B)ᶜ
  have hZ : (X + Y)ᶜ = Z := by rw [hfull, compl_vadd]
  have hnsZ : ¬ NS Z := fun h => hnsC ((ns_vadd_iff e).1 h)
  have hgZ : Gen Z := by unfold Gen; rw [clo_vadd]; exact hgC
  have hqZ : ¬ QP Z := fun h => hqC (by have := qp_vadd (-e) h; rwa [neg_vadd_vadd] at this)
  have hapT : Ape (X + Y) := by rw [hfull]; exact ape_vadd e hap
  have hdpT : DP3 (X + Y) := by rw [hfull]; exact dp3_vadd e hdp
  have hZc : Z.card = (A + B)ᶜ.card := card_vadd_finset _ _
  have hCc : (A + B)ᶜ.card = Fintype.card G - (A + B).card := card_compl _
  have hSle : (A + B).card ≤ Fintype.card G := card_le_univ _
  have hG : (X + Y).card + 2 ≤ Fintype.card G := by rw [hfull, card_vadd_finset]; omega
  obtain ⟨z0, hz0⟩ : Z.Nonempty := card_pos.1 (by omega)
  obtain ⟨hnX, hnY⟩ := ext_or hZ hz0 hc' (by omega) (by omega) hG hapT hgZ hnsZ
  have hXn : X.Nonempty := card_pos.1 (by omega)
  have hYn : Y.Nonempty := card_pos.1 (by omega)
  have hWn : (X + Y)ᶜ.Nonempty := by rw [hZ]; exact ⟨z0, hz0⟩
  obtain ⟨-, hc'', hap'', hnA'', hnB'', -⟩ := dual_pair hc' hapT hnX hnY hXn hYn hWn
  have hgW : Gen (X + Y)ᶜ := by rw [hZ]; exact hgZ
  have hqW : ¬ QP (X + Y)ᶜ := by rw [hZ]; exact hqZ
  have hc3 : ((X + Y)ᶜ + -X).card = (X + Y)ᶜ.card + (-X).card := by
    rw [add_comm (X + Y)ᶜ (-X), hc'', add_comm]
  have hap3 : Ape ((X + Y)ᶜ + -X) := by rw [add_comm (X + Y)ᶜ (-X)]; exact hap''
  have hqX : ¬ QP X := fun h => notqp_of hc3 hap3 hnB'' hnA'' hgW hqW (qp_neg h)
  have hgX : Gen X := by
    have := gen_of hc3 hap3 hnB'' (by rw [card_neg']; omega) hgW hqW
    unfold Gen at this ⊢; rwa [clo_neg] at this
  have hcoreXY : Core X Y := ⟨hc', hapT, hnX, hnY, hgX, hqX, hdpT⟩
  have hWc : (X + Y)ᶜ.card = (A + B)ᶜ.card := by rw [hZ, hZc]
  have hadmXY : Adm X Y := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have h16 := IH X Y (mu_lt_of hBA (by omega) hYB (by omega)) hcoreXY hadmXY
  have := cor43 hL hC hcoreXY hadmXY h16
  rw [hZ] at this; exact hnsZ this

theorem add_pair_vadd (X : Finset G) (y1 y2 : G) : X + {y1, y2} = y1 +ᵥ (X + {0, y2 - y1}) := by
  ext z; rw [mem_vadd_finset]; constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    refine ⟨x + y - y1, mem_pair.2 ?_, by rw [vadd_eq_add]; abel⟩
    rcases mem_insert.1 hy with rfl | hy
    · left; simpa using hx
    · rw [mem_singleton.1 hy]; right; rwa [show x + y2 - y1 - (y2 - y1) = x by abel]
  · rintro ⟨u, hu, rfl⟩
    rcases mem_pair.1 hu with h | h
    · exact mem_add.2 ⟨u, h, y1, mem_insert_self _ _, by rw [vadd_eq_add]; abel⟩
    · exact mem_add.2 ⟨u - (y2 - y1), h, y2, by simp, by rw [vadd_eq_add]; abel⟩

theorem cd_two {W : Finset G} {d : G} (hd : d ≠ 0) (hW : W.Nonempty) (hap : Ape W) (hg : Gen W)
    (hWu : W ≠ univ) (hns : ¬ NS W) (hle : (W + {0, d}).card ≤ W.card + 2) :
    (W + {0, d}).card = W.card + 2 := by
  have h0 : W.card ≤ (W + {0, d}).card := card_le_card (fun w hw => mem_pair.2 (Or.inl hw))
  rcases Nat.lt_or_ge (W + {0, d}).card (W.card + 1) with h | h
  · exfalso; apply hd; apply hap d
    rw [mem_addStab' hW]; intro w hw; rw [add_comm]
    exact per_of_cd_zero (by omega) w hw
  · rcases Nat.lt_or_ge (W + {0, d}).card (W.card + 2) with h' | h'
    · exact absurd (ns_of_cd_one hd hg hWu (by omega)) hns
    · omega

theorem gen_mono {X Y : Finset G} (h : X ⊆ Y) (hg : Gen X) : Gen Y := by
  unfold Gen at *; rw [eq_top_iff, ← hg]
  exact clo_le fun a ha a' ha' => sub_mem_clo (h ha) (h ha')

theorem ne_univ_of {W S : Finset G} (hS : S.Nonempty) (hW : W ⊆ Sᶜ) : W ≠ univ := by
  intro h; obtain ⟨s, hs⟩ := hS
  have := hW (show s ∈ W by rw [h]; exact mem_univ _); exact mem_compl.1 this hs

set_option maxHeartbeats 4000000 in
/-- **Case 4** (`A(e) + B(e) = e + A + B`, `|B(e)| = 2`). -/
theorem case4 [IsAddCyclic G] (hL : LstarStmt) (h413 : L413Stmt) (hFin : FinalStmt) {A B : Finset G} {e : G}
    (IH : ∀ X Y : Finset G, mu X Y < mu A B → Core X Y → Adm X Y → E16 X Y)
    (hcore : Core A B) (hadm : Adm A B) (hA4 : 4 ≤ A.card) (hB4 : 4 ≤ B.card) (hBA : B.card ≤ A.card)
    (hC4 : 4 ≤ (A + B)ᶜ.card) (hnsA : ¬ NS A) (hnsB : ¬ NS B) (hnsC : ¬ NS (A + B)ᶜ)
    (hdA : DP3 Aᶜ) (hdB : DP3 Bᶜ) (hY2 : (eB e A B).card = 2)
    (hfull : eA e A B + eB e A B = e +ᵥ (A + B)) : False := by
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  obtain ⟨hgB, hqB, hgC, hqC, -, hG2⟩ := core_facts hcore (by omega) (by omega)
  set X := eA e A B
  have hXY : X.card + (eB e A B).card = A.card + B.card := card_eAB e A B
  obtain ⟨y1, y2, h12, hYe⟩ := card_eq_two.1 hY2
  set d := y2 - y1
  have hd : d ≠ 0 := fun h => h12 (sub_eq_zero.1 h).symm
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBn : B.Nonempty := card_pos.1 (by omega)
  have hSn : (A + B).Nonempty := hAn.add hBn
  have hCc : (A + B)ᶜ.card = Fintype.card G - (A + B).card := card_compl _
  have hSle : (A + B).card ≤ Fintype.card G := card_le_univ _
  -- `c_d(A(e)) = 2`
  have hfull' : e +ᵥ (A + B) = y1 +ᵥ (X + {0, d}) := by rw [← hfull, hYe, add_pair_vadd]
  have hXd : (X + {0, d}).card = (A + B).card := by
    have := congrArg card hfull'; rwa [card_vadd_finset, card_vadd_finset, eq_comm] at this
  have hSe : A + B = (-e + y1) +ᵥ (X + {0, d}) := by
    rw [← vadd_vadd, ← hfull', neg_vadd_vadd]
  -- `c_d(A + B) ≤ 2`, so `c_d((A + B)ᶜ) = 2`
  have hSd : (A + B + {0, d}).card ≤ (A + B).card + 2 := by
    have h1 := cd_add_le X d
    rw [hSe, cd_vadd, card_vadd_finset, card_vadd_finset]; omega
  have hcC := cd_compl (A + B) d
  have hCd : ((A + B)ᶜ + {0, d}).card = (A + B)ᶜ.card + 2 :=
    cd_two hd (card_pos.1 (by omega)) (ape_compl hSn (card_pos.1 (by omega)) hap) hgC
      (ne_univ_of hSn (subset_refl _)) hnsC (by omega)
  have hSd2 : (A + B + {0, d}).card = (A + B).card + 2 := by omega
  -- Lemma 4.13 on `((A + B)ᶜ, −A)`
  obtain ⟨hcd, e1⟩ := core_dual hcore (by omega) (by omega) hdB
  have hcd' := core_swap hcd (by rw [card_neg']; omega) (by omega)
  have e1' : (A + B)ᶜ + -A = Bᶜ := by rw [add_comm]; exact e1
  rcases h413 G (A + B)ᶜ (-A) d hcd' (by omega) (by rw [card_neg']; omega) hd hCd with
    ⟨hAd, hBd⟩ | ⟨-, hns⟩
  swap
  · exact hnsA (ns_neg_iff.1 hns)
  rw [cd_neg, card_neg'] at hAd
  rw [e1'] at hBd
  have hcB := cd_compl B d
  have neU : ∀ W : Finset G, W.card < Fintype.card G → W ≠ univ := fun W hW h => by
    rw [h, card_univ] at hW; omega
  have hApd : (A + {0, d}).card = A.card + 2 :=
    cd_two hd hAn (ape_right hBn (by rwa [add_comm] at hap)) hgA (neU A (by omega)) hnsA hAd
  have hBpd : (B + {0, d}).card = B.card + 2 :=
    cd_two hd hBn (ape_right hAn hap) hgB (neU B (by omega)) hnsB (by omega)
  rcases Nat.lt_or_ge (A + B)ᶜ.card 5 with hC5 | hC5
  · -- `|(A + B)ᶜ| = 4`
    have hC4' : (A + B)ᶜ.card = 4 := by omega
    rcases Nat.lt_or_ge B.card 5 with hB5 | hB5
    · -- the final case on `(−B, (B + A)ᶜ)`
      have hB4' : B.card = 4 := by omega
      have hcs := core_swap hcore (by omega) (by omega)
      obtain ⟨hcdB, e2⟩ := core_dual hcs (by omega) (by omega) hdA
      have hadB := adm_dual (by rw [add_comm]; omega) (by rwa [add_comm]) hnB hnA (adm_swap hadm)
      have hBA' : B + A = A + B := add_comm B A
      have h16 := hFin G (-B) (B + A)ᶜ d hcdB hadB (by rw [card_neg']; omega)
        (by rw [hBA']; omega) hd (by rw [cd_neg, card_neg']; exact hBpd)
        (by rw [hBA']; exact hCd) (by
          rw [e2]; have := cd_compl A d; omega)
      obtain ⟨hcB', hapB', hnB1, hnB2, hgB', -, hdpB'⟩ := hcdB
      exact hnsB (ns_neg_iff.1 (ns_of_e16' hcB' hnB1 hnB2 hgB' (dp3_one hdpB')
        (by rw [e2, compl_compl]; omega) (by rw [card_neg']; omega) (by rw [hBA']; omega) h16))
    · -- the induction hypothesis on `(−A, (A + B)ᶜ)`
      have hadA := adm_dual hc hap hnA hnB hadm
      have hmu : mu (-A) (A + B)ᶜ < mu A B := by
        unfold mu
        rw [card_neg', min_eq_right (by omega : (A + B)ᶜ.card ≤ A.card), min_eq_right hBA, hC4']
        have : 5 * (Fintype.card G + 1) ≤ B.card * (Fintype.card G + 1) := Nat.mul_le_mul_right _ hB5
        omega
      have h16 := IH (-A) (A + B)ᶜ hmu hcd hadA
      obtain ⟨hcA', hapA', hnA1, hnA2, hgA', -, hdpA'⟩ := hcd
      exact hnsA (ns_neg_iff.1 (ns_of_e16' hcA' hnA1 hnA2 hgA' (dp3_one hdpA')
        (by rw [e1, compl_compl]; omega) (by rw [card_neg']; omega) (by omega) h16))
  -- `|(A + B)ᶜ| ≥ 5`: extend the larger set `A`
  set A' := A + {0, d}
  have hS' : A' + B = A + B + {0, d} := add_right_comm _ _ _
  have hsub : A + B ⊆ A' + B := by
    rw [hS']; intro z hz; exact mem_pair.2 (Or.inl hz)
  have hc' : (A' + B).card = A'.card + B.card := by rw [hS']; omega
  have hapS' : Ape (A' + B) := hdp _ hsub (by rw [card_sdiff_of_subset hsub, hS']; omega)
  have hG : (A' + B).card + 2 ≤ Fintype.card G := by rw [hS']; omega
  obtain ⟨b0, hb0⟩ := hBn
  have hA'n : A'.Nonempty := card_pos.1 (by omega)
  have hnA' : NonExt A' B := by
    by_contra hn; unfold NonExt at hn; push Not at hn
    obtain ⟨α, hα, hαB⟩ := hn
    have e3 : insert α A' + B = A' + B := by
      apply Subset.antisymm _ (add_subset_add_right (subset_insert _ _))
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      rcases mem_insert.1 hx with rfl | hx
      · exact hαB y hy
      · exact add_mem_add hx hy
    exact hnsB (ns_of_crit (X := insert α A') (Y := B) (y0 := b0) (insert_eq_of_mem hb0).symm
      (by rw [card_insert_of_notMem hα]; omega) (by omega)
      (by rw [e3, card_insert_of_notMem hα]; omega) (by rw [e3]; exact hG) (by rw [e3]; exact hapS') hgB)
  have hnB' : NonExt B A' := by
    by_contra hn; unfold NonExt at hn; push Not at hn
    obtain ⟨β, hβ, hβA⟩ := hn
    have e3 : A' + insert β B = A' + B := by
      apply Subset.antisymm _ (add_subset_add_left (subset_insert _ _))
      intro z hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      rcases mem_insert.1 hy with rfl | hy
      · have := hβA x hx; rwa [add_comm B A', add_comm y x] at this
      · exact add_mem_add hx hy
    exact hnsB (ns_of_crit (X := A') (Y := B) (y0 := β) rfl (by omega)
      (by rw [card_insert_of_notMem hβ]; omega)
      (by rw [e3, card_insert_of_notMem hβ]; omega) (by rw [e3]; exact hG) (by rw [e3]; exact hapS') hgB)
  have hgA' : Gen A' := gen_mono (fun a ha => mem_pair.2 (Or.inl ha)) hgA
  have hqA' : ¬ QP A' := by
    intro h
    obtain ⟨K, hK0, hKt, -, hKB⟩ := qp_reduce hc' hapS' hnA' hnB' h
    obtain ⟨w, hw⟩ := inCoset_of_notqp hK0 hKB hqB
    exact hKt (top_of_gen hgB hw)
  have hS'c : (A' + B)ᶜ.card = Fintype.card G - (A' + B).card := card_compl _
  have hS'le : (A' + B).card ≤ Fintype.card G := card_le_univ _
  -- from (16) for `(A', B)`, `B` is near-structured
  have fromE16 : (∀ γ, Ape (insert γ (A' + B))) → E16 A' B → False := by
    intro h1 h16
    exact hnsB (ns_of_e16' (A := B) (B := A') (by rw [add_comm]; omega) hnB' hnA' hgB
      (by rw [add_comm]; exact h1) (by rw [add_comm]; omega) (by omega) (by omega) (e16_symm h16))
  by_cases h1 : ∀ γ, Ape (insert γ (A' + B))
  · by_cases h2 : DP3 (A' + B)
    · have hcoreA' : Core A' B := ⟨hc', hapS', hnA', hnB', hgA', hqA', h2⟩
      have hadmA' : Adm A' B := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      have hmu : mu A' B < mu A B := by
        unfold mu
        rw [min_eq_right (by omega : B.card ≤ A'.card), min_eq_right hBA]
        omega
      exact fromE16 h1 (IH A' B hmu hcoreA' hadmA')
    · unfold DP3 at h2; push Not at h2
      obtain ⟨T, hST, hT2, hTa⟩ := h2
      have hTeq : T = (A' + B) ∪ (T \ (A' + B)) := (union_sdiff_of_subset hST).symm
      interval_cases hk : (T \ (A' + B)).card
      · rw [card_eq_zero] at hk; rw [hk, union_empty] at hTeq
        exact hTa (hTeq ▸ hapS')
      · obtain ⟨γ, hγ⟩ := card_eq_one.1 hk
        apply hTa
        have : T = insert γ (A' + B) := by rw [hTeq, hγ, union_comm, ← insert_eq]
        rw [this]; exact h1 γ
      · obtain ⟨γ1, γ2, h12', hγ⟩ := card_eq_two.1 hk
        have hm : ∀ z, z ∈ T \ (A' + B) → z ∉ A' + B := fun z hz => (mem_sdiff.1 hz).2
        have g1 : γ1 ∉ A' + B := hm γ1 (by rw [hγ]; simp)
        have g2 : γ2 ∉ A' + B := hm γ2 (by rw [hγ]; simp)
        refine fromE16 h1 (near2 hc' hapS' hnA' hnB' hgA' hgB hqA' hqB hA'n ⟨b0, hb0⟩ g1 g2 h12' ?_)
        have : T = insert γ1 (insert γ2 (A' + B)) := by
          rw [hTeq, hγ]; ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
        rwa [this] at hTa
  · push Not at h1
    obtain ⟨γ, hγT⟩ := h1
    have hγ : γ ∉ A' + B := fun h => hγT (by rw [insert_eq_of_mem h]; exact hapS')
    obtain ⟨K, hK0, -, hKB, hTK⟩ := near_one_qstab hc' hapS' hnA' hnB' hγ hγT hA'n ⟨b0, hb0⟩
    obtain ⟨w, hw⟩ := inCoset_of_notqp hK0 hKB hqB
    have hKt := top_of_gen hgB hw
    have hu : insert γ (A' + B) = univ :=
      univ_of_top (insert_nonempty _ _) (by rw [← hKt]; exact hTK)
    have := congrArg card hu
    rw [card_insert_of_notMem hγ, card_univ] at this
    omega

set_option maxHeartbeats 4000000 in
/-- **The induction step** (`|B| ≤ |A|`). -/
theorem step [IsAddCyclic G] (hL : LstarStmt) (h410 : L410Stmt) (hC : L410CStmt) (h413 : L413Stmt)
    (hS3 : Small3Stmt) (hC1 : Case1Stmt) (hC3 : Case3Stmt) (hFin : FinalStmt) {A B : Finset G}
    (IH : ∀ X Y : Finset G, mu X Y < mu A B → Core X Y → Adm X Y → E16 X Y)
    (hcore : Core A B) (hadm : Adm A B) (hBA : B.card ≤ A.card) : E16 A B := by
  by_contra hn
  obtain ⟨hnsA, hnsB, hdA, hdB, hnsC, hqS, hNUa, -⟩ := facts hL h410 hcore hadm hn
  obtain ⟨hA3, hB3, hC3', h4, h5, h6⟩ := id hadm
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  obtain ⟨hgB, hqB, hgC, hqC, -, hG2⟩ := core_facts hcore hA3 hB3
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBn : B.Nonempty := card_pos.1 (by omega)
  have hSn : (A + B).Nonempty := hAn.add hBn
  have hCc : (A + B)ᶜ.card = Fintype.card G - (A + B).card := card_compl _
  have hSle : (A + B).card ≤ Fintype.card G := card_le_univ _
  -- a side of size 3
  by_cases hB3e : B.card = 3
  · have hA4 : 4 ≤ A.card := by
      by_contra h; exact h4 ⟨by omega, hB3e⟩
    have hC4 : 4 ≤ (A + B)ᶜ.card := by
      by_contra h; exact h6 ⟨hB3e, by omega⟩
    exact hn (e16_symm (hS3 G B A (core_swap hcore hA3 hB3) hB3e hA4 (by rw [add_comm]; exact hC4)))
  have hB4 : 4 ≤ B.card := by omega
  have hA4 : 4 ≤ A.card := by omega
  -- a complement of size 3
  by_cases hC3e : (A + B)ᶜ.card = 3
  · obtain ⟨hcd, e1⟩ := core_dual hcore hA3 hB3 hdB
    have hcd' := core_swap hcd (by rw [card_neg']; omega) hC3'
    have e1' : (A + B)ᶜ + -A = Bᶜ := by rw [add_comm]; exact e1
    have h16 := hS3 G (A + B)ᶜ (-A) hcd' hC3e (by rw [card_neg']; omega)
      (by rw [e1', compl_compl]; omega)
    obtain ⟨hc1, hap1, hn1, hn2, hg1, -, hdp1⟩ := hcd'
    exact hnsC (ns_of_e16' hc1 hn1 hn2 hg1 (dp3_one hdp1) (by rw [e1', compl_compl]; omega)
      (by omega) (by rw [card_neg']; omega) h16)
  have hC4 : 4 ≤ (A + B)ᶜ.card := by omega
  -- the e-transform
  obtain ⟨e, hmax, hYn⟩ := exists_maxE hAn (by omega) hap
  set X := eA e A B; set Y := eB e A B
  have hXY : X.card + Y.card = A.card + B.card := card_eAB e A B
  have hYB : Y.card < B.card := hmax.1
  have hXn : X.Nonempty := card_pos.1 (by omega)
  -- Case 1
  by_cases hapXY : Ape (X + Y)
  swap
  · exact hn (hC1 G A B e hcore hB4 hBA hC4 hmax hYn hapXY)
  -- Case 3
  by_cases hY1 : Y.card = 1
  · exact hn (hC3 G A B hcore hB4 hBA hC4 (fun x h => hnsA ⟨x, Or.inl h⟩) hqS hNUa
      (fun e' he' => by have := hmax.2 e' he'; change _ ≤ Y.card at this; omega))
  have hY2 : 2 ≤ Y.card := by have := card_pos.2 hYn; omega
  have hkn := kneser_ape hXn hYn hapXY
  have hsub : X + Y ⊆ e +ᵥ (A + B) := eAB_sub e A B
  have hle : (X + Y).card ≤ (A + B).card := by
    have := card_le_card hsub; rwa [card_vadd_finset] at this
  by_cases hcrit : (X + Y).card + 1 = X.card + Y.card
  · -- the critical case: the complement is near-structured
    obtain ⟨γ, hγ⟩ := card_eq_one.1 (show ((e +ᵥ (A + B)) \ (X + Y)).card = 1 by
      rw [card_sdiff_of_subset hsub, card_vadd_finset]; omega)
    have hγm : γ ∈ (e +ᵥ (A + B)) \ (X + Y) := by rw [hγ]; exact mem_singleton_self _
    have hins : e +ᵥ (A + B) = insert γ (X + Y) := by
      rw [← union_sdiff_of_subset hsub, hγ, union_comm, ← insert_eq]
    have hT : (X + Y)ᶜ = insert γ (e +ᵥ (A + B)ᶜ) := by
      rw [← compl_vadd]; ext z; simp only [mem_compl, mem_insert]; constructor
      · intro hz; by_cases hzS : z ∈ e +ᵥ (A + B)
        · rw [hins] at hzS; rcases mem_insert.1 hzS with h | h
          · exact Or.inl h
          · exact absurd h hz
        · exact Or.inr hzS
      · rintro (rfl | hz) hm
        · exact (mem_sdiff.1 hγm).2 hm
        · exact hz (hsub hm)
    have hg' : Gen (e +ᵥ (A + B)ᶜ) := by unfold Gen; rw [clo_vadd]; exact hgC
    exact hnsC ((ns_vadd_iff e).1 (compl_ns_of_crit hT (by omega) hY2 hcrit (by omega) hapXY hg'))
  have hfull : X + Y = e +ᵥ (A + B) :=
    eq_of_subset_of_card_le hsub (by rw [card_vadd_finset]; omega)
  by_cases hY3 : 3 ≤ Y.card
  · exact case_full3 hL hC IH hcore hA4 hB4 hBA hC4 hnsC hmax hY3 hfull
  · exact case4 hL h413 hFin IH hcore hadm hA4 hB4 hBA hC4 hnsA hnsB hnsC hdA hdB (by change Y.card = 2; omega) hfull

/-- **The core of Theorem 4.1 from the blocks**: every core pair with admissible sizes in a finite
cyclic group satisfies (16). -/
theorem core_thm (h410 : L410Stmt) (h410c : L410CStmt) (h411 : L411Stmt) (h412 : L412Stmt)
    (h413 : L413Stmt) (h414 : L414Stmt) (hS3 : Small3Stmt) (hC1 : Case1Stmt) (hC3 : Case3Stmt)
    (hFin : FinalStmt) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G] (A B : Finset G),
      Core A B → Adm A B → E16 A B := by
  intro G _ _ _ _
  have hL := lstar h411 h412 h414
  suffices ∀ m (A B : Finset G), mu A B = m → Core A B → Adm A B → E16 A B by
    intro A B; exact this _ A B rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A B hm hcore hadm
  have IH : ∀ X Y : Finset G, mu X Y < mu A B → Core X Y → Adm X Y → E16 X Y :=
    fun X Y h => ih _ (hm ▸ h) X Y rfl
  obtain ⟨hA3, hB3, -⟩ := id hadm
  by_cases hBA : B.card ≤ A.card
  · exact step hL h410 h410c h413 hS3 hC1 hC3 hFin IH hcore hadm hBA
  · have IH' : ∀ X Y : Finset G, mu X Y < mu B A → Core X Y → Adm X Y → E16 X Y := by
      rw [mu_symm]; exact IH
    exact e16_symm (step hL h410 h410c h413 hS3 hC1 hC3 hFin IH' (core_swap hcore hA3 hB3)
      (adm_swap hadm) (by omega))

end BridgePlan.Cited.G41
