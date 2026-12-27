import P.Bridge.Cited.KemChord
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Kemperman's structure theorem, first level, for finite abelian groups

`trio_structure` (from Boothby–DeVos–Montejano, Theorem 4.5, first step, and their Section 8): in a
finite abelian group, a maximal critical trio of nonempty sets none of which lies in a coset of a proper
subgroup is a chord: there is a surjection `φ : G → ℤ/N` such that all three sets are near sequences
relative to `ker φ`, full outside one coset of `ker φ` each.

The minimal counterexample is replaced by two inductions (on `|G|`, then on `|G| − |C|`); the published
Claims 4–7 are `claim4` … `claim7` inside `step`. Claims 4 and 5 use that the near sequence obtained is
proper, which follows from deficiency one (the stabilizer being trivial): `near_two`, `4|K| ≤ |G|`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.Trio

section
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The trio is a chord for some cyclic quotient. -/
def Good (A B C : Finset G) : Prop :=
  ∃ (N : ℕ) (_ : NeZero N) (φ : G →+ ZMod N), Function.Surjective φ ∧ Chord φ A B C

theorem Good.swap12 {A B C : Finset G} (h : Good A B C) : Good B A C := by
  obtain ⟨N, i, φ, hφ, h1, h2, h3⟩ := h; exact ⟨N, i, φ, hφ, h2, h1, h3⟩

theorem Good.swap23 {A B C : Finset G} (h : Good A B C) : Good A C B := by
  obtain ⟨N, i, φ, hφ, h1, h2, h3⟩ := h; exact ⟨N, i, φ, hφ, h1, h3, h2⟩

theorem clo_mono {A B : Finset G} (h : A ⊆ B) : clo A ≤ clo B :=
  clo_le fun _ ha _ ha' => sub_mem_clo (h ha) (h ha')

theorem clo_top_of_subset {A B : Finset G} (h : A ⊆ B) (hA : clo A = ⊤) : clo B = ⊤ :=
  top_le_iff.1 (hA ▸ clo_mono h)

theorem img_two {N : ℕ} [NeZero N] {φ : G →+ ZMod N} (hφ : Function.Surjective φ) (hN : 2 ≤ N)
    {B : Finset G} (hB : clo B = ⊤) : 2 ≤ (B.image φ).card := by
  by_contra h; push Not at h
  have h1 : clo B ≤ φ.ker := clo_le fun b hb b' hb' => by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact card_le_one.1 (by omega) _ (mem_image_of_mem _ hb') _ (mem_image_of_mem _ hb)
  rw [hB] at h1
  obtain ⟨g, hg⟩ := hφ ((1 : ℕ) : ZMod N)
  have : g ∈ φ.ker := h1 trivial
  rw [AddMonoidHom.mem_ker, hg] at this
  have := natCast_inj_lt (N := N) (i := 1) (j := 0) (by omega) (by omega) (by simpa using this)
  omega

theorem good_of_near {N : ℕ} [NeZero N] {φ : G →+ ZMod N} (hφ : Function.Surjective φ)
    {A B C : Finset G} {x : ZMod N} {a : ℕ} (hA : Near φ A x a) (hM : IsMax A B C)
    (hd : 0 < defi A B C) (hB : clo B = ⊤) (hC : clo C = ⊤) : Good A B C := by
  have : 2 ≤ N := by have := hA.2.2.1; omega
  exact ⟨N, inferInstance, φ, hφ, seq_stab hφ hA hM hd (img_two hφ this hB) (img_two hφ this hC)⟩

/-- `A` in exactly two cosets of `K` with `⟨A − A⟩ = G`: a near sequence. -/
theorem near_two {A : Finset G} {K : AddSubgroup G} (hA : clo A = ⊤) (hK : K ≠ ⊤)
    (h2 : (A + fs K).card = 2 * (fs K).card) (hbig : (fs K).card < A.card)
    (h4 : 4 * (fs K).card ≤ Fintype.card G) :
    ∃ (N : ℕ) (_ : NeZero N) (φ : G →+ ZMod N) (x : ZMod N), Function.Surjective φ ∧ Near φ A x 2 := by
  classical
  have hkpos := fs_pos K
  obtain ⟨a0, ha0⟩ : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨a1, ha1, h1⟩ : ∃ a ∈ A, a - a0 ∉ K := by
    by_contra h; push Not at h
    apply hK
    rw [← top_le_iff, ← hA]
    exact clo_le fun a ha a' ha' => by
      have := K.sub_mem (h a' ha') (h a ha); simpa using this
  -- the two cosets exhaust `A`
  have htwo : ∀ a ∈ A, a - a0 ∈ K ∨ a - a1 ∈ K := by
    intro a ha
    by_contra h; push Not at h
    have hs : (a0 +ᵥ fs K) ∪ ((a1 +ᵥ fs K) ∪ (a +ᵥ fs K)) ⊆ A + fs K := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.1 hz; exact add_mem_add ha0 hk
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.1 hz; exact add_mem_add ha1 hk
      · obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.1 hz; exact add_mem_add ha hk
    have hdis : ∀ p q : G, q - p ∉ K → Disjoint (p +ᵥ fs K) (q +ᵥ fs K) := by
      intro p q hpq
      rw [disjoint_left]; intro z hz hz'
      obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.1 hz
      obtain ⟨k', hk', e⟩ := mem_vadd_finset.1 hz'
      simp only [vadd_eq_add] at e
      apply hpq
      rw [show q - p = k - k' by rw [sub_eq_sub_iff_add_eq_add, e, add_comm]]
      exact K.sub_mem (mem_fs.1 hk) (mem_fs.1 hk')
    have := card_le_card hs
    rw [card_union_of_disjoint (disjoint_union_right.2 ⟨hdis _ _ h1, hdis _ _ h.1⟩),
      card_union_of_disjoint (hdis _ _ h.2), card_vadd_finset, card_vadd_finset, card_vadd_finset] at this
    omega
  set q := QuotientAddGroup.mk' K with hq
  set r := q (a1 - a0) with hr
  have hqz : ∀ g, q g = 0 ↔ g ∈ K := fun g => by
    rw [hq]; exact QuotientAddGroup.eq_zero_iff g
  have hgen : ∀ y : G ⧸ K, y ∈ AddSubgroup.zmultiples r := by
    have h0 : clo A ≤ (AddSubgroup.zmultiples r).comap q := by
      apply clo_le
      have : ∀ a ∈ A, q (a - a0) ∈ AddSubgroup.zmultiples r := by
        intro a ha
        rcases htwo a ha with h | h
        · rw [(hqz _).2 h]; exact zero_mem _
        · have : q (a - a0) = r := by
            rw [hr, ← sub_eq_zero, ← map_sub, hqz]; simpa using h
          rw [this]; exact AddSubgroup.mem_zmultiples r
      intro a ha a' ha'
      rw [AddSubgroup.mem_comap]
      have := (AddSubgroup.zmultiples r).sub_mem (this a' ha') (this a ha)
      rwa [← map_sub, sub_sub_sub_cancel_right] at this
    intro y
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K y
    have : g ∈ clo A := by rw [hA]; trivial
    exact h0 this
  haveI : Fintype (G ⧸ K) := Fintype.ofFinite _
  set N := addOrderOf r with hN
  have hNpos : 0 < N := addOrderOf_pos r
  haveI : NeZero N := ⟨hNpos.ne'⟩
  let f : ZMod N →+ G ⧸ K := ZMod.lift N ⟨zmultiplesHom _ r, by simp [hN]⟩
  have hf : ∀ n : ℤ, f (n : ZMod N) = n • r := fun n => by simp [f]
  have hfi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    rw [hf] at hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (addOrderOf_dvd_iff_zsmul_eq_zero).2 hz
  have hfs : Function.Surjective f := fun y => by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hgen y)
    exact ⟨n, by rw [hf, hn]⟩
  let e := AddEquiv.ofBijective f ⟨hfi, hfs⟩
  let φ : G →+ ZMod N := (e.symm : G ⧸ K →+ ZMod N).comp q
  have hφ : Function.Surjective φ := e.symm.surjective.comp (QuotientAddGroup.mk'_surjective K)
  have hφk : ∀ g, φ g = 0 ↔ g ∈ K := fun g => by
    rw [← hqz]; exact e.symm.map_eq_zero_iff
  have hφ1 : φ (a1 - a0) = 1 := by
    change e.symm r = 1
    rw [AddEquiv.symm_apply_eq]
    have := hf 1
    rw [Int.cast_one, one_zsmul] at this
    exact this.symm
  have hker : φ.ker = K := by ext g; rw [AddMonoidHom.mem_ker]; exact hφk g
  have hkc : kc φ = (fs K).card := by rw [kc, hker]
  have himg : A.image φ = I (φ a0) 2 := by
    ext u
    rw [mem_I, mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases htwo a ha with h | h
      · refine ⟨0, by omega, ?_⟩
        have := (hφk _).2 h
        rw [map_sub, sub_eq_zero] at this; simp [this]
      · refine ⟨1, by omega, ?_⟩
        have := (hφk _).2 h
        rw [map_sub, sub_eq_zero] at this
        rw [map_sub] at hφ1
        rw [this]; push_cast; rw [← hφ1]; ring
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact ⟨a0, ha0, by simp⟩
      · refine ⟨a1, ha1, ?_⟩
        rw [map_sub] at hφ1
        push_cast; rw [← hφ1]; ring
  refine ⟨N, inferInstance, φ, φ a0, hφ, himg, le_refl _, ?_, by rw [hkc]; omega⟩
  have := card_G hφ
  rw [hkc] at this
  rw [this] at h4
  exact Nat.le_of_mul_le_mul_right h4 hkpos

/-- Every trio extends to a maximal one. -/
theorem exists_max {A B C : Finset G} (hT : IsTrio A B C) :
    ∃ A' B' C', IsMax A' B' C' ∧ A ⊆ A' ∧ B ⊆ B' ∧ C ⊆ C' := by
  have key : ∀ {X Y Z : Finset G}, IsTrio X Y Z → Z ⊆ (-(X + Y))ᶜ := fun h z hz =>
    mem_cn.2 (h.neg_notMem hz)
  have tr : ∀ X Y : Finset G, IsTrio X Y (-(X + Y))ᶜ := fun X Y x hx y hy z hz e =>
    mem_cn.1 hz (by rw [show -z = x + y by rw [neg_eq_iff_add_eq_zero, add_comm]; exact e]
                    exact add_mem_add hx hy)
  have mono : ∀ {X Y Y' : Finset G}, Y ⊆ Y' → (-(X + Y'))ᶜ ⊆ (-(X + Y))ᶜ := fun h z hz =>
    mem_cn.2 fun hm => mem_cn.1 hz (add_subset_add_left h hm)
  set C' := (-(A + B))ᶜ with hC'
  have t1 : IsTrio A B C' := tr A B
  set A' := (-(B + C'))ᶜ with hA'
  have t2 : IsTrio B C' A' := tr B C'
  have sA : A ⊆ A' := key t1.swap12.swap23
  set B' := (-(A' + C'))ᶜ with hB'
  have t3 : IsTrio A' C' B' := tr A' C'
  have sB : B ⊆ B' := key (t2.swap12.swap23.swap12)
  refine ⟨A', B', C', ⟨?_, ?_, rfl⟩, sA, sB, key hT⟩
  · apply Subset.antisymm (key t3.swap23)
    intro z hz
    have h1 := mono sB hz
    rw [add_comm] at h1
    have h2 := mono sA h1
    rwa [add_comm] at h2
  · apply Subset.antisymm (key t3.swap12.swap23.swap12)
    intro z hz
    rw [add_comm] at hz
    have := mono sB hz
    rwa [add_comm] at this

theorem fs_bot : (fs (⊥ : AddSubgroup G)).card = 1 := by
  rw [card_eq_one]; exact ⟨0, by ext; simp⟩

theorem clo_bot {A : Finset G} (h : A.card ≤ 1) : clo A = ⊥ := by
  rw [← le_bot_iff]
  exact clo_le fun a ha a' ha' => by rw [card_le_one.1 h a' ha' a ha]; simp

theorem card_le_of_clo_bot {A : Finset G} (h : clo A = ⊥) : A.card ≤ 1 := by
  rw [card_le_one]; intro a ha b hb
  have := sub_mem_clo hb ha
  rw [h, AddSubgroup.mem_bot, sub_eq_zero] at this; exact this

set_option maxHeartbeats 1000000 in
/-- The induction step (BDM Section 8, Claims 3–7 and the end), deficiency one, `|A| ≤ |B| ≤ |C|`. -/
theorem step {A B C : Finset G} (hM : IsMax A B C) (hAB : A.card ≤ B.card) (hBC : B.card ≤ C.card)
    (hd : defi A B C = 1) (hAn : A.Nonempty) (hBn : B.Nonempty) (hCn : C.Nonempty)
    (hA : clo A = ⊤) (hB : clo B = ⊤) (hC : clo C = ⊤)
    (IH : ∀ A' B' C' : Finset G, IsMax A' B' C' → 0 < defi A' B' C' → A'.Nonempty → B'.Nonempty →
      C'.Nonempty → clo A' = ⊤ → clo B' = ⊤ → clo C' = ⊤ → C.card < C'.card → Good A' B' C') :
    Good A B C := by
  have hT := hM.trio
  have hd0 : 0 < defi A B C := by omega
  have hsum : A.card + B.card + C.card = Fintype.card G + 1 := by unfold defi at hd; omega
  by_contra hG
  have hnn : ∀ (N : ℕ) (_ : NeZero N) (φ : G →+ ZMod N) (x : ZMod N) (a : ℕ),
      Function.Surjective φ → ¬ Near φ A x a := fun N _ φ x a hφ h =>
    hG (good_of_near hφ h hM hd0 hB hC)
  -- the stabilizer of `C` is trivial
  have hst : ∀ g : G, (∀ c ∈ C, c + g ∈ C) → g = 0 := by
    intro g hg
    have hS : (A + B).Nonempty := hAn.add hBn
    have h1 := (kneser_trio hM hAn hBn hd0).2.2.2
    rw [hd] at h1
    have hgs : g ∈ (A + B).addStab := by
      rw [mem_addStab' hS]
      intro s hs
      by_contra hcon
      have h2 : -(g + s) ∈ C := by rw [hM.1, mem_cn, neg_neg]; exact hcon
      have h3 := hg _ h2
      rw [show -(g + s) + g = -s by abel, hM.1, mem_cn, neg_neg] at h3
      exact h3 hs
    exact card_le_one.1 (show (A + B).addStab.card ≤ 1 by omega) _ hgs _ (zero_mem_addStab hS)
  have hbt : (⊥ : AddSubgroup G) ≠ ⊤ := by
    intro h
    obtain ⟨a, ha⟩ := hAn; obtain ⟨b, hb⟩ := hBn; obtain ⟨c, hc⟩ := hCn
    have : a + b + c ∈ (⊤ : AddSubgroup G) := trivial
    rw [← h, AddSubgroup.mem_bot] at this
    exact hT a ha b hb c hc this
  -- at least two cosets of a proper subgroup
  have h2c : ∀ K : AddSubgroup G, K ≠ ⊤ → 2 * (fs K).card ≤ (A + fs K).card := by
    intro K hK
    obtain ⟨t, ht⟩ := fs_dvd K A
    obtain ⟨a0, ha0⟩ := hAn
    have hsub : a0 +ᵥ fs K ⊆ A + fs K := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := mem_vadd_finset.1 hz; exact add_mem_add ha0 hk
    have hlt : (fs K).card < (A + fs K).card := by
      rw [← card_vadd_finset a0]
      apply card_lt_card
      refine ⟨hsub, fun hcon => hK ?_⟩
      rw [← top_le_iff, ← hA]
      have : ∀ a ∈ A, a - a0 ∈ K := fun a ha => by
        obtain ⟨k, hk, e⟩ := mem_vadd_finset.1 (hcon (subset_add_fs K A ha))
        rw [← e]; simpa using hk
      exact clo_le fun a ha a' ha' => by
        have := K.sub_mem (this a' ha') (this a ha); simpa using this
    rw [ht] at hlt ⊢
    have : 1 < t := by
      by_contra h
      have := Nat.mul_le_mul_left (fs K).card (show t ≤ 1 by omega)
      omega
    rw [mul_comm]; exact Nat.mul_le_mul_left _ this
  -- exactly two cosets is impossible for a critical pair `(A, K)`
  have h3c : ∀ K : AddSubgroup G, K ≠ ⊤ → (A + fs K).card < A.card + (fs K).card →
      3 * (fs K).card ≤ (A + fs K).card := by
    intro K hK hcr
    have h2 := h2c K hK
    by_contra h3
    obtain ⟨t, ht⟩ := fs_dvd K A
    have hkpos := fs_pos K
    have ht2 : t = 2 := by
      rw [ht] at h2 h3
      have e1 : 2 ≤ t := by
        by_contra h; have := Nat.mul_le_mul_left (fs K).card (show t ≤ 1 by omega); omega
      have e2 : t < 3 := by
        by_contra h; have := Nat.mul_le_mul_left (fs K).card (show 3 ≤ t by omega); omega
      omega
    rw [ht2, mul_comm] at ht
    obtain ⟨u, hu⟩ : (fs K).card ∣ Fintype.card G := by
      have := fs_dvd_of_le (le_top : K ≤ ⊤) (univ : Finset G)
      rwa [show (univ : Finset G) + fs ⊤ = univ from by
        rw [eq_univ_iff_forall]; intro z
        exact mem_add_fs.2 ⟨z, mem_univ _, trivial⟩, card_univ] at this
    have h4 : 4 * (fs K).card ≤ Fintype.card G := by
      have : 3 < u := by
        by_contra h
        have := Nat.mul_le_mul_left (fs K).card (show u ≤ 3 by omega)
        omega
      rw [hu, mul_comm]; exact Nat.mul_le_mul_left _ this
    obtain ⟨N, i, φ, x, hφ, hn⟩ := near_two hA hK ht (by omega) h4
    exact hnn N i φ x 2 hφ hn
  have claim4 : ∀ D : Finset G, D.Nonempty → (A + D).card < A.card + D.card →
      A.card < 2 * D.card → clo D = ⊤ := by
    intro D hD hcr hlt
    by_contra hK
    have h1 := clo_bound hAn hD hcr
    have h2 := h3c _ hK (by omega)
    obtain ⟨d0, hd0⟩ := hD
    have h3 : D.card ≤ (fs (clo D)).card := by
      rw [← card_vadd_finset d0 (fs (clo D))]
      apply card_le_card
      intro d hd
      exact mem_vadd_finset.2 ⟨d - d0, mem_fs.2 (sub_mem_clo hd0 hd), by simp⟩
    omega
  -- a larger trio with the same `A` gives a contradiction by induction
  have finish : ∀ B' C' : Finset G, IsTrio A B' C' → 0 < defi A B' C' → B'.Nonempty →
      clo B' = ⊤ → C ⊆ C' → C.card < C'.card → False := by
    intro B' C' hT' hd' hB'n hB' hCC hlt
    obtain ⟨A1, B1, C1, hM1, sA, sB, sC⟩ := exists_max hT'
    have hc := card_le_card sC
    have hcA := card_le_card sA
    have hcB := card_le_card sB
    obtain ⟨N, i, φ, hφ, ⟨⟨x, a, hn⟩, -⟩, -⟩ := IH A1 B1 C1 hM1 (by unfold defi at hd' ⊢; omega)
      (hAn.mono sA) (hB'n.mono sB) ((hCn.mono hCC).mono sC) (clo_top_of_subset sA hA)
      (clo_top_of_subset sB hB') (clo_top_of_subset (hCC.trans sC) hC) (by omega)
    exact hnn N i φ x a hφ (sub_near hφ hM1 (hB'n.mono sB) sA sB sC hd' hn)
  have claim5 : ∀ K : AddSubgroup G, K ≠ ⊥ → K ≠ ⊤ → A.card + (fs K).card ≤ (A + fs K).card := by
    intro K hKb hKt
    by_contra hcr; push Not at hcr
    have h3 := h3c K hKt hcr
    obtain ⟨c0, hc0, hnot⟩ : ∃ c0 ∈ C, ¬ (c0 +ᵥ fs K) ⊆ C := by
      by_contra h; push Not at h
      apply hKb
      rw [← le_bot_iff]
      intro g hg
      rw [AddSubgroup.mem_bot]
      exact hst g fun c hc => h c hc (mem_vadd_finset.2 ⟨g, mem_fs.2 hg, rfl⟩)
    set R := c0 +ᵥ fs K with hR
    have hp := purify hAn hcr hc0
    rw [← hR] at hp
    set B' := (-(A + (C ∪ R)))ᶜ with hB'
    have hB1 : B'.card + (A + (C ∪ R)).card = Fintype.card G := by
      have := card_compl_neg (A + (C ∪ R)); rw [← hB'] at this; omega
    have hB2 : B.card + (A + C).card = Fintype.card G := by
      have := card_compl_neg (A + C); rw [← hM.2.2] at this; omega
    have hT' : IsTrio A B' (C ∪ R) := by
      intro a ha b hb c hc e
      apply mem_cn.1 hb
      rw [show -b = a + c by rw [neg_eq_iff_add_eq_zero, ← e]; abel]
      exact add_mem_add ha hc
    have hCR : (C ∪ R).card + 1 ≤ C.card + (fs K).card := by
      have h1 := card_union_add_card_inter C R
      rw [hR, card_vadd_finset, ← hR] at h1
      have h2 : 0 < (C ∩ R).card := card_pos.2 ⟨c0, mem_inter.2 ⟨hc0, by
        rw [hR]; exact mem_vadd_finset.2 ⟨0, mem_fs.2 K.zero_mem, by simp⟩⟩⟩
      omega
    have hClt : C.card < (C ∪ R).card := by
      apply card_lt_card
      refine ⟨subset_union_left, fun h => hnot (subset_union_right.trans h)⟩
    have hd' : 0 < defi A B' (C ∪ R) := by unfold defi; omega
    have hB'n : B'.Nonempty := card_pos.1 (by omega)
    exact finish B' _ hT' hd' hB'n (claim4 B' hB'n (hT'.crit hd') (by omega)) subset_union_left hClt
  have claim6a : ∀ D : Finset G, D.Nonempty → A + D ≠ univ → A.card + D.card ≤ (A + D).card + 1 := by
    intro D hD hne
    obtain ⟨K, hK, h⟩ := mann hAn hD hne
    by_cases hKb : K = ⊥
    · subst hKb
      rw [fs_bot] at h
      have := card_le_card (subset_add_fs ⊥ A)
      omega
    · have := claim5 K hKb hK; omega
  have claim6b : ∀ D : Finset G, 2 ≤ D.card → (A + D).card < A.card + D.card → clo D = ⊤ := by
    intro D hD hcr
    by_contra hK
    have h1 := clo_bound hAn (card_pos.1 (by omega)) hcr
    by_cases hKb : clo D = ⊥
    · have := card_le_of_clo_bot hKb; omega
    · have := claim5 _ hKb hK; omega
  have hA3 : 3 ≤ A.card := by
    have h2 := h3c ⊥ hbt (by
      rw [fs_bot]
      have : A + fs ⊥ = A := by
        ext z; rw [mem_add_fs]; constructor
        · rintro ⟨y, hy, h⟩
          rw [AddSubgroup.mem_bot, sub_eq_zero] at h; rwa [h]
        · intro h; exact ⟨z, h, by simp⟩
      rw [this]; omega)
    have : A + fs ⊥ = A := by
      ext z; rw [mem_add_fs]; constructor
      · rintro ⟨y, hy, h⟩
        rw [AddSubgroup.mem_bot, sub_eq_zero] at h; rwa [h]
      · intro h; exact ⟨z, h, by simp⟩
    rw [this, fs_bot] at h2; omega
  have hcr := hT.crit hd0
  obtain ⟨g, hg0, hg2⟩ : ∃ g : G, g ≠ 0 ∧ 2 ≤ (B ∩ (g +ᵥ B)).card := by
    by_contra h; push Not at h
    obtain ⟨a1, h1, a2, h2, a3, h3, h12, h13, h23⟩ := two_lt_card.1 (show 2 < A.card by omega)
    have hint : ∀ p q : G, p ≠ q → ((p +ᵥ B) ∩ (q +ᵥ B)).card ≤ 1 := by
      intro p q hpq
      have := h (q - p) (sub_ne_zero.2 hpq.symm)
      have e : (p +ᵥ B) ∩ (q +ᵥ B) = p +ᵥ (B ∩ ((q - p) +ᵥ B)) := by
        rw [vadd_finset_inter, vadd_vadd, add_sub_cancel]
      rw [e, card_vadd_finset]; omega
    have hs : (a1 +ᵥ B) ∪ (a2 +ᵥ B) ∪ (a3 +ᵥ B) ⊆ A + B := by
      have : ∀ a ∈ A, a +ᵥ B ⊆ A + B := fun a ha z hz => by
        obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 hz; exact add_mem_add ha hb
      exact union_subset (union_subset (this _ h1) (this _ h2)) (this _ h3)
    have c1 := card_union_add_card_inter (a1 +ᵥ B) (a2 +ᵥ B)
    have c2 := card_union_add_card_inter ((a1 +ᵥ B) ∪ (a2 +ᵥ B)) (a3 +ᵥ B)
    have c3 := card_le_card hs
    have c4 := hint _ _ h12
    have c5 : (((a1 +ᵥ B) ∪ (a2 +ᵥ B)) ∩ (a3 +ᵥ B)).card ≤ 2 := by
      rw [union_inter_distrib_right]
      have := card_union_le ((a1 +ᵥ B) ∩ (a3 +ᵥ B)) ((a2 +ᵥ B) ∩ (a3 +ᵥ B))
      have := hint _ _ h13; have := hint _ _ h23; omega
    simp only [card_vadd_finset] at c1 c2
    omega
  -- the final uncrossing
  set B1 := B ∩ (g +ᵥ B) with hB1
  set B2 := B ∪ (g +ᵥ B) with hB2
  set C1 := C ∪ (-g +ᵥ C) with hC1
  set C2 := C ∩ (-g +ᵥ C) with hC2
  have cB := card_union_add_card_inter B (g +ᵥ B)
  have cC := card_union_add_card_inter C (-g +ᵥ C)
  rw [card_vadd_finset] at cB cC
  rw [← hB1, ← hB2] at cB
  rw [← hC1, ← hC2] at cC
  have hT1 : IsTrio A B1 C1 := by
    intro a ha b hb c hc e
    obtain ⟨hb1, hb2⟩ := mem_inter.1 hb
    rcases mem_union.1 hc with hc | hc
    · exact hT a ha b hb1 c hc e
    · obtain ⟨b', hb', rfl⟩ := mem_vadd_finset.1 hb2
      obtain ⟨c', hc', rfl⟩ := mem_vadd_finset.1 hc
      apply hT a ha b' hb' c' hc'
      rw [← e]; simp only [vadd_eq_add]; abel
  have hT2 : IsTrio A B2 C2 := by
    intro a ha b hb c hc e
    obtain ⟨hc1, hc2⟩ := mem_inter.1 hc
    rcases mem_union.1 hb with hb | hb
    · exact hT a ha b hb c hc1 e
    · obtain ⟨b', hb', rfl⟩ := mem_vadd_finset.1 hb
      obtain ⟨c', hc', rfl⟩ := mem_vadd_finset.1 hc2
      apply hT a ha b' hb' c' hc'
      rw [← e]; simp only [vadd_eq_add]; abel
  have hle : ∀ B' C' : Finset G, IsTrio A B' C' → B'.Nonempty → C'.Nonempty →
      A.card + B'.card + C'.card ≤ Fintype.card G + 1 := by
    intro B' C' hT' hB' hC'
    have h1 := hT'.card_le
    have h2 := claim6a B' hB' (fun h => by
      rw [h, card_univ] at h1
      have := hC'.card_pos; omega)
    omega
  have hB1n : B1.Nonempty := card_pos.1 (by omega)
  have l1 := hle B1 C1 hT1 hB1n (hCn.mono subset_union_left)
  have hC2n : C2.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    rw [h, card_empty] at cC
    omega
  have l2 := hle B2 C2 hT2 (hBn.mono subset_union_left) hC2n
  have hd1 : 0 < defi A B1 C1 := by unfold defi; omega
  refine finish B1 C1 hT1 hd1 hB1n (claim6b B1 hg2 (hT1.crit hd1)) subset_union_left ?_
  apply card_lt_card
  refine ⟨subset_union_left, fun h => hg0 ?_⟩
  have := hst (-g) fun c hc => by
    rw [add_comm]; exact h (mem_union_right _ (mem_vadd_finset.2 ⟨c, hc, rfl⟩))
  simpa using this

end

/-! ### Passing to the quotient by the stabilizer, and the double induction -/

section
universe u

variable {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 1000000 in
theorem quot_step {A B C : Finset G} (hM : IsMax A B C) (hd : 0 < defi A B C)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hCn : C.Nonempty)
    (hA : clo A = ⊤) (hB : clo B = ⊤) (hC : clo C = ⊤) {K : AddSubgroup G}
    (sA : Stb (fs K) A) (sB : Stb (fs K) B) (sC : Stb (fs K) C)
    (IH : ∀ [Fintype (G ⧸ K)] [DecidableEq (G ⧸ K)] (A' B' C' : Finset (G ⧸ K)), IsMax A' B' C' →
      0 < defi A' B' C' → A'.Nonempty → B'.Nonempty → C'.Nonempty → clo A' = ⊤ → clo B' = ⊤ →
      clo C' = ⊤ → Good A' B' C') : Good A B C := by
  classical
  haveI : Fintype (G ⧸ K) := Fintype.ofFinite _
  set q := QuotientAddGroup.mk' K with hq
  have hqs : Function.Surjective q := QuotientAddGroup.mk'_surjective K
  have hqe : ∀ x y, q x = q y ↔ x - y ∈ K := fun x y => by
    rw [← sub_eq_zero, ← map_sub, hq]; exact QuotientAddGroup.eq_zero_iff _
  have hmem : ∀ {S : Finset G}, Stb (fs K) S → ∀ g, q g ∈ S.image q ↔ g ∈ S := by
    intro S hS g
    constructor
    · intro h
      obtain ⟨s, hs, e⟩ := mem_image.1 h
      have := hS s hs (g - s) (mem_fs.2 ((hqe _ _).1 e.symm))
      simpa using this
    · exact mem_image_of_mem _
  have hcard : ∀ {S : Finset G}, Stb (fs K) S → S.card = (fs K).card * (S.image q).card := by
    intro S hS
    have := card_add_eq_mul_card_image K (coe_fs K) S
    rwa [add_eq_of_stb (mem_fs.2 K.zero_mem) hS] at this
  have hsumst : ∀ {S T : Finset G}, Stb (fs K) T → Stb (fs K) (S + T) := by
    intro S T hT x hx k hk
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_add.1 hx
    rw [add_assoc]; exact add_mem_add hs (hT t ht k hk)
  have hthird : ∀ {S T U : Finset G}, Stb (fs K) T → Stb (fs K) U → U = (-(S + T))ᶜ →
      U.image q = (-(S.image q + T.image q))ᶜ := by
    intro S T U hT hU h
    ext y
    obtain ⟨g, rfl⟩ := hqs y
    rw [hmem hU, mem_cn, ← image_add q, ← map_neg, hmem (hsumst hT), h, mem_cn]
  have hG : Fintype.card G = (fs K).card * Fintype.card (G ⧸ K) := by
    have : Stb (fs K) (univ : Finset G) := fun _ _ _ _ => mem_univ _
    have := hcard this
    rwa [image_univ_of_surjective hqs, card_univ, card_univ] at this
  have hclo : ∀ {S : Finset G}, clo S = ⊤ → clo (S.image q) = ⊤ := by
    intro S hS
    rw [← top_le_iff]
    intro y _
    obtain ⟨g, rfl⟩ := hqs y
    have h1 : clo S ≤ (clo (S.image q)).comap q := clo_le fun a ha a' ha' => by
      rw [AddSubgroup.mem_comap, map_sub]
      exact sub_mem_clo (mem_image_of_mem _ ha) (mem_image_of_mem _ ha')
    exact h1 (by rw [hS]; trivial)
  have hd' : 0 < defi (A.image q) (B.image q) (C.image q) := by
    unfold defi at hd ⊢
    rw [hcard sA, hcard sB, hcard sC, hG] at hd
    push_cast at hd
    have hk : (0 : ℤ) < (fs K).card := by exact_mod_cast fs_pos K
    refine pos_of_mul_pos_right (a := ((fs K).card : ℤ)) ?_ hk.le
    linarith
  obtain ⟨N, i, φ, hφ, hA', hB', hC'⟩ := IH _ _ _
    ⟨hthird sB sC hM.1, hthird sC sA hM.2.1, hthird sC sB hM.2.2⟩ hd'
    (hAn.image _) (hBn.image _) (hCn.image _) (hclo hA) (hclo hB) (hclo hC)
  have hφ' : Function.Surjective (φ.comp q) := hφ.comp hqs
  have hkc : kc (φ.comp q) = (fs K).card * kc φ := by
    have h1 := card_G hφ'
    have h2 := card_G hφ
    rw [hG, h2] at h1
    have hN : 0 < N := NeZero.pos N
    apply Nat.eq_of_mul_eq_mul_left hN
    rw [← h1]; ring
  have pull : ∀ {S : Finset G}, Stb (fs K) S →
      ((∃ x a, Near φ (S.image q) x a) ∧ QF φ (S.image q)) →
      ((∃ x a, Near (φ.comp q) S x a) ∧ QF (φ.comp q) S) := by
    rintro S hS ⟨⟨x, a, h1, h2, h3, h4⟩, ⟨e, he⟩⟩
    refine ⟨⟨x, a, ?_, h2, h3, ?_⟩, ⟨e, ?_⟩⟩
    · rw [← h1, image_image]; rfl
    · rw [hkc, hcard hS]
      calc (a - 1) * ((fs K).card * kc φ) = (fs K).card * ((a - 1) * kc φ) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_left h4 (fs_pos K)
    · intro s hs hne z hz
      rw [← hmem hS]
      exact he _ (mem_image_of_mem _ hs) hne _ hz
  exact ⟨N, i, φ.comp q, hφ', pull sA hA', pull sB hB', pull sC hC'⟩

theorem structure_aux (n : ℕ) : ∀ (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G],
    Fintype.card G ≤ n → ∀ A B C : Finset G, IsMax A B C → 0 < defi A B C → A.Nonempty →
    B.Nonempty → C.Nonempty → clo A = ⊤ → clo B = ⊤ → clo C = ⊤ → Good A B C := by
  induction n with
  | zero =>
    intro G _ _ _ h A B C _ _ hA
    obtain ⟨a, -⟩ := hA
    have := Fintype.card_pos_iff.2 ⟨a⟩; omega
  | succ n ihn =>
    intro G _ _ _ hGn
    have inner : ∀ m : ℕ, ∀ A B C : Finset G, Fintype.card G ≤ m + C.card → IsMax A B C →
        0 < defi A B C → A.Nonempty → B.Nonempty → C.Nonempty → clo A = ⊤ → clo B = ⊤ →
        clo C = ⊤ → Good A B C := by
      intro m
      induction m with
      | zero =>
        intro A B C hm hM _ hAn hBn _ _ _ _
        have := hM.trio.card_le
        have := (hAn.add hBn).card_pos
        omega
      | succ m ihm =>
        intro A B C hm hM hd hAn hBn hCn hA hB hC
        have hS : (A + B).Nonempty := hAn.add hBn
        obtain ⟨sA, sB, sC, hdef⟩ := kneser_trio hM hAn hBn hd
        by_cases hK : (A + B).addStabSubgroup hS = ⊥
        · -- trivial stabilizer: sort and apply `step`
          have hd1 : defi A B C = 1 := by
            have e : fs ((A + B).addStabSubgroup hS) = (A + B).addStab := by
              ext x; rw [mem_fs, mem_addStabSubgroup]
            rw [hdef, ← e, hK, fs_bot]; rfl
          have main : ∀ X Y Z : Finset G, IsMax X Y Z → defi X Y Z = 1 → C.card ≤ Z.card →
              X.Nonempty → Y.Nonempty → Z.Nonempty → clo X = ⊤ → clo Y = ⊤ → clo Z = ⊤ →
              X.card ≤ Y.card → Y.card ≤ Z.card → Good X Y Z := by
            intro X Y Z hM' hd' hCZ hX hY hZ cX cY cZ h1 h2
            refine step hM' h1 h2 hd' hX hY hZ cX cY cZ ?_
            intro A' B' C' hM'' hd'' hA' hB' hC' cA cB cC hlt
            exact ihm A' B' C' (by omega) hM'' hd'' hA' hB' hC' cA cB cC
          have d12 := defi_swap12 A B C
          have d23 := defi_swap23 A B C
          rcases le_total A.card B.card with h1 | h1 <;> rcases le_total B.card C.card with h2 | h2 <;>
            rcases le_total A.card C.card with h3 | h3
          · exact main A B C hM hd1 le_rfl hAn hBn hCn hA hB hC h1 h2
          · exact main A B C hM hd1 le_rfl hAn hBn hCn hA hB hC h1 h2
          · exact (main A C B hM.swap23 (by omega) h2 hAn hCn hBn hA hC hB h3 h2).swap23
          · exact (main C A B hM.swap23.swap12 (by
              rw [defi_swap12]; omega) h2 hCn hAn hBn hC hA hB h3 h1).swap12.swap23
          · exact (main B A C hM.swap12 (by omega) le_rfl hBn hAn hCn hB hA hC h1 h3).swap12
          · exact (main B C A hM.swap12.swap23 (by
              rw [defi_swap23]; omega) h3 hBn hCn hAn hB hC hA h2 h3).swap23.swap12
          · exact (main C B A hM.swap12.swap23.swap12 (by
              rw [defi_swap12, defi_swap23]; omega) (by omega) hCn hBn hAn hC hB hA h2
              h1).swap12.swap23.swap12
          · exact (main C B A hM.swap12.swap23.swap12 (by
              rw [defi_swap12, defi_swap23]; omega) (by omega) hCn hBn hAn hC hB hA h2
              h1).swap12.swap23.swap12
        · -- nontrivial stabilizer: quotient
          set K := (A + B).addStabSubgroup hS with hKdef
          have e : fs K = (A + B).addStab := by ext x; rw [mem_fs, mem_addStabSubgroup]
          rw [← e] at sA sB sC
          refine quot_step hM hd hAn hBn hCn hA hB hC sA sB sC ?_
          intro _ _ A' B' C' h1 h2 h3 h4 h5 h6 h7 h8
          refine ihn (G ⧸ K) ?_ A' B' C' h1 h2 h3 h4 h5 h6 h7 h8
          have hc : Fintype.card G = Fintype.card (G ⧸ K) * Nat.card K := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
            exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
          have hK2 : 2 ≤ Nat.card K := by
            by_contra h
            apply hK
            exact AddSubgroup.eq_bot_of_card_le K (by omega)
          have hpos : 0 < Fintype.card (G ⧸ K) := Fintype.card_pos
          have := Nat.mul_le_mul_left (Fintype.card (G ⧸ K)) hK2
          omega
    intro A B C
    exact inner (Fintype.card G) A B C (by omega)

/-- **Kemperman's structure theorem, first level** (finite abelian groups, trio form): a maximal
critical trio of nonempty sets, none inside a coset of a proper subgroup, is a chord. -/
theorem trio_structure {A B C : Finset G} (hM : IsMax A B C) (hd : 0 < defi A B C)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hCn : C.Nonempty)
    (hA : clo A = ⊤) (hB : clo B = ⊤) (hC : clo C = ⊤) : Good A B C :=
  structure_aux _ G le_rfl A B C hM hd hAn hBn hCn hA hB hC

end

end BridgePlan.Cited.Trio

#print axioms BridgePlan.Cited.Trio.trio_structure
