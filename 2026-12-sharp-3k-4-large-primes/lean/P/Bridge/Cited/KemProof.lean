import P.Bridge.Cited.KemMain
import P.Bridge.Cited.KemCore

/-!
# `KemCore` proved

* `pair_structure`: in a finite abelian group, a critical pair with `|A|, |B| ≥ 2`, aperiodic sum and
  `|A + B| ≤ |G| − 2` is either quasi-stable over a proper nonzero subgroup, or a pair of progressions
  with a common generating difference (an isomorphism `G ≅ ℤ/N` maps `A`, `B` onto intervals);
* `kemCore : KemCore`, the residue form;
* `kempermanHyp : Finite.KempermanHyp`, without any cited input.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.Trio

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem InCoset.qstab {H : AddSubgroup G} {X : Finset G} (h : InCoset H X) : QStab H X := by
  obtain ⟨x0, h0⟩ := h; exact ⟨x0, fun x hx hn => absurd (h0 x hx) hn⟩

theorem InCoset.ne_bot {H : AddSubgroup G} {X : Finset G} (h : InCoset H X) (h2 : 2 ≤ X.card) :
    H ≠ ⊥ := by
  rintro rfl
  obtain ⟨x0, h0⟩ := h
  have : X.card ≤ 1 := by
    rw [card_le_one]; intro a ha b hb
    have e1 := h0 a ha; have e2 := h0 b hb
    rw [AddSubgroup.mem_bot, sub_eq_zero] at e1 e2; rw [e1, e2]
  omega

theorem QF.qstab {N : ℕ} [NeZero N] {φ : G →+ ZMod N} (hφ : Function.Surjective φ) {X : Finset G}
    (h : QF φ X) : QStab φ.ker X := by
  obtain ⟨e, he⟩ := h
  obtain ⟨x0, rfl⟩ := hφ e
  refine ⟨x0, fun x hx hn h hh => he x hx (fun hc => hn ?_) _ ?_⟩
  · rw [AddMonoidHom.mem_ker, map_sub, hc, sub_self]
  · rw [map_add, AddMonoidHom.mem_ker.1 hh, add_zero]

/-- Critical pairs with aperiodic sum in a finite abelian group (Kemperman, first level). -/
theorem pair_structure {A B : Finset G} (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hcr : (A + B).card + 1 = A.card + B.card) (hG : (A + B).card + 2 ≤ Fintype.card G)
    (hap : ∀ g ∈ (A + B).addStab, g = 0) :
    (∃ H : AddSubgroup G, H ≠ ⊥ ∧ H ≠ ⊤ ∧ QStab H A ∧ QStab H B) ∨
      ∃ (N : ℕ) (_ : NeZero N) (φ : G →+ ZMod N) (x y : ZMod N), Function.Bijective φ ∧
        A.image φ = I x A.card ∧ B.image φ = I y B.card := by
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBn : B.Nonempty := card_pos.1 (by omega)
  -- the sum determines both sides (Kneser)
  have hmax : ∀ {X Y Z : Finset G}, X.Nonempty → Y.Nonempty → X ⊆ Z → Z + Y = X + Y →
      (∀ g ∈ (X + Y).addStab, g = 0) → (X + Y).card + 1 = X.card + Y.card → Z = X := by
    intro X Y Z hX hY hXZ e hst hc
    have hS : (X + Y).Nonempty := hX.add hY
    have h1 := add_kneser Z Y
    rw [e] at h1
    have h2 : (X + Y).addStab.card ≤ 1 := card_le_one.2 fun a ha b hb => by rw [hst a ha, hst b hb]
    have h3 := card_le_card (subset_add_addStab (X := Z) hS)
    have h4 := card_le_card (subset_add_addStab (X := Y) hS)
    exact (eq_of_subset_of_card_le hXZ (by omega)).symm
  set C := (-(A + B))ᶜ with hC
  have hCc := card_compl_neg (A + B)
  rw [← hC] at hCc
  have hT : IsTrio A B C := fun a ha b hb c hc e => mem_cn.1 hc (by
    rw [show -c = a + b by rw [neg_eq_iff_add_eq_zero, add_comm]; exact e]; exact add_mem_add ha hb)
  have hM : IsMax A B C := by
    refine ⟨rfl, ?_, ?_⟩
    · symm
      have hs : A ⊆ (-(B + C))ᶜ := fun a ha => mem_cn.2 (hT.swap12.swap23.neg_notMem ha)
      refine hmax hAn hBn hs ?_ hap hcr
      apply Subset.antisymm _ (add_subset_add_right hs)
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
      by_contra hcon
      apply mem_cn.1 ha
      exact mem_add.2 ⟨b, hb, -(a + b), by rw [hC, mem_cn, neg_neg]; exact hcon, by abel⟩
    · symm
      have hs : B ⊆ (-(A + C))ᶜ := fun a ha => mem_cn.2 (hT.swap23.neg_notMem ha)
      refine hmax hBn hAn hs ?_ (by rwa [add_comm]) (by rw [add_comm B A]; omega)
      apply Subset.antisymm _ (add_subset_add_right hs)
      intro z hz
      obtain ⟨b, hb, a, ha, rfl⟩ := mem_add.1 hz
      by_contra hcon
      apply mem_cn.1 hb
      exact mem_add.2 ⟨a, ha, -(b + a), by
        rw [hC, mem_cn, neg_neg, add_comm A B]; exact hcon, by abel⟩
  have hC2 : 2 ≤ C.card := by omega
  have hCn : C.Nonempty := card_pos.1 (by omega)
  have hd : 0 < defi A B C := by unfold defi; omega
  by_cases cA : clo A = ⊤
  · by_cases cB : clo B = ⊤
    · by_cases cC : clo C = ⊤
      · obtain ⟨N, i, φ, hφ, ⟨⟨x, a, hNA⟩, qA⟩, ⟨⟨y, b, hNB⟩, qB⟩, -⟩ :=
          trio_structure hM hd hAn hBn hCn cA cB cC
        by_cases hk : φ.ker = ⊥
        · right
          have hinj : Function.Injective φ := (AddMonoidHom.ker_eq_bot_iff φ).1 hk
          have key : ∀ {X : Finset G} {x : ZMod N} {a : ℕ}, Near φ X x a → X.image φ = I x X.card := by
            intro X x a h
            have h1 := card_image_of_injective X hinj
            rw [h.1, card_I (by have := h.2.2.1; omega)] at h1
            rw [← h1]; exact h.1
          exact ⟨N, i, φ, x, y, ⟨hinj, hφ⟩, key hNA, key hNB⟩
        · left
          refine ⟨φ.ker, hk, ?_, qA.qstab hφ, qB.qstab hφ⟩
          intro h
          have := img_two hφ (by have := hNA.2.2.1; omega) cA
          have h1 : (A.image φ).card ≤ 1 := by
            rw [card_le_one]; intro u hu v hv
            obtain ⟨p, -, rfl⟩ := mem_image.1 hu; obtain ⟨q, -, rfl⟩ := mem_image.1 hv
            have hp : p ∈ φ.ker := by rw [h]; trivial
            have hq : q ∈ φ.ker := by rw [h]; trivial
            rw [AddMonoidHom.mem_ker.1 hp, AddMonoidHom.mem_ker.1 hq]
          omega
      · obtain ⟨H, h1, h2, h3, h4⟩ := beat (A := C) (B := A) (C := B) hM.swap23.swap12
          (by rw [defi_swap12, defi_swap23]; exact hd) hCn cC (fun a ha a' ha' => sub_mem_clo ha ha')
        exact Or.inl ⟨H, h2.ne_bot hC2, h1, h3, h4⟩
    · obtain ⟨H, h1, h2, h3, -⟩ := beat hM.swap12 (by rw [defi_swap12]; exact hd) hBn cB
        (fun a ha a' ha' => sub_mem_clo ha ha')
      exact Or.inl ⟨H, h2.ne_bot hB2, h1, h3, h2.qstab⟩
  · obtain ⟨H, h1, h2, h3, -⟩ := beat hM hd hAn cA (fun a ha a' ha' => sub_mem_clo ha ha')
    exact Or.inl ⟨H, h2.ne_bot hA2, h1, h2.qstab, h3⟩

end BridgePlan.Cited.Trio

namespace BridgePlan.Cited

open BridgePlan.Finite Trio

/-- Subgroups of `ℤ/n` are the multiples of their index. -/
theorem mem_iff_index_dvd {N : ℕ} [NeZero N] (H : AddSubgroup (ZMod N)) (z : ℤ) :
    (z : ZMod N) ∈ H ↔ (H.index : ℤ) ∣ z := by
  set r : ZMod N ⧸ H := QuotientAddGroup.mk' H 1
  have h1 : ∀ z : ℤ, QuotientAddGroup.mk' H (z : ZMod N) = z • r := fun z => by
    rw [← map_zsmul]; simp
  have h2 : ∀ y : ZMod N ⧸ H, y ∈ AddSubgroup.zmultiples r := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective g
    rw [h1]; exact AddSubgroup.zsmul_mem_zmultiples r z
  have h3 : addOrderOf r = H.index := addOrderOf_eq_card_of_forall_mem_zmultiples h2
  rw [← h3, addOrderOf_dvd_iff_zsmul_eq_zero, ← h1]
  exact (QuotientAddGroup.eq_zero_iff _).symm

theorem fullOut_of_qstab {N : ℕ} [NeZero N] {H : AddSubgroup (ZMod N)} {P : Finset ℤ}
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x < (N : ℤ)) (hne : P.Nonempty)
    (h : QStab H (P.image (fun z : ℤ => (z : ZMod N)))) : ∃ x0 ∈ P, FullOut N H.index P x0 := by
  obtain ⟨w, hw⟩ := h
  have hmem : ∀ x : ℤ, 0 ≤ x → x < N → ((x : ZMod N) ∈ P.image (fun z : ℤ => (z : ZMod N))) →
      x ∈ P := by
    intro x h0 h1 hx
    obtain ⟨p, hp, e⟩ := mem_image.1 hx
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 e
    rw [Int.emod_eq_of_lt (hP p hp).1 (hP p hp).2, Int.emod_eq_of_lt h0 h1] at this
    rwa [← this]
  have main : ∀ x ∈ P, (x : ZMod N) - w ∉ H → ∀ x', 0 ≤ x' → x' < (N : ℤ) →
      x' % (H.index : ℤ) = x % H.index → x' ∈ P := by
    intro x hx hn x' h0 h1 e
    apply hmem x' h0 h1
    have := hw _ (mem_image_of_mem _ hx) hn ((x' - x : ℤ) : ZMod N)
      ((mem_iff_index_dvd H _).2 (Int.ModEq.dvd (show x ≡ x' [ZMOD H.index] from e.symm)))
    simpa using this
  by_cases hex : ∃ x0 ∈ P, (x0 : ZMod N) - w ∈ H
  · obtain ⟨x0, hx0, h0⟩ := hex
    refine ⟨x0, hx0, fun x hx hne' => main x hx fun hc => hne' ?_⟩
    have h1 := H.sub_mem h0 hc
    rw [sub_sub_sub_cancel_right, ← Int.cast_sub, mem_iff_index_dvd] at h1
    exact Int.modEq_of_dvd h1
  · push Not at hex
    obtain ⟨x0, hx0⟩ := hne
    exact ⟨x0, hx0, fun x hx _ => main x hx (hex x hx)⟩

theorem ap_of_interval {N M : ℕ} [NeZero N] [NeZero M] {φ : ZMod N →+ ZMod M}
    (hinj : Function.Injective φ) {P : Finset ℤ} (hP : ∀ x ∈ P, 0 ≤ x ∧ x < (N : ℤ)) {g d : ℤ}
    (hd : φ (d : ZMod N) = 1)
    (h : (P.image (fun z : ℤ => (z : ZMod N))).image φ = I (φ (g : ZMod N)) P.card) :
    P = (range P.card).image (fun i : ℕ => (g + i * d) % (N : ℤ)) := by
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hφ : ∀ i : ℕ, φ ((g + i * d : ℤ) : ZMod N) = φ (g : ZMod N) + i := by
    intro i
    have : ((g + i * d : ℤ) : ZMod N) = (g : ZMod N) + i • (d : ZMod N) := by
      push_cast; rw [nsmul_eq_mul]
    rw [this, map_add, map_nsmul, hd]; simp
  ext p
  rw [mem_image]
  constructor
  · intro hp
    have : φ (p : ZMod N) ∈ I (φ (g : ZMod N)) P.card := by
      rw [← h]; exact mem_image_of_mem _ (mem_image_of_mem _ hp)
    obtain ⟨i, hi, e⟩ := mem_I.1 this
    refine ⟨i, mem_range.2 hi, ?_⟩
    rw [← hφ] at e
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 (hinj e)
    rwa [Int.emod_eq_of_lt (hP p hp).1 (hP p hp).2] at this
  · rintro ⟨i, hi, rfl⟩
    have : φ ((g + i * d : ℤ) : ZMod N) ∈ (P.image (fun z : ℤ => (z : ZMod N))).image φ := by
      rw [h, hφ]; exact mem_I.2 ⟨i, mem_range.1 hi, rfl⟩
    obtain ⟨u, hu, e⟩ := mem_image.1 this
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 (hinj e)
    rw [Int.emod_eq_of_lt (hP p hp).1 (hP p hp).2] at this
    rwa [← this]

/-- **The core of Kemperman's structure theorem**, proved from Kneser's theorem. -/
theorem kemCore : KemCore := by
  intro n P Q hn hP hQ hP2 hQ2 hcr hS2 hap
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
  haveI : NeZero N := ⟨by rintro rfl; simp at hn⟩
  set c : ℤ → ZMod N := fun z => (z : ZMod N) with hc
  have hinjc : ∀ {X : Finset ℤ}, (∀ x ∈ X, 0 ≤ x ∧ x < (N : ℤ)) → (X.image c).card = X.card := by
    intro X hX
    rw [card_image_of_injOn]
    intro a ha b hb e
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 e
    rwa [Int.emod_eq_of_lt (hX a ha).1 (hX a ha).2, Int.emod_eq_of_lt (hX b hb).1 (hX b hb).2] at this
  have hsum : (P + Q).image c = P.image c + Q.image c := image_add (Int.castAddHom (ZMod N))
  have hcS : (resid (P + Q) N).card = (P.image c + Q.image c).card := by
    rw [← hsum]; exact card_image_emod' N (P + Q)
  have hmemS : ∀ s : ℤ, s % N ∈ resid (P + Q) N ↔ c s ∈ P.image c + Q.image c := by
    intro s; rw [← hsum]; exact mem_image_emod' N (P + Q) s
  have hPn : P.Nonempty := card_pos.1 (by omega)
  have hQn : Q.Nonempty := card_pos.1 (by omega)
  have hstab : ∀ g ∈ (P.image c + Q.image c).addStab, g = 0 := by
    intro g hg
    by_contra hg0
    have hgv : (0 : ℤ) < g.val := by
      have := ZMod.val_ne_zero g |>.2 hg0
      omega
    obtain ⟨s, hs, hns⟩ := hap g.val hgv (by exact_mod_cast ZMod.val_lt g)
    apply hns
    obtain ⟨w, hw, rfl⟩ := mem_resid.1 hs
    rw [Int.emod_add_emod, hmemS]
    have h1 : c w ∈ P.image c + Q.image c := (hmemS w).1 hs
    have := (mem_addStab' ((hPn.image c).add (hQn.image c))).1 hg _ h1
    simpa [hc, add_comm] using this
  rw [hcS] at hcr hS2
  rcases pair_structure (A := P.image c) (B := Q.image c) (by rw [hinjc hP]; exact hP2)
    (by rw [hinjc hQ]; exact hQ2) (by rw [hinjc hP, hinjc hQ]; omega) (by rw [ZMod.card]; omega)
    hstab with ⟨H, hHb, hHt, qP, qQ⟩ | ⟨M, i, φ, x, y, hφ, hPi, hQi⟩
  · right
    have hidx : Nat.card H * H.index = N := by rw [AddSubgroup.card_mul_index, Nat.card_zmod]
    have hH2 : 2 ≤ Nat.card H := by
      by_contra h; exact hHb (AddSubgroup.eq_bot_of_card_le H (by omega))
    have hk1 : H.index ≠ 1 := fun h => hHt (AddSubgroup.index_eq_one.1 h)
    have hk0 : H.index ≠ 0 := by
      intro h; rw [h, mul_zero] at hidx; exact NeZero.ne N hidx.symm
    obtain ⟨x0, hx0, fP⟩ := fullOut_of_qstab hP hPn qP
    obtain ⟨y0, hy0, fQ⟩ := fullOut_of_qstab hQ hQn qQ
    refine ⟨H.index, by omega, ?_, ⟨Nat.card H, ?_⟩, x0, hx0, y0, hy0, fP, fQ⟩
    · have := Nat.mul_le_mul_right H.index hH2
      omega
    · rw [mul_comm]; exact_mod_cast hidx.symm
  · left
    have hMN : M = N := by
      have := Fintype.card_of_bijective hφ
      rw [ZMod.card, ZMod.card] at this; exact this.symm
    subst hMN
    obtain ⟨g0, hg0⟩ := hφ.2 x; obtain ⟨g, rfl⟩ := ZMod.intCast_surjective g0
    obtain ⟨g1, hg1⟩ := hφ.2 y; obtain ⟨g', rfl⟩ := ZMod.intCast_surjective g1
    obtain ⟨d0, hd0⟩ := hφ.2 1; obtain ⟨d, rfl⟩ := ZMod.intCast_surjective d0
    refine ⟨g, g', d, ap_of_interval hφ.1 hP hd0 (by rw [hg0, ← hinjc hP]; exact hPi),
      ap_of_interval hφ.1 hQ hd0 (by rw [hg1, ← hinjc hQ]; exact hQi), ?_⟩
    have hgcd : Int.gcd d M = 1 := by
      obtain ⟨e, he⟩ : (Int.gcd d M) ∣ M := by exact_mod_cast Int.gcd_dvd_right d (M : ℤ)
      obtain ⟨f, hf⟩ := Int.gcd_dvd_left d (M : ℤ)
      have h1 : ((e : ℕ) : ZMod M) = 0 := by
        have h2 : φ (e • (d : ZMod M)) = e := by rw [map_nsmul, hd0]; simp
        rw [← h2]
        have : e • (d : ZMod M) = 0 := by
          have h3 : ((e * d : ℤ) : ZMod M) = 0 := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
            refine ⟨f, ?_⟩
            have he' : (M : ℤ) = (Int.gcd d M : ℤ) * e := by exact_mod_cast he
            calc (e : ℤ) * d = e * ((Int.gcd d M : ℤ) * f) := by rw [← hf]
              _ = ((Int.gcd d M : ℤ) * e) * f := by ring
              _ = _ := by rw [← he']
          rw [nsmul_eq_mul]; push_cast at h3; exact h3
        rw [this, map_zero]
      rw [ZMod.natCast_eq_zero_iff] at h1
      have hMpos : 0 < M := NeZero.pos M
      have hepos : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · rw [h, mul_zero] at he; omega
        · exact h
      have h2 := Nat.le_of_dvd hepos h1
      have h3 : Int.gcd d M * e ≤ 1 * e := by omega
      have h4 := Nat.le_of_mul_le_mul_right h3 hepos
      have h5 : Int.gcd d M ≠ 0 := by intro h; rw [h, zero_mul] at he; omega
      omega
    rw [hgcd]
    push_cast
    rw [Int.ediv_one]
    omega

/-- **`Finite.KempermanHyp`**, with no cited input. -/
theorem kempermanHyp : KempermanHyp := kempermanHyp_of_core kemCore

end BridgePlan.Cited

#print axioms BridgePlan.Cited.kemCore
#print axioms BridgePlan.Cited.kempermanHyp
