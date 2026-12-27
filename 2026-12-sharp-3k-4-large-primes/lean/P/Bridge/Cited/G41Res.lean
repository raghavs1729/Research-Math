import P.Bridge.Cited.G41Dual

/-!
# Grynkiewicz's Theorem 4.1: reduction of `Finite.Gry41Hyp` to its core

* `Gry41Body`: the body of `Finite.Gry41Hyp` (TC9.lean), restated verbatim (TC9 is not imported, to
  keep the dependency chain short).
* `G41Core` (the remaining cited input): in a cyclic group `ℤ/N`, a pair `(A, B)` with `|A|, |B| ≥ 4`,
  `|A + B| = |A| + |B|`, aperiodic sum, non-extendible on both sides, both generating and neither
  quasi-periodic satisfies (16). This is the case of Theorem 4.1 of Grynkiewicz (arXiv:0710.1041v1,
  pp. 12–13) where the quasi-periodic alternative is excluded by hypothesis: with quasi-period `G` the
  types (V)–(VII) need a side of size `≤ 3` and type (VIII) a Klein subgroup, absent in `ℤ/N`.
* `group_red`: any pair with `|A|, |B| ≥ 4`, `|A + B| = |A| + |B|` and aperiodic sum satisfies (16) or has a
  common proper nonzero quasi-period (extendible side: `e16_of_ext`; non-generating side: Lemma 4.5;
  quasi-periodic side: `qp_reduce`, Lemma 4.6).
* `qs0_crit`: the quotient of a quasi-stable pair with `|P + Q| = |P| + |Q|` and aperiodic sum is critical
  (residue form; the deficiency-0 analogue of `qs_crit`).
* **`gry41Body_of_core : G41Core → Gry41Body`**.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited

open BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The body of `Finite.Gry41Hyp`, verbatim. -/
def Gry41Body : Prop :=
  ∀ (n : ℤ) (P Q : Finset ℤ), 0 < n → (∀ x ∈ P, 0 ≤ x ∧ x < n) → (∀ y ∈ Q, 0 ≤ y ∧ y < n) →
    4 ≤ P.card → 4 ≤ Q.card → ((resid (P + Q) n).card : ℤ) = P.card + Q.card →
    Aper n (resid (P + Q) n) →
    (∃ α β : ℤ, 0 ≤ α ∧ α < n ∧ 0 ≤ β ∧ β < n ∧
      ((resid (insert α P + insert β Q) n).card : ℤ) + 1 = (insert α P).card + (insert β Q).card) ∨
    ∃ k : ℤ, 2 ≤ k ∧ k < n ∧ k ∣ n ∧ ∃ x0 ∈ P, ∃ y0 ∈ Q,
      (∀ x ∈ P, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < n → x' % k = x % k → x' ∈ P) ∧
      (∀ y ∈ Q, y % k ≠ y0 % k → ∀ y', 0 ≤ y' → y' < n → y' % k = y % k → y' ∈ Q) ∧
      ((resid (resid P k + resid Q k) k).card : ℤ) + 1 = (resid P k).card + (resid Q k).card ∧
      (∀ x ∈ P, ∀ y ∈ Q, (x + y) % k = (x0 + y0) % k → x % k = x0 % k ∧ y % k = y0 % k)

section QS0

variable {n k x0 y0 : ℤ} {P Q : Finset ℤ}

theorem qs0_crit (hk : 0 < k) (hkn : k < n) (hkd : k ∣ n) (hn : 0 < n)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x < n) (hQ : ∀ y ∈ Q, 0 ≤ y ∧ y < n) (hx0 : x0 ∈ P) (hy0 : y0 ∈ Q)
    (hfP : FullOut n k P x0) (hfQ : FullOut n k Q y0) (hap : Aper n (resid (P + Q) n))
    (hcr : ((resid (P + Q) n).card : ℤ) = P.card + Q.card) :
    ((resid (resid P k + resid Q k) k).card : ℤ) + 1 = (resid P k).card + (resid Q k).card := by
  have huq := qs_uniq hk hkn hkd hn hfP hfQ hap
  set S := resid (P + Q) n with hSdef
  set c := (x0 + y0) % k with hc
  have hSb : ∀ s ∈ S, 0 ≤ s ∧ s < n := fun s hs => resid_bd hn hs
  have hcS : c ∈ resid S k :=
    mem_resid.2 ⟨(x0 + y0) % n, mem_resid.2 ⟨x0 + y0, add_mem_add hx0 hy0, rfl⟩, emod_emod' hkd _⟩
  have hSfull : ∀ s ∈ S, s % k ≠ c → ∀ s', 0 ≤ s' → s' < n → s' % k = s % k → s' ∈ S := by
    intro s hs hsc s' h0 h1 e
    obtain ⟨_, hw, rfl⟩ := mem_resid.1 hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
    rw [emod_emod' hkd] at hsc e
    have hnot : ¬ (x % k = x0 % k ∧ y % k = y0 % k) := by
      rintro ⟨h1, h2⟩; apply hsc; rw [hc, Int.add_emod, h1, h2, ← Int.add_emod]
    refine mem_resid.2 ?_
    by_cases hxe : x % k = x0 % k
    · have hye : y % k ≠ y0 % k := fun h => hnot ⟨hxe, h⟩
      refine ⟨x + (s' - x) % n, add_mem_add hx (shift_mem hk hkd hn hfQ hy hye ?_), ?_⟩
      · apply Int.ModEq.eq; apply Int.modEq_of_dvd
        have := (show s' ≡ x + y [ZMOD k] from e).dvd
        have : y - (s' - x) = (x + y - s') := by ring
        rw [this]; exact (show s' ≡ x + y [ZMOD k] from e).dvd
      · rw [Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt h0 h1]
    · refine ⟨(s' - y) % n + y, add_mem_add (shift_mem hk hkd hn hfP hx hxe ?_) hy, ?_⟩
      · apply Int.ModEq.eq; apply Int.modEq_of_dvd
        have : x - (s' - y) = (x + y - s') := by ring
        rw [this]; exact (show s' ≡ x + y [ZMOD k] from e).dvd
      · rw [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt h0 h1]
  have hx0P : x0 % k ∈ resid P k := mem_resid.2 ⟨x0, hx0, rfl⟩
  have hy0Q : y0 % k ∈ resid Q k := mem_resid.2 ⟨y0, hy0, rfl⟩
  have eP := card_split hk hkd hn hP hx0P (fun x hx hxe => hfP x hx hxe)
  have eQ := card_split hk hkd hn hQ hy0Q (fun y hy hye => hfQ y hy hye)
  have eS := card_split hk hkd hn hSb hcS hSfull
  set P0 := P.filter (fun x => x % k = x0 % k)
  set Q0 := Q.filter (fun y => y % k = y0 % k)
  set S0 := S.filter (fun s => s % k = c)
  have hP0 : 1 ≤ (P0.card : ℤ) := by exact_mod_cast card_pos.2 ⟨x0, (mem_filter.2 ⟨hx0, rfl⟩ : x0 ∈ P0)⟩
  have hQ0 : 1 ≤ (Q0.card : ℤ) := by exact_mod_cast card_pos.2 ⟨y0, (mem_filter.2 ⟨hy0, rfl⟩ : y0 ∈ Q0)⟩
  have hck : 0 ≤ c ∧ c < k := ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩
  have hS0h := card_fib_le (X := S) hk hkd hn hSb hck.1 hck.2
  have hP0h := card_fib_le (X := P) hk hkd hn hP (Int.emod_nonneg x0 hk.ne') (Int.emod_lt_of_pos x0 hk)
  have hQ0h := card_fib_le (X := Q) hk hkd hn hQ (Int.emod_nonneg y0 hk.ne') (Int.emod_lt_of_pos y0 hk)
  -- translates of `P0`, `Q0` lie in `S0`
  have hinj : ∀ (t : ℤ) (X : Finset ℤ), (∀ x ∈ X, 0 ≤ x ∧ x < n) →
      Set.InjOn (fun x => (x + t) % n) (X : Set ℤ) := by
    intro t X hX a ha b hb e
    have hab := (show a + t ≡ b + t [ZMOD n] from e)
    have := Int.ModEq.add_right_cancel' t hab
    have ha' := hX a ha; have hb' := hX b hb
    rwa [Int.ModEq, Int.emod_eq_of_lt ha'.1 ha'.2, Int.emod_eq_of_lt hb'.1 hb'.2] at this
  have hPS : (P0.card : ℤ) ≤ S0.card := by
    rw [← card_image_of_injOn (hinj y0 P0 fun x hx => hP x (mem_filter.1 hx).1)]
    refine Nat.cast_le.2 (card_le_card fun s hs => ?_)
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
    obtain ⟨hx, e⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_resid.2 ⟨x + y0, add_mem_add hx hy0, rfl⟩, ?_⟩
    rw [emod_emod' hkd, hc, Int.add_emod, e, ← Int.add_emod]
  have hQS : (Q0.card : ℤ) ≤ S0.card := by
    rw [← card_image_of_injOn (hinj x0 Q0 fun y hy => hQ y (mem_filter.1 hy).1)]
    refine Nat.cast_le.2 (card_le_card fun s hs => ?_)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hs
    obtain ⟨hy, e⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨mem_resid.2 ⟨x0 + y, add_mem_add hx0 hy, by rw [add_comm]⟩, ?_⟩
    rw [emod_emod' hkd, hc, Int.add_emod, e, ← Int.add_emod, add_comm]
  have hres : resid (resid P k + resid Q k) k = resid S k := by
    rw [resid_add, hSdef, resid_resid' _ hkd]
  rw [hres]
  set h := n / k
  set a := ((resid P k).card : ℤ)
  set b := ((resid Q k).card : ℤ)
  set d := ((resid S k).card : ℤ)
  have hh : 0 ≤ h := by linarith
  rcases lt_trichotomy d (a + b - 1) with hlt | heq | hgt
  · have : h * (d - 1) ≤ h * (a + b - 3) := mul_le_mul_of_nonneg_left (by linarith) hh
    nlinarith
  · linarith
  · exfalso
    have : h * (a + b - 1) ≤ h * (d - 1) := mul_le_mul_of_nonneg_left (by linarith) hh
    -- the class of `y0` is full in `Q`, so `Q` and the sum are `k`-periodic
    have hQ0full : (Q0.card : ℤ) = h := by nlinarith
    have hQ0eq : Q0 = cls n k (y0 % k) := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hy, e⟩ := mem_filter.1 hy
        exact mem_filter.2 ⟨mem_Ico.2 (hQ y hy), e⟩
      · have := card_cls hk hkd hn (Int.emod_nonneg y0 hk.ne') (Int.emod_lt_of_pos y0 hk)
        omega
    have hQall : ∀ y ∈ Q, ∀ y', 0 ≤ y' → y' < n → y' % k = y % k → y' ∈ Q := by
      intro y hy y' h0 h1 e
      by_cases hye : y % k = y0 % k
      · have : y' ∈ cls n k (y0 % k) := mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, by rw [e, hye]⟩
        rw [← hQ0eq] at this; exact (mem_filter.1 this).1
      · exact hfQ y hy hye y' h0 h1 e
    obtain ⟨s, hs, hs'⟩ := hap k hk hkn
    apply hs'
    obtain ⟨_, hw, rfl⟩ := mem_resid.1 hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
    have hyk : (y + k) % n ∈ Q := hQall y hy _ (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn)
      (by rw [emod_emod' hkd, Int.add_emod_right])
    refine mem_resid.2 ⟨x + (y + k) % n, add_mem_add hx hyk, ?_⟩
    rw [Int.add_emod_emod, Int.emod_add_emod, add_assoc]

end QS0

namespace G41

open Trio

/-- **The core of Theorem 4.1** (the remaining cited input; see the module doc). -/
def G41Core : Prop :=
  ∀ (N : ℕ) (_ : NeZero N) (A B : Finset (ZMod N)), 4 ≤ A.card → 4 ≤ B.card →
    (A + B).card = A.card + B.card → Ape (A + B) → NonExt A B → NonExt B A → Gen A → Gen B →
    ¬ QP A → ¬ QP B → E16 A B

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem clo_ne_bot {X : Finset G} (h2 : 2 ≤ X.card) : clo X ≠ ⊥ := by
  intro hb
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < X.card by omega)
  have := sub_mem_clo hx hy
  rw [hb, AddSubgroup.mem_bot, sub_eq_zero] at this
  exact hxy this.symm

theorem qstab_clo_self {X : Finset G} (hX : X.Nonempty) : QStab (clo X) X := by
  obtain ⟨x0, hx0⟩ := hX
  exact ⟨x0, fun x hx hn => absurd (sub_mem_clo hx0 hx) hn⟩

/-- Reduction to the core, in a finite abelian group. -/
theorem group_red {A B : Finset G}
    (hcore : NonExt A B → NonExt B A → Gen A → Gen B → ¬ QP A → ¬ QP B → E16 A B)
    (hA4 : 4 ≤ A.card) (hB4 : 4 ≤ B.card) (hc : (A + B).card = A.card + B.card)
    (hap : Ape (A + B)) :
    E16 A B ∨ ∃ K : AddSubgroup G, K ≠ ⊥ ∧ K ≠ ⊤ ∧ QStab K A ∧ QStab K B := by
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBn : B.Nonempty := card_pos.1 (by omega)
  by_cases hnA : NonExt A B
  swap; · exact Or.inl (e16_of_ext hc hBn hnA)
  by_cases hnB : NonExt B A
  swap; · exact Or.inl (e16_of_ext' hc hAn hnB)
  by_cases hgA : Gen A
  swap
  · exact Or.inr ⟨clo A, clo_ne_bot (by omega), hgA, qstab_clo_self hAn,
      lem45 hc hap hnB (by omega)⟩
  by_cases hgB : Gen B
  swap
  · exact Or.inr ⟨clo B, clo_ne_bot (by omega), hgB,
      lem45 (A := B) (B := A) (by rw [add_comm]; omega) (by rwa [add_comm]) hnA (by omega),
      qstab_clo_self hBn⟩
  by_cases hqA : QP A
  · exact Or.inr (qp_reduce hc hap hnA hnB hqA)
  by_cases hqB : QP B
  · obtain ⟨K, h1, h2, h3, h4⟩ := qp_reduce (A := B) (B := A) (by rw [add_comm]; omega)
      (by rwa [add_comm]) hnB hnA hqB
    exact Or.inr ⟨K, h1, h2, h4, h3⟩
  exact Or.inl (hcore hnA hnB hgA hgB hqA hqB)

end G41

open G41 Trio

/-- **`Finite.Gry41Hyp` from the core `G41Core`.** -/
theorem gry41Body_of_core (hC : G41Core) : Gry41Body := by
  intro n P Q hn hP hQ hP4 hQ4 hcard hap
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
  haveI : NeZero N := ⟨by rintro rfl; simp at hn⟩
  set c : ℤ → ZMod N := fun z => (z : ZMod N) with hc
  have hinjc : ∀ {X : Finset ℤ}, (∀ x ∈ X, 0 ≤ x ∧ x < (N : ℤ)) → (X.image c).card = X.card := by
    intro X hX
    rw [card_image_of_injOn]
    intro a ha b hb e
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 e
    rwa [Int.emod_eq_of_lt (hX a ha).1 (hX a ha).2, Int.emod_eq_of_lt (hX b hb).1 (hX b hb).2] at this
  have hsumg : ∀ X Y : Finset ℤ, (X + Y).image c = X.image c + Y.image c :=
    fun X Y => image_add (Int.castAddHom (ZMod N))
  have hsum : (P + Q).image c = P.image c + Q.image c := hsumg P Q
  have hcS : (resid (P + Q) N).card = (P.image c + Q.image c).card := by
    rw [← hsum]; exact card_image_emod' N (P + Q)
  have hmemS : ∀ s : ℤ, s % N ∈ resid (P + Q) N ↔ c s ∈ P.image c + Q.image c := by
    intro s; rw [← hsum]; exact mem_image_emod' N (P + Q) s
  have hPn : P.Nonempty := card_pos.1 (by omega)
  have hQn : Q.Nonempty := card_pos.1 (by omega)
  have hstab : Ape (P.image c + Q.image c) := by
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
  have hP4' : 4 ≤ (P.image c).card := by rw [hinjc hP]; exact hP4
  have hQ4' : 4 ≤ (Q.image c).card := by rw [hinjc hQ]; exact hQ4
  rcases group_red (fun h1 h2 h3 h4 h5 h6 => hC N inferInstance _ _ hP4' hQ4'
      (by rw [hinjc hP, hinjc hQ]; omega) hstab h1 h2 h3 h4 h5 h6) hP4' hQ4'
      (by rw [← hcS, hinjc hP, hinjc hQ]; omega) hstab with ⟨α, β, e⟩ | ⟨H, hHb, hHt, qP, qQ⟩
  · left
    refine ⟨(α.val : ℤ), (β.val : ℤ), by positivity, by exact_mod_cast ZMod.val_lt α, by positivity,
      by exact_mod_cast ZMod.val_lt β, ?_⟩
    have hca : c (α.val : ℤ) = α := by simp [hc]
    have hcb : c (β.val : ℤ) = β := by simp [hc]
    have hP' : ∀ x ∈ insert (α.val : ℤ) P, 0 ≤ x ∧ x < (N : ℤ) := by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact ⟨by positivity, by exact_mod_cast ZMod.val_lt α⟩
      · exact hP x hx
    have hQ' : ∀ x ∈ insert (β.val : ℤ) Q, 0 ≤ x ∧ x < (N : ℤ) := by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact ⟨by positivity, by exact_mod_cast ZMod.val_lt β⟩
      · exact hQ x hx
    have i1 : (insert (α.val : ℤ) P).image c = insert α (P.image c) := by
      rw [image_insert, hca]
    have i2 : (insert (β.val : ℤ) Q).image c = insert β (Q.image c) := by
      rw [image_insert, hcb]
    have hres : (resid (insert (α.val : ℤ) P + insert (β.val : ℤ) Q) N).card =
        (insert α (P.image c) + insert β (Q.image c)).card := by
      rw [← i1, ← i2, ← hsumg]; exact card_image_emod' N _
    rw [hres, ← hinjc hP', ← hinjc hQ', i1, i2]
    exact_mod_cast e
  · right
    have hidx : Nat.card H * H.index = N := by rw [AddSubgroup.card_mul_index, Nat.card_zmod]
    have hH2 : 2 ≤ Nat.card H := by
      by_contra h; exact hHb (AddSubgroup.eq_bot_of_card_le H (by omega))
    have hk1 : H.index ≠ 1 := fun h => hHt (AddSubgroup.index_eq_one.1 h)
    have hk0 : H.index ≠ 0 := by
      intro h; rw [h, mul_zero] at hidx; exact NeZero.ne N hidx.symm
    obtain ⟨x0, hx0, fP⟩ := fullOut_of_qstab hP hPn qP
    obtain ⟨y0, hy0, fQ⟩ := fullOut_of_qstab hQ hQn qQ
    have hkN : (H.index : ℤ) < N := by
      have := Nat.mul_le_mul_right H.index hH2
      omega
    have hkd : (H.index : ℤ) ∣ (N : ℤ) := ⟨Nat.card H, by rw [mul_comm]; exact_mod_cast hidx.symm⟩
    have hk0' : (0 : ℤ) < H.index := by omega
    refine ⟨H.index, by omega, hkN, hkd, x0, hx0, y0, hy0, fP, fQ,
      qs0_crit hk0' hkN hkd hn hP hQ hx0 hy0 fP fQ hap hcard,
      qs_uniq hk0' hkN hkd hn fP fQ hap⟩

end BridgePlan.Cited
