import P.Bridge.Finite.W4cGkst

/-!
# w4c: Lemma `w4c:quot` (a quotient with an exceptional sum), residue form

`Γ = ℤ/N`, `|U| + |V| = N + 1`, `|U| ≥ 2`, `|V| ≥ 5`, `c = κ_U + κ_V` uniquely represented, and
`(U ∖ {κ_U}) + (V ∖ {κ_V}) ⊆ U ∪ {c'}`. Then for the subgroup `K = Lℤ/Nℤ` (`L ≥ 2`, `L ∣ N`):
`V ∖ {κ_V} ⊆ K`, the complement of `U` lies in `c + K`, and `U ∖ {κ_U}` misses `c + K`
(the paper's conclusion `V = K ∪ {κ_V}`, `U = (Γ ∖ (c + K)) ∪ ({κ_U} ∩ (c + K))`, in the form used).
Proof as in the paper, with Kneser's theorem in the general form (`kneser_gen`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

set_option maxHeartbeats 1000000 in
/-- **Lemma `w4c:quot`** (residue form). -/
theorem quot_lemma (hKn : KneserRes) {N κU κV c' : ℤ} {U V : Finset ℤ} (hN : 0 < N)
    (hUb : ∀ x ∈ U, 0 ≤ x ∧ x < N) (hVb : ∀ y ∈ V, 0 ≤ y ∧ y < N)
    (hsz : (U.card : ℤ) + V.card = N + 1) (hU2 : 2 ≤ U.card) (hV5 : 5 ≤ V.card)
    (hκU : κU ∈ U) (hκV : κV ∈ V) (huq : UniqRep N U V κU κV)
    (hinc : ∀ x ∈ U, x ≠ κU → ∀ y ∈ V, y ≠ κV → (x + y) % N ∈ U ∨ (x + y) % N = c') :
    ∃ g, 2 ≤ g ∧ g ∣ N ∧ (∀ y ∈ V, y ≠ κV → y % g = 0) ∧
      (∀ r, 0 ≤ r → r < N → r ∉ U → r % g = (κU + κV) % g) ∧
      (∀ x ∈ U, x ≠ κU → x % g ≠ (κU + κV) % g) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = (κU + κV) % N := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; exact Int.emod_nonneg _ hN.ne'
  have hc1 : c < N := by rw [hc]; exact Int.emod_lt_of_pos _ hN
  have refl_mod : ∀ y, 0 ≤ y → y < N → (c - (c - y) % N) % N = y := fun y h0 h1 => by
    rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl N), ← Int.sub_emod, sub_sub_cancel,
      Int.emod_eq_of_lt h0 h1]
  have hrng : ∀ z, 0 ≤ (c - z) % N ∧ (c - z) % N < N := fun z =>
    ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩
  -- (F2): `U ∩ (c − V) ⊆ {κ_U}`
  have F2 : ∀ r ∈ U, (c - r) % N ∈ V → r = κU := by
    intro r hr hv
    refine (huq r hr _ hv ?_).1
    rw [Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt hc0 hc1, hc]
  -- (F1): `U ∪ (c − V) = Γ`
  have F1 : ∀ r, 0 ≤ r → r < N → r ∈ U ∨ (c - r) % N ∈ V := by
    set cV := V.image (fun y => (c - y) % N) with hcV
    have hcard : cV.card = V.card := by
      apply card_image_of_injOn
      intro y hy y' hy' e
      simp only at e
      have : (c - (c - y) % N) % N = (c - (c - y') % N) % N := by rw [e]
      rwa [refl_mod y (hVb y hy).1 (hVb y hy).2, refl_mod y' (hVb y' hy').1 (hVb y' hy').2] at this
    have hint : U ∩ cV ⊆ {κU} := by
      intro r hr
      obtain ⟨hrU, hrc⟩ := mem_inter.1 hr
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hrc
      rw [mem_singleton]
      exact F2 _ hrU (by rw [refl_mod y (hVb y hy).1 (hVb y hy).2]; exact hy)
    have hsub : U ∪ cV ⊆ Ico 0 N := by
      intro r hr
      rcases mem_union.1 hr with h | h
      · exact mem_Ico.2 (hUb r h)
      · obtain ⟨y, -, rfl⟩ := mem_image.1 h; exact mem_Ico.2 (hrng y)
    have h1 := card_union_add_card_inter U cV
    have h2 := card_le_card hint
    rw [card_singleton] at h2
    have heq : U ∪ cV = Ico 0 N := eq_of_subset_of_card_le hsub (by
      have : ((Ico 0 N).card : ℤ) = N := by simp; omega
      zify at h1 h2 hcard ⊢; omega)
    intro r h0 h1'
    have : r ∈ U ∪ cV := by rw [heq]; exact mem_Ico.2 ⟨h0, h1'⟩
    rcases mem_union.1 this with h | h
    · exact Or.inl h
    · right
      obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      rw [refl_mod y (hVb y hy).1 (hVb y hy).2]; exact hy
  set W := U.erase κU with hW
  set V' := V.erase κV with hV'
  set Z := (Ico 0 N).filter (fun r => r ∉ U) with hZ
  have hcW : (W.card : ℤ) = U.card - 1 := by rw [hW, card_erase_of_mem hκU]; push_cast [card_pos.2 ⟨κU, hκU⟩]; omega
  have hcV' : (V'.card : ℤ) = V.card - 1 := by
    rw [hV', card_erase_of_mem hκV]; push_cast [card_pos.2 ⟨κV, hκV⟩]; omega
  have hcZ : (Z.card : ℤ) = N - U.card := by
    rw [hZ]
    have := card_filter_add_card_filter_not (s := Ico 0 N) (fun r => r ∈ U)
    have e : (Ico 0 N).filter (fun r => r ∈ U) = U := by
      ext r; simp only [mem_filter, mem_Ico]
      exact ⟨fun h => h.2, fun h => ⟨hUb r h, h⟩⟩
    rw [e] at this
    have : ((Ico 0 N).card : ℤ) = N := by simp; omega
    omega
  have hκUV : (κU + κV) % N = c := hc.symm
  -- `Z → V'` and `V' → Z`
  have hZV : ∀ r ∈ Z, (c - r) % N ∈ V' := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨h0, h1⟩ := mem_Ico.1 hr1
    have hv := (F1 r h0 h1).resolve_left hr2
    refine mem_erase.2 ⟨fun e => hr2 ?_, hv⟩
    have : r = κU := by
      have := refl_mod r h0 h1
      rw [e, hc, Int.emod_sub_emod, add_sub_cancel_right,
        Int.emod_eq_of_lt (hUb κU hκU).1 (hUb κU hκU).2] at this
      exact this.symm
    rw [this]; exact hκU
  have hVZ : ∀ y ∈ V', (c - y) % N ∈ Z := by
    intro y hy
    obtain ⟨hyk, hyV⟩ := mem_erase.1 hy
    refine mem_filter.2 ⟨mem_Ico.2 (hrng y), fun hU => hyk ?_⟩
    have e := F2 _ hU (by rw [refl_mod y (hVb y hyV).1 (hVb y hyV).2]; exact hyV)
    have := refl_mod y (hVb y hyV).1 (hVb y hyV).2
    rw [e, hc, Int.emod_sub_emod, add_sub_cancel_left,
      Int.emod_eq_of_lt (hVb κV hκV).1 (hVb κV hκV).2] at this
    exact this.symm
  have hWb : ∀ x ∈ W, 0 ≤ x ∧ x < N := fun x hx => hUb x (mem_of_mem_erase hx)
  have hV'b : ∀ x ∈ V', 0 ≤ x ∧ x < N := fun x hx => hVb x (mem_of_mem_erase hx)
  have hWn : W.Nonempty := card_pos.1 (by omega)
  have hV'n : V'.Nonempty := card_pos.1 (by omega)
  obtain ⟨L, hL0, hLN, hLcl, -, hkn⟩ := kneser_gen hKn hN hWn hV'n hWb hV'b
  set E := resid (W + V') N with hE
  have hEinc : ∀ e ∈ E, e ∈ U ∨ e = c' := by
    intro e he
    obtain ⟨_, hw, rfl⟩ := mem_resid.1 he
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
    exact hinc x (mem_of_mem_erase hx) (ne_of_mem_erase hx) y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
  have hcardE : (E.card : ℤ) ≤ U.card + 1 := by
    have : E ⊆ insert c' U := fun e he => by
      rcases hEinc e he with h | h
      · exact mem_insert_of_mem h
      · rw [h]; exact mem_insert_self _ _
    have := card_le_card this
    have := card_insert_le c' U
    omega
  have hEb : ∀ e ∈ E, 0 ≤ e ∧ e < N := fun e he => resid_bd hN he
  have hLmul := closed_mul hN hL0 hLN hEb hLcl
  -- no element of `E` in the class of `c`
  have hEcls : ∀ e ∈ E, e % L ≠ c % L := by
    intro e he hcl
    have hd : L ∣ c - e := Int.ModEq.dvd hcl
    obtain ⟨i, hi⟩ := hd
    have := hLmul i e he
    rw [show e + i * L = c by rw [mul_comm]; omega, Int.emod_eq_of_lt hc0 hc1] at this
    obtain ⟨_, hw, he'⟩ := mem_resid.1 this
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
    exact ne_of_mem_erase hx (huq x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      (by rw [he', hc])).1
  have hEn : E.Nonempty := by
    obtain ⟨x, hx⟩ := hWn; obtain ⟨y, hy⟩ := hV'n
    exact ⟨_, mem_resid.2 ⟨x + y, add_mem_add hx hy, rfl⟩⟩
  have hL2 : 2 ≤ L := by
    by_contra hcon
    obtain ⟨e, he⟩ := hEn
    exact hEcls e he (by rw [show L = 1 by omega, Int.emod_one, Int.emod_one])
  obtain ⟨kk, hkk⟩ := hLN
  have hkk0 : 0 < kk := by
    by_contra hcon; push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hL0.le hcon; omega
  have hNL : N / L = kk := by rw [hkk, Int.mul_ediv_cancel_left _ hL0.ne']
  rw [hNL] at hkn
  -- `|Z mod L| ≤ |V' mod L|`
  have hZV' : ((resid Z L).card : ℤ) ≤ (resid V' L).card := by
    have : resid Z L ⊆ (resid V' L).image (fun t => (c - t) % L) := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := mem_resid.1 hz
      refine mem_image.2 ⟨((c - r) % N) % L, mem_resid.2 ⟨_, hZV r hr, rfl⟩, ?_⟩
      have hLd : L ∣ N := ⟨kk, hkk⟩
      rw [Int.emod_emod_of_dvd _ hLd, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl L),
        ← Int.sub_emod, sub_sub_cancel]
    exact_mod_cast le_trans (card_le_card this) card_image_le
  -- `kk ≥ 2`
  have hkk2 : 2 ≤ kk := by
    by_contra hcon
    have hk1 : kk = 1 := by omega
    rw [hk1, mul_one] at hkk
    have hrW : resid W L = W := resid_self (fun x hx => by rw [← hkk]; exact hWb x hx)
    have hrZ : resid Z L = Z := resid_self (fun r hr => by rw [← hkk]; exact mem_Ico.1 (mem_filter.1 hr).1)
    rw [hrZ] at hZV'
    rw [hk1, hrW] at hkn
    omega
  -- every class meets `W ∪ Z`
  have hcov : Ico 0 L ⊆ resid W L ∪ resid Z L := by
    intro X hX
    obtain ⟨hX0, hX1⟩ := mem_Ico.1 hX
    have hX2 : X + L < N := by rw [hkk]; nlinarith
    obtain ⟨r, hr0, hr1, hrX, hrk⟩ : ∃ r, 0 ≤ r ∧ r < N ∧ r % L = X ∧ r ≠ κU := by
      by_cases hX' : X = κU
      · refine ⟨X + L, by omega, hX2, ?_, by omega⟩
        rw [Int.add_emod_right, Int.emod_eq_of_lt hX0 hX1]
      · exact ⟨X, hX0, by omega, Int.emod_eq_of_lt hX0 hX1, hX'⟩
    by_cases hrU : r ∈ U
    · exact mem_union_left _ (mem_resid.2 ⟨r, mem_erase.2 ⟨hrk, hrU⟩, hrX⟩)
    · exact mem_union_right _ (mem_resid.2 ⟨r, mem_filter.2 ⟨mem_Ico.2 ⟨hr0, hr1⟩, hrU⟩, hrX⟩)
  have hcovc : (L : ℤ) ≤ (resid W L ∪ resid Z L).card := by
    have := card_le_card hcov; simp at this; omega
  have hui := card_union_add_card_inter (resid W L) (resid Z L)
  -- `t = 0`
  have ht0 : resid W L ∩ resid Z L = ∅ := by
    by_contra hne
    have ht1 : 1 ≤ ((resid W L ∩ resid Z L).card : ℤ) := by
      have := card_pos.2 (nonempty_iff_ne_empty.2 hne); omega
    have : kk * ((L : ℤ) + 1) ≤ kk * ((resid W L).card + (resid V' L).card) := by
      apply mul_le_mul_of_nonneg_left _ hkk0.le; push_cast at hui; omega
    nlinarith
  rw [ht0, card_empty] at hui
  have hkk3 : (V.card : ℤ) ≤ kk + 2 := by
    have : kk * (L : ℤ) ≤ kk * ((resid W L).card + (resid V' L).card) := by
      apply mul_le_mul_of_nonneg_left _ hkk0.le; push_cast at hui; omega
    nlinarith
  -- `E` is the complement of the class of `c`
  have hEfull : ∀ r, 0 ≤ r → r < N → r % L ≠ c % L → r ∈ E := by
    have hcl := card_class (l := N) (c := c % L) hL0 hkk0 hkk (Int.emod_nonneg _ hL0.ne')
      (Int.emod_lt_of_pos _ hL0)
    set S := (Ico 0 N).filter (fun r => ¬ (r % L = c % L))
    have hS := card_filter_add_card_filter_not (s := Ico 0 N) (fun r => r % L = c % L)
    have hES : E ⊆ S := fun e he => mem_filter.2 ⟨mem_Ico.2 (hEb e he), hEcls e he⟩
    have hEge : (S.card : ℤ) ≤ E.card := by
      have h1 : ((Ico 0 N).card : ℤ) = N := by simp; omega
      have : kk * (L : ℤ) ≤ kk * ((resid W L).card + (resid V' L).card) := by
        apply mul_le_mul_of_nonneg_left _ hkk0.le; push_cast at hui; omega
      zify at hS
      have hE' : (E.card : ℤ) = (resid (W + V') N).card := rfl
      nlinarith
    have heq := eq_of_subset_of_card_le hES (by exact_mod_cast hEge)
    intro r h0 h1 hr
    rw [heq]; exact mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hr⟩
  have hZcls : ∀ r ∈ Z, r % L = c % L := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨h0, h1⟩ := mem_Ico.1 hr1
    by_contra hne
    rcases hEinc r (hEfull r h0 h1 hne) with h | h
    · exact hr2 h
    -- `r = c'`: the class of `c'` lies in `{c', κ_U}`
    have hsub : (Ico 0 N).filter (fun s => s % L = r % L) ⊆ {r, κU} := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
      obtain ⟨s0, s1⟩ := mem_Ico.1 hs1
      rw [mem_insert, mem_singleton]
      by_contra hcon; push Not at hcon
      rcases hEinc s (hEfull s s0 s1 (by rw [hs2]; exact hne)) with h' | h'
      · have : r % L ∈ resid W L ∩ resid Z L :=
          mem_inter.2 ⟨mem_resid.2 ⟨s, mem_erase.2 ⟨hcon.2, h'⟩, hs2⟩, mem_resid.2 ⟨r, hr, rfl⟩⟩
        rw [ht0] at this; simp at this
      · exact hcon.1 (h'.trans h.symm)
    have hcl := card_class (l := N) (c := r % L) hL0 hkk0 hkk (Int.emod_nonneg _ hL0.ne')
      (Int.emod_lt_of_pos _ hL0)
    have := card_le_card hsub
    have := card_insert_le r ({κU} : Finset ℤ)
    rw [card_singleton] at this
    omega
  have hcL : c % L = (κU + κV) % L := by
    rw [hc, Int.emod_emod_of_dvd _ ⟨kk, hkk⟩]
  refine ⟨L, hL2, ⟨kk, hkk⟩, ?_, ?_, ?_⟩
  · intro y hy hyk
    have := hZcls _ (hVZ y (mem_erase.2 ⟨hyk, hy⟩))
    rw [Int.emod_emod_of_dvd _ ⟨kk, hkk⟩] at this
    have h2 : L ∣ y := by
      have := Int.ModEq.dvd this.symm
      rw [show c - y - c = -y by ring] at this
      exact (dvd_neg).1 this
    exact Int.emod_eq_zero_of_dvd h2
  · intro r h0 h1 hr
    rw [← hcL]; exact hZcls r (mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hr⟩)
  · intro x hx hxk hcls
    have hZn : Z.Nonempty := card_pos.1 (by omega)
    obtain ⟨z, hz⟩ := hZn
    have : x % L ∈ resid W L ∩ resid Z L := by
      refine mem_inter.2 ⟨mem_resid.2 ⟨x, mem_erase.2 ⟨hxk, hx⟩, rfl⟩, mem_resid.2 ⟨z, hz, ?_⟩⟩
      rw [hZcls z hz, hcL, hcls]
    rw [ht0] at this; simp at this

end Uq

end BridgePlan.Finite
