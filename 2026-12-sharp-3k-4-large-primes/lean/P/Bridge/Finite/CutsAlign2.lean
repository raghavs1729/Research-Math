import P.Bridge.Finite.CutsAlign1

/-!
# Lemma `w4c:align` from Kemperman's theorem: two unique sums with a common summand

`two_uniq`: `X, V ⊆ ℤ/n`, `(X, V)` critical, `y ∈ V`, `V ≠ {y}`, `a₀ ≠ κ` in `X` with `a₀ + y` and `κ + y`
uniquely represented. With `W = V ∖ {y}` and `L` the least period of `X + W` (Kneser's theorem in the
general form, `kneser_gen`): `X + W` misses the classes of `a₀ + y`, `κ + y`; counting the points of
`X + V` over these classes and the holes of `X`, `W` gives `a₀ ≡ κ (mod L)`, `X` full outside the class of
`κ`, `W` full over its classes; so `2 ≤ L < n`, and `V` is full outside the class of `y`, meeting it in `y`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Cuts

open Uq

set_option linter.unusedSectionVars false

theorem two_uniq (hKn : KneserRes) {n y a0 κ : ℤ} {X V : Finset ℤ} (hn : 0 < n)
    (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < n) (hVb : ∀ v ∈ V, 0 ≤ v ∧ v < n) (hy : y ∈ V) (ha0 : a0 ∈ X)
    (hκ : κ ∈ X) (hne : a0 ≠ κ) (hu0 : UniqRep n X V a0 y) (hu1 : UniqRep n X V κ y)
    (hcr : ((resid (X + V) n).card : ℤ) + 1 = X.card + V.card) (hW : (V.erase y).Nonempty) :
    ∃ L, 2 ≤ L ∧ L < n ∧ L ∣ n ∧ a0 % L = κ % L ∧ FullOut n L X κ ∧ FullOut n L V y ∧
      ∀ v ∈ V, v % L = y % L → v = y := by
  classical
  set W := V.erase y with hWdef
  have hWb : ∀ w ∈ W, 0 ≤ w ∧ w < n := fun w hw => hVb w (mem_of_mem_erase hw)
  obtain ⟨L, hL0, hLn, hLcl, -, hkn⟩ := kneser_gen hKn hn ⟨a0, ha0⟩ hW hXb hWb
  set E := resid (X + W) n with hE
  set D := resid (X + V) n with hD
  set M := n / L with hM
  have hM0 : 0 < M := Int.ediv_pos_of_pos_of_dvd hn hL0.le hLn
  have hLmul := closed_mul hn hL0 hLn (fun z hz => resid_bd hn hz) hLcl
  -- `X + W` misses the classes of the uniquely represented sums
  have hEcls : ∀ c ∈ X, UniqRep n X V c y → ∀ z ∈ E, z % L ≠ (c + y) % L := by
    intro c hc hu z hz hzc
    have h1 : z % L = ((c + y) % n) % L := by rw [Int.emod_emod_of_dvd _ hLn]; exact hzc
    obtain ⟨i, hi⟩ := Int.ModEq.dvd h1
    have := hLmul i z hz
    rw [show z + i * L = (c + y) % n by rw [mul_comm]; linarith, Int.emod_emod] at this
    obtain ⟨t, ht, hte⟩ := mem_resid.1 this
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_add.1 ht
    exact ne_of_mem_erase hw (hu x hx w (mem_of_mem_erase hw) hte).2
  -- holes
  set HX := (Ico 0 n).filter (fun r => r % L ∈ resid X L ∧ r ∉ X) with hHX
  set HW := (Ico 0 n).filter (fun r => r % L ∈ resid W L ∧ r ∉ W) with hHW
  have cHX : (HX.card : ℤ) = M * (resid X L).card - X.card := miss_union hn hL0 hLn hXb
  have cHW : (HW.card : ℤ) = M * (resid W L).card - W.card := miss_union hn hL0 hLn hWb
  -- classes, fibres, translates
  let C : ℤ → Finset ℤ := fun c => (Ico 0 n).filter (fun r => r % L = c % L)
  let Xc : ℤ → Finset ℤ := fun c => X.filter (fun x => x % L = c % L)
  let T : ℤ → Finset ℤ := fun c => (Xc c).image (fun x => (x + y) % n)
  have cC : ∀ c, ((C c).card : ℤ) = M := by
    intro c
    have := card_pre (W := {c % L}) hn hL0 hLn (by
      intro w hw; rw [mem_singleton] at hw; rw [hw]; exact emod_bd hL0 c)
    rw [card_singleton, Nat.cast_one, mul_one] at this
    rw [hM, ← this]; congr 2; ext r; simp [C]
  have cCX : ∀ c, (((C c) \ X).card : ℤ) = M - (Xc c).card := by
    intro c
    have hsub : Xc c ⊆ C c := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_Ico.2 (hXb x h1), h2⟩
    have e : (C c) \ X = (C c) \ (Xc c) := by
      ext r; simp only [mem_sdiff, C, Xc, mem_filter]; tauto
    rw [e, card_sdiff_of_subset hsub, ← cC c]
    have := card_le_card hsub
    push_cast [this]; ring
  have hCXH : ∀ c ∈ X, (C c) \ X ⊆ HX := by
    intro c hc r hr
    obtain ⟨hr1, hr2⟩ := mem_sdiff.1 hr
    obtain ⟨hr3, hr4⟩ := mem_filter.1 hr1
    exact mem_filter.2 ⟨hr3, by rw [hr4]; exact mem_resid.2 ⟨c, hc, rfl⟩, hr2⟩
  have cT : ∀ c, ((T c).card : ℤ) = (Xc c).card := by
    intro c
    rw [card_image_of_injOn]
    intro x hx x' hx' e
    simp only at e
    have h1 := hXb x (mem_filter.1 hx).1; have h2 := hXb x' (mem_filter.1 hx').1
    have hyb := hVb y hy
    rcases emod_spec (t := x + y) hn (by omega) (by omega) with c | c | c <;>
    rcases emod_spec (t := x' + y) hn (by omega) (by omega) with c' | c' | c' <;> omega
  have hTcl : ∀ c, ∀ t ∈ T c, t % L = (c + y) % L := by
    intro c t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    have hxc := (mem_filter.1 hx).2
    rw [Int.emod_emod_of_dvd _ hLn, Int.add_emod, hxc, ← Int.add_emod]
  have hTD : ∀ c, T c ⊆ D := by
    intro c t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
    exact mem_resid.2 ⟨x + y, add_mem_add (mem_filter.1 hx).1 hy, rfl⟩
  have hED : E ⊆ D := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hz
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_add.1 ht
    exact mem_resid.2 ⟨x + w, add_mem_add hx (mem_of_mem_erase hw), rfl⟩
  have hET : ∀ c ∈ X, UniqRep n X V c y → Disjoint E (T c) := by
    intro c hc hu
    rw [disjoint_left]; intro z hz hzT
    exact hEcls c hc hu z hz (hTcl c z hzT)
  have cW : (W.card : ℤ) = V.card - 1 := by
    rw [hWdef, card_erase_of_mem hy]; push_cast [card_pos.2 ⟨y, hy⟩]; ring
  have hDc : (D.card : ℤ) = X.card + W.card := by rw [cW]; linarith
  have hHW0 : (0 : ℤ) ≤ HW.card := by positivity
  -- `a₀ ≡ κ (mod L)`
  have hcl : a0 % L = κ % L := by
    by_contra hcl
    have hcl' : (a0 + y) % L ≠ (κ + y) % L := fun e => hcl (Int.ModEq.add_right_cancel' y e)
    have hTT : Disjoint (T a0) (T κ) := by
      rw [disjoint_left]; intro t h1 h2
      exact hcl' ((hTcl a0 t h1).symm.trans (hTcl κ t h2))
    have h1 : (E.card : ℤ) + (T a0).card + (T κ).card ≤ D.card := by
      have hsub : E ∪ T a0 ∪ T κ ⊆ D := union_subset (union_subset hED (hTD a0)) (hTD κ)
      have := card_le_card hsub
      rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hET κ hκ hu1, hTT⟩),
        card_union_of_disjoint (hET a0 ha0 hu0)] at this
      push_cast at this; linarith
    have hCC : Disjoint ((C a0) \ X) ((C κ) \ X) := by
      rw [disjoint_left]; intro r h1 h2
      exact hcl ((mem_filter.1 (mem_sdiff.1 h1).1).2.symm.trans (mem_filter.1 (mem_sdiff.1 h2).1).2)
    have h2 : (((C a0) \ X).card : ℤ) + ((C κ) \ X).card ≤ HX.card := by
      have := card_le_card (union_subset (hCXH a0 ha0) (hCXH κ hκ))
      rw [card_union_of_disjoint hCC] at this
      push_cast at this; linarith
    rw [cCX, cCX] at h2
    rw [cT, cT] at h1
    nlinarith
  -- the counting with one class
  have h1 : (E.card : ℤ) + (T κ).card ≤ D.card := by
    have := card_le_card (union_subset hED (hTD κ))
    rw [card_union_of_disjoint (hET κ hκ hu1)] at this
    push_cast at this; linarith
  rw [cT] at h1
  have h2 := card_le_card (hCXH κ hκ)
  have h2' : M - ((Xc κ).card : ℤ) ≤ HX.card := by rw [← cCX]; exact_mod_cast h2
  have hfX : FullOut n L X κ := by
    intro x hx hxk x' h0 h1' hx'e
    by_contra hx'
    have hnot : x' ∉ (C κ) \ X := fun h => hxk (by
      rw [← hx'e]; exact (mem_filter.1 (mem_sdiff.1 h).1).2)
    have hsub : insert x' ((C κ) \ X) ⊆ HX := by
      refine insert_subset (mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1'⟩, ?_, hx'⟩) (hCXH κ hκ)
      rw [hx'e]; exact mem_resid.2 ⟨x, hx, rfl⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem hnot] at this
    have h3 : M - ((Xc κ).card : ℤ) + 1 ≤ HX.card := by rw [← cCX]; exact_mod_cast this
    nlinarith
  have hfW : ∀ w ∈ W, ∀ w', 0 ≤ w' → w' < n → w' % L = w % L → w' ∈ W := by
    intro w hw w' h0 h1' hw'e
    by_contra hw'
    have : ({w'} : Finset ℤ) ⊆ HW := by
      rw [singleton_subset_iff]
      exact mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1'⟩, by rw [hw'e]; exact mem_resid.2 ⟨w, hw, rfl⟩, hw'⟩
    have := card_le_card this
    rw [card_singleton] at this
    have h3 : (1 : ℤ) ≤ HW.card := by exact_mod_cast this
    nlinarith
  have hsing : ∀ v ∈ V, v % L = y % L → v = y := by
    intro v hv hvy
    by_contra hvne
    have := hfW v (mem_erase.2 ⟨hvne, hv⟩) y (hVb y hy).1 (hVb y hy).2 hvy.symm
    exact (ne_of_mem_erase this) rfl
  refine ⟨L, ?_, ?_, hLn, hcl, hfX, ?_, hsing⟩
  · by_contra hL2
    have hL1 : L = 1 := by omega
    obtain ⟨w, hw⟩ := hW
    have := hfW w hw y (hVb y hy).1 (hVb y hy).2 (by rw [hL1, Int.emod_one, Int.emod_one])
    exact (ne_of_mem_erase this) rfl
  · by_contra hLn'
    have hLeq : L = n := le_antisymm (Int.le_of_dvd hn hLn) (by omega)
    rw [hLeq, Int.emod_eq_of_lt (hXb a0 ha0).1 (hXb a0 ha0).2,
      Int.emod_eq_of_lt (hXb κ hκ).1 (hXb κ hκ).2] at hcl
    exact hne hcl
  · intro v hv hvk v' h0 h1' hv'e
    have hvW : v ∈ W := mem_erase.2 ⟨fun e => hvk (by rw [e]), hv⟩
    exact mem_of_mem_erase (hfW v hvW v' h0 h1' hv'e)

end Cuts

end BridgePlan.Finite
