import P.Bridge.Finite.SH1

/-!
# `lem:thshort`, two missing classes: the step `δ` and the cyclic case

Threshold configuration with `m = 2a − 1 = 2u + 1` (`W.TC`). If `D = 2P` misses `q ≠ q'`, then
`q − P`, `q' − P` fill the complement of `P` up to one point each, so with `δ = q' − q` every
`x ∈ P` but one (`x₀`) has `x + δ ∈ P` (`two_data`; `x₀` exists as `D` is aperiodic). This is the
data `TM`. Iterating (`TM.iter`): classes modulo `g = gcd(δ, m)` other than that of `x₀` meeting `P`
are full (`TM.full`). If `g = 1`, `P` is the progression `x₀ − iδ` (`i < u`), whose position
function is a height (`TM.g1_false`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The data of two missing classes. -/
structure TM (m a : ℤ) (A : Finset ℤ) (δ x0 : ℤ) : Prop where
  tc : W.TC m a A
  hm : m = 2 * a - 1
  hδ0 : 0 < δ
  hδm : δ < m
  hx0 : x0 ∈ resid A m
  hx0δ : (x0 + δ) % m ∉ resid A m
  hcl : ∀ x ∈ resid A m, x ≠ x0 → (x + δ) % m ∈ resid A m

namespace W.TC

variable {m a : ℤ} {A : Finset ℤ} (h : W.TC m a A)
include h

/-- `x ∈ P` and `q ∉ D` give `q − x ∉ P`. -/
theorem notD {q : ℤ} (hq0 : 0 ≤ q) (hqm : q < m) (hqD : q ∉ resid (A + A) m) {x : ℤ}
    (hx : x ∈ resid A m) : (q - x) % m ∉ resid A m := by
  intro hqx
  apply hqD
  rw [← h.sumD]
  refine mem_resid.2 ⟨x + (q - x) % m, add_mem_add hx hqx, ?_⟩
  rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.add_emod, add_sub_cancel,
    Int.emod_eq_of_lt hq0 hqm]

set_option maxHeartbeats 1600000 in
/-- **Two missing classes give the data `TM`.** -/
theorem two_data (hK : KneserRes) (hm : m = 2 * a - 1) {q q' : ℤ} (hq0 : 0 ≤ q) (hqm : q < m)
    (hq'0 : 0 ≤ q') (hq'm : q' < m) (hne : q ≠ q') (hqD : q ∉ resid (A + A) m)
    (hq'D : q' ∉ resid (A + A) m) : ∃ δ x0, TM m a A δ x0 := by
  have hm0 := h.mpos; have hPc := h.Pcard
  set P := resid A m with hP
  have hPb := h.Pb
  set δ := (q' - q) % m with hδ
  have hδ0' : 0 ≤ δ := Int.emod_nonneg _ (by omega)
  have hδm : δ < m := Int.emod_lt_of_pos _ hm0
  have hδ0 : 0 < δ := by
    rcases lt_or_eq_of_le hδ0' with h' | h'
    · exact h'
    · exfalso
      have e1 := Int.emod_add_mul_ediv (q' - q) m
      rw [← hδ, ← h', zero_add] at e1
      rcases le_or_gt ((q' - q) / m) (-1) with h1 | h1
      · nlinarith
      · rcases le_or_gt ((q' - q) / m) 0 with h2 | h2
        · have : (q' - q) / m = 0 := by omega
          rw [this, mul_zero] at e1; omega
        · nlinarith
  set E := P.filter (fun x => (x + δ) % m ∉ P) with hE
  set Q' := P.image (fun y => (q' - y) % m) with hQ'
  have hQ'c : Q'.card = P.card := by
    apply card_image_of_injOn
    intro y hy y' hy' e
    have hyb := hPb y hy; have hyb' := hPb y' hy'
    simp only at e
    have e2 : (q' - (q' - y) % m) % m = (q' - (q' - y') % m) % m := by rw [e]
    rwa [Int.sub_emod q' ((q' - y) % m), Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod,
      sub_sub_cancel, Int.emod_eq_of_lt hyb.1 hyb.2, Int.sub_emod q' ((q' - y') % m),
      Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.sub_emod, sub_sub_cancel,
      Int.emod_eq_of_lt hyb'.1 hyb'.2] at e2
  have hdisj : Disjoint P Q' := by
    rw [disjoint_left]
    intro x hx hxQ
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hxQ
    exact h.notD hq'0 hq'm hq'D hy hx
  have hsub : E.image (fun x => (x + δ) % m) ⊆ Ico 0 m \ (P ∪ Q') := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨hxP, hxn⟩ := mem_filter.1 hx
    refine mem_sdiff.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm0⟩, ?_⟩
    rw [mem_union, not_or]
    refine ⟨hxn, fun hQ => ?_⟩
    obtain ⟨y, hy, ey⟩ := mem_image.1 hQ
    -- `y ≡ q' − x − δ ≡ q − x`
    have hyq : (q - x) % m = y := by
      have hyb := hPb y hy
      have e1 : (q' - y) % m = (x + δ) % m := ey
      have e2 : y % m = (q' - (x + δ)) % m := by
        have := Int.ModEq.sub (Int.ModEq.refl q') (show q' - y ≡ x + δ [ZMOD m] from e1)
        have h3 : y ≡ q' - (x + δ) [ZMOD m] := by simpa using this
        exact h3
      rw [Int.emod_eq_of_lt hyb.1 hyb.2] at e2
      rw [e2]
      have : (q' - (x + δ)) % m = (q - x) % m := by
        have e3 : δ ≡ q' - q [ZMOD m] := Int.mod_modEq _ _
        have := Int.ModEq.sub (Int.ModEq.refl (q' - x)) e3
        have e4 : q' - (x + δ) ≡ q - x [ZMOD m] := by
          rw [show q' - (x + δ) = q' - x - δ by ring, show q - x = q' - x - (q' - q) by ring]
          exact this
        exact e4
      exact this.symm
    exact h.notD hq0 hqm hqD hxP (by rw [hyq]; exact hy)
  have hinj : (E.image (fun x => (x + δ) % m)).card = E.card := by
    apply card_image_of_injOn
    intro x hx x' hx' e
    have hxb := hPb x (mem_filter.1 hx).1; have hxb' := hPb x' (mem_filter.1 hx').1
    simp only at e
    have e2 : x ≡ x' [ZMOD m] := by
      have := Int.ModEq.sub (show x + δ ≡ x' + δ [ZMOD m] from e) (Int.ModEq.refl δ)
      simpa using this
    unfold Int.ModEq at e2
    rwa [Int.emod_eq_of_lt hxb.1 hxb.2, Int.emod_eq_of_lt hxb'.1 hxb'.2] at e2
  have hc1 := card_le_card hsub
  rw [hinj, card_sdiff_of_subset (by
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · exact mem_Ico.2 (hPb w hw)
    · obtain ⟨y, -, rfl⟩ := mem_image.1 hw
      exact mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm0⟩),
    card_union_of_disjoint hdisj, hQ'c, Int.card_Ico] at hc1
  have hE1 : E.card ≤ 1 := by
    have : ((m - 0).toNat : ℤ) = m := by rw [sub_zero, Int.toNat_of_nonneg (by omega)]
    omega
  -- `E` is nonempty (aperiodicity)
  have hEne : E.Nonempty := by
    by_contra hne'
    rw [not_nonempty_iff_eq_empty] at hne'
    have hall : ∀ x ∈ P, (x + δ) % m ∈ P := by
      intro x hx
      by_contra hc
      have : x ∈ E := mem_filter.2 ⟨hx, hc⟩
      rw [hne'] at this; exact absurd this (notMem_empty x)
    obtain ⟨s, hs, hs'⟩ := h.aper hK δ hδ0 hδm
    apply hs'
    rw [← h.sumD] at hs ⊢
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    refine mem_resid.2 ⟨(x + δ) % m + y, add_mem_add (hall x hx) hy, ?_⟩
    rw [Int.emod_add_emod, Int.emod_add_emod]
    congr 1; ring
  obtain ⟨x0, hx0E⟩ := hEne
  obtain ⟨hx0, hx0δ⟩ := mem_filter.1 hx0E
  refine ⟨δ, x0, h, hm, hδ0, hδm, hx0, hx0δ, fun x hx hxne => ?_⟩
  by_contra hc
  have hxE : x ∈ E := mem_filter.2 ⟨hx, hc⟩
  have := card_le_card (show ({x, x0} : Finset ℤ) ⊆ E by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxE
    · exact hx0E)
  rw [card_pair hxne] at this
  omega

end W.TC

namespace TM

variable {m a δ x0 : ℤ} {A : Finset ℤ} (h : TM m a A δ x0)
include h

theorem mpos : 0 < m := h.tc.mpos

/-- **Iteration**: `+δ` stays in `P` until `x₀`. -/
theorem iter {x : ℤ} (hx : x ∈ resid A m) :
    ∀ k : ℕ, (∀ i : ℕ, i < k → (x + i * δ) % m ≠ x0) → (x + k * δ) % m ∈ resid A m := by
  have hm0 := h.mpos
  intro k
  induction k with
  | zero =>
    intro _
    have := h.tc.Pb x hx
    simpa [Int.emod_eq_of_lt this.1 this.2] using hx
  | succ k ih =>
    intro hk
    have hz := ih (fun i hi => hk i (by omega))
    have hzne := hk k (by omega)
    have := h.hcl _ hz hzne
    rwa [Int.emod_add_emod, show x + (k : ℤ) * δ + δ = x + ((k + 1 : ℕ) : ℤ) * δ by push_cast; ring]
      at this

theorem g_dvd_m : (Int.gcd δ m : ℤ) ∣ m := Int.gcd_dvd_right δ m
theorem g_dvd_δ : (Int.gcd δ m : ℤ) ∣ δ := Int.gcd_dvd_left δ m

theorem mod_g (x : ℤ) (i : ℤ) : ((x + i * δ) % m) % (Int.gcd δ m : ℤ) = x % (Int.gcd δ m : ℤ) := by
  rw [Int.emod_emod_of_dvd _ h.g_dvd_m]
  obtain ⟨c, hc⟩ := h.g_dvd_δ
  rw [show x + i * δ = x + (Int.gcd δ m : ℤ) * (i * c) by linear_combination i * hc,
    Int.add_mul_emod_self_left]

/-- **Full classes.** -/
theorem full {x : ℤ} (hx : x ∈ resid A m) (hxc : x % (Int.gcd δ m : ℤ) ≠ x0 % (Int.gcd δ m : ℤ))
    {y : ℤ} (hy0 : 0 ≤ y) (hym : y < m) (hyc : y % (Int.gcd δ m : ℤ) = x % (Int.gcd δ m : ℤ)) :
    y ∈ resid A m := by
  have hm0 := h.mpos
  obtain ⟨k, -, hk⟩ := orbit (δ := δ) (x := x) hm0 ⟨hy0, hym⟩
    (Int.ModEq.dvd (show x ≡ y [ZMOD (Int.gcd δ m : ℤ)] from hyc.symm))
  rw [← hk]
  exact h.iter hx k (fun i _ e => hxc (by rw [← h.mod_g x i, e]))

set_option maxHeartbeats 1600000 in
/-- **The cyclic case `gcd(δ, m) = 1` is impossible.** -/
theorem g1_false (hg : Int.gcd δ m = 1) : False := by
  classical
  have hm0 := h.mpos
  have hPc := h.tc.Pcard
  have ha := h.tc.ha
  have hm := h.hm
  set P := resid A m with hP
  have hPb := h.tc.Pb
  have hex : ∀ y ∈ P, ∃ k : ℕ, (y + k * δ) % m = x0 := by
    intro y hy
    obtain ⟨k, -, hk⟩ := orbit (δ := δ) (x := y) hm0 (hPb x0 h.hx0) (by rw [hg]; exact one_dvd _)
    exact ⟨k, hk⟩
  have hbound : ∀ y (hy : y ∈ P), (Nat.find (hex y hy) : ℤ) ≤ a - 2 := by
    intro y hy
    set k := Nat.find (hex y hy) with hkdef
    have hk := Nat.find_spec (hex y hy)
    have hmin : ∀ i : ℕ, i < k → (y + i * δ) % m ≠ x0 := fun i hi => Nat.find_min (hex y hy) hi
    have hk_lt : (k : ℤ) < m := by
      obtain ⟨k', hk'm, hk'⟩ := orbit (δ := δ) (x := y) hm0 (hPb x0 h.hx0)
        (by rw [hg]; exact one_dvd _)
      have := Nat.find_min' (hex y hy) hk'
      omega
    -- `k + 1` distinct points of `P`
    have hsub : (range (k + 1)).image (fun i : ℕ => (y + i * δ) % m) ⊆ P := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
      rw [mem_range] at hi
      exact h.iter hy i (fun j hj => hmin j (by omega))
    have hcard : ((range (k + 1)).image (fun i : ℕ => (y + i * δ) % m)).card = k + 1 := by
      rw [card_image_of_injOn, card_range]
      intro i hi j hj e
      simp only [coe_range, Set.mem_Iio] at hi hj
      simp only at e
      have e2 : (i : ℤ) * δ ≡ (j : ℤ) * δ [ZMOD m] := by
        have := Int.ModEq.sub (show y + i * δ ≡ y + j * δ [ZMOD m] from e) (Int.ModEq.refl y)
        simpa using this
      have hcop : IsCoprime δ m := by
        rw [Int.isCoprime_iff_gcd_eq_one]; exact hg
      have e3 : (i : ℤ) ≡ j [ZMOD m] := by
        have := Int.ModEq.cancel_right_div_gcd hm0 (show (i : ℤ) * δ ≡ j * δ [ZMOD m] from e2)
        rwa [Int.gcd_comm, hg, Nat.cast_one, Int.ediv_one] at this
      have hd := Int.ModEq.dvd e3.symm
      obtain ⟨c, hc⟩ := hd
      have : c = 0 := by
        rcases lt_trichotomy c 0 with h' | h' | h'
        · have : m * c ≤ -m := by nlinarith
          omega
        · exact h'
        · have : m ≤ m * c := by nlinarith
          omega
      rw [this, mul_zero] at hc
      omega
    have := card_le_card hsub
    rw [hcard] at this
    omega
  -- the progression
  have hP2 : ∃ y ∈ P, y ≠ x0 := by
    by_contra hno
    push Not at hno
    have : P ⊆ {x0} := fun y hy => mem_singleton.2 (hno y hy)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  obtain ⟨y1, hy1, hy1ne⟩ := hP2
  refine h.tc.noRes hm0 (dvd_refl m) (ap_height (b := x0) (d := -δ) (L := (a - 1).toNat) hm0
    (by omega) (by omega) (by rw [Int.neg_gcd]; exact hg) (fun w hw => ?_) ⟨x0, h.hx0, rfl⟩ ?_)
  · refine ⟨Nat.find (hex w hw), by have := hbound w hw; omega, ?_⟩
    have hk := Nat.find_spec (hex w hw)
    have hwb := hPb w hw
    have : w ≡ x0 + (Nat.find (hex w hw) : ℤ) * -δ [ZMOD m] := by
      have := Int.ModEq.sub (show w + Nat.find (hex w hw) * δ ≡ x0 [ZMOD m] from by
        unfold Int.ModEq; rw [hk]
        exact (Int.emod_eq_of_lt (hPb x0 h.hx0).1 (hPb x0 h.hx0).2).symm)
        (Int.ModEq.refl ((Nat.find (hex w hw) : ℤ) * δ))
      have e : x0 + (Nat.find (hex w hw) : ℤ) * -δ = x0 - Nat.find (hex w hw) * δ := by ring
      rw [e]; simpa using this
    exact this
  · -- the predecessor of `x₀`
    set k := Nat.find (hex y1 hy1)
    have hk := Nat.find_spec (hex y1 hy1)
    have hk0 : k ≠ 0 := by
      intro h0
      have : (y1 + ((k : ℕ) : ℤ) * δ) % m = x0 := hk
      rw [h0] at this
      have hyb := hPb y1 hy1
      simp [Int.emod_eq_of_lt hyb.1 hyb.2] at this
      exact hy1ne this
    have hmin : ∀ i : ℕ, i < k → (y1 + i * δ) % m ≠ x0 := fun i hi => Nat.find_min (hex y1 hy1) hi
    refine ⟨(y1 + ((k - 1 : ℕ) : ℤ) * δ) % m, h.iter hy1 (k - 1) (fun j hj => hmin j (by omega)), ?_⟩
    have e : y1 + ((k - 1 : ℕ) : ℤ) * δ = (y1 + (k : ℤ) * δ) + -δ := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [Int.emod_emod_of_dvd _ (dvd_refl m), e]
    have h5 : (y1 + (k : ℤ) * δ + -δ) % m = ((y1 + (k : ℤ) * δ) % m + -δ) % m :=
      (Int.emod_add_emod _ _ _).symm
    rw [h5, hk]

end TM

end BridgePlan.Finite
