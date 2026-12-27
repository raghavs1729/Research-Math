import P.Kneser.Kneser
import P.Bridge.Cited.KemQS
import Mathlib.GroupTheory.Index

/-!
# Kneser's theorem in `ℤ/n`, residue form with holes

`kneser_holes`: for residue sets `P, Q` modulo `n` there is `k ∣ n` (the index of the stabilizer `H` of
`P + Q`, so `H = kℤ/nℤ`, `|H| = n / k`) such that `P + Q` is `k`-periodic, every period of `P + Q` is a
multiple of `k`, and `(n/k)|P mod k| + (n/k)|Q mod k| ≤ |P + Q| + n/k` (Kneser:
`|P + H| + |Q + H| ≤ |P + Q| + |H|`). From `Finset.add_kneser` (`P/Kneser/Kneser.lean`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited

open BridgePlan.Finite

theorem card_image_emod' (N : ℕ) (W : Finset ℤ) :
    (W.image (· % (N : ℤ))).card = (W.image (fun z : ℤ => (z : ZMod N))).card := by
  have h : W.image (fun z : ℤ => (z : ZMod N)) =
      (W.image (· % (N : ℤ))).image (fun z : ℤ => (z : ZMod N)) := by
    rw [image_image]
    refine image_congr fun z _ => ?_
    simp only [Function.comp]
    exact ((ZMod.intCast_eq_intCast_iff _ _ _).2 (Int.mod_modEq _ _)).symm
  rw [h]
  refine (card_image_of_injOn ?_).symm
  intro x hx y hy e
  obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
  have := (ZMod.intCast_eq_intCast_iff _ _ _).1 e
  simpa [Int.ModEq] using this

theorem mem_image_emod' (N : ℕ) (W : Finset ℤ) (z : ℤ) :
    z % (N : ℤ) ∈ W.image (· % (N : ℤ)) ↔ (z : ZMod N) ∈ W.image (fun z : ℤ => (z : ZMod N)) := by
  simp only [mem_image]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [ZMod.intCast_eq_intCast_iff]; rfl

/-- Elements of `[0, n)` in the classes of `resid X k`. -/
def clsU (n k : ℤ) (X : Finset ℤ) : Finset ℤ := (Ico 0 n).filter (fun y => y % k ∈ resid X k)

theorem card_clsU {n k : ℤ} {X : Finset ℤ} (hk : 0 < k) (hkn : k ∣ n) (hn : 0 < n) :
    ((clsU n k X).card : ℤ) = n / k * (resid X k).card := by
  have hsum := card_eq_sum_card_image (fun y : ℤ => y % k) (clsU n k X)
  have himg : (clsU n k X).image (fun y : ℤ => y % k) = resid X k := by
    ext c
    simp only [mem_image, clsU, mem_filter, mem_Ico]
    constructor
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact hy
    · intro hc
      have hb := resid_bd hk hc
      refine ⟨c, ⟨⟨hb.1, lt_of_lt_of_le hb.2 (Int.le_of_dvd hn hkn)⟩, ?_⟩, Int.emod_eq_of_lt hb.1 hb.2⟩
      rwa [Int.emod_eq_of_lt hb.1 hb.2]
  rw [himg] at hsum
  have : ∀ c ∈ resid X k, (clsU n k X).filter (fun y => y % k = c) = cls n k c := by
    intro c hc
    ext y; simp only [clsU, cls, mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hc⟩, h2⟩
  rw [hsum, sum_congr rfl (fun c hc => by rw [this c hc])]
  push_cast
  rw [sum_congr rfl (fun c hc => card_cls hk hkn hn (resid_bd hk hc).1 (resid_bd hk hc).2),
    sum_const, nsmul_eq_mul]
  ring

/-- **Kneser's theorem, residue form with holes.** -/
theorem kneser_holes {n : ℤ} {P Q : Finset ℤ} (hn : 0 < n) (hPne : P.Nonempty) (hQne : Q.Nonempty)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x < n) (hQ : ∀ y ∈ Q, 0 ≤ y ∧ y < n) :
    ∃ k : ℤ, 0 < k ∧ k ∣ n ∧
      (∀ s ∈ resid (P + Q) n, (s + k) % n ∈ resid (P + Q) n) ∧
      (∀ g : ℤ, (∀ s ∈ resid (P + Q) n, (s + g) % n ∈ resid (P + Q) n) → k ∣ g) ∧
      n / k * (resid P k).card + n / k * (resid Q k).card ≤ (resid (P + Q) n).card + n / k := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
  have hN : 0 < N := by exact_mod_cast hn
  have : NeZero N := ⟨hN.ne'⟩
  set c : ℤ → ZMod N := fun z => (z : ZMod N) with hc
  set S := P.image c
  set T := Q.image c
  have hST : (P + Q).image c = S + T := image_add (Int.castAddHom (ZMod N))
  have hne : (S + T).Nonempty := (hPne.image c).add (hQne.image c)
  set H := (S + T).addStabSubgroup hne
  set i := H.index with hi
  have hHc : Nat.card H = (S + T).addStab.card :=
    Nat.subtype_card _ fun x => (mem_addStabSubgroup hne).symm
  have hidx : Nat.card H * i = N := by rw [hi, AddSubgroup.card_mul_index, Nat.card_zmod]
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hipos : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, mul_zero] at hidx; omega
    · exact h0
  have hiN : (i : ℤ) ∣ (N : ℤ) := ⟨Nat.card H, by rw [mul_comm]; exact_mod_cast hidx.symm⟩
  have hdivN : ((N : ℤ) / (i : ℤ)) = (Nat.card H : ℤ) := by
    rw [← Int.natCast_div, Nat.div_eq_of_eq_mul_left hipos hidx.symm]
  -- `H` is the set of multiples of `i`
  have hiH : (i : ZMod N) ∈ H := by
    have := AddSubgroup.nsmul_index_mem H (1 : ZMod N)
    simpa [hi] using this
  have hmulH : ∀ t : ℤ, ((t * i : ℤ) : ZMod N) ∈ H := by
    intro t
    have := H.zsmul_mem hiH t
    simpa [zsmul_eq_mul] using this
  set K : Finset (ZMod N) := (range (Nat.card H)).image (fun j : ℕ => ((j * i : ℕ) : ZMod N))
  have hKH : K ⊆ (S + T).addStab := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    rw [← mem_addStabSubgroup hne]
    have := hmulH j; push_cast at this ⊢; exact this
  have hKc : K.card = Nat.card H := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb e
    simp only [coe_range, Set.mem_Iio] at ha hb
    have e' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    have ha' : a * i < N := by rw [← hidx]; exact Nat.mul_lt_mul_of_pos_right ha hipos
    have hb' : b * i < N := by rw [← hidx]; exact Nat.mul_lt_mul_of_pos_right hb hipos
    rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at e'
    exact Nat.eq_of_mul_eq_mul_right hipos e'
  have hKeq : K = (S + T).addStab := eq_of_subset_of_card_le hKH (by rw [hKc, hHc])
  have hmemH : ∀ a b : ℤ, ((a : ZMod N) - (b : ZMod N)) ∈ (S + T).addStab ↔ a % i = b % i := by
    intro a b
    constructor
    · intro h
      rw [← hKeq] at h
      obtain ⟨j, -, hj⟩ := mem_image.1 h
      have : ((a - b : ℤ) : ZMod N) = ((j * i : ℕ) : ℤ) := by push_cast; rw [← hj]; push_cast; ring
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
      have : (i : ℤ) ∣ a - b := by
        have h2 : (i : ℤ) ∣ ((j * i : ℕ) : ℤ) := ⟨j, by push_cast; ring⟩
        have := dvd_sub h2 (dvd_trans hiN hd)
        simpa using this
      exact (Int.modEq_of_dvd this).symm
    · intro h
      rw [← mem_addStabSubgroup hne]
      obtain ⟨t, ht⟩ := (Int.ModEq.dvd (show b ≡ a [ZMOD i] from h.symm))
      have : (a : ZMod N) - b = ((t * i : ℤ) : ZMod N) := by
        rw [← Int.cast_sub, show a - b = t * i by linarith]
      rw [this]; exact hmulH t
  have hstabN : ∀ x : ZMod N, ∃ y : ℤ, 0 ≤ y ∧ y < N ∧ (y : ZMod N) = x := fun x =>
    ⟨x.val, by positivity, by exact_mod_cast ZMod.val_lt x, by simp⟩
  -- `X + H` is the image of `clsU`
  have hcard : ∀ X : Finset ℤ, X.Nonempty → (∀ x ∈ X, 0 ≤ x ∧ x < (N : ℤ)) →
      ((X.image c + (S + T).addStab).card : ℤ) = (N : ℤ) / i * (resid X i).card := by
    intro X hXne hX
    rw [← card_clsU (by exact_mod_cast hipos) hiN hn]
    have : X.image c + (S + T).addStab = (clsU N i X).image c := by
      ext z
      simp only [mem_add, mem_image, clsU, mem_filter, mem_Ico]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, h, hh, rfl⟩
        obtain ⟨y, hy0, hy1, hy⟩ := hstabN (c x + h)
        refine ⟨y, ⟨⟨hy0, hy1⟩, mem_resid.2 ⟨x, hx, ?_⟩⟩, hy⟩
        refine ((hmemH y x).1 ?_).symm
        simp only [hc] at hy ⊢; rw [hy]; simpa using hh
      · rintro ⟨y, ⟨⟨hy0, hy1⟩, hyr⟩, rfl⟩
        obtain ⟨x, hx, e⟩ := mem_resid.1 hyr
        exact ⟨c x, ⟨x, hx, rfl⟩, c y - c x, (hmemH y x).2 e.symm, by abel⟩
    rw [this, card_image_of_injOn]
    intro a ha b hb e
    simp only [coe_filter,  clsU, mem_Ico] at ha hb
    have := (ZMod.intCast_eq_intCast_iff' _ _ _).1 e
    rwa [Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt hb.1.1 hb.1.2] at this
  have hcardS : ((resid (P + Q) (N : ℤ)).card : ℤ) = (S + T).card := by
    rw [← hST]; exact_mod_cast card_image_emod' N (P + Q)
  have hmemS : ∀ s : ℤ, s % N ∈ resid (P + Q) N ↔ c s ∈ S + T := by
    intro s; rw [← hST]; exact mem_image_emod' N (P + Q) s
  refine ⟨i, by exact_mod_cast hipos, hiN, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨w, hw, rfl⟩ := mem_resid.1 hs
    rw [show (w % N + i) % N = (w + i) % N from Int.emod_add_emod _ _ _, hmemS]
    have hw' : c w ∈ S + T := (hmemS w).1 (mem_resid.2 ⟨w, hw, rfl⟩)
    have hiS : c i ∈ (S + T).addStab := by
      have := (hmemH i 0).2 (by simp); simpa [hc] using this
    have := (mem_addStab' hne).1 hiS _ hw'
    simpa [hc, add_comm] using this
  · intro g hg
    have hgS : c g ∈ (S + T).addStab := by
      rw [mem_addStab' hne]
      intro z hz
      obtain ⟨y, hy0, hy1, rfl⟩ := hstabN z
      have hy : y % N ∈ resid (P + Q) N := (hmemS y).2 hz
      rw [Int.emod_eq_of_lt hy0 hy1] at hy
      have := (hmemS (y + g)).1 (hg y hy)
      simpa [hc, add_comm] using this
    have := (hmemH g 0).1 (by simpa [hc] using hgS)
    exact Int.dvd_of_emod_eq_zero (by simpa using this)
  · have hk := add_kneser S T
    have e1 := hcard P hPne hP
    have e2 := hcard Q hQne hQ
    rw [hdivN] at e1 e2 ⊢
    rw [hcardS]
    rw [← hHc] at hk
    have : (((S + (S + T).addStab).card : ℕ) : ℤ) + ((T + (S + T).addStab).card : ℕ) ≤
        ((S + T).card : ℕ) + (Nat.card H : ℕ) := by exact_mod_cast hk
    linarith

end BridgePlan.Cited
