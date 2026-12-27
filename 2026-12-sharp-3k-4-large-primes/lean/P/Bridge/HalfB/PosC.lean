import P.Bridge.HalfB.Tips

/-!
# Block `HalfB`: Lemma w8b-pos (c) — `|F_X| ≥ 3` for a side of maximal size

Paper w8b-s4.tex, Lemma w8b-pos (c), proof of Proposition w8b-seam Step 2 ("Moreover `h ≥ 2`"), Lemma
w8-collide. For `X` of maximal size, input (I5) (B2's statement `loss_ge_three`, for the two smaller
sides `Y, Z`) gives three residues with two representations in the integer sumset `S_Y + S_Z ⊆ [0, p + D_X]`;
these are `s, s + p` with `0 ≤ s ≤ D_X`, and `D_X − s = (L_Y − y) + (L_Z − z)` lies in `F_X = H_Y + H_Z`.

* `collisions`: for a finite `E ⊆ [0, 2p)`, `|E| − |E mod p| ≤ #{s ∈ E : s + p ∈ E}`.
* `F_card_ge_three`: the lemma.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

section
variable {p : ℕ}

/-- Two representations of a residue in `[0, 2p)` differ by `p`. -/
theorem collisions (hp : 0 < p) (E : Finset ℤ) (hE : ∀ e ∈ E, 0 ≤ e ∧ e < 2 * p) :
    (E.card : ℤ) - (E.image (fun e : ℤ => (e : ZMod p))).card ≤
      ((E.filter (fun s : ℤ => s + (p : ℤ) ∈ E)).card : ℤ) := by
  classical
  set C := E.filter (fun s : ℤ => s + (p : ℤ) ∈ E)
  set G := E.filter (fun e => ¬ ((p : ℤ) ≤ e ∧ e - p ∈ E))
  have hcov : E ⊆ G ∪ C.image (fun s : ℤ => s + (p : ℤ)) := by
    intro e he
    by_cases h : (p : ℤ) ≤ e ∧ e - p ∈ E
    · exact mem_union_right _ (mem_image.2 ⟨e - p, mem_filter.2 ⟨h.2, by simpa using he⟩, by ring⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
  have hinj : Set.InjOn (fun e : ℤ => (e : ZMod p)) (G : Set ℤ) := by
    intro a ha b hb hab
    replace ha := mem_filter.1 (mem_coe.1 ha)
    replace hb := mem_filter.1 (mem_coe.1 hb)
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hab
    obtain ⟨m, hm⟩ := this
    have a1 := hE a ha.1; have b1 := hE b hb.1
    have hm' : m = 0 ∨ m = 1 ∨ m = -1 := by
      have hp' : (0 : ℤ) < p := by exact_mod_cast hp
      rcases lt_trichotomy m 0 with h | h | h
      · right; right
        by_contra hne
        have : m ≤ -2 := by omega
        have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left this hp'.le
        omega
      · left; exact h
      · right; left
        by_contra hne
        have : 2 ≤ m := by omega
        have : (p : ℤ) * 2 ≤ p * m := mul_le_mul_of_nonneg_left this hp'.le
        omega
    rcases hm' with h | h | h
    · subst h; simp at hm; omega
    · subst h
      exfalso; apply hb.2
      exact ⟨by omega, by rw [show b - p = a by linarith]; exact ha.1⟩
    · subst h
      exfalso; apply ha.2
      exact ⟨by omega, by rw [show a - p = b by linarith]; exact hb.1⟩
  have c1 := card_le_card hcov
  have c2 := card_union_le G (C.image (fun s : ℤ => s + (p : ℤ)))
  have c3 : (C.image (fun s : ℤ => s + (p : ℤ))).card ≤ C.card := card_image_le
  have c4 : G.card ≤ (E.image (fun e : ℤ => (e : ZMod p))).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card (image_subset_image (filter_subset _ _))
  omega

end

section
variable {p : ℕ} [Fact p.Prime]

theorem side_third (A B C : Finset (ZMod p)) (i : Fin 3) :
    side A B C (3 - j3 i - k3 i) = side A B C i := by
  fin_cases i <;> rfl

/-- The loss of the integer pair `(S_j, S_l)` against the sides. -/
theorem loss_le_collisions {A B C : Finset (ZMod p)} (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) (j l : Fin 3) :
    ∃ U' V' : Finset ℤ, IsLift U' (side A B C j) ∧ IsLift V' (side A B C l) ∧
      loss U' V' (side A B C j) (side A B C l) ≤
        ((c.S j + c.S l).filter (fun s : ℤ => s + (p : ℤ) ∈ c.S j + c.S l)).card := by
  classical
  obtain ⟨d, hd, t, hX, hsum⟩ := hl
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set dv : ℤ := (d.val : ℤ)
  have hdv : (dv : ZMod p) = d := by simp [dv]
  have hdv0 : dv ≠ 0 := by
    intro h0; apply hd; rw [← hdv, h0]; simp
  let f : Fin 3 → ℤ → ℤ := fun i z => dv * z + ((t i).val : ℤ)
  have hf : ∀ i z, ((f i z : ℤ) : ZMod p) = d * (z : ZMod p) + t i := by
    intro i z; simp [f, hdv]
  have finj : ∀ i, Function.Injective (f i) := by
    intro i a b e
    simp only [f] at e
    exact mul_left_cancel₀ hdv0 (by linarith)
  have hlift : ∀ i, IsLift ((c.S i).image (f i)) (side A B C i) := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [hX i, image_image]
      apply image_congr; intro z _; simp only [Function.comp, hf]
    · rw [card_image_of_injective _ (finj i), card_side c ⟨d, hd, t, hX, hsum⟩ i]
  refine ⟨_, _, hlift j, hlift l, ?_⟩
  set E := c.S j + c.S l
  have hE : ∀ e ∈ E, 0 ≤ e ∧ e < 2 * p := by
    intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 he
    have := c.sub j a ha; have := c.sub l b hb; have := c.L_lt j; have := c.L_lt l
    omega
  have hcol := collisions hp E hE
  -- `|U' + V'| ≤ |E|`
  have h1 : ((c.S j).image (f j) + (c.S l).image (f l)) ⊆
      E.image (fun s => dv * s + ((t j).val + (t l).val : ℤ)) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
    exact mem_image.2 ⟨y + z, mem_add.2 ⟨y, hy, z, hz, rfl⟩, by simp only [f]; ring⟩
  have h1' := (card_le_card h1).trans card_image_le
  -- `|side j + side l| = |E mod p|`
  have h2 : side A B C j + side A B C l =
      (E.image (fun e : ℤ => (e : ZMod p))).image (fun x => d * x + (t j + t l)) := by
    rw [hX j, hX l, image_image]
    ext x
    simp only [mem_add, mem_image, Function.comp]
    constructor
    · rintro ⟨a, ⟨y, hy, rfl⟩, b, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨y + z, mem_add.2 ⟨y, hy, z, hz, rfl⟩, by push_cast; ring⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 he
      exact ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, by push_cast; ring⟩
  have h2' : (side A B C j + side A B C l).card = (E.image (fun e : ℤ => (e : ZMod p))).card := by
    rw [h2]
    apply card_image_of_injective
    intro a b e
    exact mul_left_cancel₀ hd (add_right_cancel e)
  unfold loss
  rw [h2']
  have : (((c.S j).image (f j) + (c.S l).image (f l)).card : ℤ) ≤ E.card := by exact_mod_cast h1'
  linarith

/-- **Lemma w8b-pos (c)**: for `X = i` of maximal size, `|F_X| ≥ 3`. -/
theorem F_card_ge_three [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {n : ℤ} (hc : c.toConfig.CutHyp n)
    (i : Fin 3) (hY : (c.S (j3 i)).card ≤ (c.S i).card) (hZ : (c.S (k3 i)).card ≤ (c.S i).card) :
    3 ≤ (c.toConfig.FF n i).card := by
  classical
  set K := c.toConfig with hK
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hext : Extremal (side A B C (j3 i)) (side A B C (k3 i)) (side A B C i) := by
    have := extremal_rot (extremal_pair A B C h (j3 i) (k3 i) (by fin_cases i <;> decide))
    rwa [side_third] at this
  have hrr : trioR (side A B C (j3 i)) (side A B C (k3 i)) (side A B C i) = trioR A B C := by
    rw [trioR_rot, ← side_third A B C i, trioR_pair A B C _ _ (by fin_cases i <;> decide)]
  have cs := fun l => card_side c hl l
  -- three collisions
  set E := c.S (j3 i) + c.S (k3 i)
  have hcol : 3 ≤ ((E.filter (fun s : ℤ => s + (p : ℤ) ∈ E)).card : ℤ) := by
    rcases le_total (c.S (j3 i)).card (c.S (k3 i)).card with hle | hle
    · obtain ⟨U', V', hU, hV, hloss⟩ := loss_le_collisions c hl (j3 i) (k3 i)
      have := loss_ge_three hext (by rw [cs, cs]; exact hle) (by rw [cs, cs]; exact hZ)
        (by rw [hrr]; exact hr) U' V' hU hV
      linarith
    · obtain ⟨U', V', hU, hV, hloss⟩ := loss_le_collisions c hl (k3 i) (j3 i)
      have := loss_ge_three (extremal_swap hext) (by rw [cs, cs]; exact hle)
        (by rw [cs, cs]; exact hY) (by rw [trioR_swap, hrr]; exact hr) U' V' hU hV
      rw [add_comm (c.S (k3 i))] at hloss
      linarith
  -- into `F_X`
  have hDn := hc.D_le i
  have hDi : K.D i = c.L (j3 i) + c.L (k3 i) - p := rfl
  have hsub : (E.filter (fun s : ℤ => s + (p : ℤ) ∈ E)).image (fun s => K.D i - s) ⊆ K.FF n i := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    obtain ⟨hsE, hsp⟩ := mem_filter.1 hs
    obtain ⟨y, hy, z, hz, hyz⟩ := mem_add.1 hsp
    have by' := c.sub _ y hy; have bz := c.sub _ z hz
    have hs0 : 0 ≤ s := by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hsE
      have := c.sub _ a ha; have := c.sub _ b hb; omega
    refine mem_add.2 ⟨c.L (j3 i) - y, ?_, c.L (k3 i) - z, ?_, by omega⟩
    · rw [Config.mem_H, Config.mem_dfc]
      exact ⟨⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hy, by omega, by
        simp only [hK, HalfAI.LiftCfg.toConfig]; omega⟩, by omega⟩
    · rw [Config.mem_H, Config.mem_dfc]
      exact ⟨⟨by simpa [hK, HalfAI.LiftCfg.toConfig] using hz, by omega, by
        simp only [hK, HalfAI.LiftCfg.toConfig]; omega⟩, by omega⟩
  have := card_le_card hsub
  rw [card_image_of_injective _ (sub_right_injective)] at this
  omega

end

end BridgePlan.HalfB
