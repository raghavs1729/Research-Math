import P.Bridge.HalfB.FiveF

/-!
# Block `HalfB`: Lemma w8b-contact3 (three contacts for the set of maximal size)

w8b-s5.tex, Lemma w8b-contact3. The heights `φ(v) = 2v` (core) and `2v − p` (high) (`ht`, Contact.lean)
give a lift of the dilated pair `(2Y, 2Z)`; its projection loss is at most the number of integers that
are both a core–core sum and a mixed sum (`loss_le_both`); by (I5) for the two smaller sets (B2
`loss_ge_three`, statement) there are at least three, so the largest is at least the smallest plus 2.
* `contact3`: if `X = i` has maximal size, `Q − μ_Y − μ_Z ≥ t_X + 3 − max(α_Y, α_Z)` for interior
  deficits `μ_Y ∈ V_Y`, `μ_Z ∈ V_Z` of the two summands (the text's `K_X ≥ min{m_Y − t_Z, m_Z − t_Y} + 2`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem p_odd' (hp2 : p ≠ 2) : (p : ℤ) % 2 = 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with h | ⟨k, hk⟩
  · exact absurd h hp2
  · omega

/-- The loss of a lift whose integer values `φ i z ≡ 2z` lie in a window of width `2p`. -/
theorem loss_le_coll {A B C : Finset (ZMod p)} (c : HalfAI.LiftCfg p)
    (hl : c.IsLiftOf (side A B C)) (hp2 : p ≠ 2) (j l : Fin 3) (φ : Fin 3 → ℤ → ℤ)
    (hφ : ∀ i, ∀ z ∈ c.S i, ((φ i z : ℤ) : ZMod p) = 2 * (z : ZMod p)) (a : ℤ)
    (hE : ∀ e ∈ (c.S j).image (φ j) + (c.S l).image (φ l), a ≤ e ∧ e < a + 2 * p) :
    ∃ U' V' : Finset ℤ, IsLift U' (side A B C j) ∧ IsLift V' (side A B C l) ∧
      loss U' V' (side A B C j) (side A B C l) ≤
        (((c.S j).image (φ j) + (c.S l).image (φ l)).filter
          (fun e : ℤ => e + (p : ℤ) ∈ (c.S j).image (φ j) + (c.S l).image (φ l))).card := by
  classical
  have hl' := hl
  obtain ⟨d, hd, t, hX, hsum⟩ := hl
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := (Fact.out : p.Prime).two_le
    omega
  set d' : ZMod p := d * 2⁻¹
  have hd' : d' * 2 = d := by simp only [d']; rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hd'0 : d' ≠ 0 := fun h0 => hd (by rw [← hd', h0, zero_mul])
  set dv : ℤ := (d'.val : ℤ)
  have hdv : (dv : ZMod p) = d' := by simp [dv]
  have hdv0 : dv ≠ 0 := by intro h0; apply hd'0; rw [← hdv, h0]; simp
  let f : Fin 3 → ℤ → ℤ := fun i z => dv * φ i z + ((t i).val : ℤ)
  have hf : ∀ i, ∀ z ∈ c.S i, ((f i z : ℤ) : ZMod p) = d * (z : ZMod p) + t i := by
    intro i z hz
    show ((dv * φ i z + ((t i).val : ℤ) : ℤ) : ZMod p) = _
    push_cast; rw [hφ i z hz, hdv, ZMod.natCast_zmod_val, ← hd']; ring
  have finj : ∀ i, Set.InjOn (f i) (c.S i) := by
    intro i a ha b hb e
    have e' := congrArg (fun x : ℤ => (x : ZMod p)) e
    rw [hf i a ha, hf i b hb] at e'
    have b1 := c.sub i a ha; have b2 := c.sub i b hb
    exact eq_of_cast_eq b1.1 (lt_of_le_of_lt b1.2 (c.L_lt i)) b2.1 (lt_of_le_of_lt b2.2 (c.L_lt i))
      (mul_left_cancel₀ hd (add_right_cancel e'))
  have hlift : ∀ i, IsLift ((c.S i).image (f i)) (side A B C i) := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [hX i, image_image]
      apply image_congr; intro z hz; simp only [Function.comp]; exact hf i z hz
    · rw [card_image_of_injOn (finj i), card_side c hl' i]
  refine ⟨_, _, hlift j, hlift l, ?_⟩
  set E := (c.S j).image (φ j) + (c.S l).image (φ l)
  set E2 := E.image (fun e => e - a)
  have hE2 : ∀ e ∈ E2, 0 ≤ e ∧ e < 2 * p := by
    intro e he; obtain ⟨x, hx, rfl⟩ := mem_image.1 he; have := hE x hx; constructor <;> omega
  have hcol := collisions hp E2 hE2
  have hc1 : E2.card = E.card := card_image_of_injective _ (sub_left_injective)
  have hc2 : (E2.filter (fun s : ℤ => s + (p : ℤ) ∈ E2)).card =
      (E.filter (fun e : ℤ => e + (p : ℤ) ∈ E)).card := by
    have : E2.filter (fun s : ℤ => s + (p : ℤ) ∈ E2) = (E.filter (fun e : ℤ => e + (p : ℤ) ∈ E)).image (fun e => e - a) := by
      ext s; simp only [E2, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        have : y = x + p := by linarith
        rw [← this]; exact hy
      · rintro ⟨x, ⟨hx, hxp⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, ⟨x + p, hxp, by ring⟩⟩
    rw [this, card_image_of_injective _ sub_left_injective]
  have hc3 : (E2.image (fun e : ℤ => (e : ZMod p))).card = (E.image (fun e : ℤ => (e : ZMod p))).card := by
    have : E2.image (fun e : ℤ => (e : ZMod p)) = (E.image (fun e : ℤ => (e : ZMod p))).image (· - (a : ZMod p)) := by
      simp only [E2, image_image]; apply image_congr; intro x _; simp
    rw [this, card_image_of_injective _ (sub_left_injective)]
  -- `|U' + V'| ≤ |E|`
  have h1 : ((c.S j).image (f j) + (c.S l).image (f l)) ⊆
      E.image (fun s => dv * s + ((t j).val + (t l).val : ℤ)) := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    exact mem_image.2 ⟨φ j y + φ l z, add_mem_add (mem_image_of_mem _ hy) (mem_image_of_mem _ hz),
      by simp only [f]; ring⟩
  have h1' := (card_le_card h1).trans card_image_le
  -- `|side j + side l| = |E mod p|`
  have h2' : side A B C j + side A B C l =
      (E.image (fun e : ℤ => (e : ZMod p))).image (fun x => d' * x + (t j + t l)) := by
    rw [hX j, hX l]
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
      refine mem_image.2 ⟨((φ j y + φ l z : ℤ) : ZMod p), mem_image.2 ⟨φ j y + φ l z,
        add_mem_add (mem_image_of_mem _ hy) (mem_image_of_mem _ hz), rfl⟩, ?_⟩
      push_cast; rw [hφ j y hy, hφ l z hz, ← hd']; ring
    · intro hx
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hx
      obtain ⟨e, he, rfl⟩ := mem_image.1 hw
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 he
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
      refine mem_add.2 ⟨_, mem_image.2 ⟨y, hy, rfl⟩, _, mem_image.2 ⟨z, hz, rfl⟩, ?_⟩
      push_cast; rw [hφ j y hy, hφ l z hz, ← hd']; ring
  have h2'' : (side A B C j + side A B C l).card = (E.image (fun e : ℤ => (e : ZMod p))).card := by
    rw [h2']
    apply card_image_of_injective
    intro x y e
    exact mul_left_cancel₀ hd'0 (add_right_cancel e)
  unfold loss
  rw [h2'']
  have : (((c.S j).image (f j) + (c.S l).image (f l)).card : ℤ) ≤ E.card := by exact_mod_cast h1'
  rw [hc1, hc2, hc3] at hcol
  linarith

/-- The type analysis of a collision: `e + p` and `e` are sums of heights only as a core–core sum and
a mixed sum of the same integer. -/
theorem coll_arith (p N Lj Ll y z y' z' ky kz ky' kz' : ℤ) (hp : p % 2 = 1) (hN : 0 < N)
    (hNp : 16 * N ≤ p) (lj : 32 * Lj + N ≥ 16 * p) (ll : 32 * Ll + N ≥ 16 * p)
    (uj : 32 * Lj ≤ 16 * p + N) (ul : 32 * Ll ≤ 16 * p + N)
    (hy : 0 ≤ y ∧ y ≤ Lj ∧ ((ky = 1 ∧ 16 * (Lj - y) ≤ N) ∨ (ky = 0 ∧ 64 * y ≤ 16 * p + N)))
    (hz : 0 ≤ z ∧ z ≤ Ll ∧ ((kz = 1 ∧ 16 * (Ll - z) ≤ N) ∨ (kz = 0 ∧ 64 * z ≤ 16 * p + N)))
    (hy' : 0 ≤ y' ∧ y' ≤ Lj ∧ ((ky' = 1 ∧ 16 * (Lj - y') ≤ N) ∨ (ky' = 0 ∧ 64 * y' ≤ 16 * p + N)))
    (hz' : 0 ≤ z' ∧ z' ≤ Ll ∧ ((kz' = 1 ∧ 16 * (Ll - z') ≤ N) ∨ (kz' = 0 ∧ 64 * z' ≤ 16 * p + N)))
    (h : (2 * y - ky * p) + (2 * z - kz * p) = (2 * y' - ky' * p) + (2 * z' - kz' * p) + p) :
    ky = 0 ∧ kz = 0 ∧ ky' + kz' = 1 ∧ y + z = y' + z' := by
  obtain ⟨y0, y1, hy | hy⟩ := hy <;> obtain ⟨z0, z1, hz | hz⟩ := hz <;>
    obtain ⟨a0, a1, hy' | hy'⟩ := hy' <;> obtain ⟨b0, b1, hz' | hz'⟩ := hz' <;>
    (rw [hy.1, hz.1, hy'.1, hz'.1] at h ⊢) <;> omega

/-- **Lemma w8b-contact3**. -/
theorem contact3 [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hq : 16 * |c.q| ≤ N) (i : Fin 3) (hY : (c.S (j3 i)).card ≤ (c.S i).card)
    (hZ : (c.S (k3 i)).card ≤ (c.S i).card) :
    ∃ y ∈ c.toConfig.V N (j3 i), ∃ z ∈ c.toConfig.V N (k3 i),
      c.toConfig.t N i + 3 - max (c.toConfig.aa N (j3 i)) (c.toConfig.aa N (k3 i)) ≤
        c.toConfig.Qs - y - z := by
  classical
  set K := c.toConfig with hK
  set j := j3 i
  set l := k3 i
  have hN := hf.N_pos
  have hn : 0 ≤ N := hN.le
  have hNp := hf.Np
  have hp2 : p ≠ 2 := by omega
  have hpo := p_odd' (p := p) hp2
  -- the height lift
  have hφ : ∀ i', ∀ z ∈ c.S i', ((ht c N i' z : ℤ) : ZMod p) = 2 * (z : ZMod p) := by
    intro i' z _; unfold ht; split_ifs <;> push_cast <;> simp
  have bnd : ∀ i', ∀ s ∈ c.S i', 0 ≤ s ∧ s ≤ c.L i' ∧
      ((ht c N i' s = 2 * s - p ∧ 16 * (c.L i' - s) ≤ N) ∨ (ht c N i' s = 2 * s ∧ 64 * s ≤ 16 * p + N)) := by
    intro i' s hs
    have b := c.sub i' s hs
    refine ⟨b.1, b.2, ?_⟩
    by_cases hh : Hi c N i' s
    · left; unfold ht; rw [if_pos hh]; unfold Hi at hh; exact ⟨by ring, hh⟩
    · right; unfold ht; rw [if_neg hh]; exact ⟨by ring, hf.core i' s hs hh⟩
  have hE : ∀ e ∈ (c.S j).image (ht c N j) + (c.S l).image (ht c N l), -N ≤ e ∧ e < -N + 2 * p := by
    intro e he
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 he
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    have b1 := bnd j y hy; have b2 := bnd l z hz
    have := hf.L_lo j; have := hf.L_lo l; have := hf.L_hi j; have := hf.L_hi l
    rcases b1 with ⟨g1, g2, ⟨e1, f1⟩ | ⟨e1, f1⟩⟩ <;> rcases b2 with ⟨g3, g4, ⟨e2, f2⟩ | ⟨e2, f2⟩⟩ <;>
      rw [e1, e2] <;> constructor <;> omega
  obtain ⟨U', V', hU, hV, hloss⟩ := loss_le_coll c hl hp2 j l (ht c N) hφ (-N) hE
  -- (I5): the loss is at least three
  have hext : Extremal (side A B C j) (side A B C l) (side A B C i) := by
    have := extremal_rot (extremal_pair A B C h j l (by fin_cases i <;> decide))
    rwa [side_third] at this
  have hrr : trioR (side A B C j) (side A B C l) (side A B C i) = trioR A B C := by
    rw [trioR_rot, ← side_third A B C i, trioR_pair A B C _ _ (by fin_cases i <;> decide)]
  have cs := fun l' => card_side c hl l'
  have h3 : 3 ≤ loss U' V' (side A B C j) (side A B C l) := by
    rcases le_total (c.S j).card (c.S l).card with hle | hle
    · exact loss_ge_three hext (by rw [cs, cs]; exact hle) (by rw [cs, cs]; exact hZ)
        (by rw [hrr]; exact hr) U' V' hU hV
    · have := loss_ge_three (extremal_swap hext) (by rw [cs, cs]; exact hle)
        (by rw [cs, cs]; exact hY) (by rw [trioR_swap, hrr]; exact hr) V' U' hV hU
      unfold loss at this ⊢; rw [add_comm V', add_comm (side A B C l)] at this; exact this
  -- collisions are integers both core–core and mixed
  set E := (c.S j).image (ht c N j) + (c.S l).image (ht c N l)
  set Both := (((c.S j).filter (fun y => ¬ Hi c N j y)) ×ˢ ((c.S l).filter (fun z => ¬ Hi c N l z))).image
      (fun x => x.1 + x.2) ∩
    (((c.S j) ×ˢ (c.S l)).filter (fun x => (Hi c N j x.1 ↔ ¬ Hi c N l x.2))).image (fun x => x.1 + x.2)
  have hcoll : ∀ e ∈ E.filter (fun e : ℤ => e + (p : ℤ) ∈ E), (e + p) / 2 ∈ Both ∧ 2 * ((e + p) / 2) = e + p := by
    intro e he
    obtain ⟨he, hep⟩ := mem_filter.1 he
    obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hep
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    obtain ⟨u', hu', v', hv', rfl⟩ := mem_add.1 he
    obtain ⟨y', hy', rfl⟩ := mem_image.1 hu'
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hv'
    have kk : ∀ i', ∀ s ∈ c.S i', ∃ k : ℤ, ht c N i' s = 2 * s - k * p ∧ 0 ≤ s ∧ s ≤ c.L i' ∧
        ((k = 1 ∧ 16 * (c.L i' - s) ≤ N) ∨ (k = 0 ∧ 64 * s ≤ 16 * p + N)) ∧ (k = 1 ↔ Hi c N i' s) := by
      intro i' s hs
      have b := c.sub i' s hs
      by_cases hh : Hi c N i' s
      · refine ⟨1, by unfold ht; rw [if_pos hh]; ring, b.1, b.2, Or.inl ⟨rfl, hh⟩, by simp [hh]⟩
      · refine ⟨0, by unfold ht; rw [if_neg hh]; ring, b.1, b.2, Or.inr ⟨rfl, hf.core i' s hs hh⟩, by simp [hh]⟩
    obtain ⟨ky, ey, by0, by1, byk, iy⟩ := kk j y hy
    obtain ⟨kz, ez, bz0, bz1, bzk, iz⟩ := kk l z hz
    obtain ⟨ky', ey', b0', b1', bk', iy'⟩ := kk j y' hy'
    obtain ⟨kz', ez', c0', c1', ck', iz'⟩ := kk l z' hz'
    rw [ey, ez, ey', ez'] at huv
    obtain ⟨r1, r2, r3, r4⟩ := coll_arith p N (c.L j) (c.L l) y z y' z' ky kz ky' kz' hpo hN hNp
      (hf.L_lo j) (hf.L_lo l) (hf.L_hi j) (hf.L_hi l) ⟨by0, by1, byk⟩ ⟨bz0, bz1, bzk⟩
      ⟨b0', b1', bk'⟩ ⟨c0', c1', ck'⟩ huv
    have hs : (2 * y' - ky' * p + (2 * z' - kz' * p) + p) / 2 = y + z := by
      rw [show 2 * y' - ky' * p + (2 * z' - kz' * p) + p = 2 * (y + z) by
        have : (ky' + kz') * p = p := by rw [r3]; ring
        linarith]
      simp
    rw [ey', ez']
    refine ⟨?_, ?_⟩
    · rw [hs]
      refine mem_inter.2 ⟨mem_image.2 ⟨(y, z), mem_product.2 ⟨mem_filter.2 ⟨hy, fun hh => ?_⟩,
        mem_filter.2 ⟨hz, fun hh => ?_⟩⟩, rfl⟩, mem_image.2 ⟨(y', z'), mem_filter.2 ⟨mem_product.2 ⟨hy', hz'⟩, ?_⟩, r4.symm⟩⟩
      · have := iy.2 hh; omega
      · have := iz.2 hh; omega
      · show Hi c N j y' ↔ ¬ Hi c N l z'
        constructor
        · intro h1 h2; have := iy'.2 h1; have := iz'.2 h2; omega
        · intro h1; by_contra h2
          have a1 : ky' ≠ 1 := fun e => h2 (iy'.1 e)
          have a2 : kz' ≠ 1 := fun e => h1 (iz'.1 e)
          omega
    · rw [hs]
      have : (ky' + kz') * p = p := by rw [r3]; ring
      linarith
  have hcard : (E.filter (fun e : ℤ => e + (p : ℤ) ∈ E)).card ≤ Both.card := by
    apply card_le_card_of_injOn (fun e : ℤ => (e + (p : ℤ)) / 2) (fun e he => (hcoll e he).1)
    intro a ha b hb hab
    have h1 := (hcoll a ha).2; have h2 := (hcoll b hb).2
    simp only at hab
    omega
  have hB3 : 3 ≤ Both.card := by
    have : (3 : ℤ) ≤ Both.card := by
      have := hloss; have : ((E.filter (fun e : ℤ => e + (p : ℤ) ∈ E)).card : ℤ) ≤ Both.card := by
        exact_mod_cast hcard
      linarith
    exact_mod_cast this
  -- the largest is at least the smallest plus two
  have hne : Both.Nonempty := by rw [← card_pos]; omega
  set smax := Both.max' hne
  set smin := Both.min' hne
  have hspread : smin + 2 ≤ smax := by
    have hsub : Both ⊆ Icc smin smax := fun x hx => mem_Icc.2 ⟨min'_le _ _ hx, le_max' _ _ hx⟩
    have := card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  obtain ⟨hmax1, -⟩ := mem_inter.1 (max'_mem Both hne)
  obtain ⟨-, hmin2⟩ := mem_inter.1 (min'_mem Both hne)
  obtain ⟨⟨y, z⟩, hyz, hyzs⟩ := mem_image.1 hmax1
  obtain ⟨hyc, hzc⟩ := mem_product.1 hyz
  obtain ⟨hy, hy0⟩ := mem_filter.1 hyc
  obtain ⟨hz, hz0⟩ := mem_filter.1 hzc
  obtain ⟨⟨y', z'⟩, hyz', hyzs'⟩ := mem_image.1 hmin2
  obtain ⟨hyz'', hmix⟩ := mem_filter.1 hyz'
  obtain ⟨hy', hz'⟩ := mem_product.1 hyz''
  simp only at hyzs hyzs' hmix
  have tY := H_small c hf j _ (Config.t_mem (K := K) hn j)
  have tZ := H_small c hf l _ (Config.t_mem (K := K) hn l)
  have tY' : 16 * K.t N j ≤ N := tY
  have tZ' : 16 * K.t N l ≤ N := tZ
  have bz' := c.sub l z' hz'; have by'' := c.sub j y' hy'
  have hmin' : c.L j - K.t N j ≤ y + z - 2 ∨ c.L l - K.t N l ≤ y + z - 2 := by
    by_cases hh : Hi c N j y'
    · left; have := deficit_le_t c j hy' hh
      have e : c.toConfig.t N j = K.t N j := rfl
      rw [e] at this; omega
    · right; have hh' : Hi c N l z' := by by_contra hc; exact hh (hmix.2 hc)
      have := deficit_le_t c l hz' hh'
      have e : c.toConfig.t N l = K.t N l := rfl
      rw [e] at this; omega
  have hmin'' : c.L j - K.t N j ≤ y + z ∨ c.L l - K.t N l ≤ y + z := by
    rcases hmin' with e | e
    · left; omega
    · right; omega
  have hQs : K.Qs = c.L i + c.L j + c.L l - p - c.q := by
    simp only [Config.Qs, hK, HalfAI.LiftCfg.toConfig, j, l]
    fin_cases i <;> simp [j3, k3] <;> ring
  have hq1 : -N ≤ 16 * c.q := by have := neg_abs_le c.q; linarith
  have hq2 : 16 * c.q ≤ N := by have := le_abs_self c.q; linarith
  obtain ⟨a1, a2, a3, a4⟩ := path_arith p N (c.L i) (c.L j) (c.L l) y z _ _ c.q hN hf.Np
    (hf.L_lo i) (hf.L_lo _) (hf.L_lo _) (hf.L_hi i) (hf.L_hi _) (hf.L_hi _)
    (hf.core _ y hy hy0) (hf.core _ z hz hz0) tY' tZ' hq1 hq2 hmin''
  rw [← hQs] at a2 a4
  have hyV : c.L j - y ∈ K.V N j := by
    have hb := c.sub _ y hy
    exact (Config.mem_V_iff (K := K) hb.1 hb.2 (by simp only [Config.J, mem_Icc]; exact ⟨a1, a2⟩)).2 hy
  have hzV : c.L l - z ∈ K.V N l := by
    have hb := c.sub _ z hz
    exact (Config.mem_V_iff (K := K) hb.1 hb.2 (by simp only [Config.J, mem_Icc]; exact ⟨a3, a4⟩)).2 hz
  refine ⟨_, hyV, _, hzV, ?_⟩
  have eY : K.aa N j = K.t N l + K.t N i + 1 - K.m j := by
    simp only [Config.aa, j, l, Config.j3_k3, Config.k3_j3]
  have eZ : K.aa N l = K.t N i + K.t N j + 1 - K.m l := by
    simp only [Config.aa, j, l, Config.j3_k3', Config.k3_k3]
  have mY : K.m j = K.Qs - c.L j := by
    have := K.L_sub_Qs j; have e : K.L j = c.L j := rfl; omega
  have mZ : K.m l = K.Qs - c.L l := by
    have := K.L_sub_Qs l; have e : K.L l = c.L l := rfl; omega
  have m1 := le_max_left (K.aa N j) (K.aa N l)
  have m2 := le_max_right (K.aa N j) (K.aa N l)
  rcases hmin' with e | e <;> omega

end BridgePlan.HalfB
