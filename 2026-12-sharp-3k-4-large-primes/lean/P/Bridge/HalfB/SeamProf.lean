import P.Bridge.HalfB.SeamH2
import P.Bridge.HalfB.TightB

/-!
# Block `HalfB`: the seam colouring of a configuration and its profiles (Prop. w8b-seam, Step 2 (i))

w8b-s4.tex, Lemma w8b-seampath and Proposition w8b-seam, Step 2. For distinct indices `i, a, b` (the
tight set `i`, the start set `a`, the other set `b`), with `μ_a = min V_a`, `μ_b = min V_b` (interior
deficits) and `k = Q − μ_a − μ_b`: position `j ∈ [0, k]` is blue if `μ_a + j ∈ V_a`, red if
`Q − μ_a − j ∈ V_b`. `col`: this is a colouring of Lemma w8b-colour for `H = H_i` (`Tight.Col`).
`blank_le`: its blanks number at most `d_i` (via (w8b-dX), `card_D`). When they number exactly `d_i`
(`exact`): every element of the set (w8b-dX) is `μ_a + j` for a blank `j`, and so (`above_a`,
`above_b`) both profiles are full above `k` — Step 2 (i).
-/

open Finset

namespace BridgePlan.HalfB.Config

variable {p : ℕ} (K : Config p)

/-- Avoidance in any order of the three sets. -/
theorem avoid_perm {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {x y z : ℤ}
    (hx : x ∈ K.S a) (hy : y ∈ K.S b) (hz : z ∈ K.S c) (h : (p : ℤ) ∣ x + y + z - K.q) : False := by
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact K.avoid_cyc a hx hy hz h
  · exact K.avoid_cyc a hx hz hy (by rwa [show x + z + y - K.q = x + y + z - K.q by ring])

/-- A forbidden sum in high coordinates. -/
theorem forbid {i a b : Fin 3} (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) {v w η : ℤ}
    (hv : v ∈ K.dfc a) (hw : w ∈ K.dfc b) (hη : η ∈ K.dfc i) (h : v + w + η = K.Qs) : False := by
  have hv' := (K.mem_dfc.1 hv).1; have hw' := (K.mem_dfc.1 hw).1; have hη' := (K.mem_dfc.1 hη).1
  have hs := sum3 K.L hia hab hib
  apply K.avoid_perm hia hab hib hη' hv' hw'
  refine ⟨1, ?_⟩
  simp only [Qs] at h
  linarith

/-- Blue positions. -/
def blueC (n : ℤ) (a : Fin 3) (μa k : ℤ) : Finset ℤ := (Icc 0 k).filter (fun j => μa + j ∈ K.V n a)
/-- Red positions. -/
def redC (n : ℤ) (b : Fin 3) (μa k : ℤ) : Finset ℤ :=
  (Icc 0 k).filter (fun j => K.Qs - μa - j ∈ K.V n b)
/-- The set (w8b-dX). -/
def Dset (n : ℤ) (a b : Fin 3) : Finset ℤ :=
  (K.J n).filter (fun w => w ∉ K.V n a ∧ K.Qs - w ∉ K.V n b)

theorem mem_V' {n : ℤ} {j : Fin 3} {w : ℤ} : w ∈ K.V n j ↔ w ∈ K.dfc j ∧ n + 1 ≤ w ∧ w ≤ K.Qs - n - 1 := by
  simp only [V, J, mem_filter, mem_Icc]

/-- `|(w8b-dX)| = d_i` in either order of the other two sets. -/
theorem card_D (n : ℤ) {i a b : Fin 3} (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) :
    ((K.Dset n a b).card : ℤ) = K.d n i := by
  have e1 : K.Dset n (k3 i) (j3 i) = (K.J n) \ (K.V n (k3 i) ∪ (K.V n (j3 i)).image (fun w => K.Qs - w)) := by
    ext w; simp only [Dset, mem_filter, mem_sdiff, mem_union, mem_image, not_or, not_exists, not_and]
    constructor
    · rintro ⟨hw, h1, h2⟩; exact ⟨hw, h1, fun u hu he => h2 (by rw [← he]; simpa using hu)⟩
    · rintro ⟨hw, h1, h2⟩; exact ⟨hw, h1, fun h => h2 _ h (by ring)⟩
  have e2 : K.Dset n (j3 i) (k3 i) = (K.Dset n (k3 i) (j3 i)).image (fun w => K.Qs - w) := by
    ext w; simp only [Dset, J, mem_filter, mem_image, mem_Icc]
    constructor
    · rintro ⟨hw, h1, h2⟩; exact ⟨K.Qs - w, ⟨⟨by omega, by omega⟩, h2, by simpa using h1⟩, by ring⟩
    · rintro ⟨u, ⟨hu, h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, h2, by simpa using h1⟩
  have hT := K.card_T n i
  rcases others hia hab hib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [e2, card_image_of_injective _ sub_right_injective, e1]; exact hT
  · rw [e1]; exact hT

variable {n : ℤ} {i a b : Fin 3} {μa μb : ℤ}

/-- The seam colouring is a colouring of Lemma w8b-colour. -/
theorem col (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) (hn : 0 ≤ n) (ht1 : 1 ≤ K.t n i)
    (ha : μa ∈ K.V n a) (hb : μb ∈ K.V n b) (hk : 0 ≤ K.Qs - μa - μb) :
    Tight.Col (K.H n i) (K.t n i) (K.Qs - μa - μb) (K.blueC n a μa (K.Qs - μa - μb))
      (K.redC n b μa (K.Qs - μa - μb)) := by
  have hdi : ∀ {η : ℤ}, η ∈ K.H n i → η ∈ K.dfc i := fun h => (K.mem_H.1 h).1
  refine ⟨zero_mem_H hn i, fun w hw => H_nonneg hw, t_mem hn i, fun w hw => le_t hw, ht1,
    mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hk⟩, by simpa using ha⟩,
    mem_filter.2 ⟨mem_Icc.2 ⟨hk, le_rfl⟩, by rw [show K.Qs - μa - (K.Qs - μa - μb) = μb by ring]; exact hb⟩,
    fun j hj => mem_Icc.1 (mem_filter.1 hj).1, fun j hj => mem_Icc.1 (mem_filter.1 hj).1, ?_, ?_⟩
  · intro j hjb hjr
    have h1 := (K.mem_V'.1 (mem_filter.1 hjb).2).1
    have h2 := (K.mem_V'.1 (mem_filter.1 hjr).2).1
    exact K.forbid hia hab hib h1 h2 (hdi (zero_mem_H hn i)) (by ring)
  · intro j hjb j' hjr hjj' hH
    have h1 := (K.mem_V'.1 (mem_filter.1 hjb).2).1
    have h2 := (K.mem_V'.1 (mem_filter.1 hjr).2).1
    exact K.forbid hia hab hib h1 h2 (hdi hH) (by ring)

/-- A blank `j` gives the element `μ_a + j` of (w8b-dX). -/
theorem blank_D (ha : μa ∈ K.V n a) (hb : μb ∈ K.V n b) {j : ℤ}
    (hj : j ∈ Tight.blanks (K.Qs - μa - μb) (K.blueC n a μa (K.Qs - μa - μb))
      (K.redC n b μa (K.Qs - μa - μb))) : μa + j ∈ K.Dset n a b := by
  obtain ⟨hj, hnb, hnr⟩ := mem_filter.1 hj
  obtain ⟨h1, h2⟩ := mem_Ioo.1 hj
  have a1 := (K.mem_V'.1 ha).2; have b1 := (K.mem_V'.1 hb).2
  refine mem_filter.2 ⟨by simp only [J, mem_Icc]; omega, fun h => hnb ?_, fun h => hnr ?_⟩
  · exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, h⟩
  · exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, by rwa [show K.Qs - μa - j = K.Qs - (μa + j) by ring]⟩

theorem blank_le (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) (ha : μa ∈ K.V n a) (hb : μb ∈ K.V n b) :
    ((Tight.blanks (K.Qs - μa - μb) (K.blueC n a μa (K.Qs - μa - μb))
      (K.redC n b μa (K.Qs - μa - μb))).card : ℤ) ≤ K.d n i := by
  rw [← K.card_D n hia hab hib]
  exact_mod_cast card_le_card_of_injOn (fun j => μa + j) (fun j hj => K.blank_D ha hb hj)
    (fun x _ y _ h => by simpa using h)

/-- With exactly `d_i` blanks, every element of (w8b-dX) comes from a blank. -/
theorem exact (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) (ha : μa ∈ K.V n a) (hb : μb ∈ K.V n b)
    (he : ((Tight.blanks (K.Qs - μa - μb) (K.blueC n a μa (K.Qs - μa - μb))
      (K.redC n b μa (K.Qs - μa - μb))).card : ℤ) = K.d n i) {w : ℤ} (hw : w ∈ K.Dset n a b) :
    0 < w - μa ∧ w - μa < K.Qs - μa - μb := by
  set Bl := Tight.blanks (K.Qs - μa - μb) (K.blueC n a μa (K.Qs - μa - μb))
      (K.redC n b μa (K.Qs - μa - μb))
  have hsub : Bl.image (fun j => μa + j) ⊆ K.Dset n a b := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := mem_image.1 hx; exact K.blank_D ha hb hj
  have hc : (K.Dset n a b).card ≤ (Bl.image (fun j => μa + j)).card := by
    rw [card_image_of_injective _ (add_right_injective μa)]
    have := K.card_D n hia hab hib; omega
  rw [← eq_of_subset_of_card_le hsub hc] at hw
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
  have := mem_Ioo.1 (mem_filter.1 hj).1
  constructor <;> omega

/-- **Step 2 (i)**, start side: `V_a` contains every element of `J` above `Q − μ_b`. -/
theorem above_a (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) (ha : μa ∈ K.V n a) (hb : μb ∈ K.V n b)
    (hbmin : ∀ w ∈ K.V n b, μb ≤ w)
    (he : ((Tight.blanks (K.Qs - μa - μb) (K.blueC n a μa (K.Qs - μa - μb))
      (K.redC n b μa (K.Qs - μa - μb))).card : ℤ) = K.d n i) {w : ℤ} (hw : w ∈ K.J n)
    (hgt : K.Qs - μb < w) : w ∈ K.V n a := by
  by_contra hc
  have hD : w ∈ K.Dset n a b := mem_filter.2 ⟨hw, hc, fun h => by have := hbmin _ h; omega⟩
  have := K.exact hia hab hib ha hb he hD
  omega

/-- **Step 2 (i)**, other side: `V_b` contains every element of `J` above `Q − μ_a`. -/
theorem above_b (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) (ha : μa ∈ K.V n a) (hb : μb ∈ K.V n b)
    (hamin : ∀ w ∈ K.V n a, μa ≤ w)
    (he : ((Tight.blanks (K.Qs - μa - μb) (K.blueC n a μa (K.Qs - μa - μb))
      (K.redC n b μa (K.Qs - μa - μb))).card : ℤ) = K.d n i) {w : ℤ} (hw : w ∈ K.J n)
    (hgt : K.Qs - μa < w) : w ∈ K.V n b := by
  by_contra hc
  have hw' : K.Qs - w ∈ K.J n := by simp only [J, mem_Icc] at hw ⊢; omega
  have hD : K.Qs - w ∈ K.Dset n a b :=
    mem_filter.2 ⟨hw', fun h => by have := hamin _ h; omega, by rwa [sub_sub_cancel]⟩
  have := K.exact hia hab hib ha hb he hD
  omega

/-- `Q − μ_b ∉ V_a`. -/
theorem top_not (hia : i ≠ a) (hab : a ≠ b) (hib : i ≠ b) (hn : 0 ≤ n) (hb : μb ∈ K.V n b) :
    K.Qs - μb ∉ K.V n a := fun h =>
  K.forbid hia hab hib (K.mem_V'.1 h).1 (K.mem_V'.1 hb).1 ((K.mem_H.1 (zero_mem_H hn i)).1) (by ring)

end BridgePlan.HalfB.Config
