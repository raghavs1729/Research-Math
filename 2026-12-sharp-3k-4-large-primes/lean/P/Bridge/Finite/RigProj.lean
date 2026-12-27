import P.Bridge.Finite.RigDefs

/-!
# RIGID: the projection step

The first part of the proof of `prop:rigid` (w4.tex l.401–415), used again in `thm:heights`: two
finite sets `P, Q ⊆ ℤ²` with bounded second coordinates, a unit step `(0, 1)` inside one of them
and two points in different columns of one of them, and `|P + Q| ≤ |P| + |Q| + min − 3`, are
translates with equality. Proof: project by `φ(x, y) = N x + y` with `N` large and apply the
integer `3k − 4` theorem (`IntDiamHyp`): the step gives `gcd = 1`, the two columns give a diameter
`≥ N − Bd`, larger than the bound of the theorem.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- The projection `φ_N(x, y) = N x + y`. -/
def projN (N : ℤ) (z : ℤ × ℤ) : ℤ := N * z.1 + z.2

theorem projN_add (N : ℤ) (z z' : ℤ × ℤ) : projN N (z + z') = projN N z + projN N z' := by
  unfold projN; simp only [Prod.fst_add, Prod.snd_add]; ring

theorem eq_zero_of_mul_small {N x y : ℤ} (hN : 0 < N) (h : N * x = y) (h1 : -N < y) (h2 : y < N) :
    x = 0 := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · nlinarith
  · exact hx
  · nlinarith

theorem projN_inj {N : ℤ} {z z' : ℤ × ℤ} (h0 : 0 ≤ z.2) (h1 : z.2 < N) (h0' : 0 ≤ z'.2)
    (h1' : z'.2 < N) (h : projN N z = projN N z') : z = z' := by
  unfold projN at h
  have hN : 0 < N := by omega
  have hx : z.1 - z'.1 = 0 :=
    eq_zero_of_mul_small hN (y := z'.2 - z.2) (by rw [mul_sub]; linarith) (by omega) (by omega)
  have : z.2 = z'.2 := by
    have : N * z.1 = N * z'.1 := by rw [show z.1 = z'.1 by omega]
    linarith
  exact Prod.ext (by omega) this

theorem diam_ge_of_cols {N Bd : ℤ} {S : Finset (ℤ × ℤ)} (hS : ∀ z ∈ S, 0 ≤ z.2 ∧ z.2 < Bd)
    (hN : 0 < N) {z z' : ℤ × ℤ} (hz : z ∈ S) (hz' : z' ∈ S) (hne : z.1 ≠ z'.1)
    (hU : (S.image (projN N)).Nonempty) :
    N - Bd ≤ (S.image (projN N)).max' hU - (S.image (projN N)).min' hU := by
  have hm1 : N * z.1 + z.2 ≤ (S.image (projN N)).max' hU := le_max' _ _ (mem_image_of_mem (projN N) hz)
  have hm2 : (S.image (projN N)).min' hU ≤ N * z'.1 + z'.2 := min'_le _ _ (mem_image_of_mem (projN N) hz')
  have hm3 : N * z'.1 + z'.2 ≤ (S.image (projN N)).max' hU := le_max' _ _ (mem_image_of_mem (projN N) hz')
  have hm4 : (S.image (projN N)).min' hU ≤ N * z.1 + z.2 := min'_le _ _ (mem_image_of_mem (projN N) hz)
  have b1 := hS z hz
  have b2 := hS z' hz'
  rcases lt_or_gt_of_ne hne with h | h
  · have : N ≤ N * (z'.1 - z.1) := by nlinarith
    rw [mul_sub] at this
    linarith
  · have : N ≤ N * (z.1 - z'.1) := by nlinarith
    rw [mul_sub] at this
    linarith

open Classical in
/-- **The projection step.** -/
theorem proj_translate (hI : IntDiamHyp) (P Q : Finset (ℤ × ℤ)) (hPn : P.Nonempty)
    (hQn : Q.Nonempty) (Bd : ℤ) (hP : ∀ z ∈ P, 0 ≤ z.2 ∧ z.2 < Bd)
    (hQ : ∀ z ∈ Q, 0 ≤ z.2 ∧ z.2 < Bd)
    (hstep : (∃ z ∈ P, (z.1, z.2 + 1) ∈ P) ∨ (∃ z ∈ Q, (z.1, z.2 + 1) ∈ Q))
    (hdiff : (∃ z ∈ P, ∃ z' ∈ P, z.1 ≠ z'.1) ∨ (∃ z ∈ Q, ∃ z' ∈ Q, z.1 ≠ z'.1))
    (hs : ((P + Q).card : ℤ) ≤ P.card + Q.card + min (P.card : ℤ) Q.card - 3) :
    (∃ t : ℤ × ℤ, Q = P.image (· + t)) ∧
      ((P + Q).card : ℤ) = P.card + Q.card + min (P.card : ℤ) Q.card - 3 := by
  have hBd : 0 < Bd := by obtain ⟨z, hz⟩ := hPn; have := hP z hz; omega
  set s : ℤ := ((P + Q).card : ℤ) with hsdef
  have hs0 : 0 ≤ s := by positivity
  set N : ℤ := 4 * Bd + s + 1 with hNdef
  have hN : 0 < N := by omega
  -- the projected sets
  have injP : Set.InjOn (projN N) P := fun z hz z' hz' h =>
    projN_inj (hP z hz).1 (by have := hP z hz; omega) (hP z' hz').1
      (by have := hP z' hz'; omega) h
  have injQ : Set.InjOn (projN N) Q := fun z hz z' hz' h =>
    projN_inj (hQ z hz).1 (by have := hQ z hz; omega) (hQ z' hz').1
      (by have := hQ z' hz'; omega) h
  have bPQ : ∀ w ∈ P + Q, 0 ≤ w.2 ∧ w.2 < 2 * Bd := by
    intro w hw
    obtain ⟨z, hz, z', hz', rfl⟩ := mem_add.1 hw
    have := hP z hz; have := hQ z' hz'
    simp only [Prod.snd_add]; constructor <;> omega
  have injPQ : Set.InjOn (projN N) ((P + Q : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro z hz z' hz' h
    rw [mem_coe] at hz hz'
    exact projN_inj (bPQ z hz).1 (by have := bPQ z hz; omega) (bPQ z' hz').1
      (by have := bPQ z' hz'; omega) h
  set U := P.image (projN N) with hUdef
  set V := Q.image (projN N) with hVdef
  have hUc : U.card = P.card := card_image_of_injOn injP
  have hVc : V.card = Q.card := card_image_of_injOn injQ
  have hUV : U + V = (P + Q).image (projN N) := by
    ext w; simp only [hUdef, hVdef, mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, _, ⟨z', hz', rfl⟩, rfl⟩
      exact ⟨z + z', ⟨z, hz, z', hz', rfl⟩, projN_add N z z'⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, z', hz', rfl⟩ := hw
      exact ⟨_, ⟨z, hz, rfl⟩, _, ⟨z', hz', rfl⟩, (projN_add N z z').symm⟩
  have hUVc : (U + V).card = (P + Q).card := by rw [hUV]; exact card_image_of_injOn injPQ
  have hUn : U.Nonempty := hPn.image _
  have hVn : V.Nonempty := hQn.image _
  -- gcd one
  have hgcd : (U - U + (V - V)).gcd id = 1 := by
    have h1 : (1 : ℤ) ∈ U - U + (V - V) := by
      rcases hstep with ⟨z, hz, hz1⟩ | ⟨z, hz, hz1⟩
      · obtain ⟨w, hw⟩ := hQn
        refine mem_add.2 ⟨1, mem_sub.2 ⟨projN N (z.1, z.2 + 1), mem_image_of_mem _ hz1,
          projN N z, mem_image_of_mem _ hz, by unfold projN; ring⟩, 0,
          mem_sub.2 ⟨projN N w, mem_image_of_mem _ hw, projN N w, mem_image_of_mem _ hw,
          by ring⟩, by ring⟩
      · obtain ⟨w, hw⟩ := hPn
        refine mem_add.2 ⟨0, mem_sub.2 ⟨projN N w, mem_image_of_mem _ hw, projN N w,
          mem_image_of_mem _ hw, by ring⟩, 1, mem_sub.2 ⟨projN N (z.1, z.2 + 1),
          mem_image_of_mem _ hz1, projN N z, mem_image_of_mem _ hz, by unfold projN; ring⟩,
          by ring⟩
    have hd : (U - U + (V - V)).gcd id ∣ id (1 : ℤ) := Finset.gcd_dvd h1
    simp only [id] at hd
    have hn := normalize_gcd (s := U - U + (V - V)) (f := (id : ℤ → ℤ))
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hd) with h | h
    · exact h
    · rw [h, Int.normalize_of_nonpos (by norm_num)] at hn; norm_num at hn
  -- the big diameter
  have hbig : N - Bd ≤ U.max' hUn - U.min' hUn ∨ N - Bd ≤ V.max' hVn - V.min' hVn := by
    rcases hdiff with ⟨z, hz, z', hz', hne⟩ | ⟨z, hz, z', hz', hne⟩
    · exact Or.inl (diam_ge_of_cols hP hN hz hz' hne hUn)
    · exact Or.inr (diam_ge_of_cols hQ hN hz hz' hne hVn)
  have hdU0 : 0 ≤ U.max' hUn - U.min' hUn := by have := min'_le_max' U hUn; omega
  have hdV0 : 0 ≤ V.max' hVn - V.min' hVn := by have := min'_le_max' V hVn; omega
  -- the correction
  by_cases hT : ∃ t : ℤ, V = U.image (· + t)
  · -- translates: recover a vector translation, and equality
    obtain ⟨t, ht⟩ := hT
    have hcard : P.card = Q.card := by
      rw [← hUc, ← hVc, ht, card_image_of_injective _ (add_left_injective t)]
    refine ⟨?_, ?_⟩
    · set α := t / N
      set β := t % N
      have htab : t = N * α + β := by have := Int.emod_add_mul_ediv t N; linarith
      have hβ0 : 0 ≤ β := Int.emod_nonneg _ (by omega)
      have hβN : β < N := Int.emod_lt_of_pos _ hN
      set τ : ℤ × ℤ := if β ≤ N - Bd then (α, β) else (α + 1, β - N) with hτ
      have hmap : ∀ z ∈ P, z + τ ∈ Q := by
        intro z hz
        have hv : projN N z + t ∈ V := by rw [ht]; exact mem_image_of_mem _ (mem_image_of_mem _ hz)
        obtain ⟨w, hw, hwe⟩ := mem_image.1 hv
        have bz := hP z hz
        have bw := hQ w hw
        unfold projN at hwe
        rw [htab] at hwe
        by_cases hb : β ≤ N - Bd
        · have hτe : τ = (α, β) := by rw [hτ, if_pos hb]
          have hx : w.1 - (z.1 + α) = 0 :=
            eq_zero_of_mul_small hN (y := z.2 + β - w.2) (by rw [mul_sub]; linarith)
              (by omega) (by omega)
          have : w = z + τ := by
            rw [hτe]
            refine Prod.ext (by simp only [Prod.fst_add]; omega) ?_
            simp only [Prod.snd_add]
            have : N * w.1 = N * (z.1 + α) := by rw [show w.1 = z.1 + α by omega]
            linarith
          rwa [← this]
        · have hτe : τ = (α + 1, β - N) := by rw [hτ, if_neg hb]
          have hx : w.1 - (z.1 + α + 1) = 0 :=
            eq_zero_of_mul_small hN (y := z.2 + β - N - w.2) (by rw [mul_sub]; linarith)
              (by omega) (by omega)
          have : w = z + τ := by
            rw [hτe]
            refine Prod.ext (by simp only [Prod.fst_add]; omega) ?_
            simp only [Prod.snd_add]
            have : N * w.1 = N * (z.1 + α + 1) := by rw [show w.1 = z.1 + α + 1 by omega]
            linarith
          rwa [← this]
      refine ⟨τ, (eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
        exact hmap z hz
      · rw [card_image_of_injective _ (add_left_injective τ)]; omega
    · by_contra hne
      have hlt : s ≤ P.card + Q.card + min (P.card : ℤ) Q.card - 4 := by omega
      rcases le_total (V.max' hVn - V.min' hVn) (U.max' hUn - U.min' hUn) with hle | hle
      · have := hI U V hUn hVn hgcd hle (by
          rw [if_pos ⟨t, ht⟩, hUVc, hUc, hVc]; omega)
        rw [hUVc, hVc] at this
        rcases hbig with h | h <;> omega
      · have hgcd' : (V - V + (U - U)).gcd id = 1 := by rw [add_comm]; exact hgcd
        have hT2 : ∃ t' : ℤ, U = V.image (· + t') := by
          refine ⟨-t, ?_⟩
          rw [ht, image_image]
          conv_lhs => rw [← image_id (s := U)]
          congr 1; funext x; simp
        have := hI V U hVn hUn hgcd' hle (by
          rw [if_pos hT2, add_comm, hUVc, hUc, hVc, min_comm]
          omega)
        rw [add_comm, hUVc, hUc] at this
        rcases hbig with h | h <;> omega
  · exfalso
    rcases le_total (V.max' hVn - V.min' hVn) (U.max' hUn - U.min' hUn) with hle | hle
    · have := hI U V hUn hVn hgcd hle (by rw [if_neg hT, hUVc, hUc, hVc]; omega)
      rw [hUVc, hVc] at this
      rcases hbig with h | h <;> omega
    · have hgcd' : (V - V + (U - U)).gcd id = 1 := by rw [add_comm]; exact hgcd
      have hT' : ¬ ∃ t : ℤ, U = V.image (· + t) := by
        rintro ⟨t, ht⟩
        apply hT
        refine ⟨-t, ?_⟩
        rw [ht, image_image]
        conv_lhs => rw [← image_id (s := V)]
        congr 1; funext x; simp
      have := hI V U hVn hUn hgcd' hle (by
        rw [if_neg hT', add_comm, hUVc, hUc, hVc, min_comm]; omega)
      rw [add_comm, hUVc, hUc] at this
      rcases hbig with h | h <;> omega

end BridgePlan.Finite
