import P.Bridge.Finite.Th4

/-!
# THRESHOLD: equal diameters (`d = 1`), Steps 3–4 of `thm:minimum`

In the second outcome of `SE.eq_count` (`A = B`, `a = r + e + 3`, `m = 2a − 2`, `p = 2m − k` with
`k = e − 1`): `e` is even (`p` odd), the windows give `1, m − 1 ∈ A`, and `A' = A ∖ {m}`, `B` form
the general missing-class data `MG` with `|A'| = a − 1 = (r + e) + 2` (the extra point `2m` of `T`
is the only one lost). The missing class satisfies `e ≤ q ≤ m − k − 1`. All inner gives covers of
`X` and `Z` of total length `p + 2`, against `cover_false`; all outer has `1 < q < m − 1` in `Q`,
a critical pair; mixed choices are excluded as before (`SE.eq_false`).
Hence (`SE.eq_main`): `A = B` and `a = r + e + 2`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

open LowDensity

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

theorem resid_mono' {S T : Finset ℤ} {n : ℤ} (h : S ⊆ T) : resid S n ⊆ resid T n := by
  intro s hs
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
  exact mem_resid.2 ⟨x, h hx, rfl⟩

namespace SE

variable {X Y Z : Finset (ZMod p)} {A B : Finset ℤ} {m e : ℤ}

set_option maxHeartbeats 3200000 in
/-- **`thm:minimum` with `d = 1`**: only identical lifts of size `r + e + 2` survive. -/
theorem eq_main (hK : KneserRes) (hKem : KempermanHyp) (hL2 : LossGeTwoHyp p)
    (h : SE X Y Z A B m m e) (hab : X.card ≤ Y.card) (he2 : 2 ≤ e) (hr10 : 10 ≤ trioR X Y Z)
    (hR : trioR X Y Z + e + 2 ≤ X.card) (hRig : Rigid A B) :
    A = B ∧ (X.card : ℤ) = trioR X Y Z + e + 2 := by
  rcases h.eq_count hK hKem hab he2 hR hRig with h1 | ⟨hAB, ha3, hYc, hZc, hm2, hpm, hD, hβ, hTc⟩
  · exact h1
  exfalso
  have hpo := h.p_odd
  have hcA := h.cA; have hcB := h.cB
  set r := trioR X Y Z with hr
  set a : ℤ := (X.card : ℤ) with ha
  have hm : 0 < m := by omega
  set k := e - 1 with hk
  have hk1 : 1 ≤ k := by omega
  have heq : e = m + m - p + 1 := by omega
  have h2p : m + m < 2 * p := by omega
  have hwin : ∀ u, (p : ℤ) ≤ u → u ≤ m + m → u ∈ A + B ∧ u - p ∈ A + B := fun u h1 h2 =>
    h.windows heq h2p h1 h2
  subst hAB
  -- `1, m − 1 ∈ A`
  have h1A : (1 : ℤ) ∈ A := by
    have := (hwin (p + 1) (by omega) (by omega)).2
    rw [show (p : ℤ) + 1 - p = 1 by ring] at this
    obtain ⟨x, hx, y, hy, exy⟩ := mem_add.1 this
    have := h.bA x hx; have := h.bA y hy
    rcases (show x = 1 ∨ y = 1 by omega) with e | e
    · rwa [e] at hx
    · rwa [e] at hy
  have hm1A : m - 1 ∈ A := by
    have := (hwin (2 * m - 1) (by omega) (by omega)).1
    obtain ⟨x, hx, y, hy, exy⟩ := mem_add.1 this
    have := h.bA x hx; have := h.bA y hy
    rcases (show x = m - 1 ∨ y = m - 1 by omega) with e | e
    · rwa [e] at hx
    · rwa [e] at hy
  -- the data `MG` for `A' = A ∖ m`
  set A' := A.erase m with hA'
  have hmA : m ∈ A := h.hlA
  have hA'b : InIcc A' (m - 1) := by
    intro x hx
    obtain ⟨hxm, hx⟩ := mem_erase.1 hx
    have := h.bA x hx; constructor <;> omega
  have h0A' : (0 : ℤ) ∈ A' := mem_erase.2 ⟨by omega, h.h0A⟩
  have hm1A' : m - 1 ∈ A' := mem_erase.2 ⟨by omega, hm1A⟩
  have hinsA : insert m A' = A := insert_erase hmA
  have hA'c : (A'.card : ℤ) = a - 1 := by
    rw [hA', card_erase_of_mem hmA]
    have : 1 ≤ A.card := card_pos.2 ⟨0, h.h0A⟩
    push_cast [Nat.cast_sub this]; rw [hcA]
  -- `A + A = (A' + A) ∪ {2m}`
  have hTsplit : ∀ t ∈ A + A, t ∈ A' + A ∨ t = m + m := by
    intro t ht
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 ht
    by_cases hxm : x = m
    · by_cases hym : y = m
      · right; rw [hxm, hym]
      · left; rw [hxm, add_comm m y]; exact add_mem_add (mem_erase.2 ⟨hym, hy⟩) hmA
    · left; exact add_mem_add (mem_erase.2 ⟨hxm, hx⟩) hy
  have h2m : m + m ∉ A' + A := by
    intro hmem
    obtain ⟨x, hx, y, hy, exy⟩ := mem_add.1 hmem
    have := hA'b x hx; have := h.bA y hy
    omega
  have hsubT : A' + A ⊆ (A + A).erase (m + m) := by
    intro t ht
    exact mem_erase.2 ⟨fun e => h2m (e ▸ ht), add_subset_add_right (erase_subset _ _) ht⟩
  have hTA'c : ((A' + A).card : ℤ) ≤ 3 * a - 4 := by
    have := card_le_card hsubT
    rw [card_erase_of_mem (add_mem_add hmA hmA)] at this
    have : 1 ≤ (A + A).card := card_pos.2 ⟨0 + 0, add_mem_add h.h0A h.h0A⟩
    omega
  have hres : resid (A' + A) m = resid (A + A) m := by
    apply Subset.antisymm
    · exact resid_mono' (add_subset_add_right (erase_subset _ _))
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
      rcases hTsplit t ht with ht' | rfl
      · exact mem_resid.2 ⟨t, ht', rfl⟩
      · exact mem_resid.2 ⟨0 + m, add_mem_add h0A' hmA, by simp⟩
  have hresA : resid A' m = resid A m := by
    apply Subset.antisymm
    · exact resid_mono' (erase_subset _ _)
    · intro s hs
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hs
      by_cases hxm : x = m
      · exact mem_resid.2 ⟨0, h0A', by rw [hxm]; simp⟩
      · exact mem_resid.2 ⟨x, mem_erase.2 ⟨hxm, hx⟩, rfl⟩
  have hgcd' : (A' ∪ A).gcd id = 1 := by
    have : A' ∪ A = A ∪ A := by
      rw [union_self]; exact union_eq_right.2 (erase_subset _ _)
    rw [this]; exact h.hgcd
  have wd : WD m (m - 1) (a - 1) Y.card (r + e) A' A := by
    refine ⟨by omega, by omega, hA'b, h.bA, h0A', hm1A', h.h0A, hmA, hA'c, ?_, by omega, ?_,
      ?_, by omega, ?_, gen_of_gcd hgcd', fun k hk hH => ?_⟩
    · rw [h.cB]
    · have := hYc; omega
    · have := hYc; omega
    · have := hYc; omega
    · have := hasHeightMod_insert h0A' hk hH
      rw [hinsA] at this
      exact lemmaNoHeight m A A k hm h.h0A h.hlA hk hRig this
  have hβ' : betaR (A' + A) m (resid A' m) = 0 := by
    have h1 : betaR (A' + A) m (resid A' m) ≤ betaR (A + A) m (resid A' m) :=
      betaR_le_of_sub (resid A' m) (add_subset_add_right (erase_subset _ _)) hres
    have h2 := betaR_nonneg' (A' + A) m (resid A' m)
    have h3 : betaR (A + A) m (resid A' m) = 0 := by rw [hresA]; exact hβ
    omega
  have mg : MG X Y Z A' A m (a - 1) (r + e) :=
    ⟨wd, h.ext, fun x hx => by
        rw [← h.hA.1]; exact mem_image_of_mem _ (erase_subset _ _ hx), h.hB, by omega,
      by omega, by rw [hres]; exact hD, by omega, hβ', fun t ht0 ht1 htT => by
        refine h.hole_not heq h2p ht0 (by omega) (fun hT => ?_)
        rcases hTsplit t hT with h1 | h1
        · exact htT h1
        · omega⟩
  obtain ⟨q, hq0, hqm, hqD, hDall⟩ := wd.missing (by rw [hres]; exact hD)
  have hqe : e ≤ q := by
    by_contra hc
    apply hqD
    have := (hwin (q + p) (by omega) (by omega)).2
    rw [show q + p - p = q by ring] at this
    rw [hres]; exact mem_resid.2 ⟨q, this, Int.emod_eq_of_lt hq0 hqm⟩
  have hqk : q + k + 1 ≤ m := by
    by_contra hc
    apply hqD
    have := (hwin (q + m) (by omega) (by omega)).1
    rw [hres]
    exact mem_resid.2 ⟨q + m, this, by rw [Int.add_emod_right, Int.emod_eq_of_lt hq0 hqm]⟩
  have hpk : (p : ℤ) = 2 * m - k := by omega
  by_cases hall_in : ∀ y ∈ resid A m, 1 ≤ y → q - y + m ∈ A' + A
  · obtain ⟨s, n', hn', hZsub⟩ := mg.inner_cover hpk (by omega) (by omega) hq0 hqm hqD hDall hall_in
    refine cover_false hL2 h.ext hr10 (by omega) (by omega) h.hA h.bA (by omega) (n := m - k)
      (by omega) s (fun z hz => ?_) (by omega)
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (hZsub hz)
    rw [mem_range] at hi
    refine ⟨i, by positivity, by omega, by push_cast; ring⟩
  by_cases hall_out : ∀ y ∈ resid A m, 1 ≤ y → q - y + m ∉ A' + A
  · exact mg.outer_split_false hK hKem hq0 hqm hqD hDall hall_out (y1 := 1) (y2 := m - 1)
      (mem_resid.2 ⟨1, h1A, Int.emod_eq_of_lt (by omega) (by omega)⟩) le_rfl (by omega)
      (mem_resid.2 ⟨m - 1, hm1A, Int.emod_eq_of_lt (by omega) (by omega)⟩) (by omega)
  push Not at hall_in hall_out
  obtain ⟨y1, hy1, h1, hy1o⟩ := hall_in
  obtain ⟨y2, hy2, h2, hy2i⟩ := hall_out
  exact mg.mixed_false hK hKem (quotLemma_proof hK) hq0 hqm hqD hDall ⟨y1, hy1, h1, hy1o⟩
    ⟨y2, hy2, h2, hy2i⟩

end SE

end BridgePlan.Finite
