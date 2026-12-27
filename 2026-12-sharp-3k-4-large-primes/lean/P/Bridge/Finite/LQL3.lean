import P.Bridge.Finite.LQL2

/-!
# The quotient lemma: periods and the quotient finish

`period_mult`: every period of a residue set is a multiple of its least period. `quot_two`: if
`V mod K = {0, β'}` and the reduced sum grows by one class, a height exists (two-point case modulo
`K`, pulled back). `shortA`: condition (2) when `V ∖ {β}` stabilizes `U` (WRAP's first shortcut).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- Closure under two steps gives closure under their gcd. -/
theorem closed_two {X : Finset ℤ} {n d e : ℤ} (hn : 0 < n) (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < n)
    (hd : ∀ x ∈ X, (x + d) % n ∈ X) (he : ∀ x ∈ X, (x + e) % n ∈ X) :
    ∀ x ∈ X, (x + (Int.gcd d e : ℤ)) % n ∈ X := by
  have hd' := closed_gcd hn hXb hd
  have he' := closed_gcd hn hXb he
  -- every multiple of `d` and of `e` is a step
  have hmd : ∀ (i : ℤ), ∀ x ∈ X, (x + i * d) % n ∈ X := by
    intro i x hx
    obtain ⟨k, hk⟩ := Int.gcd_dvd_left d n
    have := hd' (i * k) x hx
    rwa [show i * k * (Int.gcd d n : ℤ) = i * ((Int.gcd d n : ℤ) * k) by ring, ← hk] at this
  have hme : ∀ (i : ℤ), ∀ x ∈ X, (x + i * e) % n ∈ X := by
    intro i x hx
    obtain ⟨k, hk⟩ := Int.gcd_dvd_left e n
    have := he' (i * k) x hx
    rwa [show i * k * (Int.gcd e n : ℤ) = i * ((Int.gcd e n : ℤ) * k) by ring, ← hk] at this
  intro x hx
  have hb := Int.gcd_eq_gcd_ab d e
  have h1 := hmd (Int.gcdA d e) x hx
  have h2 := hme (Int.gcdB d e) _ h1
  rwa [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.add_emod,
    show x + Int.gcdA d e * d + Int.gcdB d e * e = x + (d * Int.gcdA d e + e * Int.gcdB d e) by ring,
    ← hb] at h2

/-- Every period is a multiple of the least period. -/
theorem period_mult {X : Finset ℤ} {n K t : ℤ} (hn : 0 < n) (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < n)
    (hK0 : 0 < K) (hKcl : ∀ x ∈ X, (x + K) % n ∈ X)
    (hmin : ∀ g, 0 < g → g < K → ¬ ∀ x ∈ X, (x + g) % n ∈ X)
    (ht : ∀ x ∈ X, (x + t) % n ∈ X) : K ∣ t := by
  have hg := closed_two hn hXb hKcl ht
  have hg0 : 0 < (Int.gcd K t : ℤ) := by
    have : Int.gcd K t ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
    omega
  have hgK : (Int.gcd K t : ℤ) ≤ K := Int.le_of_dvd hK0 (Int.gcd_dvd_left K t)
  have : (Int.gcd K t : ℤ) = K := by
    by_contra hc; exact hmin _ hg0 (by omega) hg
  rw [← this]; exact Int.gcd_dvd_right K t

/-- The finish in the quotient modulo `K`. -/
theorem quot_two {U V : Finset ℤ} {n K β' : ℤ} (hK0 : 0 < K) (hKn : K ∣ n)
    (hV' : resid V K = {0, β'}) (hβ0 : 0 < β') (hβK : β' < K)
    (hcrit : ((resid (U + V) K).card : ℤ) = (resid U K).card + 1) (hU1 : 1 ≤ (resid U K).card) :
    ResHeight n U V := by
  apply res_pull hKn
  have hUb : ∀ x ∈ resid U K, 0 ≤ x ∧ x < K := fun x hx => resid_bd hK0 hx
  by_cases hU2 : 2 ≤ (resid U K).card
  · rw [hV']
    apply ql_two hK0 hUb hU2 hβ0 hβK
    rw [← hV', resid_add]; exact hcrit
  · obtain ⟨c, hc⟩ := card_eq_one.1 (show (resid U K).card = 1 by omega)
    rw [hV']
    refine single_res (x1 := c) (fun x hx => by rw [hc] at hx; exact mem_singleton.1 hx) ?_
      ⟨0, by simp, β', by simp, by omega⟩
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> omega

/-- A set closed under `K ∣ n` is closed under all multiples of `K`. -/
theorem closed_mul {X : Finset ℤ} {n K : ℤ} (hn : 0 < n) (hK0 : 0 < K) (hKn : K ∣ n)
    (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < n) (hcl : ∀ x ∈ X, (x + K) % n ∈ X) :
    ∀ i : ℤ, ∀ x ∈ X, (x + i * K) % n ∈ X := by
  have h := closed_gcd hn hXb hcl
  have hg : (Int.gcd K n : ℤ) = K := by exact_mod_cast Int.gcd_eq_left hK0.le hKn
  rw [hg] at h; exact h

/-- Points of a `K`-closed set in the same class. -/
theorem closed_class {X : Finset ℤ} {n K : ℤ} (hn : 0 < n) (hK0 : 0 < K) (hKn : K ∣ n)
    (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < n) (hcl : ∀ x ∈ X, (x + K) % n ∈ X) {x z : ℤ} (hx : x ∈ X)
    (hz0 : 0 ≤ z) (hz1 : z < n) (hzx : z % K = x % K) : z ∈ X := by
  obtain ⟨q, hq⟩ : K ∣ z - x := Int.ModEq.dvd hzx.symm
  have := closed_mul hn hK0 hKn hXb hcl q x hx
  rwa [show x + q * K = z by rw [mul_comm]; linarith, Int.emod_eq_of_lt hz0 hz1] at this

set_option maxHeartbeats 1600000 in
/-- **Condition (2), first shortcut**: `V ∖ {β}` stabilizes `U`. -/
theorem shortA {U V : Finset ℤ} {n β : ℤ} (hn : 0 < n) (hU : ∀ x ∈ U, 0 ≤ x ∧ x < n)
    (hV : ∀ y ∈ V, 0 ≤ y ∧ y < n) (hU1 : 1 ≤ U.card) (hβ : β ∈ V) (h0V : (0 : ℤ) ∈ V)
    (hβ0 : β ≠ 0) (hV3 : 3 ≤ V.card)
    (hcrit : ((resid (U + V) n).card : ℤ) + 1 = U.card + V.card)
    (hA : ∀ x ∈ U, ∀ t ∈ V, t ≠ β → (x + t) % n ∈ U) : ResHeight n U V := by
  obtain ⟨t0, ht0, ht0ne⟩ : ∃ t0 ∈ V, t0 ≠ β ∧ t0 ≠ 0 := by
    by_contra hno; push Not at hno
    have hsub : V ⊆ {β, 0} := fun y hy => by
      by_cases e : y = β
      · simp [e]
      · simp [hno y hy e]
    have := card_le_card hsub
    have := card_le_two (a := β) (b := (0 : ℤ))
    omega
  have ht0b := hV t0 ht0
  obtain ⟨K, hK0, hKn', hKn, hKcl, hmin⟩ := min_period hn hU
    ⟨t0, by omega, ht0b.2, fun x hx => hA x hx t0 ht0 ht0ne.1⟩
  have hVm : ∀ t ∈ V, t ≠ β → t % K = 0 := fun t ht htb =>
    Int.emod_eq_zero_of_dvd (period_mult hn hU hK0 hKcl hmin (fun x hx => hA x hx t ht htb))
  have hneg : ∀ x ∈ U, (x - K) % n ∈ U := by
    intro x hx
    have := closed_mul hn hK0 hKn hU hKcl (-1) x hx
    rwa [show x + -1 * K = x - K by ring] at this
  set T' := (U.image (fun x => (x + β) % n)) \ U
  have hS : resid (U + V) n = U ∪ T' := by
    ext z; simp only [mem_resid, mem_add, mem_union, mem_sdiff, mem_image, T']
    constructor
    · rintro ⟨t, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      by_cases hyb : y = β
      · by_cases hz : (x + y) % n ∈ U
        · exact Or.inl hz
        · exact Or.inr ⟨⟨x, hx, by rw [hyb]⟩, hz⟩
      · exact Or.inl (hA x hx y hy hyb)
    · rintro (hz | ⟨⟨x, hx, rfl⟩, -⟩)
      · exact ⟨z + 0, ⟨z, hz, 0, h0V, rfl⟩, by rw [add_zero, Int.emod_eq_of_lt (hU z hz).1 (hU z hz).2]⟩
      · exact ⟨x + β, ⟨x, hx, β, hβ, rfl⟩, rfl⟩
  have hdisjUT : Disjoint U T' := disjoint_sdiff
  have hT'c : (T'.card : ℤ) = V.card - 1 := by
    have := card_union_of_disjoint hdisjUT
    rw [← hS] at this; push_cast [this] at hcrit; omega
  have hT'b : ∀ z ∈ T', 0 ≤ z ∧ z < n := fun z hz => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_sdiff.1 hz).1
    exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  have hT'cl : ∀ z ∈ T', (z + K) % n ∈ T' := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz1
    refine mem_sdiff.2 ⟨mem_image.2 ⟨(x + K) % n, hKcl x hx, ?_⟩, fun h' => hz2 ?_⟩
    · have e1 : (x + K) % n + β ≡ x + K + β [ZMOD n] := (Int.mod_modEq _ n).add_right β
      have e2 : (x + β) % n + K ≡ x + β + K [ZMOD n] := (Int.mod_modEq _ n).add_right K
      rw [show x + K + β = x + β + K by ring] at e1
      exact e1.trans e2.symm
    · have := hneg _ h'
      have e1 : ((x + β) % n + K) % n - K ≡ (x + β) % n + K - K [ZMOD n] :=
        (Int.mod_modEq _ n).sub_right K
      rw [show (x + β) % n + K - K = (x + β) % n by ring] at e1
      rw [show (((x + β) % n + K) % n - K) % n = (x + β) % n % n from e1,
        Int.emod_emod_of_dvd _ (dvd_refl n)] at this
      exact this
  -- `|T'| = (n/K) · c`
  have hcc := card_closed hK0 hKn hn hT'b (closed_mul hn hK0 hKn hT'b hT'cl)
  set c := (T'.filter (· < K)).card
  have hpos : 0 < n / K := Int.ediv_pos_of_pos_of_dvd hn hK0.le hKn
  have hV0 : ((V.erase β).card : ℤ) ≤ n / K := by
    have hsub : V.erase β ⊆ (range (n / K).toNat).image (fun j : ℕ => (j : ℤ) * K) := by
      intro y hy
      obtain ⟨hyb, hyV⟩ := mem_erase.1 hy
      have hyK := hVm y hyV hyb
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hyK
      have hyb' := hV y hyV
      have hq0 : 0 ≤ q := by nlinarith
      have hqn : q < n / K := by
        have : K * q < K * (n / K) := by rw [Int.mul_ediv_cancel' hKn]; omega
        exact lt_of_mul_lt_mul_left this hK0.le
      exact mem_image.2 ⟨q.toNat, mem_range.2 (by omega), by rw [Int.toNat_of_nonneg hq0, hq]; ring⟩
    have := (card_le_card hsub).trans card_image_le
    rw [card_range] at this
    have h' : ((n / K).toNat : ℤ) = n / K := Int.toNat_of_nonneg hpos.le
    exact_mod_cast (show ((V.erase β).card : ℤ) ≤ ((n / K).toNat : ℤ) by exact_mod_cast this).trans h'.le
  rw [card_erase_of_mem hβ] at hV0
  have hc1 : (c : ℤ) = 1 := by
    have : 1 ≤ (c : ℤ) := by
      by_contra hc0
      have : c = 0 := by omega
      rw [this, Nat.cast_zero, mul_zero] at hcc
      push_cast [Nat.cast_sub (show 1 ≤ V.card by omega)] at hV0
      omega
    push_cast [Nat.cast_sub (show 1 ≤ V.card by omega)] at hV0
    nlinarith
  -- `resid V K = {0, β mod K}`
  have hβK : β % K ≠ 0 := by
    intro hb
    obtain ⟨z, hz⟩ : T'.Nonempty := card_pos.1 (by omega)
    obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz1
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hb
    apply hz2
    have := closed_mul hn hK0 hKn hU hKcl q x hx
    rwa [show q * K = β by rw [hq]; ring] at this
  have hV' : resid V K = {0, β % K} := by
    ext y; simp only [mem_resid, mem_insert, mem_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases htb : t = β
      · right; rw [htb]
      · left; exact hVm t ht htb
    · rintro (rfl | rfl)
      · exact ⟨0, h0V, by simp⟩
      · exact ⟨β, hβ, rfl⟩
  -- the reduced sum grows by one class
  have hresT : resid T' K = T'.filter (· < K) := by
    ext z; simp only [mem_resid, mem_filter]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwb := hT'b w hw
      refine ⟨closed_class hn hK0 hKn hT'b hT'cl hw (Int.emod_nonneg _ hK0.ne') (by
        have := Int.emod_lt_of_pos w hK0; omega) (Int.emod_emod_of_dvd w (dvd_refl K)),
        Int.emod_lt_of_pos _ hK0⟩
    · rintro ⟨hz, hzK⟩
      exact ⟨z, hz, Int.emod_eq_of_lt (hT'b z hz).1 hzK⟩
  have hdisj : Disjoint (resid U K) (resid T' K) := by
    rw [disjoint_left]; intro c' hc1' hc2'
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hc1'
    obtain ⟨z, hz, ez⟩ := mem_resid.1 hc2'
    exact (mem_sdiff.1 hz).2 (closed_class hn hK0 hKn hU hKcl hx (hT'b z hz).1 (hT'b z hz).2 ez)
  have hcrit' : ((resid (U + V) K).card : ℤ) = (resid U K).card + 1 := by
    rw [← resid_resid (U + V) hKn, hS]
    have : resid (U ∪ T') K = resid U K ∪ resid T' K := by
      unfold resid; rw [image_union]
    rw [this, card_union_of_disjoint hdisj, hresT]
    push_cast; omega
  exact quot_two hK0 hKn hV' (lt_of_le_of_ne (Int.emod_nonneg _ hK0.ne') (Ne.symm hβK))
    (Int.emod_lt_of_pos _ hK0) hcrit' (card_pos.2 (by
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < U.card by omega)
      exact ⟨x % K, mem_resid.2 ⟨x, hx, rfl⟩⟩))

end BridgePlan.Finite
