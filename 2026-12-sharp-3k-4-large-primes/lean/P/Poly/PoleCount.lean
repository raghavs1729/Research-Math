import Mathlib

/-!
# M12 case (F): counting poles

Abstract counting (w3-mono.tex, Step 2, the count `Σ_O (1 − 1/r_O) = 2 − 2/g`): `G` finite acting on `X`, `Z`
a subgroup acting trivially, `P` a finite invariant set of poles (each fixed by some element outside `Z`), and
every element outside `Z` fixing exactly two points of `P`. Then
`2 (|G| − |Z|) = Σ_O (|G| − |O| |Z|)` over the orbits `O ⊆ P` (`pole_identity`). Consequence
(`four_poles`): four distinct poles whose stabilizers have order divisible by `4|Z|` lie in one orbit, of
size `6` (the octahedral case; the source's case analysis `(2,2,r)`, `(2,3,r)` in counting form).
-/

open MulAction

namespace CirclePlan.Poly

variable {G X : Type*} [Group G] [Finite G] [MulAction G X] [DecidableEq X]

open Classical in
/-- the orbit of `x` inside the invariant finite set `P` -/
noncomputable def orbF (G : Type*) [Group G] [MulAction G X] (P : Finset X) (x : X) : Finset X :=
  P.filter fun y => y ∈ orbit G x

omit [Finite G] [DecidableEq X] in
theorem mem_orbF {P : Finset X} {x y : X} : y ∈ orbF G P x ↔ y ∈ P ∧ y ∈ orbit G x := by
  classical
  unfold orbF
  rw [Finset.mem_filter]

omit [Finite G] [DecidableEq X] in
theorem card_stab_mul_card_orbF (P : Finset X) (hP : ∀ g : G, ∀ x ∈ P, g • x ∈ P) {x : X} (hx : x ∈ P) :
    Nat.card (stabilizer G x) * (orbF G P x).card = Nat.card G := by
  have h1 : (orbF G P x).card = Nat.card (orbit G x) := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun y => by
      rw [mem_orbF, and_iff_right_iff_imp]
      rintro ⟨g, rfl⟩; exact hP g x hx
  rw [h1, Nat.card_coe_set_eq, ← index_stabilizer, Subgroup.card_mul_index]

omit [Finite G] in
/-- double counting of `(g, x)`, `g ∉ Z`, `g x = x` -/
theorem pole_identity [Fintype G] (Z : Subgroup G) (hZ : ∀ z ∈ Z, ∀ x : X, z • x = x) (P : Finset X)
    (hfix : ∀ g : G, g ∉ Z → (P.filter fun x => g • x = x).card = 2) :
    (2 : ℤ) * (Nat.card G - Nat.card Z) = ∑ x ∈ P, ((Nat.card (stabilizer G x) : ℤ) - Nat.card Z) := by
  classical
  set NZ := Finset.univ.filter fun g : G => g ∉ Z
  have hNZ : (NZ.card : ℤ) = Nat.card G - Nat.card Z := by
    have h1 : NZ.card + (Finset.univ.filter fun g : G => g ∈ Z).card = Fintype.card G := by
      rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have h2 : (Finset.univ.filter fun g : G => g ∈ Z).card = Nat.card Z := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [Nat.card_eq_fintype_card (α := G), ← h1, h2]; push_cast; ring
  have hstab : ∀ x : X, ((NZ.filter fun g => g • x = x).card : ℤ) =
      Nat.card (stabilizer G x) - Nat.card Z := by
    intro x
    have h1 : (NZ.filter fun g => g • x = x).card + (Finset.univ.filter fun g : G => g ∈ Z).card =
        (Finset.univ.filter fun g : G => g • x = x).card := by
      rw [Finset.filter_filter]
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext g
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨-, h⟩ | h)
          · exact h
          · exact hZ g h x
        · intro h
          by_cases hg : g ∈ Z
          · exact Or.inr hg
          · exact Or.inl ⟨hg, h⟩
      · rw [Finset.disjoint_filter]
        intro g _ h1 h2
        exact h1.1 h2
    have h2 : (Finset.univ.filter fun g : G => g ∈ Z).card = Nat.card Z := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    have h3 : (Finset.univ.filter fun g : G => g • x = x).card = Nat.card (stabilizer G x) := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      rfl
    rw [← h2, ← h3, ← h1]; push_cast; ring
  calc (2 : ℤ) * (Nat.card G - Nat.card Z) = ∑ g ∈ NZ, ((P.filter fun x => g • x = x).card : ℤ) := by
        rw [Finset.sum_congr rfl fun g hg => by
          rw [hfix g (Finset.mem_filter.mp hg).2]]
        simp [hNZ, mul_comm]
    _ = ∑ x ∈ P, ((NZ.filter fun g => g • x = x).card : ℤ) := by
        simp only [Finset.card_filter]
        push_cast
        exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => hstab x

omit [Finite G] [DecidableEq X] in
theorem orbF_eq_iff (P : Finset X) {x y : X} : orbF G P x = orbF G P y ↔
    (∀ z ∈ P, z ∈ orbit G x ↔ z ∈ orbit G y) := by
  constructor
  · intro h z hz
    have := congrArg (z ∈ ·) h
    simp only [mem_orbF, hz, true_and] at this
    exact this.to_iff
  · intro h
    ext z
    simp only [mem_orbF]
    constructor
    · rintro ⟨hz, h'⟩; exact ⟨hz, (h z hz).mp h'⟩
    · rintro ⟨hz, h'⟩; exact ⟨hz, (h z hz).mpr h'⟩

omit [Finite G] [DecidableEq X] in
theorem orbF_eq_of_mem (P : Finset X) {x y : X} (hy : y ∈ orbit G x) : orbF G P y = orbF G P x := by
  rw [orbF_eq_iff]
  intro z _
  rw [orbit_eq_iff.mpr hy]

omit [Finite G] in
/-- grouping a sum over `P` by orbits -/
theorem sum_by_orbits (P : Finset X) (f : X → ℤ) :
    ∑ x ∈ P, f x = ∑ O ∈ P.image (orbF G P), ∑ x ∈ O, f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := orbF G P) (t := P.image (orbF G P))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun O hO => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO
  congr 1
  ext x
  simp only [Finset.mem_filter, mem_orbF]
  constructor
  · rintro ⟨hx, hxy⟩
    refine ⟨hx, ?_⟩
    have := congrArg (x ∈ ·) hxy
    simp only [mem_orbF, hx, true_and, eq_iff_iff] at this
    exact this.mp (mem_orbit_self x)
  · rintro ⟨hx, hxy⟩
    exact ⟨hx, (orbF_eq_of_mem P hxy).symm ▸ rfl⟩

/-- the arithmetic of the three-orbit case -/
theorem octa_arith (o1 o2 o3 r1 r2 r3 g : ℕ) (h1 : o1 * r1 = g) (h2 : o2 * r2 = g) (h3 : o3 * r3 = g)
    (hr2 : 2 ≤ r2) (hr3 : 2 ≤ r3) (hr1 : 4 ∣ r1) (hr1' : 0 < r1) (hsum : o1 + o2 + o3 = g + 2)
    (ho1 : 4 ≤ o1) : o1 = 6 := by
  obtain ⟨k, rfl⟩ := hr1
  have hk : 1 ≤ k := by omega
  have h4 : 4 * o1 ≤ g := by rw [← h1]; nlinarith
  have h2' : 2 * o2 ≤ g := by rw [← h2]; nlinarith
  have h3' : 2 * o3 ≤ g := by rw [← h3]; nlinarith
  have hr2' : r2 < 4 := by
    by_contra h
    have : 4 * o2 ≤ g := by rw [← h2]; nlinarith
    omega
  have hr3' : r3 < 4 := by
    by_contra h
    have : 4 * o3 ≤ g := by rw [← h3]; nlinarith
    omega
  interval_cases r2 <;> interval_cases r3
  · omega
  · -- (2,3)
    have e : 6 * o1 = g + 12 := by omega
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this; omega
    · nlinarith
  · have e : 6 * o1 = g + 12 := by omega
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this; omega
    · nlinarith
  · omega

omit [Finite G] in
/-- **four poles with stabilizer order divisible by `4|Z|` lie in one orbit, of size 6** -/
theorem four_poles [Fintype G] (Z : Subgroup G) (hZ : ∀ z ∈ Z, ∀ x : X, z • x = x) (P : Finset X)
    (hP : ∀ g : G, ∀ x ∈ P, g • x ∈ P)
    (hfix : ∀ g : G, g ∉ Z → (P.filter fun x => g • x = x).card = 2)
    (hpole : ∀ y ∈ P, ∃ g : G, g ∉ Z ∧ g • y = y) (x : Fin 4 → X) (hxP : ∀ i, x i ∈ P)
    (hxinj : Function.Injective x) (h4 : ∀ i, 4 * Nat.card Z ∣ Nat.card (stabilizer G (x i))) :
    (∀ i, x i ∈ orbF G P (x 0)) ∧ (orbF G P (x 0)).card = 6 := by
  classical
  set n := Nat.card G
  set z := Nat.card Z
  have hz : 0 < z := Nat.card_pos
  have hn : 0 < n := Nat.card_pos
  have hZle : ∀ y : X, Z ≤ stabilizer G y := fun y g hg => hZ g hg y
  have hspos : ∀ y : X, 0 < Nat.card (stabilizer G y) := fun y => Nat.card_pos
  have hs2 : ∀ y ∈ P, 2 * z ≤ Nat.card (stabilizer G y) := by
    intro y hy
    obtain ⟨g, hgZ, hgy⟩ := hpole y hy
    obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le (hZle y)
    have hm1 : m ≠ 1 := by
      intro h
      have := Subgroup.eq_of_le_of_card_ge (hZle y) (by rw [hm, h, mul_one])
      exact hgZ (this ▸ hgy)
    have hm0 : m ≠ 0 := by
      intro h; have := hspos y; rw [hm, h, mul_zero] at this; exact lt_irrefl _ this
    rw [hm]
    have : 2 ≤ m := by omega
    nlinarith
  have hso : ∀ y ∈ P, Nat.card (stabilizer G y) * (orbF G P y).card = n :=
    fun y hy => card_stab_mul_card_orbF P hP hy
  set 𝒪 := P.image (orbF G P)
  have hT : ∀ O ∈ 𝒪, ∑ y ∈ O, ((Nat.card (stabilizer G y) : ℤ) - z) = n - O.card * z := by
    intro O hO
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hO
    have hconst : ∀ y ∈ orbF G P y0, Nat.card (stabilizer G y) = Nat.card (stabilizer G y0) := by
      intro y hy
      obtain ⟨hyP, hyo⟩ := mem_orbF.mp hy
      have h1 := hso y hyP
      have h2 := hso y0 hy0
      rw [orbF_eq_of_mem P hyo] at h1
      have ho : 0 < (orbF G P y0).card :=
        Finset.card_pos.mpr ⟨y0, mem_orbF.mpr ⟨hy0, mem_orbit_self y0⟩⟩
      exact Nat.eq_of_mul_eq_mul_right ho (h1.trans h2.symm)
    rw [Finset.sum_congr rfl fun y hy => by rw [hconst y hy], Finset.sum_const, nsmul_eq_mul]
    have := hso y0 hy0
    have e : (n : ℤ) = (Nat.card (stabilizer G y0) : ℤ) * (orbF G P y0).card := by
      rw [← this]; push_cast; ring
    rw [e]; ring
  have hident : ∑ O ∈ 𝒪, ((n : ℤ) - O.card * z) = 2 * (n - z) := by
    rw [pole_identity Z hZ P hfix, sum_by_orbits (G := G) P]
    exact Finset.sum_congr rfl fun O hO => (hT O hO).symm
  have hcardP : (P.card : ℤ) = ∑ O ∈ 𝒪, (O.card : ℤ) := by
    have := sum_by_orbits (G := G) P (fun _ => (1 : ℤ))
    simpa using this
  have hOlow : ∀ O ∈ 𝒪, 2 * (O.card * z) ≤ n := by
    intro O hO
    obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hO
    have h1 := hso y0 hy0
    have h2 := hs2 y0 hy0
    nlinarith
  have hO4 : ∀ i, 4 * ((orbF G P (x i)).card * z) ≤ n := by
    intro i
    have h1 := hso (x i) (hxP i)
    obtain ⟨m, hm⟩ := h4 i
    have hm0 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · have := hspos (x i); rw [hm, h, mul_zero] at this; omega
      · exact h
    rw [hm] at h1
    nlinarith
  have hP4 : 4 ≤ P.card := by
    have hsub : Finset.univ.image x ⊆ P := fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact hxP i
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hxinj, Finset.card_univ, Fintype.card_fin] at this
  have hRlow : ∀ R ⊆ 𝒪, (R.card : ℤ) * n ≤ 2 * ∑ O ∈ R, ((n : ℤ) - O.card * z) := by
    intro R hR
    calc (R.card : ℤ) * n = ∑ O ∈ R, (n : ℤ) := by simp
      _ ≤ ∑ O ∈ R, 2 * ((n : ℤ) - O.card * z) := Finset.sum_le_sum fun O hO => by
          have := hOlow O (hR hO)
          have : (2 : ℤ) * (O.card * z) ≤ n := by exact_mod_cast this
          linarith
      _ = 2 * ∑ O ∈ R, ((n : ℤ) - O.card * z) := by rw [Finset.mul_sum]
  have hO1 : orbF G P (x 0) ∈ 𝒪 := Finset.mem_image_of_mem _ (hxP 0)
  have hzZ : (0 : ℤ) < z := by exact_mod_cast hz
  have hA : ∀ i, x i ∈ orbF G P (x 0) := by
    intro i
    by_contra hi
    have hOi : orbF G P (x i) ∈ 𝒪 := Finset.mem_image_of_mem _ (hxP i)
    have hne : orbF G P (x i) ≠ orbF G P (x 0) := by
      intro h; apply hi; rw [← h]; exact mem_orbF.mpr ⟨hxP i, mem_orbit_self _⟩
    have hOi' : orbF G P (x i) ∈ 𝒪.erase (orbF G P (x 0)) := Finset.mem_erase.mpr ⟨hne, hOi⟩
    set R := (𝒪.erase (orbF G P (x 0))).erase (orbF G P (x i))
    have hRsub : R ⊆ 𝒪 := fun O hO => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hO)
    have hsplit : ∀ f : Finset X → ℤ, ∑ O ∈ 𝒪, f O =
        f (orbF G P (x 0)) + (f (orbF G P (x i)) + ∑ O ∈ R, f O) := by
      intro f; rw [← Finset.add_sum_erase _ _ hO1, ← Finset.add_sum_erase _ _ hOi']
    have h1 := hsplit (fun O => (n : ℤ) - O.card * z)
    rw [hident] at h1
    have hb1 : 4 * (((orbF G P (x 0)).card : ℤ) * z) ≤ n := by exact_mod_cast hO4 0
    have hbi : 4 * (((orbF G P (x i)).card : ℤ) * z) ≤ n := by exact_mod_cast hO4 i
    have hRl := hRlow R hRsub
    have hR0 : R.card = 0 := by
      by_contra h
      have : (1 : ℤ) ≤ R.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      nlinarith
    have hRe : R = ∅ := Finset.card_eq_zero.mp hR0
    rw [hRe, Finset.sum_empty, add_zero] at h1
    have hsum2 : ((orbF G P (x 0)).card : ℤ) + (orbF G P (x i)).card = 2 := by
      have : (((orbF G P (x 0)).card : ℤ) + (orbF G P (x i)).card) * z = 2 * z := by linarith
      exact mul_right_cancel₀ hzZ.ne' this
    have hcard := hsplit (fun O => (O.card : ℤ))
    rw [← hcardP, hRe, Finset.sum_empty, add_zero] at hcard
    have : (4 : ℤ) ≤ P.card := by exact_mod_cast hP4
    linarith
  refine ⟨hA, ?_⟩
  set O1 := orbF G P (x 0)
  have ho1 : 4 ≤ O1.card := by
    have hsub : Finset.univ.image x ⊆ O1 := fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact hA i
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hxinj, Finset.card_univ, Fintype.card_fin] at this
  set R := 𝒪.erase O1
  have hRsub : R ⊆ 𝒪 := Finset.erase_subset _ _
  have h1 : (2 : ℤ) * (n - z) = (n - O1.card * z) + ∑ O ∈ R, ((n : ℤ) - O.card * z) := by
    rw [← hident, ← Finset.add_sum_erase _ _ hO1]
  have hb1 : 4 * ((O1.card : ℤ) * z) ≤ n := by exact_mod_cast hO4 0
  have ho1' : (4 : ℤ) ≤ O1.card := by exact_mod_cast ho1
  have hRl := hRlow R hRsub
  have hRle : R.card ≤ 2 := by
    by_contra h
    have : (3 : ℤ) ≤ R.card := by exact_mod_cast (by omega : 3 ≤ R.card)
    nlinarith
  -- representatives
  have hrep : ∀ O ∈ R, ∃ y ∈ P, orbF G P y = O := fun O hO => Finset.mem_image.mp (hRsub hO)
  interval_cases hc : R.card
  · rw [Finset.card_eq_zero.mp hc, Finset.sum_empty, add_zero] at h1
    nlinarith
  · obtain ⟨O', hO'⟩ := Finset.card_eq_one.mp hc
    rw [hO', Finset.sum_singleton] at h1
    nlinarith
  · obtain ⟨O', O'', hne, hR2⟩ := Finset.card_eq_two.mp hc
    rw [hR2, Finset.sum_pair hne] at h1
    have hO'R : O' ∈ R := by rw [hR2]; simp
    have hO''R : O'' ∈ R := by rw [hR2]; simp
    obtain ⟨y', hy', rfl⟩ := hrep O' hO'R
    obtain ⟨y'', hy'', rfl⟩ := hrep O'' hO''R
    obtain ⟨r', hr'⟩ := Subgroup.card_dvd_of_le (hZle y')
    obtain ⟨r'', hr''⟩ := Subgroup.card_dvd_of_le (hZle y'')
    obtain ⟨m, hm⟩ := h4 0
    have e1 := hso (x 0) (hxP 0)
    have e2 := hso y' hy'
    have e3 := hso y'' hy''
    rw [hm] at e1
    rw [hr'] at e2
    rw [hr''] at e3
    have hr'2 : 2 ≤ r' := by
      have := hs2 y' hy'; rw [hr'] at this; exact le_of_mul_le_mul_left (by linarith) hz
    have hr''2 : 2 ≤ r'' := by
      have := hs2 y'' hy''; rw [hr''] at this; exact le_of_mul_le_mul_left (by linarith) hz
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · have := hspos (x 0); rw [hm, h, mul_zero] at this; omega
      · exact h
    set g := 4 * m * O1.card
    have hg1 : O1.card * (4 * m) = g := by ring
    have hgn : n = g * z := by rw [← e1]; ring
    have hg2 : (orbF G P y').card * r' = g := by
      apply Nat.eq_of_mul_eq_mul_right hz
      rw [← hgn, ← e2]; ring
    have hg3 : (orbF G P y'').card * r'' = g := by
      apply Nat.eq_of_mul_eq_mul_right hz
      rw [← hgn, ← e3]; ring
    have hsum : O1.card + (orbF G P y').card + (orbF G P y'').card = g + 2 := by
      have hz' : ((O1.card : ℤ) + (orbF G P y').card + (orbF G P y'').card) * z = (g + 2) * z := by
        have : (n : ℤ) = g * z := by exact_mod_cast hgn
        linarith
      have := mul_right_cancel₀ hzZ.ne' hz'
      exact_mod_cast this
    exact octa_arith _ _ _ _ _ _ g hg1 hg2 hg3 hr'2 hr''2 (dvd_mul_right 4 m) (by omega) hsum ho1

end CirclePlan.Poly
