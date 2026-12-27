import P.Poly.PoleCount

/-!
# M12 case (F): abstract lemmas for the pole count

* `poles_finset`: with finitely many group elements, each non-trivial one fixing exactly two points, the poles
  form a finite invariant set on which every non-trivial element fixes exactly two points;
* `four_dvd_card_stabilizer`: an element of the stabilizer whose class modulo `Z` has order 4 gives
  `4 |Z| ∣ |Stab|`;
* `four_cycle`: in an orbit of size 6 containing two points `x₁, x₂` that are the only fixed points of
  `r, r², r³`, two further points `y₁, y₂` of the orbit satisfy `y₂ = r^k y₁`.
-/

open MulAction

namespace CirclePlan.Poly

variable {G X : Type*} [Group G] [MulAction G X]

theorem poles_finset [Finite G] [DecidableEq X] (Z : Subgroup G) (hnorm : ∀ g h : G, h * g * h⁻¹ ∈ Z → g ∈ Z)
    (h2 : ∀ g : G, g ∉ Z → ∃ π₁ π₂ : X, π₁ ≠ π₂ ∧ ∀ π : X, g • π = π ↔ π = π₁ ∨ π = π₂) :
    ∃ P : Finset X, (∀ x, x ∈ P ↔ ∃ g : G, g ∉ Z ∧ g • x = x) ∧ (∀ g : G, ∀ x ∈ P, g • x ∈ P) ∧
      (∀ g : G, g ∉ Z → (P.filter fun x => g • x = x).card = 2) := by
  classical
  have hfin : {x : X | ∃ g : G, g ∉ Z ∧ g • x = x}.Finite := by
    have : {x : X | ∃ g : G, g ∉ Z ∧ g • x = x} ⊆ ⋃ g : G, {x | g ∉ Z ∧ g • x = x} := by
      intro x ⟨g, hg, hgx⟩; exact Set.mem_iUnion.mpr ⟨g, hg, hgx⟩
    refine (Set.finite_iUnion fun g => ?_).subset this
    by_cases hg : g ∈ Z
    · exact Set.finite_empty.subset fun x hx => absurd hx.1 (not_not.mpr hg)
    · obtain ⟨π₁, π₂, -, hiff⟩ := h2 g hg
      exact (Set.toFinite {π₁, π₂}).subset fun x hx => by
        rcases (hiff x).mp hx.2 with h | h <;> simp [h]
  refine ⟨hfin.toFinset, fun x => by simp, ?_, ?_⟩
  · intro h x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    obtain ⟨g, hg, hgx⟩ := hx
    refine ⟨h * g * h⁻¹, fun hZ => hg (hnorm g h hZ), ?_⟩
    rw [mul_smul, mul_smul, inv_smul_smul, hgx]
  · intro g hg
    obtain ⟨π₁, π₂, hne, hiff⟩ := h2 g hg
    have : (hfin.toFinset.filter fun x => g • x = x) = {π₁, π₂} := by
      ext x
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact (hiff x).mp h
      · intro h; exact ⟨⟨g, hg, (hiff x).mpr h⟩, (hiff x).mpr h⟩
    rw [this, Finset.card_pair hne]

theorem four_dvd_card_stabilizer [Finite G] (Z : Subgroup G) [hZn : Z.Normal]
    (hZ : ∀ z ∈ Z, ∀ x : X, z • x = x) (x : X) (r : G) (hr : r • x = x) (hr2 : r ^ 2 ∉ Z)
    (hr4 : r ^ 4 ∈ Z) : 4 * Nat.card Z ∣ Nat.card (stabilizer G x) := by
  set S := stabilizer G x
  have hZS : Z ≤ S := fun z hz => hZ z hz x
  set q : S ⧸ Z.subgroupOf S := QuotientGroup.mk (⟨r, hr⟩ : S)
  have hpow : ∀ k : ℕ, q ^ k = 1 ↔ r ^ k ∈ Z := by
    intro k
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    rfl
  have hord : orderOf q = 2 ^ 2 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [pow_one, hpow]; exact hr2
    · rw [show 2 ^ (1 + 1) = 4 by norm_num, hpow]; exact hr4
  have h4 : 4 ∣ Nat.card (S ⧸ Z.subgroupOf S) := by
    have := orderOf_dvd_natCard q
    rwa [hord] at this
  have hcard : Nat.card S = Nat.card (S ⧸ Z.subgroupOf S) * Nat.card (Z.subgroupOf S) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  have hZ' : Nat.card (Z.subgroupOf S) = Nat.card Z :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZS).toEquiv
  rw [hcard, hZ']
  exact mul_dvd_mul_right h4 _

theorem four_cycle [DecidableEq X] (P : Finset X) (hP : ∀ g : G, ∀ x ∈ P, g • x ∈ P) (x1 x2 y1 y2 : X)
    (hO : (orbF G P x1).card = 6) (hx2 : x2 ∈ orbF G P x1) (hy1 : y1 ∈ orbF G P x1)
    (hy2 : y2 ∈ orbF G P x1) (hx12 : x1 ≠ x2) (hy1x : y1 ≠ x1 ∧ y1 ≠ x2) (hy2x : y2 ≠ x1 ∧ y2 ≠ x2)
    (r : G) (hr1 : r • x1 = x1) (hr2 : r • x2 = x2)
    (hfix : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ y, r ^ m • y = y → y = x1 ∨ y = x2) :
    ∃ k : ℕ, k < 4 ∧ r ^ k • y1 = y2 := by
  classical
  set S4 := ((orbF G P x1).erase x1).erase x2
  have hx1O : x1 ∈ orbF G P x1 := mem_orbF.mpr ⟨(mem_orbF.mp hx2).1 |> fun _ => by
    exact (mem_orbF.mp hy1).1 |> fun h => by
      obtain ⟨g, hg⟩ := (mem_orbF.mp hy1).2
      have := hP g⁻¹ _ h
      rw [← hg, inv_smul_smul] at this
      exact this, mem_orbit_self x1⟩
  have hS4 : S4.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx12.symm, hx2⟩),
      Finset.card_erase_of_mem hx1O, hO]
  have hrk1 : ∀ k : ℕ, r ^ k • x1 = x1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hr1, ih]
  have hrk2 : ∀ k : ℕ, r ^ k • x2 = x2 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hr2, ih]
  set f : Fin 4 → X := fun k => r ^ (k : ℕ) • y1
  have hfS : ∀ k, f k ∈ S4 := by
    intro k
    obtain ⟨hy1P, g, hg⟩ := mem_orbF.mp hy1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, mem_orbF.mpr ⟨hP _ _ hy1P, ?_⟩⟩⟩
    · intro h
      apply hy1x.2
      have : y1 = (r ^ (k : ℕ))⁻¹ • x2 := by rw [← h, inv_smul_smul]
      rw [this, inv_smul_eq_iff, hrk2]
    · intro h
      apply hy1x.1
      have : y1 = (r ^ (k : ℕ))⁻¹ • x1 := by rw [← h, inv_smul_smul]
      rw [this, inv_smul_eq_iff, hrk1]
    · have hg' : g • x1 = y1 := hg
      exact ⟨r ^ (k : ℕ) * g, by show (r ^ (k : ℕ) * g) • x1 = r ^ (k : ℕ) • y1; rw [mul_smul, hg']⟩
  have hinj : Function.Injective f := by
    have key : ∀ j k : Fin 4, (j : ℕ) < k → f j ≠ f k := by
      intro j k hjk h
      have h1 : r ^ ((k : ℕ) - j) • y1 = y1 := by
        have : r ^ (k : ℕ) = r ^ (j : ℕ) * r ^ ((k : ℕ) - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjk.le]
        have h' : r ^ (j : ℕ) • y1 = r ^ (j : ℕ) • (r ^ ((k : ℕ) - j) • y1) := by
          rw [← mul_smul, ← this]; exact h
        exact (smul_left_cancel_iff _).mp h' |>.symm
      have hm1 : 1 ≤ (k : ℕ) - j := by omega
      have hm3 : (k : ℕ) - j ≤ 3 := by have := k.2; omega
      rcases hfix _ hm1 hm3 y1 h1 with h2 | h2
      · exact hy1x.1 h2
      · exact hy1x.2 h2
    intro j k h
    by_contra hne
    rcases lt_or_gt_of_ne (fun h' : (j : ℕ) = k => hne (Fin.ext h')) with hlt | hlt
    · exact key j k hlt h
    · exact key k j hlt h.symm
  have himg : Finset.univ.image f = S4 := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy; exact hfS k
    · rw [hS4, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hy2S : y2 ∈ S4 :=
    Finset.mem_erase.mpr ⟨hy2x.2, Finset.mem_erase.mpr ⟨hy2x.1, hy2⟩⟩
  rw [← himg] at hy2S
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hy2S
  exact ⟨k, k.2, hk⟩

end CirclePlan.Poly
