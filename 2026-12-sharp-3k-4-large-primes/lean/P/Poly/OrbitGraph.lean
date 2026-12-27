import P.Poly.CyclicDecomp
import P.Poly.UnitaryGraph

/-!
# M12 Step 1: the graph of the lines `ℂ U^j p` is connected

w3-mono.tex, proof of Theorem `thm:w3-onelist`, Step 1. `U = diag(u)` with `|u_i| = 1` distinct,
`p` with all `p_i ≠ 0`; `orb j = U^j p` (`j ∈ ℤ`). Join `j`, `k` when `⟨orb j, orb k⟩ ≠ 0`.
The set `T` of indices connected to `0` is a subgroup `rℤ` of `ℤ` (the relation is shift invariant);
`r ≠ 0` since the `orb j` are not pairwise orthogonal (finite dimension); the spans `Σ_k` of the classes
mod `r` are orthogonal, span `ℂ^b` (Vandermonde) and are cycled by `U` and by `V = U R_p`, so both spectra are
invariant under `e^{2πi/r}` (`CyclicDecomp`); aperiodicity gives `r = 1` (`orbit_connected`).
-/

open Matrix Relation
open scoped ComplexOrder

namespace CirclePlan.Poly

variable {b : ℕ} (u : Fin b → ℂ) (p : Fin b → ℂ)

/-- `U^j p` -/
noncomputable def orb (j : ℤ) : Fin b → ℂ := fun i => u i ^ j * p i

/-- non-orthogonality of `U^j p`, `U^k p` -/
def OrbRel (j k : ℤ) : Prop := star (orb u p j) ⬝ᵥ orb u p k ≠ 0

variable {u p}

theorem inner_orb_shift (hu : ∀ i, ‖u i‖ = 1) (j k m : ℤ) :
    star (orb u p (j + m)) ⬝ᵥ orb u p (k + m) = star (orb u p j) ⬝ᵥ orb u p k := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  have hconj : ∀ i, star (u i) * u i = 1 := fun i => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', hu i]; simp
  simp only [dotProduct, orb, Pi.star_apply, star_mul', star_zpow₀]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpow_add₀ (star_ne_zero.mpr (hu0 i)), zpow_add₀ (hu0 i)]
  have : star (u i) ^ m * u i ^ m = 1 := by rw [← mul_zpow, hconj, _root_.one_zpow]
  linear_combination (star (u i) ^ j * star (p i) * u i ^ k * p i) * this

theorem orbRel_symm {j k : ℤ} (h : OrbRel u p j k) : OrbRel u p k j := by
  intro h'
  apply h
  have := congrArg star h'
  rw [star_zero, star_dotProduct, star_star] at this
  exact this

theorem orbRel_shift (hu : ∀ i, ‖u i‖ = 1) {j k : ℤ} (m : ℤ) (h : OrbRel u p j k) :
    OrbRel u p (j + m) (k + m) := by
  unfold OrbRel; rwa [inner_orb_shift hu]

theorem reach_shift (hu : ∀ i, ‖u i‖ = 1) {j k : ℤ} (m : ℤ)
    (h : ReflTransGen (OrbRel u p) j k) : ReflTransGen (OrbRel u p) (j + m) (k + m) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (orbRel_shift hu m hbc)

theorem reach_symm {j k : ℤ} (h : ReflTransGen (OrbRel u p) j k) :
    ReflTransGen (OrbRel u p) k j := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (orbRel_symm hbc) ih

/-- the indices connected to `0` form a subgroup of `ℤ` -/
def reachGroup (hu : ∀ i, ‖u i‖ = 1) : AddSubgroup ℤ where
  carrier := {j | ReflTransGen (OrbRel u p) 0 j}
  zero_mem' := ReflTransGen.refl
  add_mem' {j k} hj hk := by
    have := reach_shift hu k hj
    rw [zero_add] at this
    exact ReflTransGen.trans (hk : ReflTransGen (OrbRel u p) 0 k) this
  neg_mem' {j} hj := by
    have := reach_shift hu (-j) (reach_symm hj)
    rwa [add_neg_cancel, zero_add] at this

theorem mem_reachGroup_iff (hu : ∀ i, ‖u i‖ = 1) {j k : ℤ} :
    k - j ∈ reachGroup (p := p) hu ↔ ReflTransGen (OrbRel u p) j k := by
  constructor
  · intro h
    have := reach_shift hu j (h : ReflTransGen (OrbRel u p) 0 (k - j))
    rwa [zero_add, sub_add_cancel] at this
  · intro h
    have := reach_shift hu (-j) h
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this

theorem orb_ne_zero (hu : ∀ i, ‖u i‖ = 1) (hp0 : ∀ i, p i ≠ 0) (hb : 0 < b) (j : ℤ) :
    orb u p j ≠ 0 := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  intro h
  have := congrFun h ⟨0, hb⟩
  simp only [orb, Pi.zero_apply, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact zpow_ne_zero _ (hu0 _) h1
  · exact hp0 _ h1

/-- pairwise orthogonal nonzero vectors are linearly independent -/
theorem linearIndependent_of_orthogonal {ι : Type*} (v : ι → Fin b → ℂ) (hv0 : ∀ i, v i ≠ 0)
    (horth : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h1 : star (v i) ⬝ᵥ ∑ j ∈ s, g j • v j = g i * (star (v i) ⬝ᵥ v i) := by
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · rw [dotProduct_smul, smul_eq_mul]
    · intro j _ hji
      rw [dotProduct_smul, horth i j (Ne.symm hji), smul_zero]
    · intro h; exact absurd hi h
  rw [hg, dotProduct_zero] at h1
  have h2 : star (v i) ⬝ᵥ v i ≠ 0 := fun h => hv0 i (dotProduct_star_self_eq_zero.mp h)
  exact (mul_eq_zero.mp h1.symm).resolve_right h2

theorem exists_pos_mem_reachGroup (hu : ∀ i, ‖u i‖ = 1) (hp0 : ∀ i, p i ≠ 0) (hb : 0 < b) :
    ∃ r : ℕ, 0 < r ∧ (r : ℤ) ∈ reachGroup (p := p) hu := by
  by_contra hcon
  push Not at hcon
  have hnot : ∀ j k : ℤ, j ≠ k → star (orb u p j) ⬝ᵥ orb u p k = 0 := by
    intro j k hjk
    by_contra hne
    have hr : k - j ∈ reachGroup (p := p) hu :=
      (mem_reachGroup_iff hu).mpr (ReflTransGen.single hne)
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr (Ne.symm hjk)) with h | h
    · have := (reachGroup (p := p) hu).neg_mem hr
      have h2 := hcon (-(k - j)).toNat (by omega)
      rw [Int.toNat_of_nonneg (by omega)] at h2
      exact h2 this
    · have h2 := hcon (k - j).toNat (by omega)
      rw [Int.toNat_of_nonneg (by omega)] at h2
      exact h2 hr
  have hli := linearIndependent_of_orthogonal (fun j : Fin (b + 1) => orb u p (j : ℤ))
    (fun j => orb_ne_zero hu hp0 hb _) (fun i j hij => hnot _ _ (by
      intro h; apply hij; exact Fin.ext (by exact_mod_cast h)))
  have := hli.fintype_card_le_finrank
  simp at this

open scoped Classical in
/-- the period `r`: least positive element of the index subgroup -/
noncomputable def period (hu : ∀ i, ‖u i‖ = 1) (hp0 : ∀ i, p i ≠ 0) (hb : 0 < b) : ℕ :=
  Nat.find (exists_pos_mem_reachGroup hu hp0 hb)

open scoped Classical in
theorem period_pos (hu : ∀ i, ‖u i‖ = 1) (hp0 : ∀ i, p i ≠ 0) (hb : 0 < b) :
    0 < period hu hp0 hb :=
  (Nat.find_spec (exists_pos_mem_reachGroup hu hp0 hb)).1

open scoped Classical in
theorem mem_reachGroup_iff_dvd (hu : ∀ i, ‖u i‖ = 1) (hp0 : ∀ i, p i ≠ 0) (hb : 0 < b) (j : ℤ) :
    j ∈ reachGroup (p := p) hu ↔ (period hu hp0 hb : ℤ) ∣ j := by
  set r := period hu hp0 hb
  have hr : 0 < r := period_pos hu hp0 hb
  have hrT : (r : ℤ) ∈ reachGroup (p := p) hu := (Nat.find_spec (exists_pos_mem_reachGroup hu hp0 hb)).2
  constructor
  · intro hj
    have hmod : j % r ∈ reachGroup (p := p) hu := by
      rw [Int.emod_def]
      exact (reachGroup hu).sub_mem hj (by
        have := (reachGroup (p := p) hu).zsmul_mem hrT (j / r)
        rwa [smul_eq_mul, mul_comm] at this)
    by_contra hnd
    have h1 : j % r ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
    have h2 : 0 ≤ j % r := Int.emod_nonneg _ (by exact_mod_cast hr.ne')
    have h3 : j % r < r := Int.emod_lt_of_pos _ (by exact_mod_cast hr)
    have hlt : (j % r).toNat < r := by omega
    have := Nat.find_min (exists_pos_mem_reachGroup hu hp0 hb) hlt
    apply this
    refine ⟨by omega, ?_⟩
    rwa [Int.toNat_of_nonneg h2]
  · rintro ⟨k, rfl⟩
    have := (reachGroup (p := p) hu).zsmul_mem hrT k
    rwa [smul_eq_mul, mul_comm] at this

/-- vectors `U^j p`, `U^k p` with `j ≢ k (mod r)` are orthogonal -/
theorem inner_orb_eq_zero_of_not_dvd (hu : ∀ i, ‖u i‖ = 1) (hp0 : ∀ i, p i ≠ 0) (hb : 0 < b)
    {j k : ℤ} (h : ¬ (period hu hp0 hb : ℤ) ∣ k - j) : star (orb u p j) ⬝ᵥ orb u p k = 0 := by
  by_contra hne
  exact h ((mem_reachGroup_iff_dvd hu hp0 hb _).mp
    ((mem_reachGroup_iff hu).mpr (ReflTransGen.single hne)))

/-- **Step 1**: under aperiodicity the graph on the indices `j ∈ ℤ` (join `j`, `k` when `U^j p`,
`U^k p` are not orthogonal) is connected. -/
theorem orbit_connected (hb : 0 < b) (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    (hp0 : ∀ i, p i ≠ 0)
    (haper : ∀ r : ℕ, 2 ≤ r →
      ¬ ((∀ z ∈ spectrum ℂ (diagonal u), Complex.exp (2 * Real.pi * Complex.I / r) * z ∈
            spectrum ℂ (diagonal u)) ∧
         (∀ z ∈ spectrum ℂ (diagonal u * reflQuarter p),
            Complex.exp (2 * Real.pi * Complex.I / r) * z ∈
            spectrum ℂ (diagonal u * reflQuarter p)))) :
    ∀ j k : ℤ, ReflTransGen (OrbRel u p) j k := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  set r := period hu hp0 hb
  have hr := period_pos hu hp0 hb
  have : NeZero r := ⟨hr.ne'⟩
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  set S : ZMod r → Submodule ℂ (Fin b → ℂ) := fun c =>
    Submodule.span ℂ {x | ∃ j : ℤ, (j : ZMod r) = c ∧ x = orb u p j}
  have horb_mem : ∀ j : ℤ, orb u p j ∈ S (j : ZMod r) := fun j =>
    Submodule.subset_span ⟨j, rfl, rfl⟩
  have hgen : ∀ j k : ℤ, (j : ZMod r) ≠ (k : ZMod r) → star (orb u p j) ⬝ᵥ orb u p k = 0 :=
    fun j k h => inner_orb_eq_zero_of_not_dvd hu hp0 hb
      (fun hd => h ((ZMod.intCast_eq_intCast_iff_dvd_sub j k r).mpr hd))
  have horth : ∀ c c', c ≠ c' → ∀ x ∈ S c, ∀ y ∈ S c', star x ⬝ᵥ y = 0 := by
    intro c c' hcc' x hx y hy
    have h1 : ∀ j : ℤ, (j : ZMod r) = c → star (orb u p j) ⬝ᵥ y = 0 := by
      intro j hj
      refine Submodule.span_induction (p := fun y _ => star (orb u p j) ⬝ᵥ y = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, hk, rfl⟩; exact hgen j k (by rw [hj, hk]; exact hcc')
      · simp
      · intro y z _ _ hy hz; rw [dotProduct_add, hy, hz, add_zero]
      · intro a y _ hy; rw [dotProduct_smul, hy, smul_zero]
    refine Submodule.span_induction (p := fun x _ => star x ⬝ᵥ y = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, hj, rfl⟩; exact h1 j hj
    · simp
    · intro x z _ _ hx hz; rw [star_add, add_dotProduct, hx, hz, add_zero]
    · intro a x _ hx; rw [star_smul, smul_dotProduct, hx, smul_zero]
  have hspanTop : Submodule.span ℂ (Set.range fun j : Fin b => orb u p (j : ℤ)) = ⊤ := by
    have hli : LinearIndependent ℂ (fun j : Fin b => orb u p (j : ℤ)) := by
      have := linearIndependent_pow_mulVec u hinj p hp0
      convert this using 2 with j
      funext i
      simp [orb, diagonal_pow, mulVec_diagonal]
    exact hli.span_eq_top_of_card_eq_finrank (by simp)
  have hspan : ∀ x : Fin b → ℂ, ∃ f : ZMod r → Fin b → ℂ, (∀ c, f c ∈ S c) ∧ ∑ c, f c = x := by
    intro x
    have hx : x ∈ Submodule.span ℂ (Set.range fun j : Fin b => orb u p (j : ℤ)) :=
      hspanTop ▸ Submodule.mem_top
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
    refine ⟨fun c => ∑ j : Fin b, if ((j : ℤ) : ZMod r) = c then g j • orb u p j else 0, ?_, ?_⟩
    · intro c
      refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs with h
      · exact Submodule.smul_mem _ _ (h ▸ horb_mem j)
      · exact zero_mem _
    · rw [Finset.sum_comm, ← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq]
      simp
  have huniq : ∀ f : ZMod r → Fin b → ℂ, (∀ c, f c ∈ S c) → ∑ c, f c = 0 → ∀ c, f c = 0 := by
    intro f hf hsum c
    have h1 : star (f c) ⬝ᵥ ∑ c', f c' = star (f c) ⬝ᵥ f c := by
      rw [dotProduct_sum, Finset.sum_eq_single c
        (fun c' _ hc' => horth c c' (Ne.symm hc') _ (hf c) _ (hf c')) (by simp)]
    rw [hsum, dotProduct_zero] at h1
    exact dotProduct_star_self_eq_zero.mp h1.symm
  have hU : ∀ c, ∀ x ∈ S c, diagonal u *ᵥ x ∈ S (c + 1) := by
    intro c x hx
    refine Submodule.span_induction (p := fun x _ => diagonal u *ᵥ x ∈ S (c + 1)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, hj, rfl⟩
      have h1 : diagonal u *ᵥ orb u p j = orb u p (j + 1) := by
        funext i
        simp only [orb, mulVec_diagonal, zpow_add_one₀ (hu0 i)]
        ring
      rw [h1]
      have := horb_mem (j + 1)
      push_cast at this
      rwa [hj] at this
    · simp
    · intro x y _ _ hx hy; rw [mulVec_add]; exact add_mem hx hy
    · intro a x _ hx; rw [mulVec_smul]; exact Submodule.smul_mem _ _ hx
  have hp_mem : p ∈ S 0 := by
    have := horb_mem 0
    have e : orb u p 0 = p := by funext i; simp [orb]
    rwa [e, Int.cast_zero] at this
  have hR : ∀ c, ∀ x ∈ S c, reflQuarter p *ᵥ x ∈ S c := by
    intro c x hx
    have hRx : reflQuarter p *ᵥ x = x + ((Complex.I - 1) * (star p ⬝ᵥ x)) • p := by
      rw [reflQuarter, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
      congr 1
      funext i
      simp [mul_comm, mul_left_comm]
    rw [hRx]
    by_cases hc : c = 0
    · subst hc; exact add_mem hx (Submodule.smul_mem _ _ hp_mem)
    · rw [horth 0 c (Ne.symm hc) p hp_mem x hx, mul_zero, zero_smul, add_zero]; exact hx
  have hV : ∀ c, ∀ x ∈ S c, (diagonal u * reflQuarter p) *ᵥ x ∈ S (c + 1) := by
    intro c x hx
    rw [← mulVec_mulVec]
    exact hU c _ (hR c x hx)
  have hζ : Complex.exp (2 * Real.pi * Complex.I / r) ^ r = 1 :=
    (Complex.isPrimitiveRoot_exp r hr.ne').pow_eq_one
  have h1 := fun z (hz : z ∈ spectrum ℂ (diagonal u)) =>
    mul_mem_spectrum_of_cycles (diagonal u) S hspan huniq hU _ hζ hz
  have h2 := fun z (hz : z ∈ spectrum ℂ (diagonal u * reflQuarter p)) =>
    mul_mem_spectrum_of_cycles _ S hspan huniq hV _ hζ hz
  have hr1 : r = 1 := by
    by_contra h
    exact haper r (by omega) ⟨h1, h2⟩
  intro j k
  apply (mem_reachGroup_iff hu).mp
  rw [mem_reachGroup_iff_dvd hu hp0 hb]
  show (r : ℤ) ∣ k - j
  rw [hr1, Nat.cast_one]
  exact one_dvd _

end CirclePlan.Poly
