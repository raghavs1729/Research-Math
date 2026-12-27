import P.Bridge.Defs
import P.Bridge.Windows.AmbChar
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# The half character of the constant-density case

All on a closed connected subgroup `G` of `Amb = 𝕋^ℕ` (as in `LimitGroup`), with no assumption that `G`
is a circle.

* `eq_zero_of_two_nsmul`: a continuous map on a connected set containing `0` with values of order two is `0`
  (no order-two characters on a connected group).
* `surjOn_of_connected`: a character nontrivial on connected compact `G` maps `G` onto `𝕋`.
* `factor_through`: a character vanishing on `G ∩ ker π` is `n • π` on `G` (characters of `𝕋`).
* `exists_half`, `half_unique`: given an extension `χ` of the order-two character of an index-two subgroup
  of `H = G ∩ ker π`, there is a unique `ψ` on `G` with `2ψ = π` and `ψ = χ` on `H`.
* `sub_mem_of_add_mem`: recurrence in the compact group `Amb` (a closed set with `F + g ⊆ F` has
  `F - g ⊆ F`), the "zero-displacement inclusion plus recurrence" step.
-/

open Filter Topology Set

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

/-- Elements of order dividing two in the circle are `0` or have norm `1/2`. -/
lemma two_torsion (y : 𝕋) (hy : 2 • y = 0) : y = 0 ∨ ‖y‖ = 1 / 2 := by
  obtain ⟨r, rfl, hr⟩ := exists_rep y
  have hle : |r| ≤ 1 / 2 := by
    rw [hr]; simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := (r : 𝕋)) one_ne_zero
  rw [← AddCircle.coe_nsmul] at hy
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 hy
  have hn' : (n : ℝ) = 2 * r := by simpa [nsmul_eq_mul] using hn
  have hn1 : |(n : ℝ)| ≤ 1 := by rw [hn', abs_mul]; norm_num; linarith
  rw [← Int.cast_abs] at hn1
  have : |n| ≤ 1 := by exact_mod_cast hn1
  rw [abs_le] at this
  rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with h | h | h
  · right; rw [← hr]; subst h; rw [abs_eq (by norm_num)]; right; push_cast at hn'; linarith
  · left; subst h; have : r = 0 := by push_cast at hn'; linarith
    simp [this]
  · right; rw [← hr]; subst h; rw [abs_eq (by norm_num)]; left; push_cast at hn'; linarith

/-- **No order-two characters on a connected set.** -/
lemma eq_zero_of_two_nsmul {S : Set Amb} (hS : IsPreconnected S) (h0 : (0 : Amb) ∈ S)
    (f : Amb → 𝕋) (hf : Continuous f) (hf0 : f 0 = 0) (h2 : ∀ g ∈ S, 2 • f g = 0) :
    ∀ g ∈ S, f g = 0 := by
  have hsub : f '' S ⊆ {y | ‖y‖ < 1 / 4} ∪ {y | 1 / 4 < ‖y‖} := by
    rintro _ ⟨g, hg, rfl⟩
    rcases two_torsion _ (h2 g hg) with h | h
    · left; simp [h]
    · right; simp only [mem_ofPred_eq, h]; norm_num
  have hl := (hS.image f hf.continuousOn).subset_left_of_subset_union
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
    (by rw [Set.disjoint_left]; intro y h1 h2; simp only [mem_ofPred_eq] at h1 h2; linarith) hsub
    ⟨0, ⟨0, h0, hf0⟩, by simp⟩
  intro g hg
  rcases two_torsion _ (h2 g hg) with h | h
  · exact h
  · have := hl ⟨g, hg, rfl⟩
    simp only [mem_ofPred_eq, h] at this
    norm_num at this

/-- **Uniqueness of the half character.** -/
theorem half_unique {G : AddSubgroup Amb} (hG : IsConnected (G : Set Amb))
    (π ψ₁ ψ₂ : ContinuousAddMonoidHom Amb 𝕋)
    (h₁ : ∀ g ∈ G, 2 • ψ₁ g = π g) (h₂ : ∀ g ∈ G, 2 • ψ₂ g = π g) : ∀ g ∈ G, ψ₁ g = ψ₂ g := by
  have := eq_zero_of_two_nsmul hG.isPreconnected G.zero_mem (fun g => ψ₁ g - ψ₂ g)
    (ψ₁.continuous.sub ψ₂.continuous) (by simp) (fun g hg => by
      simp only [smul_sub, h₁ g hg, h₂ g hg, sub_self])
  intro g hg
  exact sub_eq_zero.1 (this g hg)

/-- **Existence of the half character**: if a character `χ` restricts on `H = G ∩ ker π` to a nonzero
character, and `2χ = n • π` on `G`, then `n` is odd and `ψ = χ - ((n-1)/2) • π` has `2ψ = π` on `G` and
`ψ = χ` on `H`. -/
theorem exists_half {G : AddSubgroup Amb} (hG : IsConnected (G : Set Amb))
    (π χ : ContinuousAddMonoidHom Amb 𝕋) (n : ℤ) (hn : ∀ g ∈ G, 2 • χ g = n • π g)
    (hH : ∃ h ∈ G, π h = 0 ∧ χ h ≠ 0) :
    ∃ m : ℤ, n = 2 * m + 1 ∧ ∀ g ∈ G, 2 • (χ g - m • π g) = π g := by
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
  · exfalso
    obtain ⟨h, hhG, hπ, hχ⟩ := hH
    have := eq_zero_of_two_nsmul hG.isPreconnected G.zero_mem (fun g => χ g - m • π g)
      (χ.continuous.sub (continuous_zsmul m |>.comp π.continuous)) (by simp)
      (fun g hg => by
        simp only [smul_sub, hn g hg, hm]
        rw [← natCast_zsmul, smul_smul, sub_eq_zero]; norm_num)
      h hhG
    simp only [hπ, smul_zero, sub_zero] at this
    exact hχ this
  · refine ⟨m, hm, fun g hg => ?_⟩
    rw [smul_sub, hn g hg, hm, ← natCast_zsmul, smul_smul, ← sub_smul]
    norm_num

/-- **A nontrivial character maps a compact connected subgroup onto the circle.** -/
theorem surj_of_connected {G : AddSubgroup Amb} (hGc : IsClosed (G : Set Amb))
    (hG : IsConnected (G : Set Amb)) (π : ContinuousAddMonoidHom Amb 𝕋)
    (hπ : ∃ g ∈ G, π g ≠ 0) : ∀ y : 𝕋, ∃ g ∈ G, π g = y := by
  obtain ⟨g₀, hg₀, hne⟩ := hπ
  set S := π '' (G : Set Amb) with hS
  have hSc : IsClosed S := (hGc.isCompact.image π.continuous).isClosed
  -- the norms on `S` form an interval containing `0` and `‖π g₀‖ > 0`
  have hpos : 0 < ‖π g₀‖ := norm_pos_iff.2 hne
  have hnorm : ∀ ε, 0 < ε → ε ≤ ‖π g₀‖ → ∃ s ∈ S, ‖s‖ = ε := by
    intro ε hε hε'
    have hconn : IsPreconnected ((fun s : 𝕋 => ‖s‖) '' S) :=
      (hG.isPreconnected.image _ π.continuous.continuousOn).image _ continuous_norm.continuousOn
    have h1 : (0 : ℝ) ∈ (fun s : 𝕋 => ‖s‖) '' S := ⟨0, ⟨0, G.zero_mem, map_zero π⟩, norm_zero⟩
    have h2 : ‖π g₀‖ ∈ (fun s : 𝕋 => ‖s‖) '' S := ⟨π g₀, ⟨g₀, hg₀, rfl⟩, rfl⟩
    exact hconn.Icc_subset h1 h2 ⟨hε.le, hε'⟩
  have hdense : ∀ y : 𝕋, y ∈ closure S := by
    intro y
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨s, hsS, hs⟩ := hnorm (min (δ / 2) ‖π g₀‖) (lt_min (by linarith) hpos) (min_le_right _ _)
    obtain ⟨r, rfl, hr⟩ := exists_rep s
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hr0 : r ≠ 0 := by
      intro h; subst h
      have h0 : ‖((0 : ℝ) : 𝕋)‖ = 0 := by simp
      rw [h0] at hs
      exact absurd hs (lt_min (by linarith) hpos).ne
    set m : ℤ := round (x / r)
    refine ⟨m • (r : 𝕋), ?_, ?_⟩
    · obtain ⟨g, hg, hgs⟩ := hsS
      exact ⟨m • g, G.zsmul_mem hg m, by rw [map_zsmul, hgs]⟩
    · have hle : |x / r - m| ≤ 1 / 2 := abs_sub_round _
      have hmr : m • (r : 𝕋) = ((m * r : ℝ) : 𝕋) := by rw [← zsmul_eq_mul]; rfl
      rw [hmr, dist_eq_norm_sub, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      have h1 : |x - m * r - round (x - m * r)| ≤ |x - m * r - ((0 : ℤ) : ℝ)| := round_le _ 0
      have h2 : |x - m * r| = |r| * |x / r - m| := by
        rw [← abs_mul]; congr 1; field_simp
      have h3 : |r| ≤ δ / 2 := by rw [hr, hs]; exact min_le_left _ _
      simp only [Int.cast_zero, sub_zero] at h1
      have : |r| * |x / r - m| ≤ δ / 2 * (1 / 2) :=
        mul_le_mul h3 hle (abs_nonneg _) (by linarith)
      linarith
  intro y
  obtain ⟨g, hg, rfl⟩ := hSc.closure_eq ▸ hdense y
  exact ⟨g, hg, rfl⟩

/-- **Factorization through `π`**: a character vanishing on `G ∩ ker π` is `n • π` on `G`, when `π` maps
the closed subgroup `G` onto the circle. -/
theorem factor_through {G : AddSubgroup Amb} (hGc : IsClosed (G : Set Amb))
    (π χ : ContinuousAddMonoidHom Amb 𝕋) (hsurj : ∀ y : 𝕋, ∃ g ∈ G, π g = y)
    (hker : ∀ g ∈ G, π g = 0 → χ g = 0) : ∃ n : ℤ, ∀ g ∈ G, χ g = n • π g := by
  choose sel hselG hsel using hsurj
  have wd : ∀ g ∈ G, χ g = χ (sel (π g)) := by
    intro g hg
    have h := hker (g - sel (π g)) (G.sub_mem hg (hselG _)) (by rw [map_sub, hsel, sub_self])
    rw [map_sub, sub_eq_zero] at h
    exact h
  let f : 𝕋 →+ 𝕋 :=
    { toFun := fun y => χ (sel y)
      map_zero' := by
        have := wd 0 G.zero_mem
        simp only [map_zero] at this
        exact this.symm
      map_add' := by
        intro y z
        have h := wd (sel y + sel z) (G.add_mem (hselG y) (hselG z))
        rw [map_add π, hsel, hsel] at h
        rw [← h, map_add] }
  have hcont : Continuous f := by
    have : CompactSpace G := isCompact_iff_compactSpace.1 hGc.isCompact
    let pG : G → 𝕋 := fun g => π g
    have hpG : Continuous pG := π.continuous.comp continuous_subtypeVal
    have hq : Topology.IsQuotientMap pG :=
      (hpG.isClosedMap).isQuotientMap hpG (fun y => ⟨⟨sel y, hselG y⟩, hsel y⟩)
    rw [hq.continuous_iff]
    have : (f ∘ pG) = fun g : G => χ g := by
      funext g; exact (wd g g.2).symm
    rw [this]
    exact χ.continuous.comp continuous_subtypeVal
  obtain ⟨n, hn⟩ := circleChar_eq_zsmul f hcont
  refine ⟨n, fun g hg => ?_⟩
  rw [wd g hg]
  exact hn (π g)

/-- **Recurrence** in the compact group `Amb`: a closed set invariant under adding `g` is invariant under
subtracting `g` (the step "a forward inclusion gives invariance under the inverse as well"). -/
theorem sub_mem_of_add_mem {F : Set Amb} (hF : IsClosed F) (g : Amb)
    (h : ∀ x ∈ F, x + g ∈ F) : ∀ x ∈ F, x - g ∈ F := by
  intro x hx
  have hiter : ∀ n : ℕ, x + n • g ∈ F := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact h _ ih
  by_contra hout
  have hc : MapClusterPt (x - g) atTop (fun n : ℕ => x - g + n • g) := by
    have := (mapClusterPt_zero_atTop_nsmul g).continuousAt_comp
      (f := fun y : Amb => x - g + y) (continuous_const.add continuous_id).continuousAt
    simp only [add_zero] at this
    exact this
  have hfreq := hc.frequently (p := fun y => y ∈ Fᶜ) (hF.isOpen_compl.mem_nhds hout)
  have hev : ∀ᶠ n : ℕ in atTop, x - g + n • g ∈ F := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have : x - g + (1 + k) • g = x + k • g := by rw [add_nsmul, one_nsmul]; abel
    rw [this]; exact hiter k
  obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually hev).exists
  exact h1 h2

/-- `χ - m • π` as a continuous character. -/
noncomputable def subZsmul (χ π : ContinuousAddMonoidHom Amb 𝕋) (m : ℤ) : ContinuousAddMonoidHom Amb 𝕋 :=
  { toFun := fun x => χ x - m • π x
    map_zero' := by simp
    map_add' := by intro x y; simp only [map_add, smul_add]; abel
    continuous_toFun := χ.continuous.sub ((continuous_zsmul m).comp π.continuous) }

/-- **The half character (G11 modulo the extension G10).** Let `G ≤ Amb` be closed and connected, `π` a
character nontrivial on `G`, `H = G ∩ ker π`, and `χ` a character of `Amb` whose restriction to `H` is a
nonzero character of order two (the order-two character of an index-two subgroup of `H`, extended to
`Amb`). Then there is a character `ψ` with `2ψ = π` on `G` and `ψ = χ` on `H`. -/
theorem exists_half_character {G : AddSubgroup Amb} (hGc : IsClosed (G : Set Amb))
    (hG : IsConnected (G : Set Amb)) (π χ : ContinuousAddMonoidHom Amb 𝕋)
    (hπ : ∃ g ∈ G, π g ≠ 0) (h2 : ∀ h ∈ G, π h = 0 → 2 • χ h = 0)
    (hne : ∃ h ∈ G, π h = 0 ∧ χ h ≠ 0) :
    ∃ ψ : ContinuousAddMonoidHom Amb 𝕋,
      (∀ g ∈ G, 2 • ψ g = π g) ∧ (∀ h ∈ G, π h = 0 → ψ h = χ h) := by
  have hsurj := surj_of_connected hGc hG π hπ
  -- `2χ` vanishes on `H`, so it is `n • π` on `G`
  let χ2 : ContinuousAddMonoidHom Amb 𝕋 :=
    { toFun := fun x => 2 • χ x
      map_zero' := by simp
      map_add' := by intro x y; simp only [map_add, smul_add]
      continuous_toFun := (continuous_nsmul 2).comp χ.continuous }
  obtain ⟨n, hn⟩ := factor_through hGc π χ2 hsurj (fun h hG hπ => h2 h hG hπ)
  obtain ⟨m, -, hm⟩ := exists_half hG π χ n (fun g hg => hn g hg) hne
  refine ⟨subZsmul χ π m, fun g hg => hm g hg, fun h _ hπh => ?_⟩
  change χ h - m • π h = χ h
  rw [hπh, smul_zero, sub_zero]

/-- **`H = G ∩ ker π` has at most one closed subgroup of index two** ("such a half character is
unique by connectedness"): two characters of `Amb` that restrict to nonzero characters of order two on
`H` agree on `H`; hence their kernels on `H` (the index-two subgroups) coincide. -/
theorem order_two_unique {G : AddSubgroup Amb} (hGc : IsClosed (G : Set Amb))
    (hG : IsConnected (G : Set Amb)) (π χ₁ χ₂ : ContinuousAddMonoidHom Amb 𝕋)
    (hπ : ∃ g ∈ G, π g ≠ 0)
    (h₁ : ∀ h ∈ G, π h = 0 → 2 • χ₁ h = 0) (hne₁ : ∃ h ∈ G, π h = 0 ∧ χ₁ h ≠ 0)
    (h₂ : ∀ h ∈ G, π h = 0 → 2 • χ₂ h = 0) (hne₂ : ∃ h ∈ G, π h = 0 ∧ χ₂ h ≠ 0) :
    ∀ h ∈ G, π h = 0 → χ₁ h = χ₂ h := by
  obtain ⟨ψ₁, hψ₁, e₁⟩ := exists_half_character hGc hG π χ₁ hπ h₁ hne₁
  obtain ⟨ψ₂, hψ₂, e₂⟩ := exists_half_character hGc hG π χ₂ hπ h₂ hne₂
  intro h hh hπh
  rw [← e₁ h hh hπh, ← e₂ h hh hπh]
  exact half_unique hG π ψ₁ ψ₂ hψ₁ hψ₂ h hh

end BridgePlan.Windows
