import P.Bridge.Windows.FullBand
import P.Bridge.Windows.Symm

/-!
# One full band, grid part: "exactly one splits" (4.3, w5 Step C4 "One full band", last paragraph)

If a character puts two traces in `arc c ℓ ∪ {c + ξ}` and `arc c' ℓ ∪ {c' + ξ}` (`ℓ = 1/4`,
`1/2 < ξ < 3/4`), then on late grids the two sides carry the integer lift
`φ(x) = 2 i(x) − p · 1_remote(x)` (w5), which preserves and reflects equalities of sums: a Freiman
isomorphism onto an integer sumset, excluded by 1.5(b) `no_integer_iso`
(G Prop 2.11 (5) ⇒ (1); block B1), taken here as the named hypothesis `NoIntIsoStmt` (the same Prop as
`HalfA.NoIntIsoStmt`).

w5 derives the contradiction from Lemma isosum ([BG] Theorem A and the first correction); `no_integer_iso`
is the same conclusion in the form the bridge already has (proved by block B1 from `Prop211`,
`IntThreeKFour` and Vosper's theorem).
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise

namespace BridgePlan.Windows

open LowDensity

local notation "𝕋" => UnitAddCircle
local notation "arc" => CirclePlan.arc 1

/-- 1.5(b) `no_integer_iso` (block B1), as a hypothesis. -/
def NoIntIsoStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → 1 ≤ trioR A B C →
    ∀ f g : ZMod p → ℤ, Set.InjOn f B → Set.InjOn g C →
      ¬ (∀ x ∈ B, ∀ x' ∈ B, ∀ y ∈ C, ∀ y' ∈ C, (x + y = x' + y' ↔ f x + g y = f x' + g y'))

/-- No Freiman isomorphism of the pair `(P, Q)` onto an integer sumset. -/
def NoIsoPair {p : ℕ} (P Q : Finset (ZMod p)) : Prop :=
  ∀ f g : ZMod p → ℤ, Set.InjOn f P → Set.InjOn g Q →
    ¬ (∀ x ∈ P, ∀ x' ∈ P, ∀ y ∈ Q, ∀ y' ∈ Q, (x + y = x' + y' ↔ f x + g y = f x' + g y'))

lemma NoIsoPair.symm {p : ℕ} {P Q : Finset (ZMod p)} (h : NoIsoPair P Q) : NoIsoPair Q P := by
  intro f g hf hg hiso
  apply h g f hg hf
  intro x hx x' hx' y hy y' hy'
  rw [add_comm x y, add_comm x' y', add_comm (g x) (f y), add_comm (g x') (f y')]
  exact hiso y hy y' hy' x hx x' hx'

/-- Every pair of distinct sides of a late failure has no integer isomorphism. -/
theorem noIsoPair_sides (hNI : NoIntIsoStmt) (F : FailSeq) (n : ℕ) (hr : 1 ≤ F.r n) (i j : Fin 3)
    (hij : i ≠ j) : @NoIsoPair (F.p n) (F.X i n) (F.X j n) := by
  let _ := F.fact n
  have e := F.extremal n
  have e1 := extremal_rot e
  have e2 := extremal_rot e1
  have hr0 : 1 ≤ trioR (F.A n) (F.B n) (F.C n) := hr
  have hr1 : 1 ≤ trioR (F.B n) (F.C n) (F.A n) := by rw [trioR_rot]; exact hr0
  have hr2 : 1 ≤ trioR (F.C n) (F.A n) (F.B n) := by rw [trioR_rot, trioR_rot]; exact hr0
  have k0 : NoIsoPair (F.B n) (F.C n) := fun f g => hNI _ _ _ _ e hr0 f g
  have k1 : NoIsoPair (F.C n) (F.A n) := fun f g => hNI _ _ _ _ e1 hr1 f g
  have k2 : NoIsoPair (F.A n) (F.B n) := fun f g => hNI _ _ _ _ e2 hr2 f g
  fin_cases i <;> fin_cases j <;> simp only [FailSeq.X, side] <;>
    first
    | exact absurd rfl hij
    | exact k0 | exact k1 | exact k2 | exact k0.symm | exact k1.symm | exact k2.symm

/-! ### The integer bookkeeping -/

/-- The class arithmetic of w5: `m = ξ (u − u') + E` with `E` bounded by the remote counts forces
`2 m = u − u'`. -/
theorem two_mul_eq_of_bounds (m u u' : ℤ) (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (hu0' : 0 ≤ u')
    (hu2' : u' ≤ 2) {E ξ η : ℝ} (hη : 0 < η) (hξ1 : 1 / 2 + 8 * η < ξ) (hξ2 : ξ < 3 / 4 - 8 * η)
    (hm : (m : ℝ) = ξ * (u - u') + E) (hE1 : E < (2 - u) / 4 + 4 * η)
    (hE2 : -((2 - u') / 4) - 4 * η < E) : 2 * m = u - u' := by
  interval_cases u <;> interval_cases u' <;> push_cast at hm hE1 hE2 ⊢
  all_goals first
    | (have h1 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
       have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
       have h1' : -1 < m := by exact_mod_cast h1
       have h2' : m < 1 := by exact_mod_cast h2
       omega)
    | (have h1 : ((0 : ℤ) : ℝ) < m := by push_cast; linarith
       have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
       have h1' : 0 < m := by exact_mod_cast h1
       have h2' : m < 1 := by exact_mod_cast h2
       omega)
    | (have h1 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
       have h2 : (m : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
       have h1' : -1 < m := by exact_mod_cast h1
       have h2' : m < 0 := by exact_mod_cast h2
       omega)
    | (have h1 : ((0 : ℤ) : ℝ) < m := by push_cast; linarith
       have h2 : (m : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
       have h1' : 0 < m := by exact_mod_cast h1
       have h2' : m < 2 := by exact_mod_cast h2
       omega)
    | (have h1 : ((-2 : ℤ) : ℝ) < m := by push_cast; linarith
       have h2 : (m : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
       have h1' : -2 < m := by exact_mod_cast h1
       have h2' : m < 0 := by exact_mod_cast h2
       omega)

/-- Per-point data of a lift: `I ≡ k x`, remote flag `r ∈ {0, 1}`, offset `e = I/p − c − ξ r` in
`(−η, 1/4 + η)`, and `< η` for remote points. -/
def LiftData {p : ℕ} (k x : ZMod p) (I r : ℤ) (c ξ η : ℝ) : Prop :=
  (I : ZMod p) = k * x ∧ (r = 0 ∨ r = 1) ∧ -η < (I : ℝ) / p - c - ξ * r ∧
    (I : ℝ) / p - c - ξ * r < (1 - r) / 4 + η

/-- **The lift `φ = 2 i − p · 1_remote` is a Freiman isomorphism** (w5, "exactly one splits"). -/
theorem iso_of_lifts {p : ℕ} [Fact p.Prime] (hp : 2 < p) (k : ZMod p) (hk : k ≠ 0)
    (P Q : Finset (ZMod p)) (IP IQ rP rQ : ZMod p → ℤ) {c c' ξ η : ℝ} (hη : 0 < η)
    (hξ1 : 1 / 2 + 8 * η < ξ) (hξ2 : ξ < 3 / 4 - 8 * η)
    (hP : ∀ x ∈ P, LiftData k x (IP x) (rP x) c ξ η)
    (hQ : ∀ y ∈ Q, LiftData k y (IQ y) (rQ y) c' ξ η) :
    ¬ NoIsoPair P Q := by
  intro hno
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h2k : (2 : ZMod p) * k ≠ 0 := mul_ne_zero h2 hk
  set f : ZMod p → ℤ := fun x => 2 * IP x - p * rP x
  set g : ZMod p → ℤ := fun y => 2 * IQ y - p * rQ y
  have cf : ∀ x ∈ P, ((f x : ℤ) : ZMod p) = 2 * k * x := by
    intro x hx; simp only [f]; push_cast; rw [ZMod.natCast_self, (hP x hx).1]; ring
  have cg : ∀ y ∈ Q, ((g y : ℤ) : ZMod p) = 2 * k * y := by
    intro y hy; simp only [g]; push_cast; rw [ZMod.natCast_self, (hQ y hy).1]; ring
  apply hno f g
  · intro x hx x' hx' h
    have := congrArg (fun z : ℤ => (z : ZMod p)) h
    simp only [cf x hx, cf x' hx'] at this
    exact mul_left_cancel₀ h2k this
  · intro y hy y' hy' h
    have := congrArg (fun z : ℤ => (z : ZMod p)) h
    simp only [cg y hy, cg y' hy'] at this
    exact mul_left_cancel₀ h2k this
  intro x hx x' hx' y hy y' hy'
  constructor
  · intro hs
    -- the integer difference of the lifted sums is a multiple of `p`
    obtain ⟨m, hm⟩ : (p : ℤ) ∣ (IP x + IQ y - IP x' - IQ y') := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [(hP x hx).1, (hQ y hy).1, (hP x' hx').1, (hQ y' hy').1]
      linear_combination k * hs
    obtain ⟨_, rx, ex1, ex2⟩ := hP x hx
    obtain ⟨_, ry, ey1, ey2⟩ := hQ y hy
    obtain ⟨_, rx', ex1', ex2'⟩ := hP x' hx'
    obtain ⟨_, ry', ey1', ey2'⟩ := hQ y' hy'
    have hmr : (m : ℝ) = ((IP x + IQ y - IP x' - IQ y' : ℤ) : ℝ) / p := by
      rw [hm]; push_cast; field_simp
    have key := two_mul_eq_of_bounds m (rP x + rQ y) (rP x' + rQ y')
      (by rcases rx with h | h <;> rcases ry with h' | h' <;> omega)
      (by rcases rx with h | h <;> rcases ry with h' | h' <;> omega)
      (by rcases rx' with h | h <;> rcases ry' with h' | h' <;> omega)
      (by rcases rx' with h | h <;> rcases ry' with h' | h' <;> omega)
      (E := ((IP x : ℝ) / p - c - ξ * rP x) + ((IQ y : ℝ) / p - c' - ξ * rQ y) -
        ((IP x' : ℝ) / p - c - ξ * rP x') - ((IQ y' : ℝ) / p - c' - ξ * rQ y'))
      hη hξ1 hξ2 (by rw [hmr]; push_cast; ring) (by push_cast; linarith) (by push_cast; linarith)
    simp only [f, g]
    linear_combination 2 * hm + (p : ℤ) * key
  · intro hs
    have := congrArg (fun z : ℤ => (z : ZMod p)) hs
    push_cast at this
    rw [← Int.cast_add, ← Int.cast_add] at this
    have e1 : (((f x + g y : ℤ)) : ZMod p) = 2 * k * (x + y) := by
      push_cast; rw [cf x hx, cg y hy]; ring
    have e2 : (((f x' + g y' : ℤ)) : ZMod p) = 2 * k * (x' + y') := by
      push_cast; rw [cf x' hx', cg y' hy']; ring
    rw [e1, e2] at this
    exact mul_left_cancel₀ h2k this

/-! ### From the trace windows to the grids -/

variable {F : FailSeq}

lemma exists_lift {p : ℕ} [Fact p.Prime] (z : ZMod p) (s : ℝ) (h : ZMod.toAddCircle z = (s : 𝕋)) :
    ∃ I : ℤ, (I : ZMod p) = z ∧ (I : ℝ) / p = s := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [ZMod.toAddCircle_apply] at h
  obtain ⟨n, hn⟩ := (coe_eq_coe_iff _ _).1 h
  refine ⟨(z.val : ℤ) - n * p, by push_cast; simp, ?_⟩
  push_cast
  field_simp
  field_simp at hn
  linarith

/-- Late indices have `r ≥ 1` and `p > 2`. -/
lemma eventually_r_pos (hG : GoodLimit F) : ∀ᶠ n in Uf, 1 ≤ F.r n ∧ 2 < F.p n := by
  have hα : (2 : ℝ) / 63 < hG.α := by linarith [hG.α_range.1]
  have h1 := hG.ratio.eventually (lt_mem_nhds hα)
  have hfin : ∀ᶠ n in Uf, 200 ≤ n :=
    Filter.Eventually.filter_mono hyperfilter_le_cofinite
      (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop 200)
  filter_upwards [h1, hfin] with n hn hn'
  have hpn : n ≤ F.p n := F.mono.id_le n
  have hp : (200 : ℝ) ≤ F.p n := by exact_mod_cast hn'.trans hpn
  rw [lt_div_iff₀ (by linarith)] at hn
  have : (0 : ℝ) < F.r n := by nlinarith
  exact ⟨by exact_mod_cast this, by omega⟩

/-- The open neighbourhood of `arc c (1/4) ∪ {c + ξ}` used on the grids. -/
noncomputable def nbhd (c ξ η : ℝ) : Set 𝕋 :=
  ((↑) : ℝ → 𝕋) '' Ioo (c - η) (c + 1 / 4 + η) ∪ ((↑) : ℝ → 𝕋) '' Ioo (c + ξ - η) (c + ξ + η)

lemma isOpen_nbhd (c ξ η : ℝ) : IsOpen (nbhd c ξ η) :=
  ((QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)) _ isOpen_Ioo)).union
    ((QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)) _ isOpen_Ioo))

lemma subset_nbhd {c ξ η : ℝ} (hη : 0 < η) :
    arc c (1 / 4) ∪ {((c + ξ : ℝ) : 𝕋)} ⊆ nbhd c ξ η := by
  rintro _ (⟨s, ⟨h1, h2⟩, rfl⟩ | h)
  · exact Or.inl ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
  · rw [mem_singleton_iff] at h; subst h
    exact Or.inr ⟨c + ξ, ⟨by linarith, by linarith⟩, rfl⟩

lemma liftData_of_nbhd {p : ℕ} [Fact p.Prime] (k x : ZMod p) {c ξ η : ℝ} (h : ZMod.toAddCircle (k * x) ∈ nbhd c ξ η) :
    ∃ I r : ℤ, LiftData k x I r c ξ η := by
  rcases h with ⟨s, ⟨h1, h2⟩, hs⟩ | ⟨s, ⟨h1, h2⟩, hs⟩
  · obtain ⟨I, hI, hIs⟩ := exists_lift (k * x) s hs.symm
    exact ⟨I, 0, hI, Or.inl rfl, by rw [hIs]; push_cast; linarith, by rw [hIs]; push_cast; linarith⟩
  · obtain ⟨I, hI, hIs⟩ := exists_lift (k * x) s hs.symm
    exact ⟨I, 1, hI, Or.inr rfl, by rw [hIs]; push_cast; linarith, by rw [hIs]; push_cast; linarith⟩

/-- **"Exactly one splits" is impossible** (w5, grid part): two traces in `arc c ℓ ∪ {c + ξ}` and
`arc c' ℓ ∪ {c' + ξ}` (`ℓ = 1/4`, `1/2 < ξ < 3/4`). -/
theorem no_remote_pair (hG : GoodLimit F) (hNI : NoIntIsoStmt) (χ : Character hG.L.G) {i j : Fin 3}
    (hij : i ≠ j) {c c' ξ : ℝ} (hξ1 : 1 / 2 < ξ) (hξ2 : ξ < 3 / 4)
    (hKi : χ.χ '' hG.Cr.K i ⊆ arc c (1 / 4) ∪ {((c + ξ : ℝ) : 𝕋)})
    (hKj : χ.χ '' hG.Cr.K j ⊆ arc c' (1 / 4) ∪ {((c' + ξ : ℝ) : 𝕋)}) : False := by
  obtain ⟨k, hk, hreal⟩ := character_transfer hG χ
  set η := min (ξ - 1 / 2) (3 / 4 - ξ) / 16 with hη
  have hη0 : 0 < η := by rw [hη]; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hη1 : 1 / 2 + 8 * η < ξ := by
    have := min_le_left (ξ - 1 / 2) (3 / 4 - ξ); rw [hη]; linarith
  have hη2 : ξ < 3 / 4 - 8 * η := by
    have := min_le_right (ξ - 1 / 2) (3 / 4 - ξ); rw [hη]; linarith
  have hU : ∀ (m : Fin 3) (d : ℝ), χ.χ '' hG.Cr.K m ⊆ arc d (1 / 4) ∪ {((d + ξ : ℝ) : 𝕋)} →
      ∀ᶠ n in Uf, ((F.X m n : Set (ZMod (F.p n))).image (hG.L.φ n)) ⊆ χ.χ ⁻¹' nbhd d ξ η := by
    intro m d hK
    refine hG.Cr.traceIn m _ ((isOpen_nbhd d ξ η).preimage χ.χ.continuous) ?_
    intro y hy
    exact subset_nbhd hη0 (hK ⟨y, hy, rfl⟩)
  obtain ⟨n, hni, hnj, hkn, hrn, ⟨hr, hp⟩⟩ :=
    ((hU i c hKi).and ((hU j c' hKj).and (hk.and (hreal.and (eventually_r_pos hG))))).exists
  let _ := F.fact n
  have hP : ∀ x ∈ F.X i n, ∃ I r : ℤ, LiftData (k n) x I r c ξ η := by
    intro x hx
    have := hni ⟨x, hx, rfl⟩
    rw [mem_preimage, hrn x] at this
    exact liftData_of_nbhd (k n) x this
  have hQ : ∀ y ∈ F.X j n, ∃ I r : ℤ, LiftData (k n) y I r c' ξ η := by
    intro y hy
    have := hnj ⟨y, hy, rfl⟩
    rw [mem_preimage, hrn y] at this
    exact liftData_of_nbhd (k n) y this
  choose! IP rP hP' using hP
  choose! IQ rQ hQ' using hQ
  exact iso_of_lifts hp (k n) hkn _ _ IP IQ rP rQ hη0 hη1 hη2 hP' hQ'
    (noIsoPair_sides hNI F n hr i j hij)

/-! ### The chart of a full band and the transport to the circle -/

lemma core_subset_G (hG : GoodLimit F) (m : Fin 3) : hG.Cr.core m ⊆ hG.L.G :=
  Measure.support_subset_of_isClosed hG.L.closed (mem_ae_iff.2 (le_antisymm
    ((Measure.restrict_apply_le _ _).trans_eq hG.L.carried) (zero_le)))

lemma val_image_rel (hG : GoodLimit F) (m : Fin 3) :
    Subtype.val '' rel hG.L.G (hG.Cr.core m) = hG.Cr.core m := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, core_subset_G hG m hx⟩, hx, rfl⟩

/-- **The chart of a band** (NOTES §3 step (a)): a core equal to `G ∩ χ⁻¹ S` makes `χ` bijective from
`G` onto `𝕋`, and its image is `S`. -/
theorem chart_of_band (hG : GoodLimit F) (χ : Character hG.L.G) (i : Fin 3) (S : Set 𝕋)
    (hband : hG.Cr.core i = (hG.L.G : Set Amb) ∩ χ.χ ⁻¹' S) :
    (∀ y : 𝕋, ∃ g ∈ hG.L.G, χ.χ g = y) ∧ (∀ g ∈ hG.L.G, χ.χ g = 0 → g = 0) ∧
      χ.χ '' hG.Cr.core i = S := by
  have hsurj := surj_of_connected hG.L.closed hG.L.connected χ.χ χ.nontrivial
  refine ⟨hsurj, ker_trivial_of_band hG χ.χ i S hband, ?_⟩
  rw [hband]
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
  · intro y hy
    obtain ⟨g, hg, rfl⟩ := hsurj y
    exact ⟨g, ⟨hg, hy⟩, rfl⟩

theorem chart_regular (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (hinj : ∀ g ∈ hG.L.G, χ g = 0 → g = 0) (m : Fin 3) :
    closure (interior (χ '' hG.Cr.core m)) = χ '' hG.Cr.core m := by
  have e : χ '' hG.Cr.core m = chartHomeo hG χ hsurj hinj '' rel hG.L.G (hG.Cr.core m) := by
    rw [← image_val_eq, val_image_rel]
  rw [e, ← Homeomorph.image_interior, ← Homeomorph.image_closure, hG.regular m]

theorem chart_volume_interior (hG : GoodLimit F) (hα : hG.α = 1 / 4) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (hsurj : ∀ y : 𝕋, ∃ g ∈ hG.L.G, χ g = y) (hinj : ∀ g ∈ hG.L.G, χ g = 0 → g = 0) (m : Fin 3) :
    volume (interior (χ '' hG.Cr.core m)) = ENNReal.ofReal (1 / 4) := by
  set T := χ '' hG.Cr.core m with hT
  have hTv : volume T = ENNReal.ofReal (1 / 4) := by
    have h := chart_volume_core hG χ hsurj hinj m
    have hs : sizeLim hG.α m = 1 / 4 := by fin_cases m <;> simp [sizeLim, hα] <;> norm_num
    rw [hs] at h
    rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hfr : volume (frontier T) = 0 := by
    have e : frontier T = χ '' (Subtype.val '' frontier (rel hG.L.G (hG.Cr.core m))) := by
      rw [image_val_eq hG χ hsurj hinj, Homeomorph.image_frontier, ← image_val_eq,
        val_image_rel]
    have hcl : IsClosed (Subtype.val '' frontier (rel hG.L.G (hG.Cr.core m))) :=
      hG.L.closed.isClosedMap_subtypeVal _ isClosed_frontier
    rw [e, volume_image hG χ hsurj hinj _ hcl (by rintro _ ⟨y, -, rfl⟩; exact y.2)]
    exact hG.nullFrontier m
  rw [← hTv]
  apply le_antisymm (measure_mono interior_subset)
  calc volume T ≤ volume (interior T ∪ frontier T) := by
        apply measure_mono
        intro x hx
        by_cases h : x ∈ interior T
        · exact Or.inl h
        · exact Or.inr ⟨subset_closure hx, h⟩
    _ ≤ volume (interior T) + volume (frontier T) := measure_union_le _ _
    _ = volume (interior T) := by rw [hfr, add_zero]

/-! ### 4.3 -/

lemma other_two (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ∀ m, m = i ∨ m = j ∨ m = k := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩

/-- **4.3 `no_full_band`** (w5 "One full band"): at four no core is a single full band
`G ∩ χ⁻¹(arc of length 1/4)`. Inputs from other blocks: `¬ HalfTurn F` (B3 `no_halfTurn`) and
`NoIntIsoStmt` (B1 `no_integer_iso`). -/
theorem no_full_band' (hHT : ¬ HalfTurn F) (hNI : NoIntIsoStmt) (hG : GoodLimit F)
    (hα : hG.α = 1 / 4) (χ : Character hG.L.G) (i : Fin 3) (c : ℝ) :
    hG.Cr.core i ≠ (hG.L.G : Set Amb) ∩
      χ.χ ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Set.Icc c (c + 1 / 4)) := by
  intro hband
  obtain ⟨hsurj, hinj, himg⟩ := chart_of_band hG χ i _ hband
  obtain ⟨j, k, hij, hjk, hik, hall⟩ := other_two i
  have tr := chart_traceEq hG χ.χ hsurj hinj
  rcases band_cases (X := χ.χ '' hG.Cr.core i) (Y := χ.χ '' hG.Cr.core j)
      (Z := χ.χ '' hG.Cr.core k) (KX := χ.χ '' hG.Cr.K i) (KY := χ.χ '' hG.Cr.K j)
      (KZ := χ.χ '' hG.Cr.K k) (c := c) (ℓ := 1 / 4) rfl himg
      (chart_regular hG χ.χ hsurj hinj j) (chart_regular hG χ.χ hsurj hinj k)
      (chart_volume_interior hG hα χ.χ hsurj hinj j) (chart_volume_interior hG hα χ.χ hsurj hinj k)
      (Set.image_mono (hG.coreSubTrace j)) (Set.image_mono (hG.coreSubTrace k))
      (tr j i k hij.symm hik hjk) (tr k i j hik.symm hij hjk.symm) (tr i j k hij hjk hik)
      (tr i k j hik hjk.symm hij) (tr j k i hjk hik.symm hij.symm) with
    ⟨w1, w2, w3⟩ | ⟨c', ξ, h1, h2, hKX, hKY⟩ | ⟨c', ξ, h1, h2, hKX, hKZ⟩
  · exact no_three_trace_windows hG hHT χ (fun m => by
      rcases hall m with rfl | rfl | rfl
      exacts [w1, w2, w3])
  · exact no_remote_pair hG hNI χ hij (by linarith) (by linarith) hKX hKY
  · exact no_remote_pair hG hNI χ hik (by linarith) (by linarith) hKX hKZ

end BridgePlan.Windows
