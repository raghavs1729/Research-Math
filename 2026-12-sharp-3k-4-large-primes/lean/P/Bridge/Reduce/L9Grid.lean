import P.Bridge.Reduce.L8Sections

/-!
# Block `Reduce`, layer `L9Grid`: 5.7–5.8, lines, sections and finite trios

The data of the circle argument on `𝕋^d` (`CircData`: three open cores avoiding zero with masses
`α, α, 1 − 3α` and null frontiers, equidistributed grid homomorphisms `ψ_n`, the excess ratio), and
the first steps of the paper's proof of Prop. `prop:circle` (w5):

* Step 1 (`exists_line`): a primitive `v` with a large coordinate carrying a coefficient of `1_{O_0}`,
  and sections `t_0 + t_1 + t_2 = 0` whose gains `g_i = μ_{v,t_i}(O_i) − ρ_i` are small and satisfy
  the strict inequalities (three-function lemma `winding_sections'`, 5.6);
* Step 2 (`exists_solved`): the trios `E_{i,n} = {a : z_i + P_v ψ_n(a) ∈ O_i}` avoid zero, are
  admissible with smaller excess, hence solved;
* the character-sum step of Step 4 (`exists_freq`).
-/

open MeasureTheory Set Filter Topology ComplexConjugate LowDensity
open scoped ENNReal

namespace BridgePlan.Circ

local notation "𝕋" => UnitAddCircle

open BridgePlan.Torus.G10 (ex ex_add ex_zero norm_ex ex_injective continuous_ex)

variable {F : FailSeq} {d : ℕ}

/-- The primality instances of a failure sequence, as local instances. -/
local instance FailSeq.instFactCirc (F : FailSeq) (n : ℕ) : Fact (F.p n).Prime := F.fact n

/-- The data of the circle argument on `𝕋^d`. -/
structure CircData (F : FailSeq) (d : ℕ) where
  O : Fin 3 → Set (Td d)
  isOpen : ∀ i, IsOpen (O i)
  nullFr : ∀ i, volume (closure (O i)) = volume (O i)
  avoid : ∀ a ∈ O 0, ∀ b ∈ O 1, ∀ c ∈ O 2, a + b + c ≠ 0
  α : ℝ
  α_range : 4 / 63 ≤ α ∧ α ≤ 1 / 4
  mass0 : (volume (O 0)).toReal = α
  mass1 : (volume (O 1)).toReal = α
  mass2 : (volume (O 2)).toReal = 1 - 3 * α
  ψ : (n : ℕ) → ZMod (F.p n) →+ Td d
  equi : ∀ f : C(Td d, ℝ),
    Tendsto (fun n => ((F.p n : ℝ))⁻¹ * ∑ a, f (ψ n a)) Uf (𝓝 (∫ x, f x))
  ratio : Tendsto (fun n => (F.r n : ℝ) / F.p n) Uf (𝓝 α)

/-- `S > 0` and `S + g_i > 0` for all `i`. -/
def Good (g : Fin 3 → ℝ) : Prop := 0 < g 0 + g 1 + g 2 ∧ ∀ i, 0 < g 0 + g 1 + g 2 + g i

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

namespace CircData

variable (D : CircData F d)

/-- The masses `ρ_i`. -/
noncomputable def ρ (i : Fin 3) : ℝ := (volume (D.O i)).toReal

lemma ρ_sum : D.ρ 0 + D.ρ 1 + D.ρ 2 = 1 - D.α := by
  simp only [ρ, D.mass0, D.mass1, D.mass2]; ring

lemma ρ_ge (i : Fin 3) : D.α ≤ D.ρ i := by
  have := D.α_range
  rcases fin3_cases i with rfl | rfl | rfl <;> simp only [ρ, D.mass0, D.mass1, D.mass2] <;> linarith

lemma ρ_of_constrained {i : Fin 3} (h : Constrained D.α i) : D.ρ i = D.α := by
  rcases fin3_cases i with rfl | rfl | rfl
  · exact D.mass0
  · exact D.mass1
  · rcases h with h | h
    · exact absurd rfl h
    · simp only [ρ, D.mass2, h]; norm_num

lemma ρ_pos (i : Fin 3) : 0 < D.ρ i := lt_of_lt_of_le (by linarith [D.α_range.1]) (D.ρ_ge i)

/-! ### Step 1: a line and three sections -/

/-- The carriers of `1_{O_0}`: primitive `v` with `1̂_{O_0}(nv) ≠ 0` for some `n ≠ 0`. -/
def Carriers : Set (Fin d → ℤ) :=
  {v | Prim v ∧ ∃ n : ℤ, n ≠ 0 ∧ coef (D.O 0) (n • v) ≠ 0}

/-- **Step 1.** With infinitely many carriers, for every `ε > 0` and `R` there are a primitive `v`
with a coordinate above `R` and sections `t_0 + t_1 + t_2 = 0` with small gains satisfying the
strict inequalities. -/
theorem exists_line (hinf : D.Carriers.Infinite) {ε : ℝ} (hε : 0 < ε) (R : ℕ) :
    ∃ (v c : Fin d → ℤ) (t : Fin 3 → 𝕋), idot v c = 1 ∧ (∃ i, (R : ℤ) < |v i|) ∧
      t 0 + t 1 + t 2 = 0 ∧ Good (fun i => secF v c (D.O i) (t i) - D.ρ i) ∧
      ∀ i, |secF v c (D.O i) (t i) - D.ρ i| ≤ ε := by
  have hnear := fun i => secF_near (D.isOpen i) (D.nullFr i) hε
  choose R' hR' using hnear
  set R₀ := max R (max (R' 0) (max (R' 1) (R' 2)))
  obtain ⟨v, ⟨⟨c, hvc⟩, n, hn, hcoef⟩, i₀, hi₀⟩ := exists_large_of_infinite hinf R₀
  have hlarge : ∀ R₁ : ℕ, R₁ ≤ R₀ → ∃ i, (R₁ : ℤ) < |v i| := fun R₁ h =>
    ⟨i₀, lt_of_le_of_lt (by exact_mod_cast h) hi₀⟩
  have hsmall : ∀ i t, |secF v c (D.O i) t - D.ρ i| ≤ ε := fun i t => by
    refine hR' i v c hvc (hlarge _ ?_) t
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [R₀]
  set f : Fin 3 → 𝕋 → ℝ := fun i t => secF v c (D.O i) t - D.ρ i
  have hmeas : ∀ i, Measurable (f i) := fun i =>
    (measurable_secF v c (D.isOpen i).measurableSet).sub_const _
  have hint : ∀ i, Integrable (secF v c (D.O i)) := fun i =>
    Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_secF v c (D.isOpen i).measurableSet).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (secF_nonneg _ _ _ _)]; exact secF_le_one _ _ _ _)
  have hmean : ∀ i, ∫ t, f i t = 0 := fun i => by
    simp only [f]
    rw [integral_sub (hint i) (integrable_const _), integral_secF v c (D.isOpen i).measurableSet,
      integral_const]
    simp [ρ, Measure.real]
  have hnz : ∃ i, ¬ (f i =ᵐ[volume] 0) := ⟨0, fun h => secF_not_ae_const hvc
    (D.isOpen 0).measurableSet hn hcoef (D.ρ 0) (h.mono fun t ht => by
      simp only [f, Pi.zero_apply, sub_eq_zero] at ht; exact ht)⟩
  have hpos := winding_sections' f hmeas (fun i => ⟨ε, hsmall i⟩) hmean hnz
  obtain ⟨⟨t₁, t₂⟩, ht⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨v, c, ![t₁, t₂, -t₁ - t₂], hvc, hlarge R (le_max_left _ _), by simp, ?_,
    fun i => hsmall i _⟩
  have hg : (fun i => secF v c (D.O i) (![t₁, t₂, -t₁ - t₂] i) - D.ρ i) =
      ![f 0 t₁, f 1 t₂, f 2 (-t₁ - t₂)] := by
    funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  rw [hg]; exact ht

/-! ### Portmanteau along `Uf` for the grids -/

open Classical in
/-- Open sets: the grid count is eventually at least the mass, up to `ε`. -/
theorem grid_open_ge {U : Set (Td d)} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Uf, (volume U).toReal - ε ≤
      ((F.p n : ℝ))⁻¹ * ((Finset.univ.filter fun a => D.ψ n a ∈ U).card : ℝ) := by
  obtain ⟨φ, h0, h1, hU0, hint⟩ := exists_cont_below hU (half_pos hε)
  have hev := (D.equi φ).eventually (lt_mem_nhds (sub_lt_self (∫ x, φ x) (half_pos hε)))
  filter_upwards [hev] with n hn
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
  have hle : ∑ a, φ (D.ψ n a) ≤ ((Finset.univ.filter fun a => D.ψ n a ∈ U).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with h
    · simpa using h1 _
    · simp [hU0 _ h]
  have := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hp.le)
  linarith

end CircData

/-! ### The projection to the kernel -/

/-- `P_v y = y − (v·y) c`, the projection onto `ker v` along `c`. -/
def pv (v c : Fin d → ℤ) : Td d →+ Td d where
  toFun y := y - emb c (dot v y)
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; abel

lemma pv_apply (v c : Fin d → ℤ) (y : Td d) : pv v c y = y - emb c (dot v y) := rfl

lemma continuous_pv (v c : Fin d → ℤ) : Continuous (pv v c) :=
  continuous_id.sub ((emb c).continuous.comp (dot v).continuous)

lemma secMap_eq (v c : Fin d → ℤ) (t : 𝕋) (y : Td d) :
    secMap v c (t, y) = emb c t + pv v c y := by
  simp only [secMap, pv_apply, map_sub]; abel

open Classical in
/-- The trio `E_{i,n} = {a : z_i + P_v ψ_n(a) ∈ O_i}`. -/
noncomputable def Etrio (D : CircData F d) (v c : Fin d → ℤ) (t : Fin 3 → 𝕋) (n : ℕ) (i : Fin 3) :
    Finset (ZMod (F.p n)) :=
  Finset.univ.filter fun a => secMap v c (t i, D.ψ n a) ∈ D.O i

lemma Etrio_avoids (D : CircData F d) (v c : Fin d → ℤ) (t : Fin 3 → 𝕋)
    (ht : t 0 + t 1 + t 2 = 0) (n : ℕ) :
    Avoids (Etrio D v c t n 0) (Etrio D v c t n 1) (Etrio D v c t n 2) := by
  intro a ha b hb e he hsum
  simp only [Etrio, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb he
  apply D.avoid _ ha _ hb _ he
  simp only [secMap_eq]
  have : emb c (t 0) + emb c (t 1) + emb c (t 2) = 0 := by rw [← map_add, ← map_add, ht, map_zero]
  have h2 : pv v c (D.ψ n a) + pv v c (D.ψ n b) + pv v c (D.ψ n e) = 0 := by
    rw [← map_add, ← map_add, ← map_add, ← map_add, hsum, map_zero, map_zero]
  calc emb c (t 0) + pv v c (D.ψ n a) + (emb c (t 1) + pv v c (D.ψ n b)) +
        (emb c (t 2) + pv v c (D.ψ n e)) =
      (emb c (t 0) + emb c (t 1) + emb c (t 2)) +
        (pv v c (D.ψ n a) + pv v c (D.ψ n b) + pv v c (D.ψ n e)) := by abel
    _ = 0 := by rw [this, h2, add_zero]

/-! ### Step 2: the edited trios are solved -/

namespace CircData

variable (D : CircData F d)

lemma tendsto_p (F : FailSeq) : Tendsto (fun n => (F.p n : ℝ)) Uf atTop := by
  have h : Tendsto F.p atTop atTop := F.mono.tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp
    (h.mono_left (le_trans hyperfilter_le_cofinite Nat.cofinite_eq_atTop.le))

/-- **Step 2.** For sections with positive masses satisfying the strict inequalities, eventually the
trios `E_{i,n}` are solved, with lower bounds for their sizes and upper bounds for the lengths of the
progressions. -/
theorem exists_solved (v c : Fin d → ℤ) (t : Fin 3 → 𝕋) (ht : t 0 + t 1 + t 2 = 0)
    (hgood : Good (fun i => secF v c (D.O i) (t i) - D.ρ i))
    (hpos : ∀ i, 0 < secF v c (D.O i) (t i)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in Uf, ∃ dd : ZMod (F.p n), dd ≠ 0 ∧ ∀ i, ∃ L : ℤ, CoveredBy dd L (Etrio D v c t n i) ∧
      (L : ℝ) ≤ (1 - (secF v c (D.O 0) (t 0) + secF v c (D.O 1) (t 1) + secF v c (D.O 2) (t 2)) +
        secF v c (D.O i) (t i) + δ) * F.p n ∧
      (secF v c (D.O i) (t i) - δ) * F.p n ≤ (Etrio D v c t n i).card := by
  set σ : Fin 3 → ℝ := fun i => secF v c (D.O i) (t i)
  set S := σ 0 + σ 1 + σ 2 - (D.ρ 0 + D.ρ 1 + D.ρ 2)
  obtain ⟨hS, hSi⟩ := hgood
  have hSeq : S = (σ 0 - D.ρ 0) + (σ 1 - D.ρ 1) + (σ 2 - D.ρ 2) := by simp only [S]; ring
  -- the margin
  set m₀ := min (min (σ 0) (σ 1)) (σ 2)
  have hm₀ : 0 < m₀ := lt_min (lt_min (hpos 0) (hpos 1)) (hpos 2)
  set m₁ := min (min (S + (σ 0 - D.ρ 0)) (S + (σ 1 - D.ρ 1))) (S + (σ 2 - D.ρ 2))
  have hm₁ : 0 < m₁ := by
    have h0 : 0 < S + (σ 0 - D.ρ 0) := by rw [hSeq]; exact hSi 0
    have h1 : 0 < S + (σ 1 - D.ρ 1) := by rw [hSeq]; exact hSi 1
    have h2 : 0 < S + (σ 2 - D.ρ 2) := by rw [hSeq]; exact hSi 2
    exact lt_min (lt_min h0 h1) h2
  have hS' : 0 < S := by rw [hSeq]; exact hS
  set η := min (min (δ / 4) (S / 8)) (min (m₀ / 2) (m₁ / 16))
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  have hηδ : η ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηS : η ≤ S / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hηm₀ : η ≤ m₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηm₁ : η ≤ m₁ / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hcard : ∀ i, ∀ᶠ n in Uf, (σ i - η) ≤ ((F.p n : ℝ))⁻¹ * (Etrio D v c t n i).card := fun i =>
    D.grid_open_ge ((D.isOpen i).preimage (continuous_secMap_t v c (t i))) hη
  have hr : ∀ᶠ n in Uf, D.α - η < (F.r n : ℝ) / F.p n :=
    D.ratio.eventually (lt_mem_nhds (by linarith))
  have hp : ∀ᶠ n in Uf, 4 / (m₁ / 2) + 1 / η ≤ (F.p n : ℝ) :=
    (tendsto_p F).eventually (eventually_ge_atTop _)
  filter_upwards [hcard 0, hcard 1, hcard 2, hr, hp] with n h0 h1 h2 hrn hpn
  have hp0 : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
  have hcardi : ∀ i, (σ i - η) * F.p n ≤ (Etrio D v c t n i).card := fun i => by
    have := (show ∀ i, (σ i - η) ≤ ((F.p n : ℝ))⁻¹ * (Etrio D v c t n i).card from fun i => by
      rcases fin3_cases i with rfl | rfl | rfl <;> assumption) i
    rwa [inv_mul_eq_div, le_div_iff₀ hp0] at this
  set E := Etrio D v c t n
  set r' := trioR (E 0) (E 1) (E 2)
  have hr' : (r' : ℝ) = F.p n - (E 0).card - (E 1).card - (E 2).card := by
    simp only [r', trioR]; push_cast; ring
  have hρsum := D.ρ_sum
  have hpinv : 1 ≤ η * F.p n := by
    have : 1 / η ≤ F.p n := by
      have : 0 ≤ 4 / (m₁ / 2) := by positivity
      linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hr'le : (r' : ℝ) ≤ (D.α - S + 3 * η) * F.p n := by
    rw [hr']
    have := hcardi 0; have := hcardi 1; have := hcardi 2
    have hσsum : σ 0 + σ 1 + σ 2 = 1 - D.α + S := by simp only [S]; linarith
    nlinarith
  have hlt : r' < F.r n := by
    have h1 : (D.α - η) * F.p n < F.r n := by rwa [lt_div_iff₀ hp0] at hrn
    have h2 : (r' : ℝ) < F.r n := by nlinarith
    exact_mod_cast h2
  have hsize : ∀ i, (r' : ℝ) + 4 ≤ (E i).card := fun i => by
    have hci := hcardi i
    have hρi := D.ρ_ge i
    have hm1i : m₁ ≤ S + (σ i - D.ρ i) := by
      rcases fin3_cases i with rfl | rfl | rfl
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
    have h4 : 4 ≤ m₁ / 2 * F.p n := by
      have h5 : 0 ≤ 1 / η := by positivity
      have : 4 / (m₁ / 2) ≤ F.p n := by linarith
      rwa [div_le_iff₀ (by linarith), mul_comm] at this
    nlinarith
  have hne : ∀ i, (E i).Nonempty := fun i => by
    rw [← Finset.card_pos]
    have hci := hcardi i
    have hm0i : m₀ ≤ σ i := by
      rcases fin3_cases i with rfl | rfl | rfl
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
    have : (0 : ℝ) < (E i).card := by nlinarith
    exact_mod_cast this
  have hadm : Admissible (E 0) (E 1) (E 2) := by
    refine ⟨hne 0, hne 1, hne 2, Etrio_avoids D v c t ht n, ?_, ?_, ?_⟩
    · have h4 : r' + 4 ≤ ((E 0).card : ℤ) := by exact_mod_cast hsize 0
      have := delta_le_one (p := F.p n) r' (E 0) (E 1) (E 2)
      show ((E 0).card : ℤ) ≥ r' + 3 + delta r' (E 0) (E 1) (E 2)
      omega
    · have h4 : r' + 4 ≤ ((E 1).card : ℤ) := by exact_mod_cast hsize 1
      have := delta_le_one (p := F.p n) r' (E 1) (E 0) (E 2)
      show ((E 1).card : ℤ) ≥ r' + 3 + delta r' (E 1) (E 0) (E 2)
      omega
    · have h4 : r' + 4 ≤ ((E 2).card : ℤ) := by exact_mod_cast hsize 2
      have := delta_le_one (p := F.p n) r' (E 2) (E 0) (E 1)
      show ((E 2).card : ℤ) ≥ r' + 3 + delta r' (E 2) (E 0) (E 1)
      omega
  obtain ⟨dd, hdd, hc0, hc1, hc2⟩ := solved_of_lt (F.extremal n) hadm hlt
  refine ⟨dd, hdd, fun i => ⟨(E i).card + r' + 1, ?_, ?_, ?_⟩⟩
  · rcases fin3_cases i with rfl | rfl | rfl
    · exact hc0
    · exact hc1
    · exact hc2
  · push_cast
    rw [hr']
    have := hcardi 0; have := hcardi 1; have := hcardi 2
    rcases fin3_cases i with rfl | rfl | rfl <;> nlinarith
  · have := hcardi i; nlinarith

end CircData

/-! ### Step 4: the character sum -/

lemma chi_eq_ex {p : ℕ} [Fact p.Prime] (m a : ZMod p) : chi m a = ex (ZMod.toAddCircle (m * a)) :=
  rfl

lemma sum_ex_hom_eq_zero {p : ℕ} [Fact p.Prime] (χ : ZMod p →+ 𝕋) {s : ZMod p} (hs : χ s ≠ 0) :
    ∑ a, ex (χ a) = 0 := by
  have h1 : ∑ a, ex (χ (a + s)) = ∑ a, ex (χ a) :=
    Fintype.sum_equiv (Equiv.addRight s) _ _ fun a => rfl
  simp only [map_add, ex_add, ← Finset.sum_mul] at h1
  have hne : ex (χ s) ≠ 1 := fun h => hs (ex_injective (by rw [h, ex_zero]))
  have : (∑ a, ex (χ a)) * (ex (χ s) - 1) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)

/-- **Step 4, orthogonality.** If a set has a Fourier coefficient at `m` larger than its
`ℓ¹`-distance to a trigonometric polynomial composed with a grid homomorphism `φ`, then a frequency
of the polynomial realizes `a ↦ m a / p` through `φ`. -/
theorem exists_freq {p : ℕ} [Fact p.Prime] (φ : ZMod p →+ Td d) (K : Finset (Fin d → ℤ))
    (b : (Fin d → ℤ) → ℂ) (Y : Finset (ZMod p)) (m : ZMod p)
    (h : ∑ a, ‖(if a ∈ Y then (1 : ℂ) else 0) - ∑ k ∈ K, b k * ex (dot k (φ a))‖ <
      ‖∑ y ∈ Y, chi m y‖) :
    ∃ k ∈ K, ∀ a, dot (-k) (φ a) = ZMod.toAddCircle (m * a) := by
  by_contra hno
  push Not at hno
  set τ : ZMod p → 𝕋 := fun a => ZMod.toAddCircle (m * a)
  have hY : ∑ y ∈ Y, chi m y = ∑ a, (if a ∈ Y then (1 : ℂ) else 0) * ex (τ a) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, chi_eq_ex, τ]
  have hsplit : ∑ a, (if a ∈ Y then (1 : ℂ) else 0) * ex (τ a) =
      ∑ a, ((if a ∈ Y then (1 : ℂ) else 0) - ∑ k ∈ K, b k * ex (dot k (φ a))) * ex (τ a) +
      ∑ k ∈ K, b k * ∑ a, ex (dot k (φ a) + τ a) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ex_add, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := K)]
    simp only [mul_assoc]; ring
  have hzero : ∑ k ∈ K, b k * ∑ a, ex (dot k (φ a) + τ a) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨a, ha⟩ := hno k hk
    let χ : ZMod p →+ 𝕋 := ((dot k).toAddMonoidHom.comp φ) +
      (ZMod.toAddCircle.comp (AddMonoidHom.mulLeft m))
    have hχ : χ a ≠ 0 := by
      intro h0
      apply ha
      have : dot k (φ a) + τ a = 0 := h0
      rw [dot_neg_vec]
      exact (neg_eq_of_add_eq_zero_right this).symm ▸ rfl
    have := sum_ex_hom_eq_zero χ hχ
    rw [show (fun a => ex (dot k (φ a) + τ a)) = fun a => ex (χ a) from rfl, this, mul_zero]
  rw [hY, hsplit, hzero, add_zero] at h
  have hle : ‖∑ a, ((if a ∈ Y then (1 : ℂ) else 0) - ∑ k ∈ K, b k * ex (dot k (φ a))) * ex (τ a)‖ ≤
      ∑ a, ‖(if a ∈ Y then (1 : ℂ) else 0) - ∑ k ∈ K, b k * ex (dot k (φ a))‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, norm_ex, mul_one]
  linarith

end BridgePlan.Circ
