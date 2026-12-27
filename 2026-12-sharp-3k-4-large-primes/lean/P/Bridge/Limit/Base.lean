import P.Bridge.LimitStatements

/-!
# Block `Limit`: the fixed ultrafilter

Basic facts about `Uf = hyperfilter ℕ` and a uniformity lemma:
`uniform_of_seq` turns a sequential statement ("for every sequence of points converging along `Uf`, a
property eventually fails") into its uniform-neighbourhood form ("some neighbourhood works for all
points at once, `Uf`-eventually") with no further subsequence and no new ultrafilter. The diagonal
argument is done once, here, by `Nat.findGreatest` along a countable antitone basis.
-/

open Filter Topology

namespace BridgePlan

instance : (Uf).NeBot := Ultrafilter.neBot _

/-- `Uf` lies below the cofinite filter: cofinite sets are `Uf`-large. -/
theorem Uf_le_cofinite : Uf ≤ cofinite := hyperfilter_le_cofinite

theorem Uf_le_atTop : Uf ≤ (atTop : Filter ℕ) := Nat.cofinite_eq_atTop ▸ Uf_le_cofinite

theorem eventually_ge_Uf (K : ℕ) : ∀ᶠ n in Uf, K ≤ n := Uf_le_atTop (eventually_ge_atTop K)

/-- Dichotomy: a property holds `Uf`-eventually or its negation does. -/
theorem Uf_em (P : ℕ → Prop) : (∀ᶠ n in Uf, P n) ∨ ∀ᶠ n in Uf, ¬ P n :=
  (hyperfilter ℕ).eventually_or.1 (Eventually.of_forall fun n => em (P n))

theorem Uf_not_eventually {P : ℕ → Prop} (h : ¬ ∀ᶠ n in Uf, P n) : ∀ᶠ n in Uf, ¬ P n :=
  (Ultrafilter.eventually_not (f := hyperfilter ℕ)).2 h

/-- Every sequence in a compact space has a limit along `Uf`. -/
theorem exists_tendsto_Uf {T : Type*} [TopologicalSpace T] [CompactSpace T] (x : ℕ → T) :
    ∃ y, Tendsto x Uf (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map x)
    (by simp)
  exact ⟨y, hy⟩

/-- A strictly increasing sequence of naturals tends to infinity along `Uf`. -/
theorem StrictMono.tendsto_Uf {f : ℕ → ℕ} (hf : StrictMono f) : Tendsto f Uf atTop :=
  hf.tendsto_atTop.mono_left Uf_le_atTop

/-- Sequential ⇒ uniform along the fixed ultrafilter. `D n` are the index sets of the
`n`-th grid (e.g. `ZMod (p n)`), `g n` the grid maps to a first countable space `T`, `Q n` the
property to be excluded (e.g. "more than `εp` exits"). If every sequence `d` with `g n (d n) → x₀`
along `Uf` has `¬ Q n (d n)` `Uf`-eventually, then one neighbourhood `V` of `x₀` works for all points:
`Uf`-eventually, every `x` with `g n x ∈ V` has `¬ Q n x`. -/
theorem uniform_of_seq {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] {x₀ : T}
    {D : ℕ → Type*} [∀ n, Inhabited (D n)] (g : ∀ n, D n → T) (Q : ∀ n, D n → Prop)
    (h : ∀ d : ∀ n, D n, Tendsto (fun n => g n (d n)) Uf (𝓝 x₀) → ∀ᶠ n in Uf, ¬ Q n (d n)) :
    ∃ V ∈ 𝓝 x₀, ∀ᶠ n in Uf, ∀ x, g n x ∈ V → ¬ Q n x := by
  classical
  obtain ⟨u, hu⟩ := (𝓝 x₀).exists_antitone_basis
  by_contra hcon
  push Not at hcon
  -- `S k`: the indices at which the `k`-th basic neighbourhood fails.
  set S : ℕ → Set ℕ := fun k => {n | ∃ x, g n x ∈ u k ∧ Q n x} with hS
  have hSU : ∀ k, ∀ᶠ n in Uf, n ∈ S k := by
    intro k
    filter_upwards [hcon (u k) (hu.1.mem_of_mem trivial)] with n hn
    exact hn
  have hSanti : ∀ {j k}, j ≤ k → ∀ n, n ∈ S k → n ∈ S j := by
    rintro j k hjk n ⟨x, hx, hq⟩
    exact ⟨x, hu.antitone hjk hx, hq⟩
  -- `κ n`: the largest `k ≤ n` with `n ∈ S k`.
  set κ : ℕ → ℕ := fun n => Nat.findGreatest (fun k => n ∈ S k) n with hκ
  let d : ∀ n, D n := fun n => if hn : n ∈ S (κ n) then Classical.choose hn else default
  have hd : ∀ n, n ∈ S 0 → g n (d n) ∈ u (κ n) ∧ Q n (d n) := by
    intro n hn0
    have hn : n ∈ S (κ n) := Nat.findGreatest_spec (P := fun k => n ∈ S k) (Nat.zero_le n) hn0
    simp only [d]; rw [dif_pos hn]
    exact Classical.choose_spec hn
  have htend : Tendsto (fun n => g n (d n)) Uf (𝓝 x₀) := by
    rw [hu.1.tendsto_right_iff]
    intro K _
    filter_upwards [hSU K, hSU 0, eventually_ge_Uf K] with n hnK hn0 hKn
    have hle : K ≤ κ n := Nat.le_findGreatest (P := fun k => n ∈ S k) hKn hnK
    exact hu.antitone hle (hd n hn0).1
  have hfalse : ∀ᶠ n in Uf, False := by
    filter_upwards [h d htend, hSU 0] with n hn hn0
    exact hn (hd n hn0).2
  exact (Filter.eventually_false_iff_eq_bot.1 hfalse ▸ (inferInstance : (Uf).NeBot)).ne rfl

/-- Diagonal along `Uf`: if each condition `P k` holds `Uf`-eventually, there is an index function
`κ → ∞` along `Uf` such that `Uf`-eventually all `P j n` with `j ≤ κ n` hold. -/
theorem exists_diag (P : ℕ → ℕ → Prop) (hP : ∀ k, ∀ᶠ n in Uf, P k n) :
    ∃ κ : ℕ → ℕ, (∀ K, ∀ᶠ n in Uf, K ≤ κ n) ∧ ∀ᶠ n in Uf, ∀ j ≤ κ n, P j n := by
  classical
  have hall : ∀ K, ∀ᶠ n in Uf, ∀ j ≤ K, P j n := by
    intro K
    induction K with
    | zero => filter_upwards [hP 0] with n hn j hj; rwa [Nat.le_zero.1 hj]
    | succ K ih =>
      filter_upwards [ih, hP (K + 1)] with n hn hK j hj
      rcases Nat.lt_or_eq_of_le hj with h | h
      · exact hn j (Nat.lt_succ_iff.1 h)
      · exact h ▸ hK
  refine ⟨fun n => Nat.findGreatest (fun k => ∀ j ≤ k, P j n) n, fun K => ?_, ?_⟩
  · filter_upwards [hall K, eventually_ge_Uf K] with n hn hKn
    exact Nat.le_findGreatest (P := fun k => ∀ j ≤ k, P j n) hKn hn
  · filter_upwards [hall 0] with n hn
    exact Nat.findGreatest_spec (P := fun k => ∀ j ≤ k, P j n) (Nat.zero_le n) hn

end BridgePlan

/-!
# Block `Limit`: sizes along the sequence (3.2, LARGEPRIMES l.372–373)

`sizes_tendsto'` follows from one named hypothesis,
`SmallSidesHyp`, which is lowdensity's `Extremal.small_sides`
(`LowDensity/LargePrime/Sizes.lean`, proved there with threshold `p0B ε`) in the low-density library.
-/

open Filter Topology LowDensity

namespace BridgePlan

/-- lowdensity `Extremal.small_sides` (Theorem B of T63-sizes), restated: for every `ε ∈ (0, 1]` and
every large prime, the middle side of a sorted extremal failure has at most `(1 + ε) R` points. -/
def SmallSidesHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    ∀ A B C : Finset (ZMod p), Extremal A B C → A.card ≤ B.card → B.card ≤ C.card →
      (B.card : ℝ) ≤ (1 + ε) * ((trioR A B C : ℝ) + 3)

theorem delta_nonneg' {p : ℕ} [Fact p.Prime] (r : ℤ) (X Y Z : Finset (ZMod p)) :
    0 ≤ delta r X Y Z := by
  unfold delta; split_ifs <;> norm_num

/-- `R ≤ a`: the smallest side has at least `R = r + 3` points (admissibility). -/
theorem FailSeq.R_le_A (F : FailSeq) (n : ℕ) : F.r n + 3 ≤ ((F.A n).card : ℤ) := by
  have := F.fact n
  have h := (F.extremal n).bad.1
  obtain ⟨-, -, -, -, cA, -, -⟩ := h
  have := delta_nonneg' (trioR (F.A n) (F.B n) (F.C n)) (F.A n) (F.B n) (F.C n)
  simp only [FailSeq.r]; linarith

theorem FailSeq.p_pos (F : FailSeq) (n : ℕ) : (0 : ℝ) < F.p n := by
  exact_mod_cast (F.fact n).out.pos

theorem FailSeq.p_eq (F : FailSeq) (n : ℕ) :
    (F.p n : ℝ) = (F.r n : ℝ) + (F.A n).card + (F.B n).card + (F.C n).card := by
  simp only [FailSeq.r, trioR]; push_cast; ring

theorem FailSeq.tendsto_p (F : FailSeq) : Tendsto (fun n => (F.p n : ℝ)) Uf atTop :=
  tendsto_natCast_atTop_atTop.comp (StrictMono.tendsto_Uf F.mono)

/-- The statement of `sizes_tendsto`, from lowdensity's `small_sides`. -/
theorem sizes_tendsto' (hSS : SmallSidesHyp) (F : FailSeq) (α : ℝ)
    (hα : Tendsto (fun n => ((F.r n : ℝ) + 3) / F.p n) Uf (𝓝 α)) :
    Tendsto (fun n => ((F.A n).card : ℝ) / F.p n) Uf (𝓝 α) ∧
    Tendsto (fun n => ((F.B n).card : ℝ) / F.p n) Uf (𝓝 α) ∧
    Tendsto (fun n => ((F.C n).card : ℝ) / F.p n) Uf (𝓝 (1 - 3 * α)) := by
  set R : ℕ → ℝ := fun n => (F.r n : ℝ) + 3 with hRdef
  have hp := F.p_pos
  have hRA : ∀ n, R n ≤ (F.A n).card := fun n => by
    have := F.R_le_A n; simp only [hRdef]; exact_mod_cast this
  have hAB : ∀ n, ((F.A n).card : ℝ) ≤ (F.B n).card := fun n => by exact_mod_cast F.sortedAB n
  have hAp : ∀ n, ((F.A n).card : ℝ) ≤ F.p n := fun n => by
    have := F.fact n
    have := Finset.card_le_univ (F.A n)
    rw [ZMod.card] at this
    exact_mod_cast this
  -- the middle side is `R + o(p)`; hence so is the smallest
  have key : ∀ X : ℕ → ℝ, (∀ n, R n ≤ X n) → (∀ n, X n ≤ (F.B n).card) →
      Tendsto (fun n => X n / F.p n - R n / F.p n) Uf (𝓝 0) := by
    intro X hlo hhi
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨P, hP⟩ := hSS (min (e / 2) 1) (lt_min (by linarith) one_pos) (min_le_right _ _)
    filter_upwards [(StrictMono.tendsto_Uf F.mono) (eventually_ge_atTop P)] with n hn
    have := F.fact n
    have hb := hP (F.p n) hn (F.A n) (F.B n) (F.C n) (F.extremal n) (F.sortedAB n) (F.sortedBC n)
    have hRp : R n ≤ F.p n := (hRA n).trans (hAp n)
    set ε := min (e / 2) 1
    have hε : ε ≤ e / 2 := min_le_left _ _
    have hε0 : 0 < ε := lt_min (by linarith) one_pos
    have h1 : 0 ≤ X n - R n := by linarith [hlo n]
    have h2 : X n - R n ≤ ε * F.p n := by
      have : X n - R n ≤ ε * R n := by
        have h4 := hhi n
        have h5 : ((trioR (F.A n) (F.B n) (F.C n) : ℤ) : ℝ) = F.r n := rfl
        simp only [hRdef] at h4 ⊢; rw [h5] at hb; linarith
      nlinarith
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_of_nonneg (div_nonneg h1 (hp n).le),
      div_lt_iff₀ (hp n)]
    nlinarith [hp n]
  have hA : Tendsto (fun n => ((F.A n).card : ℝ) / F.p n) Uf (𝓝 α) := by
    have := (key _ hRA hAB).add hα
    simp only [hRdef, sub_add_cancel, zero_add] at this
    exact this
  have hB : Tendsto (fun n => ((F.B n).card : ℝ) / F.p n) Uf (𝓝 α) := by
    have := (key _ (fun n => (hRA n).trans (hAB n)) (fun n => le_rfl)).add hα
    simp only [hRdef, sub_add_cancel, zero_add] at this
    exact this
  refine ⟨hA, hB, ?_⟩
  have h3 : Tendsto (fun n => (3 : ℝ) / F.p n) Uf (𝓝 0) := tendsto_const_nhds.div_atTop F.tendsto_p
  have hC : ∀ n, ((F.C n).card : ℝ) / F.p n =
      1 - ((F.r n : ℝ) + 3) / F.p n + 3 / F.p n - ((F.A n).card : ℝ) / F.p n -
        ((F.B n).card : ℝ) / F.p n := by
    intro n
    have := F.p_eq n
    field_simp [(hp n).ne']
    linarith
  simp only [hC]
  have := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hα).add h3).sub hA).sub hB
  convert this using 2
  ring

end BridgePlan

/-!
# Block `Limit`: the uniform exit lemma (COMPACTCORE l.30, LARGEPRIMES l.377)

The sequential exit lemma 3.2 (`small_shift_exits`: shifts with `φ_n(d_n) → 0` along `Uf` have `o(p)`
exits) implies the uniform form used by strong approximation: for every `ε > 0` there is a
neighbourhood `V` of `0` in `Amb` such that, `Uf`-eventually, every shift whose image lies in `V` has at
most `ε p` exits. The hypothesis `hseq` is exactly the conclusion of `small_shift_exits` (for one
side).
-/

open Filter Topology LowDensity

namespace BridgePlan

instance (n : ℕ) (F : FailSeq) : Inhabited (ZMod (F.p n)) := ⟨0⟩

/-- **Uniform exit lemma**: sequential ⇒ uniform. -/
theorem exits_uniform (F : FailSeq) (L : LimitGroup F) (i : Fin 3)
    (hseq : ∀ d : (n : ℕ) → ZMod (F.p n), Tendsto (fun n => L.φ n (d n)) Uf (𝓝 0) →
      LittleO (fun n => (@exits (F.p n) (F.fact n) (F.X i n) (d n) : ℝ)) (fun n => (F.p n : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (0 : Amb), ∀ᶠ n in Uf, ∀ x : ZMod (F.p n), L.φ n x ∈ V →
      (@exits (F.p n) (F.fact n) (F.X i n) x : ℝ) ≤ ε * F.p n := by
  have := uniform_of_seq (x₀ := (0 : Amb)) (D := fun n => ZMod (F.p n)) (fun n x => L.φ n x)
    (fun n x => ε * F.p n < (@exits (F.p n) (F.fact n) (F.X i n) x : ℝ)) (fun d hd => by
      filter_upwards [hseq d hd ε hε] with n hn
      rw [abs_of_nonneg (Nat.cast_nonneg _)] at hn
      exact not_lt.2 hn)
  obtain ⟨V, hV, hev⟩ := this
  exact ⟨V, hV, hev.mono fun n hn x hx => not_lt.1 (hn x hx)⟩

/-- The same for the three sides at once. -/
theorem exits_uniform_all (F : FailSeq) (L : LimitGroup F)
    (hseq : ∀ i : Fin 3, ∀ d : (n : ℕ) → ZMod (F.p n), Tendsto (fun n => L.φ n (d n)) Uf (𝓝 0) →
      LittleO (fun n => (@exits (F.p n) (F.fact n) (F.X i n) (d n) : ℝ)) (fun n => (F.p n : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (0 : Amb), ∀ᶠ n in Uf, ∀ i : Fin 3, ∀ x : ZMod (F.p n), L.φ n x ∈ V →
      (@exits (F.p n) (F.fact n) (F.X i n) x : ℝ) ≤ ε * F.p n := by
  obtain ⟨V0, h0, e0⟩ := exits_uniform F L 0 (hseq 0) ε hε
  obtain ⟨V1, h1, e1⟩ := exits_uniform F L 1 (hseq 1) ε hε
  obtain ⟨V2, h2, e2⟩ := exits_uniform F L 2 (hseq 2) ε hε
  refine ⟨V0 ∩ V1 ∩ V2, inter_mem (inter_mem h0 h1) h2, ?_⟩
  filter_upwards [e0, e1, e2] with n n0 n1 n2 i x hx
  fin_cases i
  · exact n0 x hx.1.1
  · exact n1 x hx.1.2
  · exact n2 x hx.2

end BridgePlan

/-!
# Block `Limit`: limit sets along `Uf` and connectedness of the limit group (3.0, G5)

`limSet S` is the set of points every neighbourhood of which meets `S n` for `Uf`-almost all `n`
(Kuratowski limit along the fixed ultrafilter). For grid images `S n = range (φ n)` of homomorphisms
it is a closed subgroup (`limSubgroup`), the grids converge to it in the Hausdorff sense
(`eventually_subset_of_limSet`) and are dense in it (`limSet_dense`) — the fields `hausdorff`,
`dense` of `LimitGroup`.

**Connectedness without Smith normal form.** If the grids are `ℤ/p_n` (prime) and some
nonzero `d_n` has `φ_n(d_n) → 0`, the limit set is connected (`isConnected_limSubgroup`): each grid is
the single orbit of `+d_n`, a chain with steps `φ_n(d_n)`, so it cannot jump between two separated
parts of the limit. (The source's route — saturated relation lattices, integer diagonalization,
inverse limits of tori — is not needed.)
-/

open Filter Topology Set
open scoped Pointwise

namespace BridgePlan

theorem Uf_false (h : ∀ᶠ _n in Uf, False) : False :=
  (Filter.eventually_false_iff_eq_bot.1 h ▸ (inferInstance : (Uf).NeBot)).ne rfl

section General

variable {T : Type*} [TopologicalSpace T]

/-- The limit set of a sequence of sets along `Uf`. -/
def limSet (S : ℕ → Set T) : Set T := {v | ∀ U ∈ 𝓝 v, ∀ᶠ n in Uf, (U ∩ S n).Nonempty}

theorem isClosed_limSet (S : ℕ → Set T) : IsClosed (limSet S) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro v hv
  simp only [limSet, mem_compl_iff, mem_ofPred_eq] at hv
  push Not at hv
  obtain ⟨U, hU, hne⟩ := hv
  obtain ⟨W, hWU, hWo, hvW⟩ := mem_nhds_iff.1 hU
  refine ⟨W, fun w hw hwG => Uf_false ?_, hWo, hvW⟩
  filter_upwards [hwG W (hWo.mem_nhds hw), hne] with n hn hn'
  obtain ⟨y, hyW, hyS⟩ := hn
  have : y ∈ U ∩ S n := ⟨hWU hyW, hyS⟩
  rw [hn'] at this
  exact this

theorem limSet_dense (S : ℕ → Set T) {U : Set T} (hU : IsOpen U) (h : (U ∩ limSet S).Nonempty) :
    ∀ᶠ n in Uf, (U ∩ S n).Nonempty := by
  obtain ⟨v, hvU, hv⟩ := h
  exact hv U (hU.mem_nhds hvU)

/-- Hausdorff convergence: `Uf`-eventually the sets lie in any open neighbourhood of the limit set. -/
theorem eventually_subset_of_limSet [CompactSpace T] (S : ℕ → Set T) {U : Set T} (hU : IsOpen U)
    (h : limSet S ⊆ U) : ∀ᶠ n in Uf, S n ⊆ U := by
  have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
  have key : ∀ᶠ n in Uf, ∀ x ∈ Uᶜ, x ∉ S n := by
    refine hK.induction_on (p := fun K => ∀ᶠ n in Uf, ∀ x ∈ K, x ∉ S n) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n x hx => hx.elim
    · intro s t hst ht
      exact ht.mono fun n hn x hx => hn x (hst hx)
    · intro s t hs ht
      filter_upwards [hs, ht] with n h1 h2 x hx
      rcases hx with hx | hx
      exacts [h1 x hx, h2 x hx]
    · intro x hx
      have hxG : x ∉ limSet S := fun h' => hx (h h')
      simp only [limSet, mem_ofPred_eq] at hxG
      push Not at hxG
      obtain ⟨W, hW, hne⟩ := hxG
      refine ⟨W, mem_nhdsWithin_of_mem_nhds hW, ?_⟩
      filter_upwards [hne] with n hn y hy hyS
      have : y ∈ W ∩ S n := ⟨hy, hyS⟩
      rw [hn] at this
      exact this
  filter_upwards [key] with n hn x hx
  by_contra hxU
  exact hn x hxU hx

end General

section Group

variable {G : Type*} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]

/-- The limit set of the images of homomorphisms is a subgroup. -/
def limSubgroup {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] (φ : ∀ n, H n →+ G) : AddSubgroup G where
  carrier := limSet (fun n => Set.range (φ n))
  zero_mem' := fun U hU => Eventually.of_forall fun n => ⟨0, mem_of_mem_nhds hU, 0, map_zero _⟩
  add_mem' := by
    intro a b ha hb U hU
    have hc : Tendsto (fun q : G × G => q.1 + q.2) (𝓝 (a, b)) (𝓝 (a + b)) :=
      continuous_add.tendsto _
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 (hc hU)
    filter_upwards [ha V hV, hb W hW] with n ⟨x, hxV, i, hi⟩ ⟨y, hyW, j, hj⟩
    refine ⟨φ n (i + j), ?_, i + j, rfl⟩
    rw [map_add, hi, hj]
    exact hVW (mk_mem_prod hxV hyW)
  neg_mem' := by
    intro a ha U hU
    have hc : (fun x : G => -x) ⁻¹' U ∈ 𝓝 a := by
      have := (continuous_neg.tendsto a) (by simpa using hU)
      exact this
    filter_upwards [ha _ hc] with n ⟨x, hxU, i, hi⟩
    refine ⟨φ n (-i), ?_, -i, rfl⟩
    rw [map_neg, hi]
    exact hxU

theorem coe_limSubgroup {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] (φ : ∀ n, H n →+ G) :
    (limSubgroup φ : Set G) = limSet (fun n => Set.range (φ n)) := rfl

/-- A subset of `ℤ/p` (p prime) stable under `+d`, `d ≠ 0`, and nonempty, is everything. -/
theorem eq_univ_of_add_mem {p : ℕ} [Fact p.Prime] {A : Set (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hA : ∀ x ∈ A, x + d ∈ A) {x₀ : ZMod p} (hx₀ : x₀ ∈ A) (z : ZMod p) : z ∈ A := by
  have hk : ∀ k : ℕ, x₀ + k • d ∈ A := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih => rw [succ_nsmul, ← add_assoc]; exact hA _ ih
  have e : ((z - x₀) * d⁻¹).val • d = z - x₀ := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  have := hk ((z - x₀) * d⁻¹).val
  rwa [e, add_sub_cancel] at this

/-- **Connectedness of the limit group (G5).** -/
theorem isConnected_limSubgroup [CompactSpace G] {p : ℕ → ℕ} [hp : ∀ n, Fact (p n).Prime]
    (φ : ∀ n, ZMod (p n) →+ G) (d : ∀ n, ZMod (p n)) (hd0 : ∀ᶠ n in Uf, d n ≠ 0)
    (hd : Tendsto (fun n => φ n (d n)) Uf (𝓝 0)) : IsConnected (limSubgroup φ : Set G) := by
  set L := (limSubgroup φ : Set G) with hLdef
  have hLc : IsClosed L := isClosed_limSet _
  refine ⟨⟨0, (limSubgroup φ).zero_mem⟩, ?_⟩
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub hne hne'
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  set P := L ∩ t
  set Q := L ∩ t'
  have hPc : IsCompact P := (hLc.inter ht).isCompact
  have hQc : IsClosed Q := hLc.inter ht'
  have hPQ : P ⊆ Qᶜ := by
    intro x hxP hxQ
    have : x ∈ L ∩ (t ∩ t') := ⟨hxP.1, hxP.2, hxQ.2⟩
    rw [hempty] at this; exact this
  -- a neighbourhood `V` of `0` with `a + b - c ∈ W` for `a, b, c ∈ V`, where `P + W ⊆ Qᶜ`
  obtain ⟨W, hW, hPW⟩ := compact_open_separated_add_right hPc hQc.isOpen_compl hPQ
  obtain ⟨V₁, hV₁, h₁⟩ := exists_nhds_zero_half hW
  obtain ⟨V₂, hV₂, h₂⟩ := exists_nhds_zero_half hV₁
  have hV₃ : (fun x : G => -x) ⁻¹' V₁ ∈ 𝓝 (0 : G) :=
    (continuous_neg.tendsto (0 : G)) (by simpa using hV₁)
  set V := V₂ ∩ (fun x : G => -x) ⁻¹' V₁
  have hV : V ∈ 𝓝 (0 : G) := inter_mem hV₂ hV₃
  have habc : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a + b - c ∈ W := by
    intro a ha b hb c hc
    rw [sub_eq_add_neg]
    exact h₁ _ (h₂ a ha.1 b hb.1) _ hc.2
  set V' := interior V
  have hV'o : IsOpen V' := isOpen_interior
  have h0V' : (0 : G) ∈ V' := mem_interior_iff_mem_nhds.2 hV
  have hV'V : V' ⊆ V := interior_subset
  -- the two open thickenings are disjoint and cover `L`
  set OP := P + V'
  set OQ := Q + V'
  have hOP : IsOpen OP := hV'o.add_left
  have hOQ : IsOpen OQ := hV'o.add_left
  have key : ∀ q ∈ Q, ∀ x ∈ P, ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, q + c ≠ x + (a + b) := by
    intro q hq x hx a ha b hb c hc h
    have : q = x + (a + b - c) := by rw [← sub_eq_iff_eq_add.2 h.symm]; abel
    exact hPW (Set.add_mem_add hx (habc a ha b hb c hc)) (this ▸ hq)
  have hdisj : ∀ z, z ∈ OP → z ∉ OQ := by
    rintro z ⟨x, hx, a, ha, rfl⟩ ⟨q, hq, c, hc, h⟩
    exact key q hq x hx a (hV'V ha) 0 (mem_of_mem_nhds hV) c (hV'V hc) (by rw [add_zero]; exact h)
  have hcover : L ⊆ OP ∪ OQ := by
    intro z hz
    rcases hsub hz with h | h
    · exact Or.inl ⟨z, ⟨hz, h⟩, 0, h0V', add_zero z⟩
    · exact Or.inr ⟨z, ⟨hz, h⟩, 0, h0V', add_zero z⟩
  obtain ⟨x₁, hx₁L, hx₁t⟩ := hne
  obtain ⟨x₂, hx₂L, hx₂t⟩ := hne'
  have eP := limSet_dense _ hOP ⟨x₁, ⟨x₁, ⟨hx₁L, hx₁t⟩, 0, h0V', add_zero _⟩, hx₁L⟩
  have eQ := limSet_dense _ hOQ ⟨x₂, ⟨x₂, ⟨hx₂L, hx₂t⟩, 0, h0V', add_zero _⟩, hx₂L⟩
  have eS := eventually_subset_of_limSet (fun n => Set.range (φ n)) (hOP.union hOQ) hcover
  have ed := hd (hV'o.mem_nhds h0V')
  have hfalse : ∀ᶠ n in Uf, False := by
    filter_upwards [eP, eQ, eS, ed, hd0] with n hnP hnQ hnS hnd hn0
    obtain ⟨_, hzP, i, rfl⟩ := hnP
    obtain ⟨_, hzQ, j, rfl⟩ := hnQ
    set A : Set (ZMod (p n)) := {x | φ n x ∈ OP}
    have hjA : j ∉ A := fun h => hdisj _ h hzQ
    -- `A` is not stable under `+ d n`
    have : ¬ ∀ x ∈ A, x + d n ∈ A := fun hst => hjA (eq_univ_of_add_mem hn0 hst hzP j)
    push Not at this
    obtain ⟨x, hxA, hxd⟩ := this
    have hin := hnS ⟨x + d n, rfl⟩
    rcases hin with h | h
    · exact hxd h
    · obtain ⟨q, hq, c, hc, hqc⟩ := h
      obtain ⟨y, hy, a, ha, hya⟩ := hxA
      simp only at hqc hya
      rw [map_add, ← hya] at hqc
      exact key q hq y hy a (hV'V ha) _ (hV'V hnd) c (hV'V hc) (by rw [hqc, add_assoc])
  exact Uf_false hfalse

end Group

end BridgePlan
