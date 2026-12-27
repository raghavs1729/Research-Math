import P.Bridge.Reduce.L9Grid

/-!
# Block `Reduce`, layer `L10Window`: 5.7–5.8, Steps 3–4 (the double limit and the windows)

Lines `v_j` (`‖v_j‖ → ∞`, Step 1 for every `j`) and primes `p_n` are taken to the limit along the
ultrafilter `V2` on pairs (`j` along the hyperfilter, then `n` along `Uf`), replacing the paper's
diagonal sequence. `window_of_arcs`: if, eventually along `V2`, one frequency `w` from a fixed finite
set realizes the multipliers `m_{j,n}` of the solved trios (`w · P_{v_j} ψ_n(a) = m a / p`) and maps
the constrained sides `E_{i,(j,n)}` into arcs of length `2α + 1/(j+1)`, then `w ≠ 0` and `w` maps
every constrained core into a window of length `2α`.
-/

open MeasureTheory Set Filter Topology LowDensity
open scoped ENNReal

namespace BridgePlan.Circ

local notation "𝕋" => UnitAddCircle

open BridgePlan.EditGap (arc isClosed_arc arc_mono not_mem_arc_thicken)
open BridgePlan.Torus.G10 (ex ex_add ex_zero norm_ex ex_injective continuous_ex)

variable {F : FailSeq} {d : ℕ}

/-- The primality instances of a failure sequence, as local instances. -/
local instance FailSeq.instFactWin (F : FailSeq) (n : ℕ) : Fact (F.p n).Prime := F.fact n

/-- The ultrafilter on pairs: `j` along the hyperfilter, then `n` along the hyperfilter. -/
noncomputable def V2 : Ultrafilter (ℕ × ℕ) :=
  (hyperfilter ℕ).bind fun j => (hyperfilter ℕ).map (Prod.mk j)

lemma eventually_V2 {P : ℕ × ℕ → Prop} :
    (∀ᶠ q in (V2 : Filter (ℕ × ℕ)), P q) ↔ ∀ᶠ j in Uf, ∀ᶠ n in Uf, P (j, n) := Iff.rfl

lemma eventually_ge_Uf (R : ℕ) : ∀ᶠ j : ℕ in Uf, R ≤ j :=
  (eventually_ge_atTop R).filter_mono (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

lemma tendsto_inv_succ_Uf : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) Uf (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

namespace CircData

variable (D : CircData F d)

/-- A sequence of lines and sections given by Step 1, with the limit of the points `z_i = t_i c`. -/
structure LineSeq where
  v : ℕ → Fin d → ℤ
  c : ℕ → Fin d → ℤ
  t : ℕ → Fin 3 → 𝕋
  hvc : ∀ j, idot (v j) (c j) = 1
  large : ∀ j : ℕ, ∃ i, (j : ℤ) < |v j i|
  ht : ∀ j, t j 0 + t j 1 + t j 2 = 0
  good : ∀ j, Good (fun i => secF (v j) (c j) (D.O i) (t j i) - D.ρ i)
  small : ∀ j i, |secF (v j) (c j) (D.O i) (t j i) - D.ρ i| ≤ D.α / (8 * ((j : ℝ) + 1))
  zs : Fin 3 → Td d
  tend : Tendsto (fun j i => emb (c j) (t j i)) Uf (𝓝 zs)

/-- The conclusion of Steps 2 and 4 at `(j, n)`: the frequency `w` realizes a nonzero multiplier
on the grid `P_{v_j} ψ_n`, and maps the constrained sides into arcs starting at `s i`. -/
def ArcP (L : D.LineSeq) (j n : ℕ) (w : Fin d → ℤ) (s : Fin 3 → ℝ) : Prop :=
  (∃ m : ZMod (F.p n), m ≠ 0 ∧
      ∀ a, dot w (pv (L.v j) (L.c j) (D.ψ n a)) = ZMod.toAddCircle (m * a)) ∧
    (∀ i, s i ∈ Icc (0 : ℝ) 1) ∧
    ∀ i, Constrained D.α i → ∀ a, secMap (L.v j) (L.c j) (L.t j i, D.ψ n a) ∈ D.O i →
      dot w (pv (L.v j) (L.c j) (D.ψ n a)) ∈ arc (s i) (2 * D.α + 1 / ((j : ℝ) + 1))

open Classical in
/-- **Steps 3–4, the limit**: arcs along `V2` give windows for a nonzero integer vector. -/
theorem window_of_arcs (L : D.LineSeq) (K : Finset (Fin d → ℤ))
    (hP : ∀ᶠ j in Uf, ∀ᶠ n in Uf, ∃ w ∈ K, ∃ s, D.ArcP L j n w s) :
    ∃ w : Fin d → ℤ, w ≠ 0 ∧
      ∀ i, Constrained D.α i → InWindow (dot w '' closure (D.O i)) (2 * D.α) := by
  have hα := D.α_range
  set A : Set (ℕ × ℕ) := {q | ∃ w ∈ K, ∃ s, D.ArcP L q.1 q.2 w s}
  have hA : A ∈ (V2 : Filter (ℕ × ℕ)) := hP
  let W : ℕ × ℕ → Fin d → ℤ := fun q => if h : q ∈ A then h.choose else 0
  let Sf : ℕ × ℕ → Fin 3 → ℝ := fun q => if h : q ∈ A then h.choose_spec.2.choose else 0
  have hWS : ∀ q ∈ A, W q ∈ K ∧ D.ArcP L q.1 q.2 (W q) (Sf q) := fun q hq => by
    simp only [W, Sf, hq, ↓reduceDIte]
    exact ⟨hq.choose_spec.1, hq.choose_spec.2.choose_spec⟩
  -- the frequency is eventually constant
  have hU : (⋃ k ∈ (K : Set (Fin d → ℤ)), {q | q ∈ A ∧ W q = k}) ∈ (V2 : Filter (ℕ × ℕ)) :=
    mem_of_superset hA fun q hq => mem_biUnion (hWS q hq).1 ⟨hq, rfl⟩
  obtain ⟨w₀, -, hw₀⟩ := (Ultrafilter.finite_biUnion_mem_iff K.finite_toSet).1 hU
  -- limits of the arc starts
  have hlim : ∀ i, ∃ s₀ ∈ Icc (0 : ℝ) 1, Tendsto (fun q => Sf q i) (V2 : Filter (ℕ × ℕ)) (𝓝 s₀) :=
    fun i => isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map (fun q => Sf q i) V2)
      (by rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
          exact mem_of_superset hA fun q hq => (hWS q hq).2.2.1 i)
  choose s₀ hs₀mem hs₀ using hlim
  -- `w₀ ≠ 0`
  have hw0 : w₀ ≠ 0 := by
    obtain ⟨q, hqA, hqW⟩ := (V2 : Filter (ℕ × ℕ)).nonempty_of_mem hw₀
    obtain ⟨⟨m, hm, hreal⟩, -⟩ := (hWS q hqA).2
    rintro rfl
    have h1 := hreal m⁻¹
    rw [hqW, mul_inv_cancel₀ hm] at h1
    have h2 : (1 : ZMod (F.p q.2)) = 0 := by
      apply ZMod.toAddCircle_injective
      rw [← h1, map_zero]
      simp [dot_apply]
    exact one_ne_zero h2
  refine ⟨w₀, hw0, fun i hi => ?_⟩
  -- the main claim on the open core
  have hclaim : ∀ x ∈ D.O i, dot w₀ (x - L.zs i) ∈ arc (s₀ i) (2 * D.α) := by
    intro x hx
    by_contra hy
    obtain ⟨δ, hδ, hyδ⟩ := not_mem_arc_thicken (by linarith) (by linarith) hy
    have hO : D.O i ∈ 𝓝 (L.zs i + (x - L.zs i)) := by
      rw [add_sub_cancel]; exact (D.isOpen i).mem_nhds hx
    obtain ⟨Nz, hNz, Ny, hNy, hsub⟩ : ∃ Nz ∈ 𝓝 (L.zs i), ∃ Ny ∈ 𝓝 (x - L.zs i),
        ∀ a ∈ Nz, ∀ b ∈ Ny, a + b ∈ D.O i := by
      have := (continuous_add.continuousAt (x := (L.zs i, x - L.zs i))).preimage_mem_nhds hO
      rw [nhds_prod_eq] at this
      obtain ⟨Nz, hNz, Ny, hNy, h⟩ := Filter.mem_prod_iff.1 this
      exact ⟨Nz, hNz, Ny, hNy, fun a ha b hb => h (mk_mem_prod ha hb)⟩
    obtain ⟨B, hBsub, hBo, hxB⟩ := mem_nhds_iff.1 (inter_mem hNy
      (((isClosed_arc _ _).isOpen_compl.preimage (dot w₀).continuous).mem_nhds hyδ))
    have hBpos : 0 < (volume B).toReal :=
      ENNReal.toReal_pos (hBo.measure_pos volume ⟨_, hxB⟩).ne' (measure_ne_top _ _)
    obtain ⟨R, hR⟩ := secF_ge hBo (half_pos hBpos)
    -- conditions in `j`
    have hj2 : ∀ᶠ j in Uf, emb (L.c j) (L.t j i) ∈ Nz :=
      ((continuous_apply i).tendsto _ |>.comp L.tend) hNz
    have hj3 : ∀ᶠ j : ℕ in Uf, 1 / ((j : ℝ) + 1) < δ / 2 :=
      tendsto_inv_succ_Uf.eventually (gt_mem_nhds (half_pos hδ))
    -- a grid point in `B`
    have hgrid : ∀ᶠ j in Uf, ∀ᶠ n in Uf, ∃ a, secMap (L.v j) (L.c j) (0, D.ψ n a) ∈ B := by
      filter_upwards [eventually_ge_Uf R] with j hj
      obtain ⟨i₀, hi₀⟩ := L.large j
      have hsec := hR (L.v j) (L.c j) (L.hvc j) ⟨i₀, lt_of_le_of_lt (by exact_mod_cast hj) hi₀⟩ 0
      have hev := D.grid_open_ge (hBo.preimage (continuous_secMap_t (L.v j) (L.c j) 0))
        (half_pos (half_pos hBpos))
      filter_upwards [hev] with n hn
      have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
      have hcount : (0 : ℝ) < ((Finset.univ.filter fun a =>
          D.ψ n a ∈ (fun y => secMap (L.v j) (L.c j) (0, y)) ⁻¹' B).card : ℝ) := by
        have h1 : (volume ((fun y => secMap (L.v j) (L.c j) (0, y)) ⁻¹' B)).toReal =
            secF (L.v j) (L.c j) B 0 := rfl
        have h2 : 0 < ((F.p n : ℝ))⁻¹ * ((Finset.univ.filter fun a =>
            D.ψ n a ∈ (fun y => secMap (L.v j) (L.c j) (0, y)) ⁻¹' B).card : ℝ) := by
          linarith
        exact pos_of_mul_pos_right h2 (inv_nonneg.2 hp.le)
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by exact_mod_cast hcount)
      exact ⟨a, (Finset.mem_filter.1 ha).2⟩
    have hall : ∀ᶠ q in (V2 : Filter (ℕ × ℕ)), (q ∈ A ∧ W q = w₀) ∧ |Sf q i - s₀ i| < δ / 2 ∧
        emb (L.c q.1) (L.t q.1 i) ∈ Nz ∧ 1 / ((q.1 : ℝ) + 1) < δ / 2 ∧
        ∃ a, secMap (L.v q.1) (L.c q.1) (0, D.ψ q.2 a) ∈ B := by
      have hw₀' : ∀ᶠ q in (V2 : Filter (ℕ × ℕ)), q ∈ A ∧ W q = w₀ := hw₀
      have hs' : ∀ᶠ q in (V2 : Filter (ℕ × ℕ)), |Sf q i - s₀ i| < δ / 2 :=
        ((hs₀ i).eventually (Metric.ball_mem_nhds _ (half_pos hδ))).mono fun q hq => by
          rwa [Real.dist_eq] at hq
      have hj' : ∀ᶠ q in (V2 : Filter (ℕ × ℕ)), emb (L.c q.1) (L.t q.1 i) ∈ Nz ∧
          1 / ((q.1 : ℝ) + 1) < δ / 2 ∧ ∃ a, secMap (L.v q.1) (L.c q.1) (0, D.ψ q.2 a) ∈ B :=
        eventually_V2.2 ((hj2.and (hj3.and hgrid)).mono fun j hj =>
          hj.2.2.mono fun n hn => ⟨hj.1, hj.2.1, hn⟩)
      filter_upwards [hw₀', hs', hj'] with q h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨⟨j, n⟩, ⟨hqA, hqW⟩, hS, hz, hjδ, a, ha⟩ := (V2 : Filter (ℕ × ℕ)).nonempty_of_mem hall
    simp only at hS hz hjδ ha
    have hpa : pv (L.v j) (L.c j) (D.ψ n a) ∈ B := by
      have := secMap_eq (L.v j) (L.c j) 0 (D.ψ n a)
      rw [map_zero, zero_add] at this
      rwa [← this]
    have hmem : secMap (L.v j) (L.c j) (L.t j i, D.ψ n a) ∈ D.O i := by
      rw [secMap_eq]; exact hsub _ hz _ (hBsub hpa).1
    have harc := (hWS (j, n) hqA).2.2.2 i hi a hmem
    simp only [hqW] at harc
    apply (hBsub hpa).2
    refine arc_mono ?_ ?_ harc
    · rw [abs_lt] at hS; linarith [hS.1]
    · rw [abs_lt] at hS; linarith [hS.2]
  -- closure and the window
  have hcl : closure (D.O i) ⊆ (fun x => dot w₀ (x - L.zs i)) ⁻¹' arc (s₀ i) (2 * D.α) :=
    closure_minimal hclaim ((isClosed_arc _ _).preimage
      ((dot w₀).continuous.comp (continuous_id.sub continuous_const)))
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (dot w₀ (L.zs i))
  refine ⟨s₀ i + θ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, hux⟩ := hcl hx
  refine ⟨u + θ, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  have : dot w₀ x = dot w₀ (x - L.zs i) + dot w₀ (L.zs i) := by rw [map_sub]; abel
  have hux' : ((u : ℝ) : 𝕋) = dot w₀ (x - L.zs i) := hux
  rw [this, ← hux', ← hθ, AddCircle.coe_add]

/-- Step 1 for every `j`, and the limit of the points `z_i`. -/
theorem exists_lineSeq (hinf : D.Carriers.Infinite) : Nonempty D.LineSeq := by
  have hα := D.α_range
  have h := fun j : ℕ => D.exists_line hinf (ε := D.α / (8 * ((j : ℝ) + 1)))
    (div_pos (by linarith) (by positivity)) j
  choose v c t hvc hlarge ht hgood hsmall using h
  obtain ⟨zs, -, hzs⟩ := isCompact_univ.ultrafilter_le_nhds
    (Ultrafilter.map (fun j i => emb (c j) (t j i)) (hyperfilter ℕ)) (by simp)
  exact ⟨⟨v, c, t, hvc, hlarge, ht, hgood, hsmall, zs, hzs⟩⟩

open Classical in
/-- **Steps 2 and 4 at `(j, n)`, eventually**: the solved trios, the large Fourier coefficient of
the constrained side `E_0`, and the approximation of `1_{E_0}` by a fixed trigonometric polynomial
give a frequency in a fixed finite set realizing the multiplier, with arcs for the constrained
sides. -/
theorem arcs_eventually (L : D.LineSeq) :
    ∃ K : Finset (Fin d → ℤ), ∀ᶠ j in Uf, ∀ᶠ n in Uf, ∃ w ∈ K, ∃ s, D.ArcP L j n w s := by
  have hα := D.α_range
  have hα0 : 0 < D.α := by linarith
  set ε := D.α ^ 2 / 64 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨ψp, hp0, hp1, hpK, hpint⟩ := exists_cont_above (isClosed_closure (s := D.O 0)) hε
  obtain ⟨ψm, hm0, hm1, hmU, hmint⟩ := exists_cont_below (D.isOpen 0) hε
  have hdiff : ∫ x, (ψp - ψm) x ≤ 2 * ε := by
    show ∫ x, (ψp x - ψm x) ≤ _
    rw [integral_sub (cint ψp) (cint ψm)]
    rw [D.nullFr 0] at hpint
    linarith
  -- the trigonometric polynomial
  set f₀ : C(Td d, ℂ) := ⟨fun y => (ψp (L.zs 0 + y) : ℂ), by fun_prop⟩
  have hmem : f₀ ∈ closure ((Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin d)))) :
      Set C(UnitAddTorus (Fin d), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  obtain ⟨P, hP, hfP⟩ := Metric.mem_closure_iff.1 hmem ε hε
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hP
  have hPapp : ∀ y, (b.sum fun k z => z • UnitAddTorus.mFourier k) y =
      ∑ k ∈ b.support, b k * ex (dot k y) := fun y => by
    simp only [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, mFourier_eq_ex]
  have happrox : ∀ y, ‖(ψp (L.zs 0 + y) : ℂ) - ∑ k ∈ b.support, b k * ex (dot k y)‖ ≤ ε := by
    intro y
    have := (f₀ - b.sum fun k z => z • UnitAddTorus.mFourier k).norm_coe_le_norm y
    rw [← dist_eq_norm] at this
    rw [← hPapp]
    exact le_trans (by simpa [f₀] using this) hfP.le
  refine ⟨b.support.image Neg.neg, ?_⟩
  obtain ⟨R, hR⟩ := sec_uniform (ψp - ψm) hε
  -- uniform continuity of `ψp`
  have huc : ∀ᶠ j in Uf, ∀ y, |ψp (emb (L.c j) (L.t j 0) + y) - ψp (L.zs 0 + y)| ≤ ε := by
    obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous ψp.continuous) ε hε
    have ht0 : Tendsto (fun j => emb (L.c j) (L.t j 0)) Uf (𝓝 (L.zs 0)) :=
      (continuous_apply 0).tendsto _ |>.comp L.tend
    filter_upwards [ht0 (Metric.ball_mem_nhds _ hδ)] with j hj y
    have h1 : dist (emb (L.c j) (L.t j 0) + y) (L.zs 0 + y) < δ := by
      rw [dist_add_right]; exact hj
    exact (hδε h1).le
  have hjs : ∀ᶠ j : ℕ in Uf, D.α / (8 * ((j : ℝ) + 1)) ≤ D.α ^ 2 / 120 := by
    have : Tendsto (fun j : ℕ => D.α / (8 * ((j : ℝ) + 1))) Uf (𝓝 0) := by
      have := (tendsto_inv_succ_Uf.const_mul (D.α / 8))
      simp only [mul_zero] at this
      refine this.congr fun j => ?_
      field_simp
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [eventually_ge_Uf R, huc, hjs] with j hjR hjuc hjε
  set εj := D.α / (8 * ((j : ℝ) + 1)) with hεj
  have hεj0 : 0 < εj := div_pos hα0 (by positivity)
  have hεj1 : 3 * εj ≤ 1 / ((j : ℝ) + 1) := by
    rw [hεj, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  set σ : Fin 3 → ℝ := fun i => secF (L.v j) (L.c j) (D.O i) (L.t j i)
  have hsm : ∀ i, |σ i - D.ρ i| ≤ εj := L.small j
  have hσ : ∀ i, 0 < σ i := fun i => by
    have := abs_le.1 (hsm i); have := D.ρ_ge i
    have : εj ≤ D.α / 8 := by
      rw [hεj]; exact div_le_div_of_nonneg_left hα0.le (by norm_num) (by
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
    linarith
  have hsol := D.exists_solved (L.v j) (L.c j) (L.t j) (L.ht j) (L.good j) hσ hεj0
  set g : C(Td d, ℝ) := (ψp - ψm).comp ⟨_, continuous_secMap_t (L.v j) (L.c j) (L.t j 0)⟩
  have heq := (D.equi g).eventually (gt_mem_nhds (lt_add_of_pos_right (∫ x, g x) hε))
  have hp20 : ∀ᶠ n in Uf, 20 / D.α ^ 2 ≤ (F.p n : ℝ) :=
    (tendsto_p F).eventually (eventually_ge_atTop _)
  filter_upwards [hsol, heq, hp20] with n ⟨dd, hdd, hcov⟩ hn hpn
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast (F.fact n).out.pos
  choose Lf hLf using hcov
  -- the size and length bounds
  have hρs := D.ρ_sum
  have hbound : ∀ i, Constrained D.α i → (Lf i : ℝ) ≤ (2 * D.α + 3 * εj) * F.p n := by
    intro i hi
    have h1 := (hLf i).2.1
    have hρi := D.ρ_of_constrained hi
    have hs0 := abs_le.1 (hsm 0); have hs1 := abs_le.1 (hsm 1); have hs2 := abs_le.1 (hsm 2)
    have hc : 1 - (σ 0 + σ 1 + σ 2) + σ i + εj ≤ 2 * D.α + 3 * εj := by
      have hσi := abs_le.1 (hsm i)
      rcases fin3_cases i with rfl | rfl | rfl
      · simp only [hρi] at hσi ⊢; linarith
      · simp only [hρi] at hσi ⊢; linarith
      · simp only [hρi] at hσi ⊢; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hc hp.le)
  -- the large Fourier coefficient of `E_0`
  have hc0 : Constrained D.α 0 := Or.inl (by decide)
  have hE0 : (D.α - 3 * εj) * F.p n ≤ ((Etrio D (L.v j) (L.c j) (L.t j) n 0).card : ℝ) := by
    have h1 := (hLf 0).2.2
    have := abs_le.1 (hsm 0)
    have hρ0 := D.ρ_of_constrained hc0
    have : D.α - 3 * εj ≤ σ 0 - εj := by rw [hρ0] at this; linarith
    exact le_trans (mul_le_mul_of_nonneg_right this hp.le) h1
  have hchi := EditGap.norm_sum_chi_ge (p := F.p n) hdd hα0 hα.2 (by positivity)
    (by linarith) (hLf 0).1 (hbound 0 hc0) hE0 hpn
  -- the approximation
  have hpt : ∀ a, ‖(if a ∈ Etrio D (L.v j) (L.c j) (L.t j) n 0 then (1 : ℂ) else 0) -
      ∑ k ∈ b.support, b k * ex (dot k (((pv (L.v j) (L.c j)).comp (D.ψ n)) a))‖ ≤
      g (D.ψ n a) + 2 * ε := by
    intro a
    set y := pv (L.v j) (L.c j) (D.ψ n a)
    set x := secMap (L.v j) (L.c j) (L.t j 0, D.ψ n a)
    have hx : x = emb (L.c j) (L.t j 0) + y := secMap_eq _ _ _ _
    have hg : g (D.ψ n a) = ψp x - ψm x := rfl
    have h1 : ‖(if a ∈ Etrio D (L.v j) (L.c j) (L.t j) n 0 then (1 : ℂ) else 0) - ψp x‖ ≤
        ψp x - ψm x := by
      have hmemiff : a ∈ Etrio D (L.v j) (L.c j) (L.t j) n 0 ↔ x ∈ D.O 0 := by
        simp [Etrio, x]
      by_cases hxO : x ∈ D.O 0
      · simp only [hmemiff, hxO, ↓reduceIte]
        rw [hpK x (subset_closure hxO)]; simp [hm1 x]
      · simp only [hmemiff, hxO, ↓reduceIte, zero_sub, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hp0 x), hmU x hxO, sub_zero, le_refl]
    have h2 : ‖((ψp x : ℝ) : ℂ) - ψp (L.zs 0 + y)‖ ≤ ε := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx]; exact hjuc y
    have h3 := happrox y
    show ‖(if a ∈ Etrio D (L.v j) (L.c j) (L.t j) n 0 then (1 : ℂ) else 0) -
      ∑ k ∈ b.support, b k * ex (dot k y)‖ ≤ g (D.ψ n a) + 2 * ε
    calc _ ≤ ‖(if a ∈ Etrio D (L.v j) (L.c j) (L.t j) n 0 then (1 : ℂ) else 0) - ψp x‖ +
          ‖((ψp x : ℝ) : ℂ) - ψp (L.zs 0 + y)‖ +
          ‖(ψp (L.zs 0 + y) : ℂ) - ∑ k ∈ b.support, b k * ex (dot k y)‖ := by
          refine (norm_sub_le_norm_sub_add_norm_sub _ ((ψp (L.zs 0 + y) : ℂ)) _).trans ?_
          gcongr
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (ψp x - ψm x) + ε + ε := by gcongr
      _ = g (D.ψ n a) + 2 * ε := by rw [hg]; ring
  have hsum : ∑ a, ‖(if a ∈ Etrio D (L.v j) (L.c j) (L.t j) n 0 then (1 : ℂ) else 0) -
      ∑ k ∈ b.support, b k * ex (dot k (((pv (L.v j) (L.c j)).comp (D.ψ n)) a))‖ <
      ‖∑ y ∈ Etrio D (L.v j) (L.c j) (L.t j) n 0, chi dd⁻¹ y‖ := by
    have hgint : ∫ x, g x ≤ 3 * ε := by
      obtain ⟨i₀, hi₀⟩ := L.large j
      obtain ⟨-, this⟩ := abs_le.1 (hR (L.v j) (L.c j) (L.hvc j)
        ⟨i₀, lt_of_le_of_lt (by exact_mod_cast hjR) hi₀⟩ (L.t j 0))
      have hg' : ∫ x, g x = ∫ x, (ψp - ψm) (secMap (L.v j) (L.c j) (L.t j 0, x)) := rfl
      linarith
    have h1 : ∑ a, ‖(if a ∈ Etrio D (L.v j) (L.c j) (L.t j) n 0 then (1 : ℂ) else 0) -
        ∑ k ∈ b.support, b k * ex (dot k (((pv (L.v j) (L.c j)).comp (D.ψ n)) a))‖ ≤
        ∑ a, g (D.ψ n a) + 2 * ε * F.p n := by
      refine (Finset.sum_le_sum fun a _ => hpt a).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      linarith
    have h2 : ∑ a, g (D.ψ n a) < ((∫ x, g x) + ε) * F.p n := by
      have := hn; rw [inv_mul_lt_iff₀ hp] at this; linarith
    have h3 : ((∫ x, g x) + ε) * F.p n + 2 * ε * F.p n < D.α ^ 2 / 4 * F.p n := by
      have : (∫ x, g x) + ε + 2 * ε < D.α ^ 2 / 4 := by rw [hεdef] at hgint ⊢; nlinarith
      nlinarith
    linarith
  obtain ⟨k, hk, hkreal⟩ := exists_freq ((pv (L.v j) (L.c j)).comp (D.ψ n)) b.support b
    (Etrio D (L.v j) (L.c j) (L.t j) n 0) dd⁻¹ hsum
  -- the arcs
  have hcovi := fun i => (hLf i).1
  choose bs Ns hNs hsub using hcovi
  refine ⟨-k, Finset.mem_image_of_mem _ hk, fun i => ((dd⁻¹ * bs i).val : ℝ) / F.p n,
    ⟨dd⁻¹, inv_ne_zero hdd, fun a => hkreal a⟩, fun i => ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one hp]; exact_mod_cast (ZMod.val_lt _).le
  · intro i hi a ha
    have haE : a ∈ Etrio D (L.v j) (L.c j) (L.t j) n i := by
      simp only [Etrio, Finset.mem_filter, Finset.mem_univ, true_and]; exact ha
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hsub i haE)
    rw [show dot (-k) (pv (L.v j) (L.c j) (D.ψ n (bs i + (l : ZMod (F.p n)) * dd))) =
      ZMod.toAddCircle (dd⁻¹ * (bs i + (l : ZMod (F.p n)) * dd)) from hkreal _]
    refine arc_mono le_rfl ?_ (EditGap.toAddCircle_prog hdd (bs i) (Finset.mem_range.1 hl))
    have h1 : (Ns i : ℝ) ≤ Lf i := by exact_mod_cast hNs i
    have h2 := hbound i hi
    have : (Ns i : ℝ) / F.p n ≤ 2 * D.α + 3 * εj := by
      rw [div_le_iff₀ hp]; linarith
    linarith

/-- **Steps 1–4 of Prop. `prop:circle`**: if infinitely many primitive lines carry nonzero
coefficients of `1_{O_0}`, some nonzero integer vector maps every constrained core into a window of
length `2α`. -/
theorem windows_of_infinite (hinf : D.Carriers.Infinite) :
    ∃ w : Fin d → ℤ, w ≠ 0 ∧
      ∀ i, Constrained D.α i → InWindow (dot w '' closure (D.O i)) (2 * D.α) := by
  obtain ⟨L⟩ := D.exists_lineSeq hinf
  obtain ⟨K, hK⟩ := D.arcs_eventually L
  exact D.window_of_arcs L K hK

end CircData

end BridgePlan.Circ
