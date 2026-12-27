import P.S5.MarkedInit
import P.S5.UpperGlue

/-!
# S5/MarkedPoints — B5.7 `markedPoints` (outline statement, as `MarkedPointsHyp`) from named inputs

Inputs (section 2/3, outline statements or their content):
* `h1` : `twoR = twoK + 2` (claim (1), B2.4, first conjunct);
* `h5` : `f_l(1, x) = u_l B_l`, `u_l ∤ B_l` (B3.18 `specialization_five`);
* `hcharts : ChartsHyp` : at generic points of `E` there are focal charts (B3.1) whose chart function is
  **analytic** at the base point and on whose graph the projected equations `S3.f` vanish (graphroots.md
  l.92–99: "the graph exists near every generic point of `E` … the same projected equations apply
  throughout"; not in S3 statements, which give `IsProjEq` for the one chart of `S3`);
* `hpos` : lifted starts `≥ 0` (finding 3).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- charts at generic points of `E`, analytic, with the projected equations vanishing on their graphs -/
def ChartsHyp (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
    ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = projE' x ∧ IsFocalChart MM.T S3.Rsp G ∧
      AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀) ∧
      ∀ l, ∀ pt ∈ G.graphPoints MM.T, evalZX pt (S3.f l) = 0

/-- the chart condition as a polynomial on `E` -/
theorem chart_poly (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hc : ChartsHyp MM S3) :
    ∃ (q : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (vs : Idx m₁ m₂ m₃ → ℂ), (∀ l, listSum l vs = 0) ∧
      MvPolynomial.eval vs q ≠ 0 ∧ ∀ v : Idx m₁ m₂ m₃ → ℂ, (∀ l, listSum l v = 0) →
        MvPolynomial.eval v q ≠ 0 → ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = v ∧
          IsFocalChart MM.T S3.Rsp G ∧
          AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀) ∧
          ∀ l, ∀ pt ∈ G.graphPoints MM.T, evalZX pt (S3.f l) = 0 := by
  obtain ⟨p, hp0, hp⟩ := hc
  obtain ⟨x0, hx0⟩ : ∃ x0, MvPolynomial.eval x0 p ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hp0 (MvPolynomial.funext fun x => by simpa using hne x)
  set k : Idx m₁ m₂ m₃ → ℂ := x0 - projE' x0 with hk
  let q : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
    MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (k a)) p
  have hq : ∀ v, MvPolynomial.eval v q = MvPolynomial.eval (v + k) p := by
    intro v
    have key : ∀ r : MvPolynomial (Idx m₁ m₂ m₃) ℂ, MvPolynomial.eval v
        (MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (k a)) r) =
        MvPolynomial.eval (v + k) r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp
      | add r r' hr hr' => simp only [map_add, hr, hr']
      | mul_X r a hr => simp only [map_mul, hr, MvPolynomial.aeval_X, MvPolynomial.eval_X,
          map_add, MvPolynomial.eval_C, Pi.add_apply]
    exact key p
  have hπk : projE' k = 0 := by
    have h1 : projE' k = projE' x0 - projE' (projE' x0) := by
      rw [hk]; exact map_sub (piEl (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) x0 (projE' x0)
    rw [h1, projE'_of_mem _ (fun l => listSum_projE' l x0), sub_self]
  refine ⟨q, projE' x0, fun l => listSum_projE' l x0, ?_, fun v hv hqv => ?_⟩
  · rw [hq]
    have : projE' x0 + k = x0 := by rw [hk]; abel
    rw [this]; exact hx0
  · obtain ⟨G, hG0, hG⟩ := hp (v + k) (by rw [← hq]; exact hqv)
    refine ⟨G, ?_, hG⟩
    rw [hG0]
    have : projE' (v + k) = projE' v + projE' k := map_add (piEl (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) v k
    rw [this, hπk, add_zero, projE'_of_mem v hv]

/-- a positive number below finitely many positive numbers -/
theorem exists_pos_le_all {m : ℕ} (δs : Fin m → ℝ) (h : ∀ s, 0 < δs s) :
    ∃ δ > 0, ∀ s, δ ≤ δs s := by
  by_cases hm : m = 0
  · subst hm; exact ⟨1, one_pos, fun s => Fin.elim0 s⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne δs, (Finset.lt_inf'_iff hne).mpr fun s _ => h s,
      fun s => Finset.inf'_le _ (Finset.mem_univ s)⟩

theorem continuous_markedPt (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (t0 : ℂ) : Continuous fun q : (digs lo hi → ℂ) × ℂ =>
      ((t0 + q.2) ^ Q, evalFamily (digitFamily lo hi (coefAdd ξ0 q.1)) (t0 + q.2)) := by
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun a => ?_)
  have h : (fun q : (digs lo hi → ℂ) × ℂ =>
      evalFamily (digitFamily lo hi (coefAdd ξ0 q.1)) (t0 + q.2) a) = fun q =>
      (digitFamily lo hi ξ0 a).eval (t0 + q.2) + ∑ u ∈ (Finset.Icc (lo a) (hi a)).attach,
        q.1 ⟨(a, u.1), mem_digs.mpr u.2⟩ * (t0 + q.2) ^ u.1.toNat := by
    funext q
    rw [← eval_pertPoly]
    exact coefAdd_eval lo hi ξ0 q.1 a (t0 + q.2)
  rw [h]
  refine ((digitFamily lo hi ξ0 a).continuous.comp (by fun_prop)).add
    (continuous_finsetSum _ fun u _ => ?_)
  exact ((continuous_apply _).comp continuous_fst).mul (by fun_prop)

/-- the coefficients of `ξ` on the digits as a perturbation of `ξ0` -/
def diffOf {lo hi : Idx m₁ m₂ m₃ → ℤ} (ξ ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) : digs lo hi → ℂ :=
  fun d => ξ d.1.1 d.1.2 - ξ0 d.1.1 d.1.2

theorem digitFamily_diffOf (lo hi : Idx m₁ m₂ m₃ → ℤ) (ξ ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) :
    digitFamily lo hi (coefAdd ξ0 (diffOf (lo := lo) (hi := hi) ξ ξ0)) = digitFamily lo hi ξ := by
  funext a
  simp only [digitFamily]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [coefAdd, dif_pos (mem_digs.mpr hu), diffOf]
  ring_nf

theorem listMass_eq (T : Trio m₁ m₂ m₃) (hbal : T.Balanced) (l : Fin 3) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (T.endOf a - T.startOf a) =
      T.A.mass := by
  obtain ⟨hAB, hBC⟩ := hbal
  simp only [ArcList.mass, Finset.sum_sub_distrib] at hAB hBC
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  fin_cases l <;> simp [listOf, Trio.endOf, Trio.startOf, ArcList.mass, Finset.sum_sub_distrib] <;>
    linarith

/-- `m = ⌊Q D'⌋ ≤ #digits` of each list for large `Q` -/
theorem floor_le_card_digitSet (T : Trio m₁ m₂ m₃) (hbal : T.Balanced) (l : Fin 3) (D' : ℝ)
    (hD : D' < T.A.mass) (hD0 : 0 ≤ D') (Q : ℕ)
    (hQ : 2 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ≤ Q * (T.A.mass - D'))
    (hwin : ∀ a, listOf a = l → 0 ≤ loW T Q a ∧ loW T Q a ≤ hiW T Q a) :
    ⌊(Q : ℝ) * D'⌋₊ ≤ (digitSet l (loW T Q) (hiW T Q)).card := by
  have hc := card_digitSet l (loW T Q) (hiW T Q) hwin
  have hb : ∀ a, (Q : ℝ) * (T.endOf a - T.startOf a) - 2 ≤ ((hiW T Q a - loW T Q a : ℤ) : ℝ) := by
    intro a
    have h1 := Int.ceil_lt_add_one ((Q : ℝ) * T.startOf a)
    have h2 := Int.sub_one_lt_floor ((Q : ℝ) * T.endOf a)
    simp only [loW, hiW] at *
    push_cast
    nlinarith
  have hsum : (Q : ℝ) * T.A.mass - 2 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ≤
      ((digitSet l (loW T Q) (hiW T Q)).card : ℝ) := by
    have hcR : ((digitSet l (loW T Q) (hiW T Q)).card : ℝ) =
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          ((hiW T Q a - loW T Q a : ℤ) : ℝ) := by
      exact_mod_cast hc
    rw [hcR]
    calc (Q : ℝ) * T.A.mass - 2 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ)
        ≤ ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
            ((Q : ℝ) * (T.endOf a - T.startOf a) - 2) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, listMass_eq T hbal l, Finset.sum_const,
            nsmul_eq_mul]
          have : ((Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l)).card : ℝ) ≤
              Fintype.card (Idx m₁ m₂ m₃) := by
            exact_mod_cast Finset.card_filter_le _ _
          nlinarith
      _ ≤ _ := Finset.sum_le_sum fun a _ => hb a
  have hfl : (⌊(Q : ℝ) * D'⌋₊ : ℝ) ≤ (Q : ℝ) * D' :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hD0)
  have : (⌊(Q : ℝ) * D'⌋₊ : ℝ) ≤ ((digitSet l (loW T Q) (hiW T Q)).card : ℝ) := by nlinarith
  exact_mod_cast this

/-- **B5.7 with its initial tuple**: the conclusion of `markedPoints` (`MarkedNbhd`) and
the nondegenerate initial tuple built in the proof (used by B5.8, `TangencyHyp'`), from claim (1),
B3.18 (5), `ChartsHyp` and nonnegative lifted starts -/
theorem markedPoints_full (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a) (h1 : twoR MM.T = twoK MM.T + 2)
    (h5 : ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hcharts : ChartsHyp MM S3) :
    ∀ (i : Fin 3) (D' : ℝ), DWindow MM S3 i D' →
      ∃ Q₀ : ℕ, ∀ Q, Q.Prime → Q₀ ≤ Q → ∀ ξs : Fin ⌊Q * D'⌋₊ → ℂ, Function.Injective ξs →
        (∀ s, ξs s ^ Q = 1) → ∃ (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ),
          MarkedNbhd MM S3 Q _ ξs ξ0 ε ∧
          ∃ B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ, (∀ l, atOne (S3.f l) = uPoly l * B l) ∧
            (∀ l s, listSum l (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0) (ξs s)) = 0) ∧
            (∀ l s, MvPolynomial.eval
              (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0) (ξs s)) (B l) ≠ 0) ∧
            (∀ l s, rootDer (loW MM.T Q) (hiW MM.T Q) Q (S3.f l) ξs ξ0 s ≠ 0) := by
  classical
  intro i D' hD
  choose B hB hBu using h5
  obtain ⟨hD1, hD2, hD3⟩ := hD
  have ha3 := MM.le_third
  obtain ⟨hc₁, hc₂, hc₃⟩ := MM.counts
  have hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l := by
    intro l; fin_cases l
    · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
  have hD0 : 0 ≤ D' := by linarith
  obtain ⟨Q₄₀, hQ₄₀⟩ := injOn_digitSet MM.T 0 1
  obtain ⟨Q₄₁, hQ₄₁⟩ := injOn_digitSet MM.T 1 1
  obtain ⟨Q₄₂, hQ₄₂⟩ := injOn_digitSet MM.T 2 1
  set Q₅ := ⌈∑ v, 2 / (MM.T.endOf v - MM.T.startOf v)⌉₊ with hQ₅
  set Q₆ := ⌈2 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) / (MM.T.A.mass - D')⌉₊ with hQ₆
  refine ⟨Q₄₀ + Q₄₁ + Q₄₂ + Q₅ + Q₆ + 1, fun Q hQp hQ ξs hinj hroot => ?_⟩
  have : Fact Q.Prime := ⟨hQp⟩
  -- windows
  have hQ2 : ∀ v, 2 ≤ (Q : ℝ) * (MM.T.endOf v - MM.T.startOf v) := by
    intro v
    have hev := sub_pos.mpr (startOf_lt_endOf MM.T v)
    have h1' : 2 / (MM.T.endOf v - MM.T.startOf v) ≤ ∑ v, 2 / (MM.T.endOf v - MM.T.startOf v) :=
      Finset.single_le_sum (f := fun v => 2 / (MM.T.endOf v - MM.T.startOf v))
        (fun v _ => div_nonneg (by norm_num) (sub_pos.mpr (startOf_lt_endOf MM.T v)).le)
        (Finset.mem_univ v)
    have h2 := Nat.le_ceil (∑ v, 2 / (MM.T.endOf v - MM.T.startOf v))
    have h3 : (Q₅ : ℝ) ≤ Q := by exact_mod_cast (show Q₅ ≤ Q by omega)
    rw [← div_le_iff₀ hev]
    linarith
  have hwinN : ∀ l, WindowNear MM.T Q l 1 (loW MM.T Q) (hiW MM.T Q) :=
    windowNear_loW MM.T hpos Q hQ2
  have hlo : ∀ a, 0 ≤ loW MM.T Q a := fun a => (hwinN (listOf a) a rfl).1
  have hwin : ∀ a, loW MM.T Q a ≤ hiW MM.T Q a := fun a => (hwinN (listOf a) a rfl).2.1
  have hres : ∀ l : Fin 3, Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q))
      (digitSet l (loW MM.T Q) (hiW MM.T Q)) := by
    intro l; fin_cases l
    · exact hQ₄₀ Q (by omega) _ _ (hwinN 0)
    · exact hQ₄₁ Q (by omega) _ _ (hwinN 1)
    · exact hQ₄₂ Q (by omega) _ _ (hwinN 2)
  have hQ6' : 2 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ≤ Q * (MM.T.A.mass - D') := by
    have hpos' : 0 < MM.T.A.mass - D' := by linarith
    have h2 := Nat.le_ceil (2 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) / (MM.T.A.mass - D'))
    have h3 : (Q₆ : ℝ) ≤ Q := by exact_mod_cast (show Q₆ ≤ Q by omega)
    rw [← div_le_iff₀ hpos']
    linarith
  have hm : ∀ l, ⌊(Q : ℝ) * D'⌋₊ ≤ (digitSet l (loW MM.T Q) (hiW MM.T Q)).card := fun l =>
    floor_le_card_digitSet MM.T MM.balanced l D' hD2 hD0 Q hQ6' fun a _ => ⟨hlo a, hwin a⟩
  have hξ0 : ∀ s, ξs s ≠ 0 := fun s h => by
    have := hroot s; rw [h, zero_pow hQp.ne_zero] at this; exact zero_ne_one this
  have hint : ∀ l, InterpOK (loW MM.T Q) (hiW MM.T Q) ξs l := fun l =>
    interpOK_of Q _ _ l (hres l) ξs hroot hinj (hm l)
  have hBex : ∀ l, ∃ v : Idx m₁ m₂ m₃ → ℂ, listSum l v = 0 ∧ (∀ a, listOf a ≠ l → v a = 0) ∧
      MvPolynomial.eval v (B l) ≠ 0 := by
    intro l
    obtain ⟨v, hv0, hvB⟩ := exists_ker_list l (hne l) (S3.f l) ((S3.hf l).1.1) (B l) (hB l) (hBu l)
    refine ⟨fun a => if listOf a = l then v a else 0, ?_, fun a ha => by simp [ha], hvB⟩
    change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
      (if listOf a = l then v a else 0) = 0
    rw [← hv0]
    exact Finset.sum_congr rfl fun a ha => by rw [if_pos (Finset.mem_filter.mp ha).2]
  obtain ⟨q, vs, hvs, hqvs, hchart⟩ := chart_poly MM S3 hcharts
  obtain ⟨ξ0, hI1, hI2, hI3, hI4⟩ := exists_initial (loW MM.T Q) (hiW MM.T Q) hlo hwin Q S3.f ξs
    hroot hξ0 B hB hBex hint q vs hvs hqvs
  set X0 : Fin ⌊(Q : ℝ) * D'⌋₊ → Idx m₁ m₂ m₃ → ℂ := fun s =>
    evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0) (ξs s) with hX0
  -- germ radii at the marked points
  have hG : ∀ s, ∃ δs > 0, ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), ‖z - 1‖ < δs → ‖x - X0 s‖ < δs →
      z ≠ 1 → (∀ l, evalZX (z, x) (S3.f l) = 0) → (omegaAt MM.T z x).rank = twoK MM.T := by
    intro s
    obtain ⟨G, hGv, hGc, hGa, hGvan⟩ := hchart (X0 s) (fun l => hI1 l s) (hI4 s)
    have h := germ_rank MM.T S3.Rsp G hGc hGa S3.f B hB (by rw [hGv]; exact fun l => hI2 l s) hne
      hGvan
    rw [hGv] at h
    exact h
  choose δs hδs hgerm using hG
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_all δs hδs
  -- continuity radii
  have hcont : ∀ s, ∃ εs > 0, ∀ (c : digs (loW MM.T Q) (hiW MM.T Q) → ℂ) (τ : ℂ), ‖c‖ < εs →
      ‖τ‖ < εs → ‖(ξs s + τ) ^ Q - 1‖ < δ ∧
        ‖evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) (coefAdd ξ0 c)) (ξs s + τ) - X0 s‖ < δ := by
    intro s
    have hc := (continuous_markedPt (loW MM.T Q) (hiW MM.T Q) Q ξ0 (ξs s)).continuousAt
      (x := ((0 : digs (loW MM.T Q) (hiW MM.T Q) → ℂ), (0 : ℂ)))
    obtain ⟨εs, hεs, hεc⟩ := Metric.continuousAt_iff.mp hc δ hδ
    refine ⟨εs, hεs, fun c τ hc' hτ => ?_⟩
    have hd : dist (c, τ) ((0 : digs (loW MM.T Q) (hiW MM.T Q) → ℂ), (0 : ℂ)) < εs := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hc' hτ
    have h := hεc hd
    simp only [add_zero, hroot s, coefAdd_zero] at h
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at h
    exact ⟨lt_of_le_of_lt (le_max_left _ _) h, lt_of_le_of_lt (le_max_right _ _) h⟩
  choose εs hεs hεc using hcont
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le_all εs hεs
  -- interpolation in the form of `marked_a`
  have hinterp : ∀ (l : Fin 3) (g : Fin ⌊(Q : ℝ) * D'⌋₊ → ℂ),
      ∃ γ : digs (loW MM.T Q) (hiW MM.T Q) → ℂ,
        (∀ d : digs (loW MM.T Q) (hiW MM.T Q), listOf d.1.1 ≠ l → γ d = 0) ∧
        ∀ s, listSum l (evalFamily (pertPoly γ) (ξs s)) = g s := by
    intro l g
    obtain ⟨R, hR0, hRw, hRv⟩ := hint l g
    refine ⟨coefOf _ _ R, fun d hd => ?_, fun s => ?_⟩
    · simp only [coefOf, hR0 _ hd, coeff_zero]
    · rw [← uValL_apply, uValL_coefOf _ _ hlo ξs l l R hR0 hRw s, if_pos rfl]
      exact hRv s
  refine ⟨ξ0, ε, ⟨hε, fun j s => ?_, hI1, fun j => ?_, fun j t₀ ht₀ hts => ?_, ?_⟩,
    B, hB, hI1, hI2, hI3⟩
  · rw [hroot s]
    exact eval_at_one_zero j (S3.f j) (B j) (hB j) _ (hI1 j s)
  · exact marked_a _ _ Q S3.f ξs ξ0 B hB hroot hI1 hI2 hI3 hinterp j ε hε
  · exact marked_b _ _ hlo hwin Q S3.f ξs ξ0 B hB hroot hI1 hint ε hε j t₀ ht₀ hts
  · intro t ξ hsys ht hξ s hs1
    set c : digs (loW MM.T Q) (hiW MM.T Q) → ℂ := diffOf ξ ξ0
    have hc : ‖c‖ < εs s := by
      refine (pi_norm_lt_iff (hεs s)).mpr fun d => ?_
      exact lt_of_lt_of_le (hξ d.1.1 d.1.2) (hεle s)
    have hτ : ‖t s - ξs s‖ < εs s := lt_of_lt_of_le (ht s) (hεle s)
    obtain ⟨hz, hx⟩ := hεc s c (t s - ξs s) hc hτ
    rw [add_sub_cancel] at hz hx
    rw [digitFamily_diffOf] at hx
    have hr := hgerm s ((t s) ^ Q)
      (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ) (t s))
      (lt_of_lt_of_le hz (hδle s)) (lt_of_lt_of_le hx (hδle s)) hs1 (fun l => hsys l s)
    rw [hr]
    omega

/-- **B5.7 `markedPoints`** (the original statement, packaged as `MarkedPointsHyp`) -/
theorem markedPointsHyp_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a) (h1 : twoR MM.T = twoK MM.T + 2)
    (h5 : ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hcharts : ChartsHyp MM S3) : MarkedPointsHyp MM S3 := by
  intro i D' hD
  obtain ⟨Q₀, hQ₀⟩ := markedPoints_full MM S3 hpos h1 h5 hcharts i D' hD
  exact ⟨Q₀, fun Q hQp hQ ξs hinj hroot => by
    obtain ⟨ξ0, ε, h, -⟩ := hQ₀ Q hQp hQ ξs hinj hroot
    exact ⟨ξ0, ε, h⟩⟩

/-- **B5.7**, conclusion verbatim (S5Statements `markedPoints`), from the named inputs -/
theorem markedPoints_of (MM : MatchedMinimum m₁ m₂ m₃)
    (S3 : S3Data MM.T) (hpos : ∀ a, 0 ≤ MM.T.startOf a) (h1 : twoR MM.T = twoK MM.T + 2)
    (h5 : ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B) (hcharts : ChartsHyp MM S3) (i : Fin 3) (D' : ℝ) (hD₁ : 1 - 3 * MM.T.A.mass < D')
    (hD₂ : D' < MM.T.A.mass) (hD₃ : D' < width MM.T 1 (S3.f i) - MM.T.A.mass) :
    ∃ Q₀ : ℕ, ∀ Q, Q.Prime → Q₀ ≤ Q → ∀ ξs : Fin ⌊Q * D'⌋₊ → ℂ, Function.Injective ξs →
      (∀ s, ξs s ^ Q = 1) →
      ∃ (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) (ε : ℝ), 0 < ε ∧
        MarkedSystem S3.f Q _ (loW MM.T Q) (hiW MM.T Q) ξs ξ0 ∧
        (∀ j s, listSum j (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0) (ξs s)) = 0) ∧
        -- (a)
        (∀ j : Fin 3, ∃ δ > 0, ∀ η : Idx m₁ m₂ m₃ → ℤ → ℂ,
          (∀ a u, listOf a = j → ‖η a u - ξ0 a u‖ < δ) →
          ∃ (t : Fin _ → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ),
            MarkedSystem S3.f Q _ (loW MM.T Q) (hiW MM.T Q) t ξ ∧
            (∀ a u, listOf a = j → ξ a u = η a u) ∧ (∀ s, ‖t s - ξs s‖ < ε) ∧
            ∀ a u, ‖ξ a u - ξ0 a u‖ < ε) ∧
        -- (b)
        (∀ (j : Fin 3) (t₀ : ℂ), t₀ ≠ 0 → (∀ s, t₀ ≠ ξs s) → ∃ δ > 0, ∀ w : Idx m₁ m₂ m₃ → ℂ,
          (∀ a, listOf a = j →
            ‖w a - (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0 a).eval t₀‖ < δ) →
          ∃ ξ : Idx m₁ m₂ m₃ → ℤ → ℂ,
            MarkedSystem S3.f Q _ (loW MM.T Q) (hiW MM.T Q) ξs ξ ∧
            (∀ a, listOf a = j → (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ a).eval t₀ = w a) ∧
            ∀ a u, ‖ξ a u - ξ0 a u‖ < ε) ∧
        -- (c)
        (∀ (t : Fin _ → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ),
          MarkedSystem S3.f Q _ (loW MM.T Q) (hiW MM.T Q) t ξ → (∀ s, ‖t s - ξs s‖ < ε) →
          (∀ a u, ‖ξ a u - ξ0 a u‖ < ε) → ∀ s, t s ^ Q ≠ 1 →
          (omegaAt MM.T (t s ^ Q) (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ) (t s))).rank
            ≤ twoR MM.T - 2) :=
  markedPointsHyp_of MM S3 hpos h1 h5 hcharts i D' ⟨hD₁, hD₂, hD₃⟩

end Circle.S5c
