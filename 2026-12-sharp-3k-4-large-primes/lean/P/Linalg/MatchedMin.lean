import P.Linalg.ModelRat
import P.Linalg.Deficit

/-!
# Linalg/MatchedMin — B1.7–B1.11: a bad strict trio yields a matched minimum

`exists_matchedMinimum_of`: `exists_matchedMinimum` (`B1Statements.lean`) from the
circle sumset inequality (M1), and two inputs taken as named hypotheses in exactly the shape of the
the original statements:
* `PolytopeBad` — B1.6 (`polytope_bad`): not proved anywhere yet;
* `RectLeast` — B1.4 (`rectification_least`):
  (`Circle.rectification_least'`); used only to exclude lists with a single arc.
-/

open Matrix Module Set Topology Pointwise

noncomputable section

namespace Circle

open Model

/-- **B1.6** as a hypothesis (the statement of `polytope_bad`) -/
def PolytopeBad : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T₀ : Trio m₁ m₂ m₃), MinimalBad T₀ →
    ∀ (bA eA : Fin m₁ → ℝ) (bB eB : Fin m₂ → ℝ) (bC eC : Fin m₃ → ℝ),
    ((∀ i, bA i ≤ eA i) ∧ (∀ j, bB j ≤ eB j) ∧ (∀ k, bC k ≤ eC k) ∧
      (∀ i i', i < i' → eA i ≤ bA i') ∧ (∀ j j', j < j' → eB j ≤ bB j') ∧
      (∀ k k', k < k' → eC k ≤ bC k') ∧
      (∀ i i', eA i' ≤ bA i + 1) ∧ (∀ j j', eB j' ≤ bB j + 1) ∧ (∀ k k', eC k' ≤ bC k + 1)) →
    (∀ i j k, (T₀.K i j k : ℝ) ≤ bA i + bB j + bC k ∧ eA i + eB j + eC k ≤ T₀.K i j k + 1) →
    1 < (∑ i, (eA i - bA i)) + (∑ j, (eB j - bB j)) + (∑ k, (eC k - bC k)) +
      min (∑ i, (eA i - bA i)) (min (∑ j, (eB j - bB j)) (∑ k, (eC k - bC k))) →
    ∃ T : Trio m₁ m₂ m₃, T.A.b = bA ∧ T.A.e = eA ∧ T.B.b = bB ∧ T.B.e = eB ∧ T.C.b = bC ∧
      T.C.e = eC ∧ T.Strict ∧ ¬ T.Good

/-- **B1.4, least form** as a hypothesis (the statement of `rectification_least`) -/
def RectLeast : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), 0 < m₁ → 0 < m₂ → T.Strict → ∀ (h : ℕ), 0 < h →
    ∀ (u v : ℝ), u + v < 1 → InArc (dil h T.A.toSet) u → InArc (dil h T.B.toSet) v → T.Good

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

/-- all starts / all ends as one vector -/
def bv (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℝ := Sum.elim T.A.b (Sum.elim T.B.b T.C.b)
def ev (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℝ := Sum.elim T.A.e (Sum.elim T.B.e T.C.e)

theorem sord (T : Trio m₁ m₂ m₃) : SOrd T.bv T.ev := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | j | k)
    exacts [T.A.pos i, T.B.pos j, T.C.pos k]
  · rintro (i | j | k) (i' | j' | k') h
    exacts [T.A.ordered i i' h, h.elim, h.elim, h.elim, T.B.ordered j j' h, h.elim, h.elim, h.elim,
      T.C.ordered k k' h]
  · rintro (i | j | k) (i' | j' | k') h
    all_goals first
      | exact T.A.wrap _ _
      | exact T.B.wrap _ _
      | exact T.C.wrap _ _
      | exact absurd h (by simp [listOf])

end Trio

theorem Model.SOrd.ord {b e : Idx m₁ m₂ m₃ → ℝ} (h : SOrd b e) : Ord b e :=
  ⟨fun v => (h.1 v).le, fun v v' hv => (h.2.1 v v' hv).le, fun v v' hv => (h.2.2 v v' hv).le⟩

theorem ms_zero (b e : Idx m₁ m₂ m₃ → ℝ) :
    ms b e 0 = ∑ i, (e (Sum.inl i) - b (Sum.inl i)) := by
  rw [ms, uvec_apply, Finset.sum_filter]; simp [Fintype.sum_sum_type, listOf]

theorem ms_one (b e : Idx m₁ m₂ m₃ → ℝ) :
    ms b e 1 = ∑ j, (e (Sum.inr (Sum.inl j)) - b (Sum.inr (Sum.inl j))) := by
  rw [ms, uvec_apply, Finset.sum_filter]; simp [Fintype.sum_sum_type, listOf]

theorem ms_two (b e : Idx m₁ m₂ m₃ → ℝ) :
    ms b e 2 = ∑ k, (e (Sum.inr (Sum.inr k)) - b (Sum.inr (Sum.inr k))) := by
  rw [ms, uvec_apply, Finset.sum_filter]; simp [Fintype.sum_sum_type, listOf]

/-- set-level avoidance gives avoidance on lifts -/
theorem Trio.Avoid.lift {T : Trio m₁ m₂ m₃} (h : T.Avoid) : T.LiftAvoid := by
  intro i j k x₁ h₁ x₂ h₂ x₃ h₃ n hn
  apply h.1
  refine ⟨_, ⟨_, mem_iUnion.2 ⟨i, x₁, Ioo_subset_Icc_self h₁, rfl⟩, _,
    mem_iUnion.2 ⟨j, x₂, Ioo_subset_Icc_self h₂, rfl⟩, rfl⟩, _, mem_iUnion.2 ⟨k, x₃, h₃, rfl⟩, ?_⟩
  show ((x₁ : 𝕋) + (x₂ : 𝕋)) + (x₃ : 𝕋) = 0
  rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hn]
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩)

/-- a feasible point with `F > 1` is a bad strict trio (B1.6 in vector form) -/
theorem trio_of_point (hpoly : PolytopeBad) {T₀ : Trio m₁ m₂ m₃} (h₀ : MinimalBad T₀)
    {b e : Idx m₁ m₂ m₃ → ℝ} (hO : Ord b e) (hT : Tri T₀.K b e) (hB : Big b e) :
    ∃ T : Trio m₁ m₂ m₃, T.bv = b ∧ T.ev = e ∧ T.Strict ∧ ¬ T.Good := by
  obtain ⟨T, h1, h2, h3, h4, h5, h6, hS, hG⟩ := hpoly T₀ h₀ (fun i => b (Sum.inl i))
    (fun i => e (Sum.inl i)) (fun j => b (Sum.inr (Sum.inl j))) (fun j => e (Sum.inr (Sum.inl j)))
    (fun k => b (Sum.inr (Sum.inr k))) (fun k => e (Sum.inr (Sum.inr k)))
    ⟨fun _ => hO.1 _, fun _ => hO.1 _, fun _ => hO.1 _,
      fun i i' h => hO.2.1 (Sum.inl i) (Sum.inl i') h,
      fun j j' h => hO.2.1 (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) h,
      fun k k' h => hO.2.1 (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k')) h,
      fun _ _ => hO.2.2 _ _ rfl, fun _ _ => hO.2.2 _ _ rfl, fun _ _ => hO.2.2 _ _ rfl⟩
    (fun i j k => hT i j k) (by
      have b0 := hB 0; have b1 := hB 1; have b2 := hB 2
      rw [Fin.sum_univ_three] at b0 b1 b2
      rw [ms_zero, ms_one, ms_two] at b0 b1 b2
      have := lt_min (sub_lt_iff_lt_add'.2 b0) (lt_min (sub_lt_iff_lt_add'.2 b1)
        (sub_lt_iff_lt_add'.2 b2))
      linarith)
  refine ⟨T, ?_, ?_, hS, hG⟩
  · funext v; rcases v with i | j | k
    exacts [congrFun h1 i, congrFun h3 j, congrFun h5 k]
  · funext v; rcases v with i | j | k
    exacts [congrFun h2 i, congrFun h4 j, congrFun h6 k]

theorem nondeg_of_poly (hpoly : PolytopeBad) {T₀ : Trio m₁ m₂ m₃} (h₀ : MinimalBad T₀) :
    Nondeg T₀.K := by
  intro b e hO hT hB
  obtain ⟨T, rfl, rfl, -, -⟩ := trio_of_point hpoly h₀ hO hT hB
  exact T.sord

/-- a one-arc list lies in an arc of its own length -/
theorem inArc_one {m : ℕ} (hm : m = 1) (X : ArcList m) : InArc (dil 1 X.toSet) X.mass := by
  subst hm
  refine ⟨X.b 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
  rw [Subsingleton.elim i 0] at hy
  refine ⟨y, ⟨hy.1, ?_⟩, by simp⟩
  have : X.mass = X.e 0 - X.b 0 := by simp [ArcList.mass]
  rw [this]; linarith [hy.2]

/-- counts with `m_l T < 4` for all `l`, one of them `1`, are all `1` -/
theorem all_one {p q r : ℕ} (hp : p = 1) (hq : 0 < q) (hr : 0 < r)
    (h1 : (q : ℝ) * (1 / p + 1 / q + 1 / r) < 4) (h2 : (r : ℝ) * (1 / p + 1 / q + 1 / r) < 4) :
    q = 1 ∧ r = 1 := by
  subst hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have e1 : (q : ℝ) * (1 / (1 : ℕ) + 1 / q + 1 / r) = q + 1 + q / r := by
    field_simp; push_cast; ring
  have e2 : (r : ℝ) * (1 / (1 : ℕ) + 1 / q + 1 / r) = r + r / q + 1 := by
    field_simp; push_cast; ring
  rw [e1] at h1; rw [e2] at h2
  rcases le_total q r with h | h
  · have hle : (1 : ℝ) ≤ r / q := by rw [one_le_div hq']; exact_mod_cast h
    have : (r : ℝ) < 2 := by linarith
    have : r < 2 := by exact_mod_cast this
    omega
  · have hle : (1 : ℝ) ≤ q / r := by rw [one_le_div hr']; exact_mod_cast h
    have : (q : ℝ) < 2 := by linarith
    have : q < 2 := by exact_mod_cast this
    omega

theorem uniform_of_matching (T : Trio m₁ m₂ m₃) {P : Fin m₁ → Fin m₂ → Fin m₃ → Prop}
    (h : Matching P) : T.UniformMatching P := by
  obtain ⟨w, h0, h1, h2⟩ := h
  refine ⟨w, h0, h1, fun i => ?_, fun j => ?_, fun k => ?_⟩
  · have := h2 (Pi.single (Sum.inl i) 1)
    simpa [tri_apply, Pi.single_apply, wt, cnt, listOf, Finset.sum_ite_eq', ← Finset.sum_mul]
      using this.symm
  · have := h2 (Pi.single (Sum.inr (Sum.inl j)) 1)
    simpa [tri_apply, Pi.single_apply, wt, cnt, listOf, Finset.sum_ite_eq'] using this.symm
  · have := h2 (Pi.single (Sum.inr (Sum.inr k)) 1)
    simpa [tri_apply, Pi.single_apply, wt, cnt, listOf, Finset.sum_ite_eq'] using this.symm

/-- **B1.11**: the record at a minimal bad trio -/
theorem matchedMinimum_of_minimal (hM1 : CircleSumsetIneq) (hpoly : PolytopeBad)
    (hrect : RectLeast) {T₀ : Trio m₁ m₂ m₃} (h₀ : MinimalBad T₀) :
    Nonempty (MatchedMinimum m₁ m₂ m₃) := by
  have h₁ := h₀.1; have h₂ := h₀.2.1; have h₃ := h₀.2.2.1
  have hS₀ := h₀.2.2.2.1
  have hK := nondeg_of_poly hpoly h₀
  have hT₀ : Tri T₀.K T₀.bv T₀.ev := fun i j k =>
    ⟨(T₀.carry_bounds hS₀.1.lift i j k).1, (T₀.carry_bounds hS₀.1.lift i j k).2.2⟩
  have hB₀ : Big T₀.bv T₀.ev := by
    obtain ⟨-, d1, d2, d3⟩ := hS₀
    unfold Trio.deficit at d1 d2 d3
    have e0 : ms T₀.bv T₀.ev 0 = T₀.A.mass := ms_zero _ _
    have e1 : ms T₀.bv T₀.ev 1 = T₀.B.mass := ms_one _ _
    have e2 : ms T₀.bv T₀.ev 2 = T₀.C.mass := ms_two _ _
    intro l
    rw [Fin.sum_univ_three, e0, e1, e2]
    fin_cases l
    · show 1 < _ + ms T₀.bv T₀.ev 0; rw [e0]; linarith
    · show 1 < _ + ms T₀.bv T₀.ev 1; rw [e1]; linarith
    · show 1 < _ + ms T₀.bv T₀.ev 2; rw [e2]; linarith
  obtain ⟨b, e, hO, hTr, hB, hbal, hL, hR, hrL, hrR, hQ⟩ :=
    exists_model h₁ h₂ h₃ hK T₀.sord.ord hT₀ hB₀
  have hratio := fun l => ratio h₁ h₂ h₃ hK hO hTr hB l
  obtain ⟨T, rfl, rfl, hS, hG⟩ := trio_of_point hpoly h₀ hO hTr hB
  have e0 : ms T.bv T.ev 0 = T.A.mass := ms_zero _ _
  have e1 : ms T.bv T.ev 1 = T.B.mass := ms_one _ _
  have e2 : ms T.bv T.ev 2 = T.C.mass := ms_two _ _
  have hAB : T.A.mass = T.B.mass := by rw [← e0, ← e1]; exact hbal 0 1
  have hBC : T.B.mass = T.C.mass := by rw [← e1, ← e2]; exact hbal 1 2
  have hq : 1 / 4 < T.A.mass := by
    have := hB 0
    rw [Fin.sum_univ_three, e0, e1, e2] at this; linarith
  have ht : T.A.mass ≤ 1 / 3 := by
    have := deficit_nonneg_proof hM1 T h₁ h₂ h₃ hS
    unfold Trio.deficit at this; linarith
  -- carries
  have hKK : ∀ i j k, T.K i j k = T₀.K i j k := by
    intro i j k
    rw [Trio.K, Int.floor_eq_iff]
    have h := hTr i j k
    refine ⟨h.1, lt_of_lt_of_le ?_ h.2⟩
    exact add_lt_add (add_lt_add (T.A.pos i) (T.B.pos j)) (T.C.pos k)
  have hLc : T.LeftContact = fun i j k => tri i j k T.bv = T₀.K i j k := by
    funext i j k; rw [Trio.LeftContact, hKK]; rfl
  have hRc : T.RightContact = fun i j k => tri i j k T.ev = T₀.K i j k + 1 := by
    funext i j k; rw [Trio.RightContact, hKK]; rfl
  -- counts
  have hTT : TT m₁ m₂ m₃ = 1 / (m₁ : ℝ) + 1 / m₂ + 1 / m₃ := by
    rw [TT, Fin.sum_univ_three]; rfl
  have r0 : (m₁ : ℝ) * (1 / (m₁ : ℝ) + 1 / m₂ + 1 / m₃) < 4 := hTT ▸ hratio 0
  have r1 : (m₂ : ℝ) * (1 / (m₁ : ℝ) + 1 / m₂ + 1 / m₃) < 4 := hTT ▸ hratio 1
  have r2 : (m₃ : ℝ) * (1 / (m₁ : ℝ) + 1 / m₂ + 1 / m₃) < 4 := hTT ▸ hratio 2
  have hnot : ¬ (m₁ = 1 ∧ m₂ = 1) := fun ⟨a1, a2⟩ =>
    hG (hrect T h₁ h₂ hS 1 one_pos T.A.mass T.B.mass (by linarith) (inArc_one a1 T.A)
      (inArc_one a2 T.B))
  have hcounts : 2 ≤ m₁ ∧ 2 ≤ m₂ ∧ 2 ≤ m₃ := by
    have c1 : m₁ ≠ 1 := fun h => hnot ⟨h, (all_one h h₂ h₃ r1 r2).1⟩
    have c2 : m₂ ≠ 1 := fun h => hnot ⟨(all_one h h₁ h₃
      (by convert r0 using 2; ring) (by convert r2 using 2; ring)).1, h⟩
    have c3 : m₃ ≠ 1 := fun h => hnot (all_one h h₁ h₂
      (by convert r0 using 2; ring) (by convert r1 using 2; ring))
    omega
  refine ⟨{
    T := T
    minimal := ⟨h₁, h₂, h₃, hS, hG, h₀.2.2.2.2.2⟩
    balanced := ⟨hAB, hBC⟩
    quarter_lt := hq
    le_third := ht
    counts := hcounts
    ratio := ?_
    liftAvoid := hS.1.lift
    rational := ?_
    leftRank := ?_
    rightRank := ?_
    leftMatch := ?_
    rightMatch := ?_ }⟩
  · intro p q r hpqr hpq hqr
    have hmem : ∀ x ∈ ({p, q, r} : Multiset ℕ), 0 < x ∧ (x : ℝ) * TT m₁ m₂ m₃ < 4 := by
      rw [hpqr]
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rw [hTT]
      rcases hx with rfl | rfl | rfl
      exacts [⟨h₁, r0⟩, ⟨h₂, r1⟩, ⟨h₃, r2⟩]
    have hsum : TT m₁ m₂ m₃ = 1 / (p : ℝ) + 1 / q + 1 / r := by
      have := congrArg (fun s => (Multiset.map (fun x : ℕ => 1 / (x : ℝ)) s).sum) hpqr
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton] at this
      rw [hTT]; linarith
    obtain ⟨hr0, hr⟩ := hmem r (by simp)
    rw [hsum] at hr
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
    have : (r : ℝ) * (1 / p + 1 / q + 1 / r) = r / p + r / q + 1 := by
      rw [mul_add, mul_add, mul_one_div, mul_one_div, mul_one_div, div_self hr'.ne']
    linarith
  · exact ⟨fun i => ⟨mem_QQ.1 (hQ (Sum.inl i)).1, mem_QQ.1 (hQ (Sum.inl i)).2⟩,
      fun j => ⟨mem_QQ.1 (hQ (Sum.inr (Sum.inl j))).1, mem_QQ.1 (hQ (Sum.inr (Sum.inl j))).2⟩,
      fun k => ⟨mem_QQ.1 (hQ (Sum.inr (Sum.inr k))).1, mem_QQ.1 (hQ (Sum.inr (Sum.inr k))).2⟩⟩
  · have := hrL; rw [← hLc] at this; unfold rk at this; unfold Trio.FullRank; omega
  · have := hrR; rw [← hRc] at this; unfold rk at this; unfold Trio.FullRank; omega
  · rw [hLc]; exact uniform_of_matching T hL
  · rw [hRc]; exact uniform_of_matching T hR

/-- **B1.7–B1.11** = `exists_matchedMinimum`, from M1, B1.4 and B1.6 -/
theorem exists_matchedMinimum_of (hM1 : CircleSumsetIneq) (hpoly : PolytopeBad) (hrect : RectLeast)
    (T : Trio m₁ m₂ m₃) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hT : T.Strict)
    (hbad : ¬ T.Good) :
    ∃ (n₁ n₂ n₃ : ℕ), n₁ + n₂ + n₃ ≤ m₁ + m₂ + m₃ ∧ Nonempty (MatchedMinimum n₁ n₂ n₃) := by
  classical
  have hex : ∃ N : ℕ, ∃ (n₁ n₂ n₃ : ℕ) (T' : Trio n₁ n₂ n₃), 0 < n₁ ∧ 0 < n₂ ∧ 0 < n₃ ∧
      T'.Strict ∧ ¬ T'.Good ∧ n₁ + n₂ + n₃ = N := ⟨_, m₁, m₂, m₃, T, hm₁, hm₂, hm₃, hT, hbad, rfl⟩
  obtain ⟨n₁, n₂, n₃, T', p1, p2, p3, hS, hG, hN⟩ := Nat.find_spec hex
  refine ⟨n₁, n₂, n₃, ?_, matchedMinimum_of_minimal hM1 hpoly hrect (T₀ := T')
    ⟨p1, p2, p3, hS, hG, fun k₁ k₂ k₃ T'' q1 q2 q3 hS' hG' => ?_⟩⟩
  · rw [hN]; exact Nat.find_min' hex ⟨m₁, m₂, m₃, T, hm₁, hm₂, hm₃, hT, hbad, rfl⟩
  · rw [hN]; exact Nat.find_min' hex ⟨k₁, k₂, k₃, T'', q1, q2, q3, hS', hG', rfl⟩

end Circle
