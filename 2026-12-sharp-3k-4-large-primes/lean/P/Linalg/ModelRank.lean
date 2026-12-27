import P.Linalg.ModelMatch

/-!
# Linalg/ModelRank — B1.9: full incidence rank on both sides (trios.md l.63)

`rk P` is the rank of the incidence rows of the triples in `P`; always `rk P + 2 ≤ m₁+m₂+m₃`, with
equality iff every vector killed by the rows in `P` is killed by all rows, i.e. is a listwise
translation of sum zero (`rk_full`, `ker_of_full`, `lift_of_ann`).

Rank raising: if a vector `v` is killed by the tight rows of one side but not by all rows, moving that
side along `±v` until the first new triple becomes tight, with the listwise shift of the ends that
keeps the masses, stays in the polytope (`Opt.move`) and raises the rank. Instead of iterating, take
an optimal point of maximal total rank (`exists_full`).
-/

open Matrix Module Set Topology

noncomputable section

namespace Circle

namespace Model

variable {m₁ m₂ m₃ : ℕ} {K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ}

/-- incidence rank of the triples in `P` (the quantity of `Trio.FullRank`) -/
def rk (P : Fin m₁ → Fin m₂ → Fin m₃ → Prop) : ℕ :=
  finrank ℝ (Submodule.span ℝ {r | ∃ i j k, P i j k ∧ r = Trio.incidence i j k})

/-- vectors killed by the rows in `P` -/
def ann (P : Fin m₁ → Fin m₂ → Fin m₃ → Prop) : Submodule ℝ (Idx m₁ m₂ m₃ → ℝ) where
  carrier := {v | ∀ i j k, P i j k → tri i j k v = 0}
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' := fun hv hw i j k h => by rw [map_add, hv i j k h, hw i j k h, add_zero]
  smul_mem' := fun c v hv i j k h => by rw [map_smul, hv i j k h, smul_zero]

theorem rk_add_ann (P : Fin m₁ → Fin m₂ → Fin m₃ → Prop) :
    rk P + finrank ℝ (ann P) = m₁ + m₂ + m₃ := by
  classical
  set A : Matrix (Fin m₁ × Fin m₂ × Fin m₃) (Idx m₁ m₂ m₃) ℝ :=
    Matrix.of fun t => if P t.1 t.2.1 t.2.2 then Trio.incidence t.1 t.2.1 t.2.2 else 0
  have hrow : ∀ t, A.row t =
      if P t.1 t.2.1 t.2.2 then Trio.incidence t.1 t.2.1 t.2.2 else 0 := fun _ => rfl
  have hspan : Submodule.span ℝ {r | ∃ i j k, P i j k ∧ r = Trio.incidence i j k} =
      Submodule.span ℝ (Set.range A.row) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, j, k, h, rfl⟩
      exact Submodule.subset_span ⟨(i, j, k), by rw [hrow]; simp [h]⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨t, rfl⟩
      rw [hrow]
      by_cases h : P t.1 t.2.1 t.2.2
      · exact Submodule.subset_span ⟨_, _, _, h, by simp [h]⟩
      · simp [h]
  have h1 : rk P = A.rank := by rw [← finrank_span_range_row, rk, hspan]
  have h2 : ann P = LinearMap.ker A.mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro h
      funext t
      by_cases hP : P t.1 t.2.1 t.2.2
      · have : (A *ᵥ v) t = Trio.incidence t.1 t.2.1 t.2.2 ⬝ᵥ v := by simp [A, mulVec, hP]
        rw [this, incidence_dot]; exact h _ _ _ hP
      · simp [A, mulVec, hP]
    · intro h i j k hP
      have h3 := congrFun h (i, j, k)
      have : (A *ᵥ v) (i, j, k) = Trio.incidence i j k ⬝ᵥ v := by simp [A, mulVec, hP]
      rw [this, incidence_dot] at h3; exact h3
  have h3 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [finrank_range_mulVecLin, ← h1, ← h2] at h3
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h3
  omega

/-- a vector killed by all rows is a listwise translation of sum zero -/
theorem lift_of_ann (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {v : Idx m₁ m₂ m₃ → ℝ}
    (hv : ∀ i j k, tri i j k v = 0) : ∃ c : Fin 3 → ℝ, ∑ l, c l = 0 ∧ v = lift c := by
  simp only [tri_apply] at hv
  have h0 := hv ⟨0, h₁⟩ ⟨0, h₂⟩ ⟨0, h₃⟩
  refine ⟨![v (Sum.inl ⟨0, h₁⟩), v (Sum.inr (Sum.inl ⟨0, h₂⟩)), v (Sum.inr (Sum.inr ⟨0, h₃⟩))],
    by rw [Fin.sum_univ_three]; exact h0, ?_⟩
  funext x
  rcases x with i | j | k
  · have := hv i ⟨0, h₂⟩ ⟨0, h₃⟩
    show _ = v (Sum.inl ⟨0, h₁⟩); linarith
  · have := hv ⟨0, h₁⟩ j ⟨0, h₃⟩
    show _ = v (Sum.inr (Sum.inl ⟨0, h₂⟩)); linarith
  · have := hv ⟨0, h₁⟩ ⟨0, h₂⟩ k
    show _ = v (Sum.inr (Sum.inr ⟨0, h₃⟩)); linarith

/-- the space of translations of sum zero has dimension two -/
theorem finrank_ann_top (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    finrank ℝ (ann (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) fun _ _ _ => True) = 2 := by
  set f : (ann (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) fun _ _ _ => True) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.pi ![LinearMap.proj (Sum.inl ⟨0, h₁⟩),
      LinearMap.proj (Sum.inr (Sum.inl ⟨0, h₂⟩))]).comp (Submodule.subtype _)
  have hf0 : ∀ v, f v 0 = v.1 (Sum.inl ⟨0, h₁⟩) := fun v => rfl
  have hf1 : ∀ v, f v 1 = v.1 (Sum.inr (Sum.inl ⟨0, h₂⟩)) := fun v => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨c, hc, hvc⟩ := lift_of_ann h₁ h₂ h₃ fun i j k => v.2 i j k trivial
    have a0 : c 0 = 0 := by
      have := congrFun hv 0; rw [hf0, hvc] at this; exact this
    have a1 : c 1 = 0 := by
      have := congrFun hv 1; rw [hf1, hvc] at this; exact this
    rw [Fin.sum_univ_three, a0, a1] at hc
    have a2 : c 2 = 0 := by linarith
    apply Subtype.ext
    rw [hvc]
    funext x
    show c (listOf x) = 0
    generalize listOf x = l
    fin_cases l <;> assumption
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨⟨lift ![y 0, y 1, -y 0 - y 1], fun i j k _ => ?_⟩, ?_⟩
    · rw [tri_lift, Fin.sum_univ_three]
      show y 0 + y 1 + (-y 0 - y 1) = 0; ring
    · funext l; fin_cases l <;> rfl
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq]; simp

theorem ann_top_le (P : Fin m₁ → Fin m₂ → Fin m₃ → Prop) :
    ann (fun _ _ _ => True) ≤ ann P := fun _ hv i j k _ => hv i j k trivial

theorem rk_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (P : Fin m₁ → Fin m₂ → Fin m₃ → Prop) :
    rk P + 2 ≤ m₁ + m₂ + m₃ := by
  have h1 := rk_add_ann P
  have h2 := Submodule.finrank_mono (ann_top_le P)
  rw [finrank_ann_top h₁ h₂ h₃] at h2
  omega

theorem rk_full (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (P : Fin m₁ → Fin m₂ → Fin m₃ → Prop)
    (h : ∀ v : Idx m₁ m₂ m₃ → ℝ, (∀ i j k, P i j k → tri i j k v = 0) → ∀ i j k, tri i j k v = 0) :
    rk P + 2 = m₁ + m₂ + m₃ := by
  have h1 := rk_add_ann P
  have h2 : ann P = ann fun _ _ _ => True :=
    le_antisymm (fun v hv i j k _ => h v hv i j k) (ann_top_le P)
  rw [h2, finrank_ann_top h₁ h₂ h₃] at h1
  exact h1

theorem ker_of_full (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    {P : Fin m₁ → Fin m₂ → Fin m₃ → Prop} (h : rk P + 2 = m₁ + m₂ + m₃) {v : Idx m₁ m₂ m₃ → ℝ}
    (hv : ∀ i j k, P i j k → tri i j k v = 0) : ∀ i j k, tri i j k v = 0 := by
  have h1 := rk_add_ann P
  have h2 : ann (fun _ _ _ => True) = ann P :=
    Submodule.eq_of_le_of_finrank_eq (ann_top_le P) (by rw [finrank_ann_top h₁ h₂ h₃]; omega)
  have : v ∈ ann P := hv
  rw [← h2] at this
  exact fun i j k => this i j k trivial

/-- a new row not killed by a vector killing the old rows raises the rank -/
theorem rk_lt {P P' : Fin m₁ → Fin m₂ → Fin m₃ → Prop} (hPP : ∀ i j k, P i j k → P' i j k)
    {v : Idx m₁ m₂ m₃ → ℝ} (hv : ∀ i j k, P i j k → tri i j k v = 0) {i j k}
    (hP' : P' i j k) (hne : tri i j k v ≠ 0) : rk P < rk P' := by
  have hle : ann P' ≤ ann P := fun w hw i j k h => hw i j k (hPP i j k h)
  have hlt : ann P' < ann P := lt_of_le_of_ne hle fun h => by
    have : v ∈ ann P := hv
    rw [← h] at this
    exact hne (this i j k hP')
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := rk_add_ann P
  have h3 := rk_add_ann P'
  omega

/-! ### Moving along the optimal face -/

/-- a feasible displacement keeping all masses keeps optimality -/
theorem Opt.move (hK : Nondeg K) {b e : Idx m₁ m₂ m₃ → ℝ} (h : Opt K b e)
    {δb δe : Idx m₁ m₂ m₃ → ℝ} (h1 : Tri K (b + δb) (e + δe)) (hm : ∀ l, uvec δe l = uvec δb l) :
    Opt K (b + δb) (e + δe) := by
  have hms : ∀ l, ms (b + δb) (e + δe) l = ms b e l := fun l => by rw [ms_add, hm]; ring
  have hW : Wf (b + δb) (e + δe) = Wf b e := by simp only [Wf_eq, hms]
  refine ⟨path hK h.ord (fun t ht => h.tri.convex h1 ht) ?_, h1, fun l => ?_, fun l => ?_, ?_⟩
  · intro t _ l
    simp only [ms_path, hm, sub_self, mul_zero, add_zero]; exact h.big l
  · rw [hms, hW]; exact h.bal l
  · simp only [hms]; exact h.big l
  · intro b' e' hO hT; rw [hW]; exact h.max b' e' hO hT

theorem sum_uvec_of_matching {P : Fin m₁ → Fin m₂ → Fin m₃ → Prop} (hP : Matching P)
    {v : Idx m₁ m₂ m₃ → ℝ} (hv : ∀ i j k, P i j k → tri i j k v = 0) :
    ∑ l, uvec v l / cnt m₁ m₂ m₃ l = 0 := by
  obtain ⟨w, -, hw, hsum⟩ := hP
  rw [← sum_wt_mul, hsum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  by_cases h : w i j k = 0
  · rw [h, zero_mul]
  · rw [hv i j k (hw i j k h), mul_zero]

/-- first hitting time: `s ≥ 0` with `g + s f ≥ 0` for all triples and equality at one with `f < 0` -/
theorem exists_hit (f g : Fin m₁ × Fin m₂ × Fin m₃ → ℝ) (hg : ∀ t, 0 ≤ g t) (hf : ∃ t, f t < 0) :
    ∃ s, 0 ≤ s ∧ (∀ t, 0 ≤ g t + s * f t) ∧ ∃ t, f t < 0 ∧ g t + s * f t = 0 := by
  classical
  obtain ⟨t₀, ht₀, hmin⟩ := (Finset.univ.filter fun t => f t < 0).exists_min_image
    (fun t => g t / -f t) (hf.imp fun t ht => by simpa using ht)
  have hf₀ : f t₀ < 0 := (Finset.mem_filter.1 ht₀).2
  have hs : 0 ≤ g t₀ / -f t₀ := div_nonneg (hg _) (by linarith)
  refine ⟨g t₀ / -f t₀, hs, fun t => ?_, t₀, hf₀, ?_⟩
  · rcases lt_or_ge (f t) 0 with h | h
    · have h1 := hmin t (by simpa using h)
      have h2 : g t₀ / -f t₀ * -f t ≤ g t := (le_div_iff₀ (by linarith)).1 h1
      linarith
    · have := mul_nonneg hs h; have := hg t; linarith
  · have : f t₀ ≠ 0 := hf₀.ne
    field_simp; ring

/-- the listwise constants compensating a move along `s v` -/
theorem comp_const (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {v : Idx m₁ m₂ m₃ → ℝ}
    (hv : ∑ l, uvec v l / cnt m₁ m₂ m₃ l = 0) (s : ℝ) :
    ∃ c : Fin 3 → ℝ, ∑ l, c l = 0 ∧
      ∀ l, uvec (lift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c) l = uvec (s • v) l := by
  refine ⟨fun l => s * (uvec v l / cnt m₁ m₂ m₃ l), by rw [← Finset.mul_sum, hv, mul_zero],
    fun l => ?_⟩
  rw [uvec_lift, map_smul, Pi.smul_apply, smul_eq_mul]
  have := (cnt_pos h₁ h₂ h₃ l).ne'
  field_simp

theorem Opt.raise_left (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hK : Nondeg K)
    {b e : Idx m₁ m₂ m₃ → ℝ} (h : Opt K b e) {v : Idx m₁ m₂ m₃ → ℝ}
    (hv : ∀ i j k, Model.tri i j k b = K i j k → Model.tri i j k v = 0)
    (hneg : ∃ i j k, Model.tri i j k v < 0) :
    ∃ b' e', Opt K b' e' ∧ (∀ i j k, Model.tri i j k e' = Model.tri i j k e) ∧
      rk (fun i j k => Model.tri i j k b = K i j k) <
        rk (fun i j k => Model.tri i j k b' = K i j k) := by
  obtain ⟨i₀, j₀, k₀, hneg⟩ := hneg
  obtain ⟨s, -, hs1, ⟨⟨i, j, k⟩, hf, hs2⟩⟩ := exists_hit
    (fun t => Model.tri t.1 t.2.1 t.2.2 v) (fun t => Model.tri t.1 t.2.1 t.2.2 b - K t.1 t.2.1 t.2.2)
    (fun t => sub_nonneg.2 (h.tri _ _ _).1) ⟨(i₀, j₀, k₀), hneg⟩
  obtain ⟨c, hc, hcu⟩ := comp_const h₁ h₂ h₃ (sum_uvec_of_matching (h.left_matching hK) hv) s
  have hb : ∀ i j k, Model.tri i j k (b + s • v) = Model.tri i j k b + s * Model.tri i j k v :=
    fun i j k => by rw [map_add, map_smul, smul_eq_mul]
  have he : ∀ i j k, Model.tri i j k (e + lift c) = Model.tri i j k e :=
    fun i j k => by rw [map_add, tri_lift, hc, add_zero]
  refine ⟨b + s • v, e + lift c, h.move hK (fun i j k => ⟨?_, ?_⟩) hcu, he,
    rk_lt (v := v) (i := i) (j := j) (k := k) (fun i j k hP => ?_) hv ?_ hf.ne⟩
  · rw [hb]; have := hs1 (i, j, k); simp only at this; linarith
  · rw [he]; exact (h.tri i j k).2
  · rw [hb, hv i j k hP, mul_zero, add_zero]; exact hP
  · rw [hb]; simp only at hs2; linarith

theorem Opt.raise_right (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hK : Nondeg K)
    {b e : Idx m₁ m₂ m₃ → ℝ} (h : Opt K b e) {v : Idx m₁ m₂ m₃ → ℝ}
    (hv : ∀ i j k, Model.tri i j k e = K i j k + 1 → Model.tri i j k v = 0)
    (hneg : ∃ i j k, Model.tri i j k v < 0) :
    ∃ e', Opt K b e' ∧ rk (fun i j k => Model.tri i j k e = K i j k + 1) <
        rk (fun i j k => Model.tri i j k e' = K i j k + 1) := by
  obtain ⟨i₀, j₀, k₀, hneg⟩ := hneg
  obtain ⟨s, -, hs1, ⟨⟨i, j, k⟩, hf, hs2⟩⟩ := exists_hit
    (fun t => Model.tri t.1 t.2.1 t.2.2 v)
    (fun t => (K t.1 t.2.1 t.2.2 + 1 : ℝ) - Model.tri t.1 t.2.1 t.2.2 e)
    (fun t => sub_nonneg.2 (h.tri _ _ _).2) ⟨(i₀, j₀, k₀), hneg⟩
  obtain ⟨c, hc, hcu⟩ := comp_const h₁ h₂ h₃ (sum_uvec_of_matching (h.right_matching hK) hv) s
  have he : ∀ i j k, Model.tri i j k (e + (lift c - s • v)) =
      Model.tri i j k e - s * Model.tri i j k v :=
    fun i j k => by rw [map_add, map_sub, map_smul, tri_lift, hc, smul_eq_mul]; ring
  have hO : Opt K (b + 0) (e + (lift c - s • v)) := h.move hK (fun i j k => ⟨by
      rw [add_zero]; exact (h.tri i j k).1, by
      rw [he]; have := hs1 (i, j, k); simp only at this; linarith⟩) (fun l => by
      rw [map_sub, Pi.sub_apply, hcu, sub_self, map_zero, Pi.zero_apply])
  rw [add_zero] at hO
  refine ⟨_, hO, rk_lt (v := v) (i := i) (j := j) (k := k) (fun i j k hP => ?_) hv ?_ hf.ne⟩
  · rw [he, hv i j k hP, mul_zero, sub_zero]; exact hP
  · rw [he]; simp only at hs2; linarith

/-- if the rank is not full there is a vector killed by `P` with a negative triple sum -/
theorem exists_neg_of_not_full (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    {P : Fin m₁ → Fin m₂ → Fin m₃ → Prop} (h : rk P + 2 ≠ m₁ + m₂ + m₃) :
    ∃ v : Idx m₁ m₂ m₃ → ℝ, (∀ i j k, P i j k → tri i j k v = 0) ∧ ∃ i j k, tri i j k v < 0 := by
  by_contra hcon
  push Not at hcon
  refine h (rk_full h₁ h₂ h₃ P fun v hv i j k => le_antisymm ?_ (hcon v hv i j k))
  have := hcon (-v) (fun i j k hP => by rw [map_neg, hv i j k hP, neg_zero]) i j k
  rw [map_neg] at this; linarith

/-- **B1.9** -/
theorem exists_full (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hK : Nondeg K)
    {b e : Idx m₁ m₂ m₃ → ℝ} (h : Opt K b e) :
    ∃ b' e', Opt K b' e' ∧ rk (fun i j k => tri i j k b' = K i j k) + 2 = m₁ + m₂ + m₃ ∧
      rk (fun i j k => tri i j k e' = K i j k + 1) + 2 = m₁ + m₂ + m₃ := by
  set N : Set ℕ := {n | ∃ b e, Opt K b e ∧ n = rk (fun i j k => tri i j k b = K i j k) +
    rk (fun i j k => tri i j k e = K i j k + 1)}
  have hne : N.Nonempty := ⟨_, b, e, h, rfl⟩
  have hbd : BddAbove N := ⟨2 * (m₁ + m₂ + m₃), by
    rintro _ ⟨b, e, -, rfl⟩
    have a := rk_le h₁ h₂ h₃ fun i j k => tri i j k b = K i j k
    have a' := rk_le h₁ h₂ h₃ fun i j k => tri i j k e = K i j k + 1
    omega⟩
  obtain ⟨b', e', hO, hN⟩ := Nat.sSup_mem hne hbd
  refine ⟨b', e', hO, ?_, ?_⟩
  · by_contra hcon
    obtain ⟨v, hv, hneg⟩ := exists_neg_of_not_full h₁ h₂ h₃ hcon
    obtain ⟨b'', e'', hO', he, hlt⟩ := hO.raise_left h₁ h₂ h₃ hK hv hneg
    have := le_csSup hbd (show _ ∈ N from ⟨b'', e'', hO', rfl⟩)
    simp only [he] at this
    omega
  · by_contra hcon
    obtain ⟨v, hv, hneg⟩ := exists_neg_of_not_full h₁ h₂ h₃ hcon
    obtain ⟨e'', hO', hlt⟩ := hO.raise_right h₁ h₂ h₃ hK hv hneg
    have := le_csSup hbd (show _ ∈ N from ⟨b', e'', hO', rfl⟩)
    omega

end Model

end Circle
