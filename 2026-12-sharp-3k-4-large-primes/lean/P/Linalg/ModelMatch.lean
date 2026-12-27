import P.Linalg.ModelOpt
import P.Circle.Defs
import P.Poly.LPDuality

/-!
# Linalg/ModelMatch — B1.8: the maximizer of `W` and the uniform matchings (trios.md l.61)

* `exists_opt`: from one feasible point with `Big`, a balanced feasible point with `Big` maximizing `W`
  on the polytope. The maximum exists by compactness of the normalized polytope; the maximizer is
  reached along a path of balanced points.
* `Opt.left_matching`, `Opt.right_matching`: at such a point the weights `1/m_l` are a nonnegative
  combination of the tight triple rows, on each side. The order constraints are slack (`Nondeg`), so
  starts and ends maximize two separate linear programs with triple constraints only, and
  `CirclePlan.Poly.lp_first_order` (M11) applies.
-/

open Matrix Module Set Topology

noncomputable section

namespace Circle

namespace Model

variable {m₁ m₂ m₃ : ℕ} {K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ}

theorem Tri.convex {b e δb δe : Idx m₁ m₂ m₃ → ℝ} (h0 : Tri K b e) (h1 : Tri K (b + δb) (e + δe))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Tri K (b + t • δb) (e + t • δe) := by
  intro i j k
  obtain ⟨a0, a1⟩ := h0 i j k
  obtain ⟨c0, c1⟩ := h1 i j k
  simp only [map_add, map_smul, smul_eq_mul] at c0 c1 ⊢
  constructor
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 c0), mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 a0)]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.2 c1), mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 a1)]

theorem Wf_path (b e δb δe : Idx m₁ m₂ m₃ → ℝ) (t : ℝ) :
    Wf (b + t • δb) (e + t • δe) = Wf b e + t * ∑ v, wt v * (δe v - δb v) := by
  simp only [Wf, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem ltL_or {l : Fin 3} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (v : Idx m₁ m₂ m₃)
    (hv : listOf v = l) : v = rep h₁ h₂ h₃ l ∨ ltL (rep h₁ h₂ h₃ l) v := by
  subst hv
  rcases v with v | v | v
  · rcases Nat.eq_zero_or_pos v.1 with h | h
    · left; exact congrArg Sum.inl (Fin.ext h)
    · right; exact h
  · rcases Nat.eq_zero_or_pos v.1 with h | h
    · left; exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext h)
    · right; exact h
  · rcases Nat.eq_zero_or_pos v.1 with h | h
    · left; exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext h)
    · right; exact h

/-- the polytope normalized by the first starts of the first two lists -/
def normPoly (K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    Set ((Idx m₁ m₂ m₃ → ℝ) × (Idx m₁ m₂ m₃ → ℝ)) :=
  {p | Ord p.1 p.2 ∧ Tri K p.1 p.2 ∧ p.1 (Sum.inl ⟨0, h₁⟩) = 0 ∧
    p.1 (Sum.inr (Sum.inl ⟨0, h₂⟩)) = 0}

theorem isCompact_normPoly (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) :
    IsCompact (normPoly K h₁ h₂) := by
  set lo : Idx m₁ m₂ m₃ → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    fun k => K ⟨0, h₁⟩ ⟨0, h₂⟩ k)
  set hi : Idx m₁ m₂ m₃ → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1)
    fun k => K ⟨0, h₁⟩ ⟨0, h₂⟩ k + 1)
  have hcl : IsClosed (normPoly K h₁ h₂) := by
    simp only [normPoly, Ord, Tri, tri_apply, ofPred_and, ofPred_forall]
    refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))
    · exact isClosed_iInter fun v => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun v => isClosed_iInter fun v' => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun v => isClosed_iInter fun v' => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
          (isClosed_le (by fun_prop) (by fun_prop))
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (lo, lo)) (b := (hi, hi))) hcl ?_
  rintro ⟨b, e⟩ ⟨hO, hT, hA, hB⟩
  simp only at hO hT hA hB
  have hle : ∀ v, lo v ≤ b v ∧ e v ≤ hi v := by
    rintro (v | v | v)
    · constructor
      · rcases ltL_or h₁ h₂ h₃ (Sum.inl v) rfl with h | h
        · rw [h]; exact hA.ge
        · have := hO.2.1 _ _ h; have h' := hO.1 (Sum.inl ⟨0, h₁⟩)
          show (0 : ℝ) ≤ _; exact hA ▸ h'.trans this
      · have := hO.2.2 (Sum.inl ⟨0, h₁⟩) (Sum.inl v) rfl
        show _ ≤ (1 : ℝ); linarith
    · constructor
      · rcases ltL_or h₁ h₂ h₃ (Sum.inr (Sum.inl v)) rfl with h | h
        · rw [h]; exact hB.ge
        · have := hO.2.1 _ _ h; have h' := hO.1 (Sum.inr (Sum.inl ⟨0, h₂⟩))
          show (0 : ℝ) ≤ _; exact hB ▸ h'.trans this
      · have := hO.2.2 (Sum.inr (Sum.inl ⟨0, h₂⟩)) (Sum.inr (Sum.inl v)) rfl
        show _ ≤ (1 : ℝ); linarith
    · have h := hT ⟨0, h₁⟩ ⟨0, h₂⟩ v
      rw [tri_apply, tri_apply] at h
      have h1 := hO.1 (Sum.inl ⟨0, h₁⟩)
      have h2 := hO.1 (Sum.inr (Sum.inl ⟨0, h₂⟩))
      constructor
      · show (K ⟨0, h₁⟩ ⟨0, h₂⟩ v : ℝ) ≤ _; linarith
      · show _ ≤ (K ⟨0, h₁⟩ ⟨0, h₂⟩ v : ℝ) + 1; linarith
  exact ⟨⟨fun v => (hle v).1, fun v => (hle v).1.trans (hO.1 v)⟩,
    ⟨fun v => (hO.1 v).trans (hle v).2, fun v => (hle v).2⟩⟩

theorem Wf_translate (b e : Idx m₁ m₂ m₃ → ℝ) (c : Fin 3 → ℝ) :
    Wf (b + lift c) (e + lift c) = Wf b e := by
  simp only [Wf_eq, ms_translate]

/-- the maximum of `W` on the polytope is attained -/
theorem exists_max (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {b e : Idx m₁ m₂ m₃ → ℝ}
    (h0 : Ord b e) (ht : Tri K b e) :
    ∃ b' e', Ord b' e' ∧ Tri K b' e' ∧ ∀ b'' e'', Ord b'' e'' → Tri K b'' e'' →
      Wf b'' e'' ≤ Wf b' e' := by
  have hnorm : ∀ b e : Idx m₁ m₂ m₃ → ℝ, Ord b e → Tri K b e →
      ∃ p ∈ normPoly K h₁ h₂, Wf p.1 p.2 = Wf b e := by
    intro b e hO hT
    set x := b (Sum.inl ⟨0, h₁⟩)
    set y := b (Sum.inr (Sum.inl ⟨0, h₂⟩))
    set c : Fin 3 → ℝ := ![-x, -y, x + y]
    have hc : ∑ l, c l = 0 := by rw [Fin.sum_univ_three]; simp [c]; ring
    refine ⟨(b + lift c, e + lift c), ⟨hO.translate c, hT.translate hc, ?_, ?_⟩,
      Wf_translate b e c⟩ <;> simp [lift, listOf, c, x, y]
  obtain ⟨p₀, hp₀, -⟩ := hnorm b e h0 ht
  have hcont : Continuous fun p : (Idx m₁ m₂ m₃ → ℝ) × (Idx m₁ m₂ m₃ → ℝ) => Wf p.1 p.2 := by
    unfold Wf; fun_prop
  obtain ⟨q, hq, hmax⟩ := (isCompact_normPoly (K := K) h₁ h₂ h₃).exists_isMaxOn ⟨p₀, hp₀⟩
    hcont.continuousOn
  refine ⟨q.1, q.2, hq.1, hq.2.1, fun b'' e'' hO hT => ?_⟩
  obtain ⟨p, hp, hW⟩ := hnorm b'' e'' hO hT
  rw [← hW]; exact hmax hp

/-- **B1.8, first half** -/
theorem exists_opt (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hK : Nondeg K)
    {b e : Idx m₁ m₂ m₃ → ℝ} (h0 : Ord b e) (ht : Tri K b e) (hB : Big b e) :
    ∃ b' e', Opt K b' e' := by
  obtain ⟨hO1, hT1, hB1⟩ := balance h₁ h₂ h₃ hK h0 ht hB
  have hbal1 := bal_balance h₁ h₂ h₃ b e
  set e1 := e + lift (balc b e)
  obtain ⟨b', e', hO', hT', hmax⟩ := exists_max h₁ h₂ h₃ h0 ht
  have hbal' := bal_balance h₁ h₂ h₃ b' e'
  have hs' := sum_balc h₁ h₂ h₃ b' e'
  have hW' := Wf_shift b' e' h₁ h₂ h₃ hs'
  have hT2 := hT'.path_of_sum_zero hs' 1
  simp only [smul_zero, add_zero, one_smul] at hT2
  set e2 := e' + lift (balc b' e')
  have hTT := TT_pos h₁ h₂ h₃
  have hWle : Wf b e1 ≤ Wf b' e2 := hW' ▸ hmax _ _ hO1 hT1
  have hdiv : Wf b e1 / TT m₁ m₂ m₃ ≤ Wf b' e2 / TT m₁ m₂ m₃ :=
    div_le_div_of_nonneg_right hWle hTT.le
  have h4 := (big_of_bal hbal1).1 hB1
  have hb : b + (b' - b) = b' := by abel
  have he : e1 + (e2 - e1) = e2 := by abel
  have hO2 := path hK (δb := b' - b) (δe := e2 - e1) hO1
    (fun t ht01 => hT1.convex (by rw [hb, he]; exact hT2) ht01) (by
      intro t ht01 l
      have hm : ∀ l, ms (b + t • (b' - b)) (e1 + t • (e2 - e1)) l =
          Wf b e1 / TT m₁ m₂ m₃ + t * (Wf b' e2 / TT m₁ m₂ m₃ - Wf b e1 / TT m₁ m₂ m₃) := by
        intro l
        rw [ms_path, ← hbal1 l, ← hbal' l]
        simp only [ms, map_sub, Pi.sub_apply]; ring
      rw [Fin.sum_univ_three, hm, hm, hm, hm]
      have := mul_nonneg ht01.1 (sub_nonneg.2 hdiv)
      linarith)
  rw [hb, he] at hO2
  exact ⟨b', e2, hO2, hT2, hbal', (big_of_bal hbal').2 (by linarith),
    fun b'' e'' hO hT => hW' ▸ hmax _ _ hO hT⟩

/-! ### First-order conditions -/

theorem lp_fintype {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] (a : ι → J → ℝ)
    (b : ι → ℝ) (c x : J → ℝ) (hx : ∀ t, a t ⬝ᵥ x ≤ b t)
    (hmax : ∀ y, (∀ t, a t ⬝ᵥ y ≤ b t) → c ⬝ᵥ y ≤ c ⬝ᵥ x) :
    ∃ lam : ι → ℝ, (∀ t, 0 ≤ lam t) ∧ (∀ t, a t ⬝ᵥ x < b t → lam t = 0) ∧
      c = ∑ t, lam t • a t := by
  classical
  set E := (Fintype.equivFin J).symm
  have hd : ∀ u y : J → ℝ, (u ∘ E) ⬝ᵥ (y ∘ E) = u ⬝ᵥ y := fun u y =>
    comp_equiv_dotProduct_comp_equiv u y E
  obtain ⟨lam, h1, h2, h3⟩ := CirclePlan.Poly.lp_first_order (fun t => a t ∘ E) b (c ∘ E) (x ∘ E)
    (fun t => by rw [hd]; exact hx t) (fun y hy => by
      have hy' : y = (y ∘ E.symm) ∘ E := by funext i; simp
      rw [hy', hd, hd]
      exact hmax _ fun t => by have := hy t; rw [hy', hd] at this; exact this)
  refine ⟨lam, h1, fun t ht => h2 t (by rw [hd]; exact ht), ?_⟩
  funext v
  have := congrFun h3 (E.symm v)
  simpa [Finset.sum_apply] using this

theorem incidence_dot (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) (x : Idx m₁ m₂ m₃ → ℝ) :
    Trio.incidence i j k ⬝ᵥ x = tri i j k x := by
  simp [dotProduct, Trio.incidence, Fintype.sum_sum_type, tri_apply, Pi.single_apply, add_assoc]

/-- a maximizer has no improving feasible direction -/
theorem Opt.no_improve (hK : Nondeg K) {b e : Idx m₁ m₂ m₃ → ℝ} (h : Opt K b e)
    {δb δe : Idx m₁ m₂ m₃ → ℝ} (h1 : Tri K (b + δb) (e + δe)) :
    ∑ v, wt v * (δe v - δb v) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hS := hK b e h.ord h.tri h.big
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Ord (b + t • δb) (e + t • δe) :=
    eventually_ord (by simpa using hS)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Ord (b + t • δb) (e + t • δe) ∧ t ∈ Ioc (0 : ℝ) 1 :=
    (hev.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT zero_lt_one)
  obtain ⟨t, hO, ht⟩ := hev2.exists
  have := h.max _ _ hO (h.tri.convex h1 ⟨ht.1.le, ht.2⟩)
  rw [Wf_path] at this
  have := mul_pos ht.1 hcon
  linarith

/-- `w` is a nonnegative combination of the rows in `P` -/
def Matching (P : Fin m₁ → Fin m₂ → Fin m₃ → Prop) : Prop :=
  ∃ w : Fin m₁ → Fin m₂ → Fin m₃ → ℝ, (∀ i j k, 0 ≤ w i j k) ∧ (∀ i j k, w i j k ≠ 0 → P i j k) ∧
    ∀ x : Idx m₁ m₂ m₃ → ℝ, ∑ v, wt v * x v = ∑ i, ∑ j, ∑ k, w i j k * tri i j k x

/-- **B1.8**, starts -/
theorem Opt.left_matching (hK : Nondeg K) {b e : Idx m₁ m₂ m₃ → ℝ} (h : Opt K b e) :
    Matching fun i j k => Model.tri i j k b = K i j k := by
  obtain ⟨lam, h1, h2, h3⟩ := lp_fintype
    (fun t : Fin m₁ × Fin m₂ × Fin m₃ => -Trio.incidence t.1 t.2.1 t.2.2)
    (fun t => -(K t.1 t.2.1 t.2.2 : ℝ)) (fun v => -wt v) b
    (fun t => by rw [neg_dotProduct, incidence_dot]; exact neg_le_neg (h.tri _ _ _).1)
    (fun y hy => by
      have hT : Tri K (b + (y - b)) (e + 0) := by
        intro i j k
        have := hy (i, j, k)
        rw [neg_dotProduct, incidence_dot, neg_le_neg_iff] at this
        exact ⟨by rwa [add_sub_cancel], by rw [add_zero]; exact (h.tri i j k).2⟩
      have := h.no_improve hK hT
      simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      simp only [Pi.zero_apply, Pi.sub_apply, zero_sub, neg_sub, mul_sub,
        Finset.sum_sub_distrib] at this
      linarith)
  refine ⟨fun i j k => lam (i, j, k), fun _ _ _ => h1 _, fun i j k hne => ?_, fun x => ?_⟩
  · by_contra hc
    apply hne
    apply h2
    rw [neg_dotProduct, incidence_dot]
    exact neg_lt_neg (lt_of_le_of_ne (h.tri i j k).1 (Ne.symm hc))
  · have := congrArg (fun f => f ⬝ᵥ x) h3
    simp only [sum_dotProduct, smul_dotProduct, neg_dotProduct, incidence_dot, smul_eq_mul] at this
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_inj,
      Fintype.sum_prod_type] at this
    exact this

/-- **B1.8**, ends -/
theorem Opt.right_matching (hK : Nondeg K) {b e : Idx m₁ m₂ m₃ → ℝ} (h : Opt K b e) :
    Matching fun i j k => Model.tri i j k e = K i j k + 1 := by
  obtain ⟨lam, h1, h2, h3⟩ := lp_fintype
    (fun t : Fin m₁ × Fin m₂ × Fin m₃ => Trio.incidence t.1 t.2.1 t.2.2)
    (fun t => (K t.1 t.2.1 t.2.2 + 1 : ℝ)) (fun v => wt v) e
    (fun t => by rw [incidence_dot]; exact (h.tri _ _ _).2)
    (fun y hy => by
      have hT : Tri K (b + 0) (e + (y - e)) := by
        intro i j k
        have := hy (i, j, k)
        rw [incidence_dot] at this
        exact ⟨by rw [add_zero]; exact (h.tri i j k).1, by rwa [add_sub_cancel]⟩
      have := h.no_improve hK hT
      simp only [dotProduct]
      simp only [Pi.zero_apply, Pi.sub_apply, sub_zero, mul_sub, Finset.sum_sub_distrib] at this
      linarith)
  refine ⟨fun i j k => lam (i, j, k), fun _ _ _ => h1 _, fun i j k hne => ?_, fun x => ?_⟩
  · by_contra hc
    apply hne
    apply h2
    rw [incidence_dot]
    exact lt_of_le_of_ne (h.tri i j k).2 hc
  · have := congrArg (fun f => f ⬝ᵥ x) h3
    simp only [sum_dotProduct, smul_dotProduct, incidence_dot, smul_eq_mul] at this
    simp only [dotProduct, Fintype.sum_prod_type] at this
    exact this

end Model

end Circle
