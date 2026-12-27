import P.Linalg.TensorFacts
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Linalg/ModelDefs — the endpoint polytope of trios.md l.40–63 as a linear model (B1.7–B1.10)

A point is a pair `(b, e)` of vectors on `Idx m₁ m₂ m₃` (starts and ends of all arcs). Constraints:
`Ord` (weak cyclic order in each list) and `Tri` (the triple constraints with integers `K`). `SOrd`
is the strict form of `Ord`. `ms b e l` is the mass of list `l`, `Wf = Σ_l mass_l / m_l`, `TT = Σ 1/m_l`,
and `Big` is `a+b+c+min(a,b,c) > 1` (written without `min`).
The only input from outside linear algebra is `Nondeg K`: a feasible point with `Big` satisfies `SOrd`
(a consequence of B1.6, `polytope_bad`).

`path`: along an affine path on which `Tri` and `Big` hold, `Ord` propagates (continuous induction);
it replaces the "move until a width or gap vanishes" arguments of the source.
-/

open Matrix Module Set Topology

noncomputable section

namespace Circle

namespace Model

variable {m₁ m₂ m₃ : ℕ}

/-- strict order inside a list -/
def ltL : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Prop
  | Sum.inl i, Sum.inl i' => i < i'
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => j < j'
  | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => k < k'
  | _, _ => False

/-- the triple sum -/
def tri (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) : (Idx m₁ m₂ m₃ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x (Sum.inl i) + x (Sum.inr (Sum.inl j)) + x (Sum.inr (Sum.inr k))
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem tri_apply (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) (x : Idx m₁ m₂ m₃ → ℝ) :
    tri i j k x = x (Sum.inl i) + x (Sum.inr (Sum.inl j)) + x (Sum.inr (Sum.inr k)) := rfl

/-- the three counts -/
def cnt (m₁ m₂ m₃ : ℕ) : Fin 3 → ℕ := ![m₁, m₂, m₃]

/-- mass of list `l` -/
def ms (b e : Idx m₁ m₂ m₃ → ℝ) (l : Fin 3) : ℝ := uvec (e - b) l

/-- the vector constant `c l` on list `l` -/
def lift (c : Fin 3 → ℝ) : Idx m₁ m₂ m₃ → ℝ := fun v => c (listOf v)

/-- the weights `1/m_l` -/
def wt (v : Idx m₁ m₂ m₃) : ℝ := 1 / cnt m₁ m₂ m₃ (listOf v)

/-- `W = a/m + b/n + c/l` -/
def Wf (b e : Idx m₁ m₂ m₃ → ℝ) : ℝ := ∑ v, wt v * (e v - b v)

/-- `T = 1/m + 1/n + 1/l` -/
def TT (m₁ m₂ m₃ : ℕ) : ℝ := ∑ l, 1 / (cnt m₁ m₂ m₃ l : ℝ)

/-- weak cyclic order -/
def Ord (b e : Idx m₁ m₂ m₃ → ℝ) : Prop :=
  (∀ v, b v ≤ e v) ∧ (∀ v v', ltL v v' → e v ≤ b v') ∧
    ∀ v v', listOf v = listOf v' → e v' ≤ b v + 1

/-- strict cyclic order -/
def SOrd (b e : Idx m₁ m₂ m₃ → ℝ) : Prop :=
  (∀ v, b v < e v) ∧ (∀ v v', ltL v v' → e v < b v') ∧
    ∀ v v', listOf v = listOf v' → e v' < b v + 1

/-- the triple constraints -/
def Tri (K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ) (b e : Idx m₁ m₂ m₃ → ℝ) : Prop :=
  ∀ i j k, (K i j k : ℝ) ≤ tri i j k b ∧ tri i j k e ≤ K i j k + 1

/-- `F > 1` -/
def Big (b e : Idx m₁ m₂ m₃ → ℝ) : Prop := ∀ l, 1 < ∑ l', ms b e l' + ms b e l

/-- the consequence of B1.6 used here -/
def Nondeg (K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ) : Prop :=
  ∀ b e, Ord b e → Tri K b e → Big b e → SOrd b e

/-! ### Elementary identities -/

theorem uvec_lift (c : Fin 3 → ℝ) (l : Fin 3) :
    uvec (lift (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) c) l = cnt m₁ m₂ m₃ l * c l := by
  rw [uvec_apply, Finset.sum_filter]
  fin_cases l <;> simp [Fintype.sum_sum_type, listOf, lift, cnt]

theorem tri_lift (c : Fin 3 → ℝ) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    tri i j k (lift c) = ∑ l, c l := by
  rw [tri_apply, Fin.sum_univ_three]; rfl

theorem sum_wt_mul (x : Idx m₁ m₂ m₃ → ℝ) :
    ∑ v, wt v * x v = ∑ l, uvec x l / cnt m₁ m₂ m₃ l := by
  simp only [uvec_apply, Finset.sum_div]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun v : Idx m₁ m₂ m₃ => listOf v)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v hv => ?_
  rw [wt, (Finset.mem_filter.1 hv).2]; ring

theorem Wf_eq (b e : Idx m₁ m₂ m₃ → ℝ) : Wf b e = ∑ l, ms b e l / cnt m₁ m₂ m₃ l := by
  rw [Wf]; exact sum_wt_mul (e - b)

theorem ms_add (b e δb δe : Idx m₁ m₂ m₃ → ℝ) (l : Fin 3) :
    ms (b + δb) (e + δe) l = ms b e l + uvec δe l - uvec δb l := by
  simp only [ms, map_sub, map_add, Pi.sub_apply, Pi.add_apply]; ring

theorem ms_path (b e δb δe : Idx m₁ m₂ m₃ → ℝ) (t : ℝ) (l : Fin 3) :
    ms (b + t • δb) (e + t • δe) l = ms b e l + t * (uvec δe l - uvec δb l) := by
  rw [ms_add]; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem ms_nonneg {b e : Idx m₁ m₂ m₃ → ℝ} (h : Ord b e) (l : Fin 3) : 0 ≤ ms b e l := by
  rw [ms, uvec_apply]
  exact Finset.sum_nonneg fun v _ => sub_nonneg.2 (h.1 v)

theorem Ord.translate {b e : Idx m₁ m₂ m₃ → ℝ} (h : Ord b e) (c : Fin 3 → ℝ) :
    Ord (b + lift c) (e + lift c) := by
  have hl : ∀ v v' : Idx m₁ m₂ m₃, ltL v v' → listOf v = listOf v' := by
    rintro (v | v | v) (v' | v' | v') h <;> first | rfl | exact h.elim
  refine ⟨fun v => ?_, fun v v' hv => ?_, fun v v' hv => ?_⟩
  · simpa using h.1 v
  · have := h.2.1 v v' hv
    simp only [Pi.add_apply, lift, hl v v' hv]; linarith
  · have := h.2.2 v v' hv
    simp only [Pi.add_apply, lift, hv]; linarith

theorem ms_translate (b e : Idx m₁ m₂ m₃ → ℝ) (c : Fin 3 → ℝ) (l : Fin 3) :
    ms (b + lift c) (e + lift c) l = ms b e l := by rw [ms_add]; ring

theorem Tri.translate {K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ} {b e : Idx m₁ m₂ m₃ → ℝ} (h : Tri K b e)
    {c : Fin 3 → ℝ} (hc : ∑ l, c l = 0) : Tri K (b + lift c) (e + lift c) := by
  intro i j k
  rw [map_add, map_add, tri_lift, hc, add_zero, add_zero]; exact h i j k

/-! ### Continuous induction -/

theorem isClosed_ord (b e δb δe : Idx m₁ m₂ m₃ → ℝ) :
    IsClosed {t : ℝ | Ord (b + t • δb) (e + t • δe)} := by
  simp only [Ord, ofPred_and, ofPred_forall, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun v => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun v => isClosed_iInter fun v' => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun v => isClosed_iInter fun v' => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)

theorem eventually_ord {b e δb δe : Idx m₁ m₂ m₃ → ℝ} {x : ℝ}
    (h : SOrd (b + x • δb) (e + x • δe)) : ∀ᶠ t in 𝓝 x, Ord (b + t • δb) (e + t • δe) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  have e1 : ∀ᶠ t in 𝓝 x, ∀ v, b v + t * δb v < e v + t * δe v :=
    Filter.eventually_all.2 fun v =>
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (h1 v)
  have e2 : ∀ᶠ t in 𝓝 x, ∀ v v', ltL v v' → e v + t * δe v < b v' + t * δb v' :=
    Filter.eventually_all.2 fun v => Filter.eventually_all.2 fun v' =>
      Filter.eventually_imp_distrib_left.2 fun hv =>
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (h2 v v' hv)
  have e3 : ∀ᶠ t in 𝓝 x, ∀ v v', listOf v = listOf v' →
      e v' + t * δe v' < b v + t * δb v + 1 :=
    Filter.eventually_all.2 fun v => Filter.eventually_all.2 fun v' =>
      Filter.eventually_imp_distrib_left.2 fun hv =>
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (h3 v v' hv)
  filter_upwards [e1, e2, e3] with t t1 t2 t3
  exact ⟨fun v => (t1 v).le, fun v v' hv => (t2 v v' hv).le, fun v v' hv => (t3 v v' hv).le⟩

/-- **path lemma** -/
theorem path {K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ} (hK : Nondeg K) {b e δb δe : Idx m₁ m₂ m₃ → ℝ}
    (h0 : Ord b e) (htri : ∀ t ∈ Icc (0 : ℝ) 1, Tri K (b + t • δb) (e + t • δe))
    (hbig : ∀ t ∈ Icc (0 : ℝ) 1, Big (b + t • δb) (e + t • δe)) : Ord (b + δb) (e + δe) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ {t : ℝ | Ord (b + t • δb) (e + t • δe)} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · exact (isClosed_ord b e δb δe).inter isClosed_Icc
    · simpa using h0
    · rintro x ⟨hx, hx01⟩
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx01.1, hx01.2.le⟩
      exact mem_nhdsWithin_of_mem_nhds (eventually_ord (hK _ _ hx (htri x hx') (hbig x hx')))
  simpa using hsub (right_mem_Icc.2 zero_le_one)

end Model

end Circle
