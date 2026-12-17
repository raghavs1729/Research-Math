/-
Proposition 7.2 of `largeprime/T63-sizes.md`: the removal lemma for three sets in `ZMod p`,
derived from mathlib's graph triangle removal lemma (`SimpleGraph.triangle_removal`) by the
Král'–Serra–Vena construction (vertex set `ZMod p × Fin 3`, edges `(u, i) ~ (u + x, i + 1)` for
`x ∈ A_i`).

Formally the vertex set is `ZMod p ⊕ ZMod p ⊕ ZMod p` and the graph is mathlib's
`SimpleGraph.TripartiteFromTriangles.graph` of the triangle indices `ksvIdx A₁ A₂ A₃`, the triples
`(a, b, c)` with `b - a ∈ A₁`, `c - b ∈ A₂`, `a - c ∈ A₃` (so its edges are exactly the edges of the
Král'–Serra–Vena graph that lie in a triangle, which changes nothing in the argument).
-/
import LowDensity.LargePrime.Defs
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

open Finset
open scoped Pointwise

namespace LowDensity

open SimpleGraph SimpleGraph.TripartiteFromTriangles Sum3

variable {p : ℕ} [Fact p.Prime]

/-! ### The graph and its triangles -/

/-- Triangle indices of the Král'–Serra–Vena graph: `(a, b, c)` with `b - a ∈ A₁`,
`c - b ∈ A₂`, `a - c ∈ A₃`. -/
def ksvIdx (A₁ A₂ A₃ : Finset (ZMod p)) : Finset (ZMod p × ZMod p × ZMod p) :=
  univ.filter (fun y => y.2.1 - y.1 ∈ A₁ ∧ y.2.2 - y.2.1 ∈ A₂ ∧ y.1 - y.2.2 ∈ A₃)

theorem mem_ksvIdx {A₁ A₂ A₃ : Finset (ZMod p)} {a b c : ZMod p} :
    (a, b, c) ∈ ksvIdx A₁ A₂ A₃ ↔ b - a ∈ A₁ ∧ c - b ∈ A₂ ∧ a - c ∈ A₃ := by
  simp [ksvIdx]

/-- `(a, b, c) ↦ (a, (b - a, c - b, a - c))` injects the triangle indices into
`ZMod p × {solutions of x₁ + x₂ + x₃ = 0}`. -/
theorem card_ksvIdx_le (A₁ A₂ A₃ : Finset (ZMod p)) :
    #(ksvIdx A₁ A₂ A₃) ≤ p * trip A₁ A₂ A₃ 0 := by
  have h : #(ksvIdx A₁ A₂ A₃) ≤
      #((univ : Finset (ZMod p)) ×ˢ (A₁ ×ˢ A₂ ×ˢ A₃).filter (fun x => x.1 + x.2.1 + x.2.2 = 0)) := by
    refine card_le_card_of_injOn (fun y => (y.1, (y.2.1 - y.1, y.2.2 - y.2.1, y.1 - y.2.2))) ?_ ?_
    · rintro ⟨a, b, c⟩ hy
      rw [mem_coe, mem_ksvIdx] at hy
      rw [mem_coe, mem_product, mem_filter, mem_product, mem_product]
      exact ⟨mem_univ _, ⟨hy.1, hy.2.1, hy.2.2⟩, by ring⟩
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h1, h2, -⟩ := h
      have hb : b = b' := by simpa using h1
      subst hb
      have hc : c = c' := by simpa using h2
      subst hc
      rfl
  rw [card_product, card_univ, ZMod.card] at h
  exact h

/-- Every triangle of the graph is an explicit triangle `{(a,1), (b,2), (c,3)}` with
`(a, b, c) ∈ ksvIdx A₁ A₂ A₃`; hence there are at most `p · T` triangles. -/
theorem ksv_card_cliqueFinset_le (A₁ A₂ A₃ : Finset (ZMod p)) :
    #((graph (ksvIdx A₁ A₂ A₃)).cliqueFinset 3) ≤ p * trip A₁ A₂ A₃ 0 := by
  refine le_trans ?_ (card_ksvIdx_le A₁ A₂ A₃)
  refine le_trans (card_le_card ?_) (card_image_le (f := toTriangle))
  intro s hs
  rw [mem_cliqueFinset_iff, is3Clique_iff] at hs
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hs
  obtain ⟨a, b, c, habc, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
  rw [mem_image]
  refine ⟨(a, b, c), ?_, ?_⟩
  · obtain ⟨c', hc'⟩ := Graph.in₀₁_iff.1 hab
    obtain ⟨b', hb'⟩ := Graph.in₀₂_iff.1 hac
    obtain ⟨a', ha'⟩ := Graph.in₁₂_iff.1 hbc
    rw [mem_ksvIdx] at hc' hb' ha' ⊢
    exact ⟨hc'.1, ha'.2.1, hb'.2.2⟩
  · rw [toTriangle_apply]
    exact habc

/-! ### Counting lemmas -/

/-- Double counting: if `(x, u) ↦ e x u` is injective, the pairs `(x, u)` with `x ∈ D` and
`e x u ∈ E` number at most `#E`. -/
theorem ksv_sum_card_filter_le {ι α β : Type*} [Fintype α] [DecidableEq β]
    (D : Finset ι) (E : Finset β) (e : ι → α → β)
    (he : ∀ x x' u u', e x u = e x' u' → x = x' ∧ u = u') :
    ∑ x ∈ D, #(univ.filter (fun u => e x u ∈ E)) ≤ #E := by
  have h : ∑ x ∈ D, #(univ.filter (fun u => e x u ∈ E)) =
      #((D ×ˢ (univ : Finset α)).filter (fun xu => e xu.1 xu.2 ∈ E)) := by
    rw [card_filter, sum_product]
    refine sum_congr rfl (fun x _ => ?_)
    rw [card_filter]
  rw [h]
  refine card_le_card_of_injOn (fun xu => e xu.1 xu.2) ?_ ?_
  · intro xu hxu
    rw [mem_coe, mem_filter] at hxu
    exact hxu.2
  · rintro ⟨x, u⟩ _ ⟨x', u'⟩ _ h
    obtain ⟨h1, h2⟩ := he _ _ _ _ h
    exact Prod.ext h1 h2

/-- The "heavy" elements `x ∈ A` (those with `3 · #{u : e x u ∈ E} ≥ p`) satisfy
`p · #heavy ≤ 3 · #E`. -/
theorem ksv_card_heavy_le {β : Type*} [DecidableEq β] (A : Finset (ZMod p)) (E : Finset β)
    (e : ZMod p → ZMod p → β) (he : ∀ x x' u u', e x u = e x' u' → x = x' ∧ u = u') :
    p * #(A.filter (fun x => p ≤ 3 * #(univ.filter (fun u => e x u ∈ E)))) ≤ 3 * #E := by
  calc p * #(A.filter (fun x => p ≤ 3 * #(univ.filter (fun u => e x u ∈ E))))
      = ∑ x ∈ A.filter (fun x => p ≤ 3 * #(univ.filter (fun u => e x u ∈ E))), p := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ A.filter (fun x => p ≤ 3 * #(univ.filter (fun u => e x u ∈ E))),
          3 * #(univ.filter (fun u => e x u ∈ E)) :=
        sum_le_sum (fun x hx => (mem_filter.1 hx).2)
    _ = 3 * ∑ x ∈ A.filter (fun x => p ≤ 3 * #(univ.filter (fun u => e x u ∈ E))),
          #(univ.filter (fun u => e x u ∈ E)) := by rw [mul_sum]
    _ ≤ 3 * #E := by
        gcongr
        exact ksv_sum_card_filter_le _ _ _ he

/-- Translation invariance of counting in `ZMod p`. -/
theorem ksv_card_filter_shift (P : ZMod p → Prop) [DecidablePred P] (a : ZMod p) :
    #(univ.filter (fun u => P (u + a))) = #(univ.filter P) := by
  refine card_nbij' (fun u => u + a) (fun v => v - a) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_coe, mem_filter] at hu ⊢
    exact ⟨mem_univ _, hu.2⟩
  · intro v hv
    rw [mem_coe, mem_filter] at hv ⊢
    exact ⟨mem_univ _, by simpa using hv.2⟩
  · intro u _
    simp
  · intro v _
    simp

/-! ### The edges `E_i(u, x)` -/

/-- The edge `E₁(u, x) = {(u, 1), (u + x, 2)}`. -/
def ksvE₁ (x u : ZMod p) : Sym2 (ZMod p ⊕ ZMod p ⊕ ZMod p) := s(in₀ u, in₁ (u + x))

/-- The edge `E₂(u, x) = {(u, 2), (u + x, 3)}`. -/
def ksvE₂ (x u : ZMod p) : Sym2 (ZMod p ⊕ ZMod p ⊕ ZMod p) := s(in₁ u, in₂ (u + x))

/-- The edge `E₃(u, x) = {(u, 3), (u + x, 1)}`. -/
def ksvE₃ (x u : ZMod p) : Sym2 (ZMod p ⊕ ZMod p ⊕ ZMod p) := s(in₂ u, in₀ (u + x))

theorem ksvE₁_inj {x x' u u' : ZMod p} (h : ksvE₁ x u = ksvE₁ x' u') : x = x' ∧ u = u' := by
  simp only [ksvE₁, Sym2.eq_iff, in₀, in₁, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    and_false, or_false] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨add_left_cancel h, rfl⟩

theorem ksvE₂_inj {x x' u u' : ZMod p} (h : ksvE₂ x u = ksvE₂ x' u') : x = x' ∧ u = u' := by
  simp only [ksvE₂, Sym2.eq_iff, in₁, in₂, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    and_false, or_false] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨add_left_cancel h, rfl⟩

theorem ksvE₃_inj {x x' u u' : ZMod p} (h : ksvE₃ x u = ksvE₃ x' u') : x = x' ∧ u = u' := by
  simp only [ksvE₃, Sym2.eq_iff, in₀, in₂, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    and_false, or_false] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨add_left_cancel h, rfl⟩

/-! ### Proposition 7.2 -/

set_option linter.unusedVariables false in
/-- Proposition 7.2 with mathlib's explicit removal constant: if the number of solutions of
`x₁ + x₂ + x₃ = 0` in `A₁ × A₂ × A₃` is less than `27 δ(κ/27) p²`, where
`δ = SimpleGraph.triangleRemovalBound`, then deleting at most `κ p` elements from each set
leaves no solution. -/
theorem removal_zmod (κ : ℝ) (hκ : 0 < κ) (A₁ A₂ A₃ : Finset (ZMod p))
    (hT : (trip A₁ A₂ A₃ 0 : ℝ) < 27 * SimpleGraph.triangleRemovalBound (κ / 27) * (p : ℝ) ^ 2) :
    ∃ D₁ D₂ D₃ : Finset (ZMod p), D₁ ⊆ A₁ ∧ D₂ ⊆ A₂ ∧ D₃ ⊆ A₃ ∧
      (D₁.card : ℝ) ≤ κ * p ∧ (D₂.card : ℝ) ≤ κ * p ∧ (D₃.card : ℝ) ≤ κ * p ∧
      Avoids (A₁ \ D₁) (A₂ \ D₂) (A₃ \ D₃) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := by exact_mod_cast hp0
  have hV : Fintype.card (ZMod p ⊕ ZMod p ⊕ ZMod p) = 3 * p := by
    rw [Fintype.card_sum, Fintype.card_sum, ZMod.card]; ring
  -- the graph has at most `p T < δ (3p)³` triangles
  have hG : (#((graph (ksvIdx A₁ A₂ A₃)).cliqueFinset 3) : ℝ) <
      triangleRemovalBound (κ / 27) * (Fintype.card (ZMod p ⊕ ZMod p ⊕ ZMod p) : ℝ) ^ 3 := by
    have h1 : (#((graph (ksvIdx A₁ A₂ A₃)).cliqueFinset 3) : ℝ) ≤ (p : ℝ) * trip A₁ A₂ A₃ 0 := by
      exact_mod_cast ksv_card_cliqueFinset_le A₁ A₂ A₃
    rw [hV]
    push_cast
    calc _ ≤ (p : ℝ) * trip A₁ A₂ A₃ 0 := h1
      _ < (p : ℝ) * (27 * triangleRemovalBound (κ / 27) * (p : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  -- triangle removal: a triangle-free `G' ≤ G` missing fewer than `(κ/27)(3p)²` edges
  obtain ⟨G', hle, hdec, hE, hfree⟩ := triangle_removal hG
  set E₀ := (graph (ksvIdx A₁ A₂ A₃)).edgeFinset \ G'.edgeFinset with hE₀
  have hE₀card : (#E₀ : ℝ) < κ * (p : ℝ) ^ 2 / 3 := by
    rw [hE₀, cast_card_sdiff (edgeFinset_mono hle)]
    rw [hV] at hE
    push_cast at hE
    have : κ / 27 * ((3 : ℝ) * p) ^ 2 = κ * (p : ℝ) ^ 2 / 3 := by ring
    linarith
  have hD : ∀ D : Finset (ZMod p), p * #D ≤ 3 * #E₀ → (#D : ℝ) ≤ κ * p := by
    intro D hD
    have h1 : (p : ℝ) * #D ≤ 3 * #E₀ := by exact_mod_cast hD
    have h2 : (p : ℝ) * #D < (p : ℝ) * (κ * p) := by
      have : (p : ℝ) * (κ * p) = 3 * (κ * (p : ℝ) ^ 2 / 3) := by ring
      linarith
    exact (lt_of_mul_lt_mul_left h2 hp.le).le
  -- `D_i`: the `x ∈ A_i` with at least `p/3` of the edges `E_i(·, x)` removed
  refine ⟨A₁.filter (fun x => p ≤ 3 * #(univ.filter (fun u => ksvE₁ x u ∈ E₀))),
    A₂.filter (fun x => p ≤ 3 * #(univ.filter (fun u => ksvE₂ x u ∈ E₀))),
    A₃.filter (fun x => p ≤ 3 * #(univ.filter (fun u => ksvE₃ x u ∈ E₀))),
    filter_subset _ _, filter_subset _ _, filter_subset _ _,
    hD _ (ksv_card_heavy_le _ _ _ (fun _ _ _ _ h => ksvE₁_inj h)),
    hD _ (ksv_card_heavy_le _ _ _ (fun _ _ _ _ h => ksvE₂_inj h)),
    hD _ (ksv_card_heavy_le _ _ _ (fun _ _ _ _ h => ksvE₃_inj h)), ?_⟩
  intro a ha b hb c hc habc
  simp only [mem_sdiff, mem_filter, not_and, not_le] at ha hb hc
  have ha' := ha.2 ha.1
  have hb' := hb.2 hb.1
  have hc' := hc.2 hc.1
  -- each triangle `Δ(u) = {(u,1), (u+a,2), (u+a+b,3)}` contains a removed edge
  have hcov : ∀ u : ZMod p,
      ksvE₁ a u ∈ E₀ ∨ ksvE₂ b (u + a) ∈ E₀ ∨ ksvE₃ c (u + (a + b)) ∈ E₀ := by
    intro u
    have hmem : (u, u + a, u + a + b) ∈ ksvIdx A₁ A₂ A₃ := by
      rw [mem_ksvIdx]
      refine ⟨by simpa using ha.1, by simpa using hb.1, ?_⟩
      have : u - (u + a + b) = c := by linear_combination -habc
      rw [this]; exact hc.1
    have hG3 := toTriangle_is3Clique hmem
    rw [toTriangle_apply, is3Clique_triple_iff] at hG3
    have hG'3 : ¬ G'.IsNClique 3 {in₀ u, in₁ (u + a), in₂ (u + a + b)} := hfree _
    rw [is3Clique_triple_iff] at hG'3
    have hu : u + (a + b) + c = u := by linear_combination habc
    simp only [hE₀, mem_sdiff, mem_edgeFinset, mem_edgeSet, ksvE₁, ksvE₂, ksvE₃, hu]
    rw [← add_assoc]
    rw [adj_comm (graph (ksvIdx A₁ A₂ A₃)) (in₂ _), adj_comm G' (in₂ _)]
    tauto
  -- so `p ≤ c₁(a) + c₂(b) + c₃(c) < p/3 + p/3 + p/3`
  have hsum : p ≤ #(univ.filter (fun u => ksvE₁ a u ∈ E₀)) +
      #(univ.filter (fun u => ksvE₂ b (u + a) ∈ E₀)) +
      #(univ.filter (fun u => ksvE₃ c (u + (a + b)) ∈ E₀)) := by
    calc p = #(univ : Finset (ZMod p)) := by rw [card_univ, ZMod.card]
      _ ≤ #(univ.filter (fun u => ksvE₁ a u ∈ E₀) ∪ univ.filter (fun u => ksvE₂ b (u + a) ∈ E₀) ∪
            univ.filter (fun u => ksvE₃ c (u + (a + b)) ∈ E₀)) := by
          apply card_le_card
          intro u _
          simp only [mem_union, mem_filter, mem_univ, true_and]
          rcases hcov u with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      _ ≤ _ := (card_union_le _ _).trans (by gcongr; exact card_union_le _ _)
  have h2 := ksv_card_filter_shift (fun u => ksvE₂ b u ∈ E₀) a
  have h3 := ksv_card_filter_shift (fun u => ksvE₃ c u ∈ E₀) (a + b)
  omega

end LowDensity

#print axioms LowDensity.removal_zmod
