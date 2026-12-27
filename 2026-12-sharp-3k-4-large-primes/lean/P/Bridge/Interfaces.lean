import P.Bridge.Defs

/-!
# Interfaces between the blocks (definitions only, no proofs)

`GoodLimit F` collects the properties of the limit of a sequence `F` of
extremal failures. `CircleModel F` adds the following conclusions: the limit group is
the circle and the cores are finite unions of closed arcs with the closed-sum equalities and local
optimality. Blocks §4–§9 use these structures as hypotheses.
-/

open Filter Topology MeasureTheory LowDensity
open scoped Pointwise

namespace BridgePlan

variable (F : FailSeq)

/-- Relative version of a subset of `Amb` inside the limit group. -/
def rel (G : AddSubgroup Amb) (S : Set Amb) : Set G := Subtype.val ⁻¹' S

/-- Constrained sides (l.794): the two smaller sides, and all three at `L = 4` (`α = 1/4`). -/
def Constrained (α : ℝ) (i : Fin 3) : Prop := i ≠ 2 ∨ α = 1 / 4

/-- **Output of §3** (3.0–3.8). -/
structure GoodLimit where
  L : LimitGroup F
  Cr : LimitCores F L
  α : ℝ
  ratio : Tendsto (fun n => ((F.r n : ℝ) + 3) / F.p n) Uf (𝓝 α)
  α_range : 4 / 63 ≤ α ∧ α ≤ 1 / 4
  /-- l.372–373: `a/p, b/p → α`, `c/p → 1 − 3α`. -/
  sizeA : Tendsto (fun n => ((F.A n).card : ℝ) / F.p n) Uf (𝓝 α)
  sizeB : Tendsto (fun n => ((F.B n).card : ℝ) / F.p n) Uf (𝓝 α)
  sizeC : Tendsto (fun n => ((F.C n).card : ℝ) / F.p n) Uf (𝓝 (1 - 3 * α))
  /-- l.358–363: frequencies with a large coefficient on some side are among the first `J` coordinates. -/
  spectral : ∀ ε > 0, ∃ J : ℕ, ∀ᶠ n in Uf, ∀ k : ZMod (F.p n), k ≠ 0 →
    (∃ i, ε * F.p n ≤ ‖∑ x ∈ F.X i n, @chi (F.p n) (F.fact n) k x‖) → ∃ j < J, L.freq n j = k
  /-- l.408–466: cores are regular closed in `G` with null boundary, agree with `D` a.e. -/
  regular : ∀ i, IsRegularClosed (rel L.G (Cr.core i))
  nullFrontier : ∀ i, (L.μ : Measure Amb) (Subtype.val '' frontier (rel L.G (Cr.core i))) = 0
  aeD : ∀ i, Cr.D i =ᵐ[(L.μ : Measure Amb)] Cr.core i
  openCore_eq : ∀ i, Subtype.val '' interior (rel L.G (Cr.core i)) = Cr.openCore i
  /-- l.403–407, 472–473: no nonzero period. -/
  aperiodic : ∀ i, ∀ g ∈ L.G, (∀ᵐ x ∂(L.μ : Measure Amb), x ∈ Cr.D i ↔ x + g ∈ Cr.D i) → g = 0
  /-- l.467–486: trace identities, for every permutation `(i, j, k)`. -/
  traceSub : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    Cr.K i + Cr.openCore j ⊆ (L.G : Set Amb) \ (-(Cr.core k))
  traceEq : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    Cr.K i + Cr.core j = (L.G : Set Amb) \ (-(Cr.openCore k))
  coreSubTrace : ∀ i, Cr.core i ⊆ Cr.K i

/-- Scaling `ℝ/ℤ ≃ ℝ/Nℤ`. -/
noncomputable def scaleTo (N : ℝ) (hN : N ≠ 0) : UnitAddCircle ≃+ AddCircle N :=
  AddCircle.equivAddCircle 1 N one_ne_zero hN

/-- **Output of §5** (5.1–5.10): `G ≅ 𝕋` through a character `χ`, and on the circle of
circumference `N = 1/α` the three cores `A i` are finite unions of nondegenerate closed arcs of
lengths `1, 1, N − 3`, with closed sums equal to complements of reflected open cores, aperiodic, and
locally optimal in measure (l.824–870, (1)); `ψ n` are the grid characters realizing `χ` on the
finite sides. -/
structure CircleModel extends GoodLimit F where
  χ : ContinuousAddMonoidHom Amb UnitAddCircle
  bij : Set.BijOn χ L.G Set.univ
  N : ℝ
  hNα : N * α = 1
  Npos : 0 < N
  A : Fin 3 → Set (AddCircle N)
  hA : ∀ i, A i = scaleTo N Npos.ne' '' (χ '' Cr.core i)
  K : Fin 3 → Set (AddCircle N)
  hK : ∀ i, K i = scaleTo N Npos.ne' '' (χ '' Cr.K i)
  cnt : Fin 3 → ℕ
  arcs : ∀ i, CirclePlan.IsArcUnion N (A i) (cnt i) true
  vol : @volume _ (@AddCircle.measureSpace N ⟨Npos⟩) (A 0) = 1 ∧
        @volume _ (@AddCircle.measureSpace N ⟨Npos⟩) (A 1) = 1 ∧
        @volume _ (@AddCircle.measureSpace N ⟨Npos⟩) (A 2) = ENNReal.ofReal (N - 3)
  avoid : (0 : AddCircle N) ∉ interior (A 0) + interior (A 1) + interior (A 2)
  sumEq : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → A i + A j = (-(interior (A k)))ᶜ
  traceEq' : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → K i + A j = (-(interior (A k)))ᶜ
  aperiodicA : ∀ i (t : AddCircle N), t +ᵥ A i = A i → t = 0
  /-- (1) of l.829–831 for open edits within a fixed radius, all sides (l.858–870). -/
  locallyOptimal : ∃ ρ > 0, ∀ V : Fin 3 → Set (AddCircle N), (∀ i, IsOpen (V i)) →
    (0 : AddCircle N) ∉ V 0 + V 1 + V 2 →
    (∀ i, @volume _ (@AddCircle.measureSpace N ⟨Npos⟩) (symmDiff (V i) (A i)) < ENNReal.ofReal ρ) →
    let g : Fin 3 → ℝ := fun i =>
      (@volume _ (@AddCircle.measureSpace N ⟨Npos⟩) (V i)).toReal -
      (@volume _ (@AddCircle.measureSpace N ⟨Npos⟩) (A i)).toReal
    ¬ (0 < g 0 + g 1 + g 2 ∧ ∀ i, Constrained α i → 0 < g 0 + g 1 + g 2 + g i)
  /-- Grid frequencies realizing `χ` (l.1007–1015). -/
  kfreq : (n : ℕ) → ZMod (F.p n)
  kfreq_ne : ∀ᶠ n in Uf, kfreq n ≠ 0
  realize : ∀ᶠ n in Uf, ∀ x : ZMod (F.p n), χ (L.φ n x) = (letI := F.fact n; ZMod.toAddCircle (kfreq n * x))

end BridgePlan
