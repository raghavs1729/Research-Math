import P.QD.CPSubfield

/-!
# QD/CPFamily — a polynomial spanning family for the solutions of a linear system with rational coefficients

Source: `w3-norm.tex` l.216 ("`L_i ∩ ker n_i` has a basis rational in `(w,x)`"), with denominators cleared.

`R` a domain with fraction field `K₀` (`R = ℂ[w,x]`), `g : R → Ω` injective into a field (`g = evw w`), `f : K₀ → Ω` its
extension, `A : ρ → ι → K₀` a linear system.

* `exists_poly_family`: there are `N_1, …, N_k : ι → R` such that every `Ω`-combination of the `g ∘ N_s` solves the
  system over `Ω`, and every solution over `Ω` is such a combination.
-/

noncomputable section

namespace Circle.CP

variable {R K₀ Ω : Type*} [CommRing R] [IsDomain R] [Field K₀] [Algebra R K₀] [IsFractionRing R K₀] [Field Ω]
  {ι ρ : Type*} [Fintype ι]

/-- the solutions over `K₀` -/
def solSpace (A : ρ → ι → K₀) : Submodule K₀ (ι → K₀) where
  carrier := {v | ∀ r, ∑ a, A r a * v a = 0}
  add_mem' := by
    intro u v hu hv r
    have : ∑ a, A r a * (u + v) a = ∑ a, A r a * u a + ∑ a, A r a * v a := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, mul_add]
    rw [this, hu r, hv r, add_zero]
  zero_mem' := by
    intro r
    exact Finset.sum_eq_zero fun a _ => by rw [Pi.zero_apply, mul_zero]
  smul_mem' := by
    intro c v hv r
    have : ∑ a, A r a * (c • v) a = c * ∑ a, A r a * v a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hv r, mul_zero]

/-- **a polynomial spanning family of the solution space over `Ω`** -/
theorem exists_poly_family (g : R →+* Ω) (hg : Function.Injective g) (A : ρ → ι → K₀) :
    ∃ (k : ℕ) (N : Fin k → ι → R),
      (∀ c : Fin k → Ω, ∀ r, ∑ a, IsFractionRing.lift (K := K₀) hg (A r a) * (∑ s, c s * g (N s a)) = 0) ∧
      ∀ y : ι → Ω, (∀ r, ∑ a, IsFractionRing.lift (K := K₀) hg (A r a) * y a = 0) →
        ∃ c : Fin k → Ω, ∀ a, y a = ∑ s, c s * g (N s a) := by
  classical
  set f : K₀ →+* Ω := IsFractionRing.lift (K := K₀) hg with hf
  have hfg : ∀ n : R, f (algebraMap R K₀ n) = g n := fun n => IsFractionRing.lift_algebraMap hg n
  let V := solSpace A
  let b := Module.finBasis K₀ V
  let k := Module.finrank K₀ V
  -- clear denominators
  let T : Finset K₀ := (Finset.univ : Finset (Fin k × ι)).image fun p => (b p.1 : ι → K₀) p.2
  obtain ⟨⟨D, hD⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) T
  have hN : ∀ (s : Fin k) (a : ι), ∃ n : R, algebraMap R K₀ n = algebraMap R K₀ D * (b s : ι → K₀) a := by
    intro s a
    obtain ⟨n, hn⟩ := hint ((b s : ι → K₀) a) (Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩)
    exact ⟨n, by rw [hn, Algebra.smul_def]⟩
  choose N hNeq using hN
  have hD0 : g D ≠ 0 := fun h => nonZeroDivisors.ne_zero hD (hg (h.trans (map_zero g).symm))
  have hgN : ∀ s a, g (N s a) = g D * f ((b s : ι → K₀) a) := by
    intro s a
    rw [← hfg, hNeq, map_mul, hfg]
  have hsol : ∀ (s : Fin k) (r : ρ), ∑ a, f (A r a) * f ((b s : ι → K₀) a) = 0 := by
    intro s r
    have h1 : ∑ a, A r a * (b s : ι → K₀) a = 0 := (b s).2 r
    have h2 := congrArg f h1
    rw [map_sum, map_zero] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun a _ => (map_mul f _ _).symm
  refine ⟨k, N, fun c r => ?_, fun y hy => ?_⟩
  · have : ∑ a, f (A r a) * (∑ s, c s * g (N s a)) =
        ∑ s, c s * g D * ∑ a, f (A r a) * f ((b s : ι → K₀) a) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hgN]; ring
    rw [this]
    exact Finset.sum_eq_zero fun s _ => by rw [hsol s r, mul_zero]
  · have h1 := mem_span_of_subfield_system f A y hy
    have h2 : Submodule.span Ω {u : ι → Ω | ∃ v : ι → K₀, (∀ r, ∑ a, A r a * v a = 0) ∧ u = fun a => f (v a)} ≤
        Submodule.span Ω (Set.range fun s : Fin k => fun a => f ((b s : ι → K₀) a)) := by
      rw [Submodule.span_le]
      rintro u ⟨v, hv, rfl⟩
      have hv' : v ∈ V := hv
      have h3 : v = ∑ s, b.repr ⟨v, hv'⟩ s • (b s : ι → K₀) := by
        have := congrArg (Subtype.val) (b.sum_repr ⟨v, hv'⟩)
        exact this.symm.trans (by rw [Submodule.coe_sum]; rfl)
      have h4 : (fun a => f (v a)) = ∑ s, f (b.repr ⟨v, hv'⟩ s) • fun a => f ((b s : ι → K₀) a) := by
        funext a
        conv_lhs => rw [h3]
        rw [Finset.sum_apply, Finset.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
      rw [h4]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (h2 h1)
    refine ⟨fun s => c' s / g D, fun a => ?_⟩
    rw [← hc', Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hgN]
    field_simp

end Circle.CP
