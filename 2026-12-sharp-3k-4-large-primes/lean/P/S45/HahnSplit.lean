import P.Poly.Puiseux
import P.S45.HahnDer

/-!
# S45/HahnSplit — Puiseux series inside Hahn series; algebraic extensions embed (input of B4.10)

`phi e` sends a Laurent series in `s` to the Hahn series in `t` with `s = t^{1/e}`. By the
Newton–Puiseux theorem (`CirclePlan.Poly.newton_puiseux`, block `poly`), every polynomial over the image
of `phi e` splits in `HahnSeries ℚ F` (`splits_map_phi`), for `F` algebraically closed of characteristic
zero. Hence an algebraic extension `L/K` embeds into `HahnSeries ℚ F` over any `j : K → HahnSeries ℚ F`
with values in the image of some `phi e` (`exists_embedding`).
-/

open HahnSeries Polynomial

noncomputable section

namespace Circle.S45.Hahn

variable {F : Type*} [Field F]

theorem embDomain_comp {Γ Γ' Γ'' R : Type*} [PartialOrder Γ] [PartialOrder Γ'] [PartialOrder Γ'']
    [Zero R] (f : Γ ↪o Γ') (g : Γ' ↪o Γ'') (h : Γ ↪o Γ'') (hfg : ∀ a, g (f a) = h a)
    (x : HahnSeries Γ R) : embDomain g (embDomain f x) = embDomain h x := by
  ext b
  by_cases hb : b ∈ Set.range h
  · obtain ⟨a, rfl⟩ := hb
    rw [← hfg, embDomain_coeff, embDomain_coeff, hfg, embDomain_coeff]
  · rw [embDomain_of_notMem_range hb]
    by_cases hb' : b ∈ Set.range g
    · obtain ⟨c, rfl⟩ := hb'
      rw [embDomain_coeff]
      apply embDomain_of_notMem_range
      rintro ⟨a, rfl⟩
      exact hb ⟨a, (hfg a).symm⟩
    · exact embDomain_of_notMem_range hb'

/-- `n ↦ n / e` -/
def divHom (e : ℕ) : ℤ →+ ℚ where
  toFun n := (n : ℚ) / e
  map_zero' := by simp
  map_add' a b := by push_cast; ring

theorem divHom_apply (e : ℕ) (n : ℤ) : divHom e n = (n : ℚ) / e := rfl

theorem divHom_injective {e : ℕ} (he : 0 < e) : Function.Injective (divHom e) := by
  intro a b h
  rw [divHom_apply, divHom_apply] at h
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  exact_mod_cast (div_left_inj₀ he').1 h

theorem divHom_le {e : ℕ} (he : 0 < e) (a b : ℤ) : divHom e a ≤ divHom e b ↔ a ≤ b := by
  rw [divHom_apply, divHom_apply, div_le_div_iff_of_pos_right (by exact_mod_cast he)]
  exact_mod_cast Iff.rfl

/-- `s ↦ t^{1/e}` -/
def phi (F : Type*) [Field F] (e : ℕ) (he : 0 < e) : LaurentSeries F →+* HahnSeries ℚ F :=
  embDomainRingHom (divHom e) (divHom_injective he) (divHom_le he)

theorem phi_expandL (e e' : ℕ) (he : 0 < e) (he' : 0 < e') (x : LaurentSeries F) :
    phi F (e * e') (Nat.mul_pos he he') (CirclePlan.Poly.expandL F e' he' x) = phi F e he x := by
  refine embDomain_comp _ _ _ (fun a => ?_) x
  change divHom (e * e') ((e' : ℤ) * a) = divHom e a
  rw [divHom_apply, divHom_apply]
  have h1 : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have h2 : (e' : ℚ) ≠ 0 := by exact_mod_cast he'.ne'
  push_cast
  field_simp

theorem phi_comp_expandL (e e' : ℕ) (he : 0 < e) (he' : 0 < e') :
    (phi F (e * e') (Nat.mul_pos he he')).comp (CirclePlan.Poly.expandL F e' he') = phi F e he :=
  RingHom.ext (phi_expandL e e' he he')

/-- every polynomial over the image of `phi e` splits in `HahnSeries ℚ F` -/
theorem splits_map_phi [IsAlgClosed F] [CharZero F] :
    ∀ (n : ℕ) (f : (LaurentSeries F)[X]), f.natDegree = n → ∀ (e : ℕ) (he : 0 < e),
      (f.map (phi F e he)).Splits := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hfn e he
  by_cases hn : n ≤ 1
  · exact Splits.of_natDegree_le_one ((natDegree_map_le).trans (hfn ▸ hn))
  replace hn : 1 < n := by omega
  obtain ⟨e', he', y, hy⟩ := CirclePlan.Poly.newton_puiseux f (by omega)
  set g := f.map (CirclePlan.Poly.expandL F e' he')
  have hgn : g.natDegree = n := by rw [natDegree_map, hfn]
  set q := g /ₘ (X - Polynomial.C y)
  have hg : g = (X - Polynomial.C y) * q := (mul_divByMonic_eq_iff_isRoot.2 hy).symm
  have hqn : q.natDegree = n - 1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C y), hgn, natDegree_X_sub_C]
  have hf : f.map (phi F e he) = g.map (phi F (e * e') (Nat.mul_pos he he')) := by
    rw [Polynomial.map_map, phi_comp_expandL]
  rw [hf, hg, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

  exact (Splits.X_sub_C _).mul (ih (n - 1) (by omega) q hqn _ _)

/-- an algebraic extension embeds over a map with Puiseux values -/
theorem exists_embedding [IsAlgClosed F] [CharZero F] {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] (e : ℕ) (he : 0 < e) (j₀ : K →+* LaurentSeries F) :
    ∃ ι : L →+* HahnSeries ℚ F, ∀ c : K, ι (algebraMap K L c) = phi F e he (j₀ c) := by
  let _ : Algebra K (HahnSeries ℚ F) := ((phi F e he).comp j₀).toAlgebra
  have hK : ∀ s : L, IsIntegral K s ∧ ((minpoly K s).map (algebraMap K (HahnSeries ℚ F))).Splits := by
    intro s
    refine ⟨Algebra.IsIntegral.isIntegral s, ?_⟩
    have : algebraMap K (HahnSeries ℚ F) = (phi F e he).comp j₀ := rfl
    rw [this, ← Polynomial.map_map]
    exact splits_map_phi _ _ rfl e he
  obtain ⟨ι⟩ := IntermediateField.nonempty_algHom_of_splits hK
  exact ⟨ι.toRingHom, fun c => ι.commutes c⟩

end Circle.S45.Hahn
