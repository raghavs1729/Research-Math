import P.Poly.Puiseux
import P.LibBundle.HahnDer

/-!
# LibBundle/PuiseuxField — the Puiseux series field inside `HahnSeries ℚ L` is algebraically closed

`ψ e : L((t)) → HahnSeries ℚ L`, `t ↦ t^{1/e}`; `Pfin L` is the union of their ranges (Puiseux series with
bounded denominators), a subfield. For `L` algebraically closed of characteristic `0` it is algebraically
closed (`isAlgClosed_Pfin`), from the Newton–Puiseux theorem of the tree (`CirclePlan.Poly.newton_puiseux`).
-/

open HahnSeries Polynomial

noncomputable section

namespace LibBundle

variable (L : Type*) [Field L]

theorem embDomain_embDomain {Γ Γ' Γ'' : Type*} [PartialOrder Γ] [PartialOrder Γ'] [PartialOrder Γ'']
    {R : Type*} [Zero R] (f : Γ ↪o Γ') (g : Γ' ↪o Γ'') (x : HahnSeries Γ R) :
    embDomain g (embDomain f x) = embDomain (f.trans g) x := by
  ext b
  by_cases hb : b ∈ Set.range (f.trans g)
  · obtain ⟨a, rfl⟩ := hb
    rw [embDomain_coeff]
    show (embDomain g (embDomain f x)).coeff (g (f a)) = _
    rw [embDomain_coeff, embDomain_coeff]
  · rw [embDomain_of_notMem_range hb]
    by_cases hb' : b ∈ Set.range g
    · obtain ⟨c, rfl⟩ := hb'
      rw [embDomain_coeff]
      have hc : c ∉ Set.range f := by
        rintro ⟨a, rfl⟩; exact hb ⟨a, rfl⟩
      rw [embDomain_of_notMem_range hc]
    · rw [embDomain_of_notMem_range hb']

/-- `k ↦ k/e` -/
def divE (e : ℕ) : ℤ →+ ℚ := (AddMonoidHom.mulLeft ((e : ℚ)⁻¹)).comp (Int.castAddHom ℚ)

theorem divE_apply (e : ℕ) (k : ℤ) : divE e k = (e : ℚ)⁻¹ * k := rfl

theorem divE_inj {e : ℕ} (he : 0 < e) : Function.Injective (divE e) := fun a b h => by
  rw [divE_apply, divE_apply] at h
  have he' : ((e : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast he.ne')
  exact_mod_cast mul_left_cancel₀ he' h

theorem divE_le {e : ℕ} (he : 0 < e) (a b : ℤ) : divE e a ≤ divE e b ↔ a ≤ b := by
  rw [divE_apply, divE_apply]
  have he' : (0 : ℚ) < (e : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast he)
  rw [mul_le_mul_iff_right₀ he']
  exact_mod_cast Iff.rfl

/-- `t ↦ t^{1/e}` -/
def ψ (e : ℕ) (he : 0 < e) : LaurentSeries L →+* HahnSeries ℚ L :=
  embDomainRingHom (divE e) (divE_inj he) (divE_le he)

theorem ψ_expandL (e e' : ℕ) (he : 0 < e) (he' : 0 < e') (y : LaurentSeries L) :
    ψ L (e * e') (Nat.mul_pos he he') (CirclePlan.Poly.expandL L e' he' y) = ψ L e he y := by
  show embDomain _ (embDomain _ y) = embDomain _ y
  rw [embDomain_embDomain]
  congr 1
  ext k
  simp only [RelEmbedding.coe_trans, Function.comp_apply]
  show divE (e * e') ((e' : ℤ) * k) = divE e k
  rw [divE_apply, divE_apply]
  push_cast
  have : (e' : ℚ) ≠ 0 := by exact_mod_cast he'.ne'
  have : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp

theorem range_ψ_mono (e e' : ℕ) (he : 0 < e) (he' : 0 < e') (h : HahnSeries ℚ L)
    (hh : h ∈ (ψ L e he).range) : h ∈ (ψ L (e * e') (Nat.mul_pos he he')).range := by
  obtain ⟨y, rfl⟩ := hh
  exact ⟨_, ψ_expandL L e e' he he' y⟩

theorem mem_range_ψ_of_eq {e₁ e₂ : ℕ} (h : e₁ = e₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    {x : HahnSeries ℚ L} (hx : x ∈ (ψ L e₁ he₁).range) : x ∈ (ψ L e₂ he₂).range := by
  subst h; exact hx

/-- the Puiseux series with bounded denominators -/
def Pfin : Subfield (HahnSeries ℚ L) where
  carrier := {h | ∃ e : ℕ, ∃ he : 0 < e, h ∈ (ψ L e he).range}
  zero_mem' := ⟨1, one_pos, 0, map_zero _⟩
  one_mem' := ⟨1, one_pos, 1, map_one _⟩
  add_mem' := by
    rintro a b ⟨e, he, ha⟩ ⟨e', he', hb⟩
    refine ⟨e * e', Nat.mul_pos he he', ?_⟩
    have h1 := range_ψ_mono L e e' he he' a ha
    have h2 := mem_range_ψ_of_eq L (mul_comm e' e) _ (Nat.mul_pos he he')
      (range_ψ_mono L e' e he' he b hb)
    exact add_mem h1 h2
  mul_mem' := by
    rintro a b ⟨e, he, ha⟩ ⟨e', he', hb⟩
    refine ⟨e * e', Nat.mul_pos he he', ?_⟩
    have h1 := range_ψ_mono L e e' he he' a ha
    have h2 := mem_range_ψ_of_eq L (mul_comm e' e) _ (Nat.mul_pos he he')
      (range_ψ_mono L e' e he' he b hb)
    exact mul_mem h1 h2
  neg_mem' := by
    rintro a ⟨e, he, y, rfl⟩
    exact ⟨e, he, -y, map_neg _ _⟩
  inv_mem' := by
    rintro a ⟨e, he, y, rfl⟩
    exact ⟨e, he, y⁻¹, map_inv₀ _ _⟩

theorem mem_Pfin_of_range {e : ℕ} (he : 0 < e) (y : LaurentSeries L) : ψ L e he y ∈ Pfin L :=
  ⟨e, he, y, rfl⟩

/-- finitely many elements of `Pfin` lie in one range -/
theorem Pfin_common (s : Finset ℕ) (c : ℕ → HahnSeries ℚ L) (hc : ∀ i ∈ s, c i ∈ Pfin L) :
    ∃ e : ℕ, ∃ he : 0 < e, ∀ i ∈ s, c i ∈ (ψ L e he).range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    obtain ⟨e, he, h⟩ := ih fun i hi => hc i (Finset.mem_insert_of_mem hi)
    obtain ⟨e', he', ha'⟩ := hc a (Finset.mem_insert_self a s)
    refine ⟨e * e', Nat.mul_pos he he', fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact mem_range_ψ_of_eq L (mul_comm e' e) _ _ (range_ψ_mono L e' e he' he _ ha')
    · exact range_ψ_mono L e e' he he' _ (h i hi)

/-- **the Puiseux field is algebraically closed** -/
theorem isAlgClosed_Pfin [IsAlgClosed L] [CharZero L] : IsAlgClosed (Pfin L) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  have hdeg : 0 < p.natDegree := Irreducible.natDegree_pos hirr
  obtain ⟨e, he, hc⟩ := Pfin_common L (Finset.range (p.natDegree + 1))
    (fun i => (p.coeff i : HahnSeries ℚ L)) (fun i _ => (p.coeff i).2)
  choose! y hy using hc
  set q : Polynomial (LaurentSeries L) :=
    ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (y i) * X ^ i with hq
  have hqc : ∀ i, q.coeff i = if i ∈ Finset.range (p.natDegree + 1) then y i else 0 := by
    intro i
    rw [hq, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hqmap : q.map (ψ L e he) = p.map (Pfin L).subtype := by
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hqc]
    split_ifs with hi
    · rw [hy i hi]; rfl
    · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simp only [Finset.mem_range] at hi; omega)]; rfl
  have hqdeg : q.natDegree = p.natDegree := by
    have h1 := congrArg Polynomial.natDegree hqmap
    rw [Polynomial.natDegree_map, Polynomial.natDegree_map] at h1
    exact h1
  obtain ⟨e', he', z, hz⟩ := CirclePlan.Poly.newton_puiseux q (by omega)
  refine ⟨⟨ψ L (e * e') (Nat.mul_pos he he') z, mem_Pfin_of_range L _ z⟩, ?_⟩
  apply (Pfin L).subtype_injective
  rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← hqmap]
  have hcomp : (ψ L (e * e') (Nat.mul_pos he he')).comp (CirclePlan.Poly.expandL L e' he') =
      ψ L e he := RingHom.ext fun y => ψ_expandL L e e' he he' y
  rw [← hcomp, ← Polynomial.map_map, Polynomial.eval_map]
  show Polynomial.eval₂ _ (ψ L (e * e') (Nat.mul_pos he he') z) _ = 0
  rw [Polynomial.eval₂_at_apply, Polynomial.IsRoot.def.mp hz, map_zero]

end LibBundle
