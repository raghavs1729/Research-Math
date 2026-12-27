import Mathlib.RingTheory.RootsOfUnity.Complex
import P.S45.Separate
import P.Poly.CyclicNorm

/-!
# S45/Cover — B4.17, B4.18: from the data of the distinguished branch to (6) and (7)

* `separate` — if `∏_l G_l = c ∏_l H_l` with `G_l, H_l` nonzero in the variables of list `l`, then
  `G_l = c_l H_l` for each `l` (evaluate the variables of the other lists at a point where nothing
  vanishes).
* `cover_norm` — (7): `f(w^d, x) = c ∏_{j<d} F(ζ^j w, x)`; no power of `w` is needed, both sides being
  prime to `w`.
* `cover_factorization_of` — `CoverConclusion` (the corrected (6), (7) and the widths) from `CoverData`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-! ### Separation of lists (B4.18) -/

/-- a polynomial in the variables of list `l` -/
def SL (l : Fin 3) (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : Prop :=
  ∀ β ∈ p.support, ∀ a, β a ≠ 0 → listOf a = l

theorem SL.vars {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (h : SL l p) {a : Idx m₁ m₂ m₃}
    (ha : a ∈ p.vars) : listOf a = l := by
  obtain ⟨s, hs, hsa⟩ := (mem_vars_iff_mem_support a).1 ha
  exact h s hs a (Finsupp.mem_support_iff.1 hsa)

theorem sL_of_vars {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ}
    (h : ∀ a ∈ p.vars, listOf a = l) : SL l p := fun s hs a ha =>
  h a ((mem_vars_iff_mem_support a).2 ⟨s, hs, Finsupp.mem_support_iff.2 ha⟩)

theorem SL.mul {l : Fin 3} {p q : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hp : SL l p) (hq : SL l q) :
    SL l (p * q) := by
  classical
  refine sL_of_vars fun a ha => ?_
  rcases Finset.mem_union.1 (vars_mul p q ha) with h | h
  exacts [hp.vars h, hq.vars h]

theorem SL.one {l : Fin 3} : SL l (1 : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :=
  sL_of_vars fun a ha => by simp at ha

theorem SL.pow {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hp : SL l p) (n : ℕ) :
    SL l (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact SL.one
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem SL.prod {l : Fin 3} {ι : Type*} (s : Finset ι) {p : ι → MvPolynomial (Idx m₁ m₂ m₃) ℂ}
    (hp : ∀ i ∈ s, SL l (p i)) : SL l (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact SL.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

/-- keep the variables of list `l`, evaluate the others at `y` -/
def keep (l : Fin 3) (y : Idx m₁ m₂ m₃ → ℂ) :
    MvPolynomial (Idx m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  aeval fun a => if listOf a = l then X a else C (y a)

theorem keep_same {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (h : SL l p)
    (y : Idx m₁ m₂ m₃ → ℂ) : keep l y p = p := by
  have := hom_congr_vars (f₁ := (keep l y).toRingHom) (f₂ := RingHom.id _) (p₁ := p) (p₂ := p)
    (by ext <;> simp [keep]) (fun i hi _ => by simp [keep, h.vars hi]) rfl
  exact this

theorem keep_other {l k : Fin 3} (hlk : k ≠ l) {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (h : SL k p)
    (y : Idx m₁ m₂ m₃ → ℂ) : keep l y p = C (eval y p) := by
  have := hom_congr_vars (f₁ := (keep l y).toRingHom) (f₂ := (C).comp (eval y)) (p₁ := p) (p₂ := p)
    (by ext <;> simp [keep]) (fun i hi _ => by simp [keep, h.vars hi, hlk]) rfl
  exact this

theorem separate {G H : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hG : ∀ l, SL l (G l))
    (hH : ∀ l, SL l (H l)) (hG0 : ∀ l, G l ≠ 0) (hH0 : ∀ l, H l ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (h : ∏ l, G l = C c * ∏ l, H l) (l : Fin 3) : ∃ c' : ℂ, c' ≠ 0 ∧ G l = C c' * H l := by
  classical
  have hP : ∏ k, (G k * H k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero (hG0 k) (hH0 k)
  obtain ⟨y, hy⟩ : ∃ y, eval y (∏ k, (G k * H k)) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hP (MvPolynomial.funext fun y => by rw [hn y, map_zero])
  rw [map_prod, Finset.prod_ne_zero_iff] at hy
  have hy1 : ∀ k, eval y (G k) ≠ 0 ∧ eval y (H k) ≠ 0 := fun k => by
    have := hy k (Finset.mem_univ k)
    rw [map_mul] at this
    exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  have h1 := congrArg (keep l y) h
  have hC : keep l y (C c) = C c := by simp [keep]
  rw [map_mul, hC, map_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ← Finset.mul_prod_erase Finset.univ (fun k => keep l y (H k)) (Finset.mem_univ l),
    keep_same (hG l), keep_same (hH l),
    Finset.prod_congr rfl fun k hk => keep_other (Finset.mem_erase.1 hk).1 (hG k) y,
    Finset.prod_congr rfl fun k hk => keep_other (Finset.mem_erase.1 hk).1 (hH k) y,
    ← map_prod C, ← map_prod C] at h1
  set α := ∏ k ∈ Finset.univ.erase l, eval y (G k)
  set β := ∏ k ∈ Finset.univ.erase l, eval y (H k)
  have hα : α ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (hy1 k).1
  have hβ : β ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => (hy1 k).2
  refine ⟨c * β / α, div_ne_zero (mul_ne_zero hc hβ) hα, ?_⟩
  have h2 : (C α : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ≠ 0 := C_ne_zero.2 hα
  apply mul_right_cancel₀ h2
  have h3 : (C (c * β / α) * H l * C α : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = C (c * β) * H l := by
    rw [mul_right_comm, ← C_mul, div_mul_cancel₀ _ hα]
  rw [h3, h1, C_mul]; ring

/-! ### The norm (B4.17) -/

/-- polynomials in `w` over `ℂ[x]` -/
def toPoly : Pwx m₁ m₂ m₃ ≃ₐ[ℂ] Polynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ) :=
  optionEquivLeft ℂ (Idx m₁ m₂ m₃)

theorem toPoly_coverSubst (d : ℕ) (f : Pwx m₁ m₂ m₃) :
    toPoly (coverSubst d f) = Polynomial.expand _ d (toPoly f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [coverSubst, toPoly]
  | add p q hp hq => simp only [coverSubst, map_add] at *; rw [hp, hq]
  | mul_X p o hp =>
    simp only [coverSubst, map_mul] at *
    rw [hp]
    rcases o with _ | a <;> simp [toPoly]

theorem toPoly_rot (ζ : ℂ) (f : Pwx m₁ m₂ m₃) :
    toPoly (rot ζ f) = CirclePlan.Poly.CyclicNorm.rot (C ζ) (toPoly f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [rot, toPoly, CirclePlan.Poly.CyclicNorm.rot]
  | add p q hp hq =>
    simp only [rot, map_add, CirclePlan.Poly.CyclicNorm.rot, Polynomial.add_comp] at *
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [rot, map_mul, CirclePlan.Poly.CyclicNorm.rot, Polynomial.mul_comp] at *
    rw [hp]
    rcases o with _ | a <;> simp [toPoly]

theorem zetaPow_eq (d j : ℕ) : zetaPow d j = zetaPow d 1 ^ j := by
  rw [zetaPow, zetaPow, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

theorem zetaPow_primitive {d : ℕ} (hd : 0 < d) : IsPrimitiveRoot (zetaPow d 1) d := by
  have := Complex.isPrimitiveRoot_exp d hd.ne'
  rw [zetaPow]; convert this using 2; push_cast; ring

/-- **B4.17, (7)** -/
theorem cover_norm {d : ℕ} (hd : 0 < d) {f F : Pwx m₁ m₂ m₃} (hf : Irreducible f)
    (hF : Irreducible F) (hdvd : F ∣ coverSubst d f)
    (hconj : ∀ i < d, ∀ j < d, i ≠ j → ¬ Associated (rot (zetaPow d i) F) (rot (zetaPow d j) F)) :
    ∃ c : ℂ, c ≠ 0 ∧ coverSubst d f = C c * ∏ j : Fin d, rot (zetaPow d j) F := by
  have hζ : IsPrimitiveRoot (C (zetaPow d 1) : MvPolynomial (Idx m₁ m₂ m₃) ℂ) d :=
    (zetaPow_primitive hd).map_of_injective (C_injective _ _)
  have hrot : ∀ j, CirclePlan.Poly.CyclicNorm.rot
      ((C (zetaPow d 1) : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ^ j) (toPoly F) =
      toPoly (rot (zetaPow d j) F) := fun j => by
    rw [toPoly_rot, zetaPow_eq d j, map_pow]
  have key := CirclePlan.Poly.CyclicNorm.associated_expand_norm hζ hd
    ((MulEquiv.irreducible_iff toPoly.toMulEquiv).2 hf)
    ((MulEquiv.irreducible_iff toPoly.toMulEquiv).2 hF)
    (by have := map_dvd toPoly hdvd; rwa [toPoly_coverSubst] at this)
    (fun i hi j hj hij h => hconj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hij (by
      have h' : Associated (toPoly (rot (zetaPow d i) F)) (toPoly (rot (zetaPow d j) F)) := by
        rw [← hrot, ← hrot]; exact h
      simpa using h'.map toPoly.symm))
  have h2 : Associated (coverSubst d f) (∏ j : Fin d, rot (zetaPow d j) F) := by
    have h3 : Associated (toPoly (coverSubst d f)) (toPoly (∏ j : Fin d, rot (zetaPow d j) F)) := by
      rw [toPoly_coverSubst, map_prod, ← Finset.prod_range fun j => toPoly (rot (zetaPow d j) F)]
      refine key.trans (Associated.of_eq ?_)
      exact Finset.prod_congr rfl fun j _ => hrot j
    simpa using h3.map toPoly.symm
  obtain ⟨u, hu⟩ := h2.symm
  obtain ⟨c, hc, hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  exact ⟨c, hc.ne_zero, by rw [← hu, hcu, mul_comm]⟩

/-- the widths in (7) -/
theorem width_of_norm (T : Trio m₁ m₂ m₃) {d : ℕ} (hd : 0 < d) {f F : Pwx m₁ m₂ m₃} (hf : f ≠ 0)
    (hF : F ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (h : coverSubst d f = C c * ∏ j : Fin d, rot (zetaPow d j) F) :
    width T d F = width T 1 f := by
  have hz : ∀ j, zetaPow d j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hr : ∀ j, rot (zetaPow d j) F ≠ 0 := fun j =>
    ne_zero_of_support (rot_support (hz j) F) hF
  have h1 := congrArg (width T d) h
  rw [width_coverSubst T hd hf, width_mul' T d (C_ne_zero.2 hc)
    (Finset.prod_ne_zero_iff.2 fun (j : Fin d) _ => hr j), width_C T d hc, zero_add,
    width_prod T d _ _ fun (j : Fin d) _ => hr j,
    Finset.sum_congr rfl fun (j : Fin d) _ => width_rot T (hz j) d hF,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 hd.ne') h1).symm

/-! ### The conclusion -/

variable {T : Trio m₁ m₂ m₃} {a : ℝ} {f : Fin 3 → Pwx m₁ m₂ m₃} (cd : CoverData T a f)

/-- **B4.18, (6)** -/
theorem CoverData.eq6 (ha : a ≤ 1 / 2) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (l : Fin 3) :
    Eq6 T a cd.d l (cd.F l) := by
  classical
  choose lam hlam using cd.exists_list ha h₁ h₂ h₃
  have hDb : ∀ j, atOne (cd.D j) ≠ 0 := fun j => atOne_ne_zero (cd.D_prim j)
  obtain ⟨c, hc, hspec⟩ := cd.spec
  let G : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun l => atOne (cd.F l) *
    ∏ j ∈ Finset.univ.filter (fun j => lam j = l), atOne (cd.D j) ^ (cd.e j).toNat
  let H : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun l => uPoly l *
    ∏ j ∈ Finset.univ.filter (fun j => lam j = l), atOne (cd.D j) ^ (-cd.e j).toNat
  have hDs : ∀ l, ∀ j ∈ Finset.univ.filter (fun j => lam j = l), SL l (atOne (cd.D j)) := by
    intro l j hj
    have := (Finset.mem_filter.1 hj).2
    subst this
    exact atOne_onlyList (hlam j)
  have hfib : ∀ g : Fin cd.n → MvPolynomial (Idx m₁ m₂ m₃) ℂ,
      ∏ l, ∏ j ∈ Finset.univ.filter (fun j => lam j = l), g j = ∏ j, g j := fun g =>
    Finset.prod_fiberwise Finset.univ lam g
  obtain ⟨c', hc', h⟩ := separate (G := G) (H := H)
    (fun l => (show SL l (atOne (cd.F l)) from atOne_onlyList (cd.F_list l)).mul (SL.prod _ fun j hj => (hDs l j hj).pow _))
    (fun l => (show SL l (uPoly l) from uPoly_onlyList l).mul
      (SL.prod _ fun j hj => (hDs l j hj).pow _))
    (fun l => mul_ne_zero (atOne_ne_zero (cd.F_prim l))
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j)))
    (fun l => mul_ne_zero (uPoly_ne_zero h₁ h₂ h₃ l)
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hDb j))) hc (by
      simp only [G, H, Finset.prod_mul_distrib, hfib]
      rw [hspec, mul_assoc]) l
  let S := {j : Fin cd.n // lam j = l}
  let en : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have hre : ∀ {M : Type} [CommMonoid M] (g : Fin cd.n → M),
      ∏ i, g (en i) = ∏ j ∈ Finset.univ.filter (fun j => lam j = l), g j := fun g => by
    rw [Equiv.prod_comp en fun s : S => g s]
    exact (Finset.prod_subtype _ (by simp) g).symm
  refine ⟨Fintype.card S, fun i => cd.D (en i), fun i => -cd.e (en i), c', hc', fun i => ?_,
    fun i i' hii' => cd.D_ne _ _ fun h' => hii' (en.injective (Subtype.ext h')), cd.F_graph l, ?_, ?_⟩
  · refine ⟨?_, cd.D_irr _, cd.D_prim _, cd.D_hom _⟩
    have := hlam (en i)
    rwa [(en i).2] at this
  · simp only [neg_neg]
    rw [hre fun j => atOne (cd.D j) ^ (cd.e j).toNat, hre fun j => atOne (cd.D j) ^ (-cd.e j).toNat]
    refine h.trans ?_
    simp only [H]; ring
  · refine lt_of_le_of_lt (width_le_of_dvd T cd.d
      (Finset.prod_ne_zero_iff.2 fun j _ => cd.D_ne_zero j) ?_) cd.D_width
    rw [hre cd.D]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- **B4.16–B4.18**: (6) (corrected), (7) and the widths, from the outputs of B4.13–B4.15 -/
theorem cover_factorization_of (hf : ∀ l, Irreducible (f l)) (ha : a ≤ 1 / 2) (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (h₃ : 0 < m₃) : CoverConclusion T a f cd.d := by
  refine ⟨cd.hd, fun l => ⟨cd.F l, cd.F_list l, cd.F_irr l, cd.F_prim l, cd.F_hom l, ?_, ?_,
    cd.eq6 ha h₁ h₂ h₃ l⟩⟩
  · exact cover_norm cd.hd (hf l) (cd.F_irr l) (cd.F_dvd l) (cd.F_conj l)
  · obtain ⟨c, hc, h⟩ := cover_norm cd.hd (hf l) (cd.F_irr l) (cd.F_dvd l) (cd.F_conj l)
    exact width_of_norm T cd.hd (hf l).ne_zero (cd.F_irr l).ne_zero hc h

end S45

end Circle
