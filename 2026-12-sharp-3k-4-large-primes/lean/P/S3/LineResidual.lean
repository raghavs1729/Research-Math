import P.Fuchs.RestrictRank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic

/-!
# The residual on the representatives (B3.1, focallocus.md l.37–40)

At `t = 0` the residual of `M(0, w, p)` has the shape `[[0, C], [−Cᵀ, R₀ + X(p)]]` with `X(p)` the
cross-product matrix (`X(p) z = z × p`), and `C`, `R₀` independent of `p`. If for generic `p` the
list-sum image of its kernel is the line through `p + F` (the line property), then `C = 0` and
`R₀ = X(F)` (`line_residual`): this is "the residual is the skew matrix of `p + F(v)`".
-/

open Matrix MvPolynomial Fuchs

noncomputable section

namespace S3

/-- the cross-product matrix, `X(p) z = z × p` -/
def Xp (p : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := fun i j => ∑ l, p l * lcF l i j

theorem Xp_apply (p : Fin 3 → ℂ) :
    Xp p = !![0, p 2, -p 1; -p 2, 0, p 0; p 1, -p 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xp, lcF, Fin.sum_univ_three]

theorem Xp_add (p p' : Fin 3 → ℂ) : Xp (p + p') = Xp p + Xp p' := by
  ext i j; simp [Xp, add_mul, Finset.sum_add_distrib]

theorem Xp_mulVec_self (p : Fin 3 → ℂ) : Xp p *ᵥ p = 0 := by
  rw [Xp_apply]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- a skew `3 × 3` matrix is a cross-product matrix -/
theorem eq_Xp_of_skew (R : Matrix (Fin 3) (Fin 3) ℂ) (hR : ∀ i j, R j i = -R i j) :
    R = Xp ![R 1 2, R 2 0, R 0 1] := by
  have hd : ∀ i, R i i = 0 := fun i => by
    have := hR i i; linear_combination this / 2
  rw [Xp_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hd, hR 0 1, hR 0 2, hR 1 2]

/-- identities that hold for generic `p` hold for all `p` -/
theorem eval_eq_zero_of_generic {σ : Type*} {q g : MvPolynomial σ ℂ} (hq : q ≠ 0)
    (h : ∀ p, eval p q ≠ 0 → eval p g = 0) (p : σ → ℂ) : eval p g = 0 := by
  have : g * q = 0 := MvPolynomial.funext fun x => by
    rw [map_mul, map_zero]
    by_cases hx : eval x q = 0
    · rw [hx, mul_zero]
    · rw [h x hx, zero_mul]
  rw [(mul_eq_zero.mp this).resolve_right hq, map_zero]

theorem line_residual {ρ : Type*} [Fintype ρ] (C : Matrix ρ (Fin 3) ℂ)
    (R₀ : Matrix (Fin 3) (Fin 3) ℂ) (hR₀ : ∀ i j, R₀ j i = -R₀ i j) (F : Fin 3 → ℂ)
    {q : MvPolynomial (Fin 3) ℂ} (hq : q ≠ 0)
    (h : ∀ p, eval p q ≠ 0 → ∀ z : Fin 3 → ℂ,
      (∃ y : ρ → ℂ, C *ᵥ z = 0 ∧ -Cᵀ *ᵥ y + (R₀ + Xp p) *ᵥ z = 0) ↔
        z ∈ Submodule.span ℂ {p + F}) :
    C = 0 ∧ R₀ = Xp F := by
  -- `C (p + F) = 0` for generic, hence all, `p`
  have hC : ∀ i, ∀ p : Fin 3 → ℂ, ∑ l, C i l * (p l + F l) = 0 := by
    intro i
    have := eval_eq_zero_of_generic (g := ∑ l, MvPolynomial.C (C i l) * (X l + MvPolynomial.C (F l)))
      hq (fun p hp => by
        obtain ⟨y, hy, -⟩ := (h p hp (p + F)).mpr (Submodule.mem_span_singleton_self _)
        have := congrFun hy i
        simpa [mulVec, dotProduct] using this)
    intro p; simpa using this p
  have hC0 : C = 0 := by
    ext i l
    have h0 := hC i 0
    have h1 := hC i (Pi.single l 1)
    simp only [Pi.zero_apply, zero_add] at h0
    simp only [Pi.single_apply, mul_add, Finset.sum_add_distrib, h0, add_zero] at h1
    simpa using h1
  refine ⟨hC0, ?_⟩
  set f : Fin 3 → ℂ := ![R₀ 1 2, R₀ 2 0, R₀ 0 1]
  have hf : R₀ = Xp f := eq_Xp_of_skew R₀ hR₀
  -- `f + p` lies on the line through `p + F`
  have hpar : ∀ i j, ∀ p : Fin 3 → ℂ,
      (f i + p i) * (p j + F j) - (f j + p j) * (p i + F i) = 0 := by
    intro i j
    have := eval_eq_zero_of_generic
      (g := (MvPolynomial.C (f i) + X i) * (X j + MvPolynomial.C (F j)) -
        (MvPolynomial.C (f j) + X j) * (X i + MvPolynomial.C (F i))) hq (fun p hp => by
        have hmem := (h p hp (f + p)).mp ⟨0, by rw [hC0]; simp, by
          rw [hC0, hf, ← Xp_add]; simp [Xp_mulVec_self]⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        have hi := congrFun hc i
        have hj := congrFun hc j
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi hj
        simp only [map_sub, map_mul, map_add, eval_C, eval_X]
        rw [← hi, ← hj]; ring)
    intro p; simpa using this p
  have hfF : f = F := by
    funext i
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    have h0 := hpar i j 0
    have h1 := hpar i j (Pi.single j 1)
    simp only [Pi.zero_apply, add_zero, zero_add] at h0
    simp only [Pi.single_apply, if_neg (Ne.symm hj), add_zero, zero_add, if_pos] at h1
    have : f i - F i = 0 := by linear_combination h1 - h0
    exact sub_eq_zero.mp this
  rw [hf, hfF]

/-- `line_residual` for a residual indexed by any type `κ`, with the representatives embedded by `r`:
`S(p) = S₀ + X(p)` on the representatives, `S₀` vanishing on pairs of other indices. -/
theorem line_residual' {κ : Type*} [Fintype κ] [DecidableEq κ] (r : Fin 3 → κ)
    (hr : Function.Injective r) (S₀ : Matrix κ κ ℂ) (hS₀ : ∀ a b, S₀ b a = -S₀ a b)
    (hEE : ∀ a b, a ∉ Set.range r → b ∉ Set.range r → S₀ a b = 0) (F : Fin 3 → ℂ)
    {q : MvPolynomial (Fin 3) ℂ} (hq : q ≠ 0)
    (h : ∀ p, eval p q ≠ 0 → ∀ c : Fin 3 → ℂ,
      (∃ z : κ → ℂ, (S₀ + Matrix.of (fun a b => ∑ i, ∑ j,
          (if a = r i ∧ b = r j then Xp p i j else 0))) *ᵥ z = 0 ∧ z ∘ r = c) ↔
        c ∈ Submodule.span ℂ {p + F}) :
    (∀ a l, a ∉ Set.range r → S₀ a (r l) = 0) ∧ ∀ i j, S₀ (r i) (r j) = Xp F i j := by
  classical
  set Xk : (Fin 3 → ℂ) → Matrix κ κ ℂ := fun p => Matrix.of fun a b => ∑ i, ∑ j,
    (if a = r i ∧ b = r j then Xp p i j else 0)
  have hXk : ∀ p i b, Xk p (r i) b = ∑ j, if b = r j then Xp p i j else 0 := by
    intro p i b
    simp only [Xk, of_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi; simp [hr.ne (Ne.symm hi)]
    · simp
  have hXk' : ∀ p a b, a ∉ Set.range r → Xk p a b = 0 := by
    intro p a b ha
    simp only [Xk, of_apply]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [if_neg (fun h => ha ⟨i, h.1.symm⟩)]
  -- the vector with prescribed values at the representatives and zero elsewhere
  set ext : (Fin 3 → ℂ) → κ → ℂ := fun c a => ∑ i, if a = r i then c i else 0
  have hext : ∀ c, ext c ∘ r = c := fun c => by
    funext i
    simp only [ext, Function.comp_apply]
    rw [Finset.sum_eq_single i (fun i' _ hi => by simp [hr.ne (Ne.symm hi)]) (by simp)]
    simp
  have hext0 : ∀ c a, a ∉ Set.range r → ext c a = 0 := fun c a ha =>
    Finset.sum_eq_zero fun i _ => by rw [if_neg (fun h => ha ⟨i, h.symm⟩)]
  -- rows away from the representatives only see the representative entries
  have hrow : ∀ (M : Matrix κ κ ℂ) (z : κ → ℂ) (a : κ),
      (∀ b, b ∉ Set.range r → M a b = 0) → (M *ᵥ z) a = ∑ l, M a (r l) * z (r l) := by
    intro M z a hM
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image r)) (fun b _ hb => by
      rw [hM b (fun ⟨l, hl⟩ => hb (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩)), zero_mul]),
      Finset.sum_image (fun i _ j _ h => hr h)]
  -- step 1: the cross entries vanish
  have hC : ∀ a, a ∉ Set.range r → ∀ p : Fin 3 → ℂ, ∑ l, S₀ a (r l) * (p l + F l) = 0 := by
    intro a ha
    have := eval_eq_zero_of_generic
      (g := ∑ l, MvPolynomial.C (S₀ a (r l)) * (X l + MvPolynomial.C (F l))) hq (fun p hp => by
        obtain ⟨z, hz, hzr⟩ := (h p hp (p + F)).mpr (Submodule.mem_span_singleton_self _)
        have e := congrFun hz a
        rw [hrow _ z a (fun b hb => by
          rw [Matrix.add_apply, hEE a b ha hb, zero_add]; exact hXk' p a b ha)] at e
        have e2 : ∀ l, (S₀ + Xk p) a (r l) = S₀ a (r l) := fun l => by
          rw [Matrix.add_apply, hXk' p a _ ha, add_zero]
        change ∑ l, (S₀ + Xk p) a (r l) * z (r l) = (0 : κ → ℂ) a at e
        simp only [e2, Pi.zero_apply] at e
        have hzr' : ∀ l, z (r l) = p l + F l := fun l => by
          simpa using congrFun hzr l
        simp only [hzr'] at e
        simpa using e)
    intro p; simpa using this p
  have hC0 : ∀ a l, a ∉ Set.range r → S₀ a (r l) = 0 := by
    intro a l ha
    have h0 := hC a ha 0
    have h1 := hC a ha (Pi.single l 1)
    simp only [Pi.zero_apply, zero_add] at h0
    simp only [Pi.single_apply, mul_add, Finset.sum_add_distrib, h0, add_zero] at h1
    simpa using h1
  refine ⟨hC0, ?_⟩
  -- step 2: the representative block, as in `line_residual`
  set R₀ : Matrix (Fin 3) (Fin 3) ℂ := fun i j => S₀ (r i) (r j)
  have hR₀ : ∀ i j, R₀ j i = -R₀ i j := fun i j => hS₀ _ _
  set f : Fin 3 → ℂ := ![R₀ 1 2, R₀ 2 0, R₀ 0 1]
  have hf : R₀ = Xp f := eq_Xp_of_skew R₀ hR₀
  have hpar : ∀ i j, ∀ p : Fin 3 → ℂ,
      (f i + p i) * (p j + F j) - (f j + p j) * (p i + F i) = 0 := by
    intro i j
    have := eval_eq_zero_of_generic
      (g := (MvPolynomial.C (f i) + X i) * (X j + MvPolynomial.C (F j)) -
        (MvPolynomial.C (f j) + X j) * (X i + MvPolynomial.C (F i))) hq (fun p hp => by
        have hker : (S₀ + Xk p) *ᵥ ext (f + p) = 0 := by
          funext a
          by_cases ha : a ∈ Set.range r
          · obtain ⟨i', rfl⟩ := ha
            rw [hrow _ _ _ (fun b hb => by
              rw [Matrix.add_apply, hS₀, hC0 b i' hb, neg_zero, zero_add, hXk]
              exact Finset.sum_eq_zero fun j _ => by rw [if_neg (fun h => hb ⟨j, h.symm⟩)])]
            have hz : ∀ l, ext (f + p) (r l) = f l + p l := fun l => by
              simpa using congrFun (hext (f + p)) l
            simp only [hz, Matrix.add_apply, hXk]
            have : ∀ l, (∑ j, if r l = r j then Xp p i' j else 0) = Xp p i' l := fun l => by
              rw [Finset.sum_eq_single l (fun j _ hj => by rw [if_neg (fun h => hj (hr h).symm)])
                (by simp)]; simp
            simp only [this]
            have key : ∀ x, S₀ (r i') (r x) + Xp p i' x = Xp (f + p) i' x := fun x => by
              rw [Xp_add, Matrix.add_apply, ← hf]
            have h2 := congrFun (Xp_mulVec_self (f + p)) i'
            simp only [mulVec, dotProduct, Pi.zero_apply, Pi.add_apply] at h2
            rw [Pi.zero_apply]
            simp_rw [key]
            exact h2
          · rw [hrow _ _ _ (fun b hb => by
              rw [Matrix.add_apply, hEE a b ha hb, zero_add]; exact hXk' p a b ha)]
            simp [hC0 a _ ha, hXk' p a _ ha]
        have hmem := (h p hp (f + p)).mp ⟨ext (f + p), hker, hext _⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        have hi := congrFun hc i
        have hj := congrFun hc j
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi hj
        simp only [map_sub, map_mul, map_add, eval_C, eval_X]
        rw [← hi, ← hj]; ring)
    intro p; simpa using this p
  have hfF : f = F := by
    funext i
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    have h0 := hpar i j 0
    have h1 := hpar i j (Pi.single j 1)
    simp only [Pi.zero_apply, add_zero, zero_add] at h0
    simp only [Pi.single_apply, if_neg (Ne.symm hj), add_zero, zero_add, if_pos] at h1
    have : f i - F i = 0 := by linear_combination h1 - h0
    exact sub_eq_zero.mp this
  intro i j
  have := congrFun (congrFun hf i) j
  rw [hfF] at this
  exact this

end S3
