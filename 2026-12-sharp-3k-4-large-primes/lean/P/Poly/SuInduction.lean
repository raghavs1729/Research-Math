import Mathlib

/-!
# M12 Step 4: the induction over subspaces (vector algebra)

w3-mono.tex, proof of Theorem `thm:w3-onelist`, Step 4. For a real subspace `L` of matrices closed under the
commutator, `SuIn L W` says that `skw x e = x e* − e x*` lies in `L` for all orthogonal `x, e ∈ W`
(these span `su(W)`). Proved here:
* `skw_conj`: `g (skw x e) g* = skw (g x) (g e)`;
* `suIn_sup`: if `SuIn L W`, `SuIn L W'` and a unit vector `e` lies in `W ⊓ W'`, then `SuIn L (W ⊔ W')`
  (decomposition along `e` and the bracket identity
  `[skw y e, skw y' e] = −skw y y' + (⟨y',y⟩ − ⟨y,y'⟩) e e*` for `y, y' ⊥ e`).
-/

open Matrix

namespace CirclePlan.Poly

variable {b : ℕ}

/-- `x e* − e x*` -/
def skw (x e : Fin b → ℂ) : Matrix (Fin b) (Fin b) ℂ :=
  vecMulVec x (star e) - vecMulVec e (star x)

/-- `su(W) ⊆ L`, through the generators `skw x e`, `x ⊥ e` -/
def SuIn (L : Submodule ℝ (Matrix (Fin b) (Fin b) ℂ)) (W : Submodule ℂ (Fin b → ℂ)) : Prop :=
  ∀ x ∈ W, ∀ e ∈ W, star e ⬝ᵥ x = 0 → skw x e ∈ L

theorem skw_add_left (x y e : Fin b → ℂ) : skw (x + y) e = skw x e + skw y e := by
  simp only [skw, star_add, vecMulVec_add, add_vecMulVec]; abel

theorem skw_sub_left (x y e : Fin b → ℂ) : skw (x - y) e = skw x e - skw y e := by
  simp only [skw, star_sub, vecMulVec_sub, sub_vecMulVec]; abel

theorem skw_self (e : Fin b → ℂ) : skw e e = 0 := sub_self _

theorem skw_smul_self (c : ℂ) (e : Fin b → ℂ) :
    skw (c • e) e = (c - star c) • vecMulVec e (star e) := by
  simp only [skw, star_smul, smul_vecMulVec, vecMulVec_smul, sub_smul]

theorem conj_vecMulVec (g : Matrix (Fin b) (Fin b) ℂ) (x y : Fin b → ℂ) :
    g * vecMulVec x (star y) * star g = vecMulVec (g *ᵥ x) (star (g *ᵥ y)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum, star_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem skw_conj (g : Matrix (Fin b) (Fin b) ℂ) (x e : Fin b → ℂ) :
    g * skw x e * star g = skw (g *ᵥ x) (g *ᵥ e) := by
  rw [skw, mul_sub, sub_mul, conj_vecMulVec, conj_vecMulVec]
  rfl

theorem skw_decomp (e y y' : Fin b → ℂ) (α β : ℂ) (he : star e ⬝ᵥ e = 1)
    (hy : star e ⬝ᵥ y = 0) (hy' : star e ⬝ᵥ y' = 0) (hy2 : star y ⬝ᵥ e = 0) (hy2' : star y' ⬝ᵥ e = 0)
    (h : star y' ⬝ᵥ y + star β * α = 0) (h' : star y ⬝ᵥ y' + star α * β = 0) :
    skw (y + α • e) (y' + β • e) =
      -(skw y e * skw y' e - skw y' e * skw y e) + skw (star β • y) e - skw (star α • y') e := by
  have h1 : star y' ⬝ᵥ y = -(star β * α) := eq_neg_of_add_eq_zero_left h
  have h2 : star y ⬝ᵥ y' = -(star α * β) := eq_neg_of_add_eq_zero_left h'
  simp only [skw, star_add, star_smul, sub_mul, mul_sub, vecMulVec_mul_vecMulVec, he, hy, hy', h1, h2,
    hy2, hy2', vecMulVec_add, add_vecMulVec, smul_vecMulVec, vecMulVec_smul, star_star, zero_smul,
    one_smul, vecMulVec_zero]
  module

theorem orth_symm {a c : Fin b → ℂ} (h : star a ⬝ᵥ c = 0) : star c ⬝ᵥ a = 0 := by
  have := congrArg star h
  rwa [star_zero, star_dotProduct, star_star] at this

/-- **joining**: `su(W) ⊆ L`, `su(W') ⊆ L` and a common unit vector give `su(W ⊔ W') ⊆ L` -/
theorem suIn_sup (L : Submodule ℝ (Matrix (Fin b) (Fin b) ℂ))
    (hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) {W W' : Submodule ℂ (Fin b → ℂ)}
    (hW : SuIn L W) (hW' : SuIn L W') {e : Fin b → ℂ} (heW : e ∈ W) (heW' : e ∈ W')
    (he : star e ⬝ᵥ e = 1) : SuIn L (W ⊔ W') := by
  have hproj : ∀ x : Fin b → ℂ, star e ⬝ᵥ (x - (star e ⬝ᵥ x) • e) = 0 := fun x => by
    rw [dotProduct_sub, dotProduct_smul, he, smul_eq_mul, mul_one, sub_self]
  have ha : ∀ z ∈ W ⊔ W', star e ⬝ᵥ z = 0 → skw z e ∈ L := by
    intro z hz hze
    obtain ⟨x, hx, x', hx', rfl⟩ := Submodule.mem_sup.mp hz
    have haa : star e ⬝ᵥ x + star e ⬝ᵥ x' = 0 := by rw [← dotProduct_add]; exact hze
    have hsplit : x + x' = (x - (star e ⬝ᵥ x) • e) + (x' - (star e ⬝ᵥ x') • e) := by
      have : (star e ⬝ᵥ x + star e ⬝ᵥ x') • e = 0 := by rw [haa, zero_smul]
      rw [add_smul] at this
      rw [sub_add_sub_comm, this, sub_zero]
    rw [hsplit, skw_add_left]
    exact L.add_mem (hW _ (W.sub_mem hx (W.smul_mem _ heW)) e heW (hproj x))
      (hW' _ (W'.sub_mem hx' (W'.smul_mem _ heW')) e heW' (hproj x'))
  intro x hx f hf hfx
  set α := star e ⬝ᵥ x
  set β := star e ⬝ᵥ f
  set y := x - α • e
  set y' := f - β • e
  have hxy : x = y + α • e := by simp [y]
  have hfy : f = y' + β • e := by simp [y']
  have hy : star e ⬝ᵥ y = 0 := hproj x
  have hy' : star e ⬝ᵥ y' = 0 := hproj f
  have hye : e ∈ W ⊔ W' := Submodule.mem_sup_left heW
  have hyZ : y ∈ W ⊔ W' := Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hye)
  have hyZ' : y' ∈ W ⊔ W' := Submodule.sub_mem _ hf (Submodule.smul_mem _ _ hye)
  have h : star y' ⬝ᵥ y + star β * α = 0 := by
    have := hfx
    rw [hxy, hfy] at this
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, orth_symm hy', hy, he, smul_eq_mul, mul_zero, add_zero, mul_one] at this
    rw [← this]; ring
  have h' : star y ⬝ᵥ y' + star α * β = 0 := by
    have := congrArg star h
    rw [star_zero, star_add, star_dotProduct, star_star, star_mul', star_star] at this
    rw [← this]; ring
  rw [hxy, hfy, skw_decomp e y y' α β he hy hy' (orth_symm hy) (orth_symm hy') h h']
  refine L.sub_mem (L.add_mem (L.neg_mem (hbr _ (ha y hyZ hy) _ (ha y' hyZ' hy'))) ?_) ?_
  · exact ha _ (Submodule.smul_mem _ _ hyZ) (by rw [dotProduct_smul, hy, smul_zero])
  · exact ha _ (Submodule.smul_mem _ _ hyZ') (by rw [dotProduct_smul, hy', smul_zero])

end CirclePlan.Poly
