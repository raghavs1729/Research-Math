import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.EraseLead

/-!
# QC/LaurentDeg — least and largest exponents of Laurent polynomials over a field

For `f ≠ 0` in `K[T, T⁻¹]`: `lo f` and `hi f` are the least and largest exponents (
`ordZero`, `degTop`, `Circle/Q24Statements.lean`, for `K = ℂ(p)`).

* `lo_mul`, `hi_mul` — additivity on products of nonzero elements;
* `le_lo`, `hi_le` — bounds from the support;
* `card_le_hi_sub_lo` — if `f ≠ 0` vanishes at `R` distinct nonzero points then `hi f − lo f ≥ R`;
* `dvd_X_sub_of_eval` — the factor theorem: `f(ξ) = 0` gives `f = (T − ξ) g`.
-/

open Polynomial LaurentPolynomial Finset

noncomputable section

namespace Circle.QC

variable {K : Type*} [Field K]

/-- least exponent -/
def lo (f : K[T;T⁻¹]) : ℤ := if h : f.coeff.support.Nonempty then f.coeff.support.min' h else 0
/-- largest exponent -/
def hi (f : K[T;T⁻¹]) : ℤ := if h : f.coeff.support.Nonempty then f.coeff.support.max' h else 0

theorem min'_map_mono {α β : Type*} [LinearOrder α] [LinearOrder β] (s : Finset α) (h : s.Nonempty)
    (f : α ↪ β) (hf : Monotone f) : (s.map f).min' h.map = f (s.min' h) := by
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_map_of_mem _ (Finset.min'_mem _ _))) ?_
  refine Finset.le_min' _ _ _ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  exact hf (Finset.min'_le _ _ hx)

theorem max'_map_mono {α β : Type*} [LinearOrder α] [LinearOrder β] (s : Finset α) (h : s.Nonempty)
    (f : α ↪ β) (hf : Monotone f) : (s.map f).max' h.map = f (s.max' h) := by
  refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_map_of_mem _ (Finset.max'_mem _ _)))
  refine Finset.max'_le _ _ _ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  exact hf (Finset.le_max' _ _ hx)

theorem support_nonempty {f : K[T;T⁻¹]} (hf : f ≠ 0) : f.coeff.support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  intro h; apply hf; ext a; rw [h]; rfl

theorem coeff_mul_T (f : K[T;T⁻¹]) (n k : ℤ) : (f * T n).coeff k = f.coeff (k - n) := by
  rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

theorem support_mul_T (f : K[T;T⁻¹]) (n : ℤ) :
    (f * T n).coeff.support = f.coeff.support.map (addRightEmbedding n) := by
  ext k
  simp only [Finsupp.mem_support_iff, coeff_mul_T, Finset.mem_map, addRightEmbedding_apply]
  constructor
  · intro h; exact ⟨k - n, h, by ring⟩
  · rintro ⟨j, hj, rfl⟩; simpa using hj

theorem lo_mul_T {f : K[T;T⁻¹]} (hf : f ≠ 0) (n : ℤ) : lo (f * T n) = lo f + n := by
  have h1 := support_nonempty hf
  have h2 : (f * T n).coeff.support.Nonempty := by rw [support_mul_T]; exact h1.map
  simp only [lo, dif_pos h1, dif_pos h2]
  have : (f * T n).coeff.support.min' h2 = ((f.coeff.support.map (addRightEmbedding n)).min' (h1.map)) := by
    congr 1; exact support_mul_T f n
  rw [this, min'_map_mono _ h1 _ (fun a b hab => by simpa using hab)]
  rfl

theorem hi_mul_T {f : K[T;T⁻¹]} (hf : f ≠ 0) (n : ℤ) : hi (f * T n) = hi f + n := by
  have h1 := support_nonempty hf
  have h2 : (f * T n).coeff.support.Nonempty := by rw [support_mul_T]; exact h1.map
  simp only [hi, dif_pos h1, dif_pos h2]
  have : (f * T n).coeff.support.max' h2 = ((f.coeff.support.map (addRightEmbedding n)).max' (h1.map)) := by
    congr 1; exact support_mul_T f n
  rw [this, max'_map_mono _ h1 _ (fun a b hab => by simpa using hab)]
  rfl

theorem lo_toLaurent {p : K[X]} (hp : p ≠ 0) : lo (toLaurent p) = p.natTrailingDegree := by
  have hs : p.support.Nonempty := Polynomial.support_nonempty.2 hp
  have h2 : (toLaurent p).coeff.support.Nonempty := by
    rw [support_coeff_toLaurent]; exact hs.map
  simp only [lo, dif_pos h2]
  have : (toLaurent p).coeff.support.min' h2 = (p.support.map Nat.castEmbedding).min' hs.map := by
    congr 1; exact support_coeff_toLaurent p
  rw [this, min'_map_mono _ hs _ (fun a b hab => by simpa using hab), natTrailingDegree_eq_support_min' hp]
  rfl

theorem hi_toLaurent {p : K[X]} (hp : p ≠ 0) : hi (toLaurent p) = p.natDegree := by
  have hs : p.support.Nonempty := Polynomial.support_nonempty.2 hp
  have h2 : (toLaurent p).coeff.support.Nonempty := by
    rw [support_coeff_toLaurent]; exact hs.map
  simp only [hi, dif_pos h2]
  have : (toLaurent p).coeff.support.max' h2 = (p.support.map Nat.castEmbedding).max' hs.map := by
    congr 1; exact support_coeff_toLaurent p
  rw [this, max'_map_mono _ hs _ (fun a b hab => by simpa using hab), natDegree_eq_support_max' hp]
  rfl

theorem T_ne_zero (n : ℤ) : (T n : K[T;T⁻¹]) ≠ 0 := (isUnit_T n).ne_zero

theorem mul_T_ne_zero {f : K[T;T⁻¹]} (hf : f ≠ 0) (n : ℤ) : f * T n ≠ 0 :=
  mul_ne_zero hf (T_ne_zero n)

/-- `f * T^n = toLaurent f₀` with `f₀ ≠ 0` -/
theorem exists_poly {f : K[T;T⁻¹]} (hf : f ≠ 0) :
    ∃ (n : ℕ) (f₀ : K[X]), f₀ ≠ 0 ∧ toLaurent f₀ = f * T n := by
  obtain ⟨n, f₀, h⟩ := exists_T_pow f
  refine ⟨n, f₀, ?_, h⟩
  rintro rfl
  rw [map_zero] at h
  exact mul_T_ne_zero hf n h.symm

theorem lo_mul {f g : K[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) : lo (f * g) = lo f + lo g := by
  obtain ⟨n, f₀, hf₀, hfn⟩ := exists_poly hf
  obtain ⟨m, g₀, hg₀, hgm⟩ := exists_poly hg
  have e : toLaurent (f₀ * g₀) = (f * g) * T ((n : ℤ) + m) := by
    rw [map_mul, hfn, hgm, T_add]; ring
  have h1 := lo_toLaurent (mul_ne_zero hf₀ hg₀)
  rw [e, lo_mul_T (mul_ne_zero hf hg), natTrailingDegree_mul hf₀ hg₀] at h1
  have h2 := lo_toLaurent hf₀
  rw [hfn, lo_mul_T hf] at h2
  have h3 := lo_toLaurent hg₀
  rw [hgm, lo_mul_T hg] at h3
  push_cast at h1
  linarith

theorem hi_mul {f g : K[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) : hi (f * g) = hi f + hi g := by
  obtain ⟨n, f₀, hf₀, hfn⟩ := exists_poly hf
  obtain ⟨m, g₀, hg₀, hgm⟩ := exists_poly hg
  have e : toLaurent (f₀ * g₀) = (f * g) * T ((n : ℤ) + m) := by
    rw [map_mul, hfn, hgm, T_add]; ring
  have h1 := hi_toLaurent (mul_ne_zero hf₀ hg₀)
  rw [e, hi_mul_T (mul_ne_zero hf hg), natDegree_mul hf₀ hg₀] at h1
  have h2 := hi_toLaurent hf₀
  rw [hfn, hi_mul_T hf] at h2
  have h3 := hi_toLaurent hg₀
  rw [hgm, hi_mul_T hg] at h3
  push_cast at h1
  linarith

theorem le_lo {f : K[T;T⁻¹]} (hf : f ≠ 0) {a : ℤ} (h : ∀ k ∈ f.coeff.support, a ≤ k) : a ≤ lo f := by
  have h1 := support_nonempty hf
  simp only [lo, dif_pos h1]
  exact h _ (Finset.min'_mem _ _)

theorem hi_le {f : K[T;T⁻¹]} (hf : f ≠ 0) {a : ℤ} (h : ∀ k ∈ f.coeff.support, k ≤ a) : hi f ≤ a := by
  have h1 := support_nonempty hf
  simp only [hi, dif_pos h1]
  exact h _ (Finset.max'_mem _ _)

theorem lo_le_hi {f : K[T;T⁻¹]} (hf : f ≠ 0) : lo f ≤ hi f := by
  have h1 := support_nonempty hf
  simp only [lo, hi, dif_pos h1]
  exact Finset.min'_le_max' _ h1

/-- evaluation at a nonzero point -/
def evL (ξ : Kˣ) : K[T;T⁻¹] →+* K := eval₂ (RingHom.id K) ξ

theorem evL_toLaurent (ξ : Kˣ) (p : K[X]) : evL ξ (toLaurent p) = p.eval (ξ : K) := by
  rw [evL, eval₂_toLaurent]; rfl

theorem evL_T (ξ : Kˣ) (n : ℤ) : evL ξ (T n) ≠ 0 := by
  rw [evL, eval₂_T]; exact Units.ne_zero _

/-- the factor theorem -/
theorem dvd_X_sub_of_eval {f : K[T;T⁻¹]} (ξ : Kˣ) (h : evL ξ f = 0) :
    ∃ g : K[T;T⁻¹], f = (T 1 - LaurentPolynomial.C (ξ : K)) * g := by
  obtain ⟨n, f₀, hf₀⟩ := exists_T_pow f
  have hr : f₀.IsRoot (ξ : K) := by
    rw [IsRoot.def, ← evL_toLaurent, hf₀, map_mul, h, zero_mul]
  obtain ⟨g₀, hg₀⟩ := (Polynomial.dvd_iff_isRoot).2 hr
  refine ⟨toLaurent g₀ * T (-(n : ℤ)), ?_⟩
  have : f = toLaurent f₀ * T (-(n : ℤ)) := by
    rw [hf₀, mul_assoc, ← T_add]; simp
  rw [this, hg₀, map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
  ring

/-- **`R` distinct nonzero roots give `hi − lo ≥ R`** -/
theorem card_le_hi_sub_lo {f : K[T;T⁻¹]} (hf : f ≠ 0) (S : Finset Kˣ) (hS : ∀ ξ ∈ S, evL ξ f = 0) :
    (S.card : ℤ) ≤ hi f - lo f := by
  classical
  obtain ⟨n, f₀, hf₀0, hf₀⟩ := exists_poly hf
  -- remove the power of `X`
  obtain ⟨f₁, hf₁⟩ : X ^ f₀.natTrailingDegree ∣ f₀ := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree hd
  have hf₁0 : f₁ ≠ 0 := by rintro rfl; rw [mul_zero] at hf₁; exact hf₀0 hf₁
  have hdeg : f₀.natDegree = f₀.natTrailingDegree + f₁.natDegree := by
    conv_lhs => rw [hf₁]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hf₁0, natDegree_X_pow]
  -- roots of `f₁`
  have hroot : ∀ ξ ∈ S, f₁.IsRoot (ξ : K) := by
    intro ξ hξ
    have h1 : f₀.eval (ξ : K) = 0 := by
      rw [← evL_toLaurent, hf₀, map_mul, hS ξ hξ, zero_mul]
    rw [hf₁, eval_mul, eval_pow, eval_X] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (Units.ne_zero ξ))
  have hsub : S.map ⟨Units.val, Units.val_injective⟩ ⊆ f₁.roots.toFinset := by
    intro x hx
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_map.1 hx
    rw [Multiset.mem_toFinset, mem_roots hf₁0]
    exact hroot ξ hξ
  have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' f₁))
  rw [Finset.card_map] at hc
  have h1 := hi_toLaurent hf₀0
  have h2 := lo_toLaurent hf₀0
  rw [hf₀, hi_mul_T hf] at h1
  rw [hf₀, lo_mul_T hf] at h2
  have : (f₁.natDegree : ℤ) ≤ hi f - lo f := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hdeg
    push_cast at this
    linarith
  exact le_trans (by exact_mod_cast hc) this

end Circle.QC
