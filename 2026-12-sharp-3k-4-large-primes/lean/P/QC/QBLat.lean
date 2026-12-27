import P.QC.QBCore
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# QC/QBLat — one list of the closed grid, over Laurent polynomials: frames at `0`, `∞` and the lattice at `𝒮`

Source: `w3-orbit.tex`, `lem:w3-grid`(a) (l.24–31: `det G_i` has exactly the simple zeros `𝒮`; `G_i = G_i⁰ diag(T^B)`
with `G_i⁰` regular invertible at `0`, likewise at `∞` with `T^E`; at `ξ ∈ 𝒮` the image of `G_i(ξ)ᵗ` is `E_i`) and the
sentence of the proof of `lem:w3-response` (l.272–274): "the image under `G(ξ)ᵗ` of the regular lattice is exactly the
set of regular vectors whose sums vanish at `ξ`".

Abstract form (`LGrid`): a square Laurent matrix `G` whose column `a` has exponents in `[B a, E a]`, with
`det G ≠ 0`, whose row sums vanish at the points of a set `S` of `Σ (E a − B a)` units. Then
* `LGrid.det_eq`: `det (G diag(T^{-B})) = π v` with `π = ∏_{ξ∈S}(T − ξ)`, `lo v = hi v = 0` (simple zeros exactly `S`);
* `LGrid.frame0`, `LGrid.frameInf`: the frames used by `QBun.plucker_const`;
* `LGrid.lattice`: every Laurent vector whose sum vanishes on `S` is `n·G` with `n` Laurent.
-/

open LaurentPolynomial Circle.QC

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace QBun

variable {K : Type*} [Field K]

theorem Lo.mono {a a' : ℤ} {f : K[T;T⁻¹]} (h : Lo a f) (ha : a' ≤ a) : Lo a' f := fun k hk => ha.trans (h k hk)
theorem Hi.mono {a a' : ℤ} {f : K[T;T⁻¹]} (h : Hi a f) (ha : a ≤ a') : Hi a' f := fun k hk => (h k hk).trans ha

theorem Lo.C (c : K) : Lo 0 (C c : K[T;T⁻¹]) := by
  intro k hk
  rw [Finsupp.mem_support_iff, LaurentPolynomial.C_apply] at hk
  by_contra hne
  exact hk (if_neg (by omega))

theorem Hi.C (c : K) : Hi 0 (C c : K[T;T⁻¹]) := by
  intro k hk
  rw [Finsupp.mem_support_iff, LaurentPolynomial.C_apply] at hk
  by_contra hne
  exact hk (if_neg (by omega))

theorem Lo.T' {a n : ℤ} (h : a ≤ n) : Lo a (T n : K[T;T⁻¹]) := by
  intro k hk
  rw [Finsupp.mem_support_iff, LaurentPolynomial.T_apply] at hk
  by_contra hne
  exact hk (if_neg (by omega))

theorem Hi.T' {b n : ℤ} (h : n ≤ b) : Hi b (T n : K[T;T⁻¹]) := by
  intro k hk
  rw [Finsupp.mem_support_iff, LaurentPolynomial.T_apply] at hk
  by_contra hne
  exact hk (if_neg (by omega))

theorem Lo.neg {a : ℤ} {f : K[T;T⁻¹]} (h : Lo a f) : Lo a (-f) := by
  have := (Lo.C (-1 : K)).mul h
  simpa using this

theorem Hi.neg {a : ℤ} {f : K[T;T⁻¹]} (h : Hi a f) : Hi a (-f) := by
  have := (Hi.C (-1 : K)).mul h
  simpa using this

theorem Lo.prod' {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[T;T⁻¹]) (h : ∀ i ∈ s, Lo (b i) (f i)) :
    Lo (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lo.one (K := K)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Hi.prod' {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[T;T⁻¹]) (h : ∀ i ∈ s, Hi (b i) (f i)) :
    Hi (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Hi.one (K := K)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section Det

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Lo.det (M : Matrix ι ι K[T;T⁻¹]) (b : ι → ℤ) (h : ∀ i j, Lo (b j) (M i j)) : Lo (∑ j, b j) M.det := by
  rw [Matrix.det_apply]
  refine Lo.sum _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (LaurentPolynomial.C : K →+* K[T;T⁻¹])]
  have := (Lo.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)).mul (Lo.prod' Finset.univ b (fun i => M (σ i) i) fun i _ => h _ _)
  rw [zero_add] at this
  exact this

theorem Hi.det (M : Matrix ι ι K[T;T⁻¹]) (b : ι → ℤ) (h : ∀ i j, Hi (b j) (M i j)) : Hi (∑ j, b j) M.det := by
  rw [Matrix.det_apply]
  refine Hi.sum _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (LaurentPolynomial.C : K →+* K[T;T⁻¹])]
  have := (Hi.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)).mul (Hi.prod' Finset.univ b (fun i => M (σ i) i) fun i _ => h _ _)
  rw [zero_add] at this
  exact this

theorem Lo.adjugate (M : Matrix ι ι K[T;T⁻¹]) (h : ∀ i j, Lo 0 (M i j)) (i j : ι) : Lo 0 (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  have := Lo.det (M.updateRow j (Pi.single i 1)) (fun _ => 0) (fun i' j' => by
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      · exact Lo.one
      · exact Lo.zero 0
    · exact h _ _)
  simpa using this

theorem Hi.adjugate (M : Matrix ι ι K[T;T⁻¹]) (h : ∀ i j, Hi 0 (M i j)) (i j : ι) : Hi 0 (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  have := Hi.det (M.updateRow j (Pi.single i 1)) (fun _ => 0) (fun i' j' => by
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      · exact Hi.one
      · exact Hi.zero 0
    · exact h _ _)
  simpa using this

end Det

/-! ## the product of the linear factors -/

/-- `π = ∏_{ξ ∈ S} (T − ξ)` -/
def piS (S : Finset Kˣ) : K[T;T⁻¹] := ∏ ξ ∈ S, (T 1 - C (ξ : K))

theorem lin_ne_zero (ξ : Kˣ) : (T 1 - C (ξ : K) : K[T;T⁻¹]) ≠ 0 := by
  intro h
  have := congrArg (fun f : K[T;T⁻¹] => f.coeff 1) h
  simp [LaurentPolynomial.T_apply, LaurentPolynomial.C_apply] at this

theorem lo_lin (ξ : Kˣ) : lo (T 1 - C (ξ : K) : K[T;T⁻¹]) = 0 := by
  have hx := lin_ne_zero ξ
  apply le_antisymm
  · have hs := support_nonempty hx
    simp only [lo, dif_pos hs]
    refine Finset.min'_le _ _ (Finsupp.mem_support_iff.2 ?_)
    simp [LaurentPolynomial.T_apply, LaurentPolynomial.C_apply]
  · refine le_lo hx ?_
    rw [sub_eq_add_neg]
    exact (Lo.T' (by norm_num)).add (Lo.C _).neg

theorem hi_lin (ξ : Kˣ) : hi (T 1 - C (ξ : K) : K[T;T⁻¹]) = 1 := by
  have hx := lin_ne_zero ξ
  apply le_antisymm
  · refine hi_le hx ?_
    rw [sub_eq_add_neg]
    exact (Hi.T' le_rfl).add ((Hi.C _).neg.mono (by norm_num))
  · have hs := support_nonempty hx
    simp only [hi, dif_pos hs]
    refine Finset.le_max' _ _ (Finsupp.mem_support_iff.2 ?_)
    simp [LaurentPolynomial.T_apply, LaurentPolynomial.C_apply]

theorem piS_spec (S : Finset Kˣ) : piS S ≠ 0 ∧ lo (piS S) = 0 ∧ hi (piS S) = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp [piS], ?_, ?_⟩
    · simpa [piS] using lo_pow_zero (lin_ne_zero (1 : Kˣ)) (lo_lin 1) 0
    · have h1 : hi (1 : K[T;T⁻¹]) = 0 := le_antisymm (hi_le one_ne_zero Hi.one) (by
        have hs := support_nonempty (K := K) (f := 1) one_ne_zero
        simp only [hi, dif_pos hs]
        refine Finset.le_max' _ _ (Finsupp.mem_support_iff.2 ?_)
        rw [← T_zero, LaurentPolynomial.T_apply]; simp)
      simpa [piS] using h1
  | insert ξ S hξ ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e : piS (insert ξ S) = (T 1 - C (ξ : K)) * piS S := by rw [piS, Finset.prod_insert hξ]; rfl
    refine ⟨by rw [e]; exact mul_ne_zero (lin_ne_zero ξ) h0, ?_, ?_⟩
    · rw [e, lo_mul (lin_ne_zero ξ) h0, lo_lin, h1, add_zero]
    · rw [e, hi_mul (lin_ne_zero ξ) h0, hi_lin, h2, Finset.card_insert_of_notMem hξ]; push_cast; ring

theorem piS_dvd (S : Finset Kˣ) (f : K[T;T⁻¹]) (h : ∀ ξ ∈ S, evL ξ f = 0) : piS S ∣ f := by
  refine Finset.prod_dvd_of_coprime ?_ fun ξ hξ => ?_
  · intro ξ _ η _ hne
    have hd : ((η : K) - ξ) ≠ 0 := fun h => hne (Units.ext (sub_eq_zero.1 h).symm)
    refine ⟨C ((η : K) - ξ)⁻¹, -C ((η : K) - ξ)⁻¹, ?_⟩
    have : C ((η : K) - ξ)⁻¹ * (T 1 - C (ξ : K)) + -C ((η : K) - ξ)⁻¹ * (T 1 - C (η : K)) =
        (C (((η : K) - ξ)⁻¹ * ((η : K) - ξ)) : K[T;T⁻¹]) := by
      rw [map_mul, map_sub]; ring
    rw [this, inv_mul_cancel₀ hd, map_one]
  · obtain ⟨g, hg⟩ := dvd_X_sub_of_eval ξ (h ξ hξ)
    exact ⟨g, hg⟩

/-! ## the abstract Laurent grid -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- one list of the closed grid, abstractly -/
structure LGrid (G : Matrix ι ι K[T;T⁻¹]) (B E : ι → ℤ) (S : Finset Kˣ) : Prop where
  lob : ∀ a' a, Lo (B a) (G a' a)
  hib : ∀ a' a, Hi (E a) (G a' a)
  card : (S.card : ℤ) = ∑ a, (E a - B a)
  rows : ∀ ξ ∈ S, ∀ a', evL ξ (∑ a, G a' a) = 0
  det : G.det ≠ 0

namespace LGrid

variable {G : Matrix ι ι K[T;T⁻¹]} {B E : ι → ℤ} {S : Finset Kˣ}

/-- `G diag(T^{-c})` -/
def shift (G : Matrix ι ι K[T;T⁻¹]) (c : ι → ℤ) : Matrix ι ι K[T;T⁻¹] := G * Matrix.diagonal fun a => T (-c a)

theorem shift_apply (c : ι → ℤ) (a' a : ι) : shift G c a' a = G a' a * T (-c a) := by
  simp [shift, Matrix.mul_diagonal]

theorem det_shift (c : ι → ℤ) : (shift G c).det = G.det * T (-∑ a, c a) := by
  rw [shift, Matrix.det_mul, Matrix.det_diagonal, prod_T, Finset.sum_neg_distrib]

theorem evL_det (h : LGrid G B E S) {ξ : Kˣ} (hξ : ξ ∈ S) : evL ξ G.det = 0 := by
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h1 := h.card
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
    have : S.card = 0 := by exact_mod_cast h1
    rw [Finset.card_eq_zero] at this
    rw [this] at hξ; simp at hξ
  rw [RingHom.map_det]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun _ => 1, fun h0 => one_ne_zero (congrFun h0 (Classical.arbitrary ι)), ?_⟩
  funext a'
  have := h.rows ξ hξ a'
  simpa [Matrix.mulVec, dotProduct, map_sum] using this

theorem lo_shift (h : LGrid G B E S) (a' a : ι) : Lo 0 (shift G B a' a) := by
  rw [shift_apply]
  have := (h.lob a' a).mul (Lo.T' (K := K) (le_refl (-B a)))
  simpa using this

theorem hi_shift (h : LGrid G B E S) (a' a : ι) : Hi (E a - B a) (shift G B a' a) := by
  rw [shift_apply]
  have := (h.hib a' a).mul (Hi.T' (K := K) (le_refl (-B a)))
  simpa [sub_eq_add_neg] using this

theorem hi_shiftE (h : LGrid G B E S) (a' a : ι) : Hi 0 (shift G E a' a) := by
  rw [shift_apply]
  have := (h.hib a' a).mul (Hi.T' (K := K) (le_refl (-E a)))
  simpa using this

/-- simple zeros exactly at `S`: `det (G diag(T^{-B})) = π v` with `v` a nonzero constant -/
theorem det_eq (h : LGrid G B E S) :
    ∃ v : K[T;T⁻¹], (shift G B).det = piS S * v ∧ v ≠ 0 ∧ lo v = 0 ∧ hi v = 0 := by
  obtain ⟨hp0, hp1, hp2⟩ := piS_spec S
  have hD0 : (shift G B).det ≠ 0 := by
    rw [det_shift]; exact mul_ne_zero h.det (T_ne_zero _)
  obtain ⟨v, hv⟩ : piS S ∣ (shift G B).det := by
    rw [det_shift]
    exact Dvd.dvd.mul_right (piS_dvd S _ fun ξ hξ => h.evL_det hξ) _
  have hv0 : v ≠ 0 := fun h0 => hD0 (by rw [hv, h0, mul_zero])
  have hLo : Lo 0 (shift G B).det := by
    simpa using Lo.det (shift G B) (fun _ => 0) fun i j => h.lo_shift i j
  have hHi : Hi (S.card : ℤ) (shift G B).det := by
    rw [h.card]; exact Hi.det (shift G B) (fun a => E a - B a) fun i j => h.hi_shift i j
  have e1 := le_lo hD0 hLo
  have e2 := hi_le hD0 hHi
  rw [hv, lo_mul hp0 hv0, hp1, zero_add] at e1
  rw [hv, hi_mul hp0 hv0, hp2] at e2
  have e3 := lo_le_hi hv0
  exact ⟨v, hv, hv0, by omega, by omega⟩

/-- the frame at `0` -/
theorem frame0 (h : LGrid G B E S) :
    ∃ (A : Matrix ι ι K[T;T⁻¹]) (d : K[T;T⁻¹]),
      G * (Matrix.of fun a b => T (-B a) * A a b) = d • (1 : Matrix ι ι K[T;T⁻¹]) ∧
      (∀ a b, Lo 0 (A a b)) ∧ d ≠ 0 ∧ lo d = 0 := by
  obtain ⟨hp0, hp1, hp2⟩ := piS_spec S
  obtain ⟨v, hv, hv0, hv1, hv2⟩ := h.det_eq
  refine ⟨(shift G B).adjugate, (shift G B).det, ?_, fun a b => Lo.adjugate _ (fun i j => h.lo_shift i j) a b,
    by rw [hv]; exact mul_ne_zero hp0 hv0, by rw [hv, lo_mul hp0 hv0, hp1, hv1, add_zero]⟩
  rw [← Matrix.mul_adjugate, shift, Matrix.mul_assoc]
  congr 1
  ext a b
  simp [Matrix.diagonal_mul]

/-- the frame at `∞` -/
theorem frameInf (h : LGrid G B E S) :
    ∃ (A : Matrix ι ι K[T;T⁻¹]) (d : K[T;T⁻¹]),
      G * (Matrix.of fun a b => T (-E a) * A a b) = d • (1 : Matrix ι ι K[T;T⁻¹]) ∧
      (∀ a b, Hi 0 (A a b)) ∧ d ≠ 0 ∧ hi d = 0 := by
  obtain ⟨hp0, hp1, hp2⟩ := piS_spec S
  obtain ⟨v, hv, hv0, hv1, hv2⟩ := h.det_eq
  have hE : (shift G E).det = (shift G B).det * T (-(S.card : ℤ)) := by
    rw [det_shift, det_shift, mul_assoc, ← T_add, h.card]
    congr 2
    rw [Finset.sum_sub_distrib]; ring
  have hD0 : (shift G B).det ≠ 0 := by rw [hv]; exact mul_ne_zero hp0 hv0
  refine ⟨(shift G E).adjugate, (shift G E).det, ?_, fun a b => Hi.adjugate _ (fun i j => h.hi_shiftE i j) a b,
    by rw [hE]; exact mul_T_ne_zero hD0 _, ?_⟩
  · rw [← Matrix.mul_adjugate, shift, Matrix.mul_assoc]
    congr 1
    ext a b
    simp [Matrix.diagonal_mul]
  · rw [hE, hi_mul_T hD0, hv, hi_mul hp0 hv0, hp2, hv2]; ring

/-- **the lattice at `S`**: a Laurent vector whose sum vanishes on `S` is `n·G` with `n` Laurent -/
theorem lattice (h : LGrid G B E S) (y : ι → K[T;T⁻¹]) (hy : ∀ ξ ∈ S, evL ξ (∑ a, y a) = 0) :
    ∃ n : ι → K[T;T⁻¹], ∀ a, y a = ∑ a', n a' * G a' a := by
  rcases isEmpty_or_nonempty ι with hemp | ⟨⟨a₀⟩⟩
  · exact ⟨fun _ => 0, fun a => isEmptyElim a⟩
  obtain ⟨hp0, hp1, hp2⟩ := piS_spec S
  choose ρ hρ using fun a' => piS_dvd S (∑ a, G a' a) fun ξ hξ => h.rows ξ hξ a'
  obtain ⟨t, ht⟩ := piS_dvd S (∑ a, y a) hy
  set M := G.updateCol a₀ ρ with hM
  -- `det G = π det M`
  have hdet : G.det = piS S * M.det := by
    have h1 := Matrix.det_updateCol_sum G a₀ (fun _ => (1 : K[T;T⁻¹]))
    have h2 : (fun k => ∑ i, (fun _ => (1 : K[T;T⁻¹])) i • G k i) = piS S • ρ := by
      funext k; simp only [one_mul, Pi.smul_apply, smul_eq_mul]; exact hρ k
    rw [h2, Matrix.det_updateCol_smul, one_smul] at h1
    exact h1.symm
  -- `det M` is a unit
  obtain ⟨v, hv, hv0, hv1, hv2⟩ := h.det_eq
  have hMdet : M.det = v * T (∑ a, B a) := by
    have e : (shift G B).det * T (∑ a, B a) = G.det := by
      rw [det_shift, mul_assoc, ← T_add]; simp
    have : piS S * M.det = piS S * (v * T (∑ a, B a)) := by rw [← hdet, ← e, hv]; ring
    exact mul_left_cancel₀ hp0 this
  have hvC : v = C (v.coeff 0) * T 0 := eq_C_mul_T hv0 hv1.ge hv2.le
  have hc0 : v.coeff 0 ≠ 0 := by
    intro h0; apply hv0; rw [hvC, h0, map_zero, zero_mul]
  set u : K[T;T⁻¹] := C (v.coeff 0)⁻¹ * T (-∑ a, B a) with hu
  have hunit : u * M.det = 1 := by
    rw [hMdet, hvC, hu, T_zero, mul_one]
    calc C (v.coeff 0)⁻¹ * T (-∑ a, B a) * (C (v.coeff 0) * T (∑ a, B a))
        = C ((v.coeff 0)⁻¹ * v.coeff 0) * (T (-∑ a, B a) * T (∑ a, B a)) := by rw [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hc0, ← T_add]; simp
  set y' := Function.update y a₀ t with hy'
  set n : ι → K[T;T⁻¹] := fun a' => u * ∑ b, y' b * M.adjugate b a' with hn
  have hnM : ∀ c, ∑ a', n a' * M a' c = y' c := by
    intro c
    have h1 : ∑ a', n a' * M a' c = u * ∑ b, y' b * (M.adjugate * M) b c := by
      simp only [hn, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => by ring
    rw [h1, Matrix.adjugate_mul]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mul_comm (y' c), ← mul_assoc, hunit, one_mul]
  have hne : ∀ c, c ≠ a₀ → ∑ a', n a' * G a' c = y c := by
    intro c hc
    have := hnM c
    simp only [hM, hy', Matrix.updateCol_apply, if_neg hc, Function.update_apply] at this
    exact this
  have h0 : ∑ a', n a' * ρ a' = t := by
    have := hnM a₀
    simpa only [hM, hy', Matrix.updateCol_apply, if_true, Function.update_apply] using this
  have htot : ∑ c, ∑ a', n a' * G a' c = ∑ c, y c := by
    rw [Finset.sum_comm, ht, ← h0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← Finset.mul_sum, hρ a']; ring
  refine ⟨n, fun a => ?_⟩
  by_cases ha : a = a₀
  · subst ha
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase Finset.univ y (Finset.mem_univ a)] at htot
    have he : ∑ c ∈ Finset.univ.erase a, ∑ a', n a' * G a' c = ∑ c ∈ Finset.univ.erase a, y c :=
      Finset.sum_congr rfl fun c hc => hne c (Finset.ne_of_mem_erase hc)
    rw [he] at htot
    exact (add_right_cancel htot).symm
  · exact (hne a ha).symm

end LGrid

end QBun
