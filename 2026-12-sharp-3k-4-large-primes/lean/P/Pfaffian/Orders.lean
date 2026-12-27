import P.Pfaffian.Square
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.Ideal

/-!
# Orders and degrees of Pfaffians (the uses in MISSING M5)

* `pf_mem_pow`: if every entry of `M` outside `S × S` lies in an ideal `I`, then
  `pf M ∈ I ^ (m / 2 - #S / 2)` (each matching has at most `#S / 2` pairs inside `S`);
* `pf_weight`: weights add along matchings — for a filtration `F` (degree at most, or order at
  least), entry weights `f i + f j` give `pf M` weight `∑ f`. Instances `degLE`, `ordGE` for
  polynomials (kernelvariation.md l.185–196: "one sums the entry bounds along a matching");
* `pow_dvd_pf_of_rank_le`: over a field, if `M(c)` has rank `≤ 2r` then `(X - c)^(m/2 - r) ∣ pf M`
  (kernelvariation.md l.140–157: "order at least d-1 ... since the constant skew form has rank at
  most two");
* `pf_eq_zero_of_rank_lt`: over a field, `rank M < m` gives `pf M = 0`;
* `pow_dvd_pf_principal_of_rank_le` (principal Pfaffians of order `2d`: order `≥ d - r`) and
  `pow_succ_dvd_pf` (`M = (X - c) M₁` with `M₁(c)` singular: order `≥ m/2 + 1`), the two order
  statements of kernelvariation.md l.140–157; `exists_congr_support` (congruence of an alternating
  matrix over a field to one supported on `S × S` with `#S = rank`).
-/

open Polynomial

namespace Matrix

variable {R : Type*} [CommRing R]

theorem pfSkip_injective {m : ℕ} (j : Fin (m + 1)) : Function.Injective (pfSkip j) :=
  (Fin.succ_injective _).comp (Fin.succAbove_right_injective)

theorem pf_mem_pow (I : Ideal R) : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (S : Finset (Fin m)),
    (∀ i j, (i ∉ S ∨ j ∉ S) → M i j ∈ I) → pf M ∈ I ^ (m / 2 - S.card / 2)
  | 0, _, _, _ => by simp
  | 1, _, _, _ => by simp
  | m + 2, M, S, hM => by
    rw [pf_succ_succ]
    refine Submodule.sum_mem _ fun j _ => ?_
    set S' := S.preimage (pfSkip j) (pfSkip_injective j).injOn
    have hsub : pf (M.submatrix (pfSkip j) (pfSkip j)) ∈ I ^ (m / 2 - S'.card / 2) :=
      pf_mem_pow I _ S' fun i i' h => hM _ _ (by simpa [S'] using h)
    have hle : S'.card ≤ S.card :=
      Finset.card_le_card_of_injOn (pfSkip j) (fun i hi => by simpa [S'] using hi)
        (pfSkip_injective j).injOn
    by_cases hS : (0 : Fin (m + 2)) ∈ S ∧ j.succ ∈ S
    · have hle2 : S'.card + 2 ≤ S.card := by
        have h1 : S'.card ≤ ((S.erase 0).erase j.succ).card := by
          refine Finset.card_le_card_of_injOn (pfSkip j) (fun i hi => ?_) (pfSkip_injective j).injOn
          simp only [S', Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe] at hi
          simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
          refine ⟨⟨hi, Fin.succ_ne_zero _⟩, fun h => ?_⟩
          exact Fin.succAbove_ne j _ (Fin.succ_injective _ h)
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Fin.succ_ne_zero j, hS.2⟩),
          Finset.card_erase_of_mem hS.1] at h1
        have := Finset.card_pos.2 ⟨_, hS.1⟩
        have : 2 ≤ S.card := by
          have h2 : 1 < S.card := Finset.one_lt_card.2 ⟨0, hS.1, j.succ, hS.2, (Fin.succ_ne_zero j).symm⟩
          omega
        omega
      refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ?_ hsub)
      omega
    · have hj : M 0 j.succ ∈ I := hM _ _ (by tauto)
      have := Ideal.mul_mem_mul hj hsub
      rw [← pow_succ'] at this
      rw [mul_assoc]
      refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ?_ this)
      omega

theorem pf_mem_pow_of_forall {I : Ideal R} {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (hM : ∀ i j, M i j ∈ I) : pf M ∈ I ^ (m / 2) := by
  simpa using pf_mem_pow I M ∅ fun i j _ => hM i j

/-- a real-indexed multiplicative filtration on `R` -/
structure WeightFilt (R : Type*) [CommRing R] where
  mem : ℝ → R → Prop
  zero_mem : ∀ a, mem a 0
  one_mem : mem 0 1
  neg_mem : ∀ {a x}, mem a x → mem a (-x)
  add_mem : ∀ {a x y}, mem a x → mem a y → mem a (x + y)
  mul_mem : ∀ {a b x y}, mem a x → mem b y → mem (a + b) (x * y)

theorem WeightFilt.neg_one_pow_mem (F : WeightFilt R) (n : ℕ) : F.mem 0 ((-1 : R) ^ n) := by
  rcases neg_one_pow_eq_or R n with h | h <;> rw [h]
  · exact F.one_mem
  · exact F.neg_mem F.one_mem

theorem WeightFilt.sum_mem (F : WeightFilt R) {ι : Type*} (s : Finset ι) (g : ι → R) {a : ℝ}
    (h : ∀ i ∈ s, F.mem a (g i)) : F.mem a (∑ i ∈ s, g i) :=
  Finset.sum_induction g (F.mem a) (fun _ _ => F.add_mem) (F.zero_mem a) h

/-- weights add along matchings: entry weights `f i + f j` give `pf M` the weight `∑ f` -/
theorem pf_weight (F : WeightFilt R) : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (f : Fin m → ℝ),
    (∀ i j, i ≠ j → F.mem (f i + f j) (M i j)) → F.mem (∑ i, f i) (pf M)
  | 0, _, _, _ => by simpa using F.one_mem
  | 1, _, _, _ => F.zero_mem _
  | m + 2, M, f, hM => by
    rw [pf_succ_succ]
    refine F.sum_mem _ _ fun j _ => ?_
    have hsub := pf_weight F (M.submatrix (pfSkip j) (pfSkip j)) (f ∘ pfSkip j)
      fun i i' h => hM _ _ ((pfSkip_injective j).ne h)
    have hw : ∑ i, f i = 0 + (f 0 + f j.succ) + ∑ i, (f ∘ pfSkip j) i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove (fun i => f i.succ) j]
      simp only [Function.comp_apply, pfSkip]; ring
    rw [hw]
    exact F.mul_mem (F.mul_mem (F.neg_one_pow_mem _) (hM _ _ (Fin.succ_ne_zero j).symm)) hsub

/-- `p` has degree at most `a` (every coefficient above `a` vanishes) -/
def degLE (R : Type*) [CommRing R] : WeightFilt R[X] where
  mem a p := ∀ n : ℕ, a < n → p.coeff n = 0
  zero_mem _ _ _ := coeff_zero _
  one_mem n h := by
    rw [coeff_one, if_neg]
    rintro rfl; simp at h
  neg_mem h n hn := by rw [coeff_neg, h n hn, neg_zero]
  add_mem h1 h2 n hn := by rw [coeff_add, h1 n hn, h2 n hn, add_zero]
  mul_mem {a b x y} h1 h2 n hn := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases ha : a < p.1
    · rw [h1 _ ha, zero_mul]
    · have : b < p.2 := by
        have : ((p.1 + p.2 : ℕ) : ℝ) = n := by exact_mod_cast hp
        push_cast at this; linarith
      rw [h2 _ this, mul_zero]

/-- `p` has order at least `a` at `0` (every coefficient below `a` vanishes) -/
def ordGE (R : Type*) [CommRing R] : WeightFilt R[X] where
  mem a p := ∀ n : ℕ, (n : ℝ) < a → p.coeff n = 0
  zero_mem _ _ _ := coeff_zero _
  one_mem n h := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  neg_mem h n hn := by rw [coeff_neg, h n hn, neg_zero]
  add_mem h1 h2 n hn := by rw [coeff_add, h1 n hn, h2 n hn, add_zero]
  mul_mem {a b x y} h1 h2 n hn := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases ha : (p.1 : ℝ) < a
    · rw [h1 _ ha, zero_mul]
    · have : (p.2 : ℝ) < b := by
        have : ((p.1 + p.2 : ℕ) : ℝ) = n := by exact_mod_cast hp
        push_cast at this; linarith
      rw [h2 _ this, mul_zero]

/-- degree bound by summing entry bounds along a matching -/
theorem natDegree_pf_le {m : ℕ} (M : Matrix (Fin m) (Fin m) R[X]) (f : Fin m → ℝ)
    (hM : ∀ i j, i ≠ j → ∀ n : ℕ, f i + f j < n → (M i j).coeff n = 0) :
    ∀ n : ℕ, ∑ i, f i < n → (pf M).coeff n = 0 :=
  pf_weight (degLE R) M f hM

variable {K : Type*} [Field K]

/-- order bound by summing entry orders along a matching -/
theorem pf_order_ge {m : ℕ} (M : Matrix (Fin m) (Fin m) R[X]) (f : Fin m → ℝ)
    (hM : ∀ i j, i ≠ j → ∀ n : ℕ, (n : ℝ) < f i + f j → (M i j).coeff n = 0) :
    ∀ n : ℕ, (n : ℝ) < ∑ i, f i → (pf M).coeff n = 0 :=
  pf_weight (ordGE R) M f hM

theorem IsAltMat.toLinearMap₂'_swap {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n R}
    (hM : M.IsAltMat) (x y : n → R) :
    Matrix.toLinearMap₂' R M y x = -Matrix.toLinearMap₂' R M x y := by
  have h := hM.toLinearMap₂'_self (x + y)
  simp only [map_add, LinearMap.add_apply, hM.toLinearMap₂'_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

variable {K : Type*} [Field K]

theorem pf_eq_zero_of_rank_lt {m : ℕ} {M : Matrix (Fin m) (Fin m) K} (hM : M.IsAltMat)
    (h : M.rank < m) : pf M = 0 := by
  by_contra h0
  have hdet : M.det ≠ 0 := by rw [← pf_sq hM]; exact pow_ne_zero 2 h0
  have := rank_of_isUnit M ((isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet))
  rw [Fintype.card_fin] at this
  omega

/-- congruence of an alternating matrix to one supported on `S × S`, `#S = rank` -/
theorem exists_congr_support {m : ℕ} {N : Matrix (Fin m) (Fin m) K} (hN : N.IsAltMat) :
    ∃ (B : Matrix (Fin m) (Fin m) K) (S : Finset (Fin m)), IsUnit B.det ∧ S.card = N.rank ∧
      ∀ i j, (i ∉ S ∨ j ∉ S) → (B * N * Bᵀ) i j = 0 := by
  set f := N.mulVecLin
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  let bW := Module.finBasis K W
  let bK := Module.finBasis K (LinearMap.ker f)
  let b := (bW.prod bK).map (Submodule.prodEquivOfIsCompl W (LinearMap.ker f) hW.symm)
  have hbl : ∀ i, b (Sum.inl i) = (bW i : Fin m → K) := by
    intro i
    simp [b, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply]
  have hbr : ∀ i, b (Sum.inr i) = (bK i : Fin m → K) := by
    intro i
    simp [b, Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply]
  have hr : Module.finrank K W = N.rank := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    have h2 := LinearMap.finrank_range_add_finrank_ker f
    rw [← Matrix.finrank_range_mulVecLin]
    change _ = Module.finrank K (LinearMap.range f)
    omega
  have hcard : Fintype.card (Fin m) = Fintype.card (Fin (Module.finrank K W) ⊕
      Fin (Module.finrank K (LinearMap.ker f))) := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun, Fintype.card_fin]
  let e : Fin m ≃ _ := Fintype.equivOfCardEq hcard
  let b' := b.reindex e.symm
  have hb' : ∀ i, b' i = b (e i) := fun i => by simp [b']
  refine ⟨of fun i => b' i, Finset.univ.map ⟨e.symm ∘ Sum.inl, e.symm.injective.comp Sum.inl_injective⟩,
    ?_, ?_, ?_⟩
  · have := (Pi.basisFun K (Fin m)).isUnit_det b'
    rwa [Pi.basisFun_det_apply] at this
  · simp [hr]
  · have hker : ∀ i, i ∉ Finset.univ.map ⟨e.symm ∘ Sum.inl, e.symm.injective.comp Sum.inl_injective⟩ →
        N *ᵥ b' i = 0 := by
      intro i hi
      rcases h : e i with t | t
      · exact absurd (Finset.mem_map.2 ⟨t, Finset.mem_univ _, by simp [← h]⟩) hi
      · rw [hb', h, hbr]
        exact (bK t).2
    intro i j hij
    have hg : (of fun i => b' i) * N * (of fun i => b' i)ᵀ = altGram (Matrix.toLinearMap₂' K N) b' := by
      rw [← altGram_toLinearMap₂']; rfl
    rw [hg]
    simp only [altGram, of_apply]
    rcases hij with hi | hj
    · rw [hN.toLinearMap₂'_swap, Matrix.toLinearMap₂'_apply', hker i hi, dotProduct_zero, neg_zero]
    · rw [Matrix.toLinearMap₂'_apply', hker j hj, dotProduct_zero]

/-- principal-Pfaffian orders at a root from the rank of the value there -/
theorem pow_dvd_pf_of_rank_le {m : ℕ} {M : Matrix (Fin m) (Fin m) K[X]} (hM : M.IsAltMat) (c : K)
    {r : ℕ} (h : (M.map (eval c)).rank ≤ 2 * r) : (X - C c) ^ (m / 2 - r) ∣ pf M := by
  have hN : (M.map (eval c)).IsAltMat := by
    have := hM.map (evalRingHom c); rwa [coe_evalRingHom] at this
  obtain ⟨B, S, hB, hS, hsupp⟩ := exists_congr_support hN
  have hpf : pf (B.map C * M * (B.map C)ᵀ) = C B.det * pf M := by
    rw [pf_mul_mul_transpose hM, RingHom.map_det C B, RingHom.mapMatrix_apply]
  have hev : (B.map C * M * (B.map C)ᵀ).map (eval c) = B * M.map (eval c) * Bᵀ := by
    have h1 := Matrix.map_mul (L := B.map C * M) (M := (B.map C)ᵀ) (f := evalRingHom c)
    have h2 := Matrix.map_mul (L := B.map C) (M := M) (f := evalRingHom c)
    rw [coe_evalRingHom] at h1 h2
    rw [h1, h2, transpose_map, Matrix.map_map]
    have hC : B.map (eval c ∘ ⇑C) = B := by ext i j; simp
    rw [hC]
  have hmem : ∀ i j, (i ∉ S ∨ j ∉ S) → (B.map C * M * (B.map C)ᵀ) i j ∈ Ideal.span {X - C c} := by
    intro i j hij
    rw [← ker_evalRingHom, RingHom.mem_ker, coe_evalRingHom]
    have := congrFun (congrFun hev i) j
    rw [map_apply] at this
    rw [this, hsupp i j hij]
  have hle : m / 2 - r ≤ m / 2 - S.card / 2 := by omega
  have := Ideal.pow_le_pow_right hle (pf_mem_pow _ _ S hmem)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hpf] at this
  exact (IsUnit.dvd_mul_left (isUnit_C.2 hB)).1 this

/-- principal Pfaffians: if `M(c)` has rank `≤ 2r`, every principal Pfaffian of order `2d` has order
at least `d - r` at `c` (kernelvariation.md l.140–147 with `r = 1`) -/
theorem pow_dvd_pf_principal_of_rank_le {s d : ℕ} {M : Matrix (Fin s) (Fin s) K[X]}
    (hM : M.IsAltMat) (J : Fin (2 * d) → Fin s) (c : K) {r : ℕ}
    (h : (M.map (eval c)).rank ≤ 2 * r) : (X - C c) ^ (d - r) ∣ pf (M.submatrix J J) := by
  have := pow_dvd_pf_of_rank_le (hM.submatrix J) c (r := r)
    ((rank_submatrix_le (M.map (eval c)) J J).trans h)
  rwa [show 2 * d / 2 = d by omega] at this

/-- vanishing value and singular first coefficient: order at least `m/2 + 1`
(kernelvariation.md l.155–157) -/
theorem pow_succ_dvd_pf {m : ℕ} {M₁ : Matrix (Fin m) (Fin m) K[X]} (hM₁ : M₁.IsAltMat) (c : K)
    (h : (M₁.map (eval c)).rank < m) : (X - C c) ^ (m / 2 + 1) ∣ pf ((X - C c) • M₁) := by
  rw [pf_smul, pow_succ]
  refine mul_dvd_mul_left _ (dvd_iff_isRoot.2 ?_)
  have hN : (M₁.map (eval c)).IsAltMat := by
    have := hM₁.map (evalRingHom c); rwa [coe_evalRingHom] at this
  have := pf_map (evalRingHom c) M₁
  rw [coe_evalRingHom] at this
  rw [IsRoot.def, ← this, pf_eq_zero_of_rank_lt hN h]

end Matrix
