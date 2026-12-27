import P.QC.ShortLemmas

/-!
# QC/ShortCore — the abstract core of the short polynomial test (Q22)

`w3-orbit.tex`, proof of prop:w3-short, over any field `k` of characteristic zero. A row `P₀ ∈ k[T]^κ`, a
polynomial matrix `N(T)` of degree `≤ 2`, and the rows `P_{l+1}(T) = P_l(qT) N(T)`.

* the first `b = |κ|` rows are dependent once they all kill nonzero vectors `H_t` at more than
  `b(d + 2b)` points (`exists_k0`); `k₀` is the least index of dependence;
* the Plücker vector `D` of the span of `P₀ … P_{k₀−1}` satisfies `Λ^{k₀}N(T)ᵀ D(qT) ∝ D(T)` (`plucker_rel`).
-/

open Polynomial Matrix Finset

noncomputable section

namespace Circle.QC

variable {k : Type*} [Field k] [DecidableEq k] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- the rows `P_{l+1}(T) = P_l(qT) N(T)` -/
def rws (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) : ℕ → κ → k[X]
  | 0 => P0
  | l + 1 => (fun c => sub q (rws q N P0 l c)) ᵥ* N

theorem rws_zero (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) : rws q N P0 0 = P0 := rfl

theorem rws_succ (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) (l : ℕ) (c : κ) :
    rws q N P0 (l + 1) c = ∑ c', sub q (rws q N P0 l c') * N c' c := rfl

theorem rws_deg (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) {d : ℕ} (hP0 : ∀ c, (P0 c).natDegree ≤ d)
    (hN : ∀ c c', (N c c').natDegree ≤ 2) : ∀ l c, (rws q N P0 l c).natDegree ≤ d + 2 * l := by
  intro l
  induction l with
  | zero => exact hP0
  | succ l ih =>
    intro c
    rw [rws_succ]
    refine natDegree_sum_le_of_forall_le _ _ fun c' _ => natDegree_mul_le.trans ?_
    have := (natDegree_sub_le q _).trans (ih c')
    have := hN c' c
    omega

/-- the fraction field -/
abbrev Fr (k : Type*) [Field k] := FractionRing k[X]

/-- the rows in the fraction field -/
def rv (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) (l : ℕ) : κ → Fr k :=
  fun c => algebraMap k[X] (Fr k) (rws q N P0 l c)

theorem lin_indep_of (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) :
    ∀ n : ℕ, (∀ j < n, rv q N P0 j ∉ Submodule.span (Fr k) (Set.range fun l : Fin j => rv q N P0 l)) →
      LinearIndependent (Fr k) (fun l : Fin n => rv q N P0 l) := by
  intro n
  induction n with
  | zero => intro _; exact linearIndependent_empty_type
  | succ n ih =>
    intro h
    have hfun : (fun l : Fin (n + 1) => rv q N P0 l) = Fin.snoc (fun l : Fin n => rv q N P0 l) (rv q N P0 n) := by
      funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp
      · simp
    rw [hfun]
    exact (ih fun j hj => h j (by omega)).finSnoc (h n (by omega))

/-- **the first `b` rows are dependent** -/
theorem rows_dependent (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) {d J : ℕ}
    (hP0d : ∀ c, (P0 c).natDegree ≤ d) (hN : ∀ c c', (N c c').natDegree ≤ 2)
    (hJ : Fintype.card κ * (d + 2 * Fintype.card κ) ≤ J)
    (S : Finset k) (hSJ : J < S.card) (H : k → κ → k) (hH0 : ∀ t ∈ S, H t ≠ 0)
    (hH : ∀ t ∈ S, ∀ l < Fintype.card κ, ∑ c, (rws q N P0 l c).eval t * H t c = 0) :
    ¬ LinearIndependent (Fr k) (fun l : Fin (Fintype.card κ) => rv q N P0 l) := by
  set b := Fintype.card κ
  set e := Fintype.equivFin κ
  set M : Matrix κ κ k[X] := Matrix.of fun c' c => rws q N P0 (e c') c
  have hdeg : M.det.natDegree ≤ J := by
    refine (natDegree_det_le_rows M (fun _ => d + 2 * b) fun c' c => ?_).trans ?_
    · refine (rws_deg q N P0 hP0d hN _ c).trans ?_
      have := (e c').2; omega
    · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; exact hJ
  have hM : M.det = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S (fun t ht => ?_) (by omega)
    rw [← coe_evalRingHom, RingHom.map_det]
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨H t, hH0 t ht, funext fun c' => ?_⟩
    simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
      coe_evalRingHom, Pi.zero_apply]
    exact hH t ht _ (e c').2
  intro hli
  have hMF : (M.map (algebraMap k[X] (Fr k))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hM, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hMF
  have := Fintype.linearIndependent_iff.1 hli (fun l => v (e.symm l)) (by
    funext c
    have := congrFun hv c
    simp only [vecMul, dotProduct, Matrix.map_apply, M, Matrix.of_apply, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rv, Pi.zero_apply]
    rw [← this]
    exact Fintype.sum_equiv e.symm _ _ fun l => by simp)
  exact hv0 (funext fun c => by simpa using this (e c))

/-- **the least index of dependence** -/
theorem exists_k0 (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) (hP0 : P0 ≠ 0)
    (hdep : ¬ LinearIndependent (Fr k) (fun l : Fin (Fintype.card κ) => rv q N P0 l)) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ k0 < Fintype.card κ ∧
      LinearIndependent (Fr k) (fun l : Fin k0 => rv q N P0 l) ∧
      rv q N P0 k0 ∈ Submodule.span (Fr k) (Set.range fun l : Fin k0 => rv q N P0 l) := by
  have hex : ∃ j, j < Fintype.card κ ∧
      rv q N P0 j ∈ Submodule.span (Fr k) (Set.range fun l : Fin j => rv q N P0 l) := by
    by_contra hc
    push_neg at hc
    exact hdep (lin_indep_of q N P0 _ hc)
  classical
  obtain ⟨k0, hk0def⟩ : ∃ k0, k0 = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨hk0b, hk0⟩ := Nat.find_spec hex
  rw [← hk0def] at hk0b hk0
  have hmin : ∀ j < k0, rv q N P0 j ∉ Submodule.span (Fr k) (Set.range fun l : Fin j => rv q N P0 l) :=
    fun j hj hmem => Nat.find_min hex (hk0def ▸ hj) ⟨by omega, hmem⟩
  refine ⟨k0, ?_, hk0b, lin_indep_of q N P0 k0 hmin, hk0⟩
  by_contra h0
  have h00 : k0 = 0 := by omega
  rw [h00] at hk0
  have : rv q N P0 0 = 0 := by
    have hr : Set.range (fun l : Fin 0 => rv q N P0 l) = ∅ := Set.range_eq_empty _
    rw [hr, Submodule.span_empty, Submodule.mem_bot] at hk0
    exact hk0
  apply hP0
  funext c
  have := congrFun this c
  simp only [rv, rws_zero, Pi.zero_apply] at this
  exact (IsFractionRing.injective k[X] (Fr k)) (by rw [this, Pi.zero_apply, map_zero])

/-- the matrix of the first `k0` rows -/
def rowMat (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) (k0 : ℕ) : Matrix (Fin k0) κ k[X] :=
  Matrix.of fun l c => rws q N P0 l c

theorem rowMat_shift (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) (k0 : ℕ) :
    (rowMat q N P0 k0).map (sub q) * N = Matrix.of fun (l : Fin k0) c => rws q N P0 (l + 1) c := by
  ext l c
  simp only [Matrix.mul_apply, Matrix.map_apply, rowMat, Matrix.of_apply, rws_succ]

/-- **the Plücker relation**: `Λ^{k₀}Nᵀ · D(qT) = y · D(T)` in the fraction field -/
theorem plucker_rel (q : k) (N : Matrix κ κ k[X]) (P0 : κ → k[X]) (k0 : ℕ) (hk0 : 1 ≤ k0)
    (hspan : rv q N P0 k0 ∈ Submodule.span (Fr k) (Set.range fun l : Fin k0 => rv q N P0 l)) :
    ∃ y : Fr k, ∀ f, algebraMap k[X] (Fr k)
      ((cmp k0 Nᵀ *ᵥ fun f => sub q (pl (rowMat q N P0 k0)ᵀ f)) f) =
        y * algebraMap k[X] (Fr k) (pl (rowMat q N P0 k0)ᵀ f) := by
  set ι := algebraMap k[X] (Fr k)
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun (Fr k)).1 hspan
  -- rows `1 … k0` are `Y` times rows `0 … k0−1`
  set Y : Matrix (Fin k0) (Fin k0) (Fr k) := Matrix.of fun l l' =>
    if (l : ℕ) + 1 < k0 then (if (l' : ℕ) = l + 1 then 1 else 0) else γ l'
  have hY : (Matrix.of fun (l : Fin k0) c => rws q N P0 (l + 1) c).map ι =
      Y * (rowMat q N P0 k0).map ι := by
    ext l c
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, rowMat, Y]
    by_cases hl : (l : ℕ) + 1 < k0
    · simp only [hl, if_true, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨l + 1, hl⟩]
      · simp
      · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h))]
      · simp
    · simp only [hl, if_false]
      have hl' : (l : ℕ) + 1 = k0 := by have := l.2; omega
      have := congrFun hγ c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rv] at this
      rw [hl', ← this]
  refine ⟨(k0.factorial : Fr k) * Y.det, fun f => ?_⟩
  have h1 := pl_mul Nᵀ ((rowMat q N P0 k0).map (sub q))ᵀ f
  rw [← transpose_mul, rowMat_shift] at h1
  have h2 : pl ((rowMat q N P0 k0).map (sub q))ᵀ = fun f => sub q (pl (rowMat q N P0 k0)ᵀ f) := by
    funext f; rw [← transpose_map, pl_map]
  rw [h2] at h1
  rw [← h1, map_mul, map_natCast, ← pl_map, Matrix.transpose_map, hY, transpose_mul, pl_mul_right,
    Pi.smul_apply, smul_eq_mul, det_transpose, ← pl_map, Matrix.transpose_map, mul_assoc]

end Circle.QC
