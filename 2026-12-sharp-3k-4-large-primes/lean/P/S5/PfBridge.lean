import P.Circle.Pf
import P.Pfaffian.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# S5/PfBridge — `pfDef = Matrix.pf` on alternating matrices

Pfaffian `Circle.pfDef` (lean/P/Circle/Pf.lean, permutation-sum formula with the factor
`1/(2ⁿ n!)`) agrees with the Pfaffian library's `Matrix.pf` (row expansion; file
`P/Pfaffian/Basic.lean` copied unchanged) on
alternating matrices over a field of characteristic zero.

Proof. Let `T(M) = Σ_σ sgn σ ∏_{i<n} M_{σ(2i),σ(2i+1)}` (no normalisation; any commutative ring).
For `M` skew, the summand is invariant under `σ ↦ σ·τ` for `τ` the slot swap `(0 1)` and the pair swaps
`(0 2i)(1 2i+1)`; these move `0` to any position `p`, so the fibres `{σ⁻¹(0) = p}` all have the sum of
the fibre `{σ(0) = 0}`, giving `T = (2n+2)·Σ_{σ(0)=0}`. Decomposing `σ` with `σ(0) = 0`, `σ(1) = q+1` by
`Equiv.Perm.decomposeFin` twice and `Fin.cycleRange` gives the row expansion
`T_{n+1}(M) = (2n+2) Σ_q (-1)^q M_{0,q+1} T_n(M ∖ {0, q+1})`, hence `T_n = 2ⁿ n! · pf` by induction.
-/

open Equiv Finset

noncomputable section

namespace Circle.S5

variable {R : Type*} [CommRing R]

/-- position `2i` -/
def evn {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i, by omega⟩
/-- position `2i+1` -/
def odn {n : ℕ} (i : Fin n) : Fin (2 * n) := ⟨2 * i + 1, by omega⟩

/-- the summand of the permutation-sum Pfaffian -/
def pfTerm (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (σ : Perm (Fin (2 * n))) : R :=
  (Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩)

/-- the unnormalised permutation-sum Pfaffian -/
def pfSum (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : R :=
  ∑ σ : Perm (Fin (2 * n)), pfTerm n M σ

theorem pfTerm_def (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (σ : Perm (Fin (2 * n))) :
    pfTerm n M σ = (Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ (evn i)) (σ (odn i)) := rfl

section symmetries

variable {n : ℕ} (M : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R)

theorem pfTerm_mul_swap01 (hM : ∀ i j, M j i = -M i j) (σ : Perm (Fin (2 * (n + 1)))) :
    pfTerm (n + 1) M (σ * swap (evn 0) (odn 0)) = pfTerm (n + 1) M σ := by
  rw [pfTerm_def, pfTerm_def]
  have hne : (evn 0 : Fin (2 * (n + 1))) ≠ odn 0 := by
    intro h; have := congrArg Fin.val h; simp only [evn, odn] at this; omega
  rw [Perm.sign_mul, Perm.sign_swap hne, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hrest : ∀ i : Fin n, swap (evn 0) (odn 0) (evn i.succ) = evn i.succ ∧
      swap (evn 0) (odn 0) (odn i.succ) = odn i.succ := by
    intro i
    constructor <;> rw [swap_apply_of_ne_of_ne] <;>
      · intro h; have := congrArg Fin.val h; simp only [evn, odn, Fin.val_succ, Fin.val_zero] at this
        omega
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, (hrest _).1, (hrest _).2,
    hM (σ (evn 0)) (σ (odn 0))]
  simp only [Units.val_neg, mul_neg, mul_one, neg_smul, smul_neg, neg_mul, neg_neg]

/-- the pair swap `(0 2i)(1 2i+1)` -/
def pairSwap (i : Fin (n + 1)) : Perm (Fin (2 * (n + 1))) :=
  swap (evn 0) (evn i) * swap (odn 0) (odn i)

theorem pairSwap_ev (i k : Fin (n + 1)) : pairSwap i (evn k) = evn (swap 0 i k) := by
  simp only [pairSwap, Perm.mul_apply, swap_apply_def, evn, odn, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> simp only [Fin.val_zero] at * <;> omega

theorem pairSwap_od (i k : Fin (n + 1)) : pairSwap i (odn k) = odn (swap 0 i k) := by
  simp only [pairSwap, Perm.mul_apply, swap_apply_def, evn, odn, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> simp only [Fin.val_zero] at * <;> omega

theorem sign_pairSwap (i : Fin (n + 1)) : Perm.sign (pairSwap i) = 1 := by
  unfold pairSwap
  rw [Perm.sign_mul, Perm.sign_swap', Perm.sign_swap']
  by_cases hi : (i : ℕ) = 0
  · have : i = 0 := Fin.ext hi
    subst this; simp
  · have h1 : evn (0 : Fin (n + 1)) ≠ evn i := by
      intro h; have := congrArg Fin.val h; simp only [evn, Fin.val_zero] at this; omega
    have h2 : odn (0 : Fin (n + 1)) ≠ odn i := by
      intro h; have := congrArg Fin.val h; simp only [odn, Fin.val_zero] at this; omega
    simp [h1, h2]

theorem pfTerm_mul_pairSwap (σ : Perm (Fin (2 * (n + 1)))) (i : Fin (n + 1)) :
    pfTerm (n + 1) M (σ * pairSwap i) = pfTerm (n + 1) M σ := by
  rw [pfTerm_def, pfTerm_def, Perm.sign_mul, sign_pairSwap, mul_one]
  congr 1
  simp only [Perm.mul_apply, pairSwap_ev, pairSwap_od]
  exact Fintype.prod_equiv (swap (0 : Fin (n + 1)) i) _ _ (fun _ => rfl)

/-- a symmetry sending `0` to `p` -/
def tauP (p : Fin (2 * (n + 1))) : Perm (Fin (2 * (n + 1))) :=
  pairSwap ⟨p / 2, by omega⟩ * (if (p : ℕ) % 2 = 1 then swap (evn 0) (odn 0) else 1)

theorem tauP_zero (p : Fin (2 * (n + 1))) : tauP p (evn 0) = p := by
  unfold tauP
  split_ifs with h
  · rw [Perm.mul_apply, swap_apply_left, pairSwap_od, swap_apply_left]
    ext; simp only [odn]; omega
  · rw [Perm.mul_apply, Perm.one_apply, pairSwap_ev, swap_apply_left]
    ext; simp only [evn]; omega

theorem pfTerm_mul_tauP (hM : ∀ i j, M j i = -M i j) (σ : Perm (Fin (2 * (n + 1))))
    (p : Fin (2 * (n + 1))) : pfTerm (n + 1) M (σ * tauP p) = pfTerm (n + 1) M σ := by
  unfold tauP
  split_ifs
  · rw [← mul_assoc, pfTerm_mul_swap01 M hM, pfTerm_mul_pairSwap]
  · rw [mul_one, pfTerm_mul_pairSwap]

/-- step (b): all fibres of `σ ↦ σ⁻¹ 0` have the same sum -/
theorem pfSum_eq_card_mul (hM : ∀ i j, M j i = -M i j) :
    pfSum (n + 1) M =
      (2 * (n + 1) : ℕ) • ∑ σ ∈ univ.filter (fun σ : Perm (Fin (2 * (n + 1))) => σ (evn 0) = evn 0),
        pfTerm (n + 1) M σ := by
  unfold pfSum
  rw [← Finset.sum_fiberwise univ (fun σ : Perm (Fin (2 * (n + 1))) => σ.symm (evn 0))]
  have hfib : ∀ p : Fin (2 * (n + 1)),
      ∑ σ ∈ univ.filter (fun σ : Perm (Fin (2 * (n + 1))) => σ.symm (evn 0) = p),
        pfTerm (n + 1) M σ =
      ∑ σ ∈ univ.filter (fun σ : Perm (Fin (2 * (n + 1))) => σ (evn 0) = evn 0),
        pfTerm (n + 1) M σ := by
    intro p
    rw [← Finset.sum_congr rfl (fun σ _ => pfTerm_mul_tauP M hM σ p)]
    refine Finset.sum_nbij' (fun σ => σ * tauP p) (fun σ => σ * (tauP p)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [Perm.mul_apply, tauP_zero, ← hσ, Equiv.apply_symm_apply]
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [Equiv.symm_apply_eq, Perm.mul_apply]
      have : (tauP p)⁻¹ p = evn 0 := by rw [Perm.inv_eq_iff_eq, tauP_zero]
      rw [this, hσ]
    · intro σ _; simp
    · intro σ _; simp
    · intro σ _; rfl
  rw [Finset.sum_congr rfl (fun p _ => hfib p), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]

end symmetries

/-- reindexing the permutation sum by a permutation `c` of the positions -/
theorem sum_reindex {n : ℕ} (c : Perm (Fin (2 * n))) (N : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∑ ρ : Perm (Fin (2 * n)), (Perm.sign ρ : ℤ) • ∏ i : Fin n, N (c (ρ (evn i))) (c (ρ (odn i))) =
      (Perm.sign c : ℤ) • pfSum n N := by
  have h : pfSum n N = (Perm.sign c : ℤ) •
      ∑ ρ : Perm (Fin (2 * n)), (Perm.sign ρ : ℤ) • ∏ i : Fin n, N (c (ρ (evn i))) (c (ρ (odn i))) := by
    unfold pfSum
    rw [← Fintype.sum_equiv (Equiv.mulLeft c) (fun ρ => pfTerm n N (c * ρ)) (pfTerm n N)
      (fun _ => rfl), Finset.smul_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [pfTerm_def, smul_smul]
    simp only [Perm.mul_apply, Perm.sign_mul, Units.val_mul]
  rw [h, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

section rowExpansion

variable {n : ℕ} (M : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R)

/-- the summand at `σ = D(0, D(q, ρ))` (`D = decomposeFin.symm`) -/
theorem pfTerm_decompose (q : Fin (2 * n + 1)) (ρ : Perm (Fin (2 * n))) :
    pfTerm (n + 1) M (Perm.decomposeFin.symm (0, Perm.decomposeFin.symm (q, ρ))) =
      ((ite (q = 0) 1 (-1) * Perm.sign ρ : ℤˣ) : ℤ) • (M 0 q.succ *
        ∏ i : Fin n, M ((swap 0 q (ρ (evn i)).succ).succ) ((swap 0 q (ρ (odn i)).succ).succ)) := by
  rw [pfTerm_def, Perm.decomposeFin.symm_sign, if_pos rfl, one_mul, Perm.decomposeFin.symm_sign,
    Fin.prod_univ_succ]
  have h0 : (evn 0 : Fin (2 * (n + 1))) = (0 : Fin (2 * n + 1 + 1)) := Fin.ext rfl
  have h1 : (odn 0 : Fin (2 * (n + 1))) = ((0 : Fin (2 * n + 1)).succ : Fin (2 * n + 1 + 1)) :=
    Fin.ext rfl
  have hev : ∀ i : Fin n, (evn i.succ : Fin (2 * (n + 1))) =
      ((evn i : Fin (2 * n)).succ.succ : Fin (2 * n + 1 + 1)) := by
    intro i; ext; simp only [evn, Fin.val_succ]; omega
  have hod : ∀ i : Fin n, (odn i.succ : Fin (2 * (n + 1))) =
      ((odn i : Fin (2 * n)).succ.succ : Fin (2 * n + 1 + 1)) := by
    intro i; ext; simp only [odn, Fin.val_succ]; omega
  simp only [h0, h1, hev, hod, Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ,
    swap_self, Equiv.refl_apply]

/-- the fibre sum over `σ = D(0, D(q, ·))`, given the position permutation `c` for `q` -/
theorem sum_decompose_q (q : Fin (2 * n + 1)) (c : Perm (Fin (2 * n)))
    (hc : ∀ x, ((swap 0 q x.succ).succ : Fin (2 * n + 1 + 1)) = Matrix.pfSkip q (c x))
    (hs : ((ite (q = 0) 1 (-1) * Perm.sign c : ℤˣ) : ℤ) = (-1) ^ (q : ℕ)) :
    ∑ ρ : Perm (Fin (2 * n)),
        pfTerm (n + 1) M (Perm.decomposeFin.symm (0, Perm.decomposeFin.symm (q, ρ))) =
      (-1 : R) ^ (q : ℕ) * M 0 q.succ *
        pfSum n (M.submatrix (Matrix.pfSkip q) (Matrix.pfSkip q)) := by
  set N := M.submatrix (Matrix.pfSkip q) (Matrix.pfSkip q)
  have hterm : ∀ ρ : Perm (Fin (2 * n)),
      pfTerm (n + 1) M (Perm.decomposeFin.symm (0, Perm.decomposeFin.symm (q, ρ))) =
        M 0 q.succ * (((ite (q = 0) 1 (-1) : ℤˣ) : ℤ) •
          ((Perm.sign ρ : ℤ) • ∏ i : Fin n, N (c (ρ (evn i))) (c (ρ (odn i))))) := by
    intro ρ
    rw [pfTerm_decompose, Units.val_mul, mul_smul, mul_smul_comm, mul_smul_comm]
    simp only [N, Matrix.submatrix_apply, hc]
  rw [Finset.sum_congr rfl (fun ρ _ => hterm ρ), ← Finset.mul_sum, ← Finset.smul_sum,
    sum_reindex, smul_smul, ← Units.val_mul, hs]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

theorem sum_decompose (q : Fin (2 * n + 1)) :
    ∑ ρ : Perm (Fin (2 * n)),
        pfTerm (n + 1) M (Perm.decomposeFin.symm (0, Perm.decomposeFin.symm (q, ρ))) =
      (-1 : R) ^ (q : ℕ) * M 0 q.succ *
        pfSum n (M.submatrix (Matrix.pfSkip q) (Matrix.pfSkip q)) := by
  cases q using Fin.cases with
  | zero =>
    refine sum_decompose_q M 0 1 (fun x => ?_) (by simp)
    simp [Matrix.pfSkip]
  | succ i =>
    refine sum_decompose_q M i.succ (Fin.cycleRange i) (fun x => ?_) ?_
    · simp only [Matrix.pfSkip, Fin.succAbove_cycleRange]
    · rw [if_neg (Fin.succ_ne_zero i), Fin.sign_cycleRange, Fin.val_succ, pow_succ]
      simp [mul_comm]

/-- step (c): the row expansion of the fibre `σ 0 = 0` -/
theorem sum_fix_zero :
    ∑ σ ∈ univ.filter (fun σ : Perm (Fin (2 * (n + 1))) => σ (evn 0) = evn 0),
        pfTerm (n + 1) M σ =
      ∑ q : Fin (2 * n + 1), (-1 : R) ^ (q : ℕ) * M 0 q.succ *
        pfSum n (M.submatrix (Matrix.pfSkip q) (Matrix.pfSkip q)) := by
  have h0 : (evn 0 : Fin (2 * (n + 1))) = (0 : Fin (2 * n + 1 + 1)) := Fin.ext rfl
  have key : ∀ {m : ℕ} (g : Perm (Fin (m + 1)) → R),
      ∑ σ, g σ = ∑ p, ∑ e, g (Perm.decomposeFin.symm (p, e)) := by
    intro m g
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv Perm.decomposeFin _ _ (fun σ => by simp)
  rw [Finset.sum_filter, h0]
  refine (key (m := 2 * n + 1)
    (fun σ => if σ 0 = 0 then pfTerm (n + 1) M σ else 0)).trans ?_
  rw [Fintype.sum_eq_single 0]
  · simp only [Perm.decomposeFin_symm_apply_zero, if_true]
    refine (key (m := 2 * n)
      (fun e => pfTerm (n + 1) M (Perm.decomposeFin.symm (0, e)))).trans ?_
    exact Finset.sum_congr rfl (fun q _ => sum_decompose M q)
  · intro p hp
    refine Finset.sum_eq_zero (fun e _ => ?_)
    rw [if_neg]
    rw [Perm.decomposeFin_symm_apply_zero]
    exact hp

end rowExpansion

/-- the permutation sum is `2ⁿ n!` times the Pfaffian, for skew matrices over any commutative ring -/
theorem pfSum_eq : ∀ (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) R), (∀ i j, M j i = -M i j) →
    pfSum n M = ((2 : R) ^ n * (n.factorial : R)) * Matrix.pf M
  | 0, M, _ => by
    have h1 : ∀ σ : Perm (Fin (2 * 0)), σ = 1 := fun σ => Equiv.ext (fun x => x.elim0)
    unfold pfSum
    rw [Fintype.sum_eq_single 1 (fun σ hσ => absurd (h1 σ) hσ)]
    simp only [pfTerm, Finset.univ_eq_empty, Finset.prod_empty, pow_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul, Perm.sign_one, Units.val_one, one_smul]
    rfl
  | n + 1, M, hM => by
    rw [pfSum_eq_card_mul M hM, sum_fix_zero, Matrix.pf_succ_succ (m := 2 * n) M, Finset.smul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [pfSum_eq n (M.submatrix (Matrix.pfSkip q) (Matrix.pfSkip q)) (fun i j => hM _ _)]
    simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
    have : (0 : Fin (2 * (n + 1))) = (0 : Fin (2 * n + 1 + 1)) := rfl
    ring

/-- **Bridge** `pfDef = Matrix.pf` on skew matrices over a field of characteristic zero. -/
theorem pfDef_eq_pf_of_skew {F : Type*} [Field F] [CharZero F] (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) F) (hA : ∀ i j, A j i = -A i j) :
    pfDef n A = Matrix.pf A := by
  have h := pfSum_eq n A hA
  have hne : (2 : F) ^ n * (n.factorial : F) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  unfold pfDef
  change 1 / ((2 : F) ^ n * (n.factorial : F)) * pfSum n A = _
  rw [h, ← mul_assoc, one_div, inv_mul_cancel₀ hne, one_mul]

/-- **Bridge** `pfDef = Matrix.pf` on alternating matrices (`Matrix.IsAltMat` of the Pfaffian
library) over a field of characteristic zero. -/
theorem pfDef_eq_pf {F : Type*} [Field F] [CharZero F] (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) F) (hA : A.IsAltMat) : pfDef n A = Matrix.pf A :=
  pfDef_eq_pf_of_skew n A hA.2

end Circle.S5
