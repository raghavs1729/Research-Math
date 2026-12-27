import P.S45.Chart4BridgeN

/-!
# S45/Pt3Spec — values of matrix expressions at the points of a specialization

`Spec.valV_mulVec`, `Spec.valM_mul`, `Spec.valV_pow` (powers of a matrix applied to a vector), `Spec.valM_contract`
(the value of `contract τ_z a` is the contraction at the point). Used by `Pt3Joint` to specialize the joint
condition `(A − λ(h))^N b ∈ H`.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

section Mem

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]

theorem mulVec_mem {M : Matrix m n (Kbar m₁ m₂ m₃)} (hM : ∀ i j, M i j ∈ specAlg f)
    {v : n → Kbar m₁ m₂ m₃} (hv : ∀ a, v a ∈ specAlg f) (a : m) : (M *ᵥ v) a ∈ specAlg f :=
  Subalgebra.sum_mem _ fun j _ => mul_mem (hM a j) (hv j)

theorem mul_mem_mat {M : Matrix m n (Kbar m₁ m₂ m₃)} (hM : ∀ i j, M i j ∈ specAlg f)
    {N : Matrix n o (Kbar m₁ m₂ m₃)} (hN : ∀ i j, N i j ∈ specAlg f) (i : m) (j : o) :
    (M * N) i j ∈ specAlg f :=
  Subalgebra.sum_mem _ fun l _ => mul_mem (hM i l) (hN l j)

theorem contract_mem (hi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {a : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃}
    (ha : ∀ i, a i ∈ specAlg f) (v w : Idx m₁ m₂ m₃) :
    contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) a v w ∈ specAlg f :=
  Subalgebra.sum_mem _ fun u _ => mul_mem (ha u) (tauZ_mem hi u v w)

theorem pow_apply_mem [DecidableEq n] {M : Matrix n n (Kbar m₁ m₂ m₃)} (hM : ∀ i j, M i j ∈ specAlg f)
    {v : n → Kbar m₁ m₂ m₃} (hv : ∀ a, v a ∈ specAlg f) (N : ℕ) (a : n) :
    ((Matrix.toLin' M ^ N) v) a ∈ specAlg f := by
  induction N generalizing a with
  | zero => simpa using hv a
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact mulVec_mem hM ih a

end Mem

namespace Spec

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {p : ZX m₁ m₂ m₃ → ℂ} (hp : p ∈ Sp.V)
  {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]

/-- values of a vector indexed by any type -/
def valW (v : n → Kbar m₁ m₂ m₃) (hv : ∀ a, v a ∈ specAlg f) : n → ℂ := fun a => Sp.val hp (v a) (hv a)

omit [Fintype n] in
theorem valW_congr {v w : n → Kbar m₁ m₂ m₃} (h : v = w) (hv : ∀ a, v a ∈ specAlg f)
    (hw : ∀ a, w a ∈ specAlg f) : Sp.valW hp v hv = Sp.valW hp w hw := by subst h; rfl

theorem valW_mulVec {M : Matrix m n (Kbar m₁ m₂ m₃)} (hM : ∀ i j, M i j ∈ specAlg f)
    {v : n → Kbar m₁ m₂ m₃} (hv : ∀ a, v a ∈ specAlg f) :
    Sp.valW hp (M *ᵥ v) (mulVec_mem hM hv) = Sp.valM hp M hM *ᵥ Sp.valW hp v hv := by
  funext a
  refine (Sp.val_sum hp Finset.univ (fun j => M a j * v j) (fun j => mul_mem (hM a j) (hv j))).trans ?_
  exact Finset.sum_congr rfl fun j _ => Sp.val_mul hp _ _ (hM a j) (hv j)

theorem valM_mul {M : Matrix m n (Kbar m₁ m₂ m₃)} (hM : ∀ i j, M i j ∈ specAlg f)
    {N : Matrix n o (Kbar m₁ m₂ m₃)} (hN : ∀ i j, N i j ∈ specAlg f) :
    Sp.valM hp (M * N) (mul_mem_mat hM hN) = Sp.valM hp M hM * Sp.valM hp N hN := by
  ext i j
  refine (Sp.val_sum hp Finset.univ (fun l => M i l * N l j) (fun l => mul_mem (hM i l) (hN l j))).trans ?_
  exact Finset.sum_congr rfl fun l _ => Sp.val_mul hp _ _ (hM i l) (hN l j)

omit [Fintype m] [Fintype n] in
theorem valM_congr {M N : Matrix m n (Kbar m₁ m₂ m₃)} (h : M = N) (hM : ∀ i j, M i j ∈ specAlg f)
    (hN : ∀ i j, N i j ∈ specAlg f) : Sp.valM hp M hM = Sp.valM hp N hN := by subst h; rfl

theorem valW_pow [DecidableEq n] {M : Matrix n n (Kbar m₁ m₂ m₃)} (hM : ∀ i j, M i j ∈ specAlg f)
    {v : n → Kbar m₁ m₂ m₃} (hv : ∀ a, v a ∈ specAlg f) (N : ℕ) :
    Sp.valW hp ((Matrix.toLin' M ^ N) v) (pow_apply_mem hM hv N) =
      (Matrix.toLin' (Sp.valM hp M hM) ^ N) (Sp.valW hp v hv) := by
  induction N with
  | zero => exact Sp.valW_congr hp (by simp) _ hv
  | succ N ih =>
    have e : (Matrix.toLin' M ^ (N + 1)) v = M *ᵥ ((Matrix.toLin' M ^ N) v) := by
      rw [pow_succ', mul_apply_eq_comp]; rfl
    rw [Sp.valW_congr hp e _ (mulVec_mem hM (pow_apply_mem hM hv N)), Sp.valW_mulVec hp hM (pow_apply_mem hM hv N), ih,
      pow_succ', mul_apply_eq_comp]
    rfl

/-- the value of the contraction `ω_a` is the contraction at the point -/
theorem valM_contract (hi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {a : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃}
    (ha : ∀ i, a i ∈ specAlg f) :
    Sp.valM hp (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) a) (contract_mem hi ha) =
      contract (T.tauZ (p none)) (Sp.valV hp a ha) := by
  ext v w
  refine (Sp.val_sum hp Finset.univ (fun u => a u * T.tauZ (zF (Kbar m₁ m₂ m₃) T) u v w)
    (fun u => mul_mem (ha u) (tauZ_mem hi u v w))).trans ?_
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Sp.val_mul hp _ _ (ha u) (tauZ_mem hi u v w), Sp.val_tauZ hp hi]
  rfl

end Spec

end S45

end Circle
