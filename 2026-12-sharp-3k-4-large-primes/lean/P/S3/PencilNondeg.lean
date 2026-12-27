import P.S3.GraphPtUniqueStmt
import P.S3.PencilKer
import P.S3.PencilFrame
import P.Claim4.Alt

/-!
# S3/PencilNondeg — `PencilNondeg` from `τ(t)(w, u₁, u₂) ≠ 0`, `u₁, u₂ ∈ ker L_t(y)` (U3)

* `exists_pencil_minor`: for skew `A`, `B` and `u₁, u₂ ∈ ker A` with `u₁ ⬝ B u₂ ≠ 0` there is `J` with
  `|J| = rank A + 2` whose pencil minor `det (A_J + β B_J)` is not divisible by `β⁴`;
* `pencilNondeg_of_tau`: `PencilNondeg T t y w` when `rank L_t(y) + 2 = 2r` and `τ(t)(w, u₁, u₂) ≠ 0` for some
  `u₁, u₂ ∈ ker L_t(y)`.
-/

open Matrix Polynomial Circle

noncomputable section

namespace S3

theorem exists_pencil_minor {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : ∀ a b, A b a = -A a b) (hB : ∀ a b, B b a = -B a b)
    (u₁ u₂ : ι → ℂ) (h1 : A *ᵥ u₁ = 0) (h2 : A *ᵥ u₂ = 0) (hne : u₁ ⬝ᵥ B *ᵥ u₂ ≠ 0) :
    ∃ J : Finset ι, J.card = A.rank + 2 ∧
      ¬ (X ^ 4 ∣ (of fun x y : J => C (A x.1 y.1) + X * C (B x.1 y.1) : Matrix J J ℂ[X]).det) := by
  obtain ⟨I, a, b, ua, ub, hI, hdet, haI, hbI, hab, hAa, hAb, -, -, hsa, hsb, hσ⟩ :=
    exists_kernel_pair A B hA hB u₁ u₂ h1 h2 hne
  obtain ⟨J, hJ, hX⟩ := pencil_minor_of_pair A B hA hB I a b ua ub hdet haI hbI hab hAa hAb hsa hsb hσ
  exact ⟨J, by rw [hJ, hI], hX⟩

namespace GPt

variable {m₁ m₂ m₃ : ℕ}

theorem Lt_skew (T : Trio m₁ m₂ m₃) (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) (a b : Idx m₁ m₂ m₃) :
    T.Lt t y b a = -T.Lt t y a b := by
  show ∑ u, y u * T.tauExp t u b a = -∑ u, y u * T.tauExp t u a b
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by
    rw [show T.tauExp t u b a = -T.tauExp t u a b from c4_altExtend_swap23 _ u a b]; ring

theorem tau3_eq_dot (T : Trio m₁ m₂ m₃) (t : ℂ) (w u₁ u₂ : Idx m₁ m₂ m₃ → ℂ) :
    tau3 T t w u₁ u₂ = u₁ ⬝ᵥ T.Lt t w *ᵥ u₂ := by
  show ∑ i, ∑ j, ∑ k, w i * u₁ j * u₂ k * T.tauExp t i j k =
    ∑ j, u₁ j * ∑ k, (∑ i, w i * T.tauExp t i j k) * u₂ k
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **U3**: first-order nondegeneracy of the pencil from `τ(t)(w, u₁, u₂) ≠ 0` on the kernel of `L_t(y)` -/
theorem pencilNondeg_of_tau (T : Trio m₁ m₂ m₃) (t : ℂ) (y w u₁ u₂ : Idx m₁ m₂ m₃ → ℂ)
    (hrank : (T.Lt t y).rank + 2 = twoR T) (h1 : T.Lt t y *ᵥ u₁ = 0) (h2 : T.Lt t y *ᵥ u₂ = 0)
    (hne : tau3 T t w u₁ u₂ ≠ 0) : PencilNondeg T t y w := by
  rw [tau3_eq_dot] at hne
  obtain ⟨J, hJ, hX⟩ := exists_pencil_minor (T.Lt t y) (T.Lt t w) (Lt_skew T t y) (Lt_skew T t w)
    u₁ u₂ h1 h2 hne
  exact ⟨J, by rw [hJ, hrank], hX⟩

end GPt

end S3
