import P.Poly.M12Assembly
import P.Poly.UnitaryLog

/-!
# M12: the hypothesis `SUExp` is a theorem

`suExp`: `SU(n) = exp(su(n))`, from `UnitaryLog.exists_traceless_skew_exp_eq` (continuous functional
calculus, Hermitian spectral theorem, shift of one angle by `2πk`). Hence M12 holds as soon as the generator
condition holds (`m12_of_generators'`), with no remaining hypothesis on matrix groups.
-/

open Matrix

namespace CirclePlan.Poly

theorem suExp (n : Type*) [Fintype n] [DecidableEq n] : SUExp n :=
  fun W hW => exists_traceless_skew_exp_eq W hW

/-- **M12 from the generator condition alone**, for `U = diag(u)`, `V = U R_p`. -/
theorem m12_of_generators' {b : ℕ} (u : Fin (b + 1) → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (p : Fin (b + 1) → ℂ) (hp : ∑ i, ‖p i‖ ^ 2 = 1)
    (hA : ∀ k : Fin (b + 1), k ≠ 0 → (E 0 k - E k 0 : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ) ∈
      lieOfClosure (unitU u hu) (unitV u hu p hp))
    (hB : ∀ k : Fin (b + 1), k ≠ 0 →
      Complex.I • (E 0 k + E k 0 : Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ) ∈
        lieOfClosure (unitU u hu) (unitV u hu p hp)) :
    (specialUnitaryGroup (Fin (b + 1)) ℂ : Set (Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ)) ⊆
      closure (Submonoid.closure {diagonal u, diagonal u * reflQuarter p} :
        Set (Matrix (Fin (b + 1)) (Fin (b + 1)) ℂ)) :=
  m12_of_generators (suExp _) u hu p hp hA hB

end CirclePlan.Poly
