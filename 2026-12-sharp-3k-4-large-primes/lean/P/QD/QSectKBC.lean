import Mathlib
import P.QD.QSectAlg2
import P.QD.QSectBC

/-!
# QD/QSectKBC — proof of `KerBaseChangeStmt` from `baseChange`
-/

namespace Circle.QSect

/-- the linear form with coefficient vector `v` -/
private noncomputable def formK {K ι : Type} [Field K] [Fintype ι] (v : ι → K) : (ι → K) →ₗ[K] K :=
  ∑ a, v a • LinearMap.proj a

private lemma formK_apply {K ι : Type} [Field K] [Fintype ι] (v h : ι → K) :
    formK v h = ∑ a, v a * h a := by
  simp [formK, LinearMap.sum_apply]

theorem kerBaseChange : KerBaseChangeStmt := by
  intro K F _ _ ψ ι _ _ t n y hy
  classical
  let 𝒰 : Submodule K (ι → K) := ⨅ i, LinearMap.ker (formK (n i))
  have h𝒰 : (𝒰 : Set (ι → K)) = {h : ι → K | ∀ i, ∑ a, n i a * h a = 0} := by
    ext h
    simp [𝒰, formK_apply]
  obtain ⟨t', n', hn1, hn2⟩ := baseChange K F ψ ι 𝒰
  rw [← h𝒰, hn2]
  intro k
  have hle : ⨅ i, LinearMap.ker (formK (n i)) ≤ LinearMap.ker (formK (n' k)) := by
    intro h hh
    rw [LinearMap.mem_ker, formK_apply]
    exact (hn1 h).1 hh k
  have hspan := mem_span_of_iInf_ker_le_ker hle
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hspan
  have hcoef : ∀ b, n' k b = ∑ i, c i * n i b := by
    intro b
    have := congrArg (fun L : (ι → K) →ₗ[K] K => L (Pi.single b 1)) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, formK_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul] at this
    exact this.symm
  calc ∑ a, ψ (n' k a) * y a = ∑ a, ∑ i, ψ (c i) * (ψ (n i a) * y a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcoef a, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_assoc]
    _ = ∑ i, ψ (c i) * ∑ a, ψ (n i a) * y a := by
        rw [Finset.sum_comm]
        simp [Finset.mul_sum]
    _ = 0 := by simp [hy]

end Circle.QSect
