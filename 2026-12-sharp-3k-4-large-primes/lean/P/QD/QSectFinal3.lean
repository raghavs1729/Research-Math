import P.QD.QSectFinal2

/-!
# QD/QSectFinal3 — the trace identity transported along a lift of `z ↦ T^Q`

`trace_KT`: for `v` in `𝒰_Q` (generic fibre, `quarterUQ`) and a lift `ι`,
`Σ_a L_a(T^Q, x) v_a = f_0(T^Q, x) · Σ_{s∈Δ} ℓ^ι_s(v)`.
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

namespace Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem substTQ_zero (Q : ℕ) : substTQ Q (0 : SZ) = 0 := by unfold substTQ; exact map_zero _

theorem trace_KT {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T} {Δ : Finset (Fin ED.n)}
    (hΔ : IsQuarterActive QM S3 ED Δ) (Q : ℕ) (ι : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (hι : IsSubstLift Q ι)
    {v : Idx m₁ m₂ m₃ → Kz} (hv : v ∈ quarterUQ ED Δ Q) :
    algebraMap Kz (Kbar m₁ m₂ m₃) (∑ a, algebraMap SZ Kz (substTQ Q (Lvec (S3.f 0) a)) * v a) =
      polyBar (substTQ Q (S3.f 0)) * ∑ s ∈ Δ, QD2.lamT ED ι s (toBar v) := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    have key := congrArg ι (hΔ.2.2.2.2 Y (QC2.quarterU_le ED Δ hY) hY 0)
    have hl : ι (algebraMap Kz (Kbar m₁ m₂ m₃) (algebraMap SZ Kz
        (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0),
          MvPolynomial.pderiv (some a) (S3.f 0) * Y a))) =
        polyBar (substTQ Q (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0),
          MvPolynomial.pderiv (some a) (S3.f 0) * Y a)) := hι _
    have hr1 : ι (algebraMap Kz (Kbar m₁ m₂ m₃) (algebraMap SZ Kz (S3.f 0))) = polyBar (substTQ Q (S3.f 0)) :=
      hι _
    have hlam : ∀ s, ι (ED.lam s (toBar fun a => algebraMap SZ Kz (Y a))) =
        QD2.lamT ED ι s (toBar fun a => algebraMap SZ Kz (substTQ Q (Y a))) := by
      intro s
      rw [QD2.lam_eq_sum (ED.lam s), map_sum, QD2.lamT]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, mul_comm]
      congr 1
      exact hι (Y a)
    rw [hl, map_mul, hr1, map_sum] at key
    simp only [hlam] at key
    rw [← key, polyBar]
    congr 1
    have hs : substTQ Q (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0),
        MvPolynomial.pderiv (some a) (S3.f 0) * Y a) =
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0),
          substTQ Q (MvPolynomial.pderiv (some a) (S3.f 0)) * substTQ Q (Y a) := by
      unfold substTQ; simp only [map_sum, map_mul]
    rw [hs, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Lvec]
    split_ifs
    · rw [map_mul]
    · rw [substTQ_zero, map_zero, zero_mul]
  | zero =>
    have : toBar (0 : Idx m₁ m₂ m₃ → Kz) = 0 := by funext a; simp [toBar]
    simp [this, QD2.lamT]
  | add x y _ _ hx hy =>
    have e : ∑ a, algebraMap SZ Kz (substTQ Q (Lvec (S3.f 0) a)) * (x + y) a =
        ∑ a, algebraMap SZ Kz (substTQ Q (Lvec (S3.f 0) a)) * x a +
          ∑ a, algebraMap SZ Kz (substTQ Q (Lvec (S3.f 0) a)) * y a := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, mul_add]
    rw [e, map_add, hx, hy, toBar_add]
    simp only [QD2.lamT_add, Finset.sum_add_distrib, mul_add]
  | smul c x _ hx =>
    have e : ∑ a, algebraMap SZ Kz (substTQ Q (Lvec (S3.f 0) a)) * (c • x) a =
        c * ∑ a, algebraMap SZ Kz (substTQ Q (Lvec (S3.f 0) a)) * x a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, map_mul, hx, toBar_smul]
    simp only [QD2.lamT_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

end Circle.QSect
