import P.QD.QSectChart
import P.QD.QSectDefs2

/-!
# QD/QSectFinal2 — the trace identity of `IsQuarterActive` on `𝒰` and the trace-zero part

`Lvec f a = ∂f/∂x_a` on list `0` (else `0`). `trace_Kz`: for `h ∈ 𝒰`, `Σ_a L_a h_a = f_0 · Σ_{s∈Δ} λ_s(h)` (the trace
identity of `IsQuarterActive`, extended from polynomial fields by clearing denominators). `traceZero_of`: `h ∈ 𝒰` with
`Σ_a L_a h_a = 0` lies in `traceZero ED Δ`.
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

namespace Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- the gradient of `f` along list `0` -/
def Lvec (f : SZ) : Idx m₁ m₂ m₃ → SZ := fun a =>
  if listOf a = (0 : Fin 3) then MvPolynomial.pderiv (some a) f else 0

theorem inactive_zero {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n)) {h : Idx m₁ m₂ m₃ → Kz}
    (hh : h ∈ quarterU ED Δ) : ∀ s ∉ Δ, ED.lam s (toBar h) = 0 := by
  intro s hs
  induction hh using Submodule.span_induction with
  | mem x hx => exact hx.2 s hs
  | zero =>
    have : toBar (0 : Idx m₁ m₂ m₃ → Kz) = 0 := by funext a; simp [toBar]
    rw [this, map_zero]
  | add x y _ _ hx hy => rw [toBar_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [toBar_smul, map_smul, hx, smul_zero]

theorem trace_Kz {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T} {Δ : Finset (Fin ED.n)}
    (hΔ : IsQuarterActive QM S3 ED Δ) {h : Idx m₁ m₂ m₃ → Kz} (hh : h ∈ quarterU ED Δ) :
    algebraMap Kz (Kbar m₁ m₂ m₃) (∑ a, algebraMap SZ Kz (Lvec (S3.f 0) a) * h a) =
      polyBar (S3.f 0) * ∑ s ∈ Δ, ED.lam s (toBar h) := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors SZ) (fun a : Idx m₁ m₂ m₃ => h a)
  choose Y hY using hb
  have hb0 : algebraMap SZ Kz (b : SZ) ≠ 0 := by
    have := nonZeroDivisors.ne_zero b.2
    exact fun h0 => this ((IsFractionRing.injective SZ Kz) (h0.trans (map_zero _).symm))
  have hYa : ∀ a, algebraMap SZ Kz (Y a) = algebraMap SZ Kz (b : SZ) * h a := by
    intro a; rw [hY a]; simp [Algebra.smul_def]
  have hYU : (fun a => algebraMap SZ Kz (Y a)) = algebraMap SZ Kz (b : SZ) • h := by
    funext a; rw [hYa a]; rfl
  have hmem : (fun a => algebraMap SZ Kz (Y a)) ∈ quarterU ED Δ := by
    rw [hYU]; exact Submodule.smul_mem _ _ hh
  have key := hΔ.2.2.2.2 Y (QC2.quarterU_le ED Δ hmem) hmem 0
  have e1 : algebraMap SZ Kz (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0),
      MvPolynomial.pderiv (some a) (S3.f 0) * Y a) =
      algebraMap SZ Kz (b : SZ) * ∑ a, algebraMap SZ Kz (Lvec (S3.f 0) a) * h a := by
    rw [map_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Lvec]
    split_ifs
    · rw [map_mul, hYa a]; ring
    · simp
  rw [e1, hYU, toBar_smul] at key
  simp only [map_smul, smul_eq_mul, map_mul] at key
  have hbar0 : algebraMap Kz (Kbar m₁ m₂ m₃) (algebraMap SZ Kz (b : SZ)) ≠ 0 :=
    fun h0 => hb0 ((algebraMap Kz (Kbar m₁ m₂ m₃)).injective (h0.trans (map_zero _).symm))
  apply mul_left_cancel₀ hbar0
  rw [key, polyBar, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem traceZero_of {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T} {Δ : Finset (Fin ED.n)}
    (hΔ : IsQuarterActive QM S3 ED Δ) {h : Idx m₁ m₂ m₃ → Kz} (hh : h ∈ quarterU ED Δ)
    (hL : ∑ a, algebraMap SZ Kz (Lvec (S3.f 0) a) * h a = 0) : h ∈ traceZero ED Δ := by
  classical
  refine ⟨QC2.quarterU_le ED Δ hh, inactive_zero ED Δ hh, ?_⟩
  have h1 := trace_Kz hΔ hh
  rw [hL, map_zero] at h1
  have hf : polyBar (S3.f 0) ≠ 0 := by
    intro h0
    have h2 := (algebraMap Kz (Kbar m₁ m₂ m₃)).injective (h0.trans (map_zero _).symm)
    exact (S3.hf 0).2.1.ne_zero ((IsFractionRing.injective SZ Kz) (h2.trans (map_zero _).symm))
  have h2 : ∑ s ∈ Δ, ED.lam s (toBar h) = 0 := by
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact absurd h3 hf
    · exact h3
  rw [trBar, ← Finset.sum_subset (Finset.subset_univ Δ) (fun s _ hs => by
    rw [inactive_zero ED Δ hh s hs, mul_zero])]
  have : ∀ s ∈ Δ, ((2 * ED.d s : ℕ) : Kbar m₁ m₂ m₃) * ED.lam s (toBar h) = 2 * ED.lam s (toBar h) := by
    intro s hs; rw [hΔ.2.1 s hs]; norm_num
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h2, mul_zero]

end Circle.QSect
