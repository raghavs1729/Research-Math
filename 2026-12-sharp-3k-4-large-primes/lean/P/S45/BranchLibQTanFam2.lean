import P.S45.BranchLibQBase
import P.S45.BranchLibQTanFam

/-!
# B3.9(b): the derivative of the family at `(t₀, q₀, 0)` is injective
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {H : FocalChart m₁ m₂ m₃}

theorem projPi_tg (hn : Nonempty3 m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) : projPi hn (tg H t v w) = w := by
  rw [tg, map_add, map_smul, projPi_of_mem hn hw, projPi_apply]
  have : (fun l => listSum l (eOf (fderiv ℂ (fun w' => H.p t w') v w) : Idx m₁ m₂ m₃ → ℂ)) =
      fderiv ℂ (fun w' => H.p t w') v w := funext fun l => listSum_eOf hn _ l
  rw [this, sub_self, smul_zero, add_zero]

set_option maxHeartbeats 1600000 in
theorem fam_fderiv_injective (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hH : IsFocalChart T Rsp H)
    (hsep : Sep H) {S : Fin 3 → ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ} (i : Fin 3) {t₀ : ℂ}
    {q₀ : NRi hn → ℂ} (hpt : H.Pt t₀ (gE hn ℂ *ᵥ q₀))
    (hS : ∀ a, DifferentiableAt ℂ (S a) (t₀, gE hn ℂ *ᵥ q₀))
    (hlift : ∀ a, H.nu t₀ (gE hn ℂ *ᵥ q₀) (S a (t₀, gE hn ℂ *ᵥ q₀)) = Pi.single a 1) :
    Function.Injective (fderiv ℂ (famφ T H hn S i) (t₀, q₀, 0)) := by
  classical
  set v₀ := gE hn ℂ *ᵥ q₀
  set z₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) := (t₀, v₀)
  set w₀ : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ) := (t₀, q₀, 0)
  have hbox : z₀ ∈ box H := pt_mem_box H hpt
  have hd := differentiableAt_famφ hHol hn hH i (w := w₀) hbox hS
  have hp := differentiableAt_p hH hbox
  obtain ⟨hij, hik, hjk⟩ := GoodPt.tri_ne (i := i) rfl rfl
  have hN : ∀ m, m ≠ i → nsec H S i m z₀ = S m z₀ := fun m hm => by
    simp only [nsec]
    rw [show H.nu z₀.1 z₀.2 (S i z₀) i = 1 by rw [hlift]; simp,
      show H.nu z₀.1 z₀.2 (S m z₀) i = 0 by rw [hlift]; exact Pi.single_eq_of_ne' hm _]
    simp
  have hline : ∀ d : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ),
      HasDerivAt (fun r : ℂ => famφ T H hn S i (w₀ + r • d)) (fderiv ℂ (famφ T H hn S i) w₀ d) 0 := by
    intro d
    have hl : HasDerivAt (fun r : ℂ => w₀ + r • d) d 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add w₀
      simpa using this
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  -- the `z`-coordinate
  have hzc : ∀ d : ℂ × (NRi hn → ℂ) × (Fin 2 → ℂ), fderiv ℂ (famφ T H hn S i) w₀ d none = d.1 * Complex.exp t₀ := by
    intro d
    have h1 := hasDerivAt_pi.1 (hline d) none
    have h2 : HasDerivAt (fun r : ℂ => famφ T H hn S i (w₀ + r • d) none) (d.1 * Complex.exp t₀) 0 := by
      have e : (fun r : ℂ => famφ T H hn S i (w₀ + r • d) none) = fun r : ℂ => Complex.exp (t₀ + r * d.1) := by
        funext r; simp [famφ, w₀]
      rw [e]
      have := (((hasDerivAt_id (0 : ℂ)).mul_const d.1).const_add t₀).cexp
      simpa [mul_comm] using this
    exact h1.unique h2
  -- the `x`-coordinates in directions `(0, α, γ)`
  have hxc : ∀ (α : NRi hn → ℂ) (γ : Fin 2 → ℂ) (a : Idx m₁ m₂ m₃),
      fderiv ℂ (famφ T H hn S i) w₀ ((0 : ℂ), α, γ) (some a) =
        shf T t₀ a * (tg H t₀ v₀ (gE hn ℂ *ᵥ α) + γ 0 • S (i + 1) z₀ + γ 1 • S (i + 2) z₀) a := by
    intro α γ a
    have h1 := hasDerivAt_pi.1 (hline ((0 : ℂ), α, γ)) (some a)
    have hpt' : ∀ r : ℂ, w₀ + r • ((0 : ℂ), α, γ) = (t₀, q₀ + r • α, r • γ) := fun r => by
      simp [w₀]
    have hv : ∀ r : ℂ, gE hn ℂ *ᵥ (q₀ + r • α) = v₀ + r • (gE hn ℂ *ᵥ α) := fun r => by
      rw [mulVec_add, mulVec_smul]
    set zl : ℂ → ℂ × (Idx m₁ m₂ m₃ → ℂ) := fun r => (t₀, v₀ + r • (gE hn ℂ *ᵥ α))
    have hzl : HasDerivAt zl ((0 : ℂ), gE hn ℂ *ᵥ α) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_line _ _)
    have hyl : HasDerivAt (fun r : ℂ => H.y t₀ (v₀ + r • (gE hn ℂ *ᵥ α))) (tg H t₀ v₀ (gE hn ℂ *ᵥ α)) 0 :=
      (hasFDerivAt_y hp).comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_line _ _) (by simp)
    have hnl : ∀ m, ∃ n', HasDerivAt (fun r : ℂ => nsec H S i m (zl r)) n' 0 := fun m => by
      have hdn : DifferentiableAt ℂ (nsec H S i m) z₀ := by
        have hnu : ∀ b, DifferentiableAt ℂ (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => H.nu z.1 z.2 (S b z) i) z₀ :=
          fun b => differentiableAt_nu hHol hH hbox (hS b) i
        exact ((hnu i).smul (hS m)).sub ((hnu m).smul (hS i))
      exact ⟨_, hdn.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hzl (by simp [zl, z₀])⟩
    obtain ⟨n1', hn1⟩ := hnl (i + 1)
    obtain ⟨n2', hn2⟩ := hnl (i + 2)
    have hc : ∀ r' : Fin 2, HasDerivAt (fun r : ℂ => (r • γ) r') (γ r') 0 := fun r' => by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (γ r')
    have hX := (hyl.add ((hc 0).smul hn1)).add ((hc 1).smul hn2)
    have hXa := ((hasDerivAt_pi.1 hX) a).const_mul (shf T t₀ a)
    have h2 : HasDerivAt (fun r : ℂ => famφ T H hn S i (w₀ + r • ((0 : ℂ), α, γ)) (some a))
        (shf T t₀ a * (tg H t₀ v₀ (gE hn ℂ *ᵥ α) + γ 0 • S (i + 1) z₀ + γ 1 • S (i + 2) z₀) a) 0 := by
      have e : (fun r : ℂ => famφ T H hn S i (w₀ + r • ((0 : ℂ), α, γ)) (some a)) =
          fun r => shf T t₀ a * (H.y t₀ (v₀ + r • (gE hn ℂ *ᵥ α)) + (r • γ) 0 • nsec H S i (i + 1) (zl r) +
            (r • γ) 1 • nsec H S i (i + 2) (zl r)) a := by
        funext r
        rw [hpt' r]
        simp only [famφ, Option.elim, famX, hv r]
        rfl
      rw [e]
      refine hXa.congr_deriv ?_
      simp only [zero_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zl, add_zero]
      rw [hN _ hij.symm, hN _ hik.symm]
      simp
    exact h1.unique h2
  -- injectivity
  rw [injective_iff_map_eq_zero]
  rintro ⟨s, α, γ⟩ h0
  have hs : s = 0 := by
    have := congrFun h0 none
    rw [hzc] at this
    exact (mul_eq_zero.1 this).resolve_right (Complex.exp_ne_zero _)
  subst hs
  have hY : tg H t₀ v₀ (gE hn ℂ *ᵥ α) + γ 0 • S (i + 1) z₀ + γ 1 • S (i + 2) z₀ = 0 := by
    funext a
    have := congrFun h0 (some a)
    rw [hxc] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  have hνY := congrArg (H.nu t₀ v₀) hY
  have hνtg : H.nu t₀ v₀ (tg H t₀ v₀ (gE hn ℂ *ᵥ α)) = 0 :=
    nu_tg hn hsep hp hpt.2.2.1 (gE_mulVec_mem hn α)
  have hνsum : H.nu t₀ v₀ (tg H t₀ v₀ (gE hn ℂ *ᵥ α) + γ 0 • S (i + 1) z₀ + γ 1 • S (i + 2) z₀) =
      γ 0 • Pi.single (i + 1) 1 + γ 1 • Pi.single (i + 2) 1 := by
    rw [← nuL_apply_Q, map_add, map_add, map_smul, map_smul, nuL_apply_Q, nuL_apply_Q, nuL_apply_Q, hνtg, hlift, hlift,
      zero_add]
  have hν0 : H.nu t₀ v₀ (0 : Idx m₁ m₂ m₃ → ℂ) = 0 := by rw [← nuL_apply_Q, map_zero]
  rw [hνsum, hν0] at hνY
  have hγ0 : γ 0 = 0 := by
    have := congrFun hνY (i + 1)
    simpa [Pi.single_apply, hjk, hjk.symm] using this
  have hγ1 : γ 1 = 0 := by
    have := congrFun hνY (i + 2)
    simpa [Pi.single_apply, hjk, hjk.symm] using this
  have hγ : γ = 0 := funext fun r => by fin_cases r <;> simp [hγ0, hγ1]
  rw [hγ0, hγ1, zero_smul, zero_smul, add_zero, add_zero] at hY
  have hα0 : gE hn ℂ *ᵥ α = 0 := by
    have := congrArg (projPi hn) hY
    rwa [projPi_tg hn t₀ v₀ (gE_mulVec_mem hn α), map_zero] at this
  have hα : α = 0 := funext fun b => by
    have := congrFun hα0 b.1
    rwa [gE_mulVec_nr] at this
  rw [hα, hγ]; rfl

end S3Q
