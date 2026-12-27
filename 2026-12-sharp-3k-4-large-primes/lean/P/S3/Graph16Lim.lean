import P.S3.Graph16Wit

/-!
# S3/Graph16Lim — limits at `s = 0` of regular elements

* `regRed_const_near`: `RegRed f c` (`c ∈ ℂ`) gives, for `vt` off a hypersurface, a value function of `f` near `baseQ vt`,
  continuous at `baseQ vt` with value `c`;
* `usum_near`: the sums `π_l Y'` of a section with `RegRed (π_l Y') r_l` have values near `baseQ vt` tending to
  `r_l(vt) = p_l(vt) + F_l(π v)`.
-/

open Matrix MvPolynomial Circle Filter Topology

noncomputable section

namespace S3.G16

open PV PI

variable {m₁ m₂ m₃ : ℕ}

theorem regRed_const_near {f : Kst m₁ m₂ m₃} {c : ℂ} (h : RegRed f (algebraMap ℂ (Kvt m₁ m₂ m₃) c)) :
    ∃ Dp : Rvt m₁ m₂ m₃, Dp ≠ 0 ∧ ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, eval vt Dp ≠ 0 →
      ∃ F : (SV m₁ m₂ m₃ → ℂ) → ℂ, ContinuousAt F (baseQ vt) ∧ F (baseQ vt) = c ∧
        ∀ᶠ q in 𝓝 (baseQ vt), SpecAt eSV q f (F q) := by
  obtain ⟨N, Dn, hD, hg, hnear⟩ := regRed_near h
  refine ⟨red0 Dn, hD, fun vt hvt => ?_⟩
  obtain ⟨hc, hv, hs⟩ := hnear vt hvt
  refine ⟨_, hc, ?_, hs⟩
  refine hv.trans ?_
  have hpoly : C c * red0 Dn = red0 N := by
    apply IsFractionRing.injective (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)
    rw [map_mul, ← hg, IsScalarTower.algebraMap_apply ℂ (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃), MvPolynomial.algebraMap_eq]
  rw [← hpoly, map_mul, eval_C, mul_div_assoc, div_self hvt, mul_one]

/-- the limit of the sums -/
theorem usum_near (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hD : ∀ l, denP Rsp l ≠ 0)
    {f : Kst m₁ m₂ m₃} {l : Fin 3} (h : RegRed f (rRespE T Rsp l)) :
    ∃ Dp : Rvt m₁ m₂ m₃, Dp ≠ 0 ∧ ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, eval vt Dp ≠ 0 → eval vt (D0 Rsp) ≠ 0 →
      ∃ F : (SV m₁ m₂ m₃ → ℂ) → ℂ, ContinuousAt F (baseQ vt) ∧
        F (baseQ vt) = pOf T vt l + Rsp.F l (wOf vt) ∧
        ∀ᶠ q in 𝓝 (baseQ vt), SpecAt eSV q f (F q) := by
  obtain ⟨N, Dn, hDn, hg, hnear⟩ := regRed_near h
  refine ⟨red0 Dn, hDn, fun vt hvt hD0 => ?_⟩
  obtain ⟨hc, hv, hs⟩ := hnear vt hvt
  refine ⟨_, hc, ?_, hs⟩
  refine hv.trans ?_
  have hpoly : red0 N * D0 Rsp = red0 Dn * rnumP T Rsp l := by
    apply IsFractionRing.injective (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)
    rw [map_mul, map_mul, ← algK, algK_rnumP T Rsp hD l, ← hg]; ring
  have hden : ∀ l, eval (wOf vt) (Rsp.den l) ≠ 0 := by
    intro l' h0
    apply hD0
    simp only [D0, map_prod, eval_denP]
    exact Finset.prod_eq_zero (Finset.mem_univ l') h0
  have h1 := congrArg (eval vt) hpoly
  rw [map_mul, map_mul, eval_rnum T Rsp vt hden l] at h1
  field_simp
  have : eval vt (red0 N) * eval vt (D0 Rsp) =
      eval vt (red0 Dn) * (pOf T vt l + Rsp.F l (wOf vt)) * eval vt (D0 Rsp) := by rw [h1]; ring
  exact mul_right_cancel₀ hD0 this

end S3.G16
