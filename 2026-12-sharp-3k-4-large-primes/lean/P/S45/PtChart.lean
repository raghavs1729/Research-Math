import P.S45.PtBlock
import P.S45.Chart4Bridge
import P.S45.FocalChart

/-!
# S45/PtChart — the normal form (N) at a point `x = e^{tb}(y + w)` of the chart

`scl T t` is the rescaling `a ↦ e^{t b} a` of the arc coordinates (`FocalChart.graphPoints`), and
`tau3_scl`: `τ(t)(a, b, c) = τ_{e^t}(e^{tb}a, e^{tb}b, e^{tb}c)`.

`ptNormal_chart` (**PtNormal at a chart point**): at a chart point with `PtFacts`, for any `w` with
`ν_i(w) ≠ 0` for all `i` and `c_i = ν_i(e^{-tb} 1_{e_i}) ≠ 0`, the pointwise normal form
`PtNormal T e (e^t) (e^{tb}(y + w)) (e^{tb} K) ρ' ν'` holds with `ν'_i = ν_i ∘ e^{-tb} / c_i` and
`ρ' = ρ c₀ c₁ c₂`.
-/

open Matrix

noncomputable section

namespace Circle

namespace S45


variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (t : ℂ)

/-- the rescaling `a ↦ e^{t b} a` -/
def scl : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) where
  toFun a i := Complex.exp (t * (T.startOf i : ℂ)) * a i
  map_add' a b := by funext i; simp [mul_add]
  map_smul' c a := by funext i; simp; ring

theorem scl_apply (a : Idx m₁ m₂ m₃ → ℂ) (i : Idx m₁ m₂ m₃) :
    scl T t a i = Complex.exp (t * (T.startOf i : ℂ)) * a i := rfl

theorem scl_neg_scl (a : Idx m₁ m₂ m₃ → ℂ) : scl T (-t) (scl T t a) = a := by
  funext i
  rw [scl_apply, scl_apply, ← mul_assoc, ← Complex.exp_add]
  simp

theorem scl_scl_neg (a : Idx m₁ m₂ m₃ → ℂ) : scl T t (scl T (-t) a) = a := by
  have := scl_neg_scl T (-t) a
  rwa [neg_neg] at this

/-- entries: `τ(t)_{ijk} = e^{t b_i} e^{t b_j} e^{t b_k} (τ_{e^t})_{ijk}` -/
theorem tauExp_entry (i j k : Idx m₁ m₂ m₃) :
    T.tauExp t i j k = Complex.exp (t * (T.startOf i : ℂ)) * Complex.exp (t * (T.startOf j : ℂ)) *
      Complex.exp (t * (T.startOf k : ℂ)) * T.tauZ (Complex.exp t) i j k := by
  have key : ∀ (a : Fin m₁) (b : Fin m₂) (c : Fin m₃),
      Complex.exp (t * ((T.A.b a + T.B.b b + T.C.b c - T.K a b c : ℝ) : ℂ)) =
        Complex.exp (t * (T.A.b a : ℂ)) * Complex.exp (t * (T.B.b b : ℂ)) * Complex.exp (t * (T.C.b c : ℂ)) *
          Complex.exp t ^ (-(T.K a b c)) := by
    intro a b c
    rw [← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rcases i with a | b | c <;> rcases j with a' | b' | c' <;> rcases k with a'' | b'' | c'' <;>
    simp only [Trio.tauExp, Trio.tauZ, altExtend, Trio.startOf, mul_zero, key, mul_neg] <;> ring

/-- `τ(t)(a, b, c) = τ_{e^t}(e^{tb}a, e^{tb}b, e^{tb}c)` -/
theorem tau3_scl (a b c : Idx m₁ m₂ m₃ → ℂ) :
    tau3 T t a b c = tauPt T (Complex.exp t) (scl T t a) (scl T t b) (scl T t c) := by
  rw [tau3, tauPt]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [tauExp_entry, scl_apply, scl_apply, scl_apply]; ring

variable {T t} {G : FocalChart m₁ m₂ m₃} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}

/-- the unit vector of the index `a` -/
def uvec (a : Idx m₁ m₂ m₃) : Idx m₁ m₂ m₃ → ℂ := fun j => if a = j then 1 else 0

theorem uvec_mem (a : Idx m₁ m₂ m₃) : scl T (-t) (uvec a) ∈ (onList (listOf a) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  intro j hj
  rw [scl_apply, uvec, if_neg (fun h => hj (by rw [h])), mul_zero]

/-- the normalizing constants `c_i = ν_i(e^{-tb} 1_{e_i})` -/
def cnorm (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)
    (e : Fin 3 → Idx m₁ m₂ m₃) (i : Fin 3) : ℂ := G.nu t v (scl T (-t) (uvec (e i))) i

/-- the normalized conormals `ν'_i = ν_i ∘ e^{-tb} / c_i` at the rescaled point -/
def nuPt (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ)
    (e : Fin 3 → Idx m₁ m₂ m₃) (i : Fin 3) (a : Idx m₁ m₂ m₃) : ℂ :=
  G.nu t v (scl T (-t) (uvec a)) i / cnorm G T t v e i

/-- `ν'(h) = ν(e^{-tb} h) / c` -/
theorem nvecC_nuPt (e : Fin 3 → Idx m₁ m₂ m₃) (h : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) :
    nvecC (nuPt G T t v e) h i = G.nu t v (scl T (-t) h) i / cnorm G T t v e i := by
  have := LinearMap.pi_apply_eq_sum_univ ((S3.nuL G t v).comp (scl T (-t))) h
  rw [LinearMap.comp_apply, S3.nuL_apply] at this
  rw [this, nvecC, Finset.sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, S3.nuL_apply, nuPt]; unfold uvec; ring

/-- **PtNormal at a chart point** `x = e^{tb}(y + w)` -/
theorem ptNormal_chart (F : PtFacts G T t v ρ) (e : Fin 3 → Idx m₁ m₂ m₃)
    {w : Idx m₁ m₂ m₃ → ℂ} (hνw : ∀ i, G.nu t v w i ≠ 0)
    (hc : ∀ i, cnorm G T t v e i ≠ 0) :
    PtNormal T e (Complex.exp t) (scl T t (G.y t v + w))
      ((LinearMap.ker (T.Lt t (G.y t v)).mulVecLin).map (scl T t))
      (ρ * (cnorm G T t v e 0 * cnorm G T t v e 1 * cnorm G T t v e 2)) (nuPt G T t v e) := by
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  refine ⟨mul_ne_zero F.hρ (mul_ne_zero (mul_ne_zero hc0 hc1) hc2), ?_, ?_, ?_, ?_, ?_⟩
  · intro i a hai
    rw [nuPt, nu_of_mem G t v hai (uvec_mem a), zero_div]
  · intro i
    rw [nuPt]; exact div_self (hc i)
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ q
    have hk' : k ∈ G.Kker T t v := hk
    have hl' : l ∈ G.Kker T t v := hl
    have h1 := tau3_scl T t k l (scl T (-t) q)
    rw [scl_scl_neg, S3.tau3_eq_tri, F.tri_KK hk' hl'] at h1
    rw [← h1, trip_eq]
    simp only [trip, nvecC_nuPt, scl_neg_scl, S3.det3]
    field_simp
  · intro j
    obtain ⟨k, hk, hνk⟩ := F.onto (Pi.single j (cnorm G T t v e j))
    refine ⟨scl T t k, ⟨k, hk, rfl⟩, ?_⟩
    funext i
    rw [nvecC_nuPt, scl_neg_scl, hνk]
    by_cases hij : i = j
    · subst hij; rw [Pi.single_eq_same, Pi.single_eq_same]; exact div_self (hc i)
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij, zero_div]
  · intro i
    rw [nvecC_nuPt, scl_neg_scl]
    have : G.nu t v (G.y t v + w) = G.nu t v w := by
      rw [← S3.nuL_apply, map_add, S3.nuL_apply, S3.nuL_apply, F.nu_y, zero_add]
    rw [this]
    exact div_ne_zero (hνw i) (hc i)

end S45

end Circle
