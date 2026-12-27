import P.S45.ChartOneAll
import P.S45.GraphChartLin

/-!
# S45/GraphChartPt — the graph point at one point of a chart curve (block A2b, B2 + B3 + pointwise half of B5)

`y1_point`: let `φ` be a branch homomorphism of `specAlg f` at the point `(e^t, e^{tb}(y(t, v) + k))` of the chart,
`k ∈ K = ker L_t(y(t, v))`, with the facts `PtFacts` of B3.5 at `(t, v)`, such that the values of the family
`b ⊆ K_{s₀}` span a space containing `e^{tb} K` (the conclusion of `ChartCurveBranchG`). Then for every `j` with
`ν_i(b_j)` invertible in `specAlg f` the value of the vector

  `x − (ν_i(x) / ν_i(b_j)) b_j`      (`ν = N.ν` a `DistNormal`)

is `e^{tb}(y(t, v) + k'')` with `k'' ∈ K` and `ν_i(k'') = 0` (chart `ν`).

Steps: (B2) the span of the values of `b` is **equal** to `e^{tb} K`: it has the normal form `pt_normal_of_hom`, it
contains `e^{tb} y` (`y ∈ K` as `τ` is alternating), and `h ↦ τ(h, e^{tb}y, ·)` vanishes only on `e^{tb} K`
(`le_of_normal`); no rank statement is used. (B3) the specialized `ν` and the chart `ν` are proportional
componentwise (`nu_prop_c1`), so `ν_i(k'') = 0`. Source: w2-a6.tex l.990–1003.
-/

open MvPolynomial Matrix

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃

theorem shiftV_neg (T : Trio m₁ m₂ m₃) (t : ℂ) (h : Idx m₁ m₂ m₃ → ℂ) : shiftV T t (shiftV T (-t) h) = h := by
  funext a
  simp only [shiftV]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

/-- `K = ker L_t(y)` from the vanishing of `τ(e^{tb}h, e^{tb}y, ·)` -/
theorem mem_Kker_of_tauPt {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v h : Idx m₁ m₂ m₃ → ℂ}
    (hq : ∀ q, tauPt T (Complex.exp t) (shiftV T t h) (shiftV T t (G.y t v)) q = 0) : h ∈ G.Kker T t v := by
  show T.Lt t (G.y t v) *ᵥ h = 0
  have h1 : ∀ q, q ⬝ᵥ (T.Lt t (G.y t v) *ᵥ h) = 0 := by
    intro q
    have := hq (shiftV T t q)
    rw [← tri_shift, (alt3_tauExp T t).cyc' (G.y t v) q h, tri_apply] at this
    exact this
  funext a
  have := h1 (Pi.single a 1)
  rwa [single_dotProduct, one_mul] at this

section Pt

variable {G : FocalChart m₁ m₂ m₃} {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ}
  {f : Fin k → Kbar m₁ m₂ m₃} (φ : specAlg f →ₐ[ℂ] ℂ) {t : ℂ} {v kv : Idx m₁ m₂ m₃ → ℂ}
  (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = Option.elim o (Complex.exp t) (shiftV T t (G.y t v + kv)))
  (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)

include hφ hρ in
/-- **the graph point at one point of a chart curve** -/
theorem y1_point (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂)
    (hb : ∀ j a, b j a ∈ specAlg f) (hbK : ∀ j, b j ∈ jointSpace 𝕂 T (ED.lam s₀))
    {ρc : ℂ} (hF : PtFacts G T t v ρc) (hkv : kv ∈ G.Kker T t v)
    (hspan : ∀ h ∈ G.Kker T t v, shiftV T t h ∈ Submodule.span ℂ (Set.range fun j => pvV φ (b j) (hb j)))
    (i : Fin 3) {g : Idx m₁ m₂ m₃ → 𝕂} (hg : ∀ a, g a ∈ specAlg f)
    (hgB : pvV φ g hg ∈ Submodule.span ℂ (Set.range fun j => pvV φ (b j) (hb j)))
    (hγ : nvec N.ν g i ≠ 0) (hγi : (nvec N.ν g i)⁻¹ ∈ specAlg f) :
    ∃ k'' ∈ G.Kker T t v, G.nu t v k'' i = 0 ∧ ∀ a,
      pv φ (xF 𝕂 T a - nvec N.ν (xF 𝕂 T) i * (nvec N.ν g i)⁻¹ * g a)
          (sub_mem (xF_mem (T := T) a)
            (mul_mem (mul_mem (nvec_mem hν (fun a => xF_mem (T := T) a) i) hγi) (hg a))) =
        shiftV T t (G.y t v + k'') a := by
  classical
  set σ := shiftL T t
  set Kc : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.ker (T.Lt t (G.y t v)).mulVecLin
  have hKc : ∀ h, h ∈ Kc ↔ h ∈ G.Kker T t v := fun h => Iff.rfl
  set μ' := nvecCL (nuV N φ hν)
  set μ := μ' ∘ₗ σ
  set νc := nuL G t v
  set Bsp := Submodule.span ℂ (Set.range fun j => pvV φ (b j) (hb j))
  have hyK : G.y t v ∈ Kc := (hKc _).2 hF.yH.1
  have hy0 : G.nu t v (G.y t v) = 0 := hF.yH.2
  -- the normal form on the span
  have hpn : ∀ h ∈ Bsp, ∀ l ∈ Bsp, ∀ q,
      tauPt T (Complex.exp t) h l q = pv φ N.ρ hρ * trip (μ' h) (μ' l) (μ' q) :=
    fun h hh l hl q => pt_normal_of_hom N φ hφ hρ hν hzi b hb hbK hh hl q
  have hσB : ∀ h ∈ Kc, σ h ∈ Bsp := fun h hh => hspan h ((hKc h).1 hh)
  have hμ : ∀ i q, (∀ a, listOf a = i → q a = 0) → μ q i = 0 := by
    intro i q hq
    show nvecC (nuV N φ hν) (σ q) i = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : listOf a = i
    · have : σ q a = 0 := by simp [σ, shiftL_apply, shiftV, hq a ha]
      rw [this, mul_zero]
    · have : nuV N φ hν i a = 0 := by
        show pv φ (N.ν i a) (hν i a) = 0
        rw [pv_congr φ (N.list i a ha) _ (zero_mem _), pv_zero]
      rw [this, zero_mul]
  have hid : ∀ h ∈ Kc, ∀ l ∈ Kc, ∀ q,
      pv φ N.ρ hρ * trip (μ h) (μ l) (μ q) = ρc * trip (νc h) (νc l) (νc q) := by
    intro h hh l hl q
    exact (hpn _ (hσB h hh) _ (hσB l hl) (σ q)).symm.trans
      (tau_chart hF.det ((hKc h).1 hh) ((hKc l).1 hl) q)
  obtain ⟨d, hd, hprop⟩ := nu_prop_c1 listOf μ νc Kc hF.hρ hμ (fun i q hq => nu_support i q hq)
    (fun j => by
      obtain ⟨h, hh, hνh⟩ := hF.onto (Pi.single j 1)
      exact ⟨h, (hKc h).2 hh, hνh⟩) hid
  -- (B2) the span is `e^{tb} K`
  have hBK : Bsp ≤ Kc.map σ := by
    refine le_of_normal Bsp (Kc.map σ) μ' (tauPt T (Complex.exp t)) (pv φ N.ρ hρ) hpn ?_ ?_
      (hσB _ hyK) ?_
    · rintro _ ⟨h, hh, rfl⟩; exact hσB h hh
    · intro c
      obtain ⟨h, hh, hνh⟩ := hF.onto (fun i => d i * c i / ρc)
      refine ⟨σ h, ⟨h, (hKc h).2 hh, rfl⟩, ?_⟩
      funext i
      have h1 := hprop h i
      have h2 : νc h i = d i * c i / ρc := congrFun hνh i
      rw [h2] at h1
      have h3 : d i * c i = d i * μ h i := by rw [← h1]; field_simp [hF.hρ]
      exact (mul_left_cancel₀ (hd i) h3).symm
    · intro h hq
      refine ⟨shiftV T (-t) h, (hKc _).2 (mem_Kker_of_tauPt ?_), shiftV_neg T t h⟩
      intro q
      rw [shiftV_neg]
      exact hq q
  -- the value of `b j`
  set gv := pvV φ g hg
  obtain ⟨kg, hkg, hkgv⟩ : ∃ kg ∈ Kc, σ kg = gv := hBK hgB
  set px : Idx m₁ m₂ m₃ → ℂ := shiftV T t (G.y t v + kv)
  have hpx : pvV φ (xF 𝕂 T) (fun a => xF_mem (T := T) a) = px := pvV_xF φ hφ
  have hgne : μ' gv i ≠ 0 := by
    have := pv_ne_zero_of_inv φ _ (nvec_mem hν hg i) hγ hγi
    rwa [pv_nvec φ hν hg i] at this
  set c := μ' px i * (μ' gv i)⁻¹
  refine ⟨kv - c • kg, (hKc _).1 (Kc.sub_mem ((hKc _).2 hkv) (Kc.smul_mem c hkg)), ?_, fun a => ?_⟩
  · -- `ν_i(k'') = 0`
    have h1 := hprop (kv - c • kg) i
    have hμy : μ (G.y t v) i = 0 := by
      have := hprop (G.y t v) i
      rw [show νc (G.y t v) i = 0 from congrFun hy0 i, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hd i)
    have hμkv : μ kv i = μ' px i := by
      have : μ (G.y t v + kv) i = μ' px i := rfl
      rw [map_add, Pi.add_apply, hμy, zero_add] at this
      exact this
    have hμkg : μ kg i = μ' gv i := by show μ' (σ kg) i = _; rw [hkgv]
    have h2 : μ (kv - c • kg) i = 0 := by
      rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hμkv, hμkg]
      simp only [c]
      field_simp
      ring
    rw [h2, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left hF.hρ
  · -- the value
    rw [pv_sub φ _ _ (xF_mem (T := T) a)
      (mul_mem (mul_mem (nvec_mem hν (fun a => xF_mem (T := T) a) i) hγi) (hg a)),
      pv_mul φ _ _ (mul_mem (nvec_mem hν (fun a => xF_mem (T := T) a) i) hγi) (hg a),
      pv_mul φ _ _ (nvec_mem hν (fun a => xF_mem (T := T) a) i) hγi,
      pv_inv φ _ (nvec_mem hν hg i) hγ hγi, pv_nvec φ hν hg i,
      pv_nvec φ hν (fun a => xF_mem (T := T) a) i, hpx]
    have e1 : pv φ (xF 𝕂 T a) (xF_mem (T := T) a) = px a := congrFun hpx a
    have e2 : pv φ (g a) (hg a) = σ kg a := by rw [hkgv]; rfl
    rw [e1, e2]
    have e3 : shiftV T t (G.y t v + (kv - c • kg)) = px - c • σ kg := by
      show σ (G.y t v + (kv - c • kg)) = σ (G.y t v + kv) - c • σ kg
      rw [← map_smul, ← map_sub]; congr 1; abel
    rw [e3]
    rfl

end Pt

end S45

end Circle
