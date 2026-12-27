import P.S45.SepCover

/-!
# S45/SepA — the identity of `prop:w2-sep` (a) from B4.6 and "`F_i(w,·)` vanishes on `L_i ∩ ker n_i`"

Source: w2-a7.tex l.767–770 (proof of `prop:w2-sep` (a)): "the graph points `y_i` with `n` fixed lie in
`L_i ∩ ker n_i`, of dimension `m_i − 1 − r_i`, which is also the dimension of that family; so `F_i(w,·)` vanishes on
`L_i ∩ ker n_i` (`lem:w2-dual`). For `g ∈ G`, `x_i − g_i/γ_i ∈ L_i ∩ ker n_i` (as `α_i = n_i/n_i(x_i)`), whence the
identity."

* `sepA_of`: the identity `F_i(w, x_i − g_i/γ_i) = 0` (field `sepA` of `SepSource`, `SepCoverIn`) from B4.6
  (`dualPotential_of`: `P_i G ⊆ L_i`, `L_i` a linear space; it needs `Submersive AF`, the chart's submersion) and the
  vanishing of `F_i(w,·)` on `L_i ∩ ker n_i` (`L_i = potKer AF i`).
* `SepCoverPre`: `SepCoverIn` with `sepA` replaced by `hsub`, `hvan`; `cover_field_pre`: the field `cover`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s : Fin ED.n}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the point `(w, y_i, x_{≠ i})` -/
def ptY (w : 𝕂) (i : Fin 3) (y : Idx m₁ m₂ m₃ → 𝕂) : ZX m₁ m₂ m₃ → 𝕂 :=
  fun o => Option.elim o w fun a => if listOf a = i then y a else polyBar (X (some a))

/-- **(a): `F_i(w, x_i − g_i/γ_i) = 0`** from B4.6 and the vanishing of `F_i(w,·)` on `L_i ∩ ker n_i` -/
theorem sepA_of (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s) (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0)
    (hlog : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hsub : Submersive AF) (w : 𝕂) (F : Fin 3 → Pwx m₁ m₂ m₃)
    (hvan : ∀ i, ∀ y ∈ potKer AF i, ∑ a, AF.nv i a * y a = 0 → aeval (ptY w i y) (F i) = 0) :
    ∀ i, ∀ g ∈ Gsp ED Δ, ∑ a, alphaLog 𝕂 T AF.nv i a * g a ≠ 0 →
      aeval (subPt w i g (∑ a, alphaLog 𝕂 T AF.nv i a * g a)) (F i) = 0 := by
  classical
  intro i g hg hγ
  obtain ⟨hG, -, hL⟩ := dualPotential_of hDx AF hS hlog hsub
  obtain ⟨L, hLc, -⟩ := hL i
  set γ := ∑ a, alphaLog 𝕂 T AF.nv i a * g a
  set N := ∑ a, AF.nv i a * xBar a
  have hN : N ≠ 0 := by
    intro h0
    apply hS
    simp only [Sval]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [sum_filter_nv]; exact h0
  -- `α_i(p) = n_i(p)/N`
  have hal : ∀ p : Idx m₁ m₂ m₃ → 𝕂, ∑ a, alphaLog 𝕂 T AF.nv i a * p a = (∑ a, AF.nv i a * p a) / N := by
    intro p
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [alphaLog, sum_filter_nv, div_mul_eq_mul_div]
  have hnvp : ∀ p : Idx m₁ m₂ m₃ → 𝕂, ∑ a, AF.nv i a * listPart i p a = ∑ a, AF.nv i a * p a := by
    intro p
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : listOf a = i
    · simp [listPart, h]
    · simp [listPart, h, nv_off AF i a h]
  set xi : Idx m₁ m₂ m₃ → 𝕂 := listPart i (fun a => xBar a)
  have h1 : ∑ a, alphaLog 𝕂 T AF.nv i a * xi a = 1 := by
    rw [hal, hnvp, div_self hN]
  have hx : xi ∈ potKer AF i := by
    show xi = listPart i xi ∧ ∀ b, ∑ a, Dx b (AF.nv i a) *
      (xi - (∑ a, alphaLog 𝕂 T AF.nv i a * xi a) • xi) a = 0
    refine ⟨?_, fun b => ?_⟩
    · funext a; simp only [xi, listPart]; split_ifs <;> rfl
    · rw [h1, one_smul, sub_self]; simp
  have hgL : listPart i g ∈ L := by rw [← SetLike.mem_coe, hLc]; exact hG g hg i
  have hxL : xi ∈ L := by rw [← SetLike.mem_coe, hLc]; exact hx
  set y : Idx m₁ m₂ m₃ → 𝕂 := xi - γ⁻¹ • listPart i g
  have hyL : y ∈ potKer AF i := by rw [← hLc]; exact L.sub_mem hxL (L.smul_mem _ hgL)
  have hng : ∑ a, AF.nv i a * g a ≠ 0 := fun h => hγ (by rw [show γ = _ from hal g, h, zero_div])
  have hyn : ∑ a, AF.nv i a * y a = 0 := by
    have e : ∑ a, AF.nv i a * y a = ∑ a, AF.nv i a * xi a - γ⁻¹ * ∑ a, AF.nv i a * listPart i g a := by
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
    rw [e, hnvp, hnvp, show γ = (∑ a, AF.nv i a * g a) / N from hal g]
    field_simp
    ring
  have key := hvan i y hyL hyn
  have e : subPt w i g γ = ptY w i y := by
    funext o
    rcases o with _ | a
    · rfl
    · simp only [subPt, ptY, Option.elim, y, xi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, listPart]
      split_ifs with h
      · rw [div_eq_inv_mul]; rfl
      · rfl
  rw [e]; exact key

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)}

/-- `SepCoverIn` with the identity (a) replaced by the chart's submersion and the vanishing of `F_i(w,·)` on
`L_i ∩ ker n_i` -/
structure SepCoverPre (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) where
  s₀ : Fin ED.n
  hs₀ : s₀ ∈ Δ
  AF : ActiveForm ED Δ Dx s₀
  hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0
  hi : ∀ i a, listOf a = i →
    alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv)
  hii : ∀ i v, ∀ g ∈ Gsp ED Δ,
    ∑ a, dDir Dx v (alphaLog 𝕂 MM.T AF.nv i a) * g a +
      (∑ a, alphaLog 𝕂 MM.T AF.nv i a * v a) * (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) = 0
  hiii : ∀ i, ∀ g ∈ kerF 𝕂 MM.T, ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a = ED.lam s₀ g
  hU : ConormalUnique ED s₀
  /-- the conormal map is a submersion (B4.3 chart input) -/
  hsub : Submersive AF
  d : ℕ
  hd : 0 < d
  w : 𝕂
  hw : w ^ d = polyBar (X none)
  hcard : Δ.card = d
  hstab : ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀
  F : Fin 3 → Pwx m₁ m₂ m₃
  /-- `F_i(w,·)` vanishes on `L_i ∩ ker n_i` -/
  hvan : ∀ i, ∀ y ∈ potKer AF i, ∑ a, AF.nv i a * y a = 0 → aeval (ptY w i y) (F i) = 0

/-- `SepCoverIn` from `SepCoverPre` -/
def SepCoverPre.toIn (hDx : PdExt Dx) (pre : SepCoverPre MM S3 ED Δ Dx) : SepCoverIn MM S3 ED Δ Dx :=
  ⟨pre.s₀, pre.hs₀, pre.AF, pre.hS, pre.hi, pre.hii, pre.hiii, pre.hU, pre.d, pre.hd, pre.w, pre.hw,
    pre.hcard, pre.hstab, pre.F, sepA_of hDx pre.AF pre.hS pre.hi pre.hsub pre.w pre.F pre.hvan⟩

/-- **the field `cover`** from `NormGridHyp`, the two graph inputs, `PolarE`, and at every active orbit
`SepCoverPre` and `SepExtraIn` -/
theorem cover_field_pre (hG : NormGridHyp)
    (hA : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → TangentGraphInput MM S3 ED Δ)
    (hL : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → ActiveGraphInput MM S3 ED Δ)
    (hP : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ → PolarE MM S3 ED Δ)
    (hC : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActive MM S3 ED Δ →
      ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
        (pre : SepCoverPre MM S3 ED Δ Dx), Nonempty (SepExtraIn (pre.toIn hDx))) :
    CoverFieldStmt :=
  cover_field_grid hG hA hL hP fun MM S3 ED Δ hΔ => by
    obtain ⟨Dx, hDx, pre, ⟨ex⟩⟩ := hC MM S3 ED Δ hΔ
    exact cover_hyp_of_cover hΔ hDx (pre.toIn hDx) ex

end Sep

end S45

end Circle
