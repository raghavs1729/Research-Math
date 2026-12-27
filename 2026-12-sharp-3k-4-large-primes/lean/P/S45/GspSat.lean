import P.S45.FieldGen
import P.S45.Saturated
import P.S45.SatBasis
import P.S45.RamEigen

/-!
# S45/GspSat — `G` has a saturated rational basis; B4.9 (ii) in form (fixed branch)

`Gsp ED Δ` is stable under `Gal(K̄/ℂ(z,x))` when `Δ` is closed under conjugation (`act_Gsp`),
and `Δ` is so closed for the positive active orbit (`galClosed_of_positive`). With
`IF.exists_sat_basis` (fixed field of all automorphisms of `K̄` is `ℂ(z,x)`, infinite Galois theory):

* `gsp_sat_basis` — for every valuation `v` on `K̄`, `G` is spanned by vectors over `ℂ(z,x)` with
  `v`-regular entries and a maximal minor of value `1`.
* `inertia_fixed_tangency'` — `poleOrder` (ii) (`v(d_iD(g)) ≤ expNeg 1` for regular
  `g ∈ G`) in the branch "inertia fixes `ℓ`", with `IsPositiveActive` in place of the basis hypotheses of
  `inertia_fixed_tangency`.
* `kills_le_expNeg_of_lt` — the same upgrade for any input of the form "`v(d_iD(g)) < 1` for regular
  `g ∈ G`" (e.g. the conclusion of B4.5 (ii), `IF.moved_tangency_lt`, or the hypothesis `htan` of
  `tangentDivisor`).
* `padicExt_agree`, `kills_transfer` — all extensions of the `D`-adic order agree on `ℂ(z,x)`, so the
  tangency proved for one extension holds in form for all.
* `norm_mem_kzx`, `mixed_mem_kzx` — `N(Y) ∈ ℂ(z,x)`; `M ∈ ℂ(z,x)` given canonicity of `S`.
* `ramification_ii_of`, `ramification_iii_of` — B4.5 in language, branch "inertia moves
  `ℓ`" (section `Ram`, with a finding on (iii)).

(Keep this file a leaf: a module importing it makes `lake` exceed the memory limit while assembling the
build, although the file itself builds.)
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- the elements of `K̄` fixed by every automorphism over `ℂ(z,x)` lie in `ℂ(z,x)` -/
theorem fixed_mem_bot (y : 𝕂) (hy : ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, σ y = y) :
    ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = y := by
  have h : y ∈ (⊥ : IntermediateField (Kzx m₁ m₂ m₃) 𝕂) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun σ _ => hy σ
  exact IntermediateField.mem_bot.1 h

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}

/-- **`G` has a saturated rational basis** for every valuation on `K̄` -/
theorem gsp_sat_basis (hcl : GalClosed ED Δ) (v : Valuation (Kbar m₁ m₂ m₃) Γq) :
    ∃ (m : ℕ) (hs : Fin m → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (J : Fin m → Idx m₁ m₂ m₃),
      Gsp ED Δ = Submodule.span 𝕂 (Set.range fun k => toBar (hs k)) ∧
      (∀ k a, v (toBar (hs k) a) ≤ 1) ∧
      v (Matrix.of fun j k => toBar (hs k) (J j)).det = 1 :=
  IF.exists_sat_basis v fixed_mem_bot (Gsp ED Δ) fun σ g hg => act_Gsp hcl σ hg

variable {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {v : Valuation (Kbar m₁ m₂ m₃) Γq}

/-- **from the source's "kills the reduced `G`" (`v < 1`) to `≤ expNeg 1`** -/
theorem kills_le_expNeg_of_lt (hcl : GalClosed ED Δ) (hD : Irreducible D) (hv : IsPadicExt D v)
    (i : Fin 3) (hlt : ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) < 1) :
    ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1 := by
  obtain ⟨m, hs, J, hG, hreg, hdet⟩ := gsp_sat_basis hcl v
  intro g hg hgr
  rw [hG] at hg
  refine kills_le_expNeg hD hv i hs J hreg hdet (fun k => hlt _ ?_ (hreg k)) g hg hgr
  rw [hG]; exact Submodule.subset_span ⟨k, rfl⟩

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s : Fin ED.n}

/-- **B4.9 (ii) in form, branch "inertia fixes `ℓ`"**, for the positive active orbit -/
theorem inertia_fixed_tangency' {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (hΔ : IsPositiveActive MM S3 ED Δ) {s : Fin ED.n}
    (hDx : PdExt Dx) (hD : Irreducible D) (hv : IsPadicExt D v)
    (AF : ActiveForm ED Δ Dx s)
    (hS : Sval 𝕂 MM.T AF.ρ AF.nv ≠ 0)
    (hi : ∀ i a, listOf a = i →
      alphaLog 𝕂 MM.T AF.nv i a * Sval 𝕂 MM.T AF.ρ AF.nv = Dx a (Sval 𝕂 MM.T AF.ρ AF.nv))
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 MM.T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 MM.T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a) = 0)
    (hiii : ∀ i, ∀ g ∈ kerF 𝕂 MM.T, ∑ a, alphaLog 𝕂 MM.T AF.nv i a * g a = ED.lam s g)
    (q : ℤ) (r : Idx m₁ m₂ m₃ → 𝕂) (hr : ∀ a, v (r a) ≤ 1) (hr' : ∀ a c, v (Dx c (r a)) ≤ 1)
    (hexp : ∀ i a, listOf a = i → polyBar D * alphaLog 𝕂 MM.T AF.nv i a =
      (q : 𝕂) * polyBar (pderiv (some a) D) + polyBar D * r a)
    (u w : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w)
    (hpole : 1 < v (Dx u (Dx w (Sval 𝕂 MM.T AF.ρ AF.nv) / Sval 𝕂 MM.T AF.ρ AF.nv))) :
    ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1 := fun i =>
  kills_le_expNeg_of_lt (galClosed_of_positive hΔ) hD hv i
    ((inertia_fixed_pole hDx hD hv AF hS hi hii hiii q r hr hr' hexp u w huw hpole).1 i)

/-- all extensions of the `D`-adic order agree on `ℂ(z,x)` -/
theorem padicExt_agree (hD : Irreducible D) {v' : Valuation (Kbar m₁ m₂ m₃) Γq} (hv : IsPadicExt D v)
    (hv' : IsPadicExt D v') (c : Kzx m₁ m₂ m₃) :
    v (algebraMap (Kzx m₁ m₂ m₃) 𝕂 c) = v' (algebraMap (Kzx m₁ m₂ m₃) 𝕂 c) := by
  have key : ∀ r : MvPolynomial (ZX m₁ m₂ m₃) ℂ, v (polyBar r) = v' (polyBar r) := by
    intro r
    by_cases hr : r = 0
    · simp [hr, polyBar]
    obtain ⟨n, r', hr', rfl⟩ := WfDvdMonoid.max_power_factor hr hD
    have hr0 : r' ≠ 0 := by rintro rfl; simp at hr
    rw [hv r' n hr0 hr', hv' r' n hr0 hr']
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ZX m₁ m₂ m₃) ℂ) c
  rw [map_div₀, map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (key P) (key Q)

/-- **transfer between extensions**: if `d_iD` kills the reduced `G` for one extension `w` of the
`D`-adic order (e.g. the Puiseux extension of `S45/IntExp`), then form holds for every
extension `v` -/
theorem kills_transfer (hcl : GalClosed ED Δ) (hD : Irreducible D) {w : Valuation (Kbar m₁ m₂ m₃) Γq}
    (hw : IsPadicExt D w) (hv : IsPadicExt D v) (i : Fin 3)
    (hlt : ∀ g ∈ Gsp ED Δ, (∀ a, w (g a) ≤ 1) → w (dListApply D i g) < 1) :
    ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1 := by
  obtain ⟨m, hs, J, hG, hreg, hdet⟩ := gsp_sat_basis hcl v
  intro g hg hgr
  rw [hG] at hg
  refine kills_le_expNeg hD hv i hs J hreg hdet (fun k => ?_) g hg hgr
  have hk : toBar (hs k) ∈ Gsp ED Δ := by rw [hG]; exact Submodule.subset_span ⟨k, rfl⟩
  have hwreg : ∀ a, w (toBar (hs k) a) ≤ 1 := fun a => by
    have := hreg k a
    rwa [toBar, padicExt_agree hD hv hw] at this
  have h1 := hlt _ hk hwreg
  rw [dListApply_toBar] at h1 ⊢
  rwa [padicExt_agree hD hv hw]

section Norm

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}

theorem Conj.unique {σ : Gal m₁ m₂ m₃} {s t t' : Fin ED.n} (h : Conj ED σ s t) (h' : Conj ED σ s t') :
    t = t' := lam_inj fun v hv => by rw [← h v hv, ← h' v hv]

/-- conjugation permutes a closed set of eigenforms with `d_s ≠ 0` -/
theorem exists_conj_mem (hcl : GalClosed ED Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0) (σ : Gal m₁ m₂ m₃)
    {s : Fin ED.n} (hs : s ∈ Δ) : ∃ t ∈ Δ, Conj ED σ s t := by
  obtain ⟨z, hz, hz0⟩ := exists_joint_vec ED s (hd s hs)
  obtain ⟨t, ht⟩ := exists_conj (ED := ED) σ s hz hz0
  exact ⟨t, hcl σ s t hs ht, ht⟩

theorem conj_toBar {σ : Gal m₁ m₂ m₃} {s t : Fin ED.n} (h : Conj ED σ s t)
    {Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hY : toBar Y ∈ kerF 𝕂 T) :
    σ (ED.lam s (toBar Y)) = ED.lam t (toBar Y) := by
  have := h _ hY
  show σ (ED.lam s (toBar Y)) = _
  rw [← this]
  show σ (ED.lam s (toBar Y)) = σ (ED.lam s (act σ.symm (toBar Y)))
  rw [act_toBar]

/-- **`N(Y) = ∏_{s∈Δ} ℓ_s(Y)` is fixed by every automorphism** (`Y` over `ℂ(z,x)`, in `H`) -/
theorem norm_fixed (hcl : GalClosed ED Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0)
    {Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hY : toBar Y ∈ kerF 𝕂 T) (σ : Gal m₁ m₂ m₃) :
    σ (∏ s ∈ Δ, ED.lam s (toBar Y)) = ∏ s ∈ Δ, ED.lam s (toBar Y) := by
  classical
  choose! f hfΔ hf using fun s (hs : s ∈ Δ) => exists_conj_mem hcl hd σ hs
  choose! g hgΔ hg using fun t (ht : t ∈ Δ) => exists_conj_mem hcl hd σ.symm ht
  rw [map_prod]
  refine Finset.prod_bij' (fun s _ => f s) (fun t _ => g t) (fun s hs => hfΔ s hs)
    (fun t ht => hgΔ t ht) (fun s hs => ?_) (fun t ht => ?_) (fun s hs => conj_toBar (hf s hs) hY)
  · -- `g (f s) = s`
    have h1 : Conj ED σ.symm (f s) s := (hf s hs).symm
    exact (Conj.unique (hg (f s) (hfΔ s hs)) h1)
  · -- `f (g t) = t`
    have h1 : Conj ED σ (g t) t := by
      have := (hg t ht).symm
      simpa using this
    exact Conj.unique (hf (g t) (hgΔ t ht)) h1

/-- **`N(Y)` lies in `ℂ(z,x)`** ("by conjugacy", mixednorm.md l.38–41) -/
theorem norm_mem_kzx (hcl : GalClosed ED Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0)
    {Y : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃} (hY : toBar Y ∈ kerF 𝕂 T) :
    ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = ∏ s ∈ Δ, ED.lam s (toBar Y) :=
  fixed_mem_bot _ (norm_fixed hcl hd hY)

end Norm

section Mixed

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **`M = ∏_{s∈Δ} ∂_u ∂_w log S_s` lies in `ℂ(z,x)`, given canonicity of `S`**: if conjugation carries
`S_s` to `S_t` whenever it carries `ℓ_s` to `ℓ_t` (`hcan`; this is the canonicity of `S_s`, open), then `M`
is fixed by every automorphism. -/
theorem mixed_mem_kzx (hDx : PdExt Dx) (hcl : GalClosed ED Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0)
    (S : Fin ED.n → 𝕂) (hcan : ∀ (σ : Gal m₁ m₂ m₃) s t, s ∈ Δ → Conj ED σ s t → σ (S s) = S t)
    (u w : Idx m₁ m₂ m₃) :
    ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = ∏ s ∈ Δ, Dx u (Dx w (S s) / S s) := by
  classical
  refine fixed_mem_bot _ fun σ => ?_
  choose! f hfΔ hf using fun s (hs : s ∈ Δ) => exists_conj_mem hcl hd σ hs
  choose! g hgΔ hg using fun t (ht : t ∈ Δ) => exists_conj_mem hcl hd σ.symm ht
  rw [map_prod]
  refine Finset.prod_bij' (fun s _ => f s) (fun t _ => g t) (fun s hs => hfΔ s hs)
    (fun t ht => hgΔ t ht) (fun s hs => ?_) (fun t ht => ?_) (fun s hs => ?_)
  · exact Conj.unique (hg (f s) (hfΔ s hs)) (hf s hs).symm
  · have h1 : Conj ED σ (g t) t := by simpa using (hg t ht).symm
    exact Conj.unique (hf (g t) (hgΔ t ht)) h1
  · rw [← pd_galois hDx, map_div₀, ← pd_galois hDx, hcan σ s (f s) hs (hf s hs)]

end Mixed

section Ram

/-! ## # S45/RamPlanner — B4.5 `ramification` (ii), (iii), first half of (i), in language

Branch "inertia moves `ℓ`" (activelog.md l.96–209), from the abstract cores `IF.moved_tangency_lt_rat`
and `IF.moved_positive`. Two active forms: `AF` for `ℓ = ℓ_s` and `AF'` for `μ = ℓ_{s'}` (the inertia
conjugate); the conclusions (i)–(iii) of `logEquations` for both are hypotheses, as are the
local Puiseux expansions (activelog.md (3)) written in multiplied form.

* `ramification_ii_of` — (ii): `v(d_iP(g)) ≤ expNeg 1` for regular `g ∈ G`.
* `ramification_iii_of` — `v(ℓ(Y)) < 1` (first half of (i); the second half, excluding an order in
  `(0, 1)`, is `IF.moved_no_fractional`) and (iii) **for `b` an `x`-variable**:
  `P ∣ ∑_{a ∈ list i} ∂_b Y_a ∂_a P`.

**Finding (the original statement).** `ramification` (iii) quantifies `pderiv b` over all
variables `b : ZX`, `z` included. The source's `J_Y` is the Jacobian in the arc variables only
(branchwidth.md l.28 "`J_Y = d_x Y`", activelog.md l.6 "all differentials in this calculation are in the
arc variables"); the `z`-component `∑_a ∂_z Y_a ∂_a P` is not claimed and does not come out of the argument.
The corrected (iii) is the one proved here (`b = some b'`).
-/

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s s' : Fin ED.n}
  {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {v : Valuation (Kbar m₁ m₂ m₃) Γq}

/-- log equation (ii) at `e_b` -/
theorem logEq_single (AF : ActiveForm ED Δ Dx s)
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (i : Fin 3) {g : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ Gsp ED Δ) (b : Idx m₁ m₂ m₃) :
    ∑ a, Dx b (alphaLog 𝕂 T AF.nv i a) * g a +
      alphaLog 𝕂 T AF.nv i b * ∑ a, alphaLog 𝕂 T AF.nv i a * g a = 0 := by
  classical
  have := hii i (Pi.single b 1) g hg
  simpa only [dDir_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using this

/-- **B4.5 (ii) in form, branch "inertia moves `ℓ`"** -/
theorem ramification_ii_of (hcl : GalClosed ED Δ) (hDx : PdExt Dx) (hD : Irreducible D)
    (hDx' : ∃ a, some a ∈ D.vars) (hv : IsPadicExt D v)
    (AF : ActiveForm ED Δ Dx s) (AF' : ActiveForm ED Δ Dx s')
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (hii' : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF'.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF'.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF'.nv i a * g a) = 0)
    (qq ηq : ℚ) (hηZ : ∀ n : ℤ, ηq ≠ n) (hrat : ∀ x : ℚ, x ≠ 0 → v (x : 𝕂) = 1)
    (π c : 𝕂) (hπ0 : π ≠ 0)
    (hπ : ∀ b, polyBar D * Dx b π = (ηq : 𝕂) * π * polyBar (pderiv (some b) D))
    (hc : v c = 1) (hc' : ∀ b, v (polyBar D * Dx b c) < 1)
    (r r' e : Idx m₁ m₂ m₃ → 𝕂) (hr : ∀ a, v (polyBar D * r a) < 1)
    (hr'' : ∀ a b, v (polyBar D ^ 2 * Dx b (r a)) < 1) (hr' : ∀ a, v (polyBar D * r' a) < 1)
    (hl : ∀ i a, listOf a = i →
      polyBar D * alphaLog 𝕂 T AF.nv i a = (qq : 𝕂) * polyBar (pderiv (some a) D) + polyBar D * r a)
    (hm : ∀ i a, listOf a = i →
      polyBar D * alphaLog 𝕂 T AF'.nv i a = (qq : 𝕂) * polyBar (pderiv (some a) D) + polyBar D * r' a)
    (hE : ∀ i a, listOf a = i →
      polyBar D * (alphaLog 𝕂 T AF.nv i a - alphaLog 𝕂 T AF'.nv i a) =
        (ηq : 𝕂) * c * π * polyBar (pderiv (some a) D) + polyBar D * e a)
    (he : ∀ a, v (polyBar D * e a) < v π) (he' : ∀ a b, v (polyBar D ^ 2 * Dx b (e a)) < v π) :
    ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1 := by
  obtain ⟨b₀, hb₀⟩ := hDx'
  have hb₀1 : v (polyBar (pderiv (some b₀) D)) = 1 :=
    v_pderiv_eq_one hv (PD.pderiv_ne_zero_of_mem_vars hb₀)
  refine fun i => kills_le_expNeg_of_lt hcl hD hv i fun g hg hgr => ?_
  have hDv : v (polyBar D) < 1 := by rw [v_polyBar_D hD hv]; exact expNeg_one_lt_one
  have := IF.moved_tangency_lt_rat v Dx (Finset.univ.filter fun a => listOf a = i)
    (alphaLog 𝕂 T AF.nv i) (alphaLog 𝕂 T AF'.nv i) (polyBar D) π c ηq qq
    (fun a => polyBar (pderiv (some a) D)) r r' e
    (fun b hb => alphaLog_off AF fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    (fun b hb => alphaLog_off AF' fun h => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    hDv hπ0 (fun b => hDx b D) hπ hrat hηZ hc hc' (fun a => v_polyBar_le_one hD hv _)
    (fun a b => by rw [polyBar_pderiv Dx hDx]; exact v_polyBar_le_one hD hv _) hr hr'' hr'
    (fun a ha => hl i a (Finset.mem_filter.1 ha).2) (fun a ha => hm i a (Finset.mem_filter.1 ha).2)
    (fun a ha => hE i a (Finset.mem_filter.1 ha).2) he he' b₀ hb₀1 g hgr
    (logEq_single AF hii i hg) (logEq_single AF' hii' i hg)
  simpa only [dListApply] using this

/-- **B4.5 (iii) (for `x`-variables) and the first half of (i), branch "inertia moves `ℓ`"**, for a
polynomial field `Y` of `G ∩ H` -/
theorem ramification_iii_of (hDx : PdExt Dx) (hD : Irreducible D) (hDx' : ∃ a, some a ∈ D.vars)
    (hv : IsPadicExt D v) (AF : ActiveForm ED Δ Dx s) (AF' : ActiveForm ED Δ Dx s')
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (hii' : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF'.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF'.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF'.nv i a * g a) = 0)
    (hiii : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF.nv i a * g a = ED.lam s g)
    (hiii' : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF'.nv i a * g a = ED.lam s' g)
    (qq ηq : ℚ) (hη0 : ηq ≠ 0) (hrat : ∀ x : ℚ, x ≠ 0 → v (x : 𝕂) = 1)
    (π c : 𝕂) (hπ0 : π ≠ 0)
    (hπ : ∀ b, polyBar D * Dx b π = (ηq : 𝕂) * π * polyBar (pderiv (some b) D)) (hc : v c = 1)
    (r' e : Idx m₁ m₂ m₃ → 𝕂) (hr' : ∀ a, v (polyBar D * r' a) < 1)
    (hm : ∀ i a, listOf a = i →
      polyBar D * alphaLog 𝕂 T AF'.nv i a = (qq : 𝕂) * polyBar (pderiv (some a) D) + polyBar D * r' a)
    (hE : ∀ i a, listOf a = i →
      polyBar D * (alphaLog 𝕂 T AF.nv i a - alphaLog 𝕂 T AF'.nv i a) =
        (ηq : 𝕂) * c * π * polyBar (pderiv (some a) D) + polyBar D * e a)
    (he : ∀ a, v (polyBar D * e a) < v π)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hYG : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Gsp ED Δ)
    (hYH : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ kerF 𝕂 T)
    (hγ : v (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ≤ 1)
    (bb ε : 𝕂) (hδ : ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) -
      ED.lam s' (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = bb * π + ε)
    (hbb : v bb ≤ 1) (hbb' : ∀ b, v (Dx b bb) ≤ 1) (hε : v ε < v π)
    (hε' : ∀ b, v (polyBar D * Dx b ε) < v π)
    (hnil : ∀ x : Fin 3 → 𝕂, (∀ i, v (x i) ≤ 1) →
      ∃ N : ℕ, ∀ b, v (((Matrix.of fun b a =>
          Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec
        (fun a => ∑ i, x i * if listOf a = i then polyBar (pderiv (some a) D) else 0) b) < 1) :
    v (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) < 1 ∧
      ∀ (i : Fin 3) (b : Idx m₁ m₂ m₃), D ∣ ∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
        pderiv (some b) (Y a) * pderiv (some a) D := by
  set Yb : Idx m₁ m₂ m₃ → 𝕂 := toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)
  have hYb : ∀ a, Yb a = polyBar (Y a) := fun a => rfl
  obtain ⟨b₀, hb₀⟩ := hDx'
  have hb₀1 : v (polyBar (pderiv (some b₀) D)) = 1 :=
    v_pderiv_eq_one hv (PD.pderiv_ne_zero_of_mem_vars hb₀)
  have hDv : v (polyBar D) < 1 := by rw [v_polyBar_D hD hv]; exact expNeg_one_lt_one
  have hunit : ∀ x : ℚ, v (x : 𝕂) ≤ 1 := fun x => by
    by_cases h : x = 0
    · simp [h]
    · exact (hrat x h).le
  have hY' : ∀ a b, v (Dx b (Yb a)) ≤ 1 := fun a b => by
    rw [hYb, polyBar_pderiv Dx hDx]; exact v_polyBar_le_one hD hv _
  obtain ⟨h1, h2⟩ := IF.moved_positive v Dx listOf (fun i => alphaLog 𝕂 T AF.nv i)
    (fun i => alphaLog 𝕂 T AF'.nv i) (fun _ => r') (fun _ => e) (polyBar D) π (ηq : 𝕂) c (qq : 𝕂)
    bb ε (ED.lam s Yb) (ED.lam s' Yb) (fun a => polyBar (pderiv (some a) D)) Yb
    (fun i b h => alphaLog_off AF h) (fun i b h => alphaLog_off AF' h) hDv hπ0 hπ hc (hrat ηq hη0)
    (hunit qq) (by exact_mod_cast hrat 3 (by norm_num)) (fun a => v_polyBar_le_one hD hv _) b₀ hb₀1
    (fun _ => hr') hm hE (fun _ => he) hY' (fun i => hiii i Yb hYH) (fun i => hiii' i Yb hYH) hγ hδ
    hbb hbb' hε hε' (fun i b => logEq_single AF hii i hYG b) (fun i b => logEq_single AF' hii' i hYG b)
    hnil
  refine ⟨h1, fun i b => ?_⟩
  have h := h2 i b
  have e : ∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
      Dx b (Yb a) * polyBar (pderiv (some a) D) =
      polyBar (∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
        pderiv (some b) (Y a) * pderiv (some a) D) := by
    simp only [hYb, polyBar_pderiv Dx hDx]
    simp only [polyBar, map_sum, map_mul]
  rw [e] at h
  by_contra hnd
  by_cases h0 : ∑ a ∈ Finset.univ.filter (fun a => listOf a = i),
      pderiv (some b) (Y a) * pderiv (some a) D = 0
  · exact hnd (h0 ▸ dvd_zero D)
  · rw [v_polyBar_eq_one hv h0 hnd] at h; exact lt_irrefl _ h

end Ram

end S45

end Circle
