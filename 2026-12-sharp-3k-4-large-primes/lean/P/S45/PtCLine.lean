import P.S45.Chart4BridgeConst
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# S45/PtCLine — `PtConst` from a description of the joint spaces along the lines `x + εg`, `g ∈ K_{s₀}`

`ptConst_of_fibre`: for a finite family of subspaces `Kt t q` (`q ∈ V` open) with holomorphic spanning sections and
constant dimension, suppose that along every line `ε ↦ p + ε g` (`g ∈ K_{s₀}(p)`, in the `x`-directions) and for small
`ε`: (1) every `Kt t (p + εg) + K_{s₀}(p)` lies in one finite set of subspaces; (2) every `Kt t (p + εg)` either
contains `K_{s₀}(p)` or meets it in dimension `h < dim K_{s₀}(p)`; (3) exactly one `t` is of the first kind.
Then `PtConst V (Kt s₀) (Kt t)` for every `t`.

Proof: the type (first or second kind) of `t` is constant near `ε = 0` (pigeonhole over the finite sets, the identity
theorem in `ε` applied to the spanning sections, and dimensions); then one space `W'` of the finite set equals
`Kt t (p + εg) + K_{s₀}(p)` on a set accumulating at `0`, hence contains every holomorphic section of `Kt t` along the
line (identity theorem), and equals `Kt t p + K_{s₀}(p)` by dimensions. No continuity of eigenvalues is used.
-/

open Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- the `x`-direction of a vector `g` in the space of `(z, x)` -/
def xdir (g : Idx m₁ m₂ m₃ → ℂ) : ZX m₁ m₂ m₃ → ℂ := fun o => Option.elim o 0 g

theorem xdir_eq_sum (g : Idx m₁ m₂ m₃ → ℂ) :
    xdir g = ∑ c, g c • (Pi.single (some c) 1 : ZX m₁ m₂ m₃ → ℂ) := by
  funext o
  rcases o with _ | a
  · simp [xdir]
  · simp [xdir, Pi.single_apply]

/-- pigeonhole for `Frequently` over a finite set -/
theorem frequently_finite_pick {α β : Type*} {l : Filter β} {s : Set α} (hs : s.Finite) {P : α → β → Prop}
    (h : ∃ᶠ b in l, ∃ a ∈ s, P a b) : ∃ a ∈ s, ∃ᶠ b in l, P a b := by
  by_contra hcon
  have h1 : ∀ a ∈ s, ∀ᶠ b in l, ¬P a b := fun a ha => not_frequently.1 fun hfr => hcon ⟨a, ha, hfr⟩
  have h2 := (Filter.eventually_all_finite hs).2 h1
  obtain ⟨b, ⟨a, ha, hP⟩, hb⟩ := (h.and_eventually h2).exists
  exact hb a ha hP

/-- a functional on `ℂ^D` in coordinates -/
theorem dual_apply_eq_sum (φ : Module.Dual ℂ (Idx m₁ m₂ m₃ → ℂ)) (x : Idx m₁ m₂ m₃ → ℂ) :
    φ x = ∑ a, x a * φ (Pi.single a 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (Pi.single a (x a) : Idx m₁ m₂ m₃ → ℂ) = x a • Pi.single a 1 by
    rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul]

/-- **identity theorem along a line**: a holomorphic family of vectors that lies in a subspace `W` at points
accumulating at `ε = 0` lies in `W` along the line, and so does its derivative at `0` -/
theorem line_mem_of_frequently {V : Set (ZX m₁ m₂ m₃ → ℂ)} {hf : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (hd : ∀ a, DifferentiableOn ℂ (fun q => hf q a) V) (hV : IsOpen V) {p : ZX m₁ m₂ m₃ → ℂ}
    (g : Idx m₁ m₂ m₃ → ℂ)
    {δ : ℝ} (hδ : 0 < δ) (hball : ∀ ε : ℂ, ‖ε‖ < δ → p + ε • xdir g ∈ V) (W : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
    (hfr : ∃ᶠ ε in 𝓝[≠] (0 : ℂ), hf (p + ε • xdir g) ∈ W) :
    hf p ∈ W ∧ (fun a => ∑ c, g c * pdx c (fun q => hf q a) p) ∈ W := by
  have hp : p ∈ V := by simpa using hball 0 (by simpa using hδ)
  set L : ℂ → (ZX m₁ m₂ m₃ → ℂ) := fun ε => p + ε • xdir g with hL
  have hLd : ∀ ε, HasDerivAt L (xdir g) ε := fun ε => by
    have := ((hasDerivAt_id ε).smul_const (xdir g)).const_add p
    simpa [hL] using this
  have hcomp : ∀ a ε, ‖ε‖ < δ → HasDerivAt (fun ε => hf (L ε) a) (fderiv ℂ (fun q => hf q a) (L ε) (xdir g)) ε :=
    fun a ε hε => by
      have h1 : HasFDerivAt (fun q => hf q a) (fderiv ℂ (fun q => hf q a) (L ε)) (L ε) :=
        ((hd a).differentiableAt (hV.mem_nhds (hball ε hε))).hasFDerivAt
      exact h1.comp_hasDerivAt ε (hLd ε)
  have hball0 : Metric.ball (0 : ℂ) δ ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hδ
  have key : ∀ φ ∈ W.dualAnnihilator, φ (hf p) = 0 ∧ φ (fun a => ∑ c, g c * pdx c (fun q => hf q a) p) = 0 := by
    intro φ hφ
    set Fφ : ℂ → ℂ := fun ε => ∑ a, hf (L ε) a * φ (Pi.single a 1) with hFφ
    have hFd : ∀ ε, ‖ε‖ < δ → HasDerivAt Fφ (∑ a, fderiv ℂ (fun q => hf q a) (L ε) (xdir g) * φ (Pi.single a 1)) ε :=
      fun ε hε => HasDerivAt.fun_sum fun a _ => (hcomp a ε hε).mul_const _
    have hdiff : DifferentiableOn ℂ Fφ (Metric.ball 0 δ) := fun ε hε =>
      (hFd ε (by simpa using hε)).differentiableAt.differentiableWithinAt
    have han : AnalyticOnNhd ℂ Fφ (Metric.ball 0 δ) := hdiff.analyticOnNhd Metric.isOpen_ball
    have hfr' : ∃ᶠ ε in 𝓝[≠] (0 : ℂ), Fφ ε = 0 := hfr.mono fun ε hε => by
      rw [hFφ]; simp only; rw [← dual_apply_eq_sum]
      exact (Submodule.mem_dualAnnihilator φ).1 hφ _ hε
    have hzero : Set.EqOn Fφ 0 (Metric.ball 0 δ) :=
      han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 δ).isPreconnected
        (Metric.mem_ball_self hδ) hfr'
    have hL0 : L 0 = p := by simp [hL]
    constructor
    · have := hzero (Metric.mem_ball_self hδ)
      rw [hFφ] at this; simp only [Pi.zero_apply] at this
      rw [← dual_apply_eq_sum, hL0] at this; exact this
    · have hev : Fφ =ᶠ[𝓝 0] fun _ => (0 : ℂ) := Filter.eventuallyEq_of_mem hball0 hzero
      have h0 := hFd 0 (by simpa using hδ)
      have h1 : HasDerivAt Fφ 0 0 := (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev
      have h2 := h0.unique h1
      rw [dual_apply_eq_sum]
      rw [← h2, hL0]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [xdir_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
  exact ⟨(Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun φ hφ => (key φ hφ).1,
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun φ hφ => (key φ hφ).2⟩

/-- the description of the joint spaces along one line `ε ↦ p + εg` used by `ptConst_of_fibre` -/
structure FibreDesc {ι : Type*} (Kt : ι → (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
    (Kc : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (p : ZX m₁ m₂ m₃ → ℂ) (g : Idx m₁ m₂ m₃ → ℂ) (δ : ℝ)
    (𝒲 : Set (Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (h : ℕ) : Prop where
  cand : ∀ ε : ℂ, ‖ε‖ < δ → ∀ t, Kt t (p + ε • xdir g) ⊔ Kc ∈ 𝒲
  type : ∀ ε : ℂ, ‖ε‖ < δ → ∀ t, Kc ≤ Kt t (p + ε • xdir g) ∨
    Module.finrank ℂ ↥(Kt t (p + ε • xdir g) ⊓ Kc) = h
  ex : ∀ ε : ℂ, ‖ε‖ < δ → ∃ t, Kc ≤ Kt t (p + ε • xdir g)
  uniq : ∀ ε : ℂ, ‖ε‖ < δ → ∀ t t', Kc ≤ Kt t (p + ε • xdir g) → Kc ≤ Kt t' (p + ε • xdir g) → t = t'

set_option maxHeartbeats 800000 in
/-- **`PtConst` from the description of the joint spaces along the lines `x + εg`** -/
theorem ptConst_of_fibre {ι : Type*} [Finite ι] {V : Set (ZX m₁ m₂ m₃ → ℂ)} (hV : IsOpen V)
    (Kt : ι → (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) (s₀ : ι)
    (hsec : ∀ t, ∃ (r : ℕ) (β : Fin r → (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ),
      (∀ j a, DifferentiableOn ℂ (fun q => β j q a) V) ∧
      ∀ q ∈ V, Kt t q = Submodule.span ℂ (Set.range fun j => β j q))
    (hrank : ∀ t, ∀ q ∈ V, ∀ q' ∈ V, Module.finrank ℂ (Kt t q) = Module.finrank ℂ (Kt t q'))
    (hfib : ∀ p ∈ V, ∀ g ∈ Kt s₀ p, ∃ δ > 0, ∃ 𝒲 : Set (Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), 𝒲.Finite ∧
      ∃ h : ℕ, h < Module.finrank ℂ (Kt s₀ p) ∧ FibreDesc Kt (Kt s₀ p) p g δ 𝒲 h) :
    ∀ t, PtConst V (Kt s₀) (Kt t) := by
  intro t hf hd hmem p hp g hg
  obtain ⟨δ₁, hδ₁, 𝒲, h𝒲, h, hh, FD⟩ := hfib p hp g hg
  set Kc := Kt s₀ p with hKc
  -- a radius on which the line stays in `V`
  obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.isOpen_iff.1 hV p hp
  set δ := min δ₁ (δ₂ / (‖xdir g‖ + 1)) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hδ₂ (by positivity))
  have hball : ∀ ε : ℂ, ‖ε‖ < δ → p + ε • xdir g ∈ V := fun ε hε => by
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have h1 : ‖ε‖ < δ₂ / (‖xdir g‖ + 1) := lt_of_lt_of_le hε (min_le_right _ _)
    have h2 : ‖ε‖ * (‖xdir g‖ + 1) < δ₂ := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [norm_nonneg ε, norm_nonneg (xdir g)]
  have hδle : ∀ ε : ℂ, ‖ε‖ < δ → ‖ε‖ < δ₁ := fun ε hε => lt_of_lt_of_le hε (min_le_left _ _)
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < δ :=
    nhdsWithin_le_nhds (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hδ) fun ε hε => by
      simpa using hε)
  have hL0 : p + (0 : ℂ) • xdir g = p := by simp
  have h00 : ‖(0 : ℂ)‖ < δ := by simpa using hδ
  -- closure along the line: a subspace containing `Kt t'` frequently contains it at `p`
  have hclos : ∀ (t' : ι) (W : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
      (∃ᶠ ε in 𝓝[≠] (0 : ℂ), Kt t' (p + ε • xdir g) ≤ W) → Kt t' p ≤ W := by
    intro t' W hfr
    obtain ⟨r, β, hβd, hβsp⟩ := hsec t'
    rw [hβsp p hp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine (line_mem_of_frequently (hf := β j) (hβd j) hV g hδ hball W ?_).1
    refine (hfr.and_eventually hev).mono fun ε hε => hε.1 ?_
    rw [hβsp _ (hball ε hε.2)]
    exact Submodule.subset_span ⟨j, rfl⟩
  -- the first kind passes to the limit
  have hA : ∀ t' : ι, (∃ᶠ ε in 𝓝[≠] (0 : ℂ), Kc ≤ Kt t' (p + ε • xdir g)) → Kc ≤ Kt t' p := by
    intro t' hfr
    have h1 : ∃ᶠ ε in 𝓝[≠] (0 : ℂ), ∃ W ∈ 𝒲, ‖ε‖ < δ ∧ Kc ≤ Kt t' (p + ε • xdir g) ∧
        Kt t' (p + ε • xdir g) ⊔ Kc = W :=
      (hfr.and_eventually hev).mono fun ε hε => ⟨_, FD.cand ε (hδle ε hε.2) t', hε.2, hε.1, rfl⟩
    obtain ⟨W, -, hW⟩ := frequently_finite_pick h𝒲 h1
    have h2 : Kt t' p ≤ W := hclos t' W (hW.mono fun ε hε => by rw [← hε.2.2]; exact le_sup_left)
    obtain ⟨ε, hε, hle, hWe⟩ := hW.exists
    have hWeq : W = Kt t' (p + ε • xdir g) := by rw [← hWe]; exact sup_eq_left.2 hle
    have h3 : Kt t' p = W := Submodule.eq_of_le_of_finrank_le h2 (by
      rw [hWeq]; exact (hrank t' _ (hball ε hε) _ hp).le)
    rw [h3, hWeq]; exact hle
  -- the type is constant near `0`
  have htype : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (Kc ≤ Kt t (p + ε • xdir g) ↔ Kc ≤ Kt t p) := by
    by_cases h0 : Kc ≤ Kt t p
    · by_contra hcon
      have hfr : ∃ᶠ ε in 𝓝[≠] (0 : ℂ), ¬(Kc ≤ Kt t (p + ε • xdir g)) := by
        rw [Filter.not_eventually] at hcon
        exact hcon.mono fun ε hε hle => hε ⟨fun _ => h0, fun _ => hle⟩
      have h1 : ∃ᶠ ε in 𝓝[≠] (0 : ℂ), ∃ t' ∈ (Set.univ : Set ι), ¬(Kc ≤ Kt t (p + ε • xdir g)) ∧
          Kc ≤ Kt t' (p + ε • xdir g) :=
        (hfr.and_eventually hev).mono fun ε hε => by
          obtain ⟨t', ht'⟩ := FD.ex ε (hδle ε hε.2)
          exact ⟨t', Set.mem_univ _, hε.1, ht'⟩
      obtain ⟨t', -, ht'⟩ := frequently_finite_pick Set.finite_univ h1
      have h2 : Kc ≤ Kt t' p := hA t' (ht'.mono fun ε hε => hε.2)
      have h3 : t = t' := FD.uniq 0 (hδle 0 h00) t t' (by rw [hL0]; exact h0) (by rw [hL0]; exact h2)
      subst h3
      obtain ⟨ε, hε1, hε2⟩ := ht'.exists
      exact hε1 hε2
    · have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ¬(Kc ≤ Kt t (p + ε • xdir g)) := by
        by_contra hcon
        exact h0 (hA t (Filter.not_eventually.1 hcon |>.mono fun ε hε => not_not.1 hε))
      exact h1.mono fun ε hε => ⟨fun hle => absurd hle hε, fun hle => absurd hle h0⟩
  -- one candidate space on a set accumulating at `0`
  have h1 : ∃ᶠ ε in 𝓝[≠] (0 : ℂ), ∃ W ∈ 𝒲, ‖ε‖ < δ ∧ (Kc ≤ Kt t (p + ε • xdir g) ↔ Kc ≤ Kt t p) ∧
      Kt t (p + ε • xdir g) ⊔ Kc = W :=
    (htype.and hev).frequently.mono fun ε hε => ⟨_, FD.cand ε (hδle ε hε.2) t, hε.2, hε.1, rfl⟩
  obtain ⟨W, -, hW⟩ := frequently_finite_pick h𝒲 h1
  have h2 : Kt t p ≤ W := hclos t W (hW.mono fun ε hε => by rw [← hε.2.2]; exact le_sup_left)
  obtain ⟨ε, hε, hty, hWe⟩ := hW.exists
  have hKcW : Kc ≤ W := by rw [← hWe]; exact le_sup_right
  -- dimensions
  have hinf : Module.finrank ℂ ↥(Kt t (p + ε • xdir g) ⊓ Kc) = Module.finrank ℂ ↥(Kt t p ⊓ Kc) := by
    by_cases h0 : Kc ≤ Kt t p
    · rw [inf_eq_right.2 h0, inf_eq_right.2 (hty.2 h0)]
    · have hε0 : ¬(Kc ≤ Kt t (p + ε • xdir g)) := fun hle => h0 (hty.1 hle)
      have e1 := (FD.type ε (hδle ε hε) t).resolve_left hε0
      have e2 := (FD.type 0 (hδle 0 h00) t).resolve_left (by rw [hL0]; exact h0)
      rw [hL0] at e2
      rw [e1, e2]
  have hsup : Kt t p ⊔ Kc = W := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le h2 hKcW) ?_
    have d1 := Submodule.finrank_sup_add_finrank_inf_eq (Kt t (p + ε • xdir g)) Kc
    have d2 := Submodule.finrank_sup_add_finrank_inf_eq (Kt t p) Kc
    have d3 := hrank t _ (hball ε hε) _ hp
    rw [hWe] at d1
    omega
  rw [hsup]
  refine (line_mem_of_frequently hd hV g hδ hball W ?_).2
  refine hW.mono fun ε hε => ?_
  rw [← hε.2.2]
  exact Submodule.mem_sup_left (hmem _ (hball ε hε.1))

end S45

end Circle
