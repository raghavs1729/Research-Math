import P.S45.SepHCover
import P.S45.FieldGen
import P.S45.PCoverLD
import P.Curve.Fourier

/-!
# S45/PCoverGrid — the power cover (`prop:w2-cover`, w2-a7.tex l.645–690): `PowerRootIn` from the one-pole grid

* `LField ED s` : the field `𝕃` of the paper (l.632–640), as the elements of `𝕂(ℓ_s)` algebraic over `ℂ[z]`
  (an intermediate field of `K̄/ℂ`); `zL` is `z` in it. `zL_transcendental`, `LField_finite`
  (`[𝕃 : ℂ(z)] < ∞`, by `linearIndependent_Kzx_of_algZ`).
* **FROZEN (C3): `OnePoleGrid ED s₀`** — the one-pole function on the curves `C_Q` (l.652–664), place by place,
  in the integral form `CirclePlan.Curve.OnePoleAt` (`P/Curve/Fourier.lean`). Not proved here.
* **FROZEN (item 2): `RootChoice AF`** — the root over the distinguished chart (l.647, l.798–799). Not proved here.
* `powerRoot_normalized`, **`powerRootIn_of`**: `OnePoleGrid` (with B4.12 (ii) and the orbit facts) gives
  `PowerRootIn ED Δ s₀`; `powerCoverNorm_of_grid` adds `RootChoice`.
-/

open MvPolynomial Module

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃}

/-- **the field `𝕃`** (w2-a7.tex l.632–640): the elements of `𝕂(ℓ_s)` algebraic over `ℂ[z]` -/
def LField (ED : EigenData T) (s : Fin ED.n) : IntermediateField ℂ 𝕂 :=
  Subalgebra.toIntermediateField
    (algZ m₁ m₂ m₃ ⊓ ((eigenField ED s).restrictScalars ℂ).toSubalgebra)
    (fun x hx => ⟨show IsAlgebraic (Rz m₁ m₂ m₃) x⁻¹ from IsAlgebraic.inv hx.1,
      show x⁻¹ ∈ eigenField ED s from inv_mem hx.2⟩)

theorem mem_LField {ED : EigenData T} {s : Fin ED.n} {c : 𝕂} :
    c ∈ LField ED s ↔ c ∈ eigenField ED s ∧ IsAlgebraic (Rz m₁ m₂ m₃) c :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- `z` in `𝕃` -/
def zL (ED : EigenData T) (s : Fin ED.n) : LField ED s :=
  ⟨zBar m₁ m₂ m₃, mem_LField.2 ⟨IntermediateField.algebraMap_mem _ _,
    Rz_le_algZ (Algebra.subset_adjoin rfl)⟩⟩

theorem zBar_transcendental : Transcendental ℂ (zBar m₁ m₂ m₃) := by
  rintro ⟨p, hp0, hp⟩
  have h1 : polyZ (Polynomial.aeval (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply]; exact hp
  have h2 := polyZ_injective (h1.trans (map_zero _).symm)
  exact MvPolynomial.transcendental_X (R := ℂ) (none : ZX m₁ m₂ m₃) ⟨p, hp0, h2⟩

theorem zL_transcendental (ED : EigenData T) (s : Fin ED.n) : Transcendental ℂ (zL ED s) := fun h =>
  zBar_transcendental (h.algHom (LField ED s).val)

/-- **`[𝕃 : ℂ(z)] < ∞`** -/
theorem LField_finite (ED : EigenData T) (s : Fin ED.n) :
    FiniteDimensional (IntermediateField.adjoin ℂ {zL ED s}) (LField ED s) := by
  classical
  have _ := eigenField_finiteDimensional ED s
  have _ : Module.Free (IntermediateField.adjoin ℂ {zL ED s}) (LField ED s) := Module.Free.of_divisionRing _ _
  refine Module.rank_lt_aleph0_iff.1 ?_
  refine lt_of_le_of_lt (rank_le (n := finrank (Kzx m₁ m₂ m₃) (eigenField ED s)) fun S hS => ?_)
    Cardinal.natCast_lt_aleph0
  let e := S.equivFin.symm
  have hS' := hS.comp e e.injective
  let b : Fin S.card → eigenField ED s := fun i => ⟨((e i : LField ED s) : 𝕂), (mem_LField.1 (e i).1.2).1⟩
  have hb : LinearIndependent (Kzx m₁ m₂ m₃) fun i => ((b i : eigenField ED s) : 𝕂) := by
    refine linearIndependent_Kzx_of_algZ _ (fun i => (mem_LField.1 (e i).1.2).2) fun r hr i => ?_
    rw [Fintype.linearIndependent_iff] at hS'
    have hmem : ∀ j, Polynomial.aeval (zL ED s) (r j) ∈ IntermediateField.adjoin ℂ {zL ED s} := fun j =>
      IntermediateField.algebra_adjoin_le_adjoin ℂ _ (Polynomial.aeval_mem_adjoin_singleton ℂ (zL ED s))
    have h2 := hS' (fun j => ⟨Polynomial.aeval (zL ED s) (r j), hmem j⟩) (by
      apply Subtype.ext
      show (LField ED s).val _ = 0
      rw [map_sum, ← hr]
      refine Finset.sum_congr rfl fun j _ => ?_
      show ((Polynomial.aeval (zL ED s) (r j) : LField ED s) : 𝕂) * ((e j : LField ED s) : 𝕂) = _
      congr 1
      exact (Polynomial.aeval_algHom_apply (LField ED s).val (zL ED s) (r j)).symm) i
    have h3 : Polynomial.aeval (zL ED s) (r i) = 0 := congrArg Subtype.val h2
    by_contra hne
    exact zL_transcendental ED s ⟨r i, hne, h3⟩
  have hb' : LinearIndependent (Kzx m₁ m₂ m₃) b :=
    LinearIndependent.of_comp (eigenField ED s).val.toLinearMap hb
  have := hb'.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

/-! ### FROZEN statements -/

/-- **FROZEN STATEMENT (C3): the one-pole function on the grids** (w2-a7.tex `prop:w2-cover`, "One pole",
l.652–664). For the field `𝕃 = LField ED s₀` with its places: there is `a < 1/2` such that for arbitrarily large
`Q` there are a place `P_*` of `𝕃` with `ord_{P_*}(z - 1) = 1` (a point over `z = 1`, unramified) and an
`f ∈ 𝕃[T]/(T^Q - z)` (a coefficient of `λ(Y)(T^Q, Gᵀp)` with a pole) such that
* `f` is integral over the valuation ring of every place `P ≠ P_*` (regular at all points of `C_Q` not over `P_*`);
* `h(T) f` is integral over the valuation ring of `P_*`, where `h c = T^Q - 1` in `ℂ[T]` and `c` vanishes at
  `N ≥ (1 - a) Q` consecutive powers of `e^{2πi/Q}` (at most simple poles over `P_*`, only at the `T_s`, the roots
  of `h`; none on the band);
* `f` is not integral over the valuation ring of `P_*` (it has a pole).
Not proved here. -/
def OnePoleGrid (ED : EigenData T) (s₀ : Fin ED.n) : Prop :=
  ∃ a : ℝ, a < 1 / 2 ∧ ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧
    ∃ Ps : CirclePlan.Curve.Place (LField ED s₀), Ps.ord (zL ED s₀ - 1) = 1 ∧
      CirclePlan.Curve.OnePoleAt (zL ED s₀) Ps a Q

/-- **FROZEN STATEMENT (item 2): the root over the distinguished chart** (w2-a7.tex l.647 "the distinguished sheet
(`ℓ`) lies over `w = 1`", with l.798–799): for every `|Δ|`-th root `w` of `z` in `𝕂(ℓ)`, the chart at `w = 1`
holds for some `ζ^j w`. This is the hypothesis `hC` of `powerCoverNorm_of`. Not proved here. -/
def RootChoice {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}
    (AF : ActiveForm ED Δ Dx s₀) : Prop :=
  ∀ w : 𝕂, w ∈ eigenField ED s₀ → w ^ Δ.card = polyBar (X none) →
    ∃ j, ChartAtOne AF (algebraMap ℂ 𝕂 (zetaPow Δ.card j) * w)

/-! ### C1: the glue -/

variable {ED : EigenData T}

/-- **the power cover of `𝕃`, with the normalisation at `P_*`**: from the one-pole grid, a place `P_*` over
`z = 1` carrying the pole for arbitrarily large `Q`, and `w ∈ 𝕃` with `ℂ(w) = 𝕃`, `z = w^n` (`n > 0`) and
`w(P_*) = 1` -/
theorem powerRoot_normalized {s₀ : Fin ED.n} (hG : OnePoleGrid ED s₀) :
    ∃ (a : ℝ) (Ps : CirclePlan.Curve.Place (LField ED s₀)) (w : LField ED s₀) (n : ℕ), a < 1 / 2 ∧
      Ps.ord (zL ED s₀ - 1) = 1 ∧
      (∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ CirclePlan.Curve.OnePoleAt (zL ED s₀) Ps a Q) ∧
      IntermediateField.adjoin ℂ {w} = ⊤ ∧ 0 < n ∧ zL ED s₀ = w ^ n ∧ 0 < Ps.ord (w - 1) := by
  classical
  obtain ⟨a, ha, hG⟩ := hG
  have hz := zL_transcendental ED s₀
  have _ := LField_finite ED s₀
  set z := zL ED s₀ with hzdef
  have hz1t : Transcendental ℂ (z - 1) := fun h => hz (by
    have := h.add (isAlgebraic_one (R := ℂ) (A := LField ED s₀))
    rwa [sub_add_cancel] at this)
  have hz1 : z - 1 ≠ 0 := fun h0 => hz1t (h0 ▸ isAlgebraic_zero)
  have hfin := CirclePlan.Curve.finite_zeros hz (z - 1) hz1t
  -- pigeonhole on the finitely many places over `z = 1`
  have hex : ∃ Ps : CirclePlan.Curve.Place (LField ED s₀), Ps.ord (z - 1) = 1 ∧
      ∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ CirclePlan.Curve.OnePoleAt z Ps a Q := by
    by_contra hcon
    have hB : ∀ Ps : CirclePlan.Curve.Place (LField ED s₀), ∃ Q₀ : ℕ, Ps.ord (z - 1) = 1 →
        ∀ Q : ℕ, Q₀ ≤ Q → 0 < Q → ¬ CirclePlan.Curve.OnePoleAt z Ps a Q := by
      intro Ps
      by_cases h1 : Ps.ord (z - 1) = 1
      · by_contra h2
        apply hcon
        refine ⟨Ps, h1, fun Q₀ => ?_⟩
        by_contra h3
        exact h2 ⟨Q₀, fun _ Q hQ hQ0 hP => h3 ⟨Q, hQ, hQ0, hP⟩⟩
      · exact ⟨0, fun h => absurd h h1⟩
    choose B hB using hB
    obtain ⟨Q, hQ, hQ0, Ps, hPs, hP⟩ := hG (hfin.toFinset.sup B)
    have hmem : Ps ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]; show 0 < Ps.ord (z - 1); omega
    exact hB Ps hPs Q (le_trans (Finset.le_sup hmem) hQ) hQ0 hP
  obtain ⟨Ps, hPs, hfam⟩ := hex
  have hw₀ : ∀ c : ℂ, z ≠ algebraMap ℂ (LField ED s₀) c := fun c h =>
    hz (h ▸ isAlgebraic_algebraMap c)
  have hPs' : 0 < (CirclePlan.Curve.curveFunctionField hz).divisor (z - 1) Ps := by
    rw [CirclePlan.Curve.curveFunctionField_divisor hz hz1]; omega
  obtain ⟨w, hwtop, hzw, hnorm⟩ := CirclePlan.Curve.power_cover_of_run' hz hw₀ Ps hPs' ha (fun Q₀ => by
    obtain ⟨Q, hQ, hQ0, hP⟩ := hfam Q₀
    exact ⟨Q, hQ, hQ0, CirclePlan.Curve.hfam_of_onePole hz Ps hPs hQ0 hP⟩)
  have hw1 : w - 1 ≠ 0 := fun h0 => by
    have h00 : (CirclePlan.Curve.curveFunctionField hz).divisor 0 = 0 := by
      show (CirclePlan.Curve.functionFieldPlaces hz).divisor 0 = 0
      simp [CirclePlan.Curve.FunctionFieldPlaces.divisor]
    rw [h0, h00] at hnorm
    simp at hnorm
  refine ⟨a, Ps, w, _, ha, hPs, hfam, hwtop, ?_, hzw, ?_⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [h0, pow_zero] at hzw
    exact hz (hzw ▸ isAlgebraic_one)
  · rwa [CirclePlan.Curve.curveFunctionField_divisor hz hw1] at hnorm

/-- **the root pinned by the pole** (w2-a7.tex l.655–660, l.690 "`w(P_*) = 1`"): `w ∈ 𝕃` is a `|Δ|`-th root of `z`
with `w(P_*) = 1` at a place `P_*` over `z = 1` that carries the pole of the one-pole functions for arbitrarily
large `Q`. Among the roots `ζ^j w` at most one is pinned at a given `P_*` (`ζ^j w - 1` and `w - 1` cannot both
vanish at `P_*` for `ζ^j ≠ 1`). -/
def IsPinnedRoot (ED : EigenData T) (Δ : Finset (Fin ED.n)) (s₀ : Fin ED.n) (w : 𝕂) : Prop :=
  ∃ (hw : w ∈ LField ED s₀) (a : ℝ) (Ps : CirclePlan.Curve.Place (LField ED s₀)), a < 1 / 2 ∧
    Ps.ord (zL ED s₀ - 1) = 1 ∧
    (∀ Q₀ : ℕ, ∃ Q : ℕ, Q₀ ≤ Q ∧ 0 < Q ∧ CirclePlan.Curve.OnePoleAt (zL ED s₀) Ps a Q) ∧
    w ^ Δ.card = polyBar (X none) ∧ 0 < Ps.ord ((⟨w, hw⟩ : LField ED s₀) - 1)

/-- **NOT ADMISSIBLE — Statement finding (admission test of this item).** The statement
"`ChartAtOne AF w` for every root pinned by the pole (`IsPinnedRoot`)". `IsPinnedRoot` does not pin the root:
`OnePoleAt z Ps a Q` is a property of the pair (`𝕃/ℂ(z)`, `Ps`) only and is invariant under `Aut(𝕃/ℂ(z))`; once
`𝕃 = ℂ(w)`, `z = w^d`, the automorphism `w ↦ ζ w` moves the place `(w = 1)` to `(w = ζ⁻¹)` and maps one-pole
functions to one-pole functions. So if one root is pinned, every `ζ^j w` is pinned (at another place), and this
statement would give `S_*(ζ^{-j}, x) = c_j ∏ u_l` for ALL `j`, which the paper does not claim and which is false in
general for `d > 1` (w2-a7.tex l.623–625: only the distinguished `m_ℓ` vanishes at `z = 1`). What pins the root is the
distinguished chart, not the pole: `w → 1` along the chart branch of `ℓ` (`t → 0⁺`); the paper's `P_*` is that
point because, by `lem:w2-polar`, the pole is carried by the distinguished conjugate (l.655–660), an identification
that `OnePoleGrid` does not record. Kept only as a record; do not use. The admissible unpinned form is
`RootChoice`; the root-as-data form must be stated with the chart branch (`CurveHom`). -/
def RootChoicePinned {ED : EigenData T} {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}
    (AF : ActiveForm ED Δ Dx s₀) : Prop :=
  ∀ w : 𝕂, IsPinnedRoot ED Δ s₀ w → ChartAtOne AF w

/-- **the pinned root exists** (`prop:w2-cover` in the `K̄` form, with the normalisation `w(P_*) = 1`): from the
one-pole grid, with B4.12 (ii) (`hii`), the orbit `Δ` of `s₀` Galois-closed and `d_{s₀} ≠ 0` -/
theorem exists_pinnedRoot {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hcl : GalClosed ED Δ) {s₀ : Fin ED.n}
    (hs₀ : s₀ ∈ Δ) (hd1 : ED.d s₀ ≠ 0)
    (hii : ∀ Y, PolyKernelField T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃)
    (hG : OnePoleGrid ED s₀) :
    ∃ w : 𝕂, w ∈ eigenField ED s₀ ∧ w ^ Δ.card = polyBar (X none) ∧ IsPinnedRoot ED Δ s₀ w := by
  obtain ⟨a, Ps, w, n, ha, hPs, hfam, hwtop, hn, hzw, hnorm⟩ := powerRoot_normalized hG
  have hwE : (w : 𝕂) ∈ eigenField ED s₀ := (mem_LField.1 w.2).1
  have hw : (w : 𝕂) ^ n = polyBar (X none) := by
    have := congrArg (Subtype.val : LField ED s₀ → 𝕂) hzw
    exact this.symm
  have hle : IntermediateField.adjoin (Kzx m₁ m₂ m₃) {(w : 𝕂)} ≤ eigenField ED s₀ :=
    (IntermediateField.adjoin_simple_le_iff).2 hwE
  -- `𝕃 ⊆ 𝕂(w)`
  have hL : ∀ c : LField ED s₀, (c : 𝕂) ∈ IntermediateField.adjoin (Kzx m₁ m₂ m₃) {(w : 𝕂)} := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℂ {w} := hwtop ▸ IntermediateField.mem_top
    refine IntermediateField.adjoin_induction (F := ℂ) (s := {w})
      (motive := fun y _ => (y : 𝕂) ∈ IntermediateField.adjoin (Kzx m₁ m₂ m₃) {(w : 𝕂)})
      (fun y hy => ?_) (fun c => ?_) (fun x y _ _ hx hy => add_mem hx hy)
      (fun x _ hx => inv_mem hx) (fun x y _ _ hx hy => mul_mem hx hy) hc
    · rw [Set.mem_singleton_iff.1 hy]; exact IntermediateField.mem_adjoin_simple_self _ _
    · show algebraMap ℂ 𝕂 c ∈ _
      rw [IsScalarTower.algebraMap_apply ℂ (Kzx m₁ m₂ m₃) 𝕂]
      exact IntermediateField.algebraMap_mem _ _
  have hge : eigenField ED s₀ ≤ IntermediateField.adjoin (Kzx m₁ m₂ m₃) {(w : 𝕂)} := by
    obtain ⟨S, hS, hE⟩ := eigenField_generated s₀ hii
    rw [hE, IntermediateField.adjoin_le_iff]
    intro c hc
    have hcE : c ∈ eigenField ED s₀ := hE ▸ IntermediateField.subset_adjoin _ _ hc
    exact hL ⟨c, mem_LField.2 ⟨hcE, hS c hc⟩⟩
  have _ := eigenField_finiteDimensional ED s₀
  have hcard : n = Δ.card := by
    rw [← finrank_adjoin_root hn hw, le_antisymm hle hge, eigenform_finrank' horb hcl hs₀ hd1]
  subst hcard
  exact ⟨w, hwE, hw, w.2, a, Ps, ha, hPs, hfam, hw, hnorm⟩

/-- **`PowerRootIn` from the one-pole grid** (without the normalisation) -/
theorem powerRootIn_of {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hcl : GalClosed ED Δ) {s₀ : Fin ED.n}
    (hs₀ : s₀ ∈ Δ) (hd1 : ED.d s₀ ≠ 0)
    (hii : ∀ Y, PolyKernelField T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃)
    (hG : OnePoleGrid ED s₀) : PowerRootIn ED Δ s₀ := by
  obtain ⟨w, hwE, hw, -⟩ := exists_pinnedRoot horb hcl hs₀ hd1 hii hG
  exact ⟨w, hwE, hw⟩

/-- formal consequence of the non-admissible `RootChoicePinned` (see the Statement finding there); do not use -/
theorem powerCoverNorm_of_pinned {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (horb : ED.IsOrbit ↑Δ)
    (hcl : GalClosed ED Δ) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (hd1 : ED.d s₀ ≠ 0)
    (hii : ∀ Y, PolyKernelField T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃)
    (AF : ActiveForm ED Δ Dx s₀) (hG : OnePoleGrid ED s₀) (hR : RootChoicePinned AF) :
    ∃ w : 𝕂, w ∈ eigenField ED s₀ ∧ w ^ Δ.card = polyBar (X none) ∧ IsPinnedRoot ED Δ s₀ w ∧ ChartAtOne AF w := by
  obtain ⟨w, hwE, hw, hpin⟩ := exists_pinnedRoot horb hcl hs₀ hd1 hii hG
  exact ⟨w, hwE, hw, hpin, hR w hpin⟩

/-- **`PowerCoverNorm` from the two frozen statements** -/
theorem powerCoverNorm_of_grid {Δ : Finset (Fin ED.n)}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (horb : ED.IsOrbit ↑Δ)
    (hcl : GalClosed ED Δ) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (hd1 : ED.d s₀ ≠ 0)
    (hii : ∀ Y, PolyKernelField T Y →
      ED.lam s₀ (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ CzbarX m₁ m₂ m₃)
    (AF : ActiveForm ED Δ Dx s₀) (hG : OnePoleGrid ED s₀) (hR : RootChoice AF) : PowerCoverNorm AF :=
  powerCoverNorm_of AF (powerRootIn_of horb hcl hs₀ hd1 hii hG) hR

end Sep

end S45

end Circle
