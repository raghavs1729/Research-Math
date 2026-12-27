import P.S45.PolarAlg
import P.S45.TangentBFull
import P.Circle.PolarStatements
import P.S45.Separate

/-!
# S45/TangentE — B4.7 (d) (`TangentEInput`) from (a), (b) and the polar pair on `E`

Source: w2-a7.tex, `lem:w2-tangdiv` (c): "Near `z = 1` write `x_i = v_i + s t_i e_i`. A generic local positive section
`Y` is regular with reduction `Y₀`, `u_i(Y₀) = r_i g`, `g ≠ 0` (Lemma `lem:w2-polar`). By (b) at `s = 0`,
`Π(1, v + cY₀) = Π(1, v)` for all `c`. [Then the lowest-order argument, `PolarAlg.polar_alg`.]"
The coordinates are those of w2-a6.tex, eq. `(eq:w2-sz)`: `x_i = v_i + s t_i e_i` with **`v_i ∈ E_i`**.

**Statement finding (section 3, B3.14 `polarPair`, `P/Circle/PolarStatements.lean`).** `polarSub`
substitutes `x_a = v_a + s t_l e_l(a)` with `v` free in all of `D` (`|D|` free variables `v`), while the source's
`(eq:w2-sz)` has `v_i ∈ E_i` (zero list sums). With `v` free in `D` the substitution is not the source's chart, the
residue field `ℂ(v,t)` is not that of the source's lemma, and the argument of `lem:w2-tangdiv` (c) cannot be run (it
needs `Π(1,·)` at points `v ∈ E`). The corrected form used here, `PolarE`, substitutes `v = E y` (`y` free,
`E y = y − list means`), i.e. `v` generic in `E`, as in the source; it asks only for part (a) of `lem:w2-polar`, in
cleared form (see `PolarE`). `PolarE` is section 3's statement (owner: the section 3 / orbit argument), a named
hypothesis here.

Proved here: `tangentE_of : TangentGraphInput → ActiveGraphInput → PolarE → TangentEInput` (the source's proof of (c)
uses (b) with "only inactive `λ`", which rests on (a); hence the first two inputs).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

open PA

/-- the source's substitution `(eq:w2-sz)`: `z = 1 + s`, `x_a = v_a + s t_l e_l(a)` with `v = E y ∈ E` -/
def polarSubE : MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] MvPolynomial (SV m₁ m₂ m₃) ℂ :=
  aeval fun o => match o with
    | none => 1 + X none
    | some a => rename some (Eop yv a) + X none * X (some (Sum.inr (listOf a))) * C (eVec (listOf a) a)

/-- **the polar pair on `E`, part (a)** (source `lem:w2-polar` (a) in the coordinates `(eq:w2-sz)`; corrected form
of `polarPair` (i)–(ii), see the statement finding above). Named hypothesis (section 3).

For a positive plane `𝒰`: a section `W` of the `ℂ(s, y, t)`-span of the substituted polynomial fields of `𝒰`,
polynomial in `(s, y, t)` (a regular section multiplied by a denominator prime to `s`), whose list sums at `s = 0`
are `(t_l + γ_l/δ) · G` with `G ≠ 0` and `γ_l/δ` free of `t` (in the source: `r_l g` with `r_l = t_l + α_l(v)`; a
regular `Y` with `u_l(Y₀) = r_l g` gives such `W` after multiplying by the denominators of `Y`, `g` and the `α_l`). -/
def PolarE (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 ∧
    ∃ (k : ℕ) (Yj : Fin k → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      (∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yj j a)) ∈ 𝒰) ∧
      ∃ (φ : Fin k → Kst m₁ m₂ m₃) (W : Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ),
        (∀ a, algebraMap _ (Kst m₁ m₂ m₃) (W a) =
          ∑ j, φ j * algebraMap _ (Kst m₁ m₂ m₃) (polarSubE (Yj j a))) ∧
        ∃ (G : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) (δ : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
          (γ : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ), G ≠ 0 ∧ δ ≠ 0 ∧
          ∀ l, rename Sum.inl δ *
              ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), red0 (W a) =
            (rename Sum.inl δ * X (Sum.inr l) + rename Sum.inl (γ l)) * G

/-! ### Helpers -/

theorem ringHom_aeval {σ S T : Type*} [CommSemiring S] [Algebra ℂ S] [CommSemiring T] [Algebra ℂ T]
    (ψ : S →+* T) (hψ : ∀ c : ℂ, ψ (algebraMap ℂ S c) = algebraMap ℂ T c) (g : σ → S)
    (p : MvPolynomial σ ℂ) : ψ (aeval g p) = aeval (fun i => ψ (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_hom' {σ S T : Type*} [CommSemiring S] [Algebra ℂ S] [CommSemiring T] [Algebra ℂ T]
    (ψ : S →ₐ[ℂ] T) (f : σ → S) (p : MvPolynomial σ ℂ) :
    ψ (MvPolynomial.aeval f p) = MvPolynomial.aeval (fun i => ψ (f i)) p := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem red0_rename (q : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ) : red0 (rename some q) = q := by
  simp only [red0, aeval_rename]
  exact MvPolynomial.aeval_X_left_apply q

instance infinite_frac {σ : Type*} : Infinite (FractionRing (MvPolynomial σ ℂ)) :=
  Infinite.of_injective (algebraMap ℂ (FractionRing (MvPolynomial σ ℂ)))
    (algebraMap ℂ (FractionRing (MvPolynomial σ ℂ))).injective

theorem genE_eq (v : Idx m₁ m₂ m₃) :
    (genE v : Kx m₁ m₂ m₃) = algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) _ (Eop xv v) := by
  have hc : ∀ c : ℂ, algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃) (C c) =
      algebraMap ℂ (Kx m₁ m₂ m₃) c := fun c => by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  simp only [genE, Eop, Sop, xv, Pi.sub_apply, map_sub, genPt, lcard, Algebra.smul_def, map_mul,
    MvPolynomial.algebraMap_eq, hc, map_sum]
  rw [div_eq_mul_inv, mul_comm]
  congr 2
  simp

/-- `P(E x) = 0` generically gives `P(E y) = 0` in `ℂ[y,t]` -/
theorem aeval_Eop_yv_of_genE {P : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (h : aeval genE P = 0) :
    aeval (Eop yv) P = 0 := by
  have h1 : aeval (Eop xv) P = 0 := by
    have e : (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) =
        fun v => (IsScalarTower.toAlgHom ℂ (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)) (Eop xv v) := by
      funext v; rw [genE_eq]; rfl
    rw [e, ← aeval_hom] at h
    exact (IsFractionRing.injective _ (Kx m₁ m₂ m₃)) (by simpa using h)
  have h2 := congrArg (rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3)) h1
  rw [map_zero, aeval_hom] at h2
  have e2 : (fun i => rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3) (Eop xv i)) = Eop yv := by
    rw [Eop_map]; congr 1; funext b; simp [xv, yv]
  rw [e2] at h2
  exact h2

theorem alg_apply_eq_aeval {σ S : Type*} [CommSemiring S] [Algebra ℂ S] (ψ : MvPolynomial σ ℂ →ₐ[ℂ] S)
    (p : MvPolynomial σ ℂ) : ψ p = aeval (fun o => ψ (X o)) p := by
  conv_lhs => rw [← MvPolynomial.aeval_X_left_apply p]
  rw [aeval_hom']

/-- the generic point `x` -/
def xK : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun v => genPt (some v)

/-- step 1: `D(z, x + h) = D(z, x)` for `h` in the positive plane (from (b) with only inactive eigenforms) -/
theorem evalAt_add_eq {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n))
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (h𝒰H : 𝒰 ≤ Hgen T)
    (hact : ED.active 𝒰 = ↑Δ) (hxH : xK ∈ Hgen T) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (n : Fin ED.n → ℕ)
    (hn : ∀ h ∈ Hgen T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) = polyBar D * ∏ s, ED.lam s (toBar h) ^ n s)
    (hnΔ : ∀ s ∈ Δ, n s = 0) :
    ∀ h ∈ 𝒰, evalAtVec D (xK + h) = algebraMap _ (Kzx m₁ m₂ m₃) D := by
  intro h hh
  have e := hn _ (add_mem hxH (h𝒰H hh))
  have hprod : ∏ s, ED.lam s (toBar (xK + h)) ^ n s = 1 := by
    refine Finset.prod_eq_one fun s _ => ?_
    by_cases hs : n s = 0
    · rw [hs, pow_zero]
    · have hsΔ : s ∉ Δ := fun hm => hs (hnΔ s hm)
      have hz : ED.lam s (toBar h) = 0 := by
        by_contra hne
        have : s ∈ ED.active 𝒰 := ⟨h, hh, hne⟩
        rw [hact] at this
        exact hsΔ this
      have htb : toBar (xK + h) = toBar xK + toBar h := by
        funext a; simp [toBar]
      rw [htb, map_add, hz, add_zero]
      have := ED.at_x s
      rw [show (toBar xK : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) = toBar (fun v => genPt (some v)) from rfl, this,
        one_pow]
  rw [hprod, mul_one] at e
  exact (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).injective e

/-- `z ↦ z`, `x_a ↦ x_a + Σ_j c_j Y_j(a)` over `ℂ[z,x][c]` -/
def gvec {k : ℕ} (Yj : Fin k → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ZX m₁ m₂ m₃ → MvPolynomial (Fin k) (MvPolynomial (ZX m₁ m₂ m₃) ℂ) := fun o =>
  Option.elim o (MvPolynomial.C (X none)) (fun a => MvPolynomial.C (X (some a)) +
    ∑ j, MvPolynomial.X j * MvPolynomial.C (Yj j a))

/-- step 2: `D(z, x + Σ c_j Y_j) = D(z, x)` as polynomials in `c` -/
theorem aeval_gvec {k : ℕ} (Yj : Fin k → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (hYj : ∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yj j a)) ∈ 𝒰) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hS1 : ∀ h ∈ 𝒰, evalAtVec D (xK + h) = algebraMap _ (Kzx m₁ m₂ m₃) D) :
    aeval (gvec Yj) D = MvPolynomial.C D := by
  have hmap : MvPolynomial.map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) (aeval (gvec Yj) D) =
      MvPolynomial.map (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) (MvPolynomial.C D) := by
    refine MvPolynomial.funext fun c => ?_
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_C]
    rw [show MvPolynomial.eval₂ (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) c (aeval (gvec Yj) D) =
        (MvPolynomial.eval₂Hom (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)) c) (aeval (gvec Yj) D)
        from rfl,
      ringHom_aeval _ (fun c' => by rw [MvPolynomial.algebraMap_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, ← IsScalarTower.algebraMap_apply]) (gvec Yj) D]
    have hsum' : (∑ j, c j • fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Yj j a)) ∈ 𝒰 :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hYj j)
    rw [← hS1 _ hsum']
    unfold evalAtVec
    refine congrArg (fun f => aeval f D) (funext fun o => ?_)
    rcases o with _ | a
    · simp [gvec, genPt]
    · simp [gvec, xK, genPt, Finset.sum_apply, mul_comm]
  exact MvPolynomial.map_injective _ (IsFractionRing.injective _ (Kzx m₁ m₂ m₃)) hmap

/-- `D(z, x + c W) − D(z, x)` in `ℂ[s,y,t][c]` (after `polarSubE`) -/
def RRpoly (W : Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    Polynomial (MvPolynomial (SV m₁ m₂ m₃) ℂ) :=
  aeval (fun o => Option.elim o (Polynomial.C (polarSubE (X none)))
      (fun a => Polynomial.C (polarSubE (X (some a))) + Polynomial.X * Polynomial.C (W a))) D -
    Polynomial.C (polarSubE D)

/-- step 3: the identity extends to the `ℂ(s,y,t)`-span, hence `RRpoly = 0` -/
theorem RRpoly_eq_zero {k : ℕ} (Yj : Fin k → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (φ : Fin k → Kst m₁ m₂ m₃) (W : Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ)
    (hW : ∀ a, algebraMap _ (Kst m₁ m₂ m₃) (W a) = ∑ j, φ j * algebraMap _ (Kst m₁ m₂ m₃) (polarSubE (Yj j a)))
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hPI : aeval (gvec Yj) D = MvPolynomial.C D) :
    RRpoly W D = 0 := by
  let κ : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* Kst m₁ m₂ m₃ :=
    (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)).comp polarSubE.toRingHom
  have E3 : ∀ c : Kst m₁ m₂ m₃, aeval (fun o => Option.elim o (κ (X none)) (fun a => κ (X (some a)) +
      c * algebraMap _ (Kst m₁ m₂ m₃) (W a))) D = κ D := by
    intro c
    have h := congrArg (MvPolynomial.eval₂Hom κ (fun j => c * φ j)) hPI
    rw [ringHom_aeval _ (fun c' => by
      rw [MvPolynomial.algebraMap_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      simp only [κ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      rw [← IsScalarTower.algebraMap_apply]) (gvec Yj) D,
      MvPolynomial.eval₂Hom_C] at h
    rw [← h]
    refine congrArg (fun f => aeval f D) (funext fun o => ?_)
    rcases o with _ | a
    · simp [gvec]
    · simp only [gvec, Option.elim, map_add, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', hW a, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [κ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
  have hmap : Polynomial.map (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) (RRpoly W D) = 0 := by
    refine Polynomial.funext fun c => ?_
    rw [Polynomial.eval_map, Polynomial.eval_zero]
    rw [show Polynomial.eval₂ (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) c (RRpoly W D) =
        (Polynomial.eval₂RingHom (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) c) (RRpoly W D)
      from rfl]
    simp only [RRpoly, map_sub]
    rw [ringHom_aeval _ (fun c' => by rw [Polynomial.algebraMap_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, ← IsScalarTower.algebraMap_apply]) _ D]
    rw [show (Polynomial.eval₂RingHom (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) c)
        (Polynomial.C (polarSubE D)) = κ D by simp [κ]]
    have e : (fun o => (Polynomial.eval₂RingHom (algebraMap (MvPolynomial (SV m₁ m₂ m₃) ℂ) (Kst m₁ m₂ m₃)) c)
        (Option.elim o (Polynomial.C (polarSubE (X none)))
          (fun a => Polynomial.C (polarSubE (X (some a))) + Polynomial.X * Polynomial.C (W a)))) =
        fun o => Option.elim o (κ (X none)) (fun a => κ (X (some a)) + c * algebraMap _ (Kst m₁ m₂ m₃) (W a)) := by
      funext o; rcases o with _ | a <;> simp [κ] <;> ring
    rw [e, sub_eq_zero]
    exact E3 c
  exact Polynomial.map_injective _ (IsFractionRing.injective _ (Kst m₁ m₂ m₃))
    (by rw [hmap, Polynomial.map_zero])

theorem red0_X_none : red0 (X none : MvPolynomial (SV m₁ m₂ m₃) ℂ) = 0 := by simp [red0]

theorem red0_polarSubE_some (a : Idx m₁ m₂ m₃) :
    red0 (polarSubE (X (some a) : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) = Eop yv a := by
  simp only [polarSubE, aeval_X, map_add, map_mul, red0_rename, red0_X_none, zero_mul, add_zero]

theorem red0_polarSubE_none : red0 (polarSubE (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) = 1 := by
  simp only [polarSubE, aeval_X, map_add, map_one, red0_X_none, add_zero]

theorem red0_polarSubE (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    red0 (polarSubE D) = aeval (Eop yv) (atOne D) := by
  rw [show red0 (polarSubE D) = (red0.comp polarSubE) D from rfl, alg_apply_eq_aeval (red0.comp polarSubE) D,
    atOne, aeval_hom']
  refine congrArg (fun f => aeval f D) (funext fun o => ?_)
  rcases o with _ | a
  · simp only [AlgHom.comp_apply, red0_polarSubE_none, Option.elim, map_one]
  · simp only [AlgHom.comp_apply, red0_polarSubE_some, Option.elim, MvPolynomial.aeval_X]

/-- step 4: reduction at `s = 0`: `P(v + c Z) = P(v)` with `P = D(1,·)`, `Z = W|_{s=0}` -/
theorem reduce_RR (W : Idx m₁ m₂ m₃ → MvPolynomial (SV m₁ m₂ m₃) ℂ) (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hRR : RRpoly W D = 0) (hE : aeval (Eop yv) (atOne D) = 0) :
    aeval (fun a => Polynomial.C (Eop yv a) + Polynomial.X * Polynomial.C (red0 (W a))) (atOne D) = 0 := by
  have h5 := congrArg ((Polynomial.mapAlgHom (red0 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))).restrictScalars ℂ) hRR
  simp only [RRpoly, map_sub, map_zero, aeval_hom'] at h5
  rw [atOne, aeval_hom']
  have hC : ((Polynomial.mapAlgHom (red0 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))).restrictScalars ℂ)
      (Polynomial.C (polarSubE D)) = 0 := by
    simp only [AlgHom.coe_restrictScalars', Polynomial.coe_mapAlgHom, Polynomial.map_C]
    change Polynomial.C (red0 (polarSubE D)) = 0
    rw [red0_polarSubE, hE, Polynomial.C_0]
  rw [hC, sub_zero] at h5
  rw [← h5]
  refine congrArg (fun f => aeval f D) (funext fun o => ?_)
  rcases o with _ | a
  · simp only [Option.elim, map_one, AlgHom.coe_restrictScalars', Polynomial.coe_mapAlgHom, Polynomial.map_C]
    change (1 : Polynomial (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ)) = Polynomial.C (red0 (polarSubE (X none)))
    rw [red0_polarSubE_none, Polynomial.C_1]
  · simp only [Option.elim, MvPolynomial.aeval_X, AlgHom.coe_restrictScalars', Polynomial.coe_mapAlgHom,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
    change _ = Polynomial.C (red0 (polarSubE (X (some a)))) + Polynomial.X * Polynomial.C (red0 (W a))
    rw [red0_polarSubE_some]

/-! ### The deduction -/

/-- **B4.7 (d) (`TangentEInput`) from (a), the graph input of (b), and the polar pair on `E`** -/
theorem tangentE_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ) :
    TangentEInput MM S3 ED Δ := by
  intro D hD hDp hDx htan h0
  obtain ⟨-, n, hn⟩ := tangent_b_planner MM S3 ED Δ hΔ D hD hDx htan
  have hnΔ : ∀ s ∈ Δ, n s = 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨pt, hpt, hne⟩ := hA D hD hDp hDx htan
    exact hne (hL D n hn hc pt hpt)
  obtain ⟨𝒰, h𝒰, k, Yj, hYj, φ, W, hW, G, δ, γ, hG, hδ, hsum⟩ := hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h𝒰H, hact⟩ := h𝒰
  have hS1 := evalAt_add_eq ED Δ 𝒰 h𝒰H hact (x_mem_Hgen MM.T) D n hn hnΔ
  have hPI := aeval_gvec Yj 𝒰 hYj D hS1
  have hRR := RRpoly_eq_zero Yj φ W hW D hPI
  have hE := aeval_Eop_yv_of_genE h0
  exact polar_alg (atOne D) (atOne_ne_zero hDp) hE (fun a => red0 (W a)) G hG δ hδ γ hsum
    (reduce_RR W D hRR hE)

/-- **B4.7, `tangentDivisor`, word for word**, from `TangentGraphInput`, `ActiveGraphInput` and the
polar pair on `E` (`PolarE`, section 3) -/
theorem tangentDivisor_polar (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (hA : TangentGraphInput MM S3 ED Δ) (hL : ActiveGraphInput MM S3 ED Δ) (hP : PolarE MM S3 ED Δ)
    (D : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hD : Irreducible D) (hDp : LaurentPrimitive D)
    (hDx : ∃ a, some a ∈ D.vars)
    (htan : ∀ v : Valuation (Kbar m₁ m₂ m₃) Γq, IsPadicExt D v →
      ∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1) :
    (∃ pt ∈ S3.G.graphPoints MM.T, evalZX pt D ≠ 0) ∧
    (∃ n : Fin ED.n → ℕ, (∀ s ∈ Δ, n s = 0) ∧ ∀ h ∈ Hgen MM.T,
      algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec D h) =
        polyBar D * ∏ s, ED.lam s (toBar h) ^ n s) ∧
    (∀ 𝒰, PosPlaneAt MM S3 ED Δ 𝒰 → ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 → ∀ c : ℂ,
      aeval (fun o => Option.elim o (X none) (fun a => X (some a) + C c * Y a)) D = D) ∧
    aeval genE (atOne D) ≠ 0 :=
  tangentDivisor_planner MM S3 ED Δ hΔ hA hL (tangentE_of MM S3 ED Δ hΔ hA hL hP) D hD hDp hDx htan

end S45

end Circle
