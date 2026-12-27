import P.S3.FocalProductProof

/-!
# QC/Resp — the focal chart and its product structure for a response that is not yet separated

At a quarter model the separation of the scalar response is not available beforehand (the grid proof of
B2.10 needs `1/4 < a`); in the source (`w2-a6.tex`, Lemmas `lem:w2-response`, `lem:w2-graph`,
`lem:w2-product`, read at `a = 1/4` as (I8) of `w3-setup.tex` says) the chart is built for the rational
response `F` first, and the product structure (from `b_D ≤ b_E`) then *proves* that `F` separates.

The section 3 block proves the chart (B3.1) and the product structure
(B3.3–B3.4) for a `SeparatedResponse`. The separation of the response is used there in exactly one place:
the case `t = 0` of `focalProduct_proof` (`F_congr`). Here:

* `Resp` — a rational response `F_l = num_l / den_l` with no separation or homogeneity condition;
  `IsLineR`, `IsFocalChartR` — `IsLineResponse` and `IsFocalChart` with `Resp` in place of
  `SeparatedResponse` (same formulas).
* `contDiffAt_F_r`, `lineResponse_slice_r`, `Phi_zero_generic_r`, `continuousAt_F_r`, `Phi_zero_eq_F_r`,
  `focalChart_at_r` — copies of the section 3 block's proofs, text unchanged except the type names.
* `focalProduct_proof_r` — the product structure for a trio with `2r ≤ 2k + 2` and `b_D ≤ b_E`
  (no matched minimum); the case `t = 0` is now proved by continuity in `t` from the case `t ≠ 0`
  (the source's "by continuity this also holds at `t = 0`"), so no separation of `F` is used.
-/

open Matrix Module MvPolynomial Circle Fuchs Filter Topology

noncomputable section

namespace S3

variable {m₁ m₂ m₃ : ℕ}

/-- a rational response `F_l = num_l / den_l`, not assumed separated -/
structure Resp (m₁ m₂ m₃ : ℕ) where
  num : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ
  den : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ

namespace Resp

variable (Rsp : Resp m₁ m₂ m₃)

/-- `F_l(v)` -/
def F (l : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ) : ℂ := eval v (Rsp.num l) / eval v (Rsp.den l)

/-- the separated response as a `Resp` -/
def ofSep (R : SeparatedResponse m₁ m₂ m₃) : Resp m₁ m₂ m₃ := ⟨R.num, R.den⟩

end Resp

/-- `IsLineResponse` for a `Resp` -/
def IsLineR (T : Trio m₁ m₂ m₃) (Rsp : Resp m₁ m₂ m₃) : Prop :=
  Generically (σ := Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) (K := ℂ) fun xp =>
    let v := projE' (fun a => xp (Sum.inl a))
    let p := fun a => xp (Sum.inr a)
    (∀ l, eval v (Rsp.den l) ≠ 0) ∧
    Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) v + contract Jform p))) =
      Submodule.span ℂ {fun l => listSum l p + Rsp.F l v}

/-- `IsFocalChart` for a `Resp` -/
def IsFocalChartR (T : Trio m₁ m₂ m₃) (Rsp : Resp m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) : Prop :=
  G.v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧ 0 < G.ε ∧ 0 < G.ρ ∧
  DifferentiableOn ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
    (Metric.ball 0 G.ε ×ˢ Metric.ball G.v₀ G.ρ) ∧
  (∀ v, ‖v - G.v₀‖ < G.ρ → ∀ l, G.p 0 v l = -Rsp.F l v) ∧
  (∀ t v, 0 < ‖t‖ → ‖t‖ < G.ε → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      ‖v - G.v₀‖ < G.ρ → (T.Lt t (G.y t v)).rank = twoK T) ∧
  ∃ δ > 0, ∀ t y', 0 < ‖t‖ → ‖t‖ < G.ε → ‖y' - G.v₀‖ < δ → (T.Lt t y').rank ≤ twoK T →
      ∃ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), ‖v - G.v₀‖ < G.ρ ∧ y' = G.y t v

theorem isLineR_ofSep (T : Trio m₁ m₂ m₃) (R : SeparatedResponse m₁ m₂ m₃) :
    IsLineR T (Resp.ofSep R) ↔ IsLineResponse T R := Iff.rfl

theorem isFocalChartR_ofSep (T : Trio m₁ m₂ m₃) (R : SeparatedResponse m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) :
    IsFocalChartR T (Resp.ofSep R) G ↔ IsFocalChart T R G := Iff.rfl

variable (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃)

theorem contDiffAt_F_r (Rsp : Resp m₁ m₂ m₃) (n : WithTop ℕ∞) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : ∀ l, eval v (Rsp.den l) ≠ 0) : ContDiffAt ℂ n (fun w l => Rsp.F l w) v := by
  rw [contDiffAt_pi]
  intro l
  exact ((contDiff_eval n _).contDiffAt).div ((contDiff_eval n _).contDiffAt) (hv l)

/-! ### the fixed-point map -/

variable {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J)

/-- **the line property on the slice** `p = e p₃`, generically in `x` -/
theorem lineResponse_slice_r (T : Trio m₁ m₂ m₃) (Rsp : Resp m₁ m₂ m₃)
    (hR : IsLineR T Rsp) (hn : Nonempty3 m₁ m₂ m₃) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ ∀ x, eval x c ≠ 0 →
      ∃ q₃ : MvPolynomial (Fin 3) ℂ, q₃ ≠ 0 ∧ ∀ p₃, eval p₃ q₃ ≠ 0 →
        (∀ l, eval (projE' x) (Rsp.den l) ≠ 0) ∧
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (projE' x) +
            contract (Jform (F := ℂ)) (eOf p₃)))) =
        Submodule.span ℂ {fun l => p₃ l + Rsp.F l (projE' x)} := by
  classical
  obtain ⟨q, hq, hQ⟩ := hR
  set q₁ := rename Sum.swap q
  have hq₁ : q₁ ≠ 0 := fun h => hq (rename_injective _ Sum.swap_injective (by
    rw [map_zero]; exact h))
  have hq₁e : ∀ p x, eval (Sum.elim p x) q₁ = eval (Sum.elim x p) q := fun p x => by
    rw [eval_rename]
    have : (Sum.elim p x) ∘ Sum.swap = Sum.elim x p := by
      funext i; rcases i with i | i <;> rfl
    rw [this]
  obtain ⟨c, hc, hcs⟩ := exists_slice hq₁
  refine ⟨c, hc, fun x hx => ?_⟩
  obtain ⟨q', hq', hq'e⟩ := hcs x hx
  set Zv : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun b =>
    if IsRep hn b then X (Sum.inr (listOf b)) else X (Sum.inl b)
  set φ : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ := fun a =>
    ∑ b, MvPolynomial.C (Bm hn a b) * Zv b
  have hφ : ∀ y p₃ a, eval (Sum.elim y p₃) (φ a) = (Bm hn *ᵥ zvec hn y p₃) a := by
    intro y p₃ a
    simp only [φ, Zv, map_sum, map_mul, eval_C, mulVec, dotProduct, zvec]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : IsRep hn b <;> simp [hb]
  set Q₂ := aeval φ q'
  have hQ₂ : Q₂ ≠ 0 := aeval_ne_zero φ hq' fun p => by
    set zv := (1 + Nmat hn) *ᵥ p
    refine ⟨Sum.elim zv (fun l => zv (rep hn l)), fun a => ?_⟩
    have hz : zvec hn zv (fun l => zv (rep hn l)) = zv := funext fun b => by
      by_cases hb : IsRep hn b
      · simp only [zvec, if_pos hb]; exact congrArg zv hb.symm
      · simp [zvec, hb]
    rw [hφ, hz, mulVec_mulVec, Bm_mul_inv, one_mulVec]
  obtain ⟨c₃, hc₃, hc₃s⟩ := exists_slice hQ₂
  refine ⟨c₃, hc₃, fun p₃ hp₃ => ?_⟩
  obtain ⟨q'', hq'', hq''e⟩ := hc₃s p₃ hp₃
  obtain ⟨y, hy⟩ := exists_eval_ne_zero hq''
  set pf := Bm hn *ᵥ zvec hn y p₃
  have hqp : eval (Sum.elim x pf) q ≠ 0 := by
    rw [← hq₁e, ← hq'e]
    have : eval pf q' = eval y q'' := by
      rw [hq''e, eval_aeval']
      have : (fun a => eval (Sum.elim y p₃) (φ a)) = pf := funext fun a => hφ y p₃ a
      rw [this]
    rw [this]; exact hy
  obtain ⟨hden, hline⟩ := hQ _ hqp
  simp only [Sum.elim_inl, Sum.elim_inr] at hden hline
  have hls : (fun l => listSum l pf) = p₃ := funext fun l => by
    rw [listSum_Bm, zvec_rep]
  have hJ : contract (Jform (F := ℂ)) pf = contract (Jform (F := ℂ)) (eOf p₃) := by
    rw [contract_Jform_eOf hn, hls]
  refine ⟨hden, ?_⟩
  have hx : (fun a => x a) = x := rfl
  rw [← hJ]
  convert hline using 3
  funext l; rw [← congrFun hls l]

/-- generic step -/
theorem Phi_zero_generic_r (Rsp : Resp m₁ m₂ m₃) {J : Finset (Idx m₁ m₂ m₃)}
    (hJ : AvoidsRep hn J) (hcard : J.card = twoK T) (x : Idx m₁ m₂ m₃ → ℂ)
    (hA : (blkA J (Nm T hn 0 (projE' x) 0)).det ≠ 0) {q₃ : MvPolynomial (Fin 3) ℂ} (hq₃ : q₃ ≠ 0)
    (hline : ∀ p₃, eval p₃ q₃ ≠ 0 →
        Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
          (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (projE' x) +
            contract (Jform (F := ℂ)) (eOf p₃)))) =
        Submodule.span ℂ {fun l => p₃ l + Rsp.F l (projE' x)}) :
    Phi T hn 0 (projE' x) 0 hJ = fun l => Rsp.F l (projE' x) := by
  set w := projE' x
  set S₀ := schurRes J (Nm T hn 0 w 0)
  have hA' : IsUnit (blkA J (Nm T hn 0 w 0)).det := Ne.isUnit hA
  have hinj : Function.Injective (rJ hn hJ) := fun i j h => rep_injective hn (congrArg Subtype.val h)
  have hEE : ∀ a b, a ∉ Set.range (rJ hn hJ) → b ∉ Set.range (rJ hn hJ) → S₀ a b = 0 := by
    intro a b ha hb
    have hna : ¬ IsRep hn a.1 := fun h => ha ⟨_, (eq_rJ_of_isRep hn hJ a h).symm⟩
    have hnb : ¬ IsRep hn b.1 := fun h => hb ⟨_, (eq_rJ_of_isRep hn hJ b h).symm⟩
    refine schurRes_eq_zero_of_rank J _ hA' (fun a => ¬ IsRep hn a) hJ ?_ a b hna hnb
    rw [hcard]; exact rank_NR_le_twoK T hn (projE'_mem x)
  have hres : ∀ p, S₀ + Matrix.of (fun a b : {a // a ∉ J} =>
      ∑ i, ∑ j, (if a = rJ hn hJ i ∧ b = rJ hn hJ j then Xp p i j else 0)) = resM T hn J 0 w p := by
    intro p
    rw [resM_eq T hn hJ, zero_smul, Xad_submatrix hn hJ]
  obtain ⟨-, hrep⟩ := line_residual' (rJ hn hJ) hinj S₀
    (fun a b => schurRes_skew J _ (Nm_skew T hn 0 w 0) a b) hEE
    (fun l => Rsp.F l w) hq₃ (fun p hp c => by
      rw [hres p, ker_resM_iff T hn hJ 0 w p (by rwa [zero_smul]) c, M_zero, hline p hp]
      rfl)
  exact Phi_eq_of_Xp T hn hJ 0 w 0 _ hrep

theorem continuousAt_F_r (Rsp : Resp m₁ m₂ m₃) (l : Fin 3) {v : Idx m₁ m₂ m₃ → ℂ}
    (hv : eval v (Rsp.den l) ≠ 0) : ContinuousAt (Rsp.F l) v :=
  ((MvPolynomial.continuous_eval _).continuousAt).div
    ((MvPolynomial.continuous_eval _).continuousAt) hv

/-- **`Φ(0, v, 0) = F(v)`** on `E`, off the singular set -/
theorem Phi_zero_eq_F_r (Rsp : Resp m₁ m₂ m₃) (hR : IsLineR T Rsp)
    {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {c₁ : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hc₁ : c₁ ≠ 0)
    (hc₁A : ∀ x, eval x c₁ ≠ 0 → (blkA J (Nm T hn 0 (projE' x) 0)).det ≠ 0) :
    ∃ c : MvPolynomial (Idx m₁ m₂ m₃) ℂ, c ≠ 0 ∧ (∀ x, eval x c ≠ 0 → ∀ l, eval (projE' x) (Rsp.den l) ≠ 0) ∧
      ∀ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), (blkA J (Nm T hn 0 v 0)).det ≠ 0 →
        (∀ l, eval v (Rsp.den l) ≠ 0) → Phi T hn 0 v 0 hJ = fun l => Rsp.F l v := by
  obtain ⟨c, hc, hcx⟩ := lineResponse_slice_r T Rsp hR hn
  have hgen : ∀ x, eval x c ≠ 0 → eval x c₁ ≠ 0 →
      Phi T hn 0 (projE' x) 0 hJ = fun l => Rsp.F l (projE' x) := by
    intro x hx hx₁
    obtain ⟨q₃, hq₃, h⟩ := hcx x hx
    exact Phi_zero_generic_r T hn Rsp hJ hcard x (hc₁A x hx₁) hq₃ fun p₃ hp => (h p₃ hp).2
  have hden : ∀ x, eval x c ≠ 0 → ∀ l, eval (projE' x) (Rsp.den l) ≠ 0 := by
    intro x hx
    obtain ⟨q₃, hq₃, h⟩ := hcx x hx
    obtain ⟨p₃, hp₃⟩ := exists_eval_ne_zero hq₃
    exact (h p₃ hp₃).1
  refine ⟨c, hc, hden, fun v hv hA hd => ?_⟩
  -- density
  have hS : Dense {x : Idx m₁ m₂ m₃ → ℂ | eval x (c * c₁) ≠ 0} := dense_eval_ne_zero (mul_ne_zero hc hc₁)
  set h : (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ := fun x =>
    Phi T hn 0 (projE' x) 0 hJ - fun l => Rsp.F l (projE' x)
  have hpv : projE' v = v := projE'_of_mem hv
  have hcont : ContinuousAt h v := by
    refine ContinuousAt.sub ?_ (continuousAt_pi.mpr fun l => ?_)
    · have h1 := (contDiffAt_Phi T hn hJ 0 ((0 : ℂ), v, (0 : Fin 3 → ℂ)) hA).continuousAt
      refine ContinuousAt.comp (g := fun y : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
        Phi T hn y.1 y.2.1 y.2.2 hJ) (f := fun x => ((0 : ℂ), projE' x, (0 : Fin 3 → ℂ))) ?_ ?_
      · simpa [hpv] using h1
      · exact (continuous_const.prodMk (continuous_projE'.prodMk continuous_const)).continuousAt
    · refine ContinuousAt.comp (g := Rsp.F l) ?_ continuous_projE'.continuousAt
      rw [hpv]; exact continuousAt_F_r Rsp l (hd l)
  by_contra hne
  have h0 : h v ≠ 0 := by
    intro h0; apply hne
    have := sub_eq_zero.mp h0
    simpa [h, hpv] using this
  obtain ⟨x, hx, hxS⟩ := hS.inter_nhds_nonempty (hcont.eventually_ne h0)
  apply hxS
  rw [Set.mem_setOf_eq, eval_mul] at hx
  simp only [h, hgen x (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx), sub_self]

/-- **a focal chart at a good base point** -/
theorem focalChart_at_r (Rsp : Resp m₁ m₂ m₃) (hbound : twoR T ≤ twoK T + 2)
    {J : Finset (Idx m₁ m₂ m₃)} (hJ : AvoidsRep hn J) (hcard : J.card = twoK T)
    {v₀ : Idx m₁ m₂ m₃ → ℂ} (hv₀ : v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hA₀ : (blkA J (Nm T hn 0 v₀ 0)).det ≠ 0) (hden₀ : ∀ l, eval v₀ (Rsp.den l) ≠ 0)
    (hΦ : ∀ v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), (blkA J (Nm T hn 0 v 0)).det ≠ 0 →
      (∀ l, eval v (Rsp.den l) ≠ 0) → Phi T hn 0 v 0 hJ = fun l => Rsp.F l v) :
    ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = v₀ ∧ IsFocalChartR T Rsp G := by
  set Fv : (Idx m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ := fun w l => Rsp.F l w
  have hpv₀ : piE v₀ = v₀ := piE_of_mem hv₀
  have hΦ₀ : Phi T hn 0 v₀ 0 hJ = Fv v₀ := hΦ v₀ hv₀ hA₀ hden₀
  obtain ⟨ψ, U, hUo, hu₀U, hU1, hU2, hU3, hψ0, hψev⟩ := exists_implicit T hn hJ Fv hv₀ hA₀ hΦ₀
  -- conditions near `(0, v₀)`
  have hcpi : Continuous (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => piE z.2) := piE.continuous.comp continuous_snd
  have hE2 : ∀ᶠ z in 𝓝 ((0 : ℂ), v₀), ∀ l, eval z.2 (Rsp.den l) ≠ 0 ∧ eval (piE z.2) (Rsp.den l) ≠ 0 := by
    rw [eventually_all]
    intro l
    refine Eventually.and ?_ ?_
    · exact ((MvPolynomial.continuous_eval _).comp continuous_snd).continuousAt.eventually_ne (hden₀ l)
    · refine ((MvPolynomial.continuous_eval _).comp hcpi).continuousAt.eventually_ne ?_
      simpa [hpv₀] using hden₀ l
  have hE3 : ∀ᶠ z in 𝓝 ((0 : ℂ), v₀), (blkA J (Nm T hn 0 (piE z.2) 0)).det ≠ 0 := by
    have hc : Continuous (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (blkA J (Nm T hn 0 (piE z.2) 0)).det) := by
      have h := Continuous.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
        (blkA J (Nm T hn x.1 x.2.1 x.2.2)).det)
        (f := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => ((0 : ℂ), piE z.2, (0 : Fin 3 → ℂ)))
        (continuous_blkA_det T hn J) (continuous_const.prodMk (hcpi.prodMk continuous_const))
      exact h
    refine hc.continuousAt.eventually_ne ?_
    simpa [hpv₀] using hA₀
  -- locality data in the variables `(t, y')`
  have hLc : Continuous (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z.1, piE z.2, uL z.2)) :=
    continuous_fst.prodMk (hcpi.prodMk (continuous_uL.comp continuous_snd))
  have huv₀ : uL v₀ = 0 := funext fun l => (Submodule.mem_iInf _).mp hv₀ l
  have hE4 : ∀ᶠ z in 𝓝 ((0 : ℂ), v₀), (blkA J (Nm T hn z.1 (piE z.2) (uL z.2))).det ≠ 0 ∧
      ((z.1, piE z.2), -Phi T hn z.1 (piE z.2) (uL z.2) hJ) ∈ U := by
    refine Eventually.and ?_ ?_
    · have hc : Continuous (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
          (blkA J (Nm T hn z.1 (piE z.2) (uL z.2))).det) := by
        have h := Continuous.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
          (blkA J (Nm T hn x.1 x.2.1 x.2.2)).det)
          (f := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z.1, piE z.2, uL z.2)) (continuous_blkA_det T hn J) hLc
        exact h
      refine hc.continuousAt.eventually_ne ?_
      simpa [hpv₀, huv₀] using hA₀
    · have hΦc : ContinuousAt (fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
          Phi T hn x.1 x.2.1 x.2.2 hJ) ((0 : ℂ), v₀, (0 : Fin 3 → ℂ)) :=
        (contDiffAt_Phi T hn hJ 0 ((0 : ℂ), v₀, (0 : Fin 3 → ℂ)) hA₀).continuousAt
      have hΦc' : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => Phi T hn z.1 (piE z.2) (uL z.2) hJ)
          ((0 : ℂ), v₀) := by
        have h := ContinuousAt.comp (g := fun x : ℂ × (Idx m₁ m₂ m₃ → ℂ) × (Fin 3 → ℂ) =>
          Phi T hn x.1 x.2.1 x.2.2 hJ) (f := fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) => (z.1, piE z.2, uL z.2))
          (x := ((0 : ℂ), v₀)) (by simpa [hpv₀, huv₀] using hΦc) hLc.continuousAt
        exact h
      have hc : ContinuousAt (fun z : ℂ × (Idx m₁ m₂ m₃ → ℂ) =>
          ((z.1, piE z.2), -Phi T hn z.1 (piE z.2) (uL z.2) hJ)) ((0 : ℂ), v₀) :=
        (continuous_fst.prodMk hcpi).continuousAt.prodMk hΦc'.neg
      refine hc.preimage_mem_nhds (hUo.mem_nhds ?_)
      simpa [hpv₀, huv₀, hΦ₀] using hu₀U
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.mp ((hψev.and hE2).and (hE3.and hE4))
  have hbox : ∀ t v, ‖t‖ < r → ‖v - v₀‖ < r → dist (t, v) ((0 : ℂ), v₀) < r := by
    intro t v ht hv
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]
    exact ⟨ht, hv⟩
  -- `δ`
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, δ ≤ r ∧ ∀ y : Idx m₁ m₂ m₃ → ℂ, ‖y - v₀‖ < δ → ‖piE y - v₀‖ < r := by
    have hc : ContinuousAt (piE : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] _) v₀ := piE.continuous.continuousAt
    obtain ⟨δ', hδ', h'⟩ := Metric.eventually_nhds_iff.mp
      (hc.preimage_mem_nhds (Metric.ball_mem_nhds (piE v₀) hr))
    refine ⟨min δ' r, lt_min hδ' hr, min_le_right _ _, fun y hy => ?_⟩
    have := h' (show dist y v₀ < δ' by rw [dist_eq_norm]; exact hy.trans_le (min_le_left _ _))
    rw [Metric.mem_ball, dist_eq_norm, hpv₀] at this
    exact this
  -- the chart
  set G : FocalChart m₁ m₂ m₃ :=
    { v₀ := v₀, ε := r, ρ := r, p := fun t v => ψ (t, v) + (Fv (piE v) - Fv v) }
  have hGp_E : ∀ t v, v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → G.p t v = ψ (t, v) := by
    intro t v hv
    show ψ (t, v) + (Fv (piE v) - Fv v) = ψ (t, v)
    rw [piE_of_mem hv, sub_self, add_zero]
  have hGy : ∀ t v, G.y t v = v + t • eOf (G.p t v) := fun t v => rfl
  refine ⟨G, rfl, hv₀, hr, hr, ?_, ?_, ?_, δ, hδ, ?_⟩
  · -- holomorphy
    intro tv htv
    obtain ⟨ht, hv⟩ := htv
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [Metric.mem_ball, dist_eq_norm] at hv
    obtain ⟨⟨⟨-, -, hdψ⟩, hd⟩, -⟩ := hall (hbox tv.1 tv.2 ht hv)
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : DifferentiableAt ℂ (fun w => Fv (piE w)) tv.2 :=
      ((contDiffAt_F_r Rsp 1 fun l => (hd l).2).differentiableAt one_ne_zero).comp tv.2
        piE.differentiableAt
    have h2 : DifferentiableAt ℂ Fv tv.2 :=
      (contDiffAt_F_r Rsp 1 fun l => (hd l).1).differentiableAt one_ne_zero
    exact hdψ.add ((h1.comp tv differentiableAt_snd).sub (h2.comp tv differentiableAt_snd))
  · -- `p(0, v) = −F(v)`
    intro v hv l
    obtain ⟨⟨⟨-, hg, -⟩, hd⟩, hA, -⟩ := hall (hbox 0 v (by simpa using hr) hv)
    have hψ : ψ ((0 : ℂ), v) = -Fv (piE v) := by
      have : ψ ((0 : ℂ), v) + Phi T hn 0 (piE v) 0 hJ = 0 := by
        simpa [gfun] using hg
      rw [hΦ (piE v) (piE_mem hn v) hA fun l => (hd l).2] at this
      exact eq_neg_of_add_eq_zero_left this
    show (ψ ((0 : ℂ), v) + (Fv (piE v) - Fv v)) l = -Rsp.F l v
    rw [hψ]
    simp only [Fv, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    ring
  · -- rank `2k` on the graph
    intro t v ht0 htr hv hvr
    obtain ⟨⟨⟨hyU, hg, -⟩, -⟩, -⟩ := hall (hbox t v htr hvr)
    have ht : t ≠ 0 := norm_pos_iff.mp ht0
    have hpv : piE v = v := piE_of_mem hv
    have hdet : (blkA J (Nm T hn t v (t • ψ (t, v)))).det ≠ 0 := by
      have := hU1 _ hyU; simpa [hpv] using this
    rw [hGy, hGp_E t v hv, rank_Lt_eq_card_add T hn hJ ht hv _ hdet,
      resM_eq_zero_on_graph T hn hJ hbound hcard hUo hU1 hU2 ht hv hyU hg, rank_zero, add_zero, hcard]
  · -- locality
    intro t y' ht0 htr hy'δ hrank
    have ht : t ≠ 0 := norm_pos_iff.mp ht0
    obtain ⟨-, -, hA, hU⟩ := hall (hbox t y' htr (hy'δ.trans_le hδr.1))
    dsimp only at hA hU
    obtain ⟨v, hvdef⟩ : ∃ v, v = piE y' := ⟨_, rfl⟩
    obtain ⟨s, hsdef⟩ : ∃ s, s = uL y' := ⟨_, rfl⟩
    obtain ⟨p, hpdef⟩ : ∃ p, p = t⁻¹ • s := ⟨_, rfl⟩
    rw [← hvdef, ← hsdef] at hA hU
    have hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := hvdef ▸ piE_mem hn y'
    have hpv : piE v = v := piE_of_mem hv
    have hts : t • p = s := by rw [hpdef, smul_smul, mul_inv_cancel₀ ht, one_smul]
    have hy' : y' = v + t • eOf p := by
      rw [hvdef, hpdef, hsdef]; exact eq_piE_add ht y'
    have hA' : (blkA J (Nm T hn t v (t • p))).det ≠ 0 := by rw [hts]; exact hA
    -- the residual vanishes
    have hres : resM T hn J t v p = 0 := by
      have h1 := rank_Lt_eq_card_add T hn hJ ht hv p hA'
      rw [← hy'] at h1
      rw [← rank_eq_zero_iff']
      omega
    have hp : p + Phi T hn t v s hJ = 0 := by
      refine (Xp_eq_zero_iff _).mp fun i j => ?_
      have := congrFun (congrFun hres (rJ hn hJ i)) (rJ hn hJ j)
      rwa [resM_rep T hn hJ, hts] at this
    have hpU : ((t, v), p) ∈ U := by
      have : p = -Phi T hn t v s hJ := eq_neg_of_add_eq_zero_left hp
      rw [this]; exact hU
    have hg : gfun T hn hJ ((t, v), p) = 0 := by
      show p + Phi T hn t (piE v) (t • p) hJ = 0
      rw [hpv, hts, hp]
    have hψ : ψ (t, v) = p := hU3 _ hpU hg
    refine ⟨v, hv, hvdef ▸ hδr.2 y' hy'δ, ?_⟩
    rw [hGy, hGp_E t v hv, hψ]
    exact hy'

include hn in
/-- **B3.3–B3.4**: the product structure of every focal chart -/
theorem focalProduct_proof_r (hbound : twoR T ≤ twoK T + 2)
    (Rsp : Resp m₁ m₂ m₃) (hb4 : bDs T ≤ bEs T)
    (G : FocalChart m₁ m₂ m₃) (hG : IsFocalChartR T Rsp G) : FocalProduct G := by
  obtain ⟨hv₀, hε, hρ, hhol, hp0, hrk, -⟩ := hG
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := exists_generic_J T hn
  obtain ⟨f, hf, hfA⟩ := exists_bE_minor hn T hJ hcard hc₁ hc₁A
  -- a generic point of `E` in the chart
  obtain ⟨x, hx1, hx2, hxv⟩ : ∃ x, MvPolynomial.eval x c₁ ≠ 0 ∧ MvPolynomial.eval x f ≠ 0 ∧
      ‖projE' x - G.v₀‖ < G.ρ := by
    have hd := dense_eval_ne_zero (mul_ne_zero hc₁ hf)
    have hc : Continuous (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) := by
      have : (fun x : Idx m₁ m₂ m₃ → ℂ => projE' x) = fun x => projZ ℂ *ᵥ x := funext projE'_eq_projZ
      rw [this]; exact continuous_const.matrix_mulVec continuous_id
    have ho : IsOpen {x : Idx m₁ m₂ m₃ → ℂ | ‖projE' x - G.v₀‖ < G.ρ} :=
      isOpen_lt (hc.sub continuous_const).norm continuous_const
    obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty _ ho ⟨G.v₀, by simpa [projE'_of_mem hv₀] using hρ⟩
    rw [Set.mem_ofPred_eq, map_mul] at hx'
    exact ⟨x, left_ne_zero_of_mul hx', right_ne_zero_of_mul hx', hx⟩
  set v₁ := projE' x
  have hv₁ : v₁ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projE'_mem x
  obtain ⟨N, l, P, Q, coef, r, c, hP, hQ, hmin⟩ := hfA x hx2
  have hopen : IsOpen (Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hmem : ((0 : ℂ), v₁) ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ :=
    ⟨by simpa using hε, by simpa [dist_eq_norm] using hxv⟩
  have hbox : ∀ᶠ z in 𝓝 ((0 : ℂ), v₁), z ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ := hopen.mem_nhds hmem
  have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) G.ε ×ˢ Metric.ball G.v₀ G.ρ,
      DifferentiableAt ℂ (fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) z := fun z hz =>
    (hhol z hz).differentiableAt (hopen.mem_nhds hz)
  have hloc := local_normal T hn hbound hb4 hJ hcard (hc₁A x hx1) l P Q coef r c hP hQ hmin
    (p := fun tv => G.p tv.1 tv.2) (hbox.mono hdiff) (hbox.mono fun z hz ht hE => by
      refine hrk z.1 z.2 (norm_pos_iff.2 ht) (by simpa using hz.1) hE (by simpa [dist_eq_norm] using hz.2))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hloc.and hbox)
  have hball' : ∀ t v, ‖t‖ < δ → ‖v - v₁‖ < δ → dist (t, v) ((0 : ℂ), v₁) < δ := fun t v ht hv => by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]; exact ⟨ht, hv⟩
  -- the product statement near `(0, v₁)`
  have hsmall : ∀ t v v' (j : Fin 3), t ≠ 0 → ‖t‖ < δ → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₁‖ < δ → ‖v' - v₁‖ < δ →
      (∀ a, listOf a = j → v a = v' a) → G.p t v j = G.p t v' j := by
    intro t v v' j ht htδ hv hv' hvδ hv'δ hvv
    set d := v' - v
    have hdE : d ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := Submodule.sub_mem _ hv' hv
    -- along the segment
    set w : ℂ → Idx m₁ m₂ m₃ → ℂ := fun s => v + s • d
    set S : Set ℂ := {s | ‖w s - v₁‖ < δ}
    have hwc : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
    have hSo : IsOpen S := isOpen_lt (hwc.sub continuous_const).norm continuous_const
    have hSc : Convex ℝ S := by
      have hw' : ∀ s, w s = v + s • d := fun _ => rfl
      intro s hs s' hs' a b ha hb hab
      have e : w (a • s + b • s') - v₁ = a • (w s - v₁) + b • (w s' - v₁) := by
        have h1 : ((a : ℂ) + b) = 1 := by exact_mod_cast hab
        funext i
        simp only [hw', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        linear_combination -(v i - v₁ i) * h1
      show ‖w (a • s + b • s') - v₁‖ < δ
      rw [e]
      have h2 := (convex_ball (0 : Idx m₁ m₂ m₃ → ℂ) δ) (x := w s - v₁)
        (by rw [mem_ball_zero_iff]; exact hs) (y := w s' - v₁) (by rw [mem_ball_zero_iff]; exact hs') ha hb hab
      simpa using h2
    have hder : ∀ s ∈ S, HasDerivAt (fun s => G.p t (w s) j) 0 s := by
      intro s hs
      have hzz := hball (hball' t (w s) htδ hs)
      have hwE : w s ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
        Submodule.add_mem _ hv (Submodule.smul_mem _ _ hdE)
      have h0 := (hzz.1 ht hwE).deriv T hn ht j hdE fun a ha => by simp [d, hvv a ha]
      have h1 : HasFDerivAt (fun u => G.p t u) (fderiv ℂ (fun u => G.p t u) (w s)) (w s) :=
        (DifferentiableAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2) (f := fun u => (t, u))
          (w s) (hdiff _ hzz.2) ((differentiableAt_const t).prodMk differentiableAt_id)).hasFDerivAt
      have hw : HasDerivAt w d s := by
        have h := ((hasDerivAt_id s).smul_const d).const_add v
        rw [one_smul] at h; exact h
      have h2 := hasDerivAt_pi.1 (h1.comp_hasDerivAt s hw) j
      rw [show fderiv ℂ (fun u => G.p t u) (w s) d j = 0 from h0] at h2
      exact h2
    have h0S : (0 : ℂ) ∈ S := by simpa [S, w] using hvδ
    have h1S : (1 : ℂ) ∈ S := by simpa [S, w, d] using hv'δ
    have hconst := hSo.is_const_of_deriv_eq_zero hSc.isPreconnected
      (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hder s hs).deriv) h0S h1S
    simpa [w, d] using hconst
  -- the identity theorem along `s ↦ (s t, v₁ + s (v − v₁))`, for `t ≠ 0`
  have key : ∀ t v v' (j : Fin 3), t ≠ 0 → ‖t‖ < G.ε → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - G.v₀‖ < G.ρ → ‖v' - G.v₀‖ < G.ρ →
      (∀ a, listOf a = j → v a = v' a) → G.p t v j = G.p t v' j := by
    intro t v v' j ht0 ht hv hv' hvr hv'r hvv
    set w : (Idx m₁ m₂ m₃ → ℂ) → ℂ → Idx m₁ m₂ m₃ → ℂ := fun u s => v₁ + s • (u - v₁)
    have hwc : ∀ u, Continuous (w u) := fun u => continuous_const.add (continuous_id.smul continuous_const)
    set S : Set ℂ := {s | ‖s * t‖ < G.ε ∧ ‖w v s - G.v₀‖ < G.ρ ∧ ‖w v' s - G.v₀‖ < G.ρ}
    have hSo : IsOpen S := (isOpen_lt (continuous_id.mul continuous_const).norm continuous_const).inter
      ((isOpen_lt ((hwc v).sub continuous_const).norm continuous_const).inter
        (isOpen_lt ((hwc v').sub continuous_const).norm continuous_const))
    have hSc : Convex ℝ S := by
      have hw' : ∀ u s, w u s = v₁ + s • (u - v₁) := fun _ _ => rfl
      have key : ∀ u, Convex ℝ {s | ‖w u s - G.v₀‖ < G.ρ} := by
        intro u s hs s' hs' a b ha hb hab
        have e : w u (a • s + b • s') - G.v₀ = a • (w u s - G.v₀) + b • (w u s' - G.v₀) := by
          have h1 : ((a : ℂ) + b) = 1 := by exact_mod_cast hab
          funext i
          simp only [hw', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination -(v₁ i - G.v₀ i) * h1
        show ‖w u (a • s + b • s') - G.v₀‖ < G.ρ
        rw [e]
        have h2 := (convex_ball (0 : Idx m₁ m₂ m₃ → ℂ) G.ρ) (x := w u s - G.v₀)
          (by rw [mem_ball_zero_iff]; exact hs) (y := w u s' - G.v₀) (by rw [mem_ball_zero_iff]; exact hs') ha hb hab
        simpa using h2
      have key0 : Convex ℝ {s : ℂ | ‖s * t‖ < G.ε} := by
        intro s hs s' hs' a b ha hb hab
        show ‖(a • s + b • s') * t‖ < G.ε
        have e : (a • s + b • s') * t = a • (s * t) + b • (s' * t) := by
          simp only [Complex.real_smul]; ring
        rw [e]
        have h2 := (convex_ball (0 : ℂ) G.ε) (x := s * t) (by rw [mem_ball_zero_iff]; exact hs)
          (y := s' * t) (by rw [mem_ball_zero_iff]; exact hs') ha hb hab
        simpa using h2
      exact key0.inter ((key v).inter (key v'))
    set F : ℂ → ℂ := fun s => G.p (s * t) (w v s) j - G.p (s * t) (w v' s) j
    have hFd : DifferentiableOn ℂ F S := by
      have h1 : ∀ u s, ‖s * t‖ < G.ε → ‖w u s - G.v₀‖ < G.ρ →
          DifferentiableAt ℂ (fun s => G.p (s * t) (w u s) j) s := by
        intro u s hs hs'
        have h2 : DifferentiableAt ℂ (fun s : ℂ => (s * t, w u s)) s :=
          (differentiableAt_id.mul_const t).prodMk ((differentiableAt_id.smul_const _).const_add _)
        have h3 := DifferentiableAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
          (f := fun s : ℂ => (s * t, w u s)) s
          (hdiff (s * t, w u s) ⟨by simpa using hs, by simpa [dist_eq_norm] using hs'⟩) h2
        exact differentiableAt_pi.1 h3 j
      exact fun s hs => ((h1 v s hs.1 hs.2.1).sub (h1 v' s hs.1 hs.2.2)).differentiableWithinAt
    have h0S : (0 : ℂ) ∈ S := by
      refine ⟨by simpa using hε, ?_, ?_⟩ <;> simpa [w] using hxv
    have h1S : (1 : ℂ) ∈ S := by
      refine ⟨by simpa using ht, ?_, ?_⟩
      · simpa [w] using hvr
      · simpa [w] using hv'r
    have hFz : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = 0 := by
      have c1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s * t‖ < δ :=
        (continuous_id.mul continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
      have c2 : ∀ u, ∀ᶠ s in 𝓝 (0 : ℂ), ‖w u s - v₁‖ < δ := fun u =>
        ((hwc u).sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
          (by
            show ‖v₁ + (0 : ℂ) • (u - v₁) - v₁‖ < δ
            rw [zero_smul, add_zero, sub_self, norm_zero]; exact hδ)
      filter_upwards [(c1.and ((c2 v).and (c2 v'))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with s ⟨h1, h2, h3⟩ hs
      have hwE : ∀ u ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)), w u s ∈ (zeroSum : Submodule ℂ _) :=
        fun u hu => Submodule.add_mem _ hv₁ (Submodule.smul_mem _ _ (Submodule.sub_mem _ hu hv₁))
      exact sub_eq_zero.2 (hsmall (s * t) (w v s) (w v' s) j (mul_ne_zero hs ht0) h1 (hwE v hv) (hwE v' hv')
        h2 h3 fun a ha => by simp [w, hvv a ha])
    have hz := (hFd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_frequently_eq_zero hSc.isPreconnected h0S
      hFz.frequently
    have h := hz h1S
    simp only [F, w, one_mul, one_smul, add_sub_cancel, Pi.zero_apply] at h
    exact sub_eq_zero.1 h
  intro t v v' j ht hv hv' hvr hv'r hvv
  by_cases ht0 : t = 0
  · subst ht0
    -- continuity in `t` at `t = 0`
    have hc : ∀ u, ‖u - G.v₀‖ < G.ρ → ContinuousAt (fun s : ℂ => G.p s u j) 0 := by
      intro u hu
      have h2 : DifferentiableAt ℂ (fun s : ℂ => (s, u)) 0 :=
        differentiableAt_id.prodMk (differentiableAt_const u)
      have h3 := DifferentiableAt.comp (g := fun tv : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p tv.1 tv.2)
        (f := fun s : ℂ => (s, u)) 0
        (hdiff ((0 : ℂ), u) ⟨by simpa using hε, by simpa [dist_eq_norm] using hu⟩) h2
      exact (differentiableAt_pi.1 h3 j).continuousAt
    have hev : (fun s : ℂ => G.p s v' j) =ᶠ[𝓝[≠] (0 : ℂ)] fun s => G.p s v j := by
      have c1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ < G.ε :=
        continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
      filter_upwards [c1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
      exact (key s v v' j hs0 hs hv hv' hvr hv'r hvv).symm
    exact tendsto_nhds_unique ((hc v hvr).tendsto.mono_left nhdsWithin_le_nhds)
      (((hc v' hv'r).tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
  · exact key t v v' j ht0 ht hv hv' hvr hv'r hvv

end S3
