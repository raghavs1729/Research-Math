import P.Grid.OverlapFinal
import P.Grid.PairOffsets
import P.Grid.NoOffsets
import P.Grid.Claim3MM
import P.Grid.EvalSpace

/-!
# Grid/UnitValue — B2.12, grid side: identity (2) at a coordinate unit of `U²`
(minimuminputs.md l.106–124, gradientoverlap.md l.226–239 and l.252–262)

If the coordinate unit `e_{s₀}` lies in `U²` of list `C`, then `h_s r_C(s)` vanishes on the run
except at `s₀`, where it is nonzero (`Y_C^f(s) = r_C(s) u_s(f)`). Identity (6) then forces
`α_{Ai}(s₀) + α_{Bj}(s₀) + (u+v)/Q` to take one value at each grid residue `u + v`, over all pairs of
arcs and digit representatives (`unit_values_at`); this is (2) before the choice of lifts.

* `unit_value`: the abstract step (one surviving frequency).
* `exists_normalization`: at grid data with `GoodAt`, the extension values on the run are
  `r_l(s) u_s(f)` for linear functionals `u_s` (B2.9 at zero order and the line property).
* `evalSquare_repr`: every vector of `U²` is `Σ_b Y^{f_b} Y^{g_b}` on the run.
* `unit_values_generic`: the same at generic inputs, with the constants of `overlapIdentity`.
-/

open Finset Matrix Module

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ} (Q : ℕ) [NeZero Q]

/-- one surviving frequency -/
theorem unit_value (run : Finset (ZMod Q)) {s0 : ZMod Q} (hs0 : s0 ∈ run) (K d : ZMod Q → ℂ)
    (hK : ∀ s ∈ run, s ≠ s0 → K s = 0) (hK0 : K s0 ≠ 0) (w : ZMod Q) (a b : ZMod Q → ℂ)
    (h : ∑ s ∈ run, (K s * a s + d s) * zeta Q ^ (s.val * w.val) =
      ∑ s ∈ run, (K s * b s + d s) * zeta Q ^ (s.val * w.val)) : a s0 = b s0 := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  rw [Finset.sum_eq_single s0 (fun s hs hne => by rw [hK s hs hne]; ring)
    (fun h' => absurd hs0 h')] at h
  have hz : zeta Q ^ (s0.val * w.val) ≠ 0 := pow_ne_zero _ (zeta_ne_zero Q)
  have : K s0 * (a s0 - b s0) * zeta Q ^ (s0.val * w.val) = 0 := by rw [← h]; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hK0
    · exact sub_eq_zero.1 h2
  · exact absurd h1 hz

variable (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) (x : Fin 3 → ZMod Q → ℂ)

/-- every vector of `U²` is a sum of products of evaluations -/
theorem evalSquare_repr (hR : ∀ l, R + (X0 l).card ≤ Q) (l : Fin 3) {w : Srun Q R → ℂ}
    (hw : w ∈ evalSquare Q R X0 x l) :
    ∃ (nb : ℕ) (fb gb : Fin nb → multipliers Q R X0 x), ∀ s : Srun Q R,
      w s = ∑ b, evalExt Q R X0 x hR l s.1 (fb b) * evalExt Q R X0 x hR l s.1 (gb b) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    rw [← range_evalL Q R X0 x hR] at ha hb
    obtain ⟨f, rfl⟩ := ha
    obtain ⟨g, rfl⟩ := hb
    exact ⟨1, fun _ => f, fun _ => g, fun s => by simp [evalL]⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun s => by simp⟩
  | add w w' _ _ h h' =>
    obtain ⟨n, f, g, hfg⟩ := h
    obtain ⟨n', f', g', hfg'⟩ := h'
    refine ⟨n + n', Fin.append f f', Fin.append g g', fun s => ?_⟩
    rw [Pi.add_apply, hfg, hfg', Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  | smul c w _ h =>
    obtain ⟨n, f, g, hfg⟩ := h
    refine ⟨n, fun b => c • f b, g, fun s => ?_⟩
    rw [Pi.smul_apply, hfg, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc]

theorem zero_transformOf : transformOf Q (fun _ => (0 : ℂ)) = 0 := by
  funext s; simp [transformOf]

/-- the extension values at a run frequency lie on the line `r(s)` -/
theorem ext_on_line (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (R : ℕ)
    (x : Fin 3 → ZMod Q → ℂ) (hxW : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (hgood : GoodAt Q MM Rsp R (fun l u => coefL Q u (x l)))
    {s : ZMod Q} (hs : s ∈ Srun Q R) {f : ZMod Q → ℂ} (hf : f ∈ multipliers Q R (digits MM Q) x) :
    ∃ μ : ℂ, ∀ l, extOf Q R (digits MM Q) x l f s =
      μ * rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
        (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) l := by
  classical
  set X0 := digits MM Q
  set a : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (x l)
  have ha : ∀ l u, u ∉ X0 l → a l u = 0 := fun l u hu => (eq_sum_coef Q _ (hxW l).1).2 u hu
  have hatr : ∀ l, transformOf Q (a l) = x l := fun l => transformOf_coef Q (hxW l).1
  -- the line property at the data
  obtain ⟨-, -, hline⟩ := hgood s hs
  obtain ⟨bad, hbad⟩ := hline (fun _ _ => 0) (fun _ _ _ => rfl)
    (fun l => by rw [zero_transformOf]; rfl)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have hL := hbad t ht
  rw [Vz_zero, Pz_zero, smul_zero, add_zero, add_zero] at hL
  -- B2.9 at zero order
  set cb : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (extOf Q R X0 x l f)
  have hEV : ∀ l, extOf Q R X0 x l f ∈ Vspace Q (X0 l) := fun l => (extOf_spec Q R X0 x hf l).1
  have hcb : ∀ l u, u ∉ X0 l → cb l u = 0 := fun l u hu => (eq_sum_coef Q _ (hEV l)).2 u hu
  have hcbtr : ∀ l, transformOf Q (cb l) = extOf Q R X0 x l f := fun l => transformOf_coef Q (hEV l)
  have hy0 := tripleDot Q MM R a (fun _ _ => 0) cb cb f f ha (fun _ _ _ => rfl) hcb hcb
    (fun l s hs => by rw [hatr]; exact (hxW l).2 s hs)
    (fun l s _ => by simp [transformOf])
    (fun l t ht => by rw [hcbtr, hatr]; exact (extOf_spec Q R X0 x hf l).2 t ht)
    (fun l t ht => by
      rw [hcbtr, hatr, (extOf_spec Q R X0 x hf l).2 t ht]; simp [transformOf])
    s hs
  rw [Vz_zero, Pz_zero] at hy0
  have hcz : contract (MM.T.Sexp (F := ℂ)) (0 : Idx m₁ m₂ m₃ → ℂ) + contract Jform 0 = 0 := by
    have := Btest_zero (T := MM.T); simpa [Btest] using this
  rw [hcz, Matrix.zero_mulVec, add_zero] at hy0
  have hmem : uvec (Vz MM.T Q cb (ell Q s)) ∈ Submodule.span ℂ
      {rco Rsp (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s))} := by
    rw [← hL.2]
    exact Submodule.mem_map.2 ⟨_, LinearMap.mem_ker.2 (by rw [Matrix.mulVecLin_apply]; exact hy0), rfl⟩
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.1 hmem
  refine ⟨μ, fun l => ?_⟩
  rw [← listSum_Vz_ext Q MM hEV l s, ← hμ]
  rfl

/-- a normalization `Y_l^f(s) = r_l(s) u_s(f)` of the evaluations exists at grid data with `GoodAt` -/
theorem exists_normalization (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (R : ℕ) (x : Fin 3 → ZMod Q → ℂ) (hxW : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (hbig : ∀ l, R < (digits MM Q l).card)
    (hgood : GoodAt Q MM Rsp R (fun l u => coefL Q u (x l))) :
    ∃ u : ZMod Q → (ZMod Q → ℂ) →ₗ[ℂ] ℂ, ∀ s ∈ Srun Q R, ∀ f ∈ multipliers Q R (digits MM Q) x,
      ∀ l Y, IsExt Q R (digits MM Q) x l f Y →
        Y s = rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
          (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) l * u s f := by
  classical
  set X0 := digits MM Q
  have hR := small_of_big Q R X0 (digits_avoid MM Q) hbig
  obtain ⟨C', hC⟩ := Submodule.exists_isCompl (multipliers Q R X0 x)
  set proj := Submodule.projectionOnto _ C' hC
  set r : ZMod Q → Fin 3 → ℂ := fun s => rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
    (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
  refine ⟨fun s => if h : ∃ l, r s l ≠ 0 then
    (1 / r s h.choose) • ((evalExt Q R X0 x hR h.choose s).comp proj) else 0, ?_⟩
  intro s hs f hf l Y hY
  obtain ⟨μ, hμ⟩ := ext_on_line Q MM Rsp R x hxW hgood hs hf
  have hYe : Y = extOf Q R X0 x l f := isExt_unique Q R X0 x hR hY (extOf_spec Q R X0 x hf l)
  rw [hYe, hμ l]
  have hproj : proj f = ⟨f, hf⟩ := Submodule.projectionOnto_apply_left hC ⟨f, hf⟩
  by_cases h : ∃ l, r s l ≠ 0
  · simp only [dif_pos h, LinearMap.smul_apply, LinearMap.comp_apply, hproj]
    have e : evalExt Q R X0 x hR h.choose s ⟨f, hf⟩ = μ * r s h.choose := hμ _
    rw [e, smul_eq_mul]
    have hc := h.choose_spec
    field_simp
  · have h0 : r s l = 0 := by push_neg at h; exact h l
    change μ * r s l = r s l * _
    rw [h0]; simp

/-- **B2.12, grid side**: at a coordinate unit `e_{s₀}` of `U²` (list `C`), the value
`α_{Ai}(s₀) + α_{Bj}(s₀) + (u+v)/Q` depends only on the grid residue of `u + v` -/
theorem unit_values_at (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (R : ℕ)
    (hRQ : R < Q) (hRA : R ≤ (runDigits Q MM.T.A true 1).card)
    (hRB : R ≤ (runDigits Q MM.T.B true 1).card)
    (x : Fin 3 → ZMod Q → ℂ) (hxW : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (hbig : ∀ l, R < (digits MM Q l).card)
    (hsys : ∀ i, ∀ w ∈ Wspace Q (digits MM Q i) R, ∀ t : ℂ,
      (sysMat Q R (digits MM Q) x + t • pertMat Q R (digits MM Q) i w).rank ≤
        (sysMat Q R (digits MM Q) x).rank)
    (hgood : GoodAt Q MM Rsp R (fun l u => coefL Q u (x l)))
    {s0 : ZMod Q} (hs0 : s0 ∈ Srun Q R)
    (hunit : (Pi.single (⟨s0, hs0⟩ : Srun Q R) (1 : ℂ) : Srun Q R → ℂ) ∈ evalSquare Q R (digits MM Q) x 2) :
    ∀ (i i' : Fin m₁) (j j' : Fin m₂), ∀ uu ∈ arcReps Q MM.T.A true i,
      ∀ vv ∈ arcReps Q MM.T.B true j, ∀ uu' ∈ arcReps Q MM.T.A true i',
      ∀ vv' ∈ arcReps Q MM.T.B true j', ((uu + vv : ℤ) : ZMod Q) = ((uu' + vv' : ℤ) : ZMod Q) →
        alpha MM.T Rsp 1 0 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s0)) (Sum.inl i) +
            alpha MM.T Rsp 1 1 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s0))
              (Sum.inr (Sum.inl j)) + ((uu + vv : ℤ) : ℂ) / Q =
          alpha MM.T Rsp 1 0 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s0)) (Sum.inl i') +
            alpha MM.T Rsp 1 1 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s0))
              (Sum.inr (Sum.inl j')) + ((uu' + vv' : ℤ) : ℂ) / Q := by
  classical
  intro i i' j j' uu huu vv hvv uu' huu' vv' hvv' hres
  set X0 := digits MM Q
  have hR := small_of_big Q R X0 (digits_avoid MM Q) hbig
  obtain ⟨u, hu⟩ := exists_normalization Q MM Rsp R x hxW hbig hgood
  obtain ⟨nb, fb, gb, hfg⟩ := evalSquare_repr Q R X0 x hR 2 hunit
  obtain ⟨d, hd⟩ := overlap_at Q MM Rsp R hRQ hRA hRB x hxW hbig hsys hgood u hu
    (fun b => (fb b).1) (fun b => (gb b).1) (fun b => (fb b).2) (fun b => (gb b).2)
  set r2 : ZMod Q → ℂ := fun s => rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
    (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) 2
  set K : ZMod Q → ℂ := fun s => (∑ b, u s (fb b).1 * u s (gb b).1) * r2 s
  have hev : ∀ s ∈ Srun Q R, ∀ g : multipliers Q R X0 x,
      evalExt Q R X0 x hR 2 s g = r2 s * u s g.1 := fun s hs g =>
    hu s hs g.1 g.2 2 _ (extOf_spec Q R X0 x g.2 2)
  have hrK : ∀ s (hs : s ∈ Srun Q R), r2 s * K s = if s = s0 then 1 else 0 := by
    intro s hs
    have h := hfg ⟨s, hs⟩
    simp only [hev s hs] at h
    have hl : (Pi.single (⟨s0, hs0⟩ : Srun Q R) (1 : ℂ) : Srun Q R → ℂ) ⟨s, hs⟩ = if s = s0 then 1 else 0 := by
      by_cases hss : s = s0
      · subst hss; simp
      · rw [if_neg hss, Pi.single_apply, if_neg]; intro h'; exact hss (congrArg Subtype.val h')
    rw [hl] at h
    rw [h]
    simp only [K, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hK : ∀ s ∈ univ.filter (fun s => s ∈ Srun Q R), s ≠ s0 → K s = 0 := by
    intro s hs hne
    have h := hrK s (mem_filter.1 hs).2
    rw [if_neg hne] at h
    by_cases hr : r2 s = 0
    · simp only [K, hr, mul_zero]
    · exact (mul_eq_zero.1 h).resolve_left hr
  have hK0 : K s0 ≠ 0 := by
    intro h0
    have h := hrK s0 hs0
    rw [if_pos rfl, h0, mul_zero] at h
    exact zero_ne_one h
  have h1 := hd i j uu huu vv hvv
  have h2 := hd i' j' uu' huu' vv' hvv'
  rw [hres] at h1
  exact unit_value Q _ (mem_filter.2 ⟨mem_univ _, hs0⟩) K d hK hK0 _
    (fun s => alpha MM.T Rsp 1 0 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) (Sum.inl i) +
      alpha MM.T Rsp 1 1 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) (Sum.inr (Sum.inl j)) +
        ((uu + vv : ℤ) : ℂ) / Q)
    (fun s => alpha MM.T Rsp 1 0 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) (Sum.inl i') +
      alpha MM.T Rsp 1 1 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) (Sum.inr (Sum.inl j')) +
        ((uu' + vv' : ℤ) : ℂ) / Q)
    (h1.symm.trans h2)

end Circle.Grid

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- **B2.12, grid side, generic inputs** -/
theorem unit_values_generic
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      Generically (σ := InVar Q R (digits MM Q)) (K := ℂ) (fun c =>
        let x := inputsOf Q R (digits MM Q) c
        ∀ s0 (hs0 : s0 ∈ Srun Q R),
          (Pi.single (⟨s0, hs0⟩ : Srun Q R) (1 : ℂ) : Srun Q R → ℂ) ∈ evalSquare Q R (digits MM Q) x 2 →
          ∀ (i i' : Fin m₁) (j j' : Fin m₂), ∀ uu ∈ arcReps Q MM.T.A true i,
            ∀ vv ∈ arcReps Q MM.T.B true j, ∀ uu' ∈ arcReps Q MM.T.A true i',
            ∀ vv' ∈ arcReps Q MM.T.B true j', ((uu + vv : ℤ) : ZMod Q) = ((uu' + vv' : ℤ) : ZMod Q) →
              alpha MM.T Rsp 1 0 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s0)) (Sum.inl i) +
                  alpha MM.T Rsp 1 1 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s0))
                    (Sum.inr (Sum.inl j)) + ((uu + vv : ℤ) : ℂ) / Q =
                alpha MM.T Rsp 1 0 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s0)) (Sum.inl i') +
                  alpha MM.T Rsp 1 1 (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s0))
                    (Sum.inr (Sum.inl j')) + ((uu' + vv' : ℤ) : ℂ) / Q) := by
  classical
  set M := m₁ + m₂ + m₃
  obtain ⟨qA, LA, hqA, hA⟩ := simultaneous_generic MM.T.A true 1
  obtain ⟨qB, LB, hqB, hB⟩ := simultaneous_generic MM.T.B true 1
  obtain ⟨qC, LC, hqC, hC⟩ := simultaneous_generic MM.T.C false 1
  refine ⟨LA + LB + LC + 2 * M, fun L hL => ⟨qA * qB * qC * (12 * (M + 1)),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hqA hqB) hqC) (by omega), ?_⟩⟩
  intro Q _ hadm
  dsimp only
  set R := ⌊MM.T.A.mass * Q⌋₊ - L with hRdef
  have hQ : 12 * (M + 1) ≤ Q := Nat.le_of_dvd hadm.1 (dvd_trans (Dvd.intro_left _ rfl) hadm.2)
  obtain ⟨hRQ, hbig, hRA, hRB⟩ := grid_bounds MM L (by omega) Q hQ
  have h1Q : 1 ≤ Q := hadm.1
  have hdA : Admissible qA Q := ⟨hadm.1, dvd_trans ⟨qB * qC * (12 * (M + 1)), by ring⟩ hadm.2⟩
  have hdB : Admissible qB Q := ⟨hadm.1, dvd_trans ⟨qA * qC * (12 * (M + 1)), by ring⟩ hadm.2⟩
  have hdC : Admissible qC Q := ⟨hadm.1, dvd_trans ⟨qA * qB * (12 * (M + 1)), by ring⟩ hadm.2⟩
  have hBm : MM.T.B.mass = MM.T.A.mass := MM.balanced.1.symm
  have hCm : MM.T.C.mass = MM.T.A.mass := MM.balanced.2.symm.trans MM.balanced.1.symm
  have hsA := hA Q hdA h1Q
  have hsB := hB Q hdB h1Q
  have hsC := hC Q hdC h1Q
  dsimp only at hsA hsB hsC
  rw [hBm] at hsB
  rw [hCm] at hsC
  have hsurj := surj_run Q MM R
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LA := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsA {s}
        (fun s' hs' => by rw [mem_singleton] at hs'; subst hs'; exact Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (not_mem_listDigits Q hu), fun s' hs' => hv s' (Srun_mono Q hle hs'),
        (hd s (mem_singleton_self s)).1, (hd s (mem_singleton_self s)).2⟩)
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LB := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsB {s}
        (fun s' hs' => by rw [mem_singleton] at hs'; subst hs'; exact Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (not_mem_listDigits Q hu), fun s' hs' => hv s' (Srun_mono Q hle hs'),
        (hd s (mem_singleton_self s)).1, (hd s (mem_singleton_self s)).2⟩)
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LC := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsC {s}
        (fun s' hs' => by rw [mem_singleton] at hs'; subst hs'; exact Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (not_mem_listDigits Q hu), fun s' hs' => hv s' (Srun_mono Q hle hs'),
        (hd s (mem_singleton_self s)).1, (hd s (mem_singleton_self s)).2⟩)
  refine ((generic_max Q R (digits MM Q)).and (goodAt_generic Q MM Rsp R hR hsurj)).mono
    fun c ⟨hsys, hgood⟩ => ?_
  intro s0 hs0 hunit
  exact unit_values_at Q MM Rsp R hRQ hRA hRB _ (inputsOf_mem Q R _ c) hbig hsys hgood hs0 hunit

/-- **B2.12 (no unit) from `¬ PairOffsets`**: generically no coordinate unit lies in `U²` -/
theorem noUnitLarge_of_offsets (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp) (hoff : ¬ PairOffsets MM.T) : NoUnitLarge MM := by
  obtain ⟨L₀, h⟩ := unit_values_generic MM Rsp hR
  obtain ⟨D, hD, hDint⟩ := exists_common_den MM
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨q₀, hq₀, h⟩ := h L hL
  refine ⟨q₀ * D, Nat.mul_pos hq₀ hD, fun Q _ hadm => ?_⟩
  have hadm' : Admissible q₀ Q := ⟨hadm.1, dvd_trans (Dvd.intro _ rfl) hadm.2⟩
  obtain ⟨hA, hB, hC⟩ := hDint Q (dvd_trans (Dvd.intro_left _ rfl) hadm.2)
  refine (h Q hadm').mono fun c hc s hunit => ?_
  exact hoff (pairOffsets_of_values MM Q hA hB hC _ _ (hc s.1 s.2 hunit))

/-- **claim (3) for every large band** (`Claim3Large`), from the line property (B2.10) and
`¬ PairOffsets` (the strip/rectification step of B2.12) -/
theorem claim3Large_of_offsets (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp) (hoff : ¬ PairOffsets MM.T) : Claim3Large MM :=
  claim3Large_of_noUnit MM (noUnitLarge_of_offsets MM Rsp hR hoff)

/-- **claim (3) for every large band** from the line property (B2.10), the strip theorem (B1.5) and
rectification (B1.4) -/
theorem claim3Large_of_line (hstrip : StripTheorem) (hrect : RectificationLeast)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp) : Claim3Large MM :=
  claim3Large_of_offsets MM Rsp hR (not_pairOffsets hstrip hrect MM)

end Circle.Grid
