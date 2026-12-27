import P.S3.OutputsGTripleCore
import P.S3.OutputsGCoef
import P.S3.OutputsGExtensions

/-!
# Circle.OGrid — Grid/Triple — BLUEPRINT B2.9, `tripleInKernel` (gradientoverlap.md l.100–119)

Statement of `Circle.tripleInKernel` (`OverlapStatements.lean`), proved with `L₀ = 0`, `q₀ = 1`
(the argument needs no largeness of the grid). With `c_l` the digit coefficients of the extensions
`Y_l`, take `y = Vz c (ζ^s)`. For each row `v`, the Laurent polynomial of `TripleCore.lean` vanishes at
every `Q`-th root of unity (there it is a triple product of the list sums of inputs and outputs, zero
on `S` because the inputs vanish, and on `Ω` because the outputs are proportional to the inputs); its
exponents lie in a window of length `< Q`, so all its coefficients vanish (`window_vanish`), and the
weighted sum `row_linear` at `ζ^s` is the row `v` of `(ι_v S + ι_p J) y` (the other two terms contain
`ι_V J = 0`, as `V ∈ E` at a run frequency).
-/

open Finset Matrix

noncomputable section

namespace Circle.OGrid

variable {m₁ m₂ m₃ : ℕ}

theorem listSum_zero (y : Idx m₁ m₂ m₃ → ℂ) : listSum 0 y = ∑ i, y (Sum.inl i) := by
  show ∑ v ∈ Finset.univ.filter (fun v => listOf v = _), y v = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

theorem listSum_one (y : Idx m₁ m₂ m₃ → ℂ) : listSum 1 y = ∑ j, y (Sum.inr (Sum.inl j)) := by
  show ∑ v ∈ Finset.univ.filter (fun v => listOf v = _), y v = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

theorem listSum_two (y : Idx m₁ m₂ m₃ → ℂ) : listSum 2 y = ∑ k, y (Sum.inr (Sum.inr k)) := by
  show ∑ v ∈ Finset.univ.filter (fun v => listOf v = _), y v = _
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [listOf]

variable (Q : ℕ) [NeZero Q]

/-- a function supported on the digits of a list, summed arc by arc -/
theorem sum_arcs {m : ℕ} (X : ArcList m) (closed : Bool) (G : ZMod Q → ℂ)
    (hG : ∀ u ∉ listDigits Q X closed, G u = 0) (s : ZMod Q) :
    ∑ i, ∑ d ∈ arcReps Q X closed i, G (d : ZMod Q) * ell Q s ^ d =
      ∑ u, G u * zeta Q ^ (s.val * u.val) := by
  classical
  simp_rw [← zeta_pow_val_intCast]
  have h1 : ∑ i, ∑ d ∈ arcReps Q X closed i, G (d : ZMod Q) * zeta Q ^ (s.val * (d : ZMod Q).val) =
      ∑ u ∈ listDigits Q X closed, G u * zeta Q ^ (s.val * u.val) := by
    rw [listDigits_eq, digitsOf, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image]
      intro a ha b hb hab
      exact eq_of_cast_eq Q X closed ha hb hab
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro d hd hd'
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hd
      obtain ⟨w, hw, hwu⟩ := mem_image.1 hd'
      have := eq_of_cast_eq Q X closed hw hu hwu
      subst this
      exact Finset.disjoint_left.1 (arcReps_disjoint Q X closed hij) hu hw
  rw [h1]
  exact Finset.sum_subset (subset_univ _) fun u _ hu => by rw [hG u hu, zero_mul]

theorem listSum_Vz (MM : MatchedMinimum m₁ m₂ m₃) (g : Fin 3 → ZMod Q → ℂ)
    (hg : ∀ l u, u ∉ digits MM Q l → g l u = 0) (l : Fin 3) (s : ZMod Q) :
    listSum l (Vz MM.T Q g (ell Q s)) = ∑ u, g l u * zeta Q ^ (s.val * u.val) := by
  fin_cases l
  · change listSum 0 _ = ∑ u, g 0 u * _
    rw [listSum_zero]
    exact sum_arcs Q MM.T.A true (g 0) (hg 0) s
  · change listSum 1 _ = ∑ u, g 1 u * _
    rw [listSum_one]
    exact sum_arcs Q MM.T.B true (g 1) (hg 1) s
  · change listSum 2 _ = ∑ u, g 2 u * _
    rw [listSum_two]
    exact sum_arcs Q MM.T.C false (g 2) (hg 2) s

theorem ell_natCast_eq (n : ℕ) : ell Q (n : ZMod Q) = zeta Q ^ n := by
  rw [ell, ZMod.val_natCast, zeta_pow_mod]

theorem ell_pow_Q (s : ZMod Q) : ell Q s ^ Q = 1 := by
  rw [ell, ← pow_mul, mul_comm, pow_mul, (zeta_prim Q).pow_eq_one, one_pow]

/-- **B2.9** (statement of `Circle.tripleInKernel`) -/
theorem tripleInKernel (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      let X0 := digits MM Q
      ∀ (a : Fin 3 → ZMod Q → ℂ), (∀ l u, u ∉ X0 l → a l u = 0) →
      (∀ l, ∀ s ∈ Srun Q R, transformOf Q (a l) s = 0) →
      let x := fun l => transformOf Q (a l)
      ∀ f ∈ multipliers Q R X0 x, ∀ s ∈ Srun Q R, ∀ Y : Fin 3 → ZMod Q → ℂ,
        (∀ l, IsExt Q R X0 x l f (Y l)) →
        let IA := arcReps Q MM.T.A true
        let IB := arcReps Q MM.T.B true
        let IC := arcReps Q MM.T.C false
        let v := assemble (vData Q IA (a 0) s) (vData Q IB (a 1) s) (vData Q IC (a 2) s)
        let pv := fun {m : ℕ} (X : ArcList m) (I : Fin m → Finset ℤ) (al : ZMod Q → ℂ) =>
          fun i => ∑ u ∈ I i, ((u : ℂ) / Q - X.b i) * al u * zeta Q ^ (s.val * (u : ZMod Q).val)
        let p := assemble (pv MM.T.A IA (a 0)) (pv MM.T.B IB (a 1)) (pv MM.T.C IC (a 2))
        ∃ y : Idx m₁ m₂ m₃ → ℂ, (contract (MM.T.Sexp (F := ℂ)) v + contract Jform p) *ᵥ y = 0 ∧
          ∀ l, listSum l y = Y l s := by
  refine ⟨0, fun L _ => ⟨1, one_pos, fun Q _ _ => ?_⟩⟩
  intro R X0 a hsupp hW x f hf s hs Y hY IA IB IC v pv p
  set c : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (Y l)
  have hc : ∀ l u, u ∉ X0 l → c l u = 0 := fun l u hu => (eq_sum_coef Q (X0 l) (hY l).1).2 u hu
  have hYs : ∀ l t, Y l t = ∑ u, c l u * zeta Q ^ (t.val * u.val) := by
    intro l t
    conv_lhs => rw [(eq_sum_coef Q (X0 l) (hY l).1).1]
    simp [Finset.sum_apply, chi, c]
  have hv : v = Vz MM.T Q a (ell Q s) := by
    funext u
    rcases u with i | j | k <;>
      simp [v, IA, IB, IC, assemble, vData, Vz, repsOf, listOf, zeta_pow_val_intCast]
  have hp : p = Pz MM.T Q a (ell Q s) := by
    funext u
    rcases u with i | j | k <;>
      simp [p, pv, IA, IB, IC, assemble, Pz, repsOf, listOf, zeta_pow_val_intCast, Trio.startOf]
  refine ⟨Vz MM.T Q c (ell Q s), ?_, fun l => ?_⟩
  swap
  · rw [listSum_Vz Q MM c hc l s, hYs l s]
  rw [hv, hp]
  funext w
  have hz0 : ∀ t : ZMod Q, ell Q t ≠ 0 := ell_ne_zero Q
  -- the Laurent polynomial of row `w` vanishes at every root
  have hroot : ∀ n : ℕ, ∑ j ∈ rowTerms MM.T Q, rowCoef Q a c w j *
      (zeta Q ^ n) ^ rowExp MM.T Q w j = 0 := by
    intro n
    rw [← ell_natCast_eq, row_at_root MM.T Q a c w (hz0 _) (ell_pow_Q Q _)]
    have hdot := dot_contract_Jform (Vz MM.T Q a (ell Q (n : ZMod Q)))
      (Pi.single w 1) (Vz MM.T Q c (ell Q (n : ZMod Q)))
    rw [single_dotProduct, one_mul] at hdot
    rw [hdot]
    set t : ZMod Q := (n : ZMod Q)
    have hX : ∀ l, uvec (Vz MM.T Q a (ell Q t)) l = x l t := fun l => by
      rw [uvec_apply]; exact listSum_Vz Q MM a hsupp l t
    have hYl : ∀ l, uvec (Vz MM.T Q c (ell Q t)) l = Y l t := fun l => by
      rw [uvec_apply, hYs]; exact listSum_Vz Q MM c hc l t
    by_cases ht : t ∈ Omega Q R
    · have : uvec (Vz MM.T Q c (ell Q t)) = f t • uvec (Vz MM.T Q a (ell Q t)) := by
        funext l
        rw [hYl, Pi.smul_apply, hX, (hY l).2 t ht, smul_eq_mul]
      rw [this, LinearMap.map_smul, dotProduct_smul, dot_cross_self, smul_zero]
    · have hts : t ∈ Srun Q R := by simpa [Omega] using ht
      have : uvec (Vz MM.T Q a (ell Q t)) = 0 := by
        funext l; rw [hX]; exact hW l t hts
      rw [this, zero_dotProduct]
  have hlin := window_vanish Q (rowTerms MM.T Q) (rowCoef Q a c w) (rowExp MM.T Q w) _
    (row_window MM.T Q MM.liftAvoid a c w) hroot
    (fun E => ((E : ℂ) / Q) * ell Q s ^ E)
  rw [row_linear MM.T Q a c w (hz0 s) (ell_pow_Q Q s)] at hlin
  have hE : Vz MM.T Q a (ell Q s) ∈ zeroSum := by
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
    intro l
    rw [listSum_Vz Q MM a hsupp l s]
    exact hW l s hs
  rw [contract_Jform_of_mem hE, Matrix.zero_mulVec, Matrix.zero_mulVec] at hlin
  simpa using hlin

/-- **B2.9 for an arbitrary run length `R`**, with the grid data written as `Vz`, `Pz` (added in the port:
the statement above hides its band; the proof is the same) -/
theorem tripleInKernel' (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ) (a : Fin 3 → ZMod Q → ℂ)
    (hsupp : ∀ l u, u ∉ digits MM Q l → a l u = 0)
    (hW : ∀ l, ∀ s ∈ Srun Q R, transformOf Q (a l) s = 0) (f : ZMod Q → ℂ)
    (hf : f ∈ multipliers Q R (digits MM Q) (fun l => transformOf Q (a l))) (s : ZMod Q) (hs : s ∈ Srun Q R)
    (Y : Fin 3 → ZMod Q → ℂ) (hY : ∀ l, IsExt Q R (digits MM Q) (fun l => transformOf Q (a l)) l f (Y l)) :
    ∃ y : Idx m₁ m₂ m₃ → ℂ, (contract (MM.T.Sexp (F := ℂ)) (Vz MM.T Q a (ell Q s)) +
        contract Jform (Pz MM.T Q a (ell Q s))) *ᵥ y = 0 ∧ ∀ l, listSum l y = Y l s := by
  set c : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (Y l)
  have hc : ∀ l u, u ∉ digits MM Q l → c l u = 0 := fun l u hu => (eq_sum_coef Q _ (hY l).1).2 u hu
  have hYs : ∀ l t, Y l t = ∑ u, c l u * zeta Q ^ (t.val * u.val) := by
    intro l t
    conv_lhs => rw [(eq_sum_coef Q _ (hY l).1).1]
    simp [Finset.sum_apply, chi, c]
  refine ⟨Vz MM.T Q c (ell Q s), ?_, fun l => ?_⟩
  swap
  · rw [listSum_Vz Q MM c hc l s, hYs l s]
  funext w
  have hz0 : ∀ t : ZMod Q, ell Q t ≠ 0 := ell_ne_zero Q
  have hroot : ∀ n : ℕ, ∑ j ∈ rowTerms MM.T Q, rowCoef Q a c w j *
      (zeta Q ^ n) ^ rowExp MM.T Q w j = 0 := by
    intro n
    rw [← ell_natCast_eq, row_at_root MM.T Q a c w (hz0 _) (ell_pow_Q Q _)]
    have hdot := dot_contract_Jform (Vz MM.T Q a (ell Q (n : ZMod Q)))
      (Pi.single w 1) (Vz MM.T Q c (ell Q (n : ZMod Q)))
    rw [single_dotProduct, one_mul] at hdot
    rw [hdot]
    set t : ZMod Q := (n : ZMod Q)
    have hX : ∀ l, uvec (Vz MM.T Q a (ell Q t)) l = transformOf Q (a l) t := fun l => by
      rw [uvec_apply]; exact listSum_Vz Q MM a hsupp l t
    have hYl : ∀ l, uvec (Vz MM.T Q c (ell Q t)) l = Y l t := fun l => by
      rw [uvec_apply, hYs]; exact listSum_Vz Q MM c hc l t
    by_cases ht : t ∈ Omega Q R
    · have : uvec (Vz MM.T Q c (ell Q t)) = f t • uvec (Vz MM.T Q a (ell Q t)) := by
        funext l
        rw [hYl, Pi.smul_apply, hX, (hY l).2 t ht, smul_eq_mul]
      rw [this, LinearMap.map_smul, dotProduct_smul, dot_cross_self, smul_zero]
    · have hts : t ∈ Srun Q R := by simpa [Omega] using ht
      have : uvec (Vz MM.T Q a (ell Q t)) = 0 := by
        funext l; rw [hX]; exact hW l t hts
      rw [this, zero_dotProduct]
  have hlin := window_vanish Q (rowTerms MM.T Q) (rowCoef Q a c w) (rowExp MM.T Q w) _
    (row_window MM.T Q MM.liftAvoid a c w) hroot
    (fun E => ((E : ℂ) / Q) * ell Q s ^ E)
  rw [row_linear MM.T Q a c w (hz0 s) (ell_pow_Q Q s)] at hlin
  have hE : Vz MM.T Q a (ell Q s) ∈ zeroSum := by
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
    intro l
    rw [listSum_Vz Q MM a hsupp l s]
    exact hW l s hs
  rw [contract_Jform_of_mem hE, Matrix.zero_mulVec, Matrix.zero_mulVec] at hlin
  simpa using hlin

/-! ### B2.9 at first order (for B2.11)

# Grid/TripleDot — B2.9 at first order (for B2.11)

Inputs `a` with a direction `ȧ` (digit coefficients, transforms vanishing on the run), outputs `c`
with first-order outputs `ċ`, related on `Ω` by `ĉ = f â`, `ċ̂ = ḟ â + f ȧ̂`. Then at every run
frequency, with `V, P, y` the data of `a, a, c` and `V̇, Ṗ, ẏ` those of `ȧ, ȧ, ċ`:
`(ι_V S + ι_P J) ẏ + (ι_V̇ S + ι_Ṗ J) y = 0`.
-/

theorem triple_antisymm (a b e : Fin 3 → ℂ) : a ⬝ᵥ (e ⨯₃ b) = -(b ⬝ᵥ (e ⨯₃ a)) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

theorem tripleDot (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ) (a ad c cd : Fin 3 → ZMod Q → ℂ)
    (f fd : ZMod Q → ℂ)
    (ha : ∀ l u, u ∉ digits MM Q l → a l u = 0) (had : ∀ l u, u ∉ digits MM Q l → ad l u = 0)
    (hc : ∀ l u, u ∉ digits MM Q l → c l u = 0) (hcd : ∀ l u, u ∉ digits MM Q l → cd l u = 0)
    (hW : ∀ l, ∀ s ∈ Srun Q R, transformOf Q (a l) s = 0)
    (hWd : ∀ l, ∀ s ∈ Srun Q R, transformOf Q (ad l) s = 0)
    (hY : ∀ l, ∀ t ∈ Omega Q R, transformOf Q (c l) t = f t * transformOf Q (a l) t)
    (hYd : ∀ l, ∀ t ∈ Omega Q R, transformOf Q (cd l) t =
      fd t * transformOf Q (a l) t + f t * transformOf Q (ad l) t)
    (s : ZMod Q) (hs : s ∈ Srun Q R) :
    (contract (MM.T.Sexp (F := ℂ)) (Vz MM.T Q a (ell Q s)) + contract Jform (Pz MM.T Q a (ell Q s)))
        *ᵥ Vz MM.T Q cd (ell Q s) +
      (contract (MM.T.Sexp (F := ℂ)) (Vz MM.T Q ad (ell Q s)) +
        contract Jform (Pz MM.T Q ad (ell Q s))) *ᵥ Vz MM.T Q c (ell Q s) = 0 := by
  funext w
  have hz0 : ∀ t : ZMod Q, ell Q t ≠ 0 := ell_ne_zero Q
  set coef := fun j => rowCoef Q a cd w j + rowCoef Q ad c w j
  have hX : ∀ (g : Fin 3 → ZMod Q → ℂ), (∀ l u, u ∉ digits MM Q l → g l u = 0) →
      ∀ t l, uvec (Vz MM.T Q g (ell Q t)) l = transformOf Q (g l) t := fun g hg t l => by
    rw [uvec_apply]; exact listSum_Vz Q MM g hg l t
  have hroot : ∀ n : ℕ, ∑ j ∈ rowTerms MM.T Q, coef j * (zeta Q ^ n) ^ rowExp MM.T Q w j = 0 := by
    intro n
    simp only [coef, add_mul, Finset.sum_add_distrib]
    rw [← ell_natCast_eq, row_at_root MM.T Q a cd w (hz0 _) (ell_pow_Q Q _),
      row_at_root MM.T Q ad c w (hz0 _) (ell_pow_Q Q _)]
    have d1 := dot_contract_Jform (Vz MM.T Q a (ell Q (n : ZMod Q))) (Pi.single w 1)
      (Vz MM.T Q cd (ell Q (n : ZMod Q)))
    have d2 := dot_contract_Jform (Vz MM.T Q ad (ell Q (n : ZMod Q))) (Pi.single w 1)
      (Vz MM.T Q c (ell Q (n : ZMod Q)))
    rw [single_dotProduct, one_mul] at d1 d2
    rw [d1, d2]
    set t : ZMod Q := (n : ZMod Q)
    by_cases ht : t ∈ Omega Q R
    · have e1 : uvec (Vz MM.T Q cd (ell Q t)) = fd t • uvec (Vz MM.T Q a (ell Q t)) +
          f t • uvec (Vz MM.T Q ad (ell Q t)) := by
        funext l
        rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hX _ hcd, hX _ ha, hX _ had, hYd l t ht]
        rfl
      have e2 : uvec (Vz MM.T Q c (ell Q t)) = f t • uvec (Vz MM.T Q a (ell Q t)) := by
        funext l
        rw [Pi.smul_apply, hX _ hc, hX _ ha, hY l t ht]; rfl
      rw [e1, e2, map_add, map_smul, map_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
        map_smul, dotProduct_smul, dot_cross_self, triple_antisymm (uvec (Vz MM.T Q ad (ell Q t)))]
      simp
    · have hts : t ∈ Srun Q R := by simpa [Omega] using ht
      have e1 : uvec (Vz MM.T Q a (ell Q t)) = 0 := by
        funext l; rw [hX _ ha]; exact hW l t hts
      have e2 : uvec (Vz MM.T Q ad (ell Q t)) = 0 := by
        funext l; rw [hX _ had]; exact hWd l t hts
      rw [e1, e2, zero_dotProduct, zero_dotProduct, add_zero]
  have hwin : ∀ j ∈ rowTerms MM.T Q, coef j ≠ 0 →
      ⌈-(Q : ℝ) * MM.T.startOf w⌉ ≤ rowExp MM.T Q w j ∧
        rowExp MM.T Q w j < ⌈-(Q : ℝ) * MM.T.startOf w⌉ + Q := by
    intro j hj hne
    by_cases h1 : rowCoef Q a cd w j = 0
    · have h2 : rowCoef Q ad c w j ≠ 0 := by
        intro h2; apply hne; simp [coef, h1, h2]
      exact row_window MM.T Q MM.liftAvoid ad c w j hj h2
    · exact row_window MM.T Q MM.liftAvoid a cd w j hj h1
  have hlin := window_vanish Q (rowTerms MM.T Q) coef (rowExp MM.T Q w) _ hwin hroot
    (fun E => ((E : ℂ) / Q) * ell Q s ^ E)
  simp only [coef, add_mul, Finset.sum_add_distrib] at hlin
  rw [row_linear MM.T Q a cd w (hz0 s) (ell_pow_Q Q s),
    row_linear MM.T Q ad c w (hz0 s) (ell_pow_Q Q s)] at hlin
  have hE : ∀ (g : Fin 3 → ZMod Q → ℂ), (∀ l u, u ∉ digits MM Q l → g l u = 0) →
      (∀ l, transformOf Q (g l) s = 0) → Vz MM.T Q g (ell Q s) ∈ zeroSum := by
    intro g hg h0
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
    intro l
    rw [listSum_Vz Q MM g hg l s]
    exact h0 l
  rw [contract_Jform_of_mem (hE a ha fun l => hW l s hs),
    contract_Jform_of_mem (hE ad had fun l => hWd l s hs)] at hlin
  simp only [Matrix.zero_mulVec, Pi.zero_apply, mul_zero, sub_zero, add_zero] at hlin
  simpa using hlin

end Circle.OGrid
