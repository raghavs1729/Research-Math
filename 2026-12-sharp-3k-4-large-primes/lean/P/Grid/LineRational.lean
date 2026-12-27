import P.Grid.LineSpec

/-!
# Grid/LineRational — the residual vector is rational in the data (gradientoverlap.md l.137–141)

"Its residual alternating form on those sums is a skew three-by-three matrix depending rationally on
`v`." Over the function field `Kx`, `j(genE) = 0` (second half of claim (1)) gives lifts `y_l ∈ K₀` of
the unit vectors (`exists_K0`). Clearing denominators, their numerators `N_l` and a common
denominator `D` are polynomials; the conditions `y_l ∈ K₀`, `σ y_l = e_l` are polynomial identities
and survive evaluation at every `x` with `D(x) ≠ 0`. Then `kappaProp_of_lifts` gives the residual
vector at `v = projE' x` as `W_l(x)/D(x)²` (`kappa_rational`), with
`W = (N₂·M N₁, N₀·M N₂, N₁·M N₀)`.
-/

open Matrix Module Finset MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

instance instCharZeroKxGrid : CharZero (Kx m₁ m₂ m₃) :=
  charZero_of_injective_algebraMap (algebraMap ℂ (Kx m₁ m₂ m₃)).injective

/-- `ι_v S` is alternating over any field of characteristic zero -/
theorem dot_contract_self_char {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]
    (T : Trio m₁ m₂ m₃) (v x : Idx m₁ m₂ m₃ → F) :
    x ⬝ᵥ (contract (T.Sexp (F := F)) v *ᵥ x) = 0 := by
  have h := contract_transpose
    (fun i j k => algebraMap ℝ F (T.A.b i + T.B.b j + T.C.b k - T.K i j k)) v
  have e : x ⬝ᵥ (contract (T.Sexp (F := F)) v *ᵥ x) =
      -(x ⬝ᵥ (contract (T.Sexp (F := F)) v *ᵥ x)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [Trio.Sexp, h, neg_mulVec, neg_dotProduct, dotProduct_comm]
  exact self_eq_neg.1 e

theorem comp_mulVec {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R) (v : Idx m₁ m₂ m₃ → R) :
    (fun a => f ((M *ᵥ v) a)) = M.map f *ᵥ (fun a => f (v a)) := by
  funext a
  rw [RingHom.map_mulVec]
  rfl

theorem comp_mulVec' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R) (v : Idx m₁ m₂ m₃ → R) :
    f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) := by
  funext a
  exact RingHom.map_mulVec f M v a

theorem vMpoly_eval (T : Trio m₁ m₂ m₃) (x : Idx m₁ m₂ m₃ → ℂ) :
    (vMpoly T).map (eval x) = contract (T.Sexp (F := ℂ)) (projE' x) := by
  rw [vMpoly_map _ T (eval x) (fun c => by simp), projE'_eq]

theorem algebraMap_C_Kx (c : ℂ) :
    algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃) (C c) = algebraMap ℂ (Kx m₁ m₂ m₃) c := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem vMpoly_alg (T : Trio m₁ m₂ m₃) :
    (vMpoly T).map (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)) =
      contract (T.Sexp (F := Kx m₁ m₂ m₃)) genE := by
  rw [vMpoly_map _ T _ algebraMap_C_Kx, genE_eq_projMat]

theorem projMat_alg :
    (projMat (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (MvPolynomial (Idx m₁ m₂ m₃) ℂ)).map
        (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)) =
      projMat (Kx m₁ m₂ m₃) :=
  projMat_map _ fun c => by rw [MvPolynomial.algebraMap_eq]; exact algebraMap_C_Kx c

theorem projMat_eval (x : Idx m₁ m₂ m₃ → ℂ) :
    (projMat (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (MvPolynomial (Idx m₁ m₂ m₃) ℂ)).map (eval x) =
      projMat ℂ :=
  projMat_map _ fun c => by simp

/-- `Pᵀ M y = 0` gives `y ∈ K₀` -/
theorem InK0_of_projT {F : Type*} [Field F] [Algebra ℂ F]
    {M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F} {y : Idx m₁ m₂ m₃ → F}
    (h : (projMat F)ᵀ *ᵥ (M *ᵥ y) = 0) : InK0 M y := by
  intro e he
  rw [← projMat_of_mem F he, ← dot_projT, h, dotProduct_zero]

/-- **rationality of the residual vector** at generic points of `E` -/
theorem kappa_rational (MM : MatchedMinimum m₁ m₂ m₃)
    (hj : jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) :
    ∃ (Wn : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Dd : MvPolynomial (Idx m₁ m₂ m₃) ℂ), Dd ≠ 0 ∧
      Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x => eval x Dd ≠ 0 ∧
        JZero (contract (MM.T.Sexp (F := ℂ)) (projE' x)) ∧
        KappaProp (contract (MM.T.Sexp (F := ℂ)) (projE' x)) (fun l => eval x (Wn l) / eval x Dd) := by
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  set φ := algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)
  have hφ : Function.Injective φ := IsFractionRing.injective (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Kx m₁ m₂ m₃)
  set Mg := contract (MM.T.Sexp (F := (Kx m₁ m₂ m₃))) genE
  have hjg : JZero Mg := jzero_of_jOf MM.T genE hj
  have haltg : ∀ x, x ⬝ᵥ (Mg *ᵥ x) = 0 := dot_contract_self_char MM.T genE
  choose ys hysK hys using fun l : Fin 3 => exists_K0 h₁ h₂ h₃ haltg hjg (Pi.single l (1 : (Kx m₁ m₂ m₃)))
  choose n d hd hnd using fun p : Fin 3 × Idx m₁ m₂ m₃ => IsFractionRing.div_surjective (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (ys p.1 p.2)
  set Dc : (MvPolynomial (Idx m₁ m₂ m₃) ℂ) := ∏ p, d p
  have hdne : ∀ p, φ (d p) ≠ 0 := fun p => by
    rw [Ne, ← map_zero φ]
    exact hφ.ne (nonZeroDivisors.ne_zero (hd p))
  have hDc : Dc ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact fun p _ => nonZeroDivisors.ne_zero (hd p)
  set Nl : Fin 3 → Idx m₁ m₂ m₃ → (MvPolynomial (Idx m₁ m₂ m₃) ℂ) := fun l a => n (l, a) * ∏ p ∈ univ.erase (l, a), d p
  have hNl : ∀ l a, φ (Nl l a) = φ Dc * ys l a := by
    intro l a
    have e1 : φ (n (l, a)) = ys l a * φ (d (l, a)) := (div_eq_iff (hdne _)).1 (hnd (l, a))
    simp only [Nl, Dc, map_mul, map_prod]
    rw [e1, ← Finset.mul_prod_erase univ (fun p => φ (d p)) (Finset.mem_univ (l, a))]
    ring
  -- the two polynomial identities
  have hNlv : ∀ l, φ ∘ Nl l = φ Dc • ys l := fun l => by
    funext a; simp only [Function.comp_apply]; rw [hNl]; rfl
  have hQ : ∀ l, (projMat (MvPolynomial (Idx m₁ m₂ m₃) ℂ))ᵀ *ᵥ (vMpoly MM.T *ᵥ Nl l) = 0 := by
    intro l
    funext a
    apply hφ
    rw [Pi.zero_apply, map_zero, RingHom.map_mulVec, comp_mulVec', Matrix.transpose_map,
      projMat_alg, vMpoly_alg, hNlv, mulVec_smul, mulVec_smul, projT_eq_zero_of_InK0 (hysK l),
      smul_zero, Pi.zero_apply]
  have hU : ∀ l l', ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l'), Nl l a =
      if l = l' then Dc else 0 := by
    intro l l'
    apply hφ
    rw [map_sum]
    have := congrFun (hys l) l'
    rw [uvec_apply] at this
    simp_rw [hNl, ← Finset.mul_sum, this, Pi.single_apply]
    by_cases h : l = l'
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero, map_zero]
  -- the generic set
  obtain ⟨g1, hg1, H1⟩ := jzero_generically MM.T hj
  set Wn : Fin 3 → (MvPolynomial (Idx m₁ m₂ m₃) ℂ) := ![Nl 2 ⬝ᵥ (vMpoly MM.T *ᵥ Nl 1), Nl 0 ⬝ᵥ (vMpoly MM.T *ᵥ Nl 2),
    Nl 1 ⬝ᵥ (vMpoly MM.T *ᵥ Nl 0)]
  refine ⟨Wn, Dc ^ 2, pow_ne_zero _ hDc, Dc * g1, mul_ne_zero hDc hg1, fun x hx => ?_⟩
  rw [map_mul] at hx
  have hDx : eval x Dc ≠ 0 := left_ne_zero_of_mul hx
  have hJ := H1 x (right_ne_zero_of_mul hx)
  set Mx := contract (MM.T.Sexp (F := ℂ)) (projE' x)
  set c := (eval x Dc)⁻¹
  set Yt : Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun l => c • fun a => eval x (Nl l a)
  have hev : ∀ l, Mx *ᵥ (fun a => eval x (Nl l a)) = fun a => eval x ((vMpoly MM.T *ᵥ Nl l) a) := by
    intro l
    rw [comp_mulVec, vMpoly_eval]
  have hYK : ∀ l, InK0 Mx (Yt l) := by
    intro l
    apply InK0_of_projT
    show (projMat ℂ)ᵀ *ᵥ (Mx *ᵥ (c • fun a => eval x (Nl l a))) = 0
    have := congrArg (fun w => fun a => eval x (w a)) (hQ l)
    simp only [Pi.zero_apply, map_zero] at this
    rw [comp_mulVec, Matrix.transpose_map, projMat_eval] at this
    rw [mulVec_smul, mulVec_smul, hev, this]
    funext a
    simp
  have hYs : ∀ l, uvec (Yt l) = Pi.single l 1 := by
    intro l
    funext l'
    have := congrArg (eval x) (hU l l')
    rw [map_sum] at this
    rw [uvec_apply]
    simp only [Yt, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, this, Pi.single_apply]
    by_cases h : l = l'
    · subst h; simp [c, hDx]
    · rw [if_neg h, if_neg (Ne.symm h), map_zero, mul_zero]
  have hk := kappaProp_of_lifts (dot_contract_self_char MM.T (projE' x)) hJ Yt hYK hYs
  refine ⟨by rw [map_pow]; exact pow_ne_zero _ hDx, hJ, ?_⟩
  convert hk using 1
  funext l
  have key : ∀ i j : Fin 3, Yt i ⬝ᵥ (Mx *ᵥ Yt j) =
      eval x (Nl i ⬝ᵥ (vMpoly MM.T *ᵥ Nl j)) / eval x (Dc ^ 2) := by
    intro i j
    rw [RingHom.map_dotProduct, map_pow]
    have h2 : (fun a => eval x ((vMpoly MM.T *ᵥ Nl j) a)) = Mx *ᵥ (fun a => eval x (Nl j a)) :=
      (hev j).symm
    change _ = ((fun a => eval x (Nl i a)) ⬝ᵥ (fun a => eval x ((vMpoly MM.T *ᵥ Nl j) a))) / _
    rw [h2]
    simp only [Yt, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, c]
    field_simp
  fin_cases l
  · exact (key 2 1).symm
  · exact (key 0 2).symm
  · exact (key 1 0).symm

end Circle.Grid
