import P.Claim4.CountL2a
import P.Claim4.R2Main

/-!
# `count`, (L2), part 2: at generic inputs, every sign pattern at every run root has rank `≥ g`

`Trio.generic_simdata`: for pairs with the `g`-attaining data (`GData`, block `r₀ × c₀`), generically in the input
coefficients, at every run root `ζ^s`: the block `r₀ × c₀` of the simultaneous test `B(V(s), P(s))` is nonsingular
and for every sign pattern `ε`, `rank gMat(B(V(s),P(s)), r₀, c₀, σ_ε, B(V_{j,0}(s),P_{j,0}(s)), −B(V_{j,1}(s),P_{j,1}(s))) ≥ g`.

Proof: the root data are linear in the coefficients (`valL`); the universal polynomial `F = d · Π_ε (minor of GU_ε)`
is nonzero (`le_rank_GU`); a point where `F ≠ 0` is reached by the root data of some coefficients (surjectivity of
B2.8, `hsurj`, applied to the base and to each direction separately), so `F ∘ valL ≠ 0` (`generic_of_linear`).
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- a nonzero value of a polynomial along a linear map gives a nonzero polynomial -/
theorem generic_of_linear {σ τ : Type*} [Fintype σ] [DecidableEq σ] (L : (σ → ℂ) →ₗ[ℂ] (τ → ℂ))
    (f : MvPolynomial τ ℂ) (c0 : σ → ℂ) (h0 : MvPolynomial.eval (L c0) f ≠ 0) :
    ∃ Φ : MvPolynomial σ ℂ, Φ ≠ 0 ∧ ∀ c, MvPolynomial.eval c Φ = MvPolynomial.eval (L c) f := by
  choose φ hφ using fun k : τ => Grid.poly_of_additive (fun c => L c k) (fun c c' => by simp)
    (fun r c => by simp)
  refine ⟨MvPolynomial.aeval φ f, fun h => h0 ?_, fun c => ?_⟩
  · have := congrArg (MvPolynomial.eval c0) h
    rw [Grid.eval_aeval', map_zero] at this
    rw [← this, show L c0 = fun k => MvPolynomial.eval c0 (φ k) from funext fun k => (hφ k c0).symm]
  · rw [Grid.eval_aeval', show L c = fun k => MvPolynomial.eval c (φ k) from funext fun k => (hφ k c).symm]

namespace Trio

variable (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ) {N : ℕ} (lj : Fin N → Fin 3)

/-- the root data `(V, P)` of the base input -/
def rootV (c : SecVar Q R (digits MM Q) N → ℂ) (s : ZMod Q) : Idx m₁ m₂ m₃ → ℂ :=
  Grid.Vz MM.T Q (coefs Q (baseIn Q R (digits MM Q) c)) (Grid.ell Q s)

def rootP (c : SecVar Q R (digits MM Q) N → ℂ) (s : ZMod Q) : Idx m₁ m₂ m₃ → ℂ :=
  Grid.Pz MM.T Q (coefs Q (baseIn Q R (digits MM Q) c)) (Grid.ell Q s)

/-- the root data of the direction inputs -/
def rootVd (c : SecVar Q R (digits MM Q) N → ℂ) (s : ZMod Q) (j : Fin N) (k : Fin 2) : Idx m₁ m₂ m₃ → ℂ :=
  Grid.Vz MM.T Q (dirCoefs Q lj (dirIn Q R (digits MM Q) lj c) j k) (Grid.ell Q s)

def rootPd (c : SecVar Q R (digits MM Q) N → ℂ) (s : ZMod Q) (j : Fin N) (k : Fin 2) : Idx m₁ m₂ m₃ → ℂ :=
  Grid.Pz MM.T Q (dirCoefs Q lj (dirIn Q R (digits MM Q) lj c) j k) (Grid.ell Q s)

/-- the point of the universal ring given by the root data -/
def valS (c : SecVar Q R (digits MM Q) N → ℂ) (s : ZMod Q) : SVar m₁ m₂ m₃ N ⊕ Idx m₁ m₂ m₃ → ℂ :=
  Sum.elim (fun d => if d.2.2.1 then rootPd MM Q R lj c s d.1 d.2.1 d.2.2.2 else rootVd MM Q R lj c s d.1 d.2.1 d.2.2.2)
    (rootV MM Q R c s + (rootP MM Q R c s - projE' (rootP MM Q R c s)))

theorem baseIn_add (c c' : SecVar Q R (digits MM Q) N → ℂ) :
    baseIn Q R (digits MM Q) (c + c') = baseIn Q R (digits MM Q) c + baseIn Q R (digits MM Q) c' := by
  simp only [baseIn, ← inputsL_apply]
  rw [show (c + c') ∘ Sum.inl = c ∘ Sum.inl + c' ∘ Sum.inl from rfl, map_add]

theorem baseIn_smul (a : ℂ) (c : SecVar Q R (digits MM Q) N → ℂ) :
    baseIn Q R (digits MM Q) (a • c) = a • baseIn Q R (digits MM Q) c := by
  simp only [baseIn, ← inputsL_apply]
  rw [show (a • c) ∘ Sum.inl = a • (c ∘ Sum.inl) from rfl, map_smul]

theorem dirIn_add (c c' : SecVar Q R (digits MM Q) N → ℂ) :
    dirIn Q R (digits MM Q) lj (c + c') = dirIn Q R (digits MM Q) lj c + dirIn Q R (digits MM Q) lj c' := by
  funext j k
  simp only [dirIn, ← inputsL_apply, Pi.add_apply]
  rw [show (fun i => c (Sum.inr (j, k, i)) + c' (Sum.inr (j, k, i))) =
    (fun i => c (Sum.inr (j, k, i))) + (fun i => c' (Sum.inr (j, k, i))) from rfl, map_add]
  rfl

theorem dirIn_smul (a : ℂ) (c : SecVar Q R (digits MM Q) N → ℂ) :
    dirIn Q R (digits MM Q) lj (a • c) = a • dirIn Q R (digits MM Q) lj c := by
  funext j k
  simp only [dirIn, ← inputsL_apply, Pi.smul_apply]
  rw [show (fun i => a • c (Sum.inr (j, k, i))) = a • (fun i => c (Sum.inr (j, k, i))) from rfl, map_smul]
  rfl

theorem coefs_add (x x' : Fin 3 → ZMod Q → ℂ) :
    coefs Q (x + x') = fun l u => coefs Q x l u + coefs Q x' l u := by
  funext l u; simp [coefs]

theorem coefs_smul (a : ℂ) (x : Fin 3 → ZMod Q → ℂ) : coefs Q (a • x) = fun l u => a * coefs Q x l u := by
  funext l u; simp [coefs]

theorem dirCoefs_add (y y' : Fin N → Fin 2 → ZMod Q → ℂ) (j : Fin N) (k : Fin 2) :
    dirCoefs Q lj (y + y') j k = fun l u => dirCoefs Q lj y j k l u + dirCoefs Q lj y' j k l u := by
  funext l u; simp only [dirCoefs, coefsOn, Pi.add_apply]; split_ifs <;> simp

theorem dirCoefs_smul (a : ℂ) (y : Fin N → Fin 2 → ZMod Q → ℂ) (j : Fin N) (k : Fin 2) :
    dirCoefs Q lj (a • y) j k = fun l u => a * dirCoefs Q lj y j k l u := by
  funext l u; simp only [dirCoefs, coefsOn, Pi.smul_apply]; split_ifs <;> simp

/-- the root data as a linear map of the coefficients -/
def valL (s : ZMod Q) : (SecVar Q R (digits MM Q) N → ℂ) →ₗ[ℂ] (SVar m₁ m₂ m₃ N ⊕ Idx m₁ m₂ m₃ → ℂ) where
  toFun c := valS MM Q R lj c s
  map_add' c c' := by
    funext d
    rcases d with ⟨j, k, b, v⟩ | v
    · cases b
      · simp only [valS, Sum.elim_inl, Pi.add_apply, Bool.false_eq_true, if_false, rootVd, dirIn_add,
          dirCoefs_add, Grid.Vz_add]
      · simp only [valS, Sum.elim_inl, Pi.add_apply, if_true, rootPd, dirIn_add, dirCoefs_add, Grid.Pz_add]
    · simp only [valS, Sum.elim_inr, Pi.add_apply, rootV, rootP, baseIn_add, coefs_add, Grid.Vz_add, Grid.Pz_add,
        Grid.projE'_add, Pi.sub_apply]
      ring
  map_smul' a c := by
    funext d
    rcases d with ⟨j, k, b, v⟩ | v
    · cases b
      · simp only [valS, Sum.elim_inl, Pi.smul_apply, Bool.false_eq_true, if_false, rootVd, dirIn_smul,
          dirCoefs_smul, Grid.Vz_smul, smul_eq_mul, RingHom.id_apply]
      · simp only [valS, Sum.elim_inl, Pi.smul_apply, if_true, rootPd, dirIn_smul, dirCoefs_smul, Grid.Pz_smul,
          smul_eq_mul, RingHom.id_apply]
    · have hp : projE' (a • Grid.Pz MM.T Q (coefs Q (baseIn Q R (digits MM Q) c)) (Grid.ell Q s)) =
          a • projE' (Grid.Pz MM.T Q (coefs Q (baseIn Q R (digits MM Q) c)) (Grid.ell Q s)) := by
        funext v; simp only [projE', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
      simp only [valS, Sum.elim_inr, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, rootV, rootP, baseIn_smul,
        coefs_smul, Grid.Vz_smul, Grid.Pz_smul, hp, smul_eq_mul, RingHom.id_apply]
      ring

variable {MM Q R}

theorem listSum_restr (l l' : Fin 3) (f : Idx m₁ m₂ m₃ → ℂ) :
    listSum l' (restr l f) = if l' = l then listSum l f else 0 := by
  simp only [Grid.listSum_eq_sum_filter, restr]
  split_ifs with h
  · subst h; exact Finset.sum_congr rfl fun v hv => if_pos (Finset.mem_filter.1 hv).2
  · exact Finset.sum_eq_zero fun v hv => if_neg (by rw [(Finset.mem_filter.1 hv).2]; exact h)

theorem restr_sub_mem {l : Fin 3} {f g : Idx m₁ m₂ m₃ → ℂ} (h : listSum l f = listSum l g) :
    restr l f - restr l g ∈ zeroSum := by
  rw [Grid.mem_zeroSum_iff]; intro l'
  rw [map_sub, listSum_restr, listSum_restr]; split_ifs <;> simp [h]

theorem projE'_restr_mem_onList (l : Fin 3) (y : Idx m₁ m₂ m₃ → ℂ) : projE' (restr l y) ∈ onList l := by
  rw [← projEP_complex, projEP_eq_projE4]; exact projE4_restr_onList l y

theorem Vz_dirCoefs (y : Fin N → Fin 2 → ZMod Q → ℂ) (j : Fin N) (k : Fin 2) (x : Fin 3 → ZMod Q → ℂ)
    (hx : x (lj j) = y j k) (z : ℂ) :
    Grid.Vz MM.T Q (dirCoefs Q lj y j k) z = restr (lj j) (Grid.Vz MM.T Q (coefs Q x) z) := by
  funext u
  simp only [Grid.Vz, dirCoefs, coefsOn, restr, coefs]
  split_ifs with h
  · rw [h, hx]
  · simp

theorem Pz_dirCoefs (y : Fin N → Fin 2 → ZMod Q → ℂ) (j : Fin N) (k : Fin 2) (x : Fin 3 → ZMod Q → ℂ)
    (hx : x (lj j) = y j k) (z : ℂ) :
    Grid.Pz MM.T Q (dirCoefs Q lj y j k) z = restr (lj j) (Grid.Pz MM.T Q (coefs Q x) z) := by
  funext u
  simp only [Grid.Pz, dirCoefs, coefsOn, restr, coefs]
  split_ifs with h
  · rw [h, hx]
  · simp

theorem BP_map_eval (val : SVar m₁ m₂ m₃ N ⊕ Idx m₁ m₂ m₃ → ℂ) (e p : Idx m₁ m₂ m₃ → RS m₁ m₂ m₃ N) :
    (MM.T.BP e p).map (MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) =
      Grid.Btest MM.T (fun v => MvPolynomial.aeval val (e v)) (fun v => MvPolynomial.aeval val (p v)) := by
  rw [BP, Grid.Btest]
  ext a b
  simp [contr, contract, Matrix.map_apply, map_sum, map_mul, MvPolynomial.aeval_C]

theorem baseS_map_eval (val : SVar m₁ m₂ m₃ N ⊕ Idx m₁ m₂ m₃ → ℂ) :
    (MM.T.baseS (N := N)).map (MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) =
      Grid.Btest MM.T (projE' fun v => val (Sum.inr v)) (fun v => val (Sum.inr v)) := by
  rw [baseS, BP_map_eval, projEP_map (MvPolynomial.aeval val)]
  simp only [MvPolynomial.aeval_X]
  rw [projEP_complex]

theorem dirS_map_eval (val : SVar m₁ m₂ m₃ N ⊕ Idx m₁ m₂ m₃ → ℂ) (j : Fin N) (k : Fin 2) :
    (MM.T.dirS lj j k).map (MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) =
      Grid.Btest MM.T (projE' (restr (lj j) fun v => val (Sum.inl (j, k, false, v))))
        (restr (lj j) fun v => val (Sum.inl (j, k, true, v))) := by
  rw [dirS, BP_map_eval, projEP_map (MvPolynomial.aeval val), restr_map _ (map_zero _), restr_map _ (map_zero _)]
  simp only [MvPolynomial.aeval_X]
  rw [projEP_complex]

/-- `baseS` at a generic point is the base of the simultaneous test -/
theorem baseS_map_gen (c₁ : SVar m₁ m₂ m₃ N → KE m₁ m₂ m₃) :
    (MM.T.baseS (N := N)).map (MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)) =
      MM.T.Mg := by
  set gen := MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim c₁ fun o => genPt o)
  set genA : RS m₁ m₂ m₃ N →ₐ[ℂ] KE m₁ m₂ m₃ := MvPolynomial.aeval (Sum.elim c₁ fun o => genPt o)
  have hgenA : (genA : RS m₁ m₂ m₃ N →+* KE m₁ m₂ m₃) = gen := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp [genA, gen]
  rw [baseS, BP]
  ext a b
  simp only [contr, Matrix.map_apply, Matrix.add_apply, map_add, map_sum, map_mul, Mg, contract]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [show gen (MvPolynomial.C (MM.T.Sexp (F := ℂ) u a b)) = MM.T.Sexp u a b by
      simp only [gen, MvPolynomial.eval₂Hom_C]; exact algebraMap_Sexp MM.T u a b]
    congr 1
    rw [← hgenA, RingHom.coe_coe, show genA (projEP (fun v => (MvPolynomial.X (Sum.inr v) : RS m₁ m₂ m₃ N)) u) =
      projEP (fun v => genA (MvPolynomial.X (Sum.inr v))) u from congrFun (projEP_map genA _) u]
    simp only [genA, MvPolynomial.aeval_X, Sum.elim_inr]
    rw [projEP_eq_projE4, ← genE4_eq_projE]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [show gen (MvPolynomial.C (Jform u a b : ℂ)) = Jform u a b by
      simp only [gen, MvPolynomial.eval₂Hom_C]; exact algebraMap_Jform u a b]
    simp [gen]

variable (MM Q R)

/-- **at generic inputs, every sign pattern at every run root has rank `≥ g`** -/
theorem generic_simdata
    (hsurj : ∀ s ∈ Srun Q R, ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
      ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) R) ∧
        Grid.Vz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s) = e ∧
        ∀ l, listSum l (Grid.Pz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s)) = listSum l p)
    (r₀ c₀ : Fin (MM.T.Mg).rank → Idx m₁ m₂ m₃) (hδ : ((MM.T.Mg).submatrix r₀ c₀).det ≠ 0)
    (hGU : ∀ ε : Aux N, MM.T.gGen ≤ ((MM.T.GU lj (Claim4.sgnAux ε) r₀ c₀).map
      (algebraMap (RS m₁ m₂ m₃ N) (FractionRing (RS m₁ m₂ m₃ N)))).rank) :
    Generically fun c : SecVar Q R (digits MM Q) N → ℂ => ∀ s ∈ Srun Q R,
      ((Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)).submatrix r₀ c₀).det ≠ 0 ∧
      ∀ ε : Aux N, MM.T.gGen ≤ (Claim4.gMat (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀
        (Claim4.sgnAux ε) (fun j => Grid.Btest MM.T (rootVd MM Q R lj c s j 0) (rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (rootVd MM Q R lj c s j 1) (rootPd MM Q R lj c s j 1))).rank := by
  classical
  set X0 := digits MM Q
  set GUε : Aux N → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (RS m₁ m₂ m₃ N) :=
    fun ε => MM.T.GU lj (Claim4.sgnAux ε) r₀ c₀
  choose rε cε hmε using fun ε => Claim4.exists_det_ne_zero_of_rank_fraction (GUε ε)
  set d := ((MM.T.baseS (N := N)).submatrix r₀ c₀).det
  have hd : d ≠ 0 := by
    intro h0; apply hδ
    set gen := MvPolynomial.eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃))
      (Sum.elim (fun _ : SVar m₁ m₂ m₃ N => (0 : KE m₁ m₂ m₃)) fun o => genPt o)
    have h1 : gen d = (((MM.T.baseS (N := N)).map gen).submatrix r₀ c₀).det := RingHom.map_det _ _
    rw [h0, map_zero, baseS_map_gen] at h1
    exact h1.symm
  set F : RS m₁ m₂ m₃ N := d * ∏ ε, ((GUε ε).submatrix (rε ε) (cε ε)).det
  have hF : F ≠ 0 := mul_ne_zero hd (Finset.prod_ne_zero_iff.2 fun ε _ => hmε ε)
  obtain ⟨xp, hxp⟩ := MvPolynomial.exists_eval_ne_zero' hF
  -- evaluations of the universal matrices
  have hevF : ∀ val val' : SVar m₁ m₂ m₃ N ⊕ Idx m₁ m₂ m₃ → ℂ,
      (MM.T.baseS (N := N)).map (MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) =
        (MM.T.baseS (N := N)).map (MvPolynomial.aeval val' : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) →
      (∀ j k, (MM.T.dirS lj j k).map (MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) =
        (MM.T.dirS lj j k).map (MvPolynomial.aeval val' : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ)) →
      MvPolynomial.eval val F = MvPolynomial.eval val' F := by
    intro val val' hb hdi
    have hG : ∀ ε, (GUε ε).map ((MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) =
        (GUε ε).map ((MvPolynomial.aeval val' : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) := by
      intro ε
      simp only [GUε, GU, Claim4.gMat_map]
      have hb' : (MM.T.baseS (N := N)).map ((MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) =
          (MM.T.baseS (N := N)).map ((MvPolynomial.aeval val' : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) := hb
      rw [hb']
      congr 1
      · funext j; simp
      · funext j; exact hdi j 0
      · funext j; rw [Claim4.mapR_neg, Claim4.mapR_neg]; exact congrArg Neg.neg (hdi j 1)
    have e1 : ∀ v : SVar m₁ m₂ m₃ N ⊕ Idx m₁ m₂ m₃ → ℂ, MvPolynomial.eval v F =
        ((MvPolynomial.aeval v : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) F := fun v => rfl
    rw [e1, e1]
    simp only [F, map_mul, map_prod, RingHom.map_det]
    congr 1
    · rw [show ((MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) d = (((MM.T.baseS (N := N)).map ((MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ)).submatrix r₀ c₀).det from RingHom.map_det _ _,
        show ((MvPolynomial.aeval val' : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) d = (((MM.T.baseS (N := N)).map ((MvPolynomial.aeval val' : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ)).submatrix r₀ c₀).det from RingHom.map_det _ _]
      rw [show (MM.T.baseS (N := N)).map ((MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) = (MM.T.baseS (N := N)).map ((MvPolynomial.aeval val' : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ) from hb]
    · refine Finset.prod_congr rfl fun ε _ => ?_
      show (((GUε ε).map ((MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ)).submatrix (rε ε) (cε ε)).det =
        (((GUε ε).map ((MvPolynomial.aeval val' : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ)).submatrix (rε ε) (cε ε)).det
      rw [hG ε]
  -- for each run root, a coefficient vector reaching the point `xp`
  have hpt : ∀ s ∈ Srun Q R, ∃ c0 : SecVar Q R X0 N → ℂ, MvPolynomial.eval (valS MM Q R lj c0 s) F ≠ 0 := by
    intro s hs
    set e : Idx m₁ m₂ m₃ → ℂ := projE' fun v => xp (Sum.inr v)
    obtain ⟨x, hxW, hxV, hxP⟩ := hsurj s hs e (Grid.projE'_mem _) (fun v => xp (Sum.inr v))
    set ed : Fin N → Fin 2 → Idx m₁ m₂ m₃ → ℂ :=
      fun j k => projE' (restr (lj j) fun v => xp (Sum.inl (j, k, false, v)))
    set pd : Fin N → Fin 2 → Idx m₁ m₂ m₃ → ℂ := fun j k => restr (lj j) fun v => xp (Sum.inl (j, k, true, v))
    choose xd hxdW hxdV hxdP using fun (j : Fin N) (k : Fin 2) => hsurj s hs (ed j k) (Grid.projE'_mem _) (pd j k)
    obtain ⟨cB, hcB⟩ := exists_inputsOf Q R X0 x hxW
    choose cD hcD using fun (j : Fin N) (k : Fin 2) => exists_inputsOf Q R X0 (xd j k) (hxdW j k)
    set c0 : SecVar Q R X0 N → ℂ := Sum.elim cB fun t => cD t.1 t.2.1 t.2.2
    have hb0 : baseIn Q R (digits MM Q) c0 = x := hcB
    have hd0 : ∀ j k, dirIn Q R (digits MM Q) lj c0 j k = xd j k (lj j) := fun j k => by
      simp only [dirIn]; rw [show (fun i => c0 (Sum.inr (j, k, i))) = cD j k from rfl, hcD]
    refine ⟨c0, ?_⟩
    rw [hevF (valS MM Q R lj c0 s) xp ?_ ?_]
    · exact hxp
    · -- the base
      rw [baseS_map_eval, baseS_map_eval]
      simp only [valS, Sum.elim_inr]
      have hV : rootV MM Q R c0 s = e := by simp only [rootV]; rw [hb0]; exact hxV
      have key : projE' (e + (rootP MM Q R c0 s - projE' (rootP MM Q R c0 s))) = e := by
        rw [Grid.projE'_add, Grid.projE'_sub, Grid.projE'_of_mem (Grid.projE'_mem (rootP MM Q R c0 s)), sub_self,
          add_zero]
        exact Grid.projE'_of_mem (Grid.projE'_mem _)
      have key2 : projE' (fun v => xp (Sum.inr v)) = e := rfl
      rw [hV, key, key2]
      refine Grid.Btest_eq_of_sub_mem MM.T _ ((Grid.mem_zeroSum_iff _).2 fun l => ?_)
      rw [map_sub, map_add, map_sub, Grid.listSum_projE', Grid.listSum_projE', sub_zero, zero_add]
      simp only [rootP, hb0]
      rw [show coefs Q x = fun l u => Grid.coefL Q u (x l) from rfl, hxP l, sub_self]
    · -- the directions
      intro j k
      rw [dirS_map_eval, dirS_map_eval]
      simp only [valS, Sum.elim_inl, if_true, if_false, Bool.false_eq_true]
      have hVd : restr (lj j) (rootVd MM Q R lj c0 s j k) = ed j k := by
        simp only [rootVd]
        rw [Vz_dirCoefs (lj := lj) _ j k (xd j k) (hd0 j k).symm,
          show coefs Q (xd j k) = fun l u => Grid.coefL Q u (xd j k l) from rfl, hxdV j k]
        rw [restr_of_onList (by
          have : restr (lj j) (ed j k) ∈ onList (lj j) := fun v hv => if_neg hv
          exact this), restr_of_onList (projE'_restr_mem_onList _ _)]
      have hEd : projE' (ed j k) = ed j k := Grid.projE'_of_mem (Grid.projE'_mem _)
      rw [show (fun v => rootVd MM Q R lj c0 s j k v) = rootVd MM Q R lj c0 s j k from rfl, hVd, hEd]
      refine Grid.Btest_eq_of_sub_mem MM.T _ (restr_sub_mem ?_)
      simp only [rootPd]
      rw [Pz_dirCoefs (lj := lj) _ j k (xd j k) (hd0 j k).symm,
        show coefs Q (xd j k) = fun l u => Grid.coefL Q u (xd j k l) from rfl, listSum_restr, if_pos rfl,
        hxdP j k (lj j)]
      simp only [pd, listSum_restr, if_true]
  -- the polynomial in the coefficients
  choose c0 hc0 using hpt
  have hΦ : ∀ s ∈ Srun Q R, ∃ Φ : MvPolynomial (SecVar Q R X0 N) ℂ, Φ ≠ 0 ∧
      ∀ c, MvPolynomial.eval c Φ = MvPolynomial.eval (valS MM Q R lj c s) F := fun s hs =>
    generic_of_linear (valL MM Q R lj s) F (c0 s hs) (hc0 s hs)
  choose! Φ hΦne hΦev using hΦ
  refine ⟨∏ s ∈ Finset.univ.filter (fun s => s ∈ Srun Q R), Φ s,
    Finset.prod_ne_zero_iff.2 fun s hs => hΦne s (Finset.mem_filter.1 hs).2, fun c hc s hs => ?_⟩
  rw [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff] at hc
  have hne := hc s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
  rw [hΦev s hs] at hne
  set val := valS MM Q R lj c s
  set evR : RS m₁ m₂ m₃ N →+* ℂ := ((MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) : RS m₁ m₂ m₃ N →+* ℂ)
  have hFv : evR F ≠ 0 := hne
  simp only [F, map_mul, map_prod] at hFv
  have hdv := left_ne_zero_of_mul hFv
  have hmv := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hFv)
  -- the matrices at the point
  have hV0 : rootV MM Q R c s ∈ zeroSum := Grid.Vz_mem_zeroSum Q MM _
    (fun l u hu => (coefs_W MM Q R _ l (baseIn_mem Q MM R c l)).1 u hu)
    (fun l => (coefs_W MM Q R _ l (baseIn_mem Q MM R c l)).2 s hs)
  have hbase : (MM.T.baseS (N := N)).map evR = Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s) := by
    show (MM.T.baseS (N := N)).map (MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) = _
    rw [baseS_map_eval]
    simp only [val, valS, Sum.elim_inr]
    rw [Grid.projE'_add, Grid.projE'_sub, Grid.projE'_of_mem hV0, Grid.projE'_of_mem (Grid.projE'_mem _), sub_self,
      add_zero]
    refine Grid.Btest_eq_of_sub_mem MM.T _ ?_
    rw [show rootV MM Q R c s + (rootP MM Q R c s - projE' (rootP MM Q R c s)) - rootP MM Q R c s =
      rootV MM Q R c s - projE' (rootP MM Q R c s) by abel]
    exact Submodule.sub_mem _ hV0 (Grid.projE'_mem _)
  have hdcy := dirCoefs_supp MM Q R lj _ (dirIn_mem Q MM R lj c)
  have hdcs := fun j k => dirCoefs_run MM Q R lj _ (dirIn_mem Q MM R lj c) j k s hs
  have hdir : ∀ j k, (MM.T.dirS lj j k).map evR =
      Grid.Btest MM.T (rootVd MM Q R lj c s j k) (rootPd MM Q R lj c s j k) := by
    intro j k
    show (MM.T.dirS lj j k).map (MvPolynomial.aeval val : RS m₁ m₂ m₃ N →ₐ[ℂ] ℂ) = _
    rw [dirS_map_eval]
    simp only [val, valS, Sum.elim_inl, if_true, if_false, Bool.false_eq_true]
    have h1 : rootVd MM Q R lj c s j k ∈ zeroSum := Grid.Vz_mem_zeroSum Q MM _ (hdcy j k) (hdcs j k)
    have h2 : rootVd MM Q R lj c s j k ∈ (onList (lj j) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
      Vz_dir_onList _ Q lj _ j k _
    have h3 : rootPd MM Q R lj c s j k ∈ (onList (lj j) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) :=
      Pz_dir_onList _ Q lj _ j k _
    rw [show (fun v => rootVd MM Q R lj c s j k v) = rootVd MM Q R lj c s j k from rfl,
      show (fun v => rootPd MM Q R lj c s j k v) = rootPd MM Q R lj c s j k from rfl,
      projE'_restr_of_mem h1 h2, restr_of_onList h3]
  refine ⟨?_, fun ε => ?_⟩
  · rw [← hbase]
    rw [show ((MM.T.baseS (N := N)).map evR).submatrix r₀ c₀ = ((MM.T.baseS (N := N)).submatrix r₀ c₀).map evR
      from rfl, show (((MM.T.baseS (N := N)).submatrix r₀ c₀).map evR).det = evR d from (RingHom.map_det _ _).symm]
    exact hdv
  · have hGev : (GUε ε).map evR = Claim4.gMat (Grid.Btest MM.T (rootV MM Q R c s) (rootP MM Q R c s)) r₀ c₀
        (Claim4.sgnAux ε) (fun j => Grid.Btest MM.T (rootVd MM Q R lj c s j 0) (rootPd MM Q R lj c s j 0))
        (fun j => -Grid.Btest MM.T (rootVd MM Q R lj c s j 1) (rootPd MM Q R lj c s j 1)) := by
      simp only [GUε, GU, Claim4.gMat_map, hbase]
      congr 1
      · funext j; simp [evR, Claim4.sgnAux]
      · funext j; exact hdir j 0
      · funext j; rw [Claim4.mapR_neg, hdir j 1]
    rw [← hGev]
    refine (hGU ε).trans (Claim4.le_rank_map_of_det evR (GUε ε) (rε ε) (cε ε) ?_)
    exact hmv ε (Finset.mem_univ _)

end Trio

end Circle
