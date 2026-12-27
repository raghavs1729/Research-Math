import P.S3.PolarI3
import P.Poly.GenericRank

/-!
# QPol/Ker — a kernel vector of `M̄` with sums the response (w3-orbit.tex `lem:w3-polar`(a), w2-a6.tex
`lem:w2-response`: the kernel of `M(0,v,p)` contains `k̃` with sums `r`)

`IsLineResponse` says that at generic complex points the list-sum image of `ker M` is the line of `r`. Its `⊇`
half gives, at those points, a solution of the augmented system `M̄ y = 0`, `den_l · u_l(y) = num_l`
(`solvable_at`); a polynomial linear system solvable at generic points is solvable over the function field (generic
ranks of the matrix and of the augmented matrix agree, `Circle.generically_rank_eval_eq_genRank`), so
(`kernel_vec`) there is `w ∈ ℂ(v,t)^D` with `M̄ w = 0` and `u_l(w) = r_l`.
-/

open MvPolynomial Circle
open scoped Matrix

noncomputable section

namespace S3

namespace PI

open PV

variable {m₁ m₂ m₃ : ℕ}

/-- **at a point where `G ≠ 0` the augmented system is solvable** (the proof of `S3.PI.minor_at`, with the
kernel vector taken from `IsLineResponse` instead of given) -/
theorem solvable_at (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    {g₀ : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ}
    (hP : ∀ xp, MvPolynomial.eval xp g₀ ≠ 0 →
      (∀ l, MvPolynomial.eval (projE' fun a => xp (Sum.inl a)) (Rsp.den l) ≠ 0) ∧
      Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (projE' fun a => xp (Sum.inl a)) +
          contract Jform fun a => xp (Sum.inr a)))) =
      Submodule.span ℂ {(fun l : Fin 3 => listSum l (fun a => xp (Sum.inr a)) +
        Rsp.F l (projE' fun a => xp (Sum.inl a)))})
    (ζ : ZZ m₁ m₂ m₃ → ℂ) (hζ : MvPolynomial.eval ζ (aeval (Φpoly T) g₀) ≠ 0) :
    (∀ l, MvPolynomial.eval (fun i => ζ (Sum.inl i)) (DrP Rsp l) ≠ 0) ∧
    ∃ yC : Idx m₁ m₂ m₃ → ℂ, (∀ a, ∑ b, MvPolynomial.eval (fun i => ζ (Sum.inl i)) (Mbar T a b) * yC b = 0) ∧
      ∀ l, MvPolynomial.eval (fun i => ζ (Sum.inl i)) (DrP Rsp l) *
        ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), yC a =
          MvPolynomial.eval (fun i => ζ (Sum.inl i)) (NrP T Rsp l) := by
  classical
  set ζ' : Zv m₁ m₂ m₃ → ℂ := fun i => ζ (Sum.inl i)
  set y : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ := fun i => MvPolynomial.eval ζ (Φpoly T i)
  obtain ⟨hden, hspan⟩ := hP y (by rwa [eval_aeval_ZZ] at hζ)
  set vC : Idx m₁ m₂ m₃ → ℂ := fun b => ζ' (Sum.inl b)
  set πv := projR vC
  have hπ0 : ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), πv a = 0 :=
    fun l => listSum_projR vC l
  -- `projE' x = π v`
  have hx : projE' (fun a => y (Sum.inl a)) = πv := by
    funext a
    have hya : ∀ b, y (Sum.inl b) = πv b + ζ (Sum.inr (Sum.inl (listOf b))) := fun b => by
      simp only [y, Φpoly, Sum.elim_inl, xZ, map_add, eval_projR, cZ, vZ, eval_X]; rfl
    simp only [projE', hya]
    rw [Finset.sum_add_distrib, hπ0, zero_add,
      Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2], Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (card_list_ne (hm (listOf a)))]
    ring
  -- list sums of `p`
  set tC : Fin 3 → ℂ := fun l => ζ' (Sum.inr l)
  have hp : ∀ l, listSum l (fun a => y (Sum.inr a)) =
      tC l - ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), ((T.startOf b : ℝ) : ℂ) * πv b := by
    intro l
    rw [listSum_apply]
    have hyb : ∀ b, y (Sum.inr b) = (tC (listOf b) - ∑ b' ∈ Finset.univ.filter
        (fun b' : Idx m₁ m₂ m₃ => listOf b' = listOf b), ((T.startOf b' : ℝ) : ℂ) * πv b') *
          eVec (listOf b) b + projR (fun b => ζ (Sum.inr (Sum.inr b))) b := fun b => by
      simp only [y, Φpoly, Sum.elim_inr, pZ, map_add, map_mul, map_sub, map_sum, eval_projR, eval_C, tZ,
        qZ, vZ, eval_X]; rfl
    rw [Finset.sum_congr rfl fun b hb => by rw [hyb, (Finset.mem_filter.1 hb).2], Finset.sum_add_distrib,
      ← Finset.mul_sum, listSum_projR, add_zero]
    obtain ⟨a₀, ha₀⟩ := hm l
    rw [sum_eVec ha₀, mul_one]
  -- the matrix
  have hmat : ∀ a b, (contract (T.Sexp (F := ℂ)) (projE' fun a => y (Sum.inl a)) +
      contract Jform fun a => y (Sum.inr a)) a b = MvPolynomial.eval ζ' (Mbar T a b) := by
    intro a b
    rw [Matrix.add_apply, hx, contract_Sexp T πv hπ0]
    have hJ : contract Jform (fun u => algebraMap ℝ ℂ (T.startOf u) * πv u) a b +
        contract Jform (fun a => y (Sum.inr a)) a b =
        contract Jform (fun u => tC (listOf u) * eVec (listOf u) u) a b := by
      have e1 : contract Jform (fun u => algebraMap ℝ ℂ (T.startOf u) * πv u) a b +
          contract Jform (fun a => y (Sum.inr a)) a b =
          contract Jform ((fun u => algebraMap ℝ ℂ (T.startOf u) * πv u) + fun u => y (Sum.inr u)) a b := by
        simp only [contract, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [e1]
      apply contract_J_congr
      intro l
      obtain ⟨a₀, ha₀⟩ := hm l
      have hR : listSum l (fun u : Idx m₁ m₂ m₃ => tC (listOf u) * eVec (listOf u) u) = tC l := by
        rw [listSum_apply, Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2],
          ← Finset.mul_sum, sum_eVec ha₀, mul_one]
      rw [map_add, hp, hR, listSum_apply]
      simp [Complex.coe_algebraMap]
    rw [add_assoc, hJ]
    simp only [Mbar, map_sum, map_add, map_mul, eval_C, eval_piV, teP, eval_X, contract]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [πv, vC, tC, ζ']; ring
  -- the kernel vector with sums `r`
  have hmem : (fun l : Fin 3 => listSum l (fun a => y (Sum.inr a)) + Rsp.F l (projE' fun a => y (Sum.inl a))) ∈
      Submodule.span ℂ {(fun l : Fin 3 => listSum l (fun a => y (Sum.inr a)) +
        Rsp.F l (projE' fun a => y (Sum.inl a)))} := Submodule.mem_span_singleton_self _
  rw [← hspan, Submodule.mem_map] at hmem
  obtain ⟨yC, hyC, hyCs⟩ := hmem
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hyC
  have hD : ∀ l, MvPolynomial.eval ζ' (DrP Rsp l) = MvPolynomial.eval πv (Rsp.den l) := fun l => by
    rw [DrP, eval_aeval_piV]
  have hDne : ∀ l, MvPolynomial.eval ζ' (DrP Rsp l) ≠ 0 := fun l => by
    rw [hD]; have := hden l; rwa [hx] at this
  have hN : ∀ l, MvPolynomial.eval ζ' (NrP T Rsp l) = (listSum l (fun a => y (Sum.inr a)) +
      Rsp.F l (projE' fun a => y (Sum.inl a))) * MvPolynomial.eval ζ' (DrP Rsp l) := by
    intro l
    have hd := hDne l
    rw [NrP, hp, hx, SeparatedResponse.F]
    simp only [map_add, map_mul, map_sub, map_sum, eval_C, eval_X, eval_piV, eval_aeval_piV]
    rw [hD] at hd ⊢
    field_simp
    ring
  refine ⟨hDne, yC, fun a => ?_, fun l => ?_⟩
  · have := congrFun hyC a
    simpa only [Matrix.mulVec, dotProduct, hmat, Pi.zero_apply] using this
  · have := congrFun hyCs l
    simp only [LinearMap.pi_apply] at this
    rw [hN l, ← this, listSum_apply]
    ring

/-! ### polynomial systems solvable at generic points -/

section Aug

variable {F : Type*} [Field F] {r c : Type*} [Fintype r] [Fintype c]

/-- the augmented matrix `[b | A]` -/
def augM (A : Matrix r c F) (b : r → F) : Matrix r (Option c) F := Matrix.of fun i o => Option.elim o (b i) (A i)

theorem augM_mulVec (A : Matrix r c F) (b : r → F) (z : Option c → F) :
    augM A b *ᵥ z = z none • b + A *ᵥ (fun j => z (some j)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, augM, Matrix.of_apply, Fintype.sum_option, Option.elim, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem range_le_augM (A : Matrix r c F) (b : r → F) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range (augM A b).mulVecLin := by
  rintro _ ⟨y, rfl⟩
  refine ⟨fun o => Option.elim o 0 y, ?_⟩
  rw [Matrix.mulVecLin_apply, augM_mulVec]
  simp [Matrix.mulVecLin_apply]

theorem rank_augM_of_solvable (A : Matrix r c F) (b : r → F) (y : c → F) (h : A *ᵥ y = b) :
    (augM A b).rank = A.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  have heq : LinearMap.range (augM A b).mulVecLin = LinearMap.range A.mulVecLin := by
    refine le_antisymm ?_ (range_le_augM A b)
    rintro _ ⟨z, rfl⟩
    refine ⟨z none • y + fun j => z (some j), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, augM_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, h]
  rw [heq]

theorem solvable_of_rank_augM (A : Matrix r c F) (b : r → F) (h : (augM A b).rank = A.rank) :
    ∃ y, A *ᵥ y = b := by
  have heq : LinearMap.range A.mulVecLin = LinearMap.range (augM A b).mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq (range_le_augM A b)
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, h]
  have hb : b ∈ LinearMap.range (augM A b).mulVecLin := by
    classical
    refine ⟨fun o => if o = none then 1 else 0, ?_⟩
    rw [Matrix.mulVecLin_apply, augM_mulVec]
    have h0 : (fun j : c => if (some j : Option c) = none then (1 : F) else 0) = 0 := by funext j; simp
    rw [h0, Matrix.mulVec_zero]
    simp
  rw [← heq] at hb
  obtain ⟨y, hy⟩ := hb
  exact ⟨y, hy⟩

end Aug

theorem eval_aeval_gen {σ τ : Type*} (ζ : τ → ℂ) (g : σ → MvPolynomial τ ℂ) (f : MvPolynomial σ ℂ) :
    MvPolynomial.eval ζ (aeval g f) = MvPolynomial.eval (fun i => MvPolynomial.eval ζ (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem exists_ne_of_ne {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p ≠ 0) : ∃ x, MvPolynomial.eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x => by rw [h x, map_zero])

/-- the matrix `[M̄ ; den_l 1_l]` over `ℂ[v,t]` -/
def Aaug (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) :
    Matrix (Idx m₁ m₂ m₃ ⊕ Fin 3) (Idx m₁ m₂ m₃) (Rvt m₁ m₂ m₃) := fun i b =>
  match i with
  | Sum.inl a => Mbar T a b
  | Sum.inr l => if listOf b = l then DrP Rsp l else 0

/-- the right-hand side `(0 ; num_l)` -/
def bAug (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Idx m₁ m₂ m₃ ⊕ Fin 3 → Rvt m₁ m₂ m₃ :=
  fun i => match i with
  | Sum.inl _ => 0
  | Sum.inr l => NrP T Rsp l

/-- **a kernel vector of `M̄` with sums the response** -/
theorem kernel_vec (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp)
    (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    ∃ w : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃, (∀ a, ∑ b, algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b) * w b = 0) ∧
      ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), w a = rRespE T Rsp l := by
  classical
  obtain ⟨g₀, hg₀, hP⟩ := hR
  have hG := G_ne_zero T hm hg₀
  obtain ⟨ζ₀, hζ₀⟩ := exists_ne_of_ne hG
  set G' : Rvt m₁ m₂ m₃ := aeval (Sum.elim X (fun c => C (ζ₀ (Sum.inr c)))) (aeval (Φpoly T) g₀) with hG'def
  have hG'ev : ∀ ζ' : Zv m₁ m₂ m₃ → ℂ, MvPolynomial.eval ζ' G' =
      MvPolynomial.eval (Sum.elim ζ' (fun c => ζ₀ (Sum.inr c))) (aeval (Φpoly T) g₀) := by
    intro ζ'
    rw [hG'def, eval_aeval_gen]
    refine congrArg (fun z => MvPolynomial.eval z (aeval (Φpoly T) g₀)) ?_
    funext i; rcases i with i | i <;> simp
  have hG'0 : G' ≠ 0 := by
    intro h0
    have := hG'ev (fun i => ζ₀ (Sum.inl i))
    rw [h0, map_zero] at this
    apply hζ₀
    rw [this]
    refine congrArg (fun z => MvPolynomial.eval z (aeval (Φpoly T) g₀)) ?_
    funext i; rcases i with i | i <;> rfl
  set A := Aaug T Rsp
  set B : Matrix (Idx m₁ m₂ m₃ ⊕ Fin 3) (Option (Idx m₁ m₂ m₃)) (Rvt m₁ m₂ m₃) :=
    Matrix.of fun i o => Option.elim o (bAug T Rsp i) (A i)
  have hgen := ((generically_rank_eval_eq_genRank A).and (generically_rank_eval_eq_genRank B)).and
    (show Generically (σ := Zv m₁ m₂ m₃) (K := ℂ) fun ζ' => MvPolynomial.eval ζ' G' ≠ 0 from
      ⟨G', hG'0, fun _ h => h⟩)
  obtain ⟨p₀, hp₀, hP₀⟩ := hgen
  obtain ⟨ζ', hζ'⟩ := exists_ne_of_ne hp₀
  obtain ⟨⟨hrA, hrB⟩, hGζ⟩ := hP₀ ζ' hζ'
  set ζ : ZZ m₁ m₂ m₃ → ℂ := Sum.elim ζ' (fun c => ζ₀ (Sum.inr c))
  have hζ : MvPolynomial.eval ζ (aeval (Φpoly T) g₀) ≠ 0 := by rw [← hG'ev]; exact hGζ
  obtain ⟨hDne, yC, hy1, hy2⟩ := solvable_at T Rsp hm (fun xp hxp => hP xp hxp) ζ hζ
  have hζl : (fun i => ζ (Sum.inl i)) = ζ' := rfl
  rw [hζl] at hDne hy1 hy2
  -- solvable at `ζ'`
  have hsolv : (A.map (MvPolynomial.eval ζ')) *ᵥ yC = fun i => MvPolynomial.eval ζ' (bAug T Rsp i) := by
    funext i
    rcases i with a | l
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Aaug, bAug, map_zero]
      exact hy1 a
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Aaug, bAug]
      rw [← hy2 l, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
  have hrk := rank_augM_of_solvable _ _ yC hsolv
  have hBmap : B.map (MvPolynomial.eval ζ') =
      augM (A.map (MvPolynomial.eval ζ')) (fun i => MvPolynomial.eval ζ' (bAug T Rsp i)) := by
    ext i o; cases o <;> rfl
  rw [← hBmap, hrA, hrB] at hrk
  -- over `ℂ(v,t)`
  have hBK : B.map (algebraMap _ (Kvt m₁ m₂ m₃)) =
      augM (A.map (algebraMap _ (Kvt m₁ m₂ m₃))) (fun i => algebraMap _ (Kvt m₁ m₂ m₃) (bAug T Rsp i)) := by
    ext i o; cases o <;> rfl
  have hrkK : (augM (A.map (algebraMap _ (Kvt m₁ m₂ m₃)))
      (fun i => algebraMap _ (Kvt m₁ m₂ m₃) (bAug T Rsp i))).rank = (A.map (algebraMap _ (Kvt m₁ m₂ m₃))).rank := by
    rw [← hBK]; exact hrk
  obtain ⟨w, hw⟩ := solvable_of_rank_augM _ _ hrkK
  have hD : ∀ l, DrP Rsp l ≠ 0 := fun l h => hDne l (by rw [h, map_zero])
  refine ⟨w, fun a => ?_, fun l => ?_⟩
  · have := congrFun hw (Sum.inl a)
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Aaug, bAug, map_zero] using this
  · have := congrFun hw (Sum.inr l)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Aaug, bAug] at this
    have hDl : algebraMap _ (Kvt m₁ m₂ m₃) (DrP Rsp l) ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hD l
    rw [rRespE_mul T Rsp l (hD l)] at this
    have e : ∑ b, algebraMap _ (Kvt m₁ m₂ m₃) (if listOf b = l then DrP Rsp l else 0) * w b =
        algebraMap _ (Kvt m₁ m₂ m₃) (DrP Rsp l) *
          ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), w a := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [e, mul_comm (rRespE T Rsp l)] at this
    exact mul_left_cancel₀ hDl this

end PI

end S3
