import P.S3.PolarI2

/-!
# S3/PolarI3 — B3.14 (i), second half: kernel sums of `M̄` are proportional to the response

`kernel_sums`: from `IsLineResponse T Rsp` (a statement at generic *complex* points `(x, p)`),
every `w ∈ ℂ(v,t)^D` with `M̄ w = 0` has list sums `r_l g`, `r_l = t_l + α_l(π v)` (`rRespE`), for one `g`.

Transfer to the generic point: the polynomial map `ζ = (v, t, c, q) ↦ (x, p)`,
`x = π v + c_l 1_l`, `p = (t_l − Σ_{a∈l} b_a (πv)_a) e_l + π q`, is onto `ℂ^D × ℂ^D`, so the generic polynomial
`g₀` of `IsLineResponse` pulls back to `G ≠ 0`. Where `G(ζ) ≠ 0`, `projE' x = π v`, the matrix of
`IsLineResponse` at `(x, p)` is `M̄(v, t)` and `u(p) + F(v) = r(v, t)`; so the `2×2` minors of
`(u(w'), r)` (cleared of denominators) vanish there, hence vanish identically.
-/

open MvPolynomial Circle

noncomputable section

namespace S3

namespace PI

open PV

variable {m₁ m₂ m₃ : ℕ}

/-- variables `(v, t)` and `(c, q)` -/
abbrev Zv (m₁ m₂ m₃ : ℕ) := Idx m₁ m₂ m₃ ⊕ Fin 3
abbrev Zcq (m₁ m₂ m₃ : ℕ) := Fin 3 ⊕ Idx m₁ m₂ m₃
abbrev ZZ (m₁ m₂ m₃ : ℕ) := Zv m₁ m₂ m₃ ⊕ Zcq m₁ m₂ m₃

/-- the projection `w ↦ w − u_l(w) e_l` on vectors over any commutative ring with a `ℂ`-algebra structure -/
def projR {R : Type*} [CommRing R] [Algebra ℂ R] (f : Idx m₁ m₂ m₃ → R) (a : Idx m₁ m₂ m₃) : R :=
  f a - (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), f b) *
    algebraMap ℂ R (eVec (listOf a) a)

theorem map_projR {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] (ρ : R →ₐ[ℂ] S)
    (f : Idx m₁ m₂ m₃ → R) (a : Idx m₁ m₂ m₃) : ρ (projR f a) = projR (fun b => ρ (f b)) a := by
  simp [projR, map_sum]

theorem listSum_projR {R : Type*} [CommRing R] [Algebra ℂ R] (f : Idx m₁ m₂ m₃ → R) (l : Fin 3) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), projR f a = 0 := by
  by_cases h : ∃ a₀ : Idx m₁ m₂ m₃, listOf a₀ = l
  · obtain ⟨a₀, ha₀⟩ := h
    rw [Finset.sum_congr rfl fun u hu => by rw [projR, (Finset.mem_filter.1 hu).2]]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum, sum_eVec ha₀, map_one, mul_one, sub_self]
  · push_neg at h
    rw [Finset.filter_false_of_mem fun u _ => h u, Finset.sum_empty]

/-- the coordinates of `(x, p)` as polynomials in `ζ = (v, t, c, q)` -/
def vZ (a : Idx m₁ m₂ m₃) : MvPolynomial (ZZ m₁ m₂ m₃) ℂ := X (Sum.inl (Sum.inl a))
def tZ (l : Fin 3) : MvPolynomial (ZZ m₁ m₂ m₃) ℂ := X (Sum.inl (Sum.inr l))
def cZ (l : Fin 3) : MvPolynomial (ZZ m₁ m₂ m₃) ℂ := X (Sum.inr (Sum.inl l))
def qZ (a : Idx m₁ m₂ m₃) : MvPolynomial (ZZ m₁ m₂ m₃) ℂ := X (Sum.inr (Sum.inr a))

def xZ (T : Trio m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) : MvPolynomial (ZZ m₁ m₂ m₃) ℂ :=
  projR vZ a + cZ (listOf a)

def pZ (T : Trio m₁ m₂ m₃) (a : Idx m₁ m₂ m₃) : MvPolynomial (ZZ m₁ m₂ m₃) ℂ :=
  (tZ (listOf a) - ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a),
    C ((T.startOf b : ℝ) : ℂ) * projR vZ b) * C (eVec (listOf a) a) + projR qZ a

def Φpoly (T : Trio m₁ m₂ m₃) : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → MvPolynomial (ZZ m₁ m₂ m₃) ℂ :=
  Sum.elim (xZ T) (pZ T)

theorem eval_aeval_ZZ (ζ : ZZ m₁ m₂ m₃ → ℂ) {σ : Type*} (g : σ → MvPolynomial (ZZ m₁ m₂ m₃) ℂ)
    (f : MvPolynomial σ ℂ) : MvPolynomial.eval ζ (aeval g f) = MvPolynomial.eval (fun i => MvPolynomial.eval ζ (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem eval_projR (ζ : ZZ m₁ m₂ m₃ → ℂ) (f : Idx m₁ m₂ m₃ → MvPolynomial (ZZ m₁ m₂ m₃) ℂ) (a : Idx m₁ m₂ m₃) :
    MvPolynomial.eval ζ (projR f a) = projR (fun b => MvPolynomial.eval ζ (f b)) a := by
  simp [projR, map_sum]

theorem projR_of_zero {f : Idx m₁ m₂ m₃ → ℂ}
    (hf : ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), f a = 0) (a : Idx m₁ m₂ m₃) :
    projR f a = f a := by
  rw [projR, hf, zero_mul, sub_zero]

theorem card_list_ne {l : Fin 3} (hm : ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    ((Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l)).card : ℂ) ≠ 0 := by
  obtain ⟨a, ha⟩ := hm
  exact_mod_cast (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩).ne'

/-- **the parametrization is onto** -/
theorem Φ_onto (T : Trio m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (y : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ) :
    ∃ ζ : ZZ m₁ m₂ m₃ → ℂ, ∀ i, MvPolynomial.eval ζ (Φpoly T i) = y i := by
  classical
  set x : Idx m₁ m₂ m₃ → ℂ := fun a => y (Sum.inl a)
  set p : Idx m₁ m₂ m₃ → ℂ := fun a => y (Sum.inr a)
  set mean : Fin 3 → ℂ := fun l => (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), x b) /
    ((Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l)).card : ℂ)
  set vC : Idx m₁ m₂ m₃ → ℂ := fun a => x a - mean (listOf a)
  have hv0 : ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), vC a = 0 := by
    intro l
    rw [Finset.sum_congr rfl fun a ha => by rw [show vC a = x a - mean l by simp [vC, (Finset.mem_filter.1 ha).2]],
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [mean]; field_simp [card_list_ne (hm l)]; ring
  set tC : Fin 3 → ℂ := fun l => (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), p b) +
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), ((T.startOf b : ℝ) : ℂ) * vC b
  refine ⟨Sum.elim (Sum.elim vC tC) (Sum.elim mean p), fun i => ?_⟩
  rcases i with a | a
  · simp only [Φpoly, Sum.elim_inl, xZ, map_add, eval_projR, cZ, vZ, eval_X, Sum.elim_inl, Sum.elim_inr]
    rw [projR_of_zero hv0]; simp [vC, x]
  · simp only [Φpoly, Sum.elim_inr, pZ, map_add, map_mul, map_sub, map_sum, eval_projR, eval_C, tZ, qZ, vZ,
      eval_X, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_congr rfl fun b _ => by rw [projR_of_zero hv0]]
    simp only [tC, add_sub_cancel_right, projR, p, Algebra.algebraMap_self, RingHom.id_apply]
    ring

theorem G_ne_zero (T : Trio m₁ m₂ m₃) (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    {g₀ : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ} (hg₀ : g₀ ≠ 0) : aeval (Φpoly T) g₀ ≠ 0 := by
  intro h
  apply hg₀
  apply MvPolynomial.funext
  intro y
  obtain ⟨ζ, hζ⟩ := Φ_onto T hm y
  have := congrArg (MvPolynomial.eval ζ) h
  rw [eval_aeval_ZZ, map_zero] at this
  rw [map_zero, ← this]
  exact congrArg (fun z => MvPolynomial.eval z g₀) (funext fun i => (hζ i).symm)

/-- the response with cleared denominator: `r_l = NrP / DrP` -/
def DrP (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) : Rvt m₁ m₂ m₃ := aeval piV (Rsp.den l)

def NrP (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) : Rvt m₁ m₂ m₃ :=
  (X (Sum.inr l) - ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
    C ((T.startOf a : ℝ) : ℂ) * piV a) * DrP Rsp l + aeval piV (Rsp.num l)

/-- the list sums of a polynomial vector -/
def uwP (w' : Idx m₁ m₂ m₃ → Rvt m₁ m₂ m₃) (l : Fin 3) : Rvt m₁ m₂ m₃ :=
  ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), w' a

/-- the cleared `2×2` minors -/
def minorP (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (w' : Idx m₁ m₂ m₃ → Rvt m₁ m₂ m₃)
    (l l' : Fin 3) : Rvt m₁ m₂ m₃ :=
  uwP w' l * NrP T Rsp l' * DrP Rsp l - uwP w' l' * NrP T Rsp l * DrP Rsp l'

theorem eval_piV (ζ' : Zv m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    MvPolynomial.eval ζ' (piV a) = projR (fun b => ζ' (Sum.inl b)) a := by
  rw [piV, red0_polarSubE]; simp [projR, map_sum]

theorem eval_aeval_piV (ζ' : Zv m₁ m₂ m₃ → ℂ) (f : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    MvPolynomial.eval ζ' (aeval piV f) = MvPolynomial.eval (projR (fun b => ζ' (Sum.inl b))) f := by
  have : ∀ g : MvPolynomial (Idx m₁ m₂ m₃) ℂ, MvPolynomial.eval ζ' (aeval piV g) =
      MvPolynomial.eval (fun a => MvPolynomial.eval ζ' (piV a)) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [this]; exact congrArg (fun z => MvPolynomial.eval z f) (funext fun a => eval_piV ζ' a)

/-- **the minors vanish where `G ≠ 0`** -/
theorem minor_at (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    {g₀ : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ}
    (hP : ∀ xp, MvPolynomial.eval xp g₀ ≠ 0 →
      (∀ l, MvPolynomial.eval (projE' fun a => xp (Sum.inl a)) (Rsp.den l) ≠ 0) ∧
      Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (projE' fun a => xp (Sum.inl a)) +
          contract Jform fun a => xp (Sum.inr a)))) =
      Submodule.span ℂ {(fun l : Fin 3 => listSum l (fun a => xp (Sum.inr a)) +
        Rsp.F l (projE' fun a => xp (Sum.inl a)))})
    (w' : Idx m₁ m₂ m₃ → Rvt m₁ m₂ m₃) (hw' : ∀ a, ∑ b, Mbar T a b * w' b = 0)
    (ζ : ZZ m₁ m₂ m₃ → ℂ) (hζ : MvPolynomial.eval ζ (aeval (Φpoly T) g₀) ≠ 0) :
    (∀ l, MvPolynomial.eval (fun i => ζ (Sum.inl i)) (DrP Rsp l) ≠ 0) ∧
    ∀ l l', MvPolynomial.eval (fun i => ζ (Sum.inl i)) (minorP T Rsp w' l l') = 0 := by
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
  -- the kernel vector
  set wC : Idx m₁ m₂ m₃ → ℂ := fun b => MvPolynomial.eval ζ' (w' b)
  have hker : wC ∈ LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) (projE' fun a => y (Sum.inl a)) +
      contract Jform fun a => y (Sum.inr a))) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext a
    have := congrArg (MvPolynomial.eval ζ') (hw' a)
    simp only [map_sum, map_mul, map_zero] at this
    simp only [Matrix.mulVec, dotProduct, hmat, Pi.zero_apply]
    exact this
  have hmem := Submodule.mem_map_of_mem (f := LinearMap.pi fun l : Fin 3 =>
    (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)) hker
  rw [hspan, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc' : ∀ l, MvPolynomial.eval ζ' (uwP w' l) = c * (listSum l (fun a => y (Sum.inr a)) +
      Rsp.F l (projE' fun a => y (Sum.inl a))) := by
    intro l
    have := congrFun hc l
    simp only [Pi.smul_apply, smul_eq_mul, LinearMap.pi_apply] at this
    rw [uwP, map_sum, this]; rfl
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
  refine ⟨hDne, fun l l' => ?_⟩
  simp only [minorP, map_sub, map_mul, hc', hN]
  ring

theorem rRespE_mul (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3)
    (hD : DrP Rsp l ≠ 0) :
    algebraMap _ (Kvt m₁ m₂ m₃) (NrP T Rsp l) = rRespE T Rsp l * algebraMap _ (Kvt m₁ m₂ m₃) (DrP Rsp l) := by
  have hvv : (fun a : Idx m₁ m₂ m₃ => (X (Sum.inl a) - (∑ b ∈ Finset.univ.filter
      (fun b : Idx m₁ m₂ m₃ => listOf b = listOf a), X (Sum.inl b)) * C (eVec (listOf a) a) :
        MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ)) = piV := funext fun a => (red0_polarSubE a).symm
  have hD' : algebraMap _ (Kvt m₁ m₂ m₃) (DrP Rsp l) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hD
  have e : rRespE T Rsp l = algebraMap _ (Kvt m₁ m₂ m₃) (X (Sum.inr l) : Rvt m₁ m₂ m₃) +
      algebraMap _ (Kvt m₁ m₂ m₃) (aeval piV (Rsp.num l)) / algebraMap _ (Kvt m₁ m₂ m₃) (DrP Rsp l) -
      ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
        algebraMap _ (Kvt m₁ m₂ m₃) (C ((T.startOf a : ℝ) : ℂ) : Rvt m₁ m₂ m₃) *
          algebraMap _ (Kvt m₁ m₂ m₃) (piV a) := by
    unfold rRespE
    simp only [DrP, piV, red0_polarSubE]
    rw [hvv]
  rw [e, NrP]
  simp only [map_add, map_mul, map_sub, map_sum]
  field_simp
  ring

/-- **kernel sums of `M̄` over `ℂ(v,t)` are proportional to the response** -/
theorem kernel_sums (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp)
    (hm : ∀ l, ∃ a : Idx m₁ m₂ m₃, listOf a = l) (w : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃)
    (hw : ∀ a, ∑ b, algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b) * w b = 0) :
    ∃ g : Kvt m₁ m₂ m₃, ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), w a =
      rRespE T Rsp l * g := by
  classical
  obtain ⟨g₀, hg₀, hP⟩ := hR
  have hG := G_ne_zero T hm hg₀
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ : ZZ m₁ m₂ m₃ → ℂ, MvPolynomial.eval ζ (aeval (Φpoly T) g₀) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hG (MvPolynomial.funext fun ζ => by rw [h ζ, map_zero])
  -- clear denominators
  obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Rvt m₁ m₂ m₃))
    (Finset.univ : Finset (Idx m₁ m₂ m₃)) w
  choose w' hw'eq using fun i => hint i (Finset.mem_univ i)
  have hd0 : algebraMap _ (Kvt m₁ m₂ m₃) d ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact nonZeroDivisors.ne_zero hd
  have hw'' : ∀ i, algebraMap _ (Kvt m₁ m₂ m₃) (w' i) = algebraMap _ _ d * w i := fun i => by
    rw [hw'eq i, Algebra.smul_def]
  have hw' : ∀ a, ∑ b, Mbar T a b * w' b = 0 := by
    intro a
    apply IsFractionRing.injective (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)
    rw [map_zero, map_sum]
    simp only [map_mul, hw'']
    rw [show ∑ b, algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b) * (algebraMap _ _ d * w b) =
      algebraMap _ _ d * ∑ b, algebraMap _ (Kvt m₁ m₂ m₃) (Mbar T a b) * w b by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring, hw a, mul_zero]
  have hDne : ∀ l, DrP Rsp l ≠ 0 := fun l h => by
    have := (minor_at T Rsp hm (fun xp hxp => hP xp hxp) w' hw' ζ₀ hζ₀).1 l
    rw [h, map_zero] at this; exact this rfl
  have hmin : ∀ l l', minorP T Rsp w' l l' = 0 := by
    intro l l'
    have h0 : rename Sum.inl (minorP T Rsp w' l l') * aeval (Φpoly T) g₀ = 0 := by
      apply MvPolynomial.funext
      intro ζ
      rw [map_mul, eval_rename, map_zero]
      by_cases hz : MvPolynomial.eval ζ (aeval (Φpoly T) g₀) = 0
      · rw [hz, mul_zero]
      · rw [show (ζ ∘ Sum.inl) = (fun i => ζ (Sum.inl i)) from rfl,
          (minor_at T Rsp hm (fun xp hxp => hP xp hxp) w' hw' ζ hz).2 l l', zero_mul]
    exact rename_injective _ Sum.inl_injective (by rw [(mul_eq_zero.1 h0).resolve_right hG, map_zero])
  -- in `ℂ(v,t)`
  set U : Fin 3 → Kvt m₁ m₂ m₃ := fun l =>
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), w a with hU
  have hUw : ∀ l, algebraMap _ (Kvt m₁ m₂ m₃) (uwP w' l) = algebraMap _ _ d * U l := fun l => by
    rw [uwP, map_sum, hU, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => hw'' a
  have hrel : ∀ l l', U l * rRespE T Rsp l' = U l' * rRespE T Rsp l := by
    intro l l'
    have h := congrArg (algebraMap _ (Kvt m₁ m₂ m₃)) (hmin l l')
    rw [minorP, map_zero, map_sub, map_mul, map_mul, map_mul, map_mul, hUw, hUw,
      rRespE_mul T Rsp l' (hDne l'), rRespE_mul T Rsp l (hDne l), sub_eq_zero] at h
    have hDl : algebraMap _ (Kvt m₁ m₂ m₃) (DrP Rsp l) ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hDne l
    have hDl' : algebraMap _ (Kvt m₁ m₂ m₃) (DrP Rsp l') ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hDne l'
    have := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd0 hDl) hDl')
      (show U l * rRespE T Rsp l' * (algebraMap _ _ d * algebraMap _ _ (DrP Rsp l) *
          algebraMap _ _ (DrP Rsp l')) =
        U l' * rRespE T Rsp l * (algebraMap _ _ d * algebraMap _ _ (DrP Rsp l) *
          algebraMap _ _ (DrP Rsp l')) by linear_combination h)
    exact this
  refine ⟨U 0 / rRespE T Rsp 0, fun l => ?_⟩
  have hr0 := rRespE_ne_zero T Rsp 0
  show U l = _
  rw [mul_div_assoc', eq_div_iff hr0, hrel l 0, mul_comm]

end PI

end S3
