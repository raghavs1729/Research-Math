import P.QA.QuarterNV
import P.QA.CabSecond
import P.QA.Bounds

/-!
# QA/NVGen — directions whose sign blocks have rank `b_D` (input 2 of `QA.QuarterPInput`, completed)

* `Good 𝓛 U ξ₀ A b il`: some pairs `(p_α, q_α)` in `A (il α)` have a combination of second forms of rank `≥ b`; it is
  attained (`exists_good_D`, `exists_good_E`) and stable under adding pairs (`Good.append_left`, `Good.append_right`).
* `good_D_point`: at some `(z, x, p, q)` over `ℂ` with `Im z > 0`, `ι_x τ_z` has rank `2r` and every sign pattern of
  the pairs has second forms of rank `b_D`. The rank of `𝖡` is read off the matrix `Θ` (`QA.ThM`, `QA.rank_Theta_max`),
  whose entries are polynomials in `(z, x, p, q)`; a product of nonzero minors has a nonzero value.
* `quarter_nonvanishing`: input 2.
-/

open Matrix Circle Module

noncomputable section

namespace QA

section good

variable {F : Type*} [Field F] {X D : Type*} [AddCommGroup X] [Module F X] [AddCommGroup D] [Module F D]
  [FiniteDimensional F D] [Infinite F]

/-- a combination of second forms with pairs in `A (il α)` has rank `≥ b` -/
def Good (𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F) (U : Submodule F D) (ξ₀ : X) (A : Fin 3 → Submodule F X) (b : ℕ)
    {N : ℕ} (il : Fin N → Fin 3) : Prop :=
  ∃ (p q : Fin N → X) (Z : Fin N → D →ₗ[F] D), (∀ α, p α ∈ A (il α)) ∧ (∀ α, q α ∈ A (il α)) ∧
    ThetaData 𝓛 U U ξ₀ p q Z ∧ b ≤ finrank F (LinearMap.range (BonKer 𝓛 U ξ₀ p Z))

variable {𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F} {U : Submodule F D} {ξ₀ : X} {A : Fin 3 → Submodule F X} {b N N' : ℕ}

theorem Good.append_right {il : Fin N → Fin 3} (h : Good 𝓛 U ξ₀ A b il) (jl : Fin N' → Fin 3) :
    Good 𝓛 U ξ₀ A b (Fin.append il jl) := by
  obtain ⟨p, q, Z, hp, hq, hd, hr⟩ := h
  have e : BonKer 𝓛 U ξ₀ (Fin.append p (0 : Fin N' → X)) (Fin.append Z (0 : Fin N' → D →ₗ[F] D)) =
      BonKer 𝓛 U ξ₀ p Z := by
    ext h l
    rw [BonKer_apply, BonKer_apply, Fin.sum_univ_add]
    simp
  refine ⟨Fin.append p 0, Fin.append q 0, Fin.append Z 0, fun α => ?_, fun α => ?_, ⟨hd.hUW, hd.skew, fun α => ?_,
    fun α => ?_, fun α => ?_⟩, by rw [e]; exact hr⟩
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simpa using hp α
    · simp
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simpa using hq α
    · simp
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simpa using hd.killp α
    · simp
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simpa using hd.memZ α
    · simp
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simpa using hd.solZ α
    · simp

theorem Good.append_left {il : Fin N → Fin 3} (h : Good 𝓛 U ξ₀ A b il) (jl : Fin N' → Fin 3) :
    Good 𝓛 U ξ₀ A b (Fin.append jl il) := by
  obtain ⟨p, q, Z, hp, hq, hd, hr⟩ := h
  have e : BonKer 𝓛 U ξ₀ (Fin.append (0 : Fin N' → X) p) (Fin.append (0 : Fin N' → D →ₗ[F] D) Z) =
      BonKer 𝓛 U ξ₀ p Z := by
    ext h l
    rw [BonKer_apply, BonKer_apply, Fin.sum_univ_add]
    simp
  refine ⟨Fin.append 0 p, Fin.append 0 q, Fin.append 0 Z, fun α => ?_, fun α => ?_, ⟨hd.hUW, hd.skew, fun α => ?_,
    fun α => ?_, fun α => ?_⟩, by rw [e]; exact hr⟩
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simp
    · simpa using hp α
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simp
    · simpa using hq α
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simp
    · simpa using hd.killp α
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simp
    · simpa using hd.memZ α
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) α
    · simp
    · simpa using hd.solZ α

end good

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

instance : Infinite (Kx m₁ m₂ m₃) := Infinite.of_injective _ (algebraMap ℂ _).injective
instance : Infinite (Kzx m₁ m₂ m₃) := Infinite.of_injective _ (algebraMap ℂ _).injective

/-- good for `b_D` -/
def GoodD {N : ℕ} (il : Fin N → Fin 3) : Prop :=
  Good (tri (T.tauZ (zg : Kzx m₁ m₂ m₃))) ⊤ xg onList (bDs T) il

/-- good for `b_E` -/
def GoodE {N : ℕ} (il : Fin N → Fin 3) : Prop :=
  Good (S3 (L := Kx m₁ m₂ m₃) T) (EL m₁ m₂ m₃ (Kx m₁ m₂ m₃)) genE
    (fun i => onList i ⊓ EL m₁ m₂ m₃ (Kx m₁ m₂ m₃)) (bEs T) il

theorem exists_good_D : ∃ (N : ℕ) (il : Fin N → Fin 3), GoodD T il := by
  obtain ⟨N, p, q, Z, hpq, hd, hr⟩ := exists_bMax (maxFam_D T) (pairsIn ⊤)
    (by rintro p q c ⟨l, hp, hq⟩; exact ⟨l, Submodule.smul_mem _ c hp, hq⟩) (fun _ _ _ => ⟨trivial, trivial⟩)
  choose i hi using hpq
  exact ⟨N, i, p, q, Z, fun α => (hi α).1.1, fun α => (hi α).2.1, hd, hr.ge⟩

theorem exists_good_E (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2) :
    ∃ (N : ℕ) (il : Fin N → Fin 3), GoodE T il := by
  obtain ⟨N, p, q, Z, hpq, hd, hr⟩ := exists_bMax (maxFam_E T (maxPt_genE T h₁ h₂ h₃ hr)) (pairsIn zeroSum)
    (by rintro p q c ⟨l, hp, hq⟩; exact ⟨l, Submodule.smul_mem _ c hp, hq⟩)
    (by rintro p q ⟨l, hp, hq⟩; exact ⟨hp.2, hq.2⟩)
  choose i hi using hpq
  exact ⟨N, i, p, q, Z, fun α => (hi α).1, fun α => (hi α).2, hd, hr.ge⟩

section signs

variable {N : ℕ}

/-- the sign of the pair `α` in the pattern `e` -/
def sgn {R : Type*} [CommRing R] (e : Fin N → Fin 2) (α : Fin N) : R := if e α = 0 then 1 else -1

theorem sgn_mul_self {R : Type*} [CommRing R] (e : Fin N → Fin 2) (α : Fin N) :
    (sgn e α : R) * sgn e α = 1 := by simp only [sgn]; split_ifs <;> ring

theorem sgn_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (e : Fin N → Fin 2) (α : Fin N) :
    f (sgn e α) = sgn e α := by simp only [sgn]; split_ifs <;> simp

/-- change the signs of the parameters of the first directions -/
def signPt {τ R : Type*} [CommRing R] (e : Fin N → Fin 2) (a : τ ⊕ Par N m₁ m₂ m₃ → R) :
    τ ⊕ Par N m₁ m₂ m₃ → R
  | Sum.inl o => a (Sum.inl o)
  | Sum.inr (α, true, u) => sgn e α * a (Sum.inr (α, true, u))
  | Sum.inr (α, false, u) => a (Sum.inr (α, false, u))

theorem signPt_signPt {τ R : Type*} [CommRing R] (e : Fin N → Fin 2) (a : τ ⊕ Par N m₁ m₂ m₃ → R) :
    signPt e (signPt e a) = a := by
  funext t
  rcases t with o | ⟨α, _ | _, u⟩
  · rfl
  · rfl
  · simp only [signPt]; rw [← mul_assoc, sgn_mul_self, one_mul]

/-- the polynomial `m` with the signs `e` -/
def signPoly {τ : Type*} (e : Fin N → Fin 2) (m : MvPolynomial (τ ⊕ Par N m₁ m₂ m₃) ℂ) :
    MvPolynomial (τ ⊕ Par N m₁ m₂ m₃) ℂ := MvPolynomial.aeval (signPt e MvPolynomial.X) m

theorem aeval_signPoly {τ R : Type*} [CommRing R] [Algebra ℂ R] (e : Fin N → Fin 2)
    (m : MvPolynomial (τ ⊕ Par N m₁ m₂ m₃) ℂ) (a : τ ⊕ Par N m₁ m₂ m₃ → R) :
    MvPolynomial.aeval a (signPoly e m) = MvPolynomial.aeval (signPt e a) m := by
  rw [signPoly, ← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun t => ?_
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rcases t with o | ⟨α, _ | _, u⟩
  · simp [signPt]
  · simp [signPt]
  · simp only [signPt, map_mul, MvPolynomial.aeval_X]
    congr 1
    exact sgn_map (MvPolynomial.aeval a : _ →ₐ[ℂ] R).toRingHom e α

/-- the product over all sign patterns of a polynomial with a nonzero value is not zero -/
theorem prod_signPoly_ne_zero {τ K : Type*} [Field K] [Algebra ℂ K]
    (m : MvPolynomial (τ ⊕ Par N m₁ m₂ m₃) ℂ) (a : τ ⊕ Par N m₁ m₂ m₃ → K) (h : MvPolynomial.aeval a m ≠ 0) :
    ∏ e : Fin N → Fin 2, signPoly e m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun e _ h0 => h ?_
  have := congrArg (MvPolynomial.aeval (signPt e a)) h0
  rwa [aeval_signPoly, signPt_signPt, map_zero] at this

end signs

theorem onL_eq_self {R : Type*} [Field R] {j : Fin 3} {g : Idx m₁ m₂ m₃ → R} (hg : g ∈ onList j) : onL j g = g := by
  funext u
  simp only [onL]
  split_ifs with h
  · rfl
  · exact (hg u h).symm

theorem onL_mem {R : Type*} [Field R] (j : Fin 3) (g : Idx m₁ m₂ m₃ → R) : onL j g ∈ onList j := fun u hu => by
  simp [onL, hu]

/-- rank of `Θ` for the full tensor, at a point of maximal rank -/
theorem rank_ThM_D {L : Type} [Field L] [Algebra ℂ L] {N : ℕ} {z : L} (hz : z ≠ 0)
    {x : Idx m₁ m₂ m₃ → L} (hx : (contract (T.tauZ z) x).rank = twoR T) {p q : Fin N → Idx m₁ m₂ m₃ → L}
    {Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)} (hd : ThetaData (tri (T.tauZ z)) ⊤ ⊤ x p q Z) :
    (ThM (MP T z x) (fun α => MP T z (p α)) fun α => MP T z (q α)).rank =
      (N + 2) * twoR T + finrank L (LinearMap.range (BonKer (tri (T.tauZ z)) ⊤ x p Z)) := by
  have hinf : Infinite L := Infinite.of_injective _ (algebraMap ℂ L).injective
  have M : MaxFam (tri (T.tauZ z)) ⊤ ⊤ x := by
    refine ⟨trivial, fun ξ a b => tri_skew _ ξ a b, fun ξ _ => ?_⟩
    rw [finrank_resU_top _ ξ (contract (T.tauZ z) ξ) (fun a b => tri_apply _ _ _ _),
      finrank_resU_top _ x (contract (T.tauZ z) x) (fun a b => tri_apply _ _ _ _), hx]
    exact rank_tauZ_le_gen T hz ξ
  simp only [MP_eq T hz, ThM_smul]
  rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hz))]
  have hent : ∀ (ξ : Idx m₁ m₂ m₃ → L) a b, contract (T.tauZ z) ξ a b =
      tri (T.tauZ z) ξ (LinearMap.id (R := L) (Pi.single a 1)) (LinearMap.id (R := L) (Pi.single b 1)) :=
    fun ξ a b => by rw [tri_apply]; simp
  rw [rank_ThM (tri (T.tauZ z)) ⊤ LinearMap.id (fun _ => trivial) (fun _ _ => rfl) x p q _ _ _
    (hent x) (fun α => hent (p α)) (fun α => hent (q α)), rank_Theta_max M hd,
    finrank_resU_top _ x (contract (T.tauZ z) x) (fun a b => tri_apply _ _ _ _), hx]

/-- a nonzero polynomial has a nonzero value with a given variable in the upper half-plane -/
theorem exists_eval_upper {σ : Type*} (o : σ) {f : MvPolynomial σ ℂ} (hf : f ≠ 0) :
    ∃ a : σ → ℂ, 0 < (a o).im ∧ MvPolynomial.aeval a f ≠ 0 := by
  classical
  by_contra h
  push Not at h
  refine hf (MvPolynomial.funext_set (fun t => if t = o then {z : ℂ | 0 < z.im} else Set.univ)
    (fun t => ?_) fun x hx => ?_)
  · split_ifs
    · exact Fuchs.upper_infinite
    · exact Set.infinite_univ
  · rw [map_zero]
    have := hx o (Set.mem_univ _)
    simp only [ite_true] at this
    exact h x this

/-- **a point at which every sign pattern has rank `b_D`** -/
theorem good_D_point {N : ℕ} {il : Fin N → Fin 3} (hg : GoodD T il) :
    ∃ z : ℂ, 0 < z.im ∧ ∃ (x : Idx m₁ m₂ m₃ → ℂ) (p q : Fin N → Idx m₁ m₂ m₃ → ℂ)
      (Z : Fin N → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
      (contract (T.tauZ z) x).rank = twoR T ∧ (∀ α, p α ∈ onList (il α)) ∧ (∀ α, q α ∈ onList (il α)) ∧
      ThetaData (tri (T.tauZ z)) ⊤ ⊤ x p q Z ∧
      ∀ e : Fin N → Fin 2, finrank ℂ (LinearMap.range (BonKer (tri (T.tauZ z)) ⊤ x (fun α => (sgn e α : ℂ) • p α) Z)) =
        bDs T := by
  obtain ⟨p₀, q₀, Z₀, hp₀, hq₀, hd₀, hr₀⟩ := hg
  set a₀ : ZX m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := Sum.elim (fun o => genPt o)
    fun t => if t.2.1 then p₀ t.1 t.2.2 else q₀ t.1 t.2.2 with ha₀
  -- a minor of `Θ`
  have hΘ := rank_ThM_D T zg_ne_zero (x := xg) rfl hd₀
  have hmap := MD_map T il a₀
  have e1 : ∀ α, onL (il α) (fun u => a₀ (Sum.inr (α, true, u))) = p₀ α := fun α => by
    simpa [ha₀] using onL_eq_self (hp₀ α)
  have e2 : ∀ α, onL (il α) (fun u => a₀ (Sum.inr (α, false, u))) = q₀ α := fun α => by
    simpa [ha₀] using onL_eq_self (hq₀ α)
  simp only [e1, e2] at hmap
  have hrk : (N + 2) * twoR T + bDs T ≤ ((MD T il).map (MvPolynomial.aeval a₀)).rank := by
    rw [hmap]
    change _ ≤ (ThM (MP T zg xg) (fun α => MP T zg (p₀ α)) fun α => MP T zg (q₀ α)).rank
    rw [hΘ]; exact Nat.add_le_add_left hr₀ _
  obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero _ _ hrk
  set mm := ((MD T il).submatrix r c).det
  have hmm : MvPolynomial.aeval a₀ mm ≠ 0 := by
    rw [AlgHom.map_det]; exact hrc
  -- a minor of the contraction
  set M₀ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃) ℂ) :=
    MP T (MvPolynomial.X (Sum.inl none)) fun u => MvPolynomial.X (Sum.inl (some u))
  have hM₀ : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (a : ZX m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → R),
      M₀.map (MvPolynomial.aeval a) = MP T (a (Sum.inl none)) fun u => a (Sum.inl (some u)) := by
    intro R _ _ a
    change M₀.map (MvPolynomial.aeval a : MvPolynomial _ ℂ →ₐ[ℂ] R).toRingHom = _
    rw [MP_map]; simp
  have hrk0 : twoR T ≤ (M₀.map (MvPolynomial.aeval a₀)).rank := by
    rw [hM₀]
    change _ ≤ (MP T zg xg).rank
    rw [MP_eq T zg_ne_zero, rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ zg_ne_zero))]
    exact le_rfl
  obtain ⟨r', c', hrc'⟩ := Fuchs.exists_det_submatrix_ne_zero _ _ hrk0
  set m0 := (M₀.submatrix r' c').det
  have hm0 : m0 ≠ 0 := by
    intro h0
    refine hrc' ?_
    have := congrArg (MvPolynomial.aeval a₀) h0
    rwa [map_zero, AlgHom.map_det] at this
  obtain ⟨a, haz, ha⟩ := exists_eval_upper (Sum.inl none)
    (mul_ne_zero hm0 (prod_signPoly_ne_zero mm a₀ hmm))
  rw [map_mul, map_prod] at ha
  have ha0 := left_ne_zero_of_mul ha
  have haS : ∀ e : Fin N → Fin 2, MvPolynomial.aeval (signPt e a) mm ≠ 0 := fun e => by
    rw [← aeval_signPoly]
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha) e (Finset.mem_univ e)
  set z := a (Sum.inl none)
  set x : Idx m₁ m₂ m₃ → ℂ := fun u => a (Sum.inl (some u))
  have hz : z ≠ 0 := fun h => by rw [h] at haz; simp at haz
  have hx : (contract (T.tauZ z) x).rank = twoR T := by
    refine le_antisymm (rank_tauZ_le_gen T hz x) ?_
    have h1 : twoR T ≤ (M₀.map (MvPolynomial.aeval a)).rank := by
      refine Fuchs.le_rank_of_det_submatrix_ne_zero _ r' c' ?_
      rw [AlgHom.map_det] at ha0; exact ha0
    rwa [hM₀, MP_eq T hz, rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hz))] at h1
  set p : Fin N → Idx m₁ m₂ m₃ → ℂ := fun α => onL (il α) fun u => a (Sum.inr (α, true, u))
  set q : Fin N → Idx m₁ m₂ m₃ → ℂ := fun α => onL (il α) fun u => a (Sum.inr (α, false, u))
  have M : MaxFam (tri (T.tauZ z)) ⊤ ⊤ x := by
    refine ⟨trivial, fun ξ a b => tri_skew _ ξ a b, fun ξ _ => ?_⟩
    rw [finrank_resU_top _ ξ (contract (T.tauZ z) ξ) (fun a b => tri_apply _ _ _ _),
      finrank_resU_top _ x (contract (T.tauZ z) x) (fun a b => tri_apply _ _ _ _), hx]
    exact rank_tauZ_le_gen T hz ξ
  obtain ⟨Z, hd⟩ := M.thetaData p q (fun _ => trivial) (fun _ => trivial)
  refine ⟨z, haz, x, p, q, Z, hx, fun α => onL_mem _ _, fun α => onL_mem _ _, hd, fun e => ?_⟩
  have hde : ThetaData (tri (T.tauZ z)) ⊤ ⊤ x (fun α => (sgn e α : ℂ) • p α) q Z :=
    ⟨hd.hUW, hd.skew, fun α h hh h' hh' => by
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hd.killp α h hh h' hh', smul_zero],
      hd.memZ, hd.solZ⟩
  have h1 := rank_ThM_D T hz hx hde
  have h2 := MD_map T il (signPt e a)
  have e3 : ∀ α, onL (il α) (fun u => signPt e a (Sum.inr (α, true, u))) = (sgn e α : ℂ) • p α := fun α => by
    funext u; simp only [onL, signPt, p, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  simp only [e3] at h2
  have h3 : (MD T il).map (MvPolynomial.aeval (signPt e a)) =
      ThM (MP T z x) (fun α => MP T z ((sgn e α : ℂ) • p α)) fun α => MP T z (q α) := h2
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    have h4 : (N + 2) * twoR T + bDs T <
        (ThM (MP T z x) (fun α => MP T z ((sgn e α : ℂ) • p α)) fun α => MP T z (q α)).rank := by rw [h1]; omega
    obtain ⟨r₁, c₁, h5⟩ := Matrix.exists_submatrix_det_ne_zero
      (ThM (MP T z x) (fun α => MP T z ((sgn e α : ℂ) • p α)) fun α => MP T z (q α))
    have h6 := minors_D T z x il (fun α => (sgn e α : ℂ) • p α) q h4 r₁ c₁
    have e4 : ∀ α, onL (il α) ((sgn e α : ℂ) • p α) = (sgn e α : ℂ) • p α := fun α =>
      onL_eq_self (Submodule.smul_mem _ _ (onL_mem _ _))
    have e5 : ∀ α, onL (il α) (q α) = q α := fun α => onL_eq_self (onL_mem _ _)
    simp only [e4, e5] at h6
    exact h5 h6
  · have h4 : (N + 2) * twoR T + bDs T ≤ ((MD T il).map (MvPolynomial.aeval (signPt e a))).rank := by
      refine Fuchs.le_rank_of_det_submatrix_ne_zero _ r c ?_
      have := haS e
      rw [AlgHom.map_det] at this; exact this
    rw [h3, h1] at h4
    omega

theorem lst_eq_listOf (u : Idx m₁ m₂ m₃) : Fuchs.lst u = listOf u := by
  rcases u with u | u | u <;> rfl

theorem prjV_of_mem {j : Fin 3} {g : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ onList j) : Fuchs.prjV j g = g := by
  funext u
  simp only [Fuchs.prjV, lst_eq_listOf]
  split_ifs with h
  · rfl
  · exact (hg u h).symm

/-- rank of the matrix of a bilinear form in a basis -/
theorem rank_basis {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {h : ℕ}
    (b : Basis (Fin h) F V) (B : V →ₗ[F] V →ₗ[F] F) :
    (Matrix.of fun i j => B (b i) (b j)).rank = finrank F (LinearMap.range B) := by
  have hsurj : Function.Surjective (b.equivFun.symm : (Fin h → F) →ₗ[F] V) := b.equivFun.symm.surjective
  exact rank_of_surj B _ _ hsurj hsurj _ (fun i j => by simp)

theorem rank_BonKer_basis {F X D : Type*} [Field F] [AddCommGroup X] [Module F X] [AddCommGroup D] [Module F D]
    [FiniteDimensional F D] (𝓛 : X →ₗ[F] D →ₗ[F] D →ₗ[F] F) (U : Submodule F D) (ξ₀ : X) {N : ℕ} (p : Fin N → X)
    (Z : Fin N → D →ₗ[F] D) {h : ℕ} (b : Basis (Fin h) F (LinearMap.ker (resU 𝓛 U ξ₀))) :
    (Matrix.of fun i j => BonKer 𝓛 U ξ₀ p Z (b i) (b j)).rank = finrank F (LinearMap.range (BonKer 𝓛 U ξ₀ p Z)) :=
  rank_basis b _

theorem entry_dot {n a : Type*} [Fintype n] {R : Type*} [CommRing R] (H H' : Matrix n a R) (G : Matrix n n R)
    (i j : a) : (Hᵀ * G * H') i j = (fun k => H k i) ⬝ᵥ (G *ᵥ fun k => H' k j) := by
  rw [dotProduct_mulVec]; rfl

/-- **input 2**: `𝒫` with `q = (2r + b_D) ν`, `b = 2 b_D ν` does not vanish -/
theorem quarter_nonvanishing {N : ℕ} {il : Fin N → Fin 3} (hg : GoodD T il) :
    ∃ z : ℂ, 0 < z.im ∧ ∃ k,
      Fuchs.Ev (Fuchs.Pcov m₁ m₂ m₃ il (twoR T * 2 ^ N + bDs T * 2 ^ N) (2 * (bDs T * 2 ^ N)))
        (Fuchs.sig T z) k ≠ 0 := by
  obtain ⟨z, hz, x, p, q, Z, hx, hp, hq, hd, hrk⟩ := good_D_point T hg
  set c : ℂ := (z - 1)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (sub_ne_zero.mpr fun h => by simp [h] at hz)
  set M₀ := contract (T.tauZ z) x
  have hsig : ∀ y, Fuchs.ctrS (Fuchs.sig T z) y = c • contract (T.tauZ z) y := fun y => by
    rw [Fuchs.sig, Fuchs.ctrS_smul, Fuchs.ctrS_eq_contract]
  have hrk0 : (Fuchs.ctrS (Fuchs.sig T z) x).rank = twoR T := by
    rw [hsig, Fuchs.rank_smul_ne_zero hc, hx]
  obtain ⟨f, g, hfg⟩ := Fuchs.exists_det_submatrix_ne_zero (Fuchs.ctrS (Fuchs.sig T z) x) _ hrk0.ge
  have hA : IsUnit ((Fuchs.selI f)ᵀ * Fuchs.ctrS (Fuchs.sig T z) x * Fuchs.selI g).det := by
    rw [Fuchs.selI_conj]; exact isUnit_iff_ne_zero.mpr hfg
  -- a basis of the radical
  set 𝓛 := tri (T.tauZ z)
  set K := LinearMap.ker (resU 𝓛 ⊤ x)
  have : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
  let b : Basis (Fin (finrank ℂ K)) ℂ K := Module.finBasis ℂ K
  set H : Matrix (Idx m₁ m₂ m₃) (Fin (finrank ℂ K)) ℂ := fun u i => (b i).1.1 u
  have hsk : ∀ a a', 𝓛 x a a' = -𝓛 x a' a := fun a a' => tri_skew _ x a a'
  have hbK : ∀ i, ∀ y, 𝓛 x (b i).1.1 y = 0 := fun i y =>
    LinearMap.congr_fun (LinearMap.mem_ker.mp (b i).2) ⟨y, trivial⟩
  have hHL : ∀ i, (fun u => H u i) ᵥ* M₀ = 0 := fun i => by
    funext u
    have := hbK i (Pi.single u 1)
    rw [tri_apply, dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this
  have hHR : ∀ i, M₀ *ᵥ (fun u => H u i) = 0 := fun i => by
    funext u
    have := hbK i (Pi.single u 1)
    rw [hsk, tri_apply, single_one_dotProduct, neg_eq_zero] at this
    exact this
  refine Fuchs.quarter_pcov_ne_zero T il ⟨z, hz, x, Fuchs.selI f, Fuchs.selI g, H, H,
    fun t => if t.2 = 0 then p t.1 else q t.1, hA, ?_, ?_, fun e => ?_⟩
  · rw [hsig, Matrix.mul_smul]
    refine smul_eq_zero_of_right _ ?_
    ext i u
    exact congrFun (hHL i) u
  · rw [hsig, Matrix.smul_mul]
    refine smul_eq_zero_of_right _ ?_
    ext u i
    exact congrFun (hHR i) u
  · have hKU : ∀ i, (b i).1.1 ∈ HU 𝓛 ⊤ x := fun i =>
      ⟨trivial, fun u _ => by rw [hsk, hbK, neg_zero]⟩
    have hent : ∀ i j, Fuchs.Gsign il (Fuchs.sig T z) x (fun t => if t.2 = 0 then p t.1 else q t.1)
        (Fuchs.selI f) (Fuchs.selI g) H H e i j =
        c * BonKer 𝓛 ⊤ x (fun α => (sgn e α : ℂ) • p α) Z (b i) (b j) := by
      intro i j
      rw [BonKer_apply, Finset.mul_sum, Fuchs.Gsign, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      have h1 : Fuchs.Cab il (Fuchs.sig T z) x (fun t => if t.2 = 0 then p t.1 else q t.1)
          (Fuchs.selI f) (Fuchs.selI g) H H (α, 0) (α, 1) i j =
          c * 𝓛 (p α) (b i).1.1
            (Z α (b j).1.1) := by
        have hw := second_eq (Fuchs.ctrS (Fuchs.sig T z) x) (c • contract (T.tauZ z) (q α))
          (c • contract (T.tauZ z) (p α)) (Fuchs.selI f) (Fuchs.selI g) hA hrk0.le (fun u => H u i)
          (fun u => H u j) (Z α fun u => H u j) (by
            rw [hsig, smul_mulVec, smul_mulVec]
            congr 1
            funext u
            have := hd.solZ α _ (show (fun u => H u j) ∈ KW 𝓛 ⊤ ⊤ x from hKU j) (Pi.single u 1) trivial
            rw [tri_apply, tri_apply, single_one_dotProduct, single_one_dotProduct] at this
            exact this) (fun k hk => by
            rw [smul_mulVec, dotProduct_smul, ← tri_apply]
            have hk' : k ∈ HU 𝓛 ⊤ x := by
              refine ⟨trivial, fun u _ => ?_⟩
              rw [tri_apply]
              rw [hsig, smul_mulVec] at hk
              rw [(smul_eq_zero.mp hk).resolve_left hc, dotProduct_zero]
            rw [show tri (T.tauZ z) (p α) (fun u => H u i) k = 0 from hd.killp α _ (hKU i) _ hk', smul_zero])
        rw [smul_mulVec, dotProduct_smul, ← tri_apply, smul_eq_mul] at hw
        refine Eq.trans ?_ hw.symm
        simp only [Fuchs.Cab, prjV_of_mem (hp α), prjV_of_mem (hq α), ite_true, one_ne_zero, ite_false, hsig]
        have := entry_dot H H (c • contract (T.tauZ z) (p α) * Fuchs.selI g *
          ((Fuchs.selI f)ᵀ * (c • contract (T.tauZ z) x) * Fuchs.selI g)⁻¹ *
          ((Fuchs.selI f)ᵀ * (c • contract (T.tauZ z) (q α)))) i j
        simp only [Matrix.mul_assoc, ← mulVec_mulVec] at this ⊢
        exact this
      rw [Matrix.smul_apply, h1, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
      simp only [sgn, smul_eq_mul]
      ring
    rw [← hrk e]
    refine Eq.trans ?_ (rank_BonKer_basis 𝓛 ⊤ x (fun α => (sgn e α : ℂ) • p α) Z b)
    refine Eq.trans ?_ (Fuchs.rank_smul_ne_zero hc _)
    congr 1
    ext i j
    rw [hent, Matrix.smul_apply, of_apply, smul_eq_mul]

end QA

