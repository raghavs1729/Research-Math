import P.QA.Pts

/-! # QA/Bounds — rank bounds by `b_D` (simultaneous test) and `b_E`; second forms at a point of maximal rank. -/

-- ===== from BoundD.lean =====
/-!
# QA/BoundD — the bound of `rank Θ` for the full tensor, and its limit at `z = 1`
(quarter/second.md l.82–100; w3-second.tex `lem:w3-gb`, second inequality)

`MP z x` is the matrix `z^{N₀} ι_x τ_z` over any commutative ring. At the generic point `Θ` has rank
`(N+2)·2r + rank 𝖡 ≤ (N+2)·2r + b_D`; so all larger minors vanish identically (`minors_D`), over every
commutative `ℂ`-algebra. With `z = 1 + ε`, `x = v + εc`, `p = p + εw` (`v, p ∈ E`) this gives, after division
by `ε`, the bound for the simultaneous test `ι_v S + ι_c J` (`rank_simul_le`).
-/

open Module Matrix Circle

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- `z^{N₀} ι_x τ_z` over a commutative ring -/
def MP {R : Type*} [CommRing R] (z : R) (x : Idx m₁ m₂ m₃ → R) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R :=
  Matrix.of fun v w => ∑ u, x u * altExtendR (fun i j k => z ^ T.expo i j k) u v w

theorem MP_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R)
    (x : Idx m₁ m₂ m₃ → R) : (MP T z x).map f = MP T (f z) (fun u => f (x u)) := by
  ext v w
  simp only [MP, map_apply, of_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := map_altExtendR f.toAddMonoidHom (fun i j k => z ^ T.expo i j k) u v w
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_pow] at h1
  rw [h1]

/-- over a field, `z ≠ 0` -/
theorem MP_eq {L : Type*} [Field L] {z : L} (hz : z ≠ 0) (x : Idx m₁ m₂ m₃ → L) :
    MP T z x = (z ^ T.Nbig.toNat) • contract (T.tauZ z) x := by
  have hpow : ∀ i j k, z ^ T.expo i j k = z ^ T.Nbig.toNat * z ^ (-(T.K i j k)) := by
    intro i j k
    rw [← zpow_natCast, T.expo_cast, ← zpow_natCast, Int.toNat_of_nonneg T.Nbig_nonneg,
      sub_eq_add_neg, zpow_add₀ hz]
  ext v w
  simp only [MP, of_apply, Matrix.smul_apply, contract, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [hpow, altExtendR_mul, altExtendR_eq, Trio.tauZ]
  ring

/-- the generic `z` -/
abbrev zg : Kzx m₁ m₂ m₃ := genPt (none : ZX m₁ m₂ m₃)
/-- the generic `x` -/
abbrev xg : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun v => genPt (some v)

theorem zg_ne_zero : (zg : Kzx m₁ m₂ m₃) ≠ 0 := by
  intro h0
  have : (MvPolynomial.X (none : ZX m₁ m₂ m₃) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = 0 :=
    IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (by
      rw [map_zero]; exact h0)
  exact MvPolynomial.X_ne_zero _ this

/-- minors of the generic contraction -/
theorem minors_contr {R : Type*} [CommRing R] [Algebra ℂ R] (z : R) (x : Idx m₁ m₂ m₃ → R) {t : ℕ}
    (ht : twoR T < t) (r c : Fin t → Idx m₁ m₂ m₃) : ((MP T z x).submatrix r c).det = 0 := by
  have hgen : (T.Mpoly.submatrix r c).det = 0 := by
    apply IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃)
    rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    by_contra hne
    have := Matrix.le_rank_of_submatrix_det_ne_zero _ r c hne
    rw [T.rank_Mpoly_map] at this
    omega
  set f : MvPolynomial (ZX m₁ m₂ m₃) ℂ →+* R :=
    (MvPolynomial.aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o z x) :
      MvPolynomial (ZX m₁ m₂ m₃) ℂ →ₐ[ℂ] R).toRingHom
  have e : T.Mpoly = MP T (MvPolynomial.X none) (fun u => MvPolynomial.X (some u)) := rfl
  have h1 : T.Mpoly.map f = MP T z x := by
    rw [e, MP_map]; simp [f]
  have h2 := congrArg f hgen
  rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, h1] at h2
  exact h2

theorem rank_tauZ_le_gen {L : Type*} [Field L] [Algebra ℂ L] {z : L} (hz : z ≠ 0)
    (x : Idx m₁ m₂ m₃ → L) : (contract (T.tauZ z) x).rank ≤ twoR T := by
  by_contra hlt
  push Not at hlt
  have h1 : (contract (T.tauZ z) x).rank = (MP T z x).rank := by
    rw [MP_eq T hz]
    exact (rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hz))).symm
  obtain ⟨r, c, hrc⟩ := Matrix.exists_submatrix_det_ne_zero (MP T z x)
  exact hrc (minors_contr T z x (h1 ▸ hlt) r c)

/-- rank of the form on `D` as a matrix rank -/
theorem finrank_resU_top {L : Type} [Field L] {X : Type*} [AddCommGroup X] [Module L X]
    (𝓛 : X →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] L) (ξ : X)
    (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L) (hM : ∀ a b, 𝓛 ξ a b = a ⬝ᵥ (M *ᵥ b)) :
    finrank L (LinearMap.range (resU 𝓛 ⊤ ξ)) = M.rank := by
  symm
  refine rank_of_surj _ (LinearMap.id.codRestrict ⊤ fun x => trivial)
    (LinearMap.id.codRestrict ⊤ fun x => trivial) (fun x => ⟨x.1, Subtype.ext rfl⟩) (fun x => ⟨x.1, Subtype.ext rfl⟩) M
    fun i j => ?_
  change _ = 𝓛 ξ (Pi.single i 1) (Pi.single j 1)
  rw [hM]; simp

theorem tri_skew {L : Type} [Field L] (g : Fin m₁ → Fin m₂ → Fin m₃ → L)
    (ξ a b : Idx m₁ m₂ m₃ → L) : tri (altExtend g) ξ a b = -tri (altExtend g) ξ b a :=
  tri_swap23 g ξ a b

/-- the generic point is a point of maximal rank of the full tensor -/
theorem maxFam_D : MaxFam (tri (T.tauZ (zg : Kzx m₁ m₂ m₃))) ⊤ ⊤ xg := by
  refine ⟨trivial, fun ξ a b => tri_skew _ ξ a b, fun ξ _ => ?_⟩
  rw [finrank_resU_top _ ξ (contract (T.tauZ zg) ξ) (fun a b => tri_apply _ _ _ _),
    finrank_resU_top _ xg (contract (T.tauZ zg) xg) (fun a b => tri_apply _ _ _ _)]
  exact rank_tauZ_le_gen T zg_ne_zero ξ

theorem formsOn_eq {L : Type} [Field L] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L)
    (W : Submodule L (Idx m₁ m₂ m₃ → L)) : formsOn τ W = resU (tri τ) W := rfl

variable {N : ℕ}

/-- direction inputs on given lists -/
def onL {R : Type*} [CommRing R] (i : Fin 3) (p : Idx m₁ m₂ m₃ → R) : Idx m₁ m₂ m₃ → R :=
  fun u => if listOf u = i then p u else 0

/-- parameters of the direction inputs -/
abbrev Par (N m₁ m₂ m₃ : ℕ) := Fin N × Bool × Idx m₁ m₂ m₃

/-- the polynomial matrix of `Θ` for the full tensor -/
def MD (i : Fin N → Fin 3) : Matrix (TI (Idx m₁ m₂ m₃) N) (TI (Idx m₁ m₂ m₃) N)
    (MvPolynomial (ZX m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃) ℂ) :=
  ThM (MP T (MvPolynomial.X (Sum.inl none)) fun u => MvPolynomial.X (Sum.inl (some u)))
    (fun α => MP T (MvPolynomial.X (Sum.inl none)) (onL (i α) fun u =>
      MvPolynomial.X (Sum.inr (α, true, u))))
    fun α => MP T (MvPolynomial.X (Sum.inl none)) (onL (i α) fun u =>
      MvPolynomial.X (Sum.inr (α, false, u)))

theorem onL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : Fin 3)
    (g : Idx m₁ m₂ m₃ → R) : (fun u => f (onL j g u)) = onL j fun u => f (g u) := by
  funext u; simp only [onL]; split_ifs <;> simp

theorem MD_map (i : Fin N → Fin 3) {R : Type*} [CommRing R] [Algebra ℂ R]
    (a : ZX m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → R) :
    (MD T i).map (MvPolynomial.aeval a) =
      ThM (MP T (a (Sum.inl none)) fun u => a (Sum.inl (some u)))
        (fun α => MP T (a (Sum.inl none)) (onL (i α) fun u => a (Sum.inr (α, true, u))))
        fun α => MP T (a (Sum.inl none)) (onL (i α) fun u => a (Sum.inr (α, false, u))) := by
  change (MD T i).map (MvPolynomial.aeval a : MvPolynomial _ ℂ →ₐ[ℂ] R).toRingHom = _
  simp only [MD, ThM_map, MP_map, onL_map]
  simp

/-- **minors of `Θ` for the full tensor**: over every commutative `ℂ`-algebra -/
theorem minors_D {R : Type*} [CommRing R] [Algebra ℂ R] (z : R) (x : Idx m₁ m₂ m₃ → R)
    (i : Fin N → Fin 3) (p q : Fin N → Idx m₁ m₂ m₃ → R) {t : ℕ}
    (ht : (N + 2) * twoR T + bDs T < t) (r c : Fin t → TI (Idx m₁ m₂ m₃) N) :
    ((ThM (MP T z x) (fun α => MP T z (onL (i α) (p α))) fun α =>
      MP T z (onL (i α) (q α))).submatrix r c).det = 0 := by
  have hgen : ((MD T i).submatrix r c).det = 0 := by
    refine minors_vanish (MD T i) t (fun c₀ => ?_) r c
    rw [MD_map]
    change (ThM (MP T zg xg) (fun α => MP T zg (onL (i α) fun u => c₀ (α, true, u)))
      fun α => MP T zg (onL (i α) fun u => c₀ (α, false, u))).rank < t
    refine lt_of_le_of_lt ?_ ht
    simp only [MP_eq T zg_ne_zero, ThM_smul]
    rw [rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ zg_ne_zero))]
    set P : Fin N → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun α => onL (i α) fun u => c₀ (α, true, u)
    set Q : Fin N → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun α => onL (i α) fun u => c₀ (α, false, u)
    have hinf : Infinite (Kzx m₁ m₂ m₃) := Infinite.of_injective _ (algebraMap ℂ _).injective
    have M := maxFam_D T
    obtain ⟨Z, hd⟩ := M.thetaData P Q (fun _ => trivial) (fun _ => trivial)
    have hb := rank_Bform_le M (pairsIn ⊤) hd (fun α => ⟨i α, ⟨fun u hu => by simp [P, onL, hu], trivial⟩,
      ⟨fun u hu => by simp [Q, onL, hu], trivial⟩⟩)
      (fun _ => trivial)
    have hent : ∀ (ξ : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) a b, contract (T.tauZ zg) ξ a b =
        tri (T.tauZ zg) ξ (LinearMap.id (R := Kzx m₁ m₂ m₃) (Pi.single a 1))
          (LinearMap.id (R := Kzx m₁ m₂ m₃) (Pi.single b 1)) := fun ξ a b => by
      rw [tri_apply]; simp
    rw [rank_ThM (tri (T.tauZ zg)) ⊤ LinearMap.id (fun _ => trivial) (fun _ _ => rfl) xg P Q _ _ _
      (hent xg) (fun α => hent (P α)) (fun α => hent (Q α)), rank_Theta_max M hd,
      finrank_resU_top _ xg (contract (T.tauZ zg) xg) (fun a b => tri_apply _ _ _ _)]
    exact Nat.add_le_add le_rfl hb
  have h2 := congrArg (MvPolynomial.aeval (Sum.elim (fun o : ZX m₁ m₂ m₃ => Option.elim o z x)
    fun a : Par N m₁ m₂ m₃ => if a.2.1 then p a.1 a.2.2 else q a.1 a.2.2) :
      MvPolynomial _ ℂ →ₐ[ℂ] R) hgen
  rw [map_zero, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map, MD_map] at h2
  simpa using h2

open Polynomial in
/-- `ι_v S + ι_c J` (integer carries) -/
def CJ {L : Type*} [Field L] [Algebra ℝ L] (v c : Idx m₁ m₂ m₃ → L) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L := contract T.Sneg v + contract Jform c

open Polynomial in
/-- **the simultaneous test is bounded by `b_D`** -/
theorem rank_simul_le {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] (v c : Idx m₁ m₂ m₃ → L)
    (hv : v ∈ EL m₁ m₂ m₃ L) (i : Fin N → Fin 3) (p w q w' : Fin N → Idx m₁ m₂ m₃ → L)
    (hp : ∀ α, p α ∈ EL m₁ m₂ m₃ L ∧ p α ∈ onList (i α)) (hw : ∀ α, w α ∈ onList (i α))
    (hq : ∀ α, q α ∈ EL m₁ m₂ m₃ L ∧ q α ∈ onList (i α)) (hw' : ∀ α, w' α ∈ onList (i α)) :
    (ThM (CJ T v c) (fun α => CJ T (p α) (w α)) fun α => CJ T (q α) (w' α)).rank ≤
      (N + 2) * twoR T + bDs T := by
  set B := ThM (CJ T v c) (fun α => CJ T (p α) (w α)) fun α => CJ T (q α) (w' α)
  by_contra hlt
  push Not at hlt
  obtain ⟨r, s, hrs⟩ := Matrix.exists_submatrix_det_ne_zero B
  let ln : (Idx m₁ m₂ m₃ → L) → (Idx m₁ m₂ m₃ → L) → Idx m₁ m₂ m₃ → L[X] :=
    fun a b u => C (a u) + X * C (b u)
  let Y : (Idx m₁ m₂ m₃ → L) → (Idx m₁ m₂ m₃ → L) → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L[X] :=
    fun a b => MP T (X + 1) (ln a b)
  have hYs : ∀ a b, Y a b = T.Mpoly.map (spec a b) := fun a b =>
    Matrix.ext fun x y => (Mpoly_spec_apply T a b x y).symm
  let Y' := fun a b => (Y a b).map divX
  have hYY : ∀ a b, a ∈ EL m₁ m₂ m₃ L → Y a b = (X : L[X]) • Y' a b := fun a b ha =>
    Matrix.ext fun x y => by
      have h := X_mul_divX_add (Y a b x y)
      rw [hYs, spec_coeff0 T a b ha x y, map_zero, add_zero, ← hYs] at h
      rw [Matrix.smul_apply, smul_eq_mul]; exact h.symm
  have hev : ∀ a b, a ∈ EL m₁ m₂ m₃ L → (Y' a b).map (Polynomial.evalRingHom 0) = CJ T a b :=
    fun a b ha => Matrix.ext fun x y => by
      simp only [map_apply, Polynomial.coe_evalRingHom, Y']
      rw [← coeff_zero_eq_eval_zero, coeff_divX, hYs, spec_coeff1 T a b ha x y]; rfl
  have hon : ∀ (j : Fin 3) a b, a ∈ onList j → b ∈ onList j → onL j (ln a b) = ln a b := by
    intro j a b ha hb
    funext u
    simp only [onL, ln]
    split_ifs with h
    · rfl
    · rw [ha u h, hb u h]; simp
  have hmin := minors_D T (X + 1 : L[X]) (ln v c) i (fun α => ln (p α) (w α))
    (fun α => ln (q α) (w' α)) hlt r s
  simp only [hon _ _ _ (hp _).2 (hw _), hon _ _ _ (hq _).2 (hw' _)] at hmin
  have e1 : ThM (MP T (X + 1) (ln v c)) (fun α => MP T (X + 1) (ln (p α) (w α)))
      (fun α => MP T (X + 1) (ln (q α) (w' α))) =
      (X : L[X]) • ThM (Y' v c) (fun α => Y' (p α) (w α)) fun α => Y' (q α) (w' α) := by
    rw [← ThM_smul, ← hYY v c hv]
    congr 1
    · funext α; exact hYY _ _ (hp α).1
    · funext α; exact hYY _ _ (hq α).1
  rw [e1] at hmin
  have hs : ((X : L[X]) • ThM (Y' v c) (fun α => Y' (p α) (w α)) fun α => Y' (q α) (w' α)).submatrix
    r s = (X : L[X]) • (ThM (Y' v c) (fun α => Y' (p α) (w α)) fun α => Y' (q α) (w' α)).submatrix
      r s := rfl
  rw [hs, det_smul] at hmin
  have h3 := (mul_eq_zero.1 hmin).resolve_left (pow_ne_zero _ X_ne_zero)
  apply hrs
  have h4 := congrArg (Polynomial.evalRingHom (0 : L)) h3
  rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, ThM_map,
    hev v c hv] at h4
  simpa only [hev _ _ (hp _).1, hev _ _ (hq _).1] using h4

end QA

-- ===== from BoundE.lean =====
/-!
# QA/BoundE — the bound of `rank Θ` on `E` (secondsections.md l.27–69; w3-second.tex, "at every point of
maximal rank every combination has rank `≤ b_E`")

On `E × E × D` the tensors `S_exp` and `S_neg` (integer carries) agree (`S3_eq_neg`). With the projection
`πE` (subtract list means, defined over `ℚ`) the matrix of `Θ` on `E` has polynomial entries in the free
inputs, its rank at the generic point is `≤ (N+2)·2k + b_E`, hence at every point of `E` over every field
(`rank_ThetaE_le`).
-/

open Module Matrix Circle

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- number of coordinates in the list of `u` -/
def lcard (u : Idx m₁ m₂ m₃) : ℕ :=
  (Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf u)).card

theorem lcard_pos (u : Idx m₁ m₂ m₃) : 0 < lcard u :=
  Finset.card_pos.mpr ⟨u, by simp⟩

/-- subtract the list means, over a commutative `ℂ`-algebra -/
def πR {R : Type*} [CommRing R] [Algebra ℂ R] (x : Idx m₁ m₂ m₃ → R) : Idx m₁ m₂ m₃ → R := fun u =>
  x u - algebraMap ℂ R ((lcard u : ℂ)⁻¹) *
    ∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf u), x w

theorem πR_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    (x : Idx m₁ m₂ m₃ → R) : (fun u => f (πR x u)) = πR fun u => f (x u) := by
  funext u
  simp only [πR, map_sub, map_mul, map_sum, AlgHom.commutes]

/-- integer carries over a commutative ring, `ι_x S_neg` -/
def MS {R : Type*} [CommRing R] (x : Idx m₁ m₂ m₃ → R) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R :=
  Matrix.of fun v w => ∑ u, x u * altExtendR (fun i j k => ((-(T.K i j k) : ℤ) : R)) u v w

theorem MS_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Idx m₁ m₂ m₃ → R) :
    (MS T x).map f = MS T fun u => f (x u) := by
  ext v w
  simp only [MS, map_apply, of_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := map_altExtendR f.toAddMonoidHom (fun i j k => ((-(T.K i j k) : ℤ) : R)) u v w
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_intCast] at h1
  rw [h1]

theorem MS_eq {L : Type*} [Field L] [Algebra ℝ L] (x : Idx m₁ m₂ m₃ → L) :
    MS T x = contract (T.Sneg (F := L)) x := by
  ext v w
  simp only [MS, of_apply, contract, altExtendR_eq, Trio.Sneg]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 2
  funext i j k
  rw [← Int.cast_neg, map_intCast]

/-- the projection matrix -/
def Pm (R : Type*) [CommRing R] [Algebra ℂ R] : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R :=
  Matrix.of fun u w => πR (fun a => if a = w then (1 : R) else 0) u

theorem Pm_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S) :
    (Pm R : Matrix (Idx m₁ m₂ m₃) _ R).map f = Pm S := by
  ext u w
  have := congrFun (πR_map f (fun a : Idx m₁ m₂ m₃ => if a = w then (1 : R) else 0)) u
  simp only [Pm, map_apply, of_apply]
  rw [this]
  congr 1
  funext a; split_ifs <;> simp

/-- the pulled-back contraction `πᵀ (ι_{πx} S) π` -/
def ME {R : Type*} [CommRing R] [Algebra ℂ R] (x : Idx m₁ m₂ m₃ → R) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R := (Pm R)ᵀ * MS T (πR x) * Pm R

theorem ME_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    (x : Idx m₁ m₂ m₃ → R) : (ME T x).map f = ME T fun u => f (x u) := by
  have h1 := MS_map T f.toRingHom (πR x)
  have h2 : (fun u => f.toRingHom (πR x u)) = πR fun u => f (x u) := πR_map f x
  rw [h2] at h1
  change ((Pm R)ᵀ * MS T (πR x) * Pm R).map f.toRingHom = _
  rw [Matrix.map_mul, Matrix.map_mul, h1, Matrix.transpose_map]
  change (Matrix.map (Pm R) f)ᵀ * _ * Matrix.map (Pm R) f = _
  rw [Pm_map]; rfl

section Field

variable {L : Type} [Field L] [Algebra ℂ L]

/-- `πE` as a linear map -/
def πE : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) where
  toFun := πR
  map_add' x y := by
    funext u; simp only [πR, Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c x := by
    funext u; simp only [πR, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring

theorem πE_apply (x : Idx m₁ m₂ m₃ → L) : πE x = πR x := rfl

theorem πE_mem (x : Idx m₁ m₂ m₃ → L) : πE x ∈ EL m₁ m₂ m₃ L := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
  intro l
  change ∑ v ∈ Finset.univ.filter (fun v => listOf v = l), πR x v = 0
  by_cases hne : (Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l)).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hl : listOf v₀ = l := (Finset.mem_filter.mp hv₀).2
    have : ∀ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), πR x v =
        x v - algebraMap ℂ L ((lcard v₀ : ℂ)⁻¹) *
          ∑ w ∈ Finset.univ.filter (fun w => listOf w = l), x w := by
      intro v hv
      have hv' : listOf v = l := (Finset.mem_filter.mp hv).2
      simp only [πR, lcard, hv', hl]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l)).card : L) *
        algebraMap ℂ L ((lcard v₀ : ℂ)⁻¹) = 1 := by
      have h1 : (Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l)).card = lcard v₀ := by
        rw [lcard, hl]
      rw [h1, ← map_natCast (algebraMap ℂ L), ← map_mul, mul_inv_cancel₀
        (Nat.cast_ne_zero.mpr (lcard_pos v₀).ne'), map_one]
    rw [← mul_assoc, hc, one_mul, sub_self]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

theorem πE_of_mem {x : Idx m₁ m₂ m₃ → L} (hx : x ∈ EL m₁ m₂ m₃ L) : πE x = x := by
  funext u
  have h : ∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf u), x w = 0 := by
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    exact hx (listOf u)
  change x u - _ * _ = x u
  rw [h, mul_zero, sub_zero]

theorem πE_onList {i : Fin 3} {x : Idx m₁ m₂ m₃ → L} (hx : x ∈ onList i) : πE x ∈ onList i := by
  intro u hu
  have h : ∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf u), x w = 0 :=
    Finset.sum_eq_zero fun w hw => hx w (by rw [(Finset.mem_filter.mp hw).2]; exact hu)
  change x u - _ * _ = 0
  rw [h, hx u hu, mul_zero, sub_zero]

theorem Pm_mulVec (x : Idx m₁ m₂ m₃ → L) : (Pm L : Matrix (Idx m₁ m₂ m₃) _ L) *ᵥ x = πE x := by
  have h : ∀ w, (Pm L : Matrix (Idx m₁ m₂ m₃) _ L) *ᵥ Pi.single w 1 = πE (Pi.single w 1) := by
    intro w
    funext u
    rw [mulVec_single_one, πE_apply]
    simp only [col_apply, Pm, of_apply]
    congr 1
    funext a; simp [Pi.single_apply]
  conv_lhs => rw [pi_eq_sum_univ' x]
  conv_rhs => rw [pi_eq_sum_univ' x]
  rw [mulVec_sum, map_sum]
  simp only [mulVec_smul, map_smul, h]

variable [Algebra ℝ L] [CharZero L]

/-- `S_exp = S_neg` on `E × E × D` -/
theorem S3_eq_neg {v a : Idx m₁ m₂ m₃ → L} (hv : v ∈ EL m₁ m₂ m₃ L) (ha : a ∈ EL m₁ m₂ m₃ L)
    (b : Idx m₁ m₂ m₃ → L) : S3 T v a b = tri T.Sneg v a b := by
  have h := T.contract_Sexp_add v 0 hv
  rw [show contract (Jform (F := L)) (0 : Idx m₁ m₂ m₃ → L) = 0 from
    contract_Jform_of_mem (Submodule.zero_mem _), add_zero, zero_add] at h
  rw [tri_apply, h, add_mulVec, dotProduct_add, dot_contract_Jform, uvec_of_mem ha, tri_apply]
  simp

theorem ME_entry (x : Idx m₁ m₂ m₃ → L) (a b : Idx m₁ m₂ m₃) :
    ME T x a b = S3 T (πE x) (πE (Pi.single a 1)) (πE (Pi.single b 1)) := by
  rw [S3_eq_neg T (πE_mem x) (πE_mem _), tri_apply, ← Pm_mulVec (Pi.single a 1),
    ← Pm_mulVec (Pi.single b 1), ME, MS_eq]
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc,
    single_one_vecMul, dotProduct_single, mul_one]
  rfl

/-- the family on `E` -/
theorem maxFam_E {v : Idx m₁ m₂ m₃ → L} (M : MaxPt T v) :
    MaxFam (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) v := by
  refine ⟨M.mem, fun ξ a b => S_swap23 ξ a b, fun ξ hξ => ?_⟩
  have h : ∀ w, finrank L (LinearMap.range (resU (S3 T) (EL m₁ m₂ m₃ L) w)) =
      restrictRank (contract (T.Sexp (F := L)) w) zeroSum := fun w => finrank_range_res _ w _
  rw [h, h, M.max]
  exact restrictRank_le_twoK_gen M.h₁ M.h₂ M.h₃ M.hr hξ

theorem finrank_resU_E {v : Idx m₁ m₂ m₃ → L} (M : MaxPt T v) :
    finrank L (LinearMap.range (resU (S3 T) (EL m₁ m₂ m₃ L) v)) = twoK T :=
  (finrank_range_res _ v _).trans M.max

variable {N : ℕ}

/-- the matrix of `Θ` on `E` -/
theorem rank_ThME (v : Idx m₁ m₂ m₃ → L) (p q : Fin N → Idx m₁ m₂ m₃ → L) :
    (ThM (ME T v) (fun α => ME T (p α)) fun α => ME T (q α)).rank =
      finrank L (LinearMap.range (Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) (πE v)
        (fun α => πE (p α)) fun α => πE (q α))) := by
  refine rank_ThM (S3 T) (EL m₁ m₂ m₃ L) (πE (L := L)) πE_mem (fun _ hx => πE_of_mem hx) (πE v)
    (fun α => πE (p α)) (fun α => πE (q α)) (ME T v) (fun α => ME T (p α)) (fun α => ME T (q α))
    ?_ ?_ ?_
  · intro a b; rw [ME_entry]
  · intro α a b; rw [ME_entry]
  · intro α a b; rw [ME_entry]

end Field

/-! ### the generic point and the bound -/


theorem genE_eq : (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) = πE genPt := by
  funext u
  change _ = genPt u - _ * _
  rw [genE, div_eq_inv_mul, map_inv₀, map_natCast]
  rfl

theorem maxPt_genE (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2) :
    MaxPt T (genE : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃) := ⟨h₁, h₂, h₃, hr, genE_mem h₁ h₂ h₃, rfl⟩

variable {T} {N : ℕ}

/-- the polynomial matrix of `Θ` on `E` -/
def MEp (T : Trio m₁ m₂ m₃) (i : Fin N → Fin 3) :
    Matrix (TI (Idx m₁ m₂ m₃) N) (TI (Idx m₁ m₂ m₃) N)
      (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃) ℂ) :=
  ThM (ME T fun u => MvPolynomial.X (Sum.inl u))
    (fun α => ME T (onL (i α) fun u => MvPolynomial.X (Sum.inr (α, true, u))))
    fun α => ME T (onL (i α) fun u => MvPolynomial.X (Sum.inr (α, false, u)))

theorem MEp_map (i : Fin N → Fin 3) {R : Type*} [CommRing R] [Algebra ℂ R]
    (a : Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃ → R) :
    (MEp T i).map (MvPolynomial.aeval a) =
      ThM (ME T fun u => a (Sum.inl u))
        (fun α => ME T (onL (i α) fun u => a (Sum.inr (α, true, u))))
        fun α => ME T (onL (i α) fun u => a (Sum.inr (α, false, u))) := by
  have hon : ∀ (j : Fin 3) (g : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Par N m₁ m₂ m₃) ℂ),
      (fun u => MvPolynomial.aeval a (onL j g u)) = onL j fun u => MvPolynomial.aeval a (g u) :=
    fun j g => onL_map (MvPolynomial.aeval a : MvPolynomial _ ℂ →ₐ[ℂ] R).toRingHom j g
  change (MEp T i).map (MvPolynomial.aeval a : MvPolynomial _ ℂ →ₐ[ℂ] R).toRingHom = _
  rw [MEp, ThM_map]
  change ThM ((ME T _).map (MvPolynomial.aeval a)) (fun α => (ME T _).map (MvPolynomial.aeval a))
    (fun α => (ME T _).map (MvPolynomial.aeval a)) = _
  simp only [ME_map, hon, MvPolynomial.aeval_X]

/-- **`rank Θ ≤ (N+2)·2k + b_E` at every point of `E`, over every field** -/
theorem rank_ThetaE_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2)
    {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L] {v : Idx m₁ m₂ m₃ → L}
    (hv : v ∈ EL m₁ m₂ m₃ L) {p q : Fin N → Idx m₁ m₂ m₃ → L} (i : Fin N → Fin 3)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) :
    finrank L (LinearMap.range (Theta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) v p q)) ≤
      (N + 2) * twoK T + bEs T := by
  have hpv : (fun α => πE (p α)) = p := funext fun α => πE_of_mem (hp α).2
  have hqv : (fun α => πE (q α)) = q := funext fun α => πE_of_mem (hq α).2
  have e := rank_ThME T v p q
  rw [πE_of_mem hv, hpv, hqv] at e
  rw [← e]
  by_contra hlt
  push Not at hlt
  obtain ⟨r, c, hrc⟩ := Matrix.exists_submatrix_det_ne_zero
    (ThM (ME T v) (fun α => ME T (p α)) fun α => ME T (q α))
  have hon : ∀ (j : Fin 3) (g : Idx m₁ m₂ m₃ → L), g ∈ onList j → onL j g = g := fun j g hg => by
    funext u
    simp only [onL]
    split_ifs with h
    · rfl
    · exact (hg u h).symm
  have hgen : ((MEp T i).submatrix r c).det = 0 := by
    refine minors_vanish (MEp T i) _ (fun c₀ => lt_of_le_of_lt ?_ hlt) r c
    rw [MEp_map]
    change (ThM (ME T (genPt : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃))
      (fun α => ME T (onL (i α) fun u => c₀ (α, true, u)))
      fun α => ME T (onL (i α) fun u => c₀ (α, false, u))).rank ≤ _
    rw [rank_ThME, ← genE_eq]
    have M := maxPt_genE T h₁ h₂ h₃ hr
    have MF := maxFam_E T M
    have hinf : Infinite (Kx m₁ m₂ m₃) := Infinite.of_injective _ (algebraMap ℂ _).injective
    have hol : ∀ α (g : Idx m₁ m₂ m₃ → Kx m₁ m₂ m₃), πE (onL (i α) g) ∈
        onList (i α) ⊓ EL m₁ m₂ m₃ (Kx m₁ m₂ m₃) := fun α g =>
      ⟨πE_onList fun u hu => by simp [onL, hu], πE_mem _⟩
    obtain ⟨Z, hd⟩ := MF.thetaData (fun α => πE (onL (i α) fun u => c₀ (α, true, u)))
      (fun α => πE (onL (i α) fun u => c₀ (α, false, u))) (fun α => (hol α _).2) fun α => (hol α _).2
    rw [rank_Theta_max MF hd, finrank_resU_E T M]
    exact Nat.add_le_add le_rfl (rank_Bform_le MF (pairsIn zeroSum) hd
      (fun α => ⟨i α, hol α _, hol α _⟩) fun α => (hol α _).2)
  have h2 := congrArg (MvPolynomial.aeval (Sum.elim v
    fun a : Par N m₁ m₂ m₃ => if a.2.1 then p a.1 a.2.2 else q a.1 a.2.2) :
      MvPolynomial _ ℂ →ₐ[ℂ] L) hgen
  rw [map_zero, AlgHom.map_det, AlgHom.mapMatrix_apply, ← Matrix.submatrix_map, MEp_map] at h2
  apply hrc
  simp only [Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false] at h2
  have e1 : ∀ α, onL (i α) (fun u => p α u) = p α := fun α => hon _ _ (hp α).1
  have e2 : ∀ α, onL (i α) (fun u => q α u) = q α := fun α => hon _ _ (hq α).1
  simpa only [e1, e2] using h2

end QA

-- ===== from SecondA.lean =====
/-!
# QA/SecondA — the second forms at a point of maximal rank of `E` (quarter/second.md l.82–100)

At `v ∈ E` of maximal rank over `L` and pairs `(p_α, q_α)` in `E_{i(α)}`:
* `exists_Z`: operators `Z_α` on `K` with `S(v, a, Z_α l) = S(q_α, a, l)` (`a ∈ E`);
* `Bsum_eq_Bform`: `Σ ω(A_l p_α, A_{l'} q_α)` is `𝖡(l, l') = Σ S(p_α, l, Z_α l')`;
* `Bform_symm`: `𝖡(h, l) = 𝖡(l, h)` for `h ∈ H`, `l ∈ K`;
* `rank_le_bE`: `dim H − dim R ≤ b_E` for every such combination (`R = {r ∈ H : 𝖡(H, r) = 0}`).
-/

open Module Matrix Circle

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L]
  {T : Trio m₁ m₂ m₃} {v : Idx m₁ m₂ m₃ → L}

theorem S_cyc (a b c : Idx m₁ m₂ m₃ → L) : S3 T a b c = S3 T b c a := by
  rw [S_swap12, S_swap23]; ring

theorem HU_eq : HU (S3 T) (EL m₁ m₂ m₃ L) v = HL T v := by
  ext h
  rw [mem_HL]
  refine and_congr Iff.rfl (forall₂_congr fun e _ => ?_)
  rw [S_swap23, neg_eq_zero]

theorem KW_top_eq : KW (S3 T) (EL m₁ m₂ m₃ L) ⊤ v = KL T v := by
  ext l
  simp only [KW, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq,
    Submodule.mem_top, true_and]
  rw [mem_KL]
  exact forall₂_congr fun e _ => by rw [S_swap23, neg_eq_zero]

theorem KW_E_eq : KW (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) v = HL T v := HU_eq

variable (M : MaxPt T v)
include M

/-- `𝓛_p(H, H) = 0` -/
theorem MaxPt.killE {p : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) {h h' : Idx m₁ m₂ m₃ → L}
    (hh : h ∈ HL T v) (hh' : h' ∈ HL T v) : S3 T p h h' = 0 := by
  rw [S_cyc]; exact M.HKE hh (HL_le_KL hh') hp

variable {N : ℕ} {p q : Fin N → Idx m₁ m₂ m₃ → L}

/-- the operators `Z_α` on all of `K` -/
theorem MaxPt.exists_Z (hp : ∀ α, p α ∈ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ EL m₁ m₂ m₃ L) :
    ∃ Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L),
      ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z := by
  have hs : ∀ a b, S3 T v a b = -S3 T v b a := fun a b => S_swap23 v a b
  choose Z hZ hZ' using fun α => QA.exists_Z (𝓛 := S3 T) (U := EL m₁ m₂ m₃ L) (ξ₀ := v) hs
    (KL T v) (S3 T (q α)) (fun h hh l hl => by
      rw [HU_eq] at hh
      rw [S_cyc]; exact M.HKE hh hl (hq α))
  refine ⟨Z, ⟨le_top, hs, fun α h hh h' hh' => ?_, fun α l _ => hZ α l, fun α l hl a ha => ?_⟩⟩
  · rw [HU_eq] at hh hh'; exact M.killE (hp α) hh hh'
  · rw [KW_top_eq] at hl; exact hZ' α l hl a ha

variable {Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}

theorem ThetaData.solK (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z) (α : Fin N)
    {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) {a : Idx m₁ m₂ m₃ → L} (ha : a ∈ EL m₁ m₂ m₃ L) :
    S3 T v a (Z α l) = S3 T (q α) a l := by
  exact hd.solZ α l (by rw [KW_top_eq]; exact hl) a ha

omit M in
theorem ThetaData.memK (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z) (α : Fin N)
    (l : Idx m₁ m₂ m₃ → L) (hl : l ∈ KL T v) : Z α l ∈ EL m₁ m₂ m₃ L :=
  hd.memZ α l (by rw [KW_top_eq]; exact hl)

/-- **`Bsum` is `𝖡`** -/
theorem MaxPt.Bsum_eq (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ EL m₁ m₂ m₃ L)
    (A : (Idx m₁ m₂ m₃ → L) → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L))
    {l l' : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) (hl' : l' ∈ KL T v) (hA : RepL T v l (A l))
    (hA' : RepL T v l' (A l')) :
    ∑ α, S3 T v (A l (p α)) (A l' (q α)) = Bform (S3 T) p Z l l' := by
  rw [Bform_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hZ := hd.memK α l' hl'
  have hAq := (hA' (q α) (hq α)).1
  have hAp := (hA (p α) (hp α)).1
  -- `Z l' + A l' q ∈ H`
  have hH : Z α l' + A l' (q α) ∈ HL T v := by
    refine mem_HL.mpr ⟨Submodule.add_mem _ hZ hAq, fun e he => ?_⟩
    rw [map_add, LinearMap.add_apply, (hA' (q α) (hq α)).2 e he, S_swap23 v (Z α l') e,
      hd.solK M α hl' he]
    rw [S_cyc l' (q α) e]; ring
  have h1 : S3 T v (A l (p α)) (A l' (q α)) = -S3 T v (A l (p α)) (Z α l') := by
    have h0 : S3 T v (A l (p α)) (Z α l' + A l' (q α)) = 0 := by
      rw [S_swap23, M.rad_zero hH (A l (p α)), neg_zero]
    rw [map_add] at h0
    linear_combination h0
  rw [h1, (hA (p α) (hp α)).2 _ hZ, S_cyc l (p α) (Z α l'), S_swap23 (p α) (Z α l') l]
  ring

/-- `𝖡(h, l) = 𝖡(l, h)` for `h ∈ H`, `l ∈ K` -/
theorem MaxPt.Bform_symm (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ EL m₁ m₂ m₃ L) {h l : Idx m₁ m₂ m₃ → L}
    (hh : h ∈ HL T v) (hl : l ∈ KL T v) : Bform (S3 T) p Z h l = Bform (S3 T) p Z l h := by
  obtain ⟨Ah, hAh⟩ := M.exists_A (HL_le_KL hh)
  obtain ⟨Al, hAl⟩ := M.exists_A hl
  classical
  set A : (Idx m₁ m₂ m₃ → L) → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) :=
    fun x => if x = h then Ah else Al
  by_cases hlh : l = h
  · rw [hlh]
  have eAh : A h = Ah := if_pos rfl
  have eAl : A l = Al := if_neg hlh
  rw [← M.Bsum_eq hd hp hq A (HL_le_KL hh) hl (eAh ▸ hAh) (eAl ▸ hAl),
    ← M.Bsum_eq hd hp hq A hl (HL_le_KL hh) (eAl ▸ hAl) (eAh ▸ hAh), eAh, eAl]
  exact Finset.sum_congr rfl fun α _ => M.symm_second hh hl hAh hAl (hp α) (hq α)

/-- `R = {r ∈ H : 𝖡(H, r) = 0}` -/
def Rset (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → L) (p : Fin N → Idx m₁ m₂ m₃ → L)
    (Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)) : Submodule L (Idx m₁ m₂ m₃ → L) :=
  Kbeta (S3 T) (EL m₁ m₂ m₃ L) (EL m₁ m₂ m₃ L) v p Z

omit M in
theorem mem_Rset {r : Idx m₁ m₂ m₃ → L} :
    r ∈ Rset T v p Z ↔ r ∈ HL T v ∧ ∀ h ∈ HL T v, Bform (S3 T) p Z h r = 0 := by
  change r ∈ KW _ _ _ v ∧ (∀ h ∈ HU _ _ v, _) ↔ _
  rw [KW_E_eq, HU_eq]

/-- **every combination has rank `≤ b_E` on `H`** -/
theorem MaxPt.rank_le_bE (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z) (i : Fin N → Fin 3)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) :
    finrank L (HL T v) ≤ bEs T + finrank L (Rset T v p Z) := by
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hdE := hd.mono (le_refl (EL m₁ m₂ m₃ L)) le_top
  have h1 := hdE.finrank_range
  have h2 := rank_ThetaE_le M.h₁ M.h₂ M.h₃ M.hr M.mem i hp hq
  have h3 := finrank_HU (𝓛 := S3 T) (U := EL m₁ m₂ m₃ L) (ξ₀ := v) (fun ξ a b => S_swap23 ξ a b)
  rw [finrank_resU_E T M, HU_eq] at h3
  rw [HU_eq] at h1
  change _ + finrank L (Rset T v p Z) + _ = _ at h1
  have h4 : (N + 1) * finrank L (EL m₁ m₂ m₃ L) =
      (N + 1) * twoK T + (N + 1) * finrank L (HL T v) := by rw [← h3]; ring
  have h5 : (N + 2) * twoK T = (N + 1) * twoK T + twoK T := by ring
  omega

end QA
