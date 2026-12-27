import P.S45.AlgBranchDeg1
import P.S45.AlgBranchCharp

/-!
# S45/AlgBranchDeg2a — the eigenform identities at a kernel vector over a larger field

`ED : EigenData T` gives `det ι_h τ_J = det ω_J ∏ λ_t(h)^{2d_t}` for `h ∈ H = ker ω` over `K = ℂ(z,x)`. Here the same
at every vector `Y` over a field `F'` (with `ψ : K̄ → F'`) which is killed by `ω`: `det_transfer`, and for the orbit
coefficients `coeff_transfer`. The forms are extended by `mu ψ t Y = Σ_a Y_a ψ(λ_t(e_a))`. Proof: with `ω S ω = ω`,
`Pm = 1 - S ω` maps `K^D` into `H` and fixes `Y`; both sides are polynomials in `y` at `h = Pm y`, equal for all
`y ∈ K^D`, `K` infinite, hence equal at `Y`.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15.AlgB

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "D" => Idx m₁ m₂ m₃

/-- a generalized inverse -/
theorem exists_ginv {k : Type*} [Field k] {n : Type*} [Fintype n] [DecidableEq n] (ω : Matrix n n k) :
    ∃ S : Matrix n n k, ω * S * ω = ω := by
  obtain ⟨r, hr⟩ := ω.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective ω.mulVecLin.range_rangeRestrict
  obtain ⟨g, hg⟩ := LinearMap.exists_extend r
  refine ⟨LinearMap.toMatrix' g, Matrix.ext_of_mulVec_single fun j => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  set v := ω.mulVec (Pi.single j 1)
  have h1 : g v = r ⟨v, ⟨_, rfl⟩⟩ := LinearMap.congr_fun hg ⟨v, ⟨_, rfl⟩⟩
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hr ⟨v, ⟨_, rfl⟩⟩)

/-- a projection matrix onto the kernel -/
theorem exists_proj (T : Trio m₁ m₂ m₃) : ∃ Pm S : Matrix D D K, omegaGen T * Pm = 0 ∧ Pm = 1 - S * omegaGen T := by
  obtain ⟨S, hS⟩ := exists_ginv (omegaGen T)
  exact ⟨_, S, by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hS, sub_self], rfl⟩

variable {F' : Type*} [Field F'] (ψ : Kbar m₁ m₂ m₃ →+* F')

/-- the form of index `t` over `F'` -/
def mu {T : Trio m₁ m₂ m₃} (ED : EigenData T) (t : Fin ED.n) (Y : D → F') : F' :=
  ∑ a, Y a * ψ (ED.lam t (Pi.single a 1))

/-- the forms in coordinates -/
theorem lam_toBar {T : Trio m₁ m₂ m₃} (ED : EigenData T) (t : Fin ED.n) (v : D → K) :
    ED.lam t (toBar v) = ∑ a, algebraMap K Kb (v a) * ED.lam t (Pi.single a 1) := by
  conv_lhs => rw [← Finset.univ_sum_single (toBar v)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← smul_eq_mul (algebraMap K Kb (v a)), ← map_smul]
  congr 1
  rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rfl

/-- two polynomials that agree on `K^D` agree everywhere -/
theorem poly_transfer {G₁ G₂ : MvPolynomial D Kb} (h : ∀ y : D → K, eval (toBar y) G₁ = eval (toBar y) G₂)
    (Y : D → F') : eval₂ ψ Y G₁ = eval₂ ψ Y G₂ := by
  have : G₁ = G₂ := by
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap K Kb))
      (fun _ => Set.infinite_range_of_injective (algebraMap K Kb).injective) fun x hx => ?_
    choose y hy using fun a => hx a (Set.mem_univ a)
    have hxy : x = toBar y := funext fun a => (hy a).symm
    rw [hxy]; exact h y
  rw [this]

section proj

variable {T : Trio m₁ m₂ m₃} (ED : EigenData T)
  (Pm : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kzx m₁ m₂ m₃))

/-- the coordinates of `Pm y` as polynomials in `y` -/
def hp (u : D) : MvPolynomial D Kb := ∑ c, C (algebraMap K Kb (Pm u c)) * X c

/-- `λ_t(Pm y)` as a polynomial in `y` -/
def lp (t : Fin ED.n) : MvPolynomial D Kb := ∑ a, hp Pm a * C (ED.lam t (Pi.single a 1))

theorem eval_hp (y : D → K) (u : D) : eval (toBar y) (hp Pm u) = algebraMap K Kb (Pm.mulVec y u) := by
  rw [hp, map_sum, Matrix.mulVec, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [map_mul, eval_C, eval_X, map_mul]; rfl

theorem eval_lp (y : D → K) (t : Fin ED.n) :
    eval (toBar y) (lp ED Pm t) = ED.lam t (toBar (Pm.mulVec y)) := by
  rw [lp, map_sum, lam_toBar]
  exact Finset.sum_congr rfl fun c _ => by rw [map_mul, eval_C, eval_hp]

variable {ψ} {Pm} {Y : Idx m₁ m₂ m₃ → F'}

theorem eval₂_hp (hY : (Pm.map fun y => ψ (algebraMap K Kb y)).mulVec Y = Y) (u : D) :
    eval₂ ψ Y (hp Pm u) = Y u := by
  rw [hp, eval₂_sum]
  conv_rhs => rw [← hY]
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun c _ => by rw [eval₂_mul, eval₂_C, eval₂_X]; rfl

theorem eval₂_lp (hY : (Pm.map fun y => ψ (algebraMap K Kb y)).mulVec Y = Y) (t : Fin ED.n) :
    eval₂ ψ Y (lp ED Pm t) = mu ψ ED t Y := by
  rw [lp, eval₂_sum, mu]
  exact Finset.sum_congr rfl fun c _ => by rw [eval₂_mul, eval₂_C, eval₂_hp hY]

end proj

variable {T : Trio m₁ m₂ m₃} (ED : EigenData T)

/-- `Pm` fixes a kernel vector over `F'` -/
theorem proj_fix {Pm S : Matrix D D K} (hP : Pm = 1 - S * omegaGen T) {Y : D → F'}
    (hY : ((omegaGen T).map fun y => ψ (algebraMap K Kb y)).mulVec Y = 0) :
    (Pm.map fun y => ψ (algebraMap K Kb y)).mulVec Y = Y := by
  let Φ : K →+* F' := ψ.comp (algebraMap K Kb)
  have h1 : Pm.map (fun y => ψ (algebraMap K Kb y)) = 1 - S.map Φ * (omegaGen T).map Φ := by
    change Pm.map Φ = _
    rw [hP, Matrix.map_sub Φ (map_sub Φ), Matrix.map_mul, Matrix.map_one Φ (map_zero Φ) (map_one Φ)]
  have h2 : ((omegaGen T).map Φ).mulVec Y = 0 := hY
  rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero, sub_zero]

/-- **the factorization of the minors at a kernel vector over `F'`** -/
theorem det_transfer {Y : D → F'} (hY : ((omegaGen T).map fun y => ψ (algebraMap K Kb y)).mulVec Y = 0)
    (J : Finset D) (hJ : J.card = (omegaGen T).rank) :
    (Matrix.of fun a b : J => ∑ u, Y u * ψ (algebraMap K Kb
        (T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u a.1 b.1))).det =
      ψ (algebraMap K Kb (Matrix.of fun a b : J => omegaGen T a.1 b.1).det) * ∏ t, mu ψ ED t Y ^ (2 * ED.d t) := by
  obtain ⟨Pm, S, hωP, hP⟩ := exists_proj T
  have hfix := proj_fix ψ hP hY
  let G₁ : MvPolynomial D Kb := (Matrix.of fun a b : J => ∑ u, hp Pm u * C (algebraMap K Kb
    (T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u a.1 b.1))).det
  let G₂ : MvPolynomial D Kb := C (algebraMap K Kb (Matrix.of fun a b : J => omegaGen T a.1 b.1).det) *
    ∏ t, lp ED Pm t ^ (2 * ED.d t)
  have h := poly_transfer ψ (G₁ := G₁) (G₂ := G₂) (fun y => by
    have hmem : Pm.mulVec y ∈ Hgen T := by
      change (omegaGen T).mulVec _ = 0
      rw [Matrix.mulVec_mulVec, hωP, Matrix.zero_mulVec]
    have h1 := ED.factor J hJ _ hmem
    have h2 : eval (toBar y) G₁ = (Matrix.of fun a b : J => algebraMap K Kb
        (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) (Pm.mulVec y) a.1 b.1)).det := by
      simp only [G₁]
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, eval_C, eval_hp,
        contract]
    have h3 : eval (toBar y) G₂ = (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)).det *
        ∏ t, ED.lam t (toBar (Pm.mulVec y)) ^ (2 * ED.d t) := by
      simp only [G₂]
      rw [map_mul, map_prod, eval_C, RingHom.map_det]
      simp only [map_pow, eval_lp]
      rfl
    rw [h2, h3, h1]) Y
  have h4 : eval₂ ψ Y G₁ = (Matrix.of fun a b : J => ∑ u, Y u * ψ (algebraMap K Kb
        (T.tauZ (genPt (none : ZX m₁ m₂ m₃)) u a.1 b.1))).det := by
    simp only [G₁]
    rw [← coe_eval₂Hom, RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_eval₂Hom]
    rw [eval₂_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [eval₂_mul, eval₂_C, eval₂_hp hfix]
  have h5 : eval₂ ψ Y G₂ = ψ (algebraMap K Kb (Matrix.of fun a b : J => omegaGen T a.1 b.1).det) *
      ∏ t, mu ψ ED t Y ^ (2 * ED.d t) := by
    simp only [G₂]
    rw [← coe_eval₂Hom, map_mul, map_prod]
    simp only [map_pow, coe_eval₂Hom, eval₂_C, eval₂_lp ED hfix]
  rw [← h4, h, h5]

/-- **the orbit coefficients at a kernel vector over `F'`** -/
theorem coeff_transfer {Y : D → F'} (hY : ((omegaGen T).map fun y => ψ (algebraMap K Kb y)).mulVec Y = 0)
    {s : Fin ED.n} {j : ℕ} {c : MvPolynomial D K} (hc : CoeffPoly ED s j c) :
    eval₂ (ψ.comp (algebraMap K Kb)) Y c = ((orbitFinset ED s).val.map fun t => mu ψ ED t Y).esymm j := by
  obtain ⟨Pm, S, hωP, hP⟩ := exists_proj T
  have hfix := proj_fix ψ hP hY
  let G₁ : MvPolynomial D Kb := eval₂ (C.comp (algebraMap K Kb)) (hp Pm) c
  let G₂ : MvPolynomial D Kb := ((orbitFinset ED s).val.map fun t => lp ED Pm t).esymm j
  have h := poly_transfer ψ (G₁ := G₁) (G₂ := G₂) (fun y => by
    have hmem : Pm.mulVec y ∈ Hgen T := by
      change (omegaGen T).mulVec _ = 0
      rw [Matrix.mulVec_mulVec, hωP, Matrix.zero_mulVec]
    have h1 := hc _ hmem
    have h2 : eval (toBar y) G₁ = algebraMap K Kb (eval (Pm.mulVec y) c) := by
      simp only [G₁]
      rw [hom_eval₂, ← eval₂_id, hom_eval₂]
      congr 1
      · ext z; simp
      · funext u; exact eval_hp Pm y u
    rw [h2, h1, orbEsymm]
    simp only [G₂, Finset.esymm_map_val, map_sum, map_prod, eval_lp]) Y
  have h4 : eval₂ ψ Y G₁ = eval₂ (ψ.comp (algebraMap K Kb)) Y c := by
    simp only [G₁]
    rw [← coe_eval₂Hom, hom_eval₂]
    congr 1
    · ext z; simp
    · funext u; exact eval₂_hp hfix u
  rw [← h4, h]
  simp only [G₂]
  rw [← coe_eval₂Hom]
  simp only [Finset.esymm_map_val, map_sum, map_prod, coe_eval₂Hom, eval₂_lp ED hfix]

/-- the forms are `1` at the generic point -/
theorem mu_x (t : Fin ED.n) : mu ψ ED t (fun a => ψ (algebraMap K Kb (genPt (some a)))) = 1 := by
  have h := congrArg ψ (ED.at_x t)
  rw [lam_toBar, map_sum, map_one] at h
  rw [mu, ← h]
  exact Finset.sum_congr rfl fun a _ => by rw [map_mul]

theorem mu_sub (t : Fin ED.n) (c : F') (x Y : D → F') :
    mu ψ ED t (fun a => c * x a - Y a) = c * mu ψ ED t x - mu ψ ED t Y := by
  simp only [mu, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end S3.O15.AlgB
