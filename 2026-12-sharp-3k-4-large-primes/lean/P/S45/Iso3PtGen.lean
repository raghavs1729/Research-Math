import P.S45.Iso3PtDistinct
import P.S3.Principal
import P.S3.RankBound

/-!
# S45/Iso3PtGen — the generic layer of `Iso3.PtComplete`

Over `R = ℂ[z, x]`, `K = ℂ(z, x)`:

* `LP T g`: the polynomial matrix `z^D τ_z(g, ·, ·)` of a polynomial vector `g` (`LP T x = S3.omegaP T`);
* `x_mem_Hgen'`: the position vector lies in `H` (Euler);
* `exists_J`: a principal block `J` of size `rank ω` with nonzero determinant;
* `exists_fields`: polynomial kernel fields `W_b`, `b ∉ J`, with `W_b = q_b e_b` on the complement of `J`;
* `det_rel`: **`EigenData.factor` at points**: for a polynomial kernel field `W`, `c ∈ ℂ` and a system of values
  `Lam` at `p`: `det (z^D τ_z(W − c x, ·, ·))_{JJ}(p) = det (z^D ω)_{JJ}(p) · ∏_s (Λ_s(W) − c)^{2 d_s}`.
-/

open MvPolynomial Matrix Module

noncomputable section

namespace Circle

namespace S45

namespace Iso3

open S3.G16 Fuchs

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- the principal block of a matrix applied to a vector supported on `J` -/
theorem mulVec_blk {F ι : Type*} [CommRing F] [Fintype ι] (M : Matrix ι ι F) (J : Finset ι) (k : ι → F)
    (hk : ∀ b, b ∉ J → k b = 0) (a : J) :
    ((Matrix.of fun a b : J => M a.1 b.1) *ᵥ fun b : J => k b.1) a = (M *ᵥ k) a.1 := by
  simp only [mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_coe_sort J (fun b => M a.1 b * k b)]
  exact Finset.sum_subset (Finset.subset_univ J) fun b _ hb => by rw [hk b hb, mul_zero]

/-- the polynomial matrix `z^D τ_z(g, ·, ·)` -/
def LP (T : Trio m₁ m₂ m₃) (g : Idx m₁ m₂ m₃ → R) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) R :=
  fun v w => ∑ u, g u * S3.tauP T u v w

theorem LP_x (T : Trio m₁ m₂ m₃) : LP T (fun u => X (some u)) = S3.omegaP T := rfl

theorem map_LP (T : Trio m₁ m₂ m₃) (g : Idx m₁ m₂ m₃ → R) (v w : Idx m₁ m₂ m₃) :
    algebraMap R K (LP T g v w) = (genPt (none : ZX m₁ m₂ m₃) : K) ^ S3.Dexp T *
      contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃) : K)) (fun u => algebraMap R K (g u)) v w := by
  simp only [LP, contract, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, S3.tauP, map_altExtend', Trio.tauZ, mul_left_comm,
    mul_altExtend ((genPt (none : ZX m₁ m₂ m₃) : K) ^ S3.Dexp T)]
  have e : (fun i j k => algebraMap R K (X none ^ (S3.Dexp T - T.K i j k).toNat)) =
      fun i j k => (genPt (none : ZX m₁ m₂ m₃) : K) ^ S3.Dexp T * (genPt (none : ZX m₁ m₂ m₃) : K) ^ (-(T.K i j k)) := by
    funext i j k
    rw [map_pow, zpow_mul_zpow_toNat S3.genPt_none_ne_zero (S3.K_le_Dexp T i j k)]
    rfl
  rw [e]

theorem eval_LP (T : Trio m₁ m₂ m₃) (g : Idx m₁ m₂ m₃ → R) {z : ℂ} (hz : z ≠ 0) (x : Idx m₁ m₂ m₃ → ℂ)
    (v w : Idx m₁ m₂ m₃) :
    eval (fun o => Option.elim o z x) (LP T g v w) = z ^ S3.Dexp T *
      contract (T.tauZ z) (fun u => eval (fun o => Option.elim o z x) (g u)) v w := by
  simp only [LP, contract, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, S3.tauP, map_altExtend', Trio.tauZ, mul_left_comm, mul_altExtend (z ^ S3.Dexp T)]
  have e : (fun i j k => eval (fun o => Option.elim o z x)
      ((X none : R) ^ (S3.Dexp T - T.K i j k).toNat)) =
      fun i j k => z ^ S3.Dexp T * z ^ (-(T.K i j k)) := by
    funext i j k
    rw [map_pow, zpow_mul_zpow_toNat hz (S3.K_le_Dexp T i j k), eval_X]
    rfl
  rw [e]

theorem tauP_swap13 (T : Trio m₁ m₂ m₃) (a v b : Idx m₁ m₂ m₃) : S3.tauP T b v a = -S3.tauP T a v b := by
  rw [S3.tauP, S3.altExtend'_swap23 _ b a v, S3.altExtend'_swap12 _ a b v, S3.altExtend'_swap23 _ a v b, neg_neg]

/-- **Euler**: the position vector lies in `H` -/
theorem x_mem_Hgen' (T : Trio m₁ m₂ m₃) : (fun v => (genPt (some v) : K)) ∈ Hgen T := by
  refine S3.mem_Hgen_of_omegaP T (c := 1) one_ne_zero (g := fun v => X (some v))
    (fun a => by rw [one_mul]; rfl) ?_
  funext v
  show ∑ w, S3.omegaP T v w * X (some w) = (0 : R)
  have key : ∑ w, S3.omegaP T v w * X (some w) = -∑ w, S3.omegaP T v w * X (some w) := by
    simp only [S3.omegaP, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tauP_swap13 T a v b]; ring
  have h2 : (2 : R) * ∑ w, S3.omegaP T v w * X (some w) = 0 := by linear_combination key
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem polyKernelField_zero (T : Trio m₁ m₂ m₃) : PolyKernelField T (0 : Idx m₁ m₂ m₃ → R) := by
  show (fun a => algebraMap R K ((0 : Idx m₁ m₂ m₃ → R) a)) ∈ Hgen T
  simp only [Pi.zero_apply, map_zero]; exact (Hgen T).zero_mem

theorem algebraMap_C (c : ℂ) : algebraMap R K (C c) = algebraMap ℂ K c := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- `ℂ`-combinations of polynomial kernel fields -/
theorem polyKernelField_comb (T : Trio m₁ m₂ m₃) {ι : Type*} [Fintype ι] (γ : ι → ℂ) (W : ι → Idx m₁ m₂ m₃ → R)
    (hW : ∀ b, PolyKernelField T (W b)) : PolyKernelField T (fun i => ∑ b, C (γ b) * W b i) := by
  show (fun a => algebraMap R K (∑ b, C (γ b) * W b a)) ∈ Hgen T
  have e : (fun a => algebraMap R K (∑ b, C (γ b) * W b a)) =
      ∑ b, algebraMap ℂ K (γ b) • (fun a => algebraMap R K (W b a)) := by
    funext a
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, algebraMap_C, Pi.smul_apply, smul_eq_mul]
  rw [e]
  exact (Hgen T).sum_mem fun b _ => (Hgen T).smul_mem _ (hW b)

theorem omegaGen_skew (T : Trio m₁ m₂ m₃) (a b : Idx m₁ m₂ m₃) : omegaGen T b a = -omegaGen T a b := by
  simp only [omegaGen, contract, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [Trio.tauZ, altExtend_swap23', mul_neg]

/-- a principal block of size `rank ω` with nonzero determinant -/
theorem exists_J (T : Trio m₁ m₂ m₃) : ∃ J : Finset (Idx m₁ m₂ m₃), J.card = (omegaGen T).rank ∧
    (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0 :=
  S3.exists_principal_det_ne_zero (omegaGen T) (omegaGen_skew T)

/-- the determinant of the principal block of `z^D ω` is a nonzero polynomial -/
theorem detJ_ne_zero (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0) :
    (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det ≠ 0 := by
  intro h0
  have h1 := congrArg (algebraMap R K) h0
  have e : (algebraMap R K).mapMatrix (Matrix.of fun a b : J => S3.omegaP T a.1 b.1) =
      (genPt (none : ZX m₁ m₂ m₃) : K) ^ S3.Dexp T • (Matrix.of fun a b : J => omegaGen T a.1 b.1) := by
    ext a b
    have := congrFun (congrFun (S3.map_omegaP T) a.1) b.1
    simpa using this
  rw [RingHom.map_det, e, Matrix.det_smul, map_zero] at h1
  exact hdet ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (zpow_ne_zero _ S3.genPt_none_ne_zero)))

/-- kernel fields normalized on the complement of `J` -/
theorem exists_fields (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (hJ : J.card = (omegaGen T).rank)
    (hdet : (Matrix.of fun a b : J => omegaGen T a.1 b.1).det ≠ 0) :
    ∃ (q : Idx m₁ m₂ m₃ → R) (W : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → R), (∀ b, q b ≠ 0) ∧
      (∀ b, PolyKernelField T (W b)) ∧
      ∀ b, b ∉ J → ∀ b', b' ∉ J → W b b' = if b = b' then q b else 0 := by
  classical
  let res : Hgen T →ₗ[K] ({b // b ∉ J} → K) :=
    (LinearMap.funLeft K K (Subtype.val : {b // b ∉ J} → Idx m₁ m₂ m₃)).comp (Hgen T).subtype
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨h, hh⟩ h0
    have h0' : ∀ b, b ∉ J → h b = 0 := fun b hb => congrFun h0 ⟨b, hb⟩
    have hk : omegaGen T *ᵥ h = 0 := hh
    have hJ0 : (Matrix.of fun a b : J => omegaGen T a.1 b.1) *ᵥ (fun a : J => h a.1) = 0 := by
      funext a
      rw [mulVec_blk (omegaGen T) J h h0' a, hk]; rfl
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hJ0
    refine Subtype.ext (funext fun b => ?_)
    by_cases hb : b ∈ J
    · exact congrFun hz ⟨b, hb⟩
    · exact h0' b hb
  have hfr : finrank K (Hgen T) = finrank K ({b // b ∉ J} → K) := by
    have h1 : (omegaGen T).rank + finrank K (Hgen T) = Fintype.card (Idx m₁ m₂ m₃) := by
      have := LinearMap.finrank_range_add_finrank_ker (omegaGen T).mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Matrix.finrank_range_mulVecLin] at this
      exact this
    have h2 : Fintype.card {b // b ∉ J} = Fintype.card (Idx m₁ m₂ m₃) - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [Module.finrank_fintype_fun_eq_card, h2]
    omega
  have hsurj : Function.Surjective res :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj
  have key : ∀ b : Idx m₁ m₂ m₃, ∃ (q : R) (W : Idx m₁ m₂ m₃ → R), q ≠ 0 ∧ PolyKernelField T W ∧
      (b ∉ J → ∀ b', b' ∉ J → W b' = if b = b' then q else 0) := by
    intro b
    by_cases hb : b ∈ J
    · exact ⟨1, 0, one_ne_zero, polyKernelField_zero T, fun h => absurd hb h⟩
    obtain ⟨⟨h, hh⟩, hres⟩ := hsurj (Pi.single ⟨b, hb⟩ 1)
    obtain ⟨q, W, hq, hW, hWq⟩ := exists_polyField T hh
    refine ⟨q, W, hq, hW, fun _ b' hb' => ?_⟩
    have h1 : h b' = if b = b' then 1 else 0 := by
      have := congrFun hres ⟨b', hb'⟩
      rw [show res ⟨h, hh⟩ ⟨b', hb'⟩ = h b' from rfl] at this
      by_cases e : b = b'
      · subst e; rw [if_pos rfl, this]; exact Pi.single_eq_same _ _
      · rw [if_neg e, this, Pi.single_apply, if_neg (fun h' => e (congrArg Subtype.val h').symm)]
    have h2 : algebraMap R K (W b') = algebraMap R K q * h b' := congrFun hWq b'
    apply IsFractionRing.injective R K
    rw [h2, h1]; split_ifs <;> simp
  choose q W hq hW hWq using key
  exact ⟨q, W, hq, hW, fun b hb b' hb' => hWq b hb b' hb'⟩

/-- **`EigenData.factor` at points** -/
theorem det_rel {T : Trio m₁ m₂ m₃} (ED : EigenData T) (J : Finset (Idx m₁ m₂ m₃))
    (hJ : J.card = (omegaGen T).rank) {W : Idx m₁ m₂ m₃ → R} (hW : PolyKernelField T W) (c : ℂ)
    {p : ZX m₁ m₂ m₃ → ℂ} {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ} (hLam : BranchVal ED p Lam) :
    (Matrix.of fun a b : J => eval p (LP T (fun u => W u - C c * X (some u)) a.1 b.1)).det =
      (Matrix.of fun a b : J => eval p (S3.omegaP T a.1 b.1)).det *
        ∏ s, (fieldAt (Lam s) p W - c) ^ (2 * ED.d s) := by
  set g : Idx m₁ m₂ m₃ → R := fun u => W u - C c * X (some u) with hg
  set h : Idx m₁ m₂ m₃ → K := fun u => algebraMap R K (g u) with hh'
  have hh : h ∈ Hgen T := by
    have e : h = (fun a => algebraMap R K (W a)) - algebraMap ℂ K c • (fun v => (genPt (some v) : K)) := by
      funext u
      show algebraMap R K (W u - C c * X (some u)) = _
      rw [map_sub, map_mul, algebraMap_C]; rfl
    rw [e]; exact (Hgen T).sub_mem hW ((Hgen T).smul_mem _ (x_mem_Hgen' T))
  have hf := ED.factor J hJ h hh
  have hl : ∀ s, ED.lam s (toBar h) = ED.lam s (toBar fun a => algebraMap R K (W a)) - algebraMap ℂ Kb c := by
    intro s
    have e : toBar h = toBar (fun a => algebraMap R K (W a)) -
        algebraMap ℂ Kb c • toBar (fun v => (genPt (some v) : K)) := by
      funext u
      show algebraMap K Kb (algebraMap R K (W u - C c * X (some u))) = _
      rw [map_sub, map_mul, algebraMap_C, map_sub, map_mul, ← IsScalarTower.algebraMap_apply ℂ K Kb]; rfl
    rw [e, map_sub, map_smul, ED.at_x, smul_eq_mul, mul_one]
  set ζ : Kb := algebraMap K Kb ((genPt (none : ZX m₁ m₂ m₃) : K) ^ S3.Dexp T) with hζ
  have e1 : algebraMap R Kb (Matrix.of fun a b : J => LP T g a.1 b.1).det = ζ ^ J.card *
      (Matrix.of fun a b : J =>
        algebraMap K Kb (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1)).det := by
    have e : (algebraMap R Kb).mapMatrix (Matrix.of fun a b : J => LP T g a.1 b.1) =
        ζ • (Matrix.of fun a b : J =>
          algebraMap K Kb (contract (T.tauZ (genPt (none : ZX m₁ m₂ m₃))) h a.1 b.1)) := by
      ext a b
      show algebraMap R Kb (LP T g a.1 b.1) = ζ * algebraMap K Kb _
      rw [IsScalarTower.algebraMap_apply R K Kb, map_LP, map_mul]
    rw [RingHom.map_det, e, Matrix.det_smul, Fintype.card_coe]
  have e2 : algebraMap R Kb (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det = ζ ^ J.card *
      (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)).det := by
    have e : (algebraMap R Kb).mapMatrix (Matrix.of fun a b : J => S3.omegaP T a.1 b.1) =
        ζ • (Matrix.of fun a b : J => algebraMap K Kb (omegaGen T a.1 b.1)) := by
      ext a b
      show algebraMap R Kb (LP T (fun u => X (some u)) a.1 b.1) = ζ * algebraMap K Kb _
      rw [IsScalarTower.algebraMap_apply R K Kb, map_LP, map_mul]; rfl
    rw [RingHom.map_det, e, Matrix.det_smul, Fintype.card_coe]
  let Rel : MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ :=
    rename Sum.inl (Matrix.of fun a b : J => LP T g a.1 b.1).det -
      rename Sum.inl (Matrix.of fun a b : J => S3.omegaP T a.1 b.1).det *
        ∏ s, (formPoly ED s W - C c) ^ (2 * ED.d s)
  have hRel : MvPolynomial.aeval (eigVals ED) Rel = 0 := by
    simp only [Rel, map_sub, map_mul, map_prod, map_pow, aeval_eigVals_rename, aeval_formPoly,
      MvPolynomial.aeval_C]
    rw [e1, e2, hf]
    simp only [hl]
    ring
  have hpt := hLam Rel hRel
  simp only [Rel, map_sub, map_mul, map_prod, map_pow, eval_rename, eval_formPoly, eval_C,
    Sum.elim_comp_inl, RingHom.map_det] at hpt
  exact sub_eq_zero.1 hpt

end Iso3

end S45

end Circle
