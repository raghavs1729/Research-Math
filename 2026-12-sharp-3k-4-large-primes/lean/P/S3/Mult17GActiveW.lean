import P.S3.Mult17GBlockA

/-!
# S3/Mult17GActiveW — D2 from `RootAll` with the weak chart input (no kernel condition)

Over `RootAll` ((R) everywhere) the kernel condition `ker L_t(y + w) = H₀ ⊕ ℂw` is not needed: for `y, w ∈ K`,
`y ∈ ker L_t(y + w)` by alternation (`mem_ker_Lt_add`), and `RootAll` has no kernel hypothesis. So `ActiveGraphVanish`
follows from `RootAll`, the uniform presentation of orbit polynomials (`exists_param_orbit`), branch values (D1) and
`ActiveChartInputW`: a chart with separation, the same graph and `y ∈ H₀` near some graph parameter, and `w ∈ K` with
all `ν_i(w) ≠ 0` and `p = (e^t, Z_t(y + w))` off any given nonzero polynomial.
-/

open Polynomial Circle Matrix

noncomputable section

namespace S3.M17

open S3.O15 S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

theorem altExtend_cyc {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) (u a b : Idx m₁ m₂ m₃) :
    altExtend g u a b = altExtend g b u a := by
  rcases u with i | j | k <;> rcases a with i' | j' | k' <;> rcases b with i'' | j'' | k'' <;>
    simp only [altExtend, neg_neg, neg_zero]

theorem contract_add {F : Type*} [Field F] (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F)
    (x x' : Idx m₁ m₂ m₃ → F) : Circle.contract τ (x + x') = Circle.contract τ x + Circle.contract τ x' := by
  ext a b
  simp only [Circle.contract, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- for `y, w ∈ K`: `y ∈ ker L_t(y + w)` -/
theorem mem_ker_Lt_add (T : Trio m₁ m₂ m₃) (t : ℂ) {y w : Idx m₁ m₂ m₃ → ℂ}
    (hy : (T.Lt t y).mulVec y = 0) (hw : (T.Lt t y).mulVec w = 0) : (T.Lt t (y + w)).mulVec y = 0 := by
  rw [Trio.Lt, contract_add, Matrix.add_mulVec]
  have h1 : (Circle.contract (T.tauExp t) y).mulVec y = 0 := hy
  rw [h1, zero_add]
  funext a
  have hwa := congrFun hw a
  simp only [Trio.Lt, Circle.contract, Matrix.mulVec, dotProduct, Pi.zero_apply] at hwa ⊢
  -- `Σ_b Σ_u w_u τ(u,a,b) y_b = −Σ_b Σ_u y_u τ(u,a,b) w_b`
  have e : ∑ b, (∑ u, w u * T.tauExp t u a b) * y b = -∑ b, (∑ u, y u * T.tauExp t u a b) * w b := by
    simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 : T.tauExp t u a b = T.tauExp t b u a := altExtend_cyc _ u a b
    have h2 : T.tauExp t b u a = -T.tauExp t b a u := altExtend_swap23 _ b a u
    rw [h1, h2]; ring
  rw [e, hwa, neg_zero]

/-- **weak chart input** (no kernel condition) -/
def ActiveChartInputW {T : Trio m₁ m₂ m₃} (S3 : S3Data T) : Prop :=
  ∃ G' : FocalChart m₁ m₂ m₃, IsFocalChart T S3.Rsp G' ∧ ChartSep G' ∧
    ∀ bad : MvPolynomial (ZX m₁ m₂ m₃) ℂ, bad ≠ 0 → ∃ (t₀ : ℂ) (v₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧
      v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧
      ∀ t v, ‖t - t₀‖ < r → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < r →
        (0 < ‖t‖ ∧ ‖t‖ < S3.G.ε ∧ ‖v - S3.G.v₀‖ < S3.G.ρ) ∧ G'.Pt t v ∧ G'.y t v = S3.G.y t v ∧
        G'.y t v ∈ G'.H0 T t v ∧
        ∃ wc : Idx m₁ m₂ m₃ → ℂ, wc ∈ G'.Kker T t v ∧ (∀ i, G'.nu t v wc i ≠ 0) ∧
          MvPolynomial.eval (ptOf T t (G'.y t v + wc)) bad ≠ 0

set_option maxHeartbeats 2000000 in
/-- **D2 from `RootAll`** with the weak chart input -/
theorem activeGraphVanish_of_rootAllW {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hR : RootAll MM S3 ED sℓ) (hC : ActiveChartInputW S3) :
    ActiveGraphVanishQ MM S3 ED (orbitFinset ED sℓ) := by
  classical
  obtain ⟨G', hG', hsep', hbad⟩ := hC
  -- basis kernel fields and the uniform presentation
  obtain ⟨⟨dd, hddm⟩, hddint⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ))
    Finset.univ (fun ia : Fin (Module.finrank K (Hgen MM.T)) × Idx m₁ m₂ m₃ => bvec MM.T ia.1 ia.2)
  have hdd0 : dd ≠ 0 := nonZeroDivisors.ne_zero hddm
  choose n hn using fun ia => hddint ia (Finset.mem_univ ia)
  have hnK : ∀ i a, algebraMap _ K (n (i, a)) = algebraMap _ K dd * bvec MM.T i a := fun i a => by
    rw [hn (i, a), Algebra.smul_def]
  set Yb : Fin (Module.finrank K (Hgen MM.T)) → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ :=
    fun i a => n (i, a)
  have hYb : ∀ i, PolyKernelField MM.T (Yb i) := fun i => by
    show (fun a => algebraMap _ K (n (i, a))) ∈ Hgen MM.T
    have : (fun a => algebraMap _ K (n (i, a))) = algebraMap _ K dd • bvec MM.T i := by
      funext a; rw [hnK]; rfl
    rw [this]; exact (Hgen MM.T).smul_mem _ (bvec_mem MM.T i)
  obtain ⟨D, hD0, hpres⟩ := exists_param_orbit ED hd sℓ Yb hYb
  obtain ⟨Dbv, hDbv, hbv⟩ := branchValExists ED
  obtain ⟨Dg, hDg, hgood⟩ := generic_goodPt MM.T
  obtain ⟨J, hJ, hdet⟩ := exists_J MM.T
  obtain ⟨t₀, v₀, r, hr, hv₀, hball⟩ := hbad (D * Dbv * Dg * dd) (by simp [hD0, hDbv, hDg, hdd0])
  refine ⟨t₀, v₀, r, hr, hv₀, fun t v ht hv hvr => ?_⟩
  obtain ⟨hbnd, hPt, hyeq, hyH, wc, hwc, hnu, hbadp⟩ := hball t v ht hv hvr
  refine ⟨hbnd.1, hbnd.2.1, hbnd.2.2, fun s hs => ?_⟩
  set p := ptOf MM.T t (G'.y t v + wc)
  simp only [map_mul] at hbadp
  have hddp : MvPolynomial.eval p dd ≠ 0 := right_ne_zero_of_mul hbadp
  have hDgp : MvPolynomial.eval p Dg ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbadp)
  have hDbvp : MvPolynomial.eval p Dbv ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbadp))
  have hDp : MvPolynomial.eval p D ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbadp))
  obtain ⟨-, hbreg, hspan⟩ := hgood p hDgp
  -- `Z_t y` is in the kernel at `p`
  set Zy : Idx m₁ m₂ m₃ → ℂ := Zt MM.T t (G'.y t v)
  have hyK : (MM.T.Lt t (G'.y t v)).mulVec (G'.y t v) = 0 := hyH.1
  have hwK : (MM.T.Lt t (G'.y t v)).mulVec wc = 0 := hwc
  have hyLt : (MM.T.Lt t (G'.y t v + wc)).mulVec (G'.y t v) = 0 := mem_ker_Lt_add MM.T t hyK hwK
  have hZyker : Zy ∈ LinearMap.ker (omegaAt MM.T p).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact full_ker_of_Lt MM.T t _ _ hyLt
  obtain ⟨c, hcg⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hspan hZyker)
  set c₀ := fun i => c i / MvPolynomial.eval p dd
  set Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun a => ∑ i, MvPolynomial.C (c₀ i) * Yb i a
  have hYH : PolyKernelField MM.T Y := by
    show (fun a => algebraMap _ K (Y a)) ∈ Hgen MM.T
    have : (fun a => algebraMap _ K (Y a)) = ∑ i, algebraMap ℂ K (c₀ i) • fun a => algebraMap _ K (Yb i a) := by
      funext a
      simp only [Y, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K, MvPolynomial.algebraMap_eq]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hYb i)
  have hnval : ∀ i a, MvPolynomial.eval p (n (i, a)) = MvPolynomial.eval p dd * val p (bvec MM.T i a) := by
    intro i a
    have h1 := regAt_of_frac (p := p) (a := bvec MM.T i a) (n := n (i, a)) (d := dd)
      (by rw [hnK, mul_comm]) hddp
    rw [h1.val_eq]; field_simp
  have hYp : ∀ a, MvPolynomial.eval p (Y a) = Zy a := by
    intro a
    rw [← hcg]
    simp only [Y, Yb, c₀, map_sum, map_mul, MvPolynomial.eval_C, hnval, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, vval]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  -- (R) at `p` and the zero index
  obtain ⟨Q, N, hQ, hN⟩ := hpres c₀
  have hroot := hR G' hG' hsep' t v wc hPt hwc hnu (G'.y t v) hyH 0
  have hYp' : ∀ a, MvPolynomial.eval p (Y a) = Zt MM.T t (G'.y t v + (0 : ℂ) • wc) a := by
    intro a; rw [hYp, zero_smul, add_zero]
  obtain ⟨Lam, hLam⟩ := hbv p hDbvp
  have hprod := rootR_prod hroot Y hYH hYp' Q D N hQ hN Lam hLam
  have h0 := (mul_eq_zero.1 hprod).resolve_left hDp
  obtain ⟨s₀, hs₀Δ, hs₀0⟩ := Finset.prod_eq_zero_iff.1 h0
  have hL0 : ∑ a, Lam s₀ a * MvPolynomial.eval p (Y a) = 0 := by
    simp only [hYp']; rw [← neg_eq_zero, ← zero_sub]; exact hs₀0
  set L : Fin ED.n → ℂ := fun u => ∑ a, Lam u a * MvPolynomial.eval p (Y a)
  have hLY : BranchValYQ ED Y p L := branchValY_of_branchVal ED Y hLam
  -- the twist
  have hs' : s ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hs
  have hs₀ : s₀ ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hs₀Δ
  obtain ⟨σ, hσ⟩ : s₀ ∈ orbitSet ED s := orbit_trans (orbit_symm hs') hs₀
  choose π _ hπ using fun u => perm_global ED hd J hJ hdet σ u
  have hπs : π s = s₀ := eq_of_lam_eq ED fun h hh => by rw [hπ s h hh, hσ h hh]
  refine ⟨Y, hYH, p, L ∘ π, rfl, fun a => ?_, branchValY_twist ED Y σ π (fun u => hπ u _ hYH) hLY, ?_⟩
  · rw [hYp, ← hyeq]; rfl
  · show L (π s) = 0
    rw [hπs]; exact hL0

end S3.M17
