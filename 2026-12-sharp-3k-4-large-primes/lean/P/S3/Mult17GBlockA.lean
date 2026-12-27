import P.S3.Mult17GActive
import P.S3.GraphPtCut

/-!
# S3/Mult17GBlockA — block A of the plan: `GraphPt` from `RootAll` (and the existence of branch values)

`graphPt_of_rootAll : (∀ s, 1 ≤ d s) → RootAll MM S3 ED sℓ → GraphPt MM S3 ED sℓ`.

* **Uniform presentation** (`exists_param_orbit`): for the basis kernel fields `Y_i` (`d·b_i`, `b_i` a basis of `H`) the
  parametric orbit product `∏_{u ∈ orbit(sℓ)} (X − Σ_i c_i λ_u(Y_i))` has Galois-invariant coefficients (in
  `K̄[c]`), hence coefficients in `𝕂`; one denominator `D ∈ ℂ[z, x]` clears them all. So for every constant
  combination `Y = Σ c_i Y_i` the orbit polynomial `Q_Y` has a presentation `D · Q_Y = N_Y` with the SAME `D`.
* At a point `p = (e^t, Z_t(y + w))` with the kernel `H₀ ⊕ ℂw` and `p` off `D · d · (generic polynomial)`: every
  `Z_t(h₀ + βw)` is in the kernel at `p`, hence `= Y(p)` for a constant combination `Y` (`generic_goodPt`); `RootAll`
  gives `N_Y(p)(β) = 0`, and `rootR_prod` with `D(p) ≠ 0` gives the product form `OrbitRoot`; `graphPt_of_orbitRoot`.
-/

open Polynomial Circle Matrix

noncomputable section

namespace S3.M17

open S3.O15 S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- **the uniform presentation of the orbit polynomials of constant combinations** -/
theorem exists_param_orbit {T : Trio m₁ m₂ m₃} (ED : EigenData T) (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n)
    {ι : Type} [Fintype ι] (Yb : ι → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hYb : ∀ i, PolyKernelField T (Yb i)) :
    ∃ D : MvPolynomial (ZX m₁ m₂ m₃) ℂ, D ≠ 0 ∧ ∀ c : ι → ℂ,
      ∃ (Q : Polynomial K) (N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ)),
        Q.map (algebraMap K Kb) = ∏ u ∈ orbitFinset ED sℓ, (X - C (ED.lam u
          (toBar fun a => algebraMap _ K (∑ i, MvPolynomial.C (c i) * Yb i a)))) ∧
        N.map (algebraMap _ K) = C (algebraMap _ K D) * Q := by
  classical
  obtain ⟨J, hJ, hdet⟩ := exists_J T
  set Δ := orbitFinset ED sℓ
  set A : Fin ED.n → ι → Kb := fun u i => ED.lam u (toBar fun a => algebraMap _ K (Yb i a))
  set P : Polynomial (MvPolynomial ι Kb) :=
    ∏ u ∈ Δ, (X - C (∑ i, MvPolynomial.X i * MvPolynomial.C (A u i)))
  -- Galois invariance
  have hfix : ∀ σ : Kb ≃ₐ[K] Kb, P.map (MvPolynomial.map (σ : Kb →+* Kb)) = P := by
    intro σ
    choose f _ hf using fun s => perm_global ED hd J hJ hdet σ s
    have hmem : ∀ u ∈ Δ, f u ∈ Δ := by
      intro u hu
      have hu' : u ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hu
      have : f u ∈ (↑(orbitFinset ED sℓ) : Set (Fin ED.n)) := by
        rw [coe_orbitFinset]; exact orbit_trans hu' ⟨σ, hf u⟩
      exact this
    have hinj : ∀ u ∈ Δ, ∀ u' ∈ Δ, f u = f u' → u = u' :=
      fun u _ u' _ e => eq_of_lam_eq ED fun g hg => σ.injective (by rw [← hf u g hg, ← hf u' g hg, e])
    have himg : Δ.image f = Δ :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmem)
        (by rw [Finset.card_image_of_injOn hinj])
    rw [Polynomial.map_prod]
    calc ∏ u ∈ Δ, (X - C (∑ i, MvPolynomial.X i * MvPolynomial.C (A u i))).map
            (MvPolynomial.map (σ : Kb →+* Kb))
        = ∏ u ∈ Δ, (X - C (∑ i, MvPolynomial.X i * MvPolynomial.C (A (f u) i))) :=
          Finset.prod_congr rfl fun u _ => by
            rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_sum]
            congr 2
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
            congr 2
            exact (hf u _ (hYb i)).symm
      _ = ∏ u ∈ Δ.image f, (X - C (∑ i, MvPolynomial.X i * MvPolynomial.C (A u i))) :=
          (Finset.prod_image (f := fun u => (X - C (∑ i, MvPolynomial.X i * MvPolynomial.C (A u i)) :
            Polynomial (MvPolynomial ι Kb))) hinj).symm
      _ = P := by rw [himg]
  -- the coefficients lie in `𝕂`
  have hcoef : ∀ n m, ∃ κ : K, algebraMap K Kb κ = (P.coeff n).coeff m := by
    intro n m
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => ?_
    have := congrArg (fun Q : Polynomial (MvPolynomial ι Kb) => (Q.coeff n).coeff m) (hfix σ)
    simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using this
  choose κ hκ using hcoef
  -- one denominator
  set s : Finset (ℕ × (ι →₀ ℕ)) :=
    (Finset.range (P.natDegree + 1)).biUnion fun n => (P.coeff n).support.image fun m => (n, m)
  obtain ⟨⟨D, hDm⟩, hDint⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) s (fun nm => κ nm.1 nm.2)
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hDm
  set ν : ℕ × (ι →₀ ℕ) → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun nm =>
    if h : nm ∈ s then (hDint nm h).choose else 0
  have hν : ∀ nm ∈ s, algebraMap _ K (ν nm) = algebraMap _ K D * κ nm.1 nm.2 := fun nm h => by
    simp only [ν, dif_pos h]
    rw [(hDint nm h).choose_spec, Algebra.smul_def]
  have hmem : ∀ n m, n < P.natDegree + 1 → m ∈ (P.coeff n).support → (n, m) ∈ s := fun n m hn hm =>
    Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 hn, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩
  refine ⟨D, hD0, fun c => ?_⟩
  -- the specialization `c ↦ c`
  set cm : (ι →₀ ℕ) → ℂ := fun m => ∏ i, c i ^ m i
  set Q : Polynomial K := ∑ n ∈ Finset.range (P.natDegree + 1),
    monomial n (∑ m ∈ (P.coeff n).support, κ n m * algebraMap ℂ K (cm m))
  set N : Polynomial (MvPolynomial (ZX m₁ m₂ m₃) ℂ) := ∑ n ∈ Finset.range (P.natDegree + 1),
    monomial n (∑ m ∈ (P.coeff n).support, ν (n, m) * MvPolynomial.C (cm m))
  set ψ : MvPolynomial ι Kb →+* Kb := MvPolynomial.eval (fun i => algebraMap ℂ Kb (c i))
  have hψ : ∀ q : MvPolynomial ι Kb, ψ q = ∑ m ∈ q.support, q.coeff m * algebraMap ℂ Kb (cm m) := by
    intro q
    rw [MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [cm, map_prod, map_pow]
    congr 1
    exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      simp only [Finsupp.mem_support_iff, not_not] at hi; simp [hi]
  have hQn : ∀ n, Q.coeff n = if n < P.natDegree + 1 then
      ∑ m ∈ (P.coeff n).support, κ n m * algebraMap ℂ K (cm m) else 0 := by
    intro n
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_range]
  have hNn : ∀ n, N.coeff n = if n < P.natDegree + 1 then
      ∑ m ∈ (P.coeff n).support, ν (n, m) * MvPolynomial.C (cm m) else 0 := by
    intro n
    simp only [N, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_range]
  have hQmap : Q.map (algebraMap K Kb) = P.map ψ := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hQn]
    split_ifs with hn
    · rw [hψ, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, hκ, ← IsScalarTower.algebraMap_apply]
    · have : P.natDegree < n := by omega
      rw [coeff_eq_zero_of_natDegree_lt this, map_zero, map_zero]
  have hPmap : P.map ψ = ∏ u ∈ Δ, (X - C (ED.lam u
      (toBar fun a => algebraMap _ K (∑ i, MvPolynomial.C (c i) * Yb i a)))) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    have hv : (fun a => algebraMap _ K (∑ i, MvPolynomial.C (c i) * Yb i a)) =
        ∑ i, algebraMap ℂ K (c i) • fun a => algebraMap _ K (Yb i a) := by
      funext a
      simp only [map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K, MvPolynomial.algebraMap_eq]
    rw [hv, ← lamK_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, lamK_apply, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, mul_comm]
  refine ⟨Q, N, by rw [hQmap, hPmap], ?_⟩
  ext n
  rw [Polynomial.coeff_map, coeff_C_mul, hNn, hQn]
  split_ifs with hn
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, hν _ (hmem n m hn hm), IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K,
      MvPolynomial.algebraMap_eq]
    ring
  · rw [map_zero, mul_zero]

set_option maxHeartbeats 2000000 in
/-- **block A: the product form `OrbitRoot` from `RootAll`** -/
theorem orbitRoot_of_rootAll {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hR : RootAll MM S3 ED sℓ) : OrbitRoot MM S3 ED sℓ := by
  classical
  intro G hG hsep
  -- basis kernel fields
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
  obtain ⟨Dg, hDg, hgood⟩ := generic_goodPt MM.T
  refine ⟨D * dd * Dg, by simp [hD0, hdd0, hDg], fun t v w hPt hw hnu hker hc Lam hLam h₀ hh₀ β => ?_⟩
  set p := ptOf MM.T t (G.y t v + w)
  simp only [map_mul] at hc
  have hDgp : MvPolynomial.eval p Dg ≠ 0 := right_ne_zero_of_mul hc
  have hddp : MvPolynomial.eval p dd ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hDp : MvPolynomial.eval p D ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  obtain ⟨-, hbreg, hspan⟩ := hgood p hDgp
  -- `Z_t(h₀ + βw)` is in the kernel at `p`
  set g := Zt MM.T t (h₀ + β • w)
  have hLt : (MM.T.Lt t (G.y t v + w)).mulVec (h₀ + β • w) = 0 := (hker _).2 ⟨h₀, hh₀, β, rfl⟩
  have hgker : g ∈ LinearMap.ker (omegaAt MM.T p).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact full_ker_of_Lt MM.T t _ _ hLt
  obtain ⟨c, hcg⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hspan hgker)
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
  have hYp : ∀ a, MvPolynomial.eval p (Y a) = g a := by
    intro a
    rw [← hcg]
    simp only [Y, Yb, c₀, map_sum, map_mul, MvPolynomial.eval_C, hnval, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, vval]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  obtain ⟨Q, N, hQ, hN⟩ := hpres c₀
  have hroot := hR G hG hsep t v w hPt hw hnu h₀ hh₀ β
  have hprod := rootR_prod hroot Y hYH hYp Q D N hQ hN Lam hLam
  have h0 : ∏ u ∈ orbitFinset ED sℓ, (β - ∑ a, Lam u a * g a) = 0 :=
    (mul_eq_zero.1 hprod).resolve_left hDp
  obtain ⟨u, hu, hu0⟩ := Finset.prod_eq_zero_iff.1 h0
  exact Finset.prod_eq_zero hu (by rw [← neg_eq_zero, neg_sub]; exact hu0)

/-- **`GraphPt` from `RootAll`** (block A) -/
theorem graphPt_of_rootAll {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hR : RootAll MM S3 ED sℓ) : GraphPt MM S3 ED sℓ :=
  graphPt_of_orbitRoot (orbitRoot_of_rootAll hd hR)

/-- **D3 from `RootAll`**: clause (i) of `GraphPointwise` -/
theorem ptEigenRoot_of_rootAll {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hR : RootAll MM S3 ED sℓ)
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart MM.T S3.Rsp G) (hsepG : ChartSep G)
    {U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ))} {w Lv : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    (hU : ChartPts MM.T G U w Lv) : PtEigenRoot MM.T ED sℓ U w Lv :=
  ptEigenRoot_of_graphPt' hd (graphPt_of_rootAll hd hR) hG hsepG hU

/-- **D2 from `RootAll`**: `S3.ActiveGraphVanish` (verbatim copy) for the orbit of the graph eigenform -/
theorem activeGraphVanish_of_rootAll {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hR : RootAll MM S3 ED sℓ) (hC : ActiveChartInput S3) :
    ActiveGraphVanishQ MM S3 ED (orbitFinset ED sℓ) :=
  activeGraphVanish_of hd (graphPt_of_rootAll hd hR) hC

end S3.M17
