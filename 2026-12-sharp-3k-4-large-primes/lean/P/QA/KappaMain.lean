import P.QA.KappaRep
import P.QA.ListsTwin

/-!
# QA/KappaMain — `lem:w3-kappa` (input 3 of `QA.QuarterPInput`)

**`quarter_kappa`**: if `b_E < b_D` and the list pattern is good for both tests, then
`(m₁ + m₂ + m₃ − 1) ν ≤ q = (2r + b_D) ν`. Proof (w3-second.tex l.315–347): the left kernel `LK` of the constant `C`
(`QA.covariant_const`) at a point `(x, y)` off countably many hypersurfaces has dimension `Mν − q`
(`QA.lk_of_rep`, `QA.rep_C`); its slices lie in the left radicals of `ι_x (τ_{z_n} ∘ N_{nm})`, hence
(`z_n → 1`, `QA.tendsto_Fp`, and density in `G`) in those of `ι_x (J ∘ C₁ ∘ g)` for all `g ∈ G`, whose intersection
is `ℂ x` (`QA.kernel_J_G`); so `Mν − q ≤ ν`.
-/

open Matrix Circle CirclePlan.Poly Fuchs Filter Topology PowerSeries Module

open scoped Kronecker

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ}

theorem star_sv' {m : ℕ} (x y : Fin m → ℝ) : star (sv x y) = sv x y := by
  funext i; simp [sv, Complex.conj_ofReal]

theorem c1_data {m : ℕ} (X : ArcList m) (hm : 0 < m) (F : MonoFrame X.b X.e) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ ξ, ∑ i, (F.C1 *ᵥ ξ) i = c * (star (sv X.b X.e) ⬝ᵥ ξ) := by
  have hs : sv X.b X.e ≠ 0 := by
    intro h0; have := star_sv_dot X hm; rw [h0] at this; simp at this
  obtain ⟨c, hc, hc'⟩ := sum_prop F.C1 hs F.C1_cov F.inv_C1
  exact ⟨c, hc, fun ξ => by rw [star_sv', hc']⟩

/-- the limit step: from `τ_{z_n} ∘ N` to `J ∘ C₁ ∘ g` -/
theorem limit_step {T : Trio m₁ m₂ m₃} (hA : T.A.mass = 1 / 4) (hB : T.B.mass = 1 / 4) (hC : T.C.mass = 1 / 4)
    (FA : MonoFrame T.A.b T.A.e) (FB : MonoFrame T.B.b T.B.e) (FC : MonoFrame T.C.b T.C.e)
    {Fh : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ⟦X⟧}
    (hF : ∀ a b d, Asym (fun s => fS T (fun t => blk3 (FA.W1 t) (FB.W1 t) (FC.W1 t)) s a b d) (Fh a b d))
    (hJ : ∀ a b d, constantCoeff (Fh a b d) = Jform a b d)
    (z : ℕ → ℂ) (hz : ∀ n, 0 < (z n).im) (hz1 : ∀ n, ‖z n - 1‖ < 1 / ((n : ℝ) + 1))
    (g : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (x h : Idx m₁ m₂ m₃ → ℂ)
    (H : ∀ n, h ᵥ* contract (transform (T.tauZ (z n)) (blk3 (FA.Ψp (z n)) (FB.Ψp (z n)) (FC.Ψp (z n)) * g)) x = 0) :
    h ᵥ* contract (transform Jform (blk3 FA.C1 FB.C1 FC.C1 * g)) x = 0 := by
  set Φ : (Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) :=
    fun τ => h ᵥ* contract (transform τ g) x
  have hΦs : ∀ (c : ℂ) τ, Φ (c • τ) = c • Φ τ := by
    intro c τ
    simp only [Φ, transform_smul']
    funext v
    simp only [vecMul, dotProduct, contract, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => by ring
  have hΦa : ∀ τ σ, Φ (τ + σ) = Φ τ + Φ σ := by
    intro τ σ
    simp only [Φ, transform_add_tensor]
    funext v
    simp only [vecMul, dotProduct, contract, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  let L : (Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
    { toFun := Φ, map_add' := hΦa, map_smul' := hΦs }
  have hΦc : Continuous Φ := L.continuous_of_finiteDimensional
  have hzero : ∀ n, Φ (Complex.exp (bL (z n - 1) / 4) • Fp FA FB FC (z n)) = 0 := by
    intro n
    have hn1 : z n - 1 ≠ 0 := fun h0 => by
      have : z n = 1 := sub_eq_zero.mp h0
      have := hz n; rw [‹z n = 1›] at this; simp at this
    have e : transform (T.tauZ (z n)) (blk3 (FA.Ψp (z n)) (FB.Ψp (z n)) (FC.Ψp (z n)) * g) =
        transform ((z n - 1) • Fp FA FB FC (z n)) g := by
      rw [← transform_transform, Fp, sig]
      simp only [transform_smul', smul_smul, mul_inv_cancel₀ hn1, one_smul]
    have h1 := H n
    rw [e] at h1
    change Φ ((z n - 1) • Fp FA FB FC (z n)) = 0 at h1
    rw [hΦs] at h1
    rw [hΦs, (smul_eq_zero.mp h1).resolve_left hn1, smul_zero]
  have htz : Tendsto z atTop (𝓝[{w : ℂ | 0 < w.im}] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hz⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hz1 n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (hΦc.tendsto _).comp ((tendsto_Fp hA hB hC FA FB FC hF hJ).comp htz)
  have h0 : Φ (transform Jform (blk3 FA.C1 FB.C1 FC.C1)) = 0 :=
    tendsto_nhds_unique hlim (by
      have : (Φ ∘ (fun w => Complex.exp (bL (w - 1) / 4) • Fp FA FB FC w) ∘ z) = fun _ => 0 :=
        funext hzero
      rw [this]; exact tendsto_const_nhds)
  rw [← transform_transform]
  exact h0

/-- the condition passes to all of `G` from a dense sequence -/
theorem density_step {T : Trio m₁ m₂ m₃} (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (x h : Idx m₁ m₂ m₃ → ℂ)
    (u : ℕ → closureUV (gU T) (gV T)) (hu : DenseRange u)
    (H : ∀ m, h ᵥ* contract (transform Jform (M * (u m : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ))) x = 0) :
    ∀ g ∈ closureUV (gU T) (gV T), h ᵥ* contract (transform Jform (M * g)) x = 0 := by
  set Ψ : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ → (Idx m₁ m₂ m₃ → ℂ) :=
    fun g => h ᵥ* contract (transform Jform (M * g)) x
  have e : Ψ = fun g => fun c => ∑ a, h a * ∑ u, x u * ∑ u', ∑ v', ∑ w', (Jform u' v' w' : ℂ) *
      (∑ l, M u' l * g l u) * (∑ l, M v' l * g l a) * (∑ l, M w' l * g l c) := by
    funext g c
    simp only [Ψ, vecMul, dotProduct, contract, transform, Matrix.mul_apply]
  have hΨ : Continuous Ψ := by
    rw [e]; fun_prop
  have hS : IsClosed {g : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ | Ψ g = 0} := isClosed_eq hΨ continuous_const
  have hrange : Set.range (fun m => (u m : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)) ⊆
      {g | Ψ g = 0} := by
    rintro _ ⟨m, rfl⟩; exact H m
  intro g hg
  have h1 : (⟨g, hg⟩ : closureUV (gU T) (gV T)) ∈ closure (Set.range u) := hu.closure_range ▸ Set.mem_univ _
  have h2 : g ∈ closure (Subtype.val '' Set.range u) :=
    image_closure_subset_closure_image continuous_subtype_val ⟨_, h1, rfl⟩
  rw [← Set.range_comp] at h2
  exact closure_minimal hrange hS h2

/-- the dimension count -/
theorem dim_count {n₀ q : ℕ} (B : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Idx m₁ m₂ m₃ × Ax n₀) ℂ) (hB : B.rank = q)
    (x : Idx m₁ m₂ m₃ → ℂ) (hker : ∀ Y, Bᵀ *ᵥ Y = 0 → ∀ e, ∃ c : ℂ, (fun a => Y (a, e)) = c • x) :
    Fintype.card (Idx m₁ m₂ m₃ × Ax n₀) - q ≤ Fintype.card (Ax n₀) := by
  classical
  set K := LinearMap.ker Bᵀ.mulVecLin
  have hK : finrank ℂ K = Fintype.card (Idx m₁ m₂ m₃ × Ax n₀) - q := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    rw [finrank_range_mulVecLin, rank_transpose, hB, Module.finrank_pi] at h1
    change q + finrank ℂ K = _ at h1
    omega
  let Φ : (Ax n₀ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ × Ax n₀ → ℂ) :=
    { toFun := fun w ae => w ae.2 * x ae.1
      map_add' := fun w w' => by funext ae; simp [add_mul]
      map_smul' := fun c w => by funext ae; simp [mul_assoc] }
  have hle : K ≤ LinearMap.range Φ := by
    intro Y hY
    have hY' : Bᵀ *ᵥ Y = 0 := hY
    choose c hc using hker Y hY'
    refine ⟨c, funext fun ae => ?_⟩
    have := congrFun (hc ae.2) ae.1
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [this]
  have h2 := Submodule.finrank_mono hle
  have h3 := LinearMap.finrank_range_le Φ
  rw [Module.finrank_pi] at h3
  omega

set_option maxHeartbeats 2000000 in
/-- **`lem:w3-kappa`** (input 3 of `QA.QuarterPInput`) -/
theorem quarter_kappa (QM : QuarterModel m₁ m₂ m₃) (hr2 : twoR QM.T = twoK QM.T + 2)
    (hbE : bEs QM.T < bDs QM.T) {n₀ : ℕ} {il : Fin n₀ → Fin 3} (hgD : GoodD QM.T il) (hgE : GoodE QM.T il) :
    (m₁ + m₂ + m₃ - 1) * 2 ^ n₀ ≤ twoR QM.T * 2 ^ n₀ + bDs QM.T * 2 ^ n₀ := by
  classical
  obtain ⟨c₁, c₂, c₃⟩ := QM.counts
  have hA := QM.massA
  have hB := QM.massB
  have hC := QM.massC
  obtain ⟨FA⟩ := exists_monoFrame (interlacing_of QM.T.A) (by omega)
  obtain ⟨FB⟩ := exists_monoFrame (interlacing_of QM.T.B) (by omega)
  obtain ⟨FC⟩ := exists_monoFrame (interlacing_of QM.T.C) (by omega)
  set T := QM.T with hT
  set q := twoR T * 2 ^ n₀ + bDs T * 2 ^ n₀ with hq
  set b := 2 * (bDs T * 2 ^ n₀) with hb
  have hbdd := quarter_bddOne QM hr2 hbE hgE FA FB FC
  obtain ⟨C, hCc, hG⟩ := covariant_const (isCovB_Pcov (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (il := il) (q := q) (b := b))
    QM.liftAvoid FA FB FC hbdd
  -- `C` does not vanish identically
  obtain ⟨z₀, hz₀, k₀, hk₀⟩ := quarter_nonvanishing (T := T) hgD
  set Ψ₀ := blk3 (FA.Ψp z₀) (FB.Ψp z₀) (FC.Ψp z₀)
  have hΨ₀ : IsUnit Ψ₀.det := by
    rw [det_blk3]; exact (FA.inv_p z₀ hz₀).mul ((FB.inv_p z₀ hz₀).mul (FC.inv_p z₀ hz₀))
  set k₁ := actK Ψ₀⁻¹ k₀
  have hC₁ : C k₁ ≠ 0 := by
    rw [← hCc z₀ hz₀, Fp, isCovB_Pcov, ← actK_mul, mul_nonsing_inv _ hΨ₀, actK_one]; exact hk₀
  set U₁ : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Fin q) ℂ := fun a c => k₁ (Sum.inr (Sum.inr (0, c, a.2))) a.1
  set W₁ : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Fin q) ℂ := fun a c => k₁ (Sum.inr (Sum.inr (1, c, a.2))) a.1
  have hk₁ := kOf_decomp k₁
  -- the polynomial of `C`
  set cpoly := CP (Pcov m₁ m₂ m₃ il q b) (Fp FA FB FC z₀) (σ := Idx m₁ m₂ m₃ ⊕ (Fin n₀ × Fin 2) × Idx m₁ m₂ m₃)
    Sum.inl (fun t u => Sum.inr (t, u)) U₁ W₁
  have hcev : ∀ a, MvPolynomial.eval a cpoly =
      C (kOf (a ∘ Sum.inl) (fun t u => a (Sum.inr (t, u))) U₁ W₁) := fun a => by rw [eval_CP, hCc z₀ hz₀]
  have hc0 : cpoly ≠ 0 := by
    intro h0
    have := hcev (Sum.elim (k₁ (Sum.inl ())) (fun tu => k₁ (Sum.inr (Sum.inl tu.1)) tu.2))
    rw [h0, map_zero] at this
    apply hC₁
    rw [hk₁]
    exact this.symm
  -- `C₁` data and the kernels of `J ∘ C₁ ∘ g`
  obtain ⟨cA, hcA, hsA⟩ := c1_data T.A (by omega) FA
  obtain ⟨cB, hcB, hsB⟩ := c1_data T.B (by omega) FB
  obtain ⟨cC, hcC, hsC⟩ := c1_data T.C (by omega) FC
  have hC1 : IsUnit (blk3 FA.C1 FB.C1 FC.C1).det := by
    rw [det_blk3]; exact FA.inv_C1.mul (FB.inv_C1.mul FC.inv_C1)
  obtain ⟨F, hF0, hFker⟩ := kernel_J_G (listsOK_of QM) hcA hcB hcC hsA hsB hsC hC1
  -- good `z` near `1` and a dense sequence in `G`
  have hgz : ∀ n : ℕ, ∃ z : ℂ, 0 < z.im ∧ ‖z - 1‖ < 1 / ((n : ℝ) + 1) ∧
      ∃ x : Idx m₁ m₂ m₃ → ℂ, (contract (T.tauZ z) x).rank = twoR T := fun n =>
    good_z_near_one T (by positivity)
  choose zs hzs hzs1 xs hxs using hgz
  haveI : Nonempty (closureUV (gU T) (gV T)) := ⟨⟨1, one_mem_closureUV _ _⟩⟩
  haveI : SecondCountableTopology (Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → ℂ))
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (closureUV (gU T) (gV T))
  set N : ℕ → ℕ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun n m =>
    blk3 (FA.Ψp (zs n)) (FB.Ψp (zs n)) (FC.Ψp (zs n)) * (u m : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ)
  have hN : ∀ n m, IsUnit (N n m).det := fun n m => by
    simp only [N]
    rw [det_mul, det_blk3]
    exact ((FA.inv_p _ (hzs n)).mul ((FB.inv_p _ (hzs n)).mul (FC.inv_p _ (hzs n)))).mul
      (isUnit_det_of_memG (u m).2)
  -- the minors giving maximal rank
  have hmin : ∀ n m, ∃ f : MvPolynomial (Idx m₁ m₂ m₃ ⊕ (Fin n₀ × Fin 2) × Idx m₁ m₂ m₃) ℂ, f ≠ 0 ∧
      ∀ a, MvPolynomial.eval a f ≠ 0 → (contract (T.tauZ (zs n)) (N n m *ᵥ (a ∘ Sum.inl))).rank = twoR T := by
    intro n m
    obtain ⟨r, c, hrc⟩ := Fuchs.exists_det_submatrix_ne_zero (contract (T.tauZ (zs n)) (xs n)) _ (hxs n).ge
    refine ⟨((contrPoly (T.tauZ (zs n)) (N n m) Sum.inl).submatrix r c).det, ?_, fun a ha => ?_⟩
    · intro h0
      have := congrArg (MvPolynomial.eval (Sum.elim ((N n m)⁻¹ *ᵥ xs n) (fun _ => (0 : ℂ)))) h0
      rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, eval_contrPoly] at this
      apply hrc
      have e : (N n m) *ᵥ ((Sum.elim ((N n m)⁻¹ *ᵥ xs n) (fun _ : (Fin n₀ × Fin 2) × Idx m₁ m₂ m₃ => (0 : ℂ))) ∘
          Sum.inl) = xs n := by
        show N n m *ᵥ ((N n m)⁻¹ *ᵥ xs n) = xs n
        rw [mulVec_mulVec, mul_nonsing_inv _ (hN n m), one_mulVec]
      rw [e] at this
      exact this
    · have hz0 : zs n ≠ 0 := fun h => by have := hzs n; rw [h] at this; simp at this
      refine le_antisymm (rank_contract_le_twoR T hz0 _) ?_
      refine Fuchs.le_rank_of_det_submatrix_ne_zero _ r c ?_
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, eval_contrPoly] at ha
      exact ha
  choose fmin hfmin0 hfmin using hmin
  -- a point off all these hypersurfaces
  set fam : ℕ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ (Fin n₀ × Fin 2) × Idx m₁ m₂ m₃) ℂ := fun k =>
    Nat.casesOn k cpoly fun k => Nat.casesOn k (MvPolynomial.rename Sum.inl F)
      fun k => fmin (Nat.unpair k).1 (Nat.unpair k).2
  have hfam : ∀ k, fam k ≠ 0 := by
    intro k
    rcases k with _ | _ | k
    · exact hc0
    · exact fun h0 => hF0 (MvPolynomial.rename_injective _ Sum.inl_injective (h0.trans (map_zero _).symm))
    · exact hfmin0 _ _
  obtain ⟨a, ha⟩ := exists_avoid fam hfam
  set x : Idx m₁ m₂ m₃ → ℂ := a ∘ Sum.inl
  set y : Fin n₀ × Fin 2 → Idx m₁ m₂ m₃ → ℂ := fun t u => a (Sum.inr (t, u))
  have hxC : C (kOf x y U₁ W₁) ≠ 0 := by rw [← hcev]; exact ha 0
  have hxF : MvPolynomial.eval x F ≠ 0 := by
    have := ha 1
    change MvPolynomial.eval a (MvPolynomial.rename Sum.inl F) ≠ 0 at this
    rwa [MvPolynomial.eval_rename] at this
  have hxN : ∀ n m, (contract (T.tauZ (zs n)) (N n m *ᵥ x)).rank = twoR T := fun n m =>
    hfmin n m a (by have := ha (Nat.pair n m + 2); simpa [fam, Nat.unpair_pair] using this)
  -- the representations at all `(z_n, g_m)`
  have hrep : ∀ n m, ∃ B' : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Idx m₁ m₂ m₃ × Ax n₀) ℂ, B'.rank = q ∧
      (∀ Y, (∀ (U W : Matrix (Idx m₁ m₂ m₃ × Ax n₀) (Fin q) ℂ) (j : Fin q), (fun i => U i j) = Y →
        C (kOf x y U W) = 0) ↔ B'ᵀ *ᵥ Y = 0) ∧
      ∀ Y, B'ᵀ *ᵥ Y = 0 → ∀ e, (fun a => Y (a, e)) ᵥ* contract (transform (T.tauZ (zs n)) (N n m)) x = 0 :=
    fun n m => lk_of_rep T il rfl C x y ⟨U₁, W₁, hxC⟩ (hzs n) (N n m) (hN n m)
      (fun U W => rep_C il FA FB FC C hCc hG (hzs n) (u m).2 _) (hxN n m)
  choose B' hB'r hB'iff hB'ker using hrep
  -- the asymptotic series at `z = 1`
  set W : ℂ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := fun t => blk3 (FA.W1 t) (FB.W1 t) (FC.W1 t)
  set r := Real.exp (min FA.c1 (min FB.c1 FC.c1))
  have hr : 0 < r := Real.exp_pos _
  have hsA : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 (Real.exp FA.c1) :=
    Metric.ball_subset_ball (Real.exp_le_exp.mpr (min_le_left _ _))
  have hsB : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 (Real.exp FB.c1) :=
    Metric.ball_subset_ball (Real.exp_le_exp.mpr ((min_le_right _ _).trans (min_le_left _ _)))
  have hsC : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 (Real.exp FC.c1) :=
    Metric.ball_subset_ball (Real.exp_le_exp.mpr ((min_le_right _ _).trans (min_le_right _ _)))
  have hW : ∀ a b, DifferentiableOn ℂ (fun t => W t a b) (Metric.ball 0 r) := by
    rintro (a | a | a) (b | b | b) <;>
      simp only [W, blk3, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact (FA.hol_W1 a b).mono hsA
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact (FB.hol_W1 a b).mono hsB
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact (FC.hol_W1 a b).mono hsC
  have hW0 : W 0 = 1 := by
    simp only [W, blk3, FA.W1_zero, FB.W1_zero, FC.W1_zero, fromBlocks_one]
  obtain ⟨Fh, S', hAs, hF3, -⟩ := exists_Fhat (massPos_of QM) W r hr hW hW0
  have hJ : ∀ a b d, constantCoeff (Fh a b d) = Jform a b d := by
    intro a b d
    have h1 := X_dvd_iff.mp ((dvd_pow_self (X : ℂ⟦X⟧) (by norm_num : 3 ≠ 0)).trans (hF3 a b d))
    rw [map_sub, map_add, map_mul, constantCoeff_X, zero_mul, add_zero, constantCoeff_C] at h1
    exact sub_eq_zero.mp h1
  -- every slice of the left kernel is a multiple of `x`
  have hker0 : ∀ Y, (B' 0 0)ᵀ *ᵥ Y = 0 → ∀ e, ∃ c : ℂ, (fun a => Y (a, e)) = c • x := by
    intro Y hY e
    have hLK := (hB'iff 0 0 Y).mpr hY
    have hall : ∀ n m, (fun a => Y (a, e)) ᵥ* contract (transform (T.tauZ (zs n)) (N n m)) x = 0 :=
      fun n m => hB'ker n m Y ((hB'iff n m Y).mp hLK) e
    have hG' := density_step (T := T) (blk3 FA.C1 FB.C1 FC.C1) x (fun a => Y (a, e)) u hu fun m =>
      limit_step hA hB hC FA FB FC hAs hJ zs hzs hzs1 _ x _ fun n => hall n m
    exact hFker x _ hxF hG'
  have hcount := dim_count (B' 0 0) (hB'r 0 0) x hker0
  have hcard : Fintype.card (Idx m₁ m₂ m₃ × Ax n₀) = (m₁ + m₂ + m₃) * 2 ^ n₀ := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun]; ring
  have hcardA : Fintype.card (Ax n₀) = 2 ^ n₀ := by simp [Fintype.card_fun]
  rw [hcard, hcardA] at hcount
  rw [Nat.sub_mul, one_mul]
  omega

end QA
