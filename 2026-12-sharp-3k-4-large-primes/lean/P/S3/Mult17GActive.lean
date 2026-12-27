import P.S3.Mult17GBranch
import P.Circle.QStatements

/-!
# S3/Mult17GActive — D2: `ActiveGraphVanish` (the source's `y ∈ H₀ = ker ℓ` at graph points) from B3.16 at points

the plan, part D2. The statement `S3.ActiveGraphVanish` lives in the other Lean tree
(`campaigns/dense-core/wall/lean/P/S3/Charts3Active.lean`); `yValsQ`, `BranchValYQ` and
`ActiveGraphVanishQ` below are its definitions copied verbatim (renamed only to avoid a clash when the trees are
merged).

Proof: at a chart point `p = (e^t, Z_t(y + w))` with the kernel `H₀ ⊕ ℂw` (`y ∈ H₀`) and `p` off a nonzero polynomial:
* `Z_t y` lies in the pointwise kernel, which off a polynomial is spanned by the values of a basis of `H`
  (`generic_goodPt`), so `Z_t y = Y(p)` for a polynomial kernel field `Y`;
* branch values `Lam` exist at `p` (`branchValExists`, D1); `GraphPt` gives `s₀` in the orbit with
  `Lam_{s₀}(Z_t(y + 0·w)) = 0`; `L_u = Σ_a Lam_{u,a} Y_a(p)` satisfies `BranchValYQ` (`branchValY_of_branchVal`);
* for the required `s` of the orbit, a Galois twist (`branchValY_twist`, at the level of the values on `Y`) moves the
  zero from `s₀` to `s`.
The chart part (a chart with separation and, near some graph point, an admissible `w` with `p` off any given nonzero
polynomial) is the named input `ActiveChartInput`.
-/

open Polynomial Circle Matrix

noncomputable section

namespace S3.M17

open S3.O15 S3.G16 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃

/-- (verbatim copy of `S3.yVals`, lean-qg) the generic point and the values `λ_s(Y)` of the eigenforms on a
polynomial kernel field `Y`, in `K̄` -/
def yValsQ {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    ZX m₁ m₂ m₃ ⊕ Fin ED.n → Kbar m₁ m₂ m₃ :=
  Sum.elim (fun o => algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃) (genPt o))
    (fun s => ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)))

/-- (verbatim copy of `S3.BranchValY`, lean-qg) -/
def BranchValYQ {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (p : ZX m₁ m₂ m₃ → ℂ) (L : Fin ED.n → ℂ) : Prop :=
  ∀ P : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin ED.n) ℂ, MvPolynomial.aeval (yValsQ ED Y) P = 0 →
    MvPolynomial.eval (Sum.elim p L) P = 0

/-- the body of `S3.ActiveGraphVanish` (lean-qg, Charts3Active.lean:54) and of `S3.QActiveGraphVanish` (lean-qg,
QGAdapters.lean:35), over the trio `T` (both are this with `T = MM.T`, resp. `T = QM.T`) -/
def ActiveGraphVanishT {T : Trio m₁ m₂ m₃} (S3 : S3Data T) (ED : EigenData T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (t₀ : ℂ) (v₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧
    v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧
    ∀ t v, ‖t - t₀‖ < r → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < r →
      0 < ‖t‖ ∧ ‖t‖ < S3.G.ε ∧ ‖v - S3.G.v₀‖ < S3.G.ρ ∧
      ∀ s ∈ Δ, ∃ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField T Y ∧
        ∃ (p : ZX m₁ m₂ m₃ → ℂ) (L : Fin ED.n → ℂ), p none = Complex.exp t ∧
          (∀ a, MvPolynomial.eval p (Y a) = Complex.exp (t * (T.startOf a : ℂ)) * S3.G.y t v a) ∧
          BranchValYQ ED Y p L ∧ L s = 0

/-- (verbatim copy of `S3.ActiveGraphVanish`, lean-qg, Charts3Active.lean:54) -/
def ActiveGraphVanishQ (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (t₀ : ℂ) (v₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧
    v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧
    ∀ t v, ‖t - t₀‖ < r → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < r →
      0 < ‖t‖ ∧ ‖t‖ < S3.G.ε ∧ ‖v - S3.G.v₀‖ < S3.G.ρ ∧
      ∀ s ∈ Δ, ∃ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField MM.T Y ∧
        ∃ (p : ZX m₁ m₂ m₃ → ℂ) (L : Fin ED.n → ℂ), p none = Complex.exp t ∧
          (∀ a, MvPolynomial.eval p (Y a) = Complex.exp (t * (MM.T.startOf a : ℂ)) * S3.G.y t v a) ∧
          BranchValYQ ED Y p L ∧ L s = 0

/-- (verbatim copy of `S3.QActiveGraphVanish`, lean-qg, QGAdapters.lean:35) -/
def QActiveGraphVanishQ (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) : Prop :=
  ∃ (t₀ : ℂ) (v₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧
    v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧
    ∀ t v, ‖t - t₀‖ < r → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < r →
      0 < ‖t‖ ∧ ‖t‖ < S3.G.ε ∧ ‖v - S3.G.v₀‖ < S3.G.ρ ∧
      ∀ s ∈ Δ, ∃ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, PolyKernelField QM.T Y ∧
        ∃ (p : ZX m₁ m₂ m₃ → ℂ) (L : Fin ED.n → ℂ), p none = Complex.exp t ∧
          (∀ a, MvPolynomial.eval p (Y a) = Complex.exp (t * (QM.T.startOf a : ℂ)) * S3.G.y t v a) ∧
          BranchValYQ ED Y p L ∧ L s = 0

/-- `S3.GPt.GraphPt` over a trio (`GraphPt MM S3 ED sℓ` is this with `T = MM.T`, `graphPt_iff_T`) -/
def GraphPtT {T : Trio m₁ m₂ m₃} (S3 : S3Data T) (ED : EigenData T) (sℓ : Fin ED.n) : Prop :=
  ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart T S3.Rsp G → G16.ChartSep G →
  ∃ cZ : MvPolynomial (ZX m₁ m₂ m₃) ℂ, cZ ≠ 0 ∧
    ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker T t v → (∀ i, G.nu t v w i ≠ 0) →
      (∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w) →
      MvPolynomial.eval (ptOf T t (G.y t v + w)) cZ ≠ 0 →
      ∀ Lam, G16.BranchVal ED (ptOf T t (G.y t v + w)) Lam →
        ∃ s₀ ∈ O15.orbitSet ED sℓ, ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ,
          ∑ a, Lam s₀ a * G16.Zt T t (h₀ + β • w) a = β

theorem graphPt_iff_T {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T} {sℓ : Fin ED.n} :
    GraphPt MM S3 ED sℓ ↔ GraphPtT S3 ED sℓ := Iff.rfl

/-- **named chart input **: a focal chart `G'` with separation such that, for every nonzero
polynomial `bad`, near some graph parameter `(t₀, v₀)` of the section 3 chart, `G'` has the same graph, `y ∈ H₀`,
and an admissible `w` (`w ∈ K`, all `ν_i(w) ≠ 0`, kernel `H₀ ⊕ ℂw` at `y + w`) with `bad(e^t, Z_t(y + w)) ≠ 0` -/
def ActiveChartInput {T : Trio m₁ m₂ m₃} (S3 : S3Data T) : Prop :=
  ∃ G' : FocalChart m₁ m₂ m₃, IsFocalChart T S3.Rsp G' ∧ ChartSep G' ∧
    ∀ bad : MvPolynomial (ZX m₁ m₂ m₃) ℂ, bad ≠ 0 → ∃ (t₀ : ℂ) (v₀ : Idx m₁ m₂ m₃ → ℂ) (r : ℝ), 0 < r ∧
      v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) ∧
      ∀ t v, ‖t - t₀‖ < r → v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < r →
        (0 < ‖t‖ ∧ ‖t‖ < S3.G.ε ∧ ‖v - S3.G.v₀‖ < S3.G.ρ) ∧ G'.Pt t v ∧ G'.y t v = S3.G.y t v ∧
        G'.y t v ∈ G'.H0 T t v ∧
        ∃ wc : Idx m₁ m₂ m₃ → ℂ, wc ∈ G'.Kker T t v ∧ (∀ i, G'.nu t v wc i ≠ 0) ∧
          (∀ h, (T.Lt t (G'.y t v + wc)).mulVec h = 0 ↔ ∃ h₀ ∈ G'.H0 T t v, ∃ c : ℂ, h = h₀ + c • wc) ∧
          MvPolynomial.eval (ptOf T t (G'.y t v + wc)) bad ≠ 0

theorem eval_aeval_q {σ' τ : Type*} (p : τ → ℂ) (g : σ' → MvPolynomial τ ℂ) (q : MvPolynomial σ' ℂ) :
    MvPolynomial.eval p (MvPolynomial.aeval g q) = MvPolynomial.eval (fun o => MvPolynomial.eval p (g o)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => simp only [map_mul, hq, MvPolynomial.aeval_X, MvPolynomial.eval_X]

theorem aeval_equiv {ι : Type*} (σ : Kb ≃ₐ[K] Kb) (f : ι → Kb) (P : MvPolynomial ι ℂ) :
    MvPolynomial.aeval (fun i => σ (f i)) P = σ (MvPolynomial.aeval f P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply ℂ K Kb, AlgEquiv.commutes]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X q i hq => rw [map_mul, map_mul, hq, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul]

/-- branch values give values on a polynomial vector -/
theorem branchValY_of_branchVal {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) {p : ZX m₁ m₂ m₃ → ℂ} {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ}
    (h : BranchVal ED p Lam) :
    BranchValYQ ED Y p (fun u => ∑ a, Lam u a * MvPolynomial.eval p (Y a)) := by
  intro P hP
  set sub : ZX m₁ m₂ m₃ ⊕ Fin ED.n → MvPolynomial (ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃)) ℂ :=
    Sum.elim (fun o => MvPolynomial.X (Sum.inl o))
      (fun u => ∑ a, MvPolynomial.X (Sum.inr (u, a)) * MvPolynomial.rename Sum.inl (Y a))
  have hf1 : (fun i => MvPolynomial.aeval (eigVals ED) (sub i)) = yValsQ ED Y := by
    funext i
    rcases i with o | u
    · simp [sub, yValsQ, eigVals]
    · simp only [sub, Sum.elim_inr, map_sum, map_mul, MvPolynomial.aeval_X, aeval_eigVals_inl, yValsQ]
      rw [lam_toBar_eq_sum]
      exact Finset.sum_congr rfl fun a _ => rfl
  have h1 : MvPolynomial.aeval (eigVals ED) (MvPolynomial.aeval sub P) = 0 := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf1]; exact hP
  have h2 := h _ h1
  rw [eval_aeval_q] at h2
  have hf2 : (fun o => MvPolynomial.eval (Sum.elim p fun sa => Lam sa.1 sa.2) (sub o)) =
      Sum.elim p (fun u => ∑ a, Lam u a * MvPolynomial.eval p (Y a)) := by
    funext i
    rcases i with o | u
    · simp [sub]
    · simp only [sub, Sum.elim_inr, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename]
      rfl
  rw [hf2] at h2
  exact h2

/-- **Galois twist** of values on a polynomial kernel field -/
theorem branchValY_twist {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) {p : ZX m₁ m₂ m₃ → ℂ} {L : Fin ED.n → ℂ}
    (σ : Kb ≃ₐ[K] Kb) (π : Fin ED.n → Fin ED.n)
    (hπ : ∀ u, ED.lam (π u) (toBar fun a => algebraMap _ K (Y a)) =
      σ (ED.lam u (toBar fun a => algebraMap _ K (Y a))))
    (h : BranchValYQ ED Y p L) : BranchValYQ ED Y p (L ∘ π) := by
  intro P hP
  have h1 : MvPolynomial.aeval (yValsQ ED Y) (MvPolynomial.rename (Sum.map id π) P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    have e : yValsQ ED Y ∘ Sum.map id π = fun i => σ (yValsQ ED Y i) := by
      funext i
      rcases i with o | u
      · show algebraMap K Kb (genPt o) = σ (algebraMap K Kb (genPt o))
        rw [AlgEquiv.commutes]
      · exact hπ u
    rw [e, aeval_equiv, hP, map_zero]
  have h2 := h _ h1
  rw [MvPolynomial.eval_rename] at h2
  convert h2 using 2
  congr 1
  funext i
  rcases i with o | u <;> rfl

/-- `L_t`-kernel vectors give full-coordinate kernel vectors -/
theorem full_ker_of_Lt (T : Trio m₁ m₂ m₃) (t : ℂ) (X h : Idx m₁ m₂ m₃ → ℂ) (hh : (T.Lt t X).mulVec h = 0) :
    (Circle.contract (T.tauZ (Complex.exp t)) (fun a => _root_.S3.shift T t a * X a)).mulVec
      (fun a => _root_.S3.shift T t a * h a) = 0 := by
  rw [_root_.S3.Lt_eq_conj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hh
  have hD : (Matrix.diagonal (_root_.S3.shift T t)).mulVec h = fun a => _root_.S3.shift T t a * h a := by
    funext a; rw [Matrix.mulVec_diagonal]
  rw [hD] at hh
  funext a
  have := congrFun hh a
  rw [Matrix.mulVec_diagonal, Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)

set_option maxHeartbeats 2000000 in
/-- **D2 over a trio**: `ActiveGraphVanish` for the orbit of the graph eigenform, from `GraphPt` and the chart input -/
theorem activeGraphVanishT_of {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {ED : EigenData T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hGP : GraphPtT S3 ED sℓ) (hC : ActiveChartInput S3) :
    ActiveGraphVanishT S3 ED (orbitFinset ED sℓ) := by
  classical
  obtain ⟨G', hG', hsep', hbad⟩ := hC
  obtain ⟨cZ, hcZ, hpt⟩ := hGP G' hG' hsep'
  obtain ⟨Dbv, hDbv, hbv⟩ := branchValExists ED
  obtain ⟨Dg, hDg, hgood⟩ := generic_goodPt T
  obtain ⟨⟨dd, hddm⟩, hddint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ))
    Finset.univ (fun ia : Fin (Module.finrank K (Hgen T)) × Idx m₁ m₂ m₃ => bvec T ia.1 ia.2)
  have hdd0 : dd ≠ 0 := nonZeroDivisors.ne_zero hddm
  choose n hn using fun ia => hddint ia (Finset.mem_univ ia)
  obtain ⟨J, hJ, hdet⟩ := exists_J T
  obtain ⟨t₀, v₀, r, hr, hv₀, hball⟩ := hbad (cZ * Dbv * Dg * dd) (by simp [hcZ, hDbv, hDg, hdd0])
  refine ⟨t₀, v₀, r, hr, hv₀, fun t v ht hv hvr => ?_⟩
  obtain ⟨hbnd, hPt, hyeq, hyH, wc, hwc, hnu, hker, hbadp⟩ := hball t v ht hv hvr
  refine ⟨hbnd.1, hbnd.2.1, hbnd.2.2, fun s hs => ?_⟩
  set p := ptOf T t (G'.y t v + wc)
  simp only [map_mul] at hbadp
  have hddp : MvPolynomial.eval p dd ≠ 0 := right_ne_zero_of_mul hbadp
  have hDgp : MvPolynomial.eval p Dg ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbadp)
  have hDbvp : MvPolynomial.eval p Dbv ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbadp))
  have hcZp : MvPolynomial.eval p cZ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbadp))
  obtain ⟨hz, hbreg, hspan⟩ := hgood p hDgp
  -- `Z_t y` is in the pointwise kernel
  set Zy : Idx m₁ m₂ m₃ → ℂ := Zt T t (G'.y t v)
  have hyLt : (T.Lt t (G'.y t v + wc)).mulVec (G'.y t v) = 0 :=
    (hker _).2 ⟨G'.y t v, hyH, 0, by simp⟩
  have hZyker : Zy ∈ LinearMap.ker (omegaAt T p).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact full_ker_of_Lt T t _ _ hyLt
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hspan hZyker)
  -- the polynomial kernel field
  set Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ := fun a =>
    ∑ i, MvPolynomial.C (c i / MvPolynomial.eval p dd) * n (i, a)
  have hnK : ∀ i a, algebraMap _ K (n (i, a)) = algebraMap _ K dd * bvec T i a := fun i a => by
    rw [hn (i, a), Algebra.smul_def]
  have hYK : (fun a => algebraMap _ K (Y a)) =
      ∑ i, (algebraMap ℂ K (c i / MvPolynomial.eval p dd) * algebraMap _ K dd) • bvec T i := by
    funext a
    simp only [Y, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hnK]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (ZX m₁ m₂ m₃) ℂ) K (c i / _),
      MvPolynomial.algebraMap_eq]; ring
  have hYH : PolyKernelField T Y := by
    show (fun a => algebraMap _ K (Y a)) ∈ Hgen T
    rw [hYK]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bvec_mem T i)
  have hnval : ∀ i a, MvPolynomial.eval p (n (i, a)) = MvPolynomial.eval p dd * val p (bvec T i a) := by
    intro i a
    have h1 := regAt_of_frac (p := p) (a := bvec T i a) (n := n (i, a)) (d := dd)
      (by rw [hnK, mul_comm]) hddp
    rw [h1.val_eq]; field_simp
  have hYp : ∀ a, MvPolynomial.eval p (Y a) = Zy a := by
    intro a
    rw [← hc]
    simp only [Y, map_sum, map_mul, MvPolynomial.eval_C, hnval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      vval]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  -- branch values and `GraphPt`
  obtain ⟨Lam, hLam⟩ := hbv p hDbvp
  obtain ⟨s₀, hs₀, hs₀v⟩ := hpt t v wc hPt hwc hnu hker hcZp Lam hLam
  have hL0 : ∑ a, Lam s₀ a * MvPolynomial.eval p (Y a) = 0 := by
    have := hs₀v (G'.y t v) hyH 0
    simp only [zero_smul, add_zero] at this
    simp only [hYp]; exact this
  set L : Fin ED.n → ℂ := fun u => ∑ a, Lam u a * MvPolynomial.eval p (Y a)
  have hLY : BranchValYQ ED Y p L := branchValY_of_branchVal ED Y hLam
  -- the twist moving the zero from `s₀` to `s`
  have hs' : s ∈ orbitSet ED sℓ := by rw [← coe_orbitFinset]; exact hs
  obtain ⟨σ, hσ⟩ : s₀ ∈ orbitSet ED s := orbit_trans (orbit_symm hs') hs₀
  choose π _ hπ using fun u => perm_global ED hd J hJ hdet σ u
  have hπs : π s = s₀ := eq_of_lam_eq ED fun h hh => by rw [hπ s h hh, hσ h hh]
  refine ⟨Y, hYH, p, L ∘ π, rfl, fun a => ?_, branchValY_twist ED Y σ π (fun u => hπ u _ hYH) hLY, ?_⟩
  · rw [hYp, ← hyeq]; rfl
  · show L (π s) = 0
    rw [hπs]; exact hL0

/-- **D2: `S3.ActiveGraphVanish`** (verbatim copy) for the orbit of the graph eigenform -/
theorem activeGraphVanish_of {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hGP : GraphPt MM S3 ED sℓ) (hC : ActiveChartInput S3) :
    ActiveGraphVanishQ MM S3 ED (orbitFinset ED sℓ) :=
  activeGraphVanishT_of hd hGP hC

/-- **D2, quarter: `S3.QActiveGraphVanish`** (verbatim copy) for the orbit of the graph eigenform, from `GraphPt` at
the quarter trio (`GraphPtT`) and the chart input -/
theorem qActiveGraphVanish_of {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    (hd : ∀ s, 1 ≤ ED.d s) {sℓ : Fin ED.n} (hGP : GraphPtT S3 ED sℓ) (hC : ActiveChartInput S3) :
    QActiveGraphVanishQ QM S3 ED (orbitFinset ED sℓ) :=
  activeGraphVanishT_of hd hGP hC

end S3.M17
