import P.S45.QPoleIIDefs
import P.S45.QTForm
import P.QD.QSectGrid
import P.QD.QSectBridge
import P.QD.QSectFinalA
import P.QC.AlgBranchQuarterGroup
import P.QC.QIntDeg

/-!
# S45/QPoleII — piece (ii) from its main-risk step: `QNoPoleSumsK ⟹ QSectionPoleOfNonGxK`

* B. **`QSect.gridPt`**: the pointwise half of `QSect.grid` (QD/QSectGrid.lean), the list sums on `𝒮` as a hypothesis
  in place of the global chart condition (proof: `grid`'s, with its call of `QSums.sums_vanish` removed); Q22
  (`QC.quarter_shortTest_of`, group input `QC.AlgBranchQG.quarterGroupInput`) inside.
* C. glue: the quarter section's field `Y = qWinField … c` and its Laurent vector `y_a = Σ_u c_{a,u}(p) T^u` through the
  transfer map `θ` (`QSect.transfer`); `θ(𝒰_Q) ⊆ (H)_T` (`theta_mem_substSpan`); the sums of `QNoPoleSumsK` are those
  of `y` at `T = ζ^n`; `y = g x(T)` forces `Y` proportional to `x` (`θ` injective); the pole moves to every `s ∈ Δ`
  by a Galois conjugation (`pole_twist`).
* **`qSectionPoleOfNonGxK_of : QNoPoleSumsK → QSectionPoleOfNonGxK`**.
-/

open MvPolynomial Circle Circle.QC S3 LaurentPolynomial QBun

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace Circle.QSect

/-- **the pointwise grid step** (`grid` after its call of `QSums.sums_vanish`): a Laurent vector of the substituted
`H` with list sums vanishing on `𝒮` and window `[B_a, E_a + k]`, `k ≤ ηQ`, is `g · x(T)` -/
theorem gridPt {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (hGI : QC.QuarterGroupInput QM) :
    ∃ (η : ℝ) (q₀ Q₀ : ℕ), 0 < η ∧ 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∀ hG : (∀ l, QC.ListGrid QM Q l), ∀ k : ℕ, (k : ℝ) ≤ η * Q →
      ∀ y : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃),
        (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (y a)) ∈
          QC2.substSpan (QC2.psiK QM Q hG) (Hgen QM.T) →
        (∀ l : Fin 3, ∀ s, s < Q / 4 →
          QC2.evS Q s (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0) →
        (∀ a, ∀ e ∈ (y a).coeff.support,
          ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ e ∧ e ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ + k) →
        ∃ g : LaurentPolynomial (Fp m₁ m₂ m₃), ∀ a, y a = g * QC2.gvec QM Q QC2.pvec a := by
  classical
  obtain ⟨η, q₀, Q₀, hη, hq₀, hshort⟩ := QC.quarter_shortTest_of QM hGI
  refine ⟨η, q₀, Q₀, hη, hq₀, fun Q _ hadm hQ0 hG k hk y hyH hsum hwin => ?_⟩
  -- steps 1, 2: `y = n·G`
  obtain ⟨n, hn⟩ := QBun.full_lattice QM Q hG y hsum
  -- step 3: `n = toLaurent c`, `deg c ≤ k`
  obtain ⟨A0, Ai, d0, di, f1, f2, f3, f4, g1, g2, g3, g4⟩ := QBun.full_frames QM Q hG
  have hlo : ∀ a, Lo (Bz QM Q a) (y a) := fun a e he => (hwin a e he).1
  have hhi : ∀ a, Hi (Ez QM Q a + k) (y a) := fun a e he => (hwin a e he).2
  choose c hc hcdeg using fun b => poly_of_frames (Gm QM Q) A0 Ai (Bz QM Q) (Ez QM Q) d0 di f1 f2 f3 f4
    g1 g2 g3 g4 k n y hn hlo hhi b
  have hn' : ∀ a, y a = ∑ a', Polynomial.toLaurent (c a') * gLaurent QM.T Q a' a := by
    intro a
    rw [hn a]
    exact Finset.sum_congr rfl fun a' _ => by rw [hc a']; rfl
  -- evaluation of polynomials at `T = ζ^s`
  have hev : ∀ (s : ℕ) (p : Polynomial (Fp m₁ m₂ m₃)),
      QC2.evS Q s (Polynomial.toLaurent p) = p.eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ))) :=
    fun s p => Circle.QC.evL_toLaurent (QBun.ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) p
  have hys : ∀ (s : ℕ) (a : Idx m₁ m₂ m₃), QC2.evS Q s (y a) =
      QC2.evS Q s (QC2.gvec QM Q
        (fun a' => (c a').eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)))) a) := by
    intro s a
    rw [hn' a]
    simp only [QC2.gvec, map_sum, map_mul, QC2.evS_C, hev]
  -- step 4: the kernel equation over `ℂ(P)[T, T⁻¹]`
  have hker : ∀ v, ∑ w, QC2.Wl QM Q v w * y w = 0 := by
    intro v
    apply IsFractionRing.injective (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
    rw [map_zero, map_sum]
    simpa only [map_mul] using QC2.ker_substSpan QM Q hG hyH v
  have hrel : ∀ s : ℕ, ∀ i j : Fin 3,
      listSum j (fun a => QC2.evS Q s (QC2.gvec QM Q QC2.pvec a)) *
        listSum i (fun a => QC2.evS Q s (QC2.gvec QM Q
          (fun a' => (c a').eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)))) a)) =
      listSum i (fun a => QC2.evS Q s (QC2.gvec QM Q QC2.pvec a)) *
        listSum j (fun a => QC2.evS Q s (QC2.gvec QM Q
          (fun a' => (c a').eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)))) a)) := by
    intro s i j
    refine QC2.jform_kernel _ _ (fun v => ?_) (QC2.exists_arc_QM QM) j i
    have := congrArg (QC2.evS Q s) (hker v)
    simp only [map_sum, map_mul, QC2.evS_Wl, map_zero, hys s] at this
    exact this
  -- step 5: Q22
  obtain ⟨g, hg⟩ := hshort Q hadm hQ0 c
    (fun a => le_trans (by exact_mod_cast hcdeg a) hk) (fun s _ i j _ => by
      have h := hrel s i j
      simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, QC2.listSum_evS_gvec] at h
      dsimp only
      have e : ∀ l, ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          algebraMap ℂ (Fp m₁ m₂ m₃) (hVec QM.T Q s a) *
            algebraMap _ (Fp m₁ m₂ m₃) (MvPolynomial.X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ) =
          ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
            algebraMap ℂ (Fp m₁ m₂ m₃) (hVec QM.T Q s a) * QC2.pvec a := fun l => rfl
      rw [e i, e j]
      linear_combination h)
  refine ⟨Polynomial.toLaurent g, fun a => ?_⟩
  rw [hn' a]
  simp only [QC2.gvec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [hg a', map_mul, Polynomial.toLaurent_C]
  exact mul_assoc _ _ _

end Circle.QSect

namespace Circle

namespace S45

namespace Sep

open CirclePlan.Curve

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "FTT" => FT m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "Kz" => Kzx m₁ m₂ m₃

/-- **the pole moves along the orbit**: a pole of `λ_{s'}` at a datum gives a pole of `λ_s` at the conjugate
datum (`κ ↦ σ⁻¹ ∘ κ`, `ψb ↦ ψb ∘ σ` with `σ` carrying `s` to `s'`) -/
theorem pole_twist {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ)
    {Q : ℕ} [NeZero Q] {Y : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃} (hK : KernelT T Q Y) {s s' : Fin ED.n}
    (hs : s ∈ Δ) (hs' : s' ∈ Δ) {κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃} {Ω : Type} [Field Ω]
    {ι : FTA m₁ m₂ m₃ →+* Ω} {ψb : Kbar m₁ m₂ m₃ →+* Ω} {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation Ω Γ} (hD : SDatum T Q κ ι ψb w) (hp : 1 < w (ψb (lamT ED s' κ Y))) :
    ∃ (κ₁ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (ψ₁ : Kbar m₁ m₂ m₃ →+* Ω),
      SDatum T Q κ₁ ι ψ₁ w ∧ 1 < w (ψ₁ (lamT ED s κ₁ Y)) := by
  obtain ⟨hκ, hT, hw, n, hn, hlt⟩ := hD
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs hs'
  refine ⟨(σ.symm : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃).comp κ, ψb.comp (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃),
    ⟨fun y => ?_, fun f => ?_, hw, n, hn, hlt⟩, ?_⟩
  · show σ.symm (κ _) = _
    rw [hκ]; exact σ.symm.commutes y
  · show ψb (σ (σ.symm (κ _))) = _
    rw [AlgEquiv.apply_symm_apply]; exact hT f
  · have e : (ψb.comp (σ : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃))
        (lamT ED s ((σ.symm : Kbar m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃).comp κ) Y) = ψb (lamT ED s' κ Y) := by
      show ψb (σ (ED.lam s fun a => σ.symm (κ (Y a)))) = ψb (ED.lam s' fun a => κ (Y a))
      rw [conj_apply_vec hσ (kerF_kappa hκ hK)]
    rw [e]; exact hp

/-- the transfer map carries `𝒰_Q` into the substituted span of `H` -/
theorem theta_mem_substSpan (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (θ : Trio.KT m₁ m₂ m₃ →+* FTT)
    (hθ : ∀ f : SZ, θ (algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q f)) = algebraMap Lp FTT (QC.sigmaH QM.T Q f))
    {ED : EigenData QM.T} (Δ : Finset (Fin ED.n)) {v : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃}
    (hv : v ∈ quarterUQ ED Δ Q) :
    (fun a => θ (v a)) ∈ QC2.substSpan (QC2.psiK QM Q hG) (Hgen QM.T) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    refine Submodule.subset_span ⟨fun a => algebraMap SZ Kz (Y a), QInt.quarterU_le_Hgen ED Δ hY, ?_⟩
    funext a
    show QC2.psiK QM Q hG (algebraMap SZ Kz (Y a)) = θ (algebraMap SZ (Trio.KT m₁ m₂ m₃) (substTQ Q (Y a)))
    rw [QC2.psiK_alg, hθ]
  | zero =>
    have : (fun a : Idx m₁ m₂ m₃ => θ ((0 : Idx m₁ m₂ m₃ → Trio.KT m₁ m₂ m₃) a)) = 0 := by
      funext a; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun a => θ ((x + y) a)) = (fun a => θ (x a)) + fun a => θ (y a) := by
      funext a; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : (fun a => θ ((r • x) a)) = θ r • fun a => θ (x a) := by
      funext a; simp
    rw [this]; exact Submodule.smul_mem _ _ hx

/-- **piece (ii) from its main-risk step** -/
theorem qSectionPoleOfNonGxK_of (hNP : QNoPoleSumsK) : QSectionPoleOfNonGxK := by
  classical
  intro hb m₁ m₂ m₃ QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨η, qg, Qg, hη, hqg, HG⟩ := QSect.gridPt QM (QC.AlgBranchQG.quarterGroupInput QM)
  obtain ⟨qn, Qn, hqn, HN⟩ := hNP hb QM S3 ED hd i₀ hd1 hpol hΔ
  obtain ⟨ql, hql, HL⟩ := QC.exists_listGrid QM
  refine ⟨η, hη, fun ε hε hεη C => ?_⟩
  set Qc : ℕ := ⌈(C : ℝ) / (η - ε)⌉₊ with hQc
  refine ⟨qg * qn * ql, Qg + Qn + Qc, by positivity, fun Q _ hadm hQ c hU hK hgx s hs => ?_⟩
  have hadmg : Admissible qg Q := ⟨hadm.1, (Dvd.intro (qn * ql) (by ring)).trans hadm.2⟩
  have hadmn : Admissible qn Q := ⟨hadm.1, (Dvd.intro (qg * ql) (by ring)).trans hadm.2⟩
  have hadml : Admissible ql Q := ⟨hadm.1, (Dvd.intro_left (qg * qn) rfl).trans hadm.2⟩
  set kQ : ℕ := ⌊ε * Q⌋₊ + C with hkQ
  set Y := qWinField QM.T Q kQ c with hYdef
  by_contra hno
  have hno' : ∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (Ω : Type) [Field Ω] (ι : FTA m₁ m₂ m₃ →+* Ω)
      (ψb : Kbar m₁ m₂ m₃ →+* Ω) (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (w : Valuation Ω Γ),
      SDatum QM.T Q κ ι ψb w → w (ψb (lamT ED s κ Y)) ≤ 1 := by
    intro κ Ω _ ι ψb Γ _ w hD
    by_contra hp
    exact hno ⟨κ, Ω, inferInstance, ι, ψb, Γ, inferInstance, w, hD, not_le.1 hp⟩
  have hall : ∀ s' ∈ QC2.galOrbit ED i₀, ∀ (κ : Trio.KT m₁ m₂ m₃ →+* Kbar m₁ m₂ m₃) (Ω : Type) [Field Ω]
      (ι : FTA m₁ m₂ m₃ →+* Ω) (ψb : Kbar m₁ m₂ m₃ →+* Ω) (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (w : Valuation Ω Γ), SDatum QM.T Q κ ι ψb w → w (ψb (lamT ED s' κ Y)) ≤ 1 := by
    intro s' hs' κ Ω _ ι ψb Γ _ w hD
    by_contra hp
    obtain ⟨κ₁, ψ₁, hD₁, hp₁⟩ := pole_twist hΔ.1 hK hs hs' hD (not_le.1 hp)
    exact absurd (hno' κ₁ Ω ι ψ₁ Γ w hD₁) (not_le.2 hp₁)
  have hsums := HN Q hadmn (by omega) kQ c hU hK hall
  -- the Laurent vector of the section
  have hG := HL Q hadml
  set lo : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉ with hlo
  set hi : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ + (kQ : ℤ) with hhi
  set y : Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃) := fun a => ∑ u ∈ Finset.Icc (lo a) (hi a),
    LaurentPolynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (c a u)) * LaurentPolynomial.T u with hydef
  obtain ⟨θ, hθ1, hθ2⟩ := QSect.transfer QM Q hG
  have hvy : ∀ a, θ (Y a) = algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (y a) := fun a => hθ2 lo hi c a
  have hyH : (fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (y a)) ∈ QC2.substSpan (QC2.psiK QM Q hG) (Hgen QM.T) := by
    have := theta_mem_substSpan QM Q hG θ hθ1 (QC2.galOrbit ED i₀) hU
    have e : (fun a => θ (Y a)) = fun a => algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (y a) := funext hvy
    rwa [e] at this
  have hmass := QM.massA
  have hm4eq : ⌊QM.T.A.mass * Q⌋₊ = Q / 4 := by
    rw [hmass, show (1 / 4 : ℝ) * Q = (Q : ℝ) / 4 by ring]
    exact Nat.floor_div_eq_div Q 4
  have hsumy : ∀ l : Fin 3, ∀ s', s' < Q / 4 →
      QC2.evS Q s' (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0 := by
    intro l s' hs'
    have h0 := congrArg (algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃))
      (hsums s' (by rw [hm4eq]; exact hs') l)
    rw [map_zero] at h0
    rw [← h0, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_mul, QC2.evS_C, QC2.evS_T, zpow_natCast]
    congr 1
  have hwin : ∀ a, ∀ e ∈ (y a).coeff.support,
      ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ e ∧ e ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ + kQ := by
    intro a e he
    by_contra hcon
    have hne : e ∉ Finset.Icc (lo a) (hi a) := fun h => hcon (Finset.mem_Icc.1 h)
    apply Finsupp.mem_support_iff.1 he
    show (y a).coeff e = 0
    rw [hydef]
    simp only
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    rintro rfl; exact hne hu
  have hk : ((kQ : ℕ) : ℝ) ≤ η * Q := by
    rw [hkQ]; push_cast
    have h1 := Nat.floor_le (mul_nonneg hε.le (Nat.cast_nonneg Q))
    have h2 : (C : ℝ) / (η - ε) ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast (show Qc ≤ Q by omega))
    have h3 : (C : ℝ) ≤ (η - ε) * Q := by rw [div_le_iff₀ (by linarith)] at h2; linarith
    nlinarith
  obtain ⟨g, hg⟩ := HG Q hadmg (by omega) hG kQ hk y hyH hsumy hwin
  -- `Y` is proportional to `x`
  have hθx : ∀ a, θ (Trio.varX a) = algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃) (QC2.gvec QM Q QC2.pvec a) := by
    intro a
    have h1 := hθ1 (X (some a))
    have e1 : substTQ Q (X (some a) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) = X (some a) := by simp [substTQ]
    rw [e1, QC2.sigmaH_some] at h1
    exact h1
  have hcross : ∀ a b, Y a * Trio.varX b = Y b * Trio.varX a := by
    intro a b
    apply θ.injective
    rw [map_mul, map_mul, hvy, hvy, hθx, hθx, hg a, hg b, map_mul, map_mul]
    ring
  have hX0 : ∀ a, (Trio.varX a : Trio.KT m₁ m₂ m₃) ≠ 0 := fun a h0 =>
    MvPolynomial.X_ne_zero (some a) (IsFractionRing.injective (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Trio.KT m₁ m₂ m₃) (h0.trans (map_zero _).symm))
  obtain ⟨a₀⟩ : Nonempty (Idx m₁ m₂ m₃) := ⟨Sum.inl ⟨0, by have := QM.counts.1; omega⟩⟩
  refine hgx (Y a₀ / Trio.varX a₀) ?_
  funext b
  show Y b = Y a₀ / Trio.varX a₀ * Trio.varX b
  rw [div_mul_eq_mul_div, eq_div_iff (hX0 a₀), hcross]

end Sep

end S45

end Circle
