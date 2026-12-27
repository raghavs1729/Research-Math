import P.S45.CIActDefs
import P.S45.CIActJoint
import P.S45.Pt3Chart
import P.S45.Pt4Shift
import P.S45.Iso3LoopD
import P.S45.PtCAct

/-!
# S45/CIActCover — gap_Act piece (v): the assembly at the cover points

* `klabel`: at `x = e^{tb}(y + w)` with `PtFacts`, `ker L_t(y + w) = H₀ ⊕ ℂw` and maximal rank, a functional whose
  pointwise joint space contains `e^{tb}K` is the distinguished form `ℓ(e^{tb}(h₀ + cw)) = c` (`w2-a7.tex` l.204–206).
* `hinv_of_kerA`: there, `I + A_w` is injective modulo `K` (l.198–203: the block `t(ω + θ(w))|_W` of the maximal-rank
  contraction).
* `exists_loop_near`: a nonzero polynomial in `a` has, in every nonempty open set, a point whose `a₁`-circle avoids
  it (`loopSet_nonempty`, localized; l.230–232 (2)–(3)).
* `actCover_proof : ActCoverPiece MM S3d ED`.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}

set_option maxHeartbeats 1600000 in
/-- **the label of `e^{tb}K`**: a functional whose pointwise joint space contains `e^{tb}K` reads off the
`w`-coefficient on `ker L_t(y + w) = H₀ ⊕ ℂw` -/
theorem klabel (F : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v)
    (hmax : ∀ y, Module.finrank ℂ (LinearMap.range (T3pt T (Complex.exp t) y)) ≤
      Module.finrank ℂ (LinearMap.range (T3pt T (Complex.exp t) (scl T t (G.y t v + w)))))
    (μ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)
    (hK : (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin).map (scl T t) ≤
      ptJoint T (Complex.exp t) (scl T t (G.y t v + w)) μ)
    (hlt : finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + w))) <
      finrank ℂ ((LinearMap.ker (T.Lt t (G.y t v)).mulVecLin).map (scl T t))) :
    ∀ h₀ ∈ G.H0 T t v, ∀ c : ℂ, μ (scl T t (h₀ + c • w)) = c := by
  intro h₀ h₀H c
  have hAlt := T3pt_isAlt3 T (Complex.exp t)
  set x := scl T t (G.y t v + w) with hx
  set P := ptKer T (Complex.exp t) x with hP
  have hh : scl T t (h₀ + c • w) ∈ P := by
    rw [hP, hx, mem_ptKer_scl, scl_neg_scl]; exact F.ker_ge hw h₀H c
  have hh2 : scl T t (h₀ + c • w) ∈ LinearMap.ker (T3pt T (Complex.exp t) x) := by rw [← ptKer_eq]; exact hh
  obtain ⟨B, hB⟩ := CommutingOps.exists_rep (T := T3pt T (Complex.exp t)) hAlt hmax _ hh2
  have hB' : PtRep T (Complex.exp t) x (scl T t (h₀ + c • w)) B := (ptRep_iff _ _ _ _ _).2 hB
  set m := μ (scl T t (h₀ + c • w)) with hm
  -- `B` preserves the pointwise kernel
  obtain ⟨Cc, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T3pt T (Complex.exp t) x))
  have hpres : ∀ n ∈ P, (B - m • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) n ∈ P := by
    intro n hn
    rw [hP, ptKer_eq] at hn ⊢
    have := (CommutingOps.quotient_pow hAlt hmax hC ⟨_, hh2⟩ B hB m 1).1 n hn
    simpa [pow_one] using this
  -- `(B − c)` maps `e^{tb}K` into the kernel (the eigenvalue `c` on `K/H_x`)
  have hstep : ∀ k ∈ G.Kker T t v, (B - c • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) (scl T t k) ∈ P := by
    intro k hk'
    rw [hP, hx, mem_ptKer_scl, S3.mem_ker_iff]
    refine LinearMap.ext fun q => ?_
    have h1 : tri (T.tauExp t) (G.y t v + w) (scl T (-t) (B (scl T t k))) q =
        c * tri (T.tauExp t) (G.y t v + w) k q := by
      rw [← F.eigen_K h₀H hk' c q, ← S3.tau3_eq_tri, ← S3.tau3_eq_tri, tau3_scl, tau3_scl, scl_scl_neg]
      exact hB' _ _
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul,
      scl_neg_scl, h1, smul_eq_mul, sub_self, LinearMap.zero_apply]
  -- powers
  have hpow : ∀ j : ℕ, ∀ k ∈ G.Kker T t v,
      ((B - m • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) ^ j) (scl T t k) - (c - m) ^ j • scl T t k ∈ P := by
    intro j
    induction j with
    | zero => intro k _; simp
    | succ j ih =>
      intro k hk'
      have e : ((B - m • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) ^ (j + 1)) (scl T t k) -
          (c - m) ^ (j + 1) • scl T t k =
          (B - m • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)))
            (((B - m • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) ^ j) (scl T t k) - (c - m) ^ j • scl T t k) +
          (c - m) ^ j • (B - c • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) (scl T t k) := by
        rw [pow_succ', mul_apply_eq_comp, map_sub, map_smul]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, smul_sub, pow_succ,
          mul_smul]
        module
      rw [e]
      exact P.add_mem (hpres _ (ih k hk')) (P.smul_mem _ (hstep k hk'))
  by_contra hne
  have hcm : c - m ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0).symm
  have hle : (LinearMap.ker (T.Lt t (G.y t v)).mulVecLin).map (scl T t) ≤ P := by
    rintro _ ⟨k, hk', rfl⟩
    have hk'' : k ∈ G.Kker T t v := hk'
    have h1 := hpow (Fintype.card (Idx m₁ m₂ m₃)) k hk''
    have h2 : ((B - m • (1 : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))) ^ Fintype.card (Idx m₁ m₂ m₃))
        (scl T t k) ∈ P := (mem_ptJoint.1 (hK ⟨k, hk', rfl⟩)) _ hh B hB'
    have h3 := P.sub_mem h2 h1
    rw [sub_sub_cancel] at h3
    exact (Submodule.smul_mem_iff P (pow_ne_zero _ hcm)).1 h3
  exact absurd (Submodule.finrank_mono hle) (not_le.2 hlt)

variable {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- **`I + A_w` is injective modulo `K` at a point of maximal rank** (`w2-a7.tex` l.198–203) -/
theorem hinv_of_kerA (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A) {w : Idx m₁ m₂ m₃ → ℂ}
    (hw : w ∈ G.Kker T t v) {Aw : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hA : G.Represents T t v ρ w Aw)
    (hker : ∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w) :
    ∀ z, z + Aw z ∈ G.Kker T t v → z ∈ G.Kker T t v := by
  intro z hz
  have hz' : z + Aw z ∈ Ksub G T t v := hz
  obtain ⟨k₁, hk₁, hνk⟩ := F.onto (G.nu t v z)
  have hk₁' : k₁ ∈ Ksub G T t v := hk₁
  have hAk : Aw k₁ ∈ Ksub G T t v := CF.rep_le hw hA hk₁'
  have hz'T : z - k₁ ∈ G.Ttan t v := by
    show G.nu t v (z - k₁) = 0
    rw [← nuL_apply, map_sub, nuL_apply, nuL_apply, hνk, sub_self]
  have hz'K : (z - k₁) + Aw (z - k₁) ∈ Ksub G T t v := by
    have e : (z - k₁) + Aw (z - k₁) = (z + Aw z) - (k₁ + Aw k₁) := by rw [map_sub]; abel
    rw [e]; exact (Ksub G T t v).sub_mem hz' ((Ksub G T t v).add_mem hk₁' hAk)
  have hk : z - k₁ ∈ LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin := by
    rw [S3.mem_ker_iff]
    refine LinearMap.ext fun q => ?_
    rw [F.block_T hA hz'T q, (F.rad _).2 hz'K q, mul_zero]; rfl
  obtain ⟨h₀, h₀H, c, e⟩ := (hker _).1 hk
  have hK : z - k₁ ∈ Ksub G T t v := by
    rw [e]; exact (Ksub G T t v).add_mem h₀H.1 ((Ksub G T t v).smul_mem c hw)
  have := (Ksub G T t v).add_mem hK hk₁'
  rwa [sub_add_cancel] at this

/-- `H₀` as a submodule -/
def H0s (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) :
    Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) :=
  Ksub G T t v ⊓ LinearMap.ker (nuL G t v)

theorem mem_H0s {h : Idx m₁ m₂ m₃ → ℂ} : h ∈ H0s G T t v ↔ h ∈ G.H0 T t v := Iff.rfl

/-- `ker L_t(y + w) = H₀ ⊕ ℂw` as submodules -/
theorem ker_eq_sup {w : Idx m₁ m₂ m₃ → ℂ}
    (hker : ∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w) :
    LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin = H0s G T t v ⊔ Submodule.span ℂ {w} := by
  ext h
  rw [Submodule.mem_sup]
  constructor
  · intro hh
    obtain ⟨h₀, h₀H, c, rfl⟩ := (hker h).1 hh
    exact ⟨h₀, h₀H, c • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), rfl⟩
  · rintro ⟨h₀, h₀H, u, hu, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact (hker _).2 ⟨h₀, h₀H, c, rfl⟩

/-- `dim (H₀ ⊕ ℂw) = dim H₀ + 1` when `ν w ≠ 0` -/
theorem finrank_sup_span {w : Idx m₁ m₂ m₃ → ℂ} (hνw : G.nu t v w ≠ 0) :
    finrank ℂ ↥(H0s G T t v ⊔ Submodule.span ℂ {w}) = finrank ℂ (H0s G T t v) + 1 := by
  have hw0 : w ≠ 0 := fun h => hνw (by rw [h, ← nuL_apply, map_zero])
  have hinf : H0s G T t v ⊓ Submodule.span ℂ {w} = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu1, hu2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu2
    have h1 : G.nu t v (c • w) = 0 := hu1.2
    rw [← nuL_apply, map_smul, nuL_apply] at h1
    rcases smul_eq_zero.1 h1 with h | h
    · rw [h, zero_smul]; exact Submodule.zero_mem _
    · exact absurd h hνw
  have := Submodule.finrank_sup_add_finrank_inf_eq (H0s G T t v) (Submodule.span ℂ {w})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hw0] at this
  exact this

/-- `dim K = dim H₀ + 3` (`ν` maps `K` onto `ℂ³` with kernel `H₀`) -/
theorem finrank_K (F : PtFacts G T t v ρ) :
    finrank ℂ (Ksub G T t v) = finrank ℂ (H0s G T t v) + 3 := by
  set f : Ksub G T t v →ₗ[ℂ] (Fin 3 → ℂ) := (nuL G t v).comp (Ksub G T t v).subtype with hf
  have hsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨h, hh, hc⟩ := F.onto c
    exact ⟨⟨h, hh⟩, hc⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrn
  have hker : finrank ℂ (LinearMap.ker f) = finrank ℂ (H0s G T t v) := by
    have e : (LinearMap.ker f).map (Ksub G T t v).subtype = H0s G T t v := by
      rw [hf, LinearMap.ker_comp, Submodule.map_comap_subtype]
      rfl
    rw [← e, Submodule.finrank_map_subtype_eq]
  omega

/-- **a point near any given open set whose `a₁`-circle avoids a nonzero polynomial** (the kernel isomorphism's
`loopSet_nonempty`, localized; `w2-a7.tex` l.230–232) -/
theorem exists_loop_near {q : MvPolynomial (Fin 3) ℂ} (hq : q ≠ 0) {N : Set (Fin 3 → ℂ)} (hN : IsOpen N)
    (hne : N.Nonempty) : ∃ a ∈ N, ∀ θ ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval (Iso3.rot θ a) q ≠ 0 := by
  classical
  have hq' : q * MvPolynomial.X 0 ≠ 0 := mul_ne_zero hq (MvPolynomial.X_ne_zero _)
  obtain ⟨b, hbN, hb⟩ := S3.M17.exists_eval_ne_zero_of_open _ hq' N hN hne
  rw [map_mul, MvPolynomial.eval_X] at hb
  have hbq : MvPolynomial.eval b q ≠ 0 := left_ne_zero_of_mul hb
  have hb0 : b 0 ≠ 0 := right_ne_zero_of_mul hb
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hN b hbN
  -- the polynomial in `a₀`
  let g : Fin 3 → Polynomial ℂ := fun i => if i = 0 then Polynomial.X else Polynomial.C (b i)
  let P : Polynomial ℂ := MvPolynomial.aeval g q
  have hP : ∀ x : ℂ, Polynomial.eval x P = MvPolynomial.eval (fun i => if i = 0 then x else b i) q := by
    intro x
    have h1 : ((Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] ℂ).comp (MvPolynomial.aeval g)) q =
        MvPolynomial.aeval (fun i => Polynomial.aeval x (g i)) q := by
      rw [MvPolynomial.comp_aeval]
    have h2 : (fun i => Polynomial.aeval x (g i)) = fun i => if i = 0 then x else b i := by
      funext i; by_cases h : i = 0 <;> simp [g, h]
    rw [h2] at h1
    rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    exact h1
  have eb : (fun i : Fin 3 => if i = 0 then b 0 else b i) = b := by
    funext i; by_cases h : i = 0 <;> simp [h]
  have hP0 : P ≠ 0 := by
    intro h0
    have := hP (b 0)
    rw [h0, Polynomial.eval_zero, eb] at this
    exact hbq this.symm
  -- a radius near `‖b₀‖` avoiding the moduli of the roots
  set R : Finset ℝ := P.roots.toFinset.image fun x : ℂ => ‖x‖ with hR
  have hb0n : 0 < ‖b 0‖ := norm_pos_iff.2 hb0
  set δ : ℝ := min ε ‖b 0‖ / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (lt_min hε hb0n)
  obtain ⟨r, hrI, hrR⟩ : ∃ r : ℝ, r ∈ Set.Ioo (‖b 0‖ - δ) (‖b 0‖ + δ) ∧ r ∉ (R : Set ℝ) := by
    have hinf : (Set.Ioo (‖b 0‖ - δ) (‖b 0‖ + δ) \ (R : Set ℝ)).Infinite :=
      (Set.Ioo_infinite (by linarith)).sdiff (Finset.finite_toSet R)
    obtain ⟨r, hr⟩ := hinf.nonempty
    exact ⟨r, hr.1, hr.2⟩
  have hδb : δ < ‖b 0‖ := by
    rw [hδ]; have := min_le_right ε ‖b 0‖; linarith
  have hδε : δ < ε := by
    rw [hδ]; have := min_le_left ε ‖b 0‖; linarith
  have hr0 : 0 < r := by linarith [hrI.1]
  set u : ℂ := ((r / ‖b 0‖ : ℝ) : ℂ) * b 0 with hu
  have hun : ‖u‖ = r := by
    rw [hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr0.le hb0n.le), div_mul_cancel₀ _ hb0n.ne']
  have hub : ‖u - b 0‖ < ε := by
    have e : u - b 0 = (((r / ‖b 0‖ : ℝ) : ℂ) - 1) * b 0 := by rw [hu]; ring
    rw [e, norm_mul]
    have e2 : ‖((r / ‖b 0‖ : ℝ) : ℂ) - 1‖ = |r / ‖b 0‖ - 1| := by
      rw [show ((r / ‖b 0‖ : ℝ) : ℂ) - 1 = ((r / ‖b 0‖ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
    rw [e2, ← abs_of_pos hb0n, ← abs_mul, abs_of_pos hb0n, sub_mul, div_mul_cancel₀ _ hb0n.ne', one_mul]
    rw [abs_lt]; constructor <;> linarith [hrI.1, hrI.2]
  refine ⟨fun i => if i = 0 then u else b i, hball ?_, fun θ _ => ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    by_cases h : i = 0
    · subst h; simp only [ite_true]; rw [dist_eq_norm]; exact hub
    · simp only [h, ite_false, dist_self]; exact hε
  · have e : Iso3.rot θ (fun i => if i = 0 then u else b i) =
        fun i => if i = 0 then Complex.exp (2 * Real.pi * Complex.I * θ) * u else b i := by
      funext i; by_cases h : i = 0 <;> simp [Iso3.rot, h]
    rw [e, ← hP]
    intro h0
    apply hrR
    rw [Finset.mem_coe, hR, Finset.mem_image]
    refine ⟨_, by rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]; exact h0, ?_⟩
    have : (2 * Real.pi * Complex.I * θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul, hun]

variable (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (ED : EigenData MM.T)

/-- `ActCoverPiece` with the points `chartPt a`, `a ∈ Ω`, inside the specialization -/
def ActCoverPiece2 : Prop :=
  ∀ (cZ : FocalChart m₁ m₂ m₃ → Fin ED.n → MvPolynomial (ZX m₁ m₂ m₃) ℂ), (∀ G sℓ, cZ G sℓ ≠ 0) →
  ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (C : CoverSpec MM S3d ED cZ Dx),
  ∀ p ∈ C.Sp.V,
    ∃ (ρ : ℂ) (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)),
      PtFacts C.G MM.T (C.C.tt p) (C.C.vv p) ρ ∧
      ∃ (F : ChartTriFacts C.G MM.T (C.C.tt p) (C.C.vv p) ρ vs A) (Ω : Set (Fin 3 → ℂ)),
        IsOpen Ω ∧ Ω.Nonempty ∧ (∀ a ∈ Ω, ∀ θ ∈ Set.Icc (0 : ℝ) 1, Iso3.GoodA F (cZ C.G C.sℓ') (Iso3.rot θ a)) ∧
        (∀ a ∈ Ω, Iso3.chartPt C.G MM.T (C.C.tt p) (C.C.vv p) vs a ∈ C.Sp.V) ∧
        ∀ a ∈ Ω, ∃ Lam, S3.G16.BranchVal ED (Iso3.chartPt C.G MM.T (C.C.tt p) (C.C.vv p) vs a) Lam ∧
          ∃ s₀ ∈ _root_.S3.O15.orbitSet ED C.sℓ', ∀ h₀ ∈ C.G.H0 MM.T (C.C.tt p) (C.C.vv p), ∀ β : ℂ,
            ∑ i, Lam s₀ i * S3.G16.Zt MM.T (C.C.tt p) (h₀ + β • Iso3.wOf vs a) i = β

set_option maxHeartbeats 8000000 in
/-- **(v) the assembly at the cover points**, with `chartPt a ∈ Sp.V` on `Ω` -/
theorem actCover_proof2 : ActCoverPiece2 MM S3d ED := by
  classical
  intro cZ hcZ Dx C p hp
  have hpU : p ∈ C.C.U := C.hV hp
  set t := C.C.tt p with ht_def
  set v := C.C.vv p with hv_def
  set w0 := C.C.ww p with hw0_def
  obtain ⟨⟨⟨ρ, PF⟩, -⟩, ρ', vs₁, A₁, CF₁⟩ := C.C.hΦ p hpU
  have hρ : ρ' = ρ := rho_unique PF CF₁
  subst hρ
  -- (1) shift the lifts so that `ww p = Σ a⁰_m vs_m`
  set a0 : Fin 3 → ℂ := C.G.nu t v w0 with ha0_def
  have ha0 : ∀ i, a0 i ≠ 0 := C.C.hν p hpU
  have hw0K : w0 ∈ C.G.Kker MM.T t v := C.C.hwK p hpU
  set r := w0 - Iso3.wOf vs₁ a0 with hr_def
  have hrK : r ∈ C.G.Kker MM.T t v := by
    show r ∈ Ksub C.G MM.T t v
    exact (Ksub C.G MM.T t v).sub_mem hw0K (Iso3.wOf_mem CF₁ a0)
  have hνr : C.G.nu t v r = 0 := by
    rw [hr_def, ← nuL_apply, map_sub, nuL_apply, nuL_apply, Iso3.nu_wOf CF₁ a0, sub_self]
  obtain ⟨A, CF⟩ := CF₁.shift0 hrK hνr (a0 0)⁻¹
  set vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun j => if j = 0 then vs₁ 0 + (a0 0)⁻¹ • r else vs₁ j with hvs_def
  have hw0 : Iso3.wOf vs a0 = w0 := by
    have e1 : Iso3.wOf vs a0 = Iso3.wOf vs₁ a0 + (a0 0 * (a0 0)⁻¹) • r := by
      simp only [Iso3.wOf, hvs_def, Fin.sum_univ_three]
      simp only [Fin.isValue, if_true, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        if_false, smul_add, mul_smul]
      abel
    rw [e1, mul_inv_cancel₀ (ha0 0), one_smul, hr_def, add_sub_cancel]
  -- (2) the points `P(a)`
  set Pt : (Fin 3 → ℂ) → ZX m₁ m₂ m₃ → ℂ := fun a => Iso3.chartPt C.G MM.T t v vs a with hPt_def
  have hPt0 : Pt a0 = p := by
    funext o
    rcases o with _ | b
    · exact (C.C.hz p hpU).symm
    · show S3.G16.Zt MM.T t (C.G.y t v + Iso3.wOf vs a0) b = p (some b)
      rw [hw0]
      exact (congrFun (C.C.hx p hpU) b).symm
  have hPc : Continuous Pt := by
    refine continuous_pi fun o => ?_
    have e : (fun a => Pt a o) = fun a => MvPolynomial.eval a (Iso3.chartPoly C.G MM.T t v vs o) :=
      funext fun a => (Iso3.eval_chartPoly a o).symm
    rw [e]
    exact MvPolynomial.continuous_eval _
  -- (3) a ball of `a` with `P(a) ∈ Sp.V` and `a₁a₂a₃ ≠ 0`
  set O : Set (Fin 3 → ℂ) := Pt ⁻¹' C.Sp.V ∩ ⋂ i, {a | a i ≠ 0} with hO_def
  have hOo : IsOpen O :=
    (C.Sp.isOpen.preimage hPc).inter (isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun (continuous_apply i) continuous_const)
  have ha0O : a0 ∈ O := ⟨by show Pt a0 ∈ C.Sp.V; rw [hPt0]; exact hp, Set.mem_iInter.2 fun i => ha0 i⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOo a0 ha0O
  set N := Metric.ball a0 ε with hN_def
  have hNq : ∀ a ∈ N, Pt a ∈ C.Sp.V := fun a ha => (hball ha).1
  have hNa : ∀ a ∈ N, ∀ i, a i ≠ 0 := fun a ha i => Set.mem_iInter.1 (hball ha).2 i
  -- (4) the pointwise facts of the specialization
  have facts := ptJoint_facts_of_spec_P C.Sp C.D.hzi C.D.hlam C.D.rt C.D.b C.D.hb C.D.hbK C.D.hbsp C.D.hbm C.D.hk
    C.D.hkm C.D.hkK C.D.hksp C.D.hkmin C.D.A C.D.hA C.D.hArep C.D.hω C.D.hdist C.D.htop
  -- (5) `dim ptKer = dim H₀ + 1` (at `p`, hence on `Sp.V`)
  have hfin : ∀ x, finrank ℂ (ptKer MM.T (Complex.exp t) (scl MM.T t x)) =
      finrank ℂ (LinearMap.ker (MM.T.Lt t x).mulVecLin) := fun x => by
    rw [ptKer_sclE]; exact LinearEquiv.finrank_map_eq _ _
  have hνw0 : C.G.nu t v w0 ≠ 0 := fun h => ha0 0 (by rw [ha0_def, h]; rfl)
  have hr0 : C.D.r₀ = finrank ℂ (H0s C.G MM.T t v) + 1 := by
    have h1 := (facts p hp).2.2.1
    have e : ptKer MM.T (p none) (fun b => p (some b)) =
        ptKer MM.T (Complex.exp t) (scl MM.T t (C.G.y t v + w0)) := by
      rw [C.C.hz p hpU, C.C.hx p hpU]
    rw [e, hfin, ker_eq_sup (C.C.hker p hpU), finrank_sup_span hνw0] at h1
    exact h1.symm
  have h0H : (0 : Idx m₁ m₂ m₃ → ℂ) ∈ C.G.H0 MM.T t v := mem_H0s.1 (Submodule.zero_mem _)
  -- (6) at every `a` of the ball: maximal rank, and the label of `e^{tb}K` exists and is unique
  set Lp : ∀ (a : Fin 3 → ℂ), Pt a ∈ C.Sp.V → Fin ED.n → Prop := fun a hq s =>
    ∀ h₀ ∈ C.G.H0 MM.T t v, ∀ c : ℂ,
      C.Sp.lamPt hq (ED.lam s) (C.D.hlam s) (scl MM.T t (h₀ + c • Iso3.wOf vs a)) = c with hLp_def
  have perA : ∀ a ∈ N, ∀ hq : Pt a ∈ C.Sp.V, (∃ s, Lp a hq s) ∧ ∀ s s', Lp a hq s → Lp a hq s' → s = s' := by
    intro a ha hq
    have hνa : C.G.nu t v (Iso3.wOf vs a) ≠ 0 := by
      rw [Iso3.nu_wOf CF a]; intro h; exact hNa a ha 0 (by rw [h]; rfl)
    have hwa := Iso3.wOf_mem CF a
    have hfa := facts (Pt a) hq
    have hle : H0s C.G MM.T t v ⊔ Submodule.span ℂ {Iso3.wOf vs a} ≤
        LinearMap.ker (MM.T.Lt t (C.G.y t v + Iso3.wOf vs a)).mulVecLin := by
      refine sup_le (fun h hh => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      · have := PF.ker_ge hwa (mem_H0s.1 hh) 0
        rwa [zero_smul, add_zero] at this
      · have := PF.ker_ge hwa h0H 1
        rwa [one_smul, zero_add] at this
    have heq : LinearMap.ker (MM.T.Lt t (C.G.y t v + Iso3.wOf vs a)).mulVecLin =
        H0s C.G MM.T t v ⊔ Submodule.span ℂ {Iso3.wOf vs a} := by
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have ePt : ptKer MM.T ((Pt a) none) (fun b => (Pt a) (some b)) =
          ptKer MM.T (Complex.exp t) (scl MM.T t (C.G.y t v + Iso3.wOf vs a)) := rfl
      rw [finrank_sup_span hνa, ← hr0, ← hfa.2.2.1, ePt, hfin (C.G.y t v + Iso3.wOf vs a)]
    have hkerA : ∀ h, MM.T.Lt t (C.G.y t v + Iso3.wOf vs a) *ᵥ h = 0 ↔
        ∃ h₀ ∈ C.G.H0 MM.T t v, ∃ c : ℂ, h = h₀ + c • Iso3.wOf vs a := by
      intro h
      have e : MM.T.Lt t (C.G.y t v + Iso3.wOf vs a) *ᵥ h = 0 ↔
          h ∈ LinearMap.ker (MM.T.Lt t (C.G.y t v + Iso3.wOf vs a)).mulVecLin := Iff.rfl
      rw [e, heq, Submodule.mem_sup]
      constructor
      · rintro ⟨h₀, h₀H, u, hu, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
        exact ⟨h₀, h₀H, c, rfl⟩
      · rintro ⟨h₀, h₀H, c, rfl⟩
        exact ⟨h₀, h₀H, c • Iso3.wOf vs a, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
    have hinvA := hinv_of_kerA PF CF hwa (Iso3.represents_wOf CF a) hkerA
    have hlt : finrank ℂ (ptKer MM.T (Complex.exp t) (scl MM.T t (C.G.y t v + Iso3.wOf vs a))) <
        finrank ℂ ((Ksub C.G MM.T t v).map
          (sclE MM.T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) := by
      rw [hfin, heq, finrank_sup_span hνa, LinearEquiv.finrank_map_eq, finrank_K PF]
      exact Nat.add_lt_add_left (by norm_num : 1 < 3) _
    have hsum : ∑ s, finrank ℂ (ptJoint MM.T (Complex.exp t) (scl MM.T t (C.G.y t v + Iso3.wOf vs a))
          (C.Sp.lamPt hq (ED.lam s) (C.D.hlam s))) +
        finrank ℂ (ptKer MM.T (Complex.exp t) (scl MM.T t (C.G.y t v + Iso3.wOf vs a))) =
        finrank ℂ (Idx m₁ m₂ m₃ → ℂ) + Fintype.card (Fin ED.n) *
          finrank ℂ (ptKer MM.T (Complex.exp t) (scl MM.T t (C.G.y t v + Iso3.wOf vs a))) := by
      have h1 : ∀ s, finrank ℂ (ptJoint MM.T (Complex.exp t) (scl MM.T t (C.G.y t v + Iso3.wOf vs a))
          (C.Sp.lamPt hq (ED.lam s) (C.D.hlam s))) = C.D.rt s := fun s => by
        rw [← hfa.2.1 s, hfa.2.2.2.2.2.1 s]; rfl
      have h2 : finrank ℂ (ptKer MM.T (Complex.exp t) (scl MM.T t (C.G.y t v + Iso3.wOf vs a))) = C.D.r₀ :=
        hfa.2.2.1
      rw [Finset.sum_congr rfl fun s _ => h1 s, h2, finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact hfa.2.2.2.2.2.2
    obtain ⟨-, -, -, -, -, ⟨s, hs⟩, -, -, -⟩ := ptJoint_typesJ PF CF hwa hνa (Iso3.represents_wOf CF a) hinvA
      (fun s => C.Sp.lamPt hq (ED.lam s) (C.D.hlam s)) hfa.2.2.2.2.1 hlt hsum
    refine ⟨⟨s, klabel PF hwa hfa.1 _ hs hlt⟩, fun s s' h1 h2 => hfa.2.2.2.1 s s' fun h hh => ?_⟩
    have hh' : h ∈ ptKer MM.T (Complex.exp t) (scl MM.T t (C.G.y t v + Iso3.wOf vs a)) := hh
    rw [ptKer_scl, Submodule.mem_map] at hh'
    obtain ⟨k, hk, rfl⟩ := hh'
    obtain ⟨h₀, h₀H, c, rfl⟩ := (hkerA k).1 hk
    rw [h1 h₀ h₀H c, h2 h₀ h₀H c]
  -- (7) the values as functions of `a`, and the label at `a⁰` (`ℓ ∈ Δ` at `p`: `ChartOpen.hval`)
  set Lf : (Fin 3 → ℂ) → Fin ED.n → Idx m₁ m₂ m₃ → ℂ := fun a s i =>
    C.Sp.fn (ED.lam s (fun b => if i = b then 1 else 0)) (C.D.hlam s i) (Pt a) with hLf_def
  have hLf : ∀ a (hq : Pt a ∈ C.Sp.V) s i, Lf a s i = C.Sp.val hq _ (C.D.hlam s i) := by
    intro a hq s i; simp only [hLf_def, Spec.fn, dif_pos hq]
  have hlamLf : ∀ a (hq : Pt a ∈ C.Sp.V) s d,
      C.Sp.lamPt hq (ED.lam s) (C.D.hlam s) d = ∑ i, Lf a s i * d i := by
    intro a hq s d
    show ∑ i, d i * C.Sp.val hq _ (C.D.hlam s i) = _
    exact Finset.sum_congr rfl fun i _ => by rw [hLf a hq s i, mul_comm]
  set Lg : (Fin 3 → ℂ) → Fin ED.n → Prop := fun a s => ∀ h₀ ∈ C.G.H0 MM.T t v, ∀ c : ℂ,
    ∑ i, Lf a s i * S3.G16.Zt MM.T t (h₀ + c • Iso3.wOf vs a) i = c with hLg_def
  have hLgLp : ∀ a (hq : Pt a ∈ C.Sp.V) s, Lg a s ↔ Lp a hq s := by
    intro a hq s
    constructor
    · intro H h₀ hh c; rw [hlamLf a hq s]; exact H h₀ hh c
    · intro H h₀ hh c; have h := H h₀ hh c; rw [hlamLf a hq s] at h; exact h
  have hBV : ∀ a (hq : Pt a ∈ C.Sp.V), S3.G16.BranchVal ED (Pt a) (Lf a) := by
    intro a hq
    have e : Lf a = fun s i => C.Sp.val hq _ (C.D.hlam s i) := funext fun s => funext fun i => hLf a hq s i
    rw [e]
    exact Spec.branchVal (ED := ED) C.Sp C.D.hlam hq
  obtain ⟨s₀, hs₀, hv0⟩ := C.C.hval p hpU _ (Spec.branchVal (ED := ED) C.Sp C.D.hlam hp)
  have hLg0 : Lg a0 s₀ := by
    intro h₀ hh c
    refine Eq.trans ?_ (hv0 h₀ hh c)
    rw [hw0]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : Lf a0 s₀ i = C.Sp.val hp _ (C.D.hlam s₀ i) := by
      simp only [hLf_def]; rw [hPt0]; simp only [Spec.fn, dif_pos hp]
    rw [e]; rfl
  -- (8) the label is constant on the ball (`index_const` along segments)
  have hLgN : ∀ a ∈ N, Lg a s₀ := by
    intro a ha
    set γ : ℝ → Fin 3 → ℂ := fun τ => a0 + τ • (a - a0) with hγ
    have hγN : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ N := fun τ hτ =>
      (convex_ball a0 ε).add_smul_sub_mem (Metric.mem_ball_self hε) ha hτ
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγc' : Continuous fun τ : Set.Icc (0 : ℝ) 1 => γ τ := hγc.comp continuous_subtype_val
    have hfc : ∀ s i, Continuous fun τ : Set.Icc (0 : ℝ) 1 => Lf (γ τ) s i := fun s i =>
      ((C.Sp.differentiableOn_fn _ (C.D.hlam s i)).continuousOn).comp_continuous (hPc.comp hγc')
        (fun τ => hNq _ (hγN τ τ.2))
    have hzc : ∀ (h₀ : Idx m₁ m₂ m₃ → ℂ) (c : ℂ) (i : Idx m₁ m₂ m₃),
        Continuous fun τ : Set.Icc (0 : ℝ) 1 => S3.G16.Zt MM.T t (h₀ + c • Iso3.wOf vs (γ τ)) i := by
      intro h₀ c i
      simp only [S3.G16.Zt, Iso3.wOf, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_finsetSum _
        fun m _ => ((continuous_apply m).comp hγc').mul continuous_const)))
    let S : Fin ED.n → Set (Set.Icc (0 : ℝ) 1) := fun s => {τ | Lg (γ τ) s}
    have hcl : ∀ s, IsClosed (S s) := by
      intro s
      have e : S s = ⋂ (h₀ : Idx m₁ m₂ m₃ → ℂ) (_ : h₀ ∈ C.G.H0 MM.T t v) (c : ℂ),
          {τ : Set.Icc (0 : ℝ) 1 | ∑ i, Lf (γ τ) s i * S3.G16.Zt MM.T t (h₀ + c • Iso3.wOf vs (γ τ)) i = c} := by
        ext τ; simp only [Set.mem_iInter]; exact Iff.rfl
      rw [e]
      exact isClosed_iInter fun h₀ => isClosed_iInter fun _ => isClosed_iInter fun c =>
        isClosed_eq (continuous_finsetSum _ fun i _ => (hfc s i).mul (hzc h₀ c i)) continuous_const
    have hdis : ∀ s s', s ≠ s' → ∀ τ, τ ∈ S s → τ ∉ S s' := fun s s' hne τ h1 h2 =>
      hne ((perA _ (hγN τ τ.2) (hNq _ (hγN τ τ.2))).2 s s' ((hLgLp _ _ s).1 h1) ((hLgLp _ _ s').1 h2))
    have hcov : ∀ τ, ∃ s, τ ∈ S s := fun τ =>
      let ⟨s, hs⟩ := (perA _ (hγN τ τ.2) (hNq _ (hγN τ τ.2))).1
      ⟨s, (hLgLp _ _ s).2 hs⟩
    have h0 : (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) ∈ S s₀ := by
      show Lg (γ 0) s₀
      have e : γ 0 = a0 := by simp [hγ]
      rw [e]; exact hLg0
    have h1 := Iso3.index_const S hcl hdis hcov h0 ⟨1, by simp⟩
    have e : γ 1 = a := by simp [hγ]
    show Lg a s₀
    rw [← e]; exact h1
  -- (9) the open set `Ω`
  obtain ⟨P, hP, hP0⟩ := Iso3.exists_goodPoly CF (cZ C.G C.sℓ')
  have hS : Iso3.SliceOff C.G MM.T t v vs (cZ C.G C.sℓ') :=
    ⟨a0, by show MvPolynomial.eval (Pt a0) _ ≠ 0; rw [hPt0]; exact C.hoff p hp⟩
  obtain ⟨a1, ha1N, ha1⟩ := exists_loop_near (hP0 hS) Metric.isOpen_ball (Metric.nonempty_ball.2 hε)
  exact ⟨ρ', vs, A, PF, CF, Iso3.loopSet P ∩ N, (Iso3.loopSet_isOpen P).inter Metric.isOpen_ball,
    ⟨a1, ha1, ha1N⟩, fun a ha θ hθ => (hP _).2 (ha.1 θ hθ), fun a ha => hNq a ha.2,
    fun a ha => ⟨Lf a, hBV a (hNq a ha.2), s₀, hs₀, hLgN a ha.2⟩⟩

/-- **(v) the assembly at the cover points** -/
theorem actCover_proof : ActCoverPiece MM S3d ED := fun cZ hcZ Dx C p hp => by
  obtain ⟨ρ, vs, A, PF, F, Ω, h1, h2, h3, -, h5⟩ := actCover_proof2 MM S3d ED cZ hcZ Dx C p hp
  exact ⟨ρ, vs, A, PF, F, Ω, h1, h2, h3, h5⟩

end S45

end Circle
