import P.S3.OrdAux
import P.S3.OrdRoots

/-!
# S3/OrdOneProof — `OrdOne` from the polar pair and multiplicity one

Source: w2-a6.tex, proof of Proposition `prop:w2-planes`(c), first half ("`ord_s f_i(z, x_i) = 1` in the
coordinates `x_i = v_i + s t_i e_i`").

`ordOne_core`: let `𝒰 ⊆ H` satisfy the polar pair `PolarAt` (corrected form), let `ED` have all `d_s ≥ 1`,
`active 𝒰 = Δ`, and let `f_l(z,h) = f_l(z,x) ∏ λ_s(h)^{m_s}` on `H` with `m_s = 1` on `Δ`. Then `OrdOne l f_l`.

Proof (all inside `Ω ⊇ ℂ(s,v,t)`, with the valuation ring `V` over `s = 0`, `S3/OrdField`):
1. `χ(μ)/det ω_J = ∏_s (μ − a_s)^{2d_s}` with `a_s = λ_s(Y')` (`factorΩ` at `μx − Y'`);
2. the coefficient conditions of `PolarAt` and `roots_polar`: one `s₀` with `s a_{s₀} ≡ g` (so
   `v(a_{s₀}) = v(s)⁻¹`), `d_{s₀} = 1`, all other `a_s` integral; `s₀ ∈ active 𝒰 = Δ`, so `m_{s₀} = 1`;
3. `h = x + cY'` for a generic `c ∈ ℂ`: `f_l(z,h)` is congruent to `f_l(1, π_l v + c Ȳ')`
   `= (c r_l g)^j B(π_l v + cȲ')` (`f_l(1,·) = u_l^j B`, `u_l ∤ B`, so `B(π_l v) ≠ 0` by Taylor), a unit;
4. `f_l(z,h) = f_l(z,x) ∏ (1 + c a_s)^{m_s}` (`prodΩ`): one factor of valuation `v(s)⁻¹`, the others units;
   so `v(f_l(z,x)) = v(s)`, and `s² ∣ f_l(1+s, π v + s t e)` would give `v ≤ v(s)²`.
-/

open MvPolynomial Circle

noncomputable section

namespace S3

namespace PV

variable {m₁ m₂ m₃ : ℕ}

theorem φ_subVecE (Y : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    φ (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE Y)) = κz (algebraMap _ (Kzx m₁ m₂ m₃) Y) := by
  rw [κz_apply, ι_alg]

theorem lamΩ_x {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) :
    lamΩ ED s (fun a => φ (xsE a)) = 1 := by
  have : (fun a => φ (xsE a) : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) =
      fun a => κ (toBar (fun v => genPt (some v) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) a) := by
    funext a; rw [toBar, κ_alg', xsE, subVecE, κz_apply, ι_genPt]
  rw [this, lamΩ_bar, ED.at_x, map_one]

theorem x_mem_Wsp (T : Trio m₁ m₂ m₃) : (fun a => φ (xsE a)) ∈ Wsp T := by
  have : (fun a => φ (xsE a) : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃) =
      fun a => κz ((fun v => genPt (some v) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) a) := by
    funext a; rw [xsE, subVecE, κz_apply, ι_genPt]
  rw [this]; exact Submodule.subset_span ⟨_, S45.x_mem_Hgen' T, rfl⟩

theorem zΩ_eq : (zΩ : Ω m₁ m₂ m₃) = φ zsE := by rw [zΩ, κz_apply, ι_genPt]; rfl

/-- span facts for regular sections -/
theorem span_facts {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (hU : 𝒰 ≤ Hgen T)
    (Y'' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (hY : Y'' ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields 𝒰)) :
    (fun a => φ (Y'' a)) ∈ Wsp T ∧
      ∀ s, (∀ U ∈ 𝒰, ED.lam s (toBar U) = 0) → lamΩ ED s (fun a => φ (Y'' a)) = 0 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hYU, rfl⟩ := hx
    have e : (fun a => φ (subVecE Y a)) = fun a => κz ((fun b => algebraMap _ (Kzx m₁ m₂ m₃) (Y b)) a) := by
      funext a; exact φ_subVecE _
    rw [e]
    refine ⟨Submodule.subset_span ⟨_, hU hYU, rfl⟩, fun s hs => ?_⟩
    have e2 : (fun a => κz ((fun b => algebraMap _ (Kzx m₁ m₂ m₃) (Y b)) a)) =
        fun a => κ (toBar (fun b => algebraMap _ (Kzx m₁ m₂ m₃) (Y b)) a) := by
      funext a; rw [toBar, κ_alg']
    rw [e2, lamΩ_bar, hs _ hYU, map_zero]
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact ⟨(Wsp T).zero_mem, fun s _ => by simp [lamΩ]⟩
  | add x y _ _ hx hy =>
    have e : (fun a => φ ((x + y) a)) = (fun a => φ (x a)) + fun a => φ (y a) := by
      funext a; simp
    rw [e]
    refine ⟨(Wsp T).add_mem hx.1 hy.1, fun s hs => ?_⟩
    have := lamΩ_lin ED s 1 1 (fun a => φ (x a)) (fun a => φ (y a))
    simp only [one_mul] at this
    rw [show (fun a => φ (x a)) + (fun a => φ (y a)) = fun a => φ (x a) + φ (y a) from rfl, this,
      hx.2 s hs, hy.2 s hs, add_zero]
  | smul c x _ hx =>
    have e : (fun a => φ ((c • x) a)) = φ c • fun a => φ (x a) := by
      funext a; simp
    rw [e]
    refine ⟨(Wsp T).smul_mem _ hx.1, fun s hs => ?_⟩
    have := lamΩ_lin ED s (φ c) 0 (fun a => φ (x a)) (fun a => φ (x a))
    simp only [zero_mul, add_zero] at this
    rw [show φ c • (fun a => φ (x a)) = fun a => φ c * φ (x a) from rfl, this, hx.2 s hs, mul_zero]

theorem red0_polarSubE (b : Idx m₁ m₂ m₃) :
    red0 (polarSubE (X (some b) : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) = X (Sum.inl b) -
      (∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = listOf b), X (Sum.inl b')) *
        C (eVec (listOf b) b) := by
  rw [polarSubE, aeval_X]
  simp only [map_add, map_sub, map_mul, map_sum, red0, aeval_X, Option.elim, aeval_C,
    MvPolynomial.algebraMap_eq, zero_mul, zero_sub]
  ring

/-- the reduction of `f(z, x + cY')` written with the list-`l` projection -/
theorem reduction_value (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hOL : OnlyList l f)
    (yb : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃) (c : Kvt m₁ m₂ m₃) :
    aeval (fun o => Option.elim o (1 : Kvt m₁ m₂ m₃) (fun b =>
        algebraMap _ _ (red0 (polarSubE (X (some b) : MvPolynomial (ZX m₁ m₂ m₃) ℂ))) + c * yb b)) f =
      aeval (fun b => algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (X (Sum.inl b) -
        (∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = l), X (Sum.inl b')) * C (eVec l b)) +
          c * yb b) (atOne f) := by
  rw [atOne, comp_aeval_apply]
  simp only [MvPolynomial.aeval_def]
  apply MvPolynomial.eval₂_congr
  intro i c' hi hc'
  rcases i with _ | b
  · simp
  · have hl := hOL c' (MvPolynomial.mem_support_iff.2 hc') b (Finsupp.mem_support_iff.1 hi)
    simp only [Option.elim]
    rw [red0_polarSubE, hl]
    simp

theorem aeval_uPoly_red {l : Fin 3} {a₀ : Idx m₁ m₂ m₃} (ha₀ : listOf a₀ = l)
    (yb : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃) (c : Kvt m₁ m₂ m₃) :
    aeval (fun b => algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (X (Sum.inl b) -
        (∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = l), X (Sum.inl b')) * C (eVec l b)) +
          c * yb b) (uPoly l) =
      c * ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b := by
  rw [uPoly, map_sum]
  simp only [aeval_X, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← map_sum (algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← map_sum MvPolynomial.C, sum_eVec ha₀, C_1, mul_one, sub_self, map_zero, zero_add]

/-- **a generic constant** -/
theorem exists_good_c {n : ℕ} (Bc : Polynomial (Kvt m₁ m₂ m₃)) (hBc0 : Bc ≠ 0) (a : Fin n → Ω m₁ m₂ m₃)
    (i₀ : Fin n) (hint_a : ∀ s, s ≠ i₀ → val (a s) ≤ 1) :
    ∃ c : ℂ, c ≠ 0 ∧ Bc.eval (algebraMap ℂ (Kvt m₁ m₂ m₃) c) ≠ 0 ∧
      ∀ s, s ≠ i₀ → 1 ≤ val (1 + algebraMap ℂ (Ω m₁ m₂ m₃) c * a s) := by
  classical
  set bad : Set ℂ := {0} ∪ {c | Bc.eval (algebraMap ℂ (Kvt m₁ m₂ m₃) c) = 0} ∪
    ⋃ s ∈ (Finset.univ.erase i₀ : Finset (Fin n)),
      {c : ℂ | val (1 + algebraMap ℂ (Ω m₁ m₂ m₃) c * a s) < 1} with hbad
  have hfin : bad.Finite := by
    refine ((Set.finite_singleton 0).union ?_).union ?_
    · have : {c : ℂ | Bc.eval (algebraMap ℂ (Kvt m₁ m₂ m₃) c) = 0} ⊆
          (algebraMap ℂ (Kvt m₁ m₂ m₃)) ⁻¹' (Bc.roots.toFinset : Set (Kvt m₁ m₂ m₃)) := by
        intro c hc
        simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hBc0).2 hc
      exact (Set.Finite.preimage (algebraMap ℂ (Kvt m₁ m₂ m₃)).injective.injOn
        (Finset.finite_toSet _)).subset this
    · refine Set.Finite.biUnion (Finset.finite_toSet _) fun s hs => ?_
      have hs' : s ≠ i₀ := Finset.ne_of_mem_erase hs
      refine Set.Subsingleton.finite fun c₁ h₁ c₂ h₂ => ?_
      by_contra hne
      have hsub : val ((algebraMap ℂ (Ω m₁ m₂ m₃) (c₁ - c₂)) * a s) < 1 := by
        have e : algebraMap ℂ (Ω m₁ m₂ m₃) (c₁ - c₂) * a s =
            (1 + algebraMap ℂ (Ω m₁ m₂ m₃) c₁ * a s) - (1 + algebraMap ℂ (Ω m₁ m₂ m₃) c₂ * a s) := by
          rw [map_sub]; ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h₁ h₂)
      rw [map_mul, val_C _ (sub_ne_zero.2 hne), one_mul] at hsub
      have h3 : val (algebraMap ℂ (Ω m₁ m₂ m₃) c₁ * a s) < val (1 : Ω m₁ m₂ m₃) := by
        rw [map_one, map_mul]
        rcases eq_or_ne c₁ 0 with h0 | h0
        · rw [h0, map_zero, map_zero, zero_mul]; exact zero_lt_one
        · rw [val_C _ h0, one_mul]; exact hsub
      have h4 := Valuation.map_add_eq_of_lt_left _ h3
      rw [map_one] at h4
      have h5 : val (1 + algebraMap ℂ (Ω m₁ m₂ m₃) c₁ * a s) < 1 := h₁
      rw [h4] at h5; exact lt_irrefl _ h5
  obtain ⟨c, hc⟩ := (Set.infinite_univ.diff hfin).nonempty
  have hcb : c ∉ bad := hc.2
  simp only [hbad, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_iUnion,
    Finset.mem_erase, Finset.mem_univ, and_true, not_or, not_exists, not_lt] at hcb
  obtain ⟨⟨hc0, hcBc⟩, hcs⟩ := hcb
  exact ⟨c, hc0, hcBc, hcs⟩

/-- **`OrdOne` from the polar pair at `𝒰` and multiplicity one** -/
theorem ordOne_core (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (hU : 𝒰 ≤ Hgen MM.T)
    (hpol : PolarAt MM.T S3.Rsp 𝒰) (Δ : Finset (Fin ED.n)) (hact : ED.active 𝒰 = ↑Δ) (l : Fin 3)
    (mult : Fin ED.n → ℕ)
    (hprod : ∀ h ∈ Hgen MM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec (S3.f l) h) =
      polyBar (S3.f l) * ∏ s, ED.lam s (toBar h) ^ mult s)
    (hone : ∀ s ∈ Δ, mult s = 1) : OrdOne l (S3.f l) := by
  classical
  set f := S3.f l with hfdef
  have hOL : OnlyList l f := (S3.hf l).1.1
  have hLP : LaurentPrimitive f := (S3.hf l).2.2.1
  obtain ⟨a₀, ha₀⟩ := exists_arc_of_MM MM l
  obtain ⟨-, Y', ⟨hspan, hreg⟩, g, hg0, hsum, J, hJ, hdet, hJ2, hcoef, hint⟩ := hpol
  choose yb hyb using hreg
  have hJr : J.card = (omegaGen MM.T).rank := by rw [hJ, rank_chart]
  set N := J.card with hNdef
  have hN : N = ∑ s, 2 * ED.d s := by rw [hJr, ED.sum_d]
  -- the polar section in `Ω`
  set yh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (Y' a) with hyh
  set xh : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun a => φ (xsE a) with hxh
  obtain ⟨hyW, hylam⟩ := span_facts ED 𝒰 hU Y' hspan
  have hxW : xh ∈ Wsp MM.T := x_mem_Wsp MM.T
  set a : Fin ED.n → Ω m₁ m₂ m₃ := fun s => lamΩ ED s yh with ha
  set δ : Ω m₁ m₂ m₃ := φ (omJ MM.T J).det with hδ
  have hδ0 : δ ≠ 0 := (map_ne_zero _).2 hdet
  have hδ' : δ = (Matrix.of fun a b : J => κz (omegaGen MM.T a.1 b.1)).det := by
    rw [hδ, RingHom.map_det]; congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, omJ, κz_apply, iota_omega]
  set P : Polynomial (Ω m₁ m₂ m₃) := ∏ s, (Polynomial.X - Polynomial.C (a s)) ^ (2 * ED.d s) with hP
  -- step 1: `χ = δ · P`
  have hchi : (chiE MM.T Y' J).map φ = Polynomial.C δ * P := by
    apply Polynomial.funext
    intro μ
    have hw : (fun c => μ * xh c + (-1) * yh c) ∈ Wsp MM.T := by
      have : (fun c => μ * xh c + (-1) * yh c) = μ • xh + (-1 : Ω m₁ m₂ m₃) • yh := rfl
      rw [this]; exact (Wsp MM.T).add_mem ((Wsp MM.T).smul_mem _ hxW) ((Wsp MM.T).smul_mem _ hyW)
    have hf := factorΩ MM.T ED J hJr _ hw
    rw [← hδ'] at hf
    have hlam : ∀ s, lamΩ ED s (fun c => μ * xh c + (-1) * yh c) = μ - a s := by
      intro s; rw [lamΩ_lin, lamΩ_x]; simp [a]; ring
    simp only [hlam] at hf
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP, Polynomial.eval_prod]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hf, chiE, Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [contract, map_sum, map_mul, tauZ_map, ← zΩ_eq]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [xh, yh]; ring
  -- step 2: the roots
  have hcoefP : ∀ k, φ ((chiE MM.T Y' J).coeff k) = δ * P.coeff k := fun k => by
    rw [← Polynomial.coeff_map, hchi, Polynomial.coeff_C_mul]
  have hrefmap : ∀ k, ψ ((Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C g) ^ 2 :
      Polynomial (Kvt m₁ m₂ m₃)).coeff k) = (Polynomial.X ^ (N - 2) * (Polynomial.X - Polynomial.C (ψ g)) ^ 2 :
      Polynomial (Ω m₁ m₂ m₃)).coeff k := fun k => by
    rw [← Polynomial.coeff_map]; simp [Polynomial.map_mul, Polynomial.map_pow]
  have hsv : φ (svE : Kst m₁ m₂ m₃) = sΩ := rfl
  have hφexpr : ∀ e k, φ (svE ^ e * (chiE MM.T Y' J).coeff k / (omJ MM.T J).det) = sΩ ^ e * P.coeff k := by
    intro e k
    rw [map_div₀, map_mul, map_pow, hcoefP, hsv, ← hδ]
    field_simp
  have h1 : ∀ k ≤ N, val (sΩ ^ (N - k) * P.coeff k - (Polynomial.X ^ (N - 2) *
      (Polynomial.X - Polynomial.C (ψ g)) ^ 2 : Polynomial (Ω m₁ m₂ m₃)).coeff k) < 1 := by
    intro k hk
    have := (regRed_val (hcoef k hk)).2
    rwa [hφexpr, hrefmap] at this
  have h2 : ∀ k ≤ N, val (sΩ ^ 2 * P.coeff k) ≤ 1 := by
    intro k hk
    obtain ⟨g', hg'⟩ := hint k hk
    have := (regRed_val hg').1
    rwa [hφexpr] at this
  rw [hN] at h1 h2 hJ2
  obtain ⟨i₀, hdi, hsi, hoth⟩ := roots_polar V a ED.d hd val_s_lt (val_ψ_unit hg0) hJ2 h1 h2
  -- step 3: `i₀ ∈ Δ`, valuations
  have hgu : val (ψ g) = 1 := val_ψ_unit hg0
  have hsa : val (sΩ * a i₀) = 1 := by
    rw [← hgu]; exact Valuation.map_eq_of_sub_lt _ (by rw [hgu]; exact hsi)
  have ha0 : a i₀ ≠ 0 := by intro h; rw [h, mul_zero, map_zero] at hsa; exact zero_ne_one hsa
  have hiΔ : i₀ ∈ Δ := by
    by_contra hn
    apply ha0
    refine hylam i₀ fun U hU' => ?_
    by_contra hne
    have : i₀ ∈ ED.active 𝒰 := ⟨U, hU', hne⟩
    rw [hact] at this; exact hn (by simpa using this)
  have hm1 : mult i₀ = 1 := hone i₀ hiΔ
  have hva : 1 < val (a i₀) := by
    by_contra h; push_neg at h
    have : val (sΩ * a i₀) < 1 := by
      rw [map_mul]
      calc val (sΩ : Ω m₁ m₂ m₃) * val (a i₀) ≤ val (sΩ : Ω m₁ m₂ m₃) * 1 := mul_le_mul' le_rfl h
        _ < 1 := by rw [mul_one]; exact val_s_lt
    rw [hsa] at this; exact lt_irrefl _ this
  -- step 4: the sums of the reduction
  set ρ := rRespE MM.T S3.Rsp l with hρ
  have hρ0 : ρ ≠ 0 := rRespE_ne_zero _ _ _
  have hsumred : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b = ρ * g := by
    by_contra hne
    have h1 := (regRed_val (hsum l)).2
    have h2 : val (φ (usumE Y' l) -
        ψ (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b)) < 1 := by
      rw [usumE, map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Valuation.map_sum_lt _ one_ne_zero fun b _ => (regRed_val (hyb b)).2
    have h3 : val (ψ (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b - ρ * g)) < 1 := by
      have e : ψ (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b - ρ * g) =
          (φ (usumE Y' l) - ψ (ρ * g)) - (φ (usumE Y' l) -
            ψ (∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), yb b)) := by
        rw [map_sub]; ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
    rw [val_ψ_unit (sub_ne_zero.2 hne)] at h3; exact lt_irrefl _ h3
  -- step 5: `f(1, ·) = u^j B`, `u ∤ B`
  have hF0 : atOne f ≠ 0 := atOne_ne_zero hLP
  have hup : Prime (uPoly (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l) := prime_uL ha₀
  obtain ⟨j, B, hBnd, hFB⟩ := WfDvdMonoid.max_power_factor' hF0 hup.not_unit
  have hBπ : projL l B ≠ 0 := by
    intro h; apply hBnd; have := dvd_sub_proj l B; rwa [h, sub_zero] at this
  -- step 6: the reduction point and the polynomial in `c`
  set πL : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃ := fun b => algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (X (Sum.inl b) -
    (∑ b' ∈ Finset.univ.filter (fun b' : Idx m₁ m₂ m₃ => listOf b' = l), X (Sum.inl b')) * C (eVec l b))
    with hπL
  have hπsum : ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = l), πL b = 0 := by
    simp only [πL]
    rw [← map_sum (algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)), Finset.sum_sub_distrib, ← Finset.mul_sum, ← map_sum MvPolynomial.C, sum_eVec ha₀, C_1,
      mul_one, sub_self, map_zero]
  set Bc : Polynomial (Kvt m₁ m₂ m₃) :=
    aeval (fun b => Polynomial.C (πL b) + Polynomial.X * Polynomial.C (yb b)) B with hBcdef
  have hBeval : ∀ c' : Kvt m₁ m₂ m₃, Bc.eval c' = aeval (fun b => πL b + c' * yb b) B := by
    intro c'
    have := comp_aeval_apply (R := ℂ)
      ((Polynomial.aeval c').restrictScalars ℂ : Polynomial (Kvt m₁ m₂ m₃) →ₐ[ℂ] Kvt m₁ m₂ m₃)
      (f := fun b => Polynomial.C (πL b) + Polynomial.X * Polynomial.C (yb b)) B
    rw [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at this
    rw [this]; refine congrArg (fun G => aeval G B) ?_; funext b; simp; ring
  have hBc0 : Bc ≠ 0 := by
    intro h0
    have h1 := hBeval 0
    rw [h0, Polynomial.eval_zero] at h1
    simp only [zero_mul, add_zero] at h1
    have h2 : aeval πL B = algebraMap (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃) (rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3) (projL l B)) := by
      have := comp_aeval_apply (R := ℂ) ((IsScalarTower.toAlgHom ℂ (Rvt m₁ m₂ m₃) (Kvt m₁ m₂ m₃)).comp
        (rename (Sum.inl : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ ⊕ Fin 3)))
        (f := fun b => X b - uPoly l * C (eVec l b)) B
      rw [projL]
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at this
      rw [this]; refine congrArg (fun G => aeval G B) ?_; funext b
      simp [πL, uPoly, map_sum]
    rw [h2, eq_comm, IsFractionRing.to_map_eq_zero_iff] at h1
    exact hBπ (rename_injective _ Sum.inl_injective (by rw [h1, map_zero]))
  -- step 7: a generic `c ∈ ℂ`
  have hint_a : ∀ s, s ≠ i₀ → val (a s) ≤ 1 := hoth
  obtain ⟨c, hc0, hcBc, hcs⟩ := exists_good_c Bc hBc0 a i₀ hint_a
  -- step 8: `h = x + c Y'`
  set cK : Kst m₁ m₂ m₃ := algebraMap ℂ (Kst m₁ m₂ m₃) c with hcK
  have hφc : φ cK = algebraMap ℂ (Ω m₁ m₂ m₃) c :=
    (IsScalarTower.algebraMap_apply ℂ (Kst m₁ m₂ m₃) (Ω m₁ m₂ m₃) c).symm
  set w : Idx m₁ m₂ m₃ → Ω m₁ m₂ m₃ := fun b => 1 * xh b + φ cK * yh b with hw
  have hwW : w ∈ Wsp MM.T := by
    have : w = (1 : Ω m₁ m₂ m₃) • xh + φ cK • yh := rfl
    rw [this]; exact (Wsp MM.T).add_mem ((Wsp MM.T).smul_mem _ hxW) ((Wsp MM.T).smul_mem _ hyW)
  have hlamw : ∀ s, lamΩ ED s w = 1 + algebraMap ℂ (Ω m₁ m₂ m₃) c * a s := by
    intro s; rw [hw, lamΩ_lin, lamΩ_x, hφc, one_mul]
  have hprodw := prodΩ MM.T ED f mult hprod w hwW
  -- the left side is a unit
  set wb : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃ := fun b =>
    algebraMap _ _ (red0 (polarSubE (X (some b) : MvPolynomial (ZX m₁ m₂ m₃) ℂ))) +
      algebraMap ℂ (Kvt m₁ m₂ m₃) c * yb b with hwb
  have hz' : val (zΩ - ψ (1 : Kvt m₁ m₂ m₃)) < 1 := by
    have := poly_cong (polarSubE (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ))
    have hr : red0 (polarSubE (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ)) = 1 := by simp [polarSubE, red0]
    rw [hr, map_one] at this
    rw [zΩ_eq]; exact this
  have hw' : ∀ b, val (w b - ψ (wb b)) < 1 := by
    intro b
    have e : w b - ψ (wb b) = (φ (xsE b) - ψ (algebraMap _ _ (red0 (polarSubE
        (X (some b) : MvPolynomial (ZX m₁ m₂ m₃) ℂ))))) +
        algebraMap ℂ (Ω m₁ m₂ m₃) c * (φ (Y' b) - ψ (yb b)) := by
      simp only [hw, hwb, map_add, map_mul, ψ_C, hφc, xh, yh]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (poly_cong _) ?_)
    rw [map_mul, val_C _ hc0, one_mul]; exact (regRed_val (hyb b)).2
  have hcong := ev_cong f hz' hw'
  -- the reduction
  set wbL : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃ := fun b => πL b + algebraMap ℂ (Kvt m₁ m₂ m₃) c * yb b with hwbL
  have hΦ : aeval (fun o => Option.elim o (1 : Kvt m₁ m₂ m₃) wb) f =
      (algebraMap ℂ (Kvt m₁ m₂ m₃) c * (ρ * g)) ^ j * Bc.eval (algebraMap ℂ (Kvt m₁ m₂ m₃) c) := by
    rw [reduction_value l f hOL yb, hFB, map_mul, map_pow, hBeval, aeval_uPoly_red ha₀ yb, hsumred]
  have hΦ0 : aeval (fun o => Option.elim o (1 : Kvt m₁ m₂ m₃) wb) f ≠ 0 := by
    rw [hΦ]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero ?_ (mul_ne_zero hρ0 hg0))) hcBc
    exact (map_ne_zero _).2 hc0
  have hval_lhs : val (evΩ f zΩ w) = 1 := by
    rw [← val_ψ_unit hΦ0]; exact Valuation.map_eq_of_sub_lt _ (by rw [val_ψ_unit hΦ0]; exact hcong)
  -- the right side
  have hκf : κ (polyBar f) = φ (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE f)) := by
    rw [polyBar, κ_alg', φ_subVecE]
  rw [hκf] at hprodw
  have hfac : ∀ s ∈ Finset.univ, s ≠ i₀ → val (lamΩ ED s w ^ mult s) = 1 := by
    intro s _ hs
    rw [map_pow, hlamw]
    have hle : val (1 + algebraMap ℂ (Ω m₁ m₂ m₃) c * a s) ≤ 1 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (by rw [map_one]) ?_)
      rw [map_mul, val_C _ hc0, one_mul]; exact hint_a s hs
    rw [le_antisymm hle (hcs s hs), one_pow]
  have h0fac : val (lamΩ ED i₀ w ^ mult i₀) = val (a i₀) := by
    rw [hm1, pow_one, hlamw]
    have h1 : val (1 : Ω m₁ m₂ m₃) < val (algebraMap ℂ (Ω m₁ m₂ m₃) c * a i₀) := by
      rw [map_one, map_mul, val_C _ hc0, one_mul]; exact hva
    rw [Valuation.map_add_eq_of_lt_right _ h1, map_mul, val_C _ hc0, one_mul]
  have hprodval : val (∏ s, lamΩ ED s w ^ mult s) = val (a i₀) := by
    rw [map_prod, Finset.prod_eq_single i₀ (fun s hs h => hfac s hs h) (fun h => absurd (Finset.mem_univ _) h),
      h0fac]
  have hmain : val (φ (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE f))) * val (a i₀) = 1 := by
    rw [← hprodval, ← map_mul, ← hprodw, hval_lhs]
  have hvP : val (φ (algebraMap _ (Kst m₁ m₂ m₃) (polarSubE f))) = val (sΩ : Ω m₁ m₂ m₃) := by
    have ha0' : val (a i₀) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hva)
    rw [map_mul] at hsa
    exact mul_right_cancel₀ ha0' (hmain.trans hsa.symm)
  -- conclusion
  intro hdvd
  rw [ordSub_eq hOL] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  simp only [hq, map_mul, map_pow] at hvP
  have hq1 := val_poly q
  have hs1 := (val_s_lt : val (sΩ : Ω m₁ m₂ m₃) < 1)
  have hs0 : 0 < val (sΩ : Ω m₁ m₂ m₃) := (Valuation.pos_iff _).2 sΩ_ne
  have : val (sΩ : Ω m₁ m₂ m₃) ≤ val (sΩ : Ω m₁ m₂ m₃) * val (sΩ : Ω m₁ m₂ m₃) := by
    calc val (sΩ : Ω m₁ m₂ m₃) = val (sΩ : Ω m₁ m₂ m₃) ^ 2 * val (φ (algebraMap _ (Kst m₁ m₂ m₃) q)) := hvP.symm
      _ ≤ val (sΩ : Ω m₁ m₂ m₃) ^ 2 * 1 := mul_le_mul' le_rfl hq1
      _ = _ := by rw [mul_one, sq]
  have h2 : val (sΩ : Ω m₁ m₂ m₃) * val (sΩ : Ω m₁ m₂ m₃) < val (sΩ : Ω m₁ m₂ m₃) * 1 :=
    mul_lt_mul_of_pos_left hs1 hs0
  rw [mul_one] at h2
  exact absurd (lt_of_le_of_lt this h2) (lt_irrefl _)

end PV

end S3
