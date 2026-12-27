import P.QE2.UnmarkedAux
import P.QE2.Counts2

/-!
# QE2/Unmarked — **Block (C)**: near any start, for any list-local generic `G`, a point of the incidence with `G`,
marked points off the grid, generic rank `2r`, and maximal rank + tangency at every unmarked root

Paper: `lem:w3-incidence`(a) and the proof of `thm:w3-roots`, w3-roots.tex l.152–157. Proof: the quarter windows are
shifted to nonnegative exponents; the generic condition of list `l` is `G` together with: more than `Q/4` nonzero
roots (named input, from `Q37Generic`), `P(ζ) ≠ 0` at the `Q`-th roots of unity, and, phase by phase, no root on the
exceptional cone `g = 0` of the cylinder (root avoidance for the irreducible phases, `phase_not_dvd`); then the
general B5.8 core (`rankPoint_coreT`) and the field `tangency`.
-/

open MvPolynomial Finset Matrix

noncomputable section

namespace Circle.QE2

open Circle Circle.S5 Circle.S5c Circle.QB Circle.QE Circle.S45

variable {m₁ m₂ m₃ : ℕ}

/-- the root derivative in the two coordinate systems (at a start value in `ker u_j`) -/
theorem rootDer_shift (T : Trio m₁ m₂ m₃) (Q : ℕ) (N : ℤ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) {m : ℕ}
    (ξs : Fin m → ℂ) (s : Fin m) (hs0 : ξs s ≠ 0) (hsQ : ξs s ^ Q = 1) (hsN : ξs s ^ N = 1)
    (hlo : ∀ a, 0 ≤ loW T Q a + N) (j : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : atOne f = uPoly j * B)
    (hv : listSum j (evalArr T Q (fun a u => ξ0 a (u + N)) (ξs s)) = 0) :
    rootDer (fun a => loW T Q a + N) (fun a => hiW T Q a + N) Q f ξs ξ0 s =
      qRootDer T Q f (fun a u => ξ0 a (u + N)) (ξs s) := by
  have hval := evalArr_shift T Q N ξ0 _ hs0 hsN hlo
  simp only [rootDer, basePt]
  rw [← hval]
  simp only [deriv_shift T Q N ξ0 _ hs0 hsN hlo, mul_add, Finset.sum_add_distrib]
  have hz : ∑ a, evalZX (ξs s ^ Q, evalArr T Q (fun a u => ξ0 a (u + N)) (ξs s))
      (MvPolynomial.pderiv (some a) f) *
      ((N : ℂ) * (ξs s)⁻¹ * evalArr T Q (fun a u => ξ0 a (u + N)) (ξs s) a) = 0 := by
    have := sum_pderiv_pert j f B hB (evalArr T Q (fun a u => ξ0 a (u + N)) (ξs s)) hv
      (fun a => (N : ℂ) * (ξs s)⁻¹ * evalArr T Q (fun a u => ξ0 a (u + N)) (ξs s) a)
    rw [hsQ, this]
    have hl : listSum j (fun a => (N : ℂ) * (ξs s)⁻¹ * evalArr T Q (fun a u => ξ0 a (u + N)) (ξs s) a) = 0 := by
      have : (fun a => (N : ℂ) * (ξs s)⁻¹ * evalArr T Q (fun a u => ξ0 a (u + N)) (ξs s) a) =
          ((N : ℂ) * (ξs s)⁻¹) • evalArr T Q (fun a u => ξ0 a (u + N)) (ξs s) := by
        funext a; simp [Pi.smul_apply, smul_eq_mul]
      rw [this, map_smul, hv, smul_zero]
    rw [hl, mul_zero]
  rw [hz, add_zero]
  rfl

theorem blockUnmarked : BlockUnmarked := by
  intro m₁ m₂ m₃ QM S3 l hW d F hCD h1 hfi htang
  classical
  obtain ⟨hd, hF1, -, hF3, hF4, h7, -⟩ := hCD
  obtain ⟨hc₁, hc₂, hc₃⟩ := QM.counts
  have hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l := by
    intro l; fin_cases l
    · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
  have hOnly : ∀ l, OnlyList l (S3.f l) := fun l => (S3.hf l).1.1
  have hfirr : Irreducible (S3.f l) := (S3.hf l).2.1
  have hfz : ¬ X none ∣ S3.f l := (S3.hf l).2.2.1.1
  have hfhom : ∀ l, HomogX (S3.f l) := fun l => (S3.hf l).2.2.2
  obtain ⟨g, hgO, hgH, hfg, hgcyl⟩ := cylinderT QM.T S3 l ⟨by omega, by omega, by omega⟩ h1
  obtain ⟨Qi, hQi⟩ := quarter_interp QM
  refine ⟨Qi, fun Q hgr h4d hQ hirrQ hroots B hB x0 hst ε' hε' G hG hloc => ?_⟩
  obtain ⟨hlo, hle, hint⟩ := hQi Q hgr hQ
  have hQpos := hgr.1
  have : NeZero Q := ⟨hQpos.ne'⟩
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have hQd : 0 < Q / d := Nat.div_pos (Nat.le_of_dvd hQpos hdQ) hd
  set R := Q / 4 with hR
  set N : ℤ := ((Q * shiftK QM.T : ℕ) : ℤ) with hN
  set lo' : Idx m₁ m₂ m₃ → ℤ := fun a => loW QM.T Q a + N with hlo'def
  set hi' : Idx m₁ m₂ m₃ → ℤ := fun a => hiW QM.T Q a + N with hhi'def
  have hlo' : ∀ a, 0 ≤ lo' a := hlo
  have hwin : ∀ a, lo' a ≤ hi' a := fun a => by simp only [lo', hi']; linarith [hle a]
  set ξ0' : Idx m₁ m₂ m₃ → ℤ → ℂ := fun a u => x0 a (u - N) with hξ0'
  have hx0 : (fun a u => ξ0' a (u + N)) = x0 := by funext a u; simp [ξ0']
  have hgpZ : gpZ Q R = gp Q := funext fun s => (gp_eq Q s).symm
  have htN : ∀ s, gpZ Q R s ^ N = 1 := by
    intro s
    rw [hN, Nat.cast_mul, _root_.zpow_mul, zpow_natCast, zpow_natCast, gpZ_pow Q R s, one_pow]
  have hev0 : ∀ s, evalFamily (digitFamily lo' hi' ξ0') (gpZ Q R s) = evalArr QM.T Q x0 (gp Q s) := by
    intro s; rw [gp_eq, ← hx0]; exact (evalArr_shift QM.T Q N ξ0' _ (gpZ_ne_zero Q R s) (htN s) hlo).symm
  have hI1 : ∀ l s, listSum l (evalFamily (digitFamily lo' hi' ξ0') (gpZ Q R s)) = 0 := fun l s => by
    rw [hev0]; exact hst.usum l s
  have hI2 : ∀ l s, MvPolynomial.eval (evalFamily (digitFamily lo' hi' ξ0') (gpZ Q R s)) (B l) ≠ 0 :=
    fun l s => by rw [hev0]; exact hst.bne l s
  have hI3 : ∀ l s, rootDer lo' hi' Q (S3.f l) (gpZ Q R) ξ0' s ≠ 0 := by
    intro j s
    rw [rootDer_shift QM.T Q N ξ0' (gpZ Q R) s (gpZ_ne_zero Q R s) (gpZ_pow Q R s) (htN s) hlo j
      (S3.f j) (B j) (hB j) (by rw [hx0, ← gp_eq]; exact hst.usum j s), hx0, ← gp_eq]
    exact hst.der j s
  -- the generic condition of list `l`
  let sh : Idx m₁ m₂ m₃ × ℤ → Idx m₁ m₂ m₃ × ℤ := fun p => (p.1, p.2 + N)
  have hsh : Function.Injective sh := fun p q h => by
    simp only [sh, Prod.mk.injEq] at h; exact Prod.ext h.1 (by linarith [h.2])
  let Pol : (Idx m₁ m₂ m₃ × ℤ → ℂ) → Polynomial ℂ := fun ξ =>
    rootPoly Q (S3.f l) (digitFamily lo' hi' (fun a u => ξ (a, u)))
  let Ph : Fin d → (Idx m₁ m₂ m₃ × ℤ → ℂ) → Polynomial ℂ := fun j ξ =>
    rootPoly (Q / d) (rot (zetaD d j) F) (digitFamily lo' hi' (fun a u => ξ (a, u)))
  let Good : (Idx m₁ m₂ m₃ × ℤ → ℂ) → Prop := fun ξ =>
    G (ξ ∘ sh) ∧
    (∃ S : Finset ℂ, Q / 4 < S.card ∧ ∀ t ∈ S, t ≠ 0 ∧ evalAt QM.T Q (fun a u => ξ (a, u + N)) t (S3.f l) = 0) ∧
    (∀ ζ' : ℂ, ζ' ^ Q = 1 → (Pol ξ).eval ζ' ≠ 0) ∧
    (∀ j : Fin d, ∀ r ∈ nzRoots (Ph j ξ),
      evalZX (r ^ (Q / d), evalFamily (digitFamily lo' hi' (fun a u => ξ (a, u))) r) (coverSubst d g) ≠ 0)
  have hζ : ∀ j : Fin d, zetaD d j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hgen : Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) Good := by
    have h0 := ((Generically.comap_inj hsh hG).and (Generically.comap_inj hsh hroots)).and
      ((generically_finset ((Polynomial.nthRoots Q (1 : ℂ)).toFinset) _ fun ζ' hζ' =>
        generic_eval_ne Q hQpos lo' hi' hwin (S3.f l) (atOne_ne_zero l (hne l) _ (hfi l)) ζ'
          ((Polynomial.mem_nthRoots hQpos).mp (Multiset.mem_toFinset.mp hζ'))).and
        (generically_finset Finset.univ _ fun j _ =>
          root_avoid' hQd lo' hi' (rot (zetaD d j) F) (coverSubst d g) (hirrQ j)
            (not_X_dvd_rot (hζ j) hF3.1) (homogX_rot (hζ j) hF4) (homogX_coverSubst hd hgH)
            (fun c _ a _ => ⟨hlo' a, hwin a⟩) (fun c _ a _ => ⟨hlo' a, hwin a⟩)
            (phase_not_dvd hd h7 hfirr hfz hfg j)))
    refine h0.mono ?_
    rintro ξ ⟨⟨hG1, hR1⟩, hU1, hA1⟩
    refine ⟨hG1, hR1, fun ζ' hζ' => hU1 ζ' (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hQpos).mpr hζ')),
      fun j r hr => hA1 j (Finset.mem_univ j) r hr⟩
  have hfamc : ∀ ξ ξ' : Idx m₁ m₂ m₃ × ℤ → ℂ, (∀ a u, listOf a = l → ξ (a, u) = ξ' (a, u)) →
      ∀ a, listOf a = l → digitFamily lo' hi' (fun a u => ξ (a, u)) a = digitFamily lo' hi' (fun a u => ξ' (a, u)) a :=
    fun ξ ξ' h a ha => by simp only [digitFamily, h a _ ha]
  have hLoc : ∀ ξ ξ' : Idx m₁ m₂ m₃ × ℤ → ℂ, (∀ a u, listOf a = l → ξ (a, u) = ξ' (a, u)) → Good ξ → Good ξ' := by
    rintro ξ ξ' h ⟨hG1, ⟨S, hS, hS'⟩, hU1, hA1⟩
    refine ⟨hloc _ _ (fun v u hv => h v (u + N) hv) hG1, ⟨S, hS, fun t ht => ⟨(hS' t ht).1, ?_⟩⟩, ?_, ?_⟩
    · rw [← evalAt_congr (hOnly l) (fun v u hv => h v (u + N) hv)]; exact (hS' t ht).2
    · intro ζ' hζ'
      have : Pol ξ' = Pol ξ := (rootPoly_congr (hOnly l) Q (hfamc ξ ξ' h)).symm
      rw [this]; exact hU1 ζ' hζ'
    · intro j r hr
      have hP : Ph j ξ' = Ph j ξ :=
        (rootPoly_congr (onlyList_rot (hζ j) hF1) (Q / d) (hfamc ξ ξ' h)).symm
      rw [hP] at hr
      rw [← evalZX_congr_list (onlyList_coverSubst hd hgO) _ (fun a ha => by
        simp only [evalFamily]; first | rw [hfamc ξ ξ' h a ha] | rw [← hfamc ξ ξ' h a ha])]
      exact hA1 j r hr
  have hGood : ∀ ξ, Good ξ →
      (∀ r ∈ nzRoots (Pol ξ), evalZX (r ^ Q, evalFamily (digitFamily lo' hi' (fun a u => ξ (a, u))) r) g ≠ 0) ∧
      ∀ ζ' : ℂ, ζ' ^ Q = 1 → (Pol ξ).eval ζ' ≠ 0 := by
    rintro ξ ⟨-, -, hU1, hA1⟩
    refine ⟨fun r hr => ?_, hU1⟩
    obtain ⟨c, r₁, r₂, hc, hcov⟩ := cover_eval h7
    set X := digitFamily lo' hi' (fun a u => ξ (a, u))
    have hr0 : r ≠ 0 := (Finset.mem_filter.mp hr).2
    have hrr := Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)
    have hPne : Pol ξ ≠ 0 := hrr.1
    have hwd : ∀ t : ℂ, (t ^ (Q / d)) ^ d = t ^ Q := fun t => by rw [← pow_mul, Nat.div_mul_cancel hdQ]
    -- `r` is a root of a phase
    have hroot : evalZX ((r ^ (Q / d)) ^ d, evalFamily X r) (S3.f l) = 0 := by
      rw [hwd, ← S5.eval_rootPoly]; exact hrr.2
    have hprod := hcov (r ^ (Q / d)) (evalFamily X r)
    rw [hroot, mul_zero] at hprod
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hprod.symm).resolve_left
      (mul_ne_zero hc (pow_ne_zero _ (pow_ne_zero _ hr0))))
    -- the phase polynomial is nonzero
    have hPj : Ph j ξ ≠ 0 := by
      intro h0
      apply hPne
      refine Polynomial.eq_zero_of_infinite_isRoot _
        ((Set.infinite_univ.diff (Set.finite_singleton (0 : ℂ))).mono fun t ht => ?_)
      have ht0 : t ≠ 0 := fun h => ht.2 h
      have hph : evalZX (zetaD d j * t ^ (Q / d), evalFamily X t) F = 0 := by
        have := congrArg (Polynomial.eval t) h0
        rw [Polynomial.eval_zero] at this
        show evalZX _ F = 0
        rw [← this]
        show _ = (Ph j ξ).eval t
        rw [S5.eval_rootPoly, evalZX_rot]
      have hpr := hcov (t ^ (Q / d)) (evalFamily X t)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hph, mul_zero, hwd] at hpr
      show (Pol ξ).eval t = 0
      rw [S5.eval_rootPoly]
      exact (mul_eq_zero.mp hpr).resolve_left (pow_ne_zero _ (pow_ne_zero _ ht0))
    have hrj : r ∈ nzRoots (Ph j ξ) := by
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hPj, ?_⟩), hr0⟩
      show (Ph j ξ).eval r = 0
      rw [S5.eval_rootPoly, evalZX_rot]; exact hj
    have := hA1 j r hrj
    rwa [evalZX_coverSubst, hwd] at this
  -- the core
  have hξinj : Function.Injective (gpZ Q R) := by rw [hgpZ]; exact gp_injective Q hQpos
  obtain ⟨t, ξf, hsys, ht, hξc, hoff, htinj, htn, hgood, hrank⟩ := rankPoint_coreT QM.T S3.f l Q
    (gpZ Q R) ξ0' lo' hi' hlo' hwin hOnly B hB (gpZ_pow Q R) (gpZ_ne_zero Q R) hξinj hI1 hI2 hI3 hint g hgO
    (fun z x hz _ hgz => hgcyl z x hz hgz) Good hgen hLoc hGood hne ε' hε'
  set x : Idx m₁ m₂ m₃ → ℤ → ℂ := fun a u => ξf a (u + N) with hxdef
  have hscal : ∀ t' : ℂ, t' ≠ 0 → evalArr QM.T Q x t' =
      (t' ^ N)⁻¹ • evalFamily (digitFamily lo' hi' ξf) t' := fun t' ht' =>
    evalArr_shift' QM.T Q N ξf t' ht' hlo
  have hc0 : ∀ t' : ℂ, t' ≠ 0 → (t' ^ N)⁻¹ ≠ 0 := fun t' ht' => inv_ne_zero (zpow_ne_zero _ ht')
  obtain ⟨hG1, ⟨S, hScard, hS⟩, hU1, -⟩ := hgood
  have hPne : rootPoly Q (S3.f l) (digitFamily lo' hi' ξf) ≠ 0 := by
    intro h0
    have := hU1 1 (one_pow Q)
    exact this (by simp only [Pol]; rw [show (fun a u => ξf a u) = ξf from rfl, h0, Polynomial.eval_zero])
  -- the unmarked roots
  have hunm : ∀ t' : ℂ, t' ≠ 0 → evalAt QM.T Q x t' (S3.f l) = 0 → t' ∉ Set.range t →
      (omegaAt QM.T (t' ^ Q) (evalArr QM.T Q x t')).rank = twoR QM.T ∧
      ∀ h : Idx m₁ m₂ m₃ → ℂ, omegaAt QM.T (t' ^ Q) (evalArr QM.T Q x t') *ᵥ h = 0 →
        ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
          evalAt QM.T Q x t' (pderiv (some v) (S3.f l)) * h v = 0 := by
    intro t' ht' hf0 hnot
    have hf0' : evalZX (t' ^ Q, evalFamily (digitFamily lo' hi' ξf) t') (S3.f l) = 0 := by
      have : evalZX (t' ^ Q, evalArr QM.T Q x t') (S3.f l) = 0 := hf0
      rwa [hscal t' ht', evalZX_smul_zero_iff (hfhom l) _ (hc0 t' ht')] at this
    have hmem : t' ∈ nzRoots (rootPoly Q (S3.f l) (digitFamily lo' hi' ξf)) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr
        ⟨hPne, by rw [Polynomial.IsRoot, S5.eval_rootPoly]; exact hf0'⟩), ht'⟩
    have hr := hrank t' hmem (fun s h => hnot ⟨s, h.symm⟩)
    have hr' : (omegaAt QM.T (t' ^ Q) (evalArr QM.T Q x t')).rank = twoR QM.T := by
      rw [hscal t' ht', rank_omegaAt_smul _ _ (hc0 t' ht')]; exact hr
    exact ⟨hr', fun h hh => htang l (t' ^ Q) (pow_ne_zero _ ht') _ hf0 hr' h hh⟩
  refine ⟨x, t, ⟨fun n => ?_, fun v u _ => ?_⟩, fun n i => ?_, hoff, hG1, ?_, hunm⟩
  · rw [← hgpZ]; exact ht n
  · show ‖ξf v (u + N) - x0 v u‖ < ε'
    have := hξc v (u + N)
    rwa [show ξ0' v (u + N) = x0 v u by simp [ξ0']] at this
  · show evalZX (t n ^ Q, evalArr QM.T Q x (t n)) (S3.f i) = 0
    rw [hscal _ (htn n), evalZX_smul_zero_iff (hfhom i) _ (hc0 _ (htn n))]
    exact hsys i n
  · -- an unmarked root exists: more than `Q/4` roots, `Q/4` marked points
    have hcard : (Finset.univ.image t).card < S.card :=
      lt_of_le_of_lt (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])) hScard
    obtain ⟨t₀, ht₀S, ht₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨h00, hf00⟩ := hS t₀ ht₀S
    refine ⟨t₀, h00, (hunm t₀ h00 hf00 fun ⟨n, hn⟩ => ht₀ ?_).1⟩
    exact Finset.mem_image.mpr ⟨n, Finset.mem_univ n, hn⟩

end Circle.QE2
