import P.QB.Q37Split
import P.QB.KernelLaurent
import P.QB.RootCount

/-!
# QB/Q36Count — the phase root counts of Q36 from generic extreme coefficients and simple roots

The phase `P_j(T) = F(ζ_j T^{Q/d}, X(T))`, shifted to a polynomial (`phPoly`: `T^{nN} P_j(T)` with the shift
`N`), is `rootPoly (Q/d) (rot ζ_j F)` of the shifted family, which is `gFam` on the shifted windows. So the quarter reduction's
`generic_low`, `generic_top` give nonzero extreme coefficients generically, and with simple nonzero roots the quarter reduction's
`card_nzRoots_eq` counts them: `U − L = (Q/d)·𝒲_d(F) = Q·W/d` when the digits are integers (`Q` a multiple of the
denominators, `d ∣ Q`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

open Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- rational endpoints: a common denominator -/
theorem exists_denom (T : Trio m₁ m₂ m₃) (hR : T.Rational) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q : ℕ, q₀ ∣ Q → ∀ v,
      (∃ n : ℤ, (Q : ℝ) * T.startOf v = n) ∧ ∃ n : ℤ, (Q : ℝ) * T.endOf v = n := by
  classical
  have hq : ∀ v : Idx m₁ m₂ m₃, ∃ q q' : ℚ, T.startOf v = q ∧ T.endOf v = q' := by
    obtain ⟨hA, hB, hC⟩ := hR
    intro v
    rcases v with i | i | i
    · obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ := hA i; exact ⟨q, q', hq, hq'⟩
    · obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ := hB i; exact ⟨q, q', hq, hq'⟩
    · obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ := hC i; exact ⟨q, q', hq, hq'⟩
  choose q q' hqv hqv' using hq
  have key : ∀ (r : ℚ) (Q : ℕ), r.den ∣ Q → ∃ n : ℤ, (Q : ℝ) * (r : ℝ) = n := by
    intro r Q hQ
    obtain ⟨k, rfl⟩ := hQ
    refine ⟨k * r.num, ?_⟩
    have h := Rat.mul_den_eq_num r
    have h' : ((r : ℝ) * (r.den : ℝ)) = (r.num : ℝ) := by exact_mod_cast h
    push_cast
    linear_combination (k : ℝ) * h'
  refine ⟨∏ v, (q v).den * (q' v).den, Finset.prod_pos fun v _ => Nat.mul_pos (q v).den_pos
    (q' v).den_pos, fun Q hQ v => ⟨?_, ?_⟩⟩
  · rw [hqv v]
    exact key _ _ (dvd_trans (dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem
      (fun v => (q v).den * (q' v).den) (Finset.mem_univ v))) hQ)
  · rw [hqv' v]
    exact key _ _ (dvd_trans (dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem
      (fun v => (q v).den * (q' v).den) (Finset.mem_univ v))) hQ)

/-- transport of `Generically` along an injective change of variables -/
lemma Generically.comap_inj {σ σ' : Type*} {e : σ' → σ} (he : Function.Injective e)
    {P : (σ' → ℂ) → Prop} (h : Generically (σ := σ') (K := ℂ) P) :
    Generically (σ := σ) (K := ℂ) fun ξ => P (ξ ∘ e) := by
  obtain ⟨p, hp, hP⟩ := h
  refine ⟨MvPolynomial.rename e p, fun h0 => hp ?_, fun ξ hξ => hP _ ?_⟩
  · exact MvPolynomial.rename_injective e he (by rw [h0, map_zero])
  · rwa [MvPolynomial.eval_rename] at hξ

/-- `Generically` for finitely many properties at once -/
lemma Generically.forall_fintype {σ ι : Type*} [Fintype ι] {P : ι → (σ → ℂ) → Prop}
    (h : ∀ i, Generically (σ := σ) (K := ℂ) (P i)) :
    Generically (σ := σ) (K := ℂ) fun ξ => ∀ i, P i ξ := by
  classical
  choose p hp hP using h
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.2 fun i _ => hp i, fun ξ hξ i => hP i ξ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hξ
  exact hξ i (Finset.mem_univ i)

lemma shiftFam_eq_gFam (T : Trio m₁ m₂ m₃) (Q : ℕ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) :
    shiftFam T Q (shiftN T Q) x =
      gFam (plN T Q (shiftN T Q)) (puN T Q (shiftN T Q)) (fun p => x p.1 ((p.2 : ℤ) - shiftN T Q)) := by
  funext a
  rw [shiftFam, gFam]
  refine Finset.sum_nbij' (fun u => (u + shiftN T Q).toNat) (fun n => (n : ℤ) - shiftN T Q) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_Icc.2 (window_of_coeff (by
      have := digit_shift_nonneg T Q hu
      rw [Int.toNat_of_nonneg (by omega)]; simpa using hu))
  · intro n hn
    exact mem_of_window (Finset.mem_Icc.1 hn)
  · intro u hu
    have := digit_shift_nonneg T Q hu
    show (((u + shiftN T Q).toNat : ℕ) : ℤ) - shiftN T Q = u
    rw [Int.toNat_of_nonneg (by omega)]; omega
  · intro n hn
    show ((n : ℤ) - shiftN T Q + shiftN T Q).toNat = n
    simp
  · intro u hu
    have := digit_shift_nonneg T Q hu
    have e : (((u + shiftN T Q).toNat : ℕ) : ℤ) - shiftN T Q = u := by
      rw [Int.toNat_of_nonneg (by omega)]; omega
    simp only [e]

lemma rot_monomial (ζ : ℂ) (c : ZX m₁ m₂ m₃ →₀ ℕ) (a : ℂ) :
    rot ζ (monomial c a) = monomial c (ζ ^ c none * a) := by
  refine MvPolynomial.funext fun x => ?_
  rw [rot, eval_aeval', eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim, map_mul, eval_C, eval_X]
  ring

lemma coeff_rot (ζ : ℂ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (c : ZX m₁ m₂ m₃ →₀ ℕ) :
    (rot ζ F).coeff c = ζ ^ c none * F.coeff c := by
  classical
  have hs : rot ζ F = ∑ v ∈ F.support, rot ζ (monomial v (F.coeff v)) := by
    conv_lhs => rw [F.as_sum]
    simp only [rot, map_sum]
  rw [hs]
  simp only [rot_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]
  · intro hc; rw [MvPolynomial.notMem_support_iff] at hc; simp [hc]

lemma support_rot {ζ : ℂ} (hζ : ζ ≠ 0) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) :
    (rot ζ F).support = F.support := by
  ext c
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_rot]
  exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero (pow_ne_zero _ hζ) h⟩

lemma zetaD_ne_zero (d : ℕ) (j : Fin d) : zetaD d j ≠ 0 := Complex.exp_ne_zero _

/-- the phase `P_j`, shifted to a polynomial: `T^{nN} F(ζ_j T^{Q/d}, X(T))` -/
def phPoly (T : Trio m₁ m₂ m₃) (Q d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (j : Fin d)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) : Polynomial ℂ :=
  rootPoly (Q / d) (rot (zetaD d j) F) (shiftFam T Q (shiftN T Q) x)

lemma eval_phPoly (T : Trio m₁ m₂ m₃) (Q d : ℕ) {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {nF : ℕ}
    (hF : ∀ c ∈ F.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = nF) (j : Fin d)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (phPoly T Q d F j x).eval t = (t ^ shiftN T Q) ^ nF * phaseVal T Q d F j x t := by
  rw [phPoly, rootPoly, polyEval_aeval, rot, eval_aeval', phaseVal, ← eval_smul_homog hF]
  refine congrArg (fun p => eval p F) (funext fun o => ?_)
  rcases o with _ | v
  · simp [zetaD]
  · simp [eval_shiftFam T Q x ht]

lemma sup'_affine {ι : Type*} {s : Finset ι} (H : s.Nonempty) (w : ι → ℕ) (h : ι → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hw : ∀ c ∈ s, (w c : ℝ) = α * h c + β) :
    ((s.sup' H w : ℕ) : ℝ) = α * s.sup' H h + β := by
  have hm : Monotone fun y : ℝ => α * y + β := fun a b hab => by nlinarith
  rw [Finset.apply_sup'_eq_sup'_comp H (Nat.cast : ℕ → ℝ) fun x y => Monotone.map_sup Nat.mono_cast x y,
    Finset.apply_sup'_eq_sup'_comp H (fun y : ℝ => α * y + β) fun x y => Monotone.map_sup hm x y]
  exact Finset.sup'_congr H rfl fun c hc => hw c hc

lemma inf'_affine {ι : Type*} {s : Finset ι} (H : s.Nonempty) (w : ι → ℕ) (h : ι → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hw : ∀ c ∈ s, (w c : ℝ) = α * h c + β) :
    ((s.inf' H w : ℕ) : ℝ) = α * s.inf' H h + β := by
  have hm : Monotone fun y : ℝ => α * y + β := fun a b hab => by nlinarith
  rw [Finset.apply_inf'_eq_inf'_comp H (Nat.cast : ℕ → ℝ) fun x y => Monotone.map_inf Nat.mono_cast x y,
    Finset.apply_inf'_eq_inf'_comp H (fun y : ℝ => α * y + β) fun x y => Monotone.map_inf hm x y]
  exact Finset.inf'_congr H rfl fun c hc => hw c hc

/-- the shifted window weights at integral digits -/
lemma wt_shift_eq (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hdQ : d ∣ Q) (p : Idx m₁ m₂ m₃ → ℝ)
    (P : Idx m₁ m₂ m₃ → ℕ) (hP : ∀ a, (P a : ℝ) = Q * p a + shiftN T Q)
    {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {nF : ℕ}
    (hF : ∀ c ∈ F.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = nF) {c : ZX m₁ m₂ m₃ →₀ ℕ}
    (hc : c ∈ F.support) :
    (wt (Q / d) P c : ℝ) = ((Q / d : ℕ) : ℝ) * monoWeight p d c + nF * shiftN T Q := by
  have hQd : ((Q / d : ℕ) : ℝ) * d = Q := by exact_mod_cast Nat.div_mul_cancel hdQ
  have hn : (∑ a, (c (some a) : ℝ)) = nF := by exact_mod_cast hF c hc
  rw [wt, monoWeight]
  push_cast
  simp only [hP]
  have : ∑ a, (c (some a) : ℝ) * (Q * p a + shiftN T Q) =
      Q * ∑ a, (c (some a) : ℝ) * p a + (∑ a, (c (some a) : ℝ)) * shiftN T Q := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this, hn, ← hQd]
  ring

lemma plN_cast (T : Trio m₁ m₂ m₃) {Q : ℕ} {a : Idx m₁ m₂ m₃} (hint : ∃ n : ℤ, (Q : ℝ) * T.startOf a = n) :
    (plN T Q (shiftN T Q) a : ℝ) = Q * T.startOf a + shiftN T Q := by
  obtain ⟨n, hn⟩ := hint
  have h1 := shiftN_ge T Q a
  rw [hn, Int.ceil_intCast] at h1
  rw [plN, hn, Int.ceil_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; ring

lemma puN_cast (T : Trio m₁ m₂ m₃) {Q : ℕ} {a : Idx m₁ m₂ m₃} (hint : ∃ n : ℤ, (Q : ℝ) * T.endOf a = n)
    (hint' : ∃ n : ℤ, (Q : ℝ) * T.startOf a = n) :
    (puN T Q (shiftN T Q) a : ℝ) = Q * T.endOf a + shiftN T Q := by
  obtain ⟨n, hn⟩ := hint
  obtain ⟨n', hn'⟩ := hint'
  have h1 := shiftN_ge T Q a
  rw [hn', Int.ceil_intCast] at h1
  have h2 : (n' : ℝ) ≤ n := by
    rw [← hn, ← hn']
    exact mul_le_mul_of_nonneg_left (startOf_le_endOf T a) (Nat.cast_nonneg Q)
  have h3 : n' ≤ n := by exact_mod_cast h2
  rw [puN, hn, Int.floor_intCast, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast; ring

/-- **the root count of a phase** from nonzero extreme coefficients and simple nonzero roots -/
theorem phase_count (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hdQ : d ∣ Q)
    (hint : ∀ a, (∃ n : ℤ, (Q : ℝ) * T.startOf a = n) ∧ ∃ n : ℤ, (Q : ℝ) * T.endOf a = n)
    {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {nF : ℕ}
    (hF : ∀ c ∈ F.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = nF) (hs : F.support.Nonempty)
    (j : Fin d) (x : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (hL : (phPoly T Q d F j x).coeff (F.support.inf' hs (wt (Q / d) (plN T Q (shiftN T Q)))) ≠ 0)
    (hU : (phPoly T Q d F j x).coeff (F.support.sup' hs (wt (Q / d) (puN T Q (shiftN T Q)))) ≠ 0)
    (hsimp : ∀ r ∈ nzRoots (phPoly T Q d F j x), (phPoly T Q d F j x).rootMultiplicity r = 1) :
    (phSet T Q d F j x).Finite ∧
      ((phSet T Q d F j x).ncard : ℝ) = ((Q / d : ℕ) : ℝ) * width T d F := by
  classical
  set P := phPoly T Q d F j x with hPdef
  set L := F.support.inf' hs (wt (Q / d) (plN T Q (shiftN T Q)))
  set U := F.support.sup' hs (wt (Q / d) (puN T Q (shiftN T Q)))
  have hP0 : P ≠ 0 := fun h => hL (by rw [h, Polynomial.coeff_zero])
  have hsupp := support_rot (zetaD_ne_zero d j) F
  have hwin : Win L U P := win_rootPoly (Q / d) (rot (zetaD d j) F) (shiftFam T Q (shiftN T Q) x)
    (plN T Q (shiftN T Q)) (puN T Q (shiftN T Q)) (fun c _ a _ => win_shiftFam T Q x a) L U
    (fun c hc => Finset.inf'_le _ (hsupp ▸ hc)) (fun c hc => Finset.le_sup' _ (hsupp ▸ hc))
  have hcard := card_nzRoots_eq hP0 (fun n hn => hwin.coeff hn) hL hU hsimp
  have hset : phSet T Q d F j x = ↑(nzRoots P) := by
    ext t
    simp only [phSet, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨ht, h0⟩
      simp only [nzRoots, Finset.mem_filter, Multiset.mem_toFinset]
      refine ⟨(Polynomial.mem_roots hP0).2 ?_, ht⟩
      rw [Polynomial.IsRoot, hPdef, eval_phPoly T Q d hF j x ht, h0, mul_zero]
    · intro h
      obtain ⟨-, h1, h2⟩ := mem_nzRoots h
      rw [hPdef, eval_phPoly T Q d hF j x h2] at h1
      exact ⟨h2, (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ h2))⟩
  refine ⟨hset ▸ Finset.finite_toSet _, ?_⟩
  rw [hset, Set.ncard_coe_finset, hcard]
  have hLU : L ≤ U := (hwin.coeff hL).2
  rw [Nat.cast_sub hLU]
  have hα : (0 : ℝ) ≤ ((Q / d : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [sup'_affine hs _ (monoWeight T.endOf d) hα fun c hc =>
      wt_shift_eq T hdQ T.endOf _ (fun a => puN_cast T (hint a).2 (hint a).1) hF hc,
    inf'_affine hs _ (monoWeight T.startOf d) hα fun c hc =>
      wt_shift_eq T hdQ T.startOf _ (fun a => plN_cast T (hint a).1) hF hc,
    width, dif_pos hs]
  ring

/-- **nonzero extreme coefficients of the phases, generically** -/
theorem phase_extremes (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hQd : 0 < Q / d)
    (hle : ∀ a, plN T Q (shiftN T Q) a ≤ puN T Q (shiftN T Q) a)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hs : F.support.Nonempty) (j : Fin d) :
    Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      (phPoly T Q d F j fun a u => ξ (a, u)).coeff
          (F.support.inf' hs (wt (Q / d) (plN T Q (shiftN T Q)))) ≠ 0 ∧
      (phPoly T Q d F j fun a u => ξ (a, u)).coeff
          (F.support.sup' hs (wt (Q / d) (puN T Q (shiftN T Q)))) ≠ 0 := by
  have hsupp := support_rot (zetaD_ne_zero d j) F
  obtain ⟨cL, hcL, hcL'⟩ := Finset.exists_mem_eq_inf' hs (wt (Q / d) (plN T Q (shiftN T Q)))
  obtain ⟨cU, hcU, hcU'⟩ := Finset.exists_mem_eq_sup' hs (wt (Q / d) (puN T Q (shiftN T Q)))
  have gl := generic_low hQd (rot (zetaD d j) F) _ _ hle
    (fun c hc => Finset.inf'_le _ (hsupp ▸ hc)) ⟨cL, hsupp ▸ hcL, hcL'.symm⟩
  have gu := generic_top hQd (rot (zetaD d j) F) _ _ hle
    (fun c hc => Finset.le_sup' _ (hsupp ▸ hc)) ⟨cU, hsupp ▸ hcU, hcU'.symm⟩
  have he : Function.Injective fun p : Idx m₁ m₂ m₃ × ℕ => (p.1, (p.2 : ℤ) - shiftN T Q) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by exact_mod_cast (show (p.2 : ℤ) = q.2 by omega))
  refine (Generically.comap_inj he (gl.and gu)).mono fun ξ h => ?_
  have hfam : shiftFam T Q (shiftN T Q) (fun a u => ξ (a, u)) =
      gFam (plN T Q (shiftN T Q)) (puN T Q (shiftN T Q))
        (ξ ∘ fun p : Idx m₁ m₂ m₃ × ℕ => (p.1, (p.2 : ℤ) - shiftN T Q)) :=
    shiftFam_eq_gFam T Q _
  simp only [phPoly, hfam]
  exact h

end Circle.QB
