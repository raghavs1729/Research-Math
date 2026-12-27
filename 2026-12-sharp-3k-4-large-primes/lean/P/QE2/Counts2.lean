import P.QE2.Counts1
import P.QE2.Near
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# QE2/Counts2 — **Block (D)** (`lem:w3-incidence`(c)): near a phase-generic start every point of the incidence has
distinct nonzero marked points, exactly `Q/(4d)` of them in each phase, and independent marked rows

Rows: at the start the row of `J_{X_l}` at `ξ` is `B(X(ξ)) Σ ξ^u c_u` (`pderiv_at_one`), so suitable `c^{(k)}`
(interpolation on the trimmed digits) give the identity matrix; nearby the matrix stays diagonally dominant
(Gershgorin). Phases: the other factors do not vanish at the start (`phaseVal_grid`), hence nearby.
-/

open MvPolynomial Finset Matrix

noncomputable section

namespace Circle.QE2

open Circle Circle.S5 Circle.S5c Circle.QB Circle.QE

variable {m₁ m₂ m₃ : ℕ}

theorem continuous_evalPt (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (φ : ℂ → ℂ) (hφ : Continuous φ) :
    Continuous (fun p : ℂ × (Idx m₁ m₂ m₃ → ℂ) => eval (fun o => Option.elim o (φ p.1) p.2) g) := by
  refine (MvPolynomial.continuous_eval g).comp (continuous_pi fun o => ?_)
  rcases o with _ | a
  · exact hφ.comp continuous_fst
  · exact (continuous_apply a).comp continuous_snd

/-- the row function `(t, X) ↦ Σ_p ∂_{a_p} f(t^Q, X) t^{u_p} c_p` -/
def rowFun (T : Trio m₁ m₂ m₃) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3) (c : DV T Q l)
    (p : ℂ × (Idx m₁ m₂ m₃ → ℂ)) : ℂ :=
  ∑ q : digIdx T Q l, eval (fun o => Option.elim o (p.1 ^ Q) p.2) (pderiv (some q.1.1) f) * p.1 ^ q.1.2 * c q

theorem rowAt_eq_rowFun (T : Trio m₁ m₂ m₃) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ) (c : DV T Q l) :
    rowAt T Q f l x t c = rowFun T Q f l c (t, evalArr T Q x t) := by
  rw [rowAt_apply]; rfl

theorem continuousAt_rowFun (T : Trio m₁ m₂ m₃) (Q : ℕ) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (c : DV T Q l) (p0 : ℂ × (Idx m₁ m₂ m₃ → ℂ)) (h0 : p0.1 ≠ 0) : ContinuousAt (rowFun T Q f l c) p0 := by
  unfold rowFun
  refine tendsto_finsetSum _ fun q _ => ?_
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) continuousAt_const
  · exact (continuous_evalPt _ (fun t => t ^ Q) (continuous_pow Q)).continuousAt
  · exact (continuousAt_zpow₀ _ _ (Or.inl h0)).comp continuous_fst.continuousAt

theorem kidx_inj_left (d : ℕ) (hd : 0 < d) (n : ℕ) : Function.Injective fun j : Fin d => kidx d hd j n := by
  intro j j' h
  have h1 : (n + 1 + (j : ℕ)) % d = (n + 1 + (j' : ℕ)) % d := by
    have := congrArg Fin.val h
    simp only [kidx] at this
    rw [show n + 1 + (j : ℕ) = (j : ℕ) + n + 1 by ring, show n + 1 + (j' : ℕ) = (j' : ℕ) + n + 1 by ring]
    exact this
  have h2 : (j : ℕ) ≡ j' [MOD d] := Nat.ModEq.add_left_cancel' _ h1
  exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at h2; exact h2)

theorem card_kidx' (d M R : ℕ) (hd : 0 < d) (hR : R = M * d) (j k0 : Fin d) :
    (Finset.univ.filter (fun n : Fin R => kidx d hd j n = k0)).card = M := by
  subst hR; exact card_kidx d M hd j k0

theorem gp_injective (Q : ℕ) (hQ : 0 < Q) : Function.Injective (gp Q) := by
  haveI : NeZero Q := ⟨hQ.ne'⟩
  intro n n' h
  rw [gp_eq, gp_eq, gpZ, gpZ] at h
  have hn : (n : ℕ) + 1 < Q := by have := n.2; omega
  have hn' : (n' : ℕ) + 1 < Q := by have := n'.2; omega
  have := (zeta_isPrimitiveRoot Q).pow_inj hn hn' h
  exact Fin.ext (by omega)

theorem gp_ne_zero (Q : ℕ) (hQ : 0 < Q) (n : Fin (Q / 4)) : gp Q n ≠ 0 := by
  haveI : NeZero Q := ⟨hQ.ne'⟩
  rw [gp_eq]; exact gpZ_ne_zero Q _ n

theorem gp_pow (Q : ℕ) (hQ : 0 < Q) (n : Fin (Q / 4)) : gp Q n ^ Q = 1 := by
  haveI : NeZero Q := ⟨hQ.ne'⟩
  rw [gp_eq]; exact gpZ_pow Q _ n

/-- **target rows**: every vector of values `Σ_p c_p ξ_s^{u_p}` at the grid points is attained -/
theorem rows_target (QM : QuarterModel m₁ m₂ m₃) :
    ∃ Q₀ : ℕ, ∀ Q, QGrid QM.T Q → Q₀ ≤ Q → ∀ (l : Fin 3) (g : Fin (Q / 4) → ℂ), ∃ c : DV QM.T Q l,
      ∀ s, ∑ p : digIdx QM.T Q l, c p * gp Q s ^ p.1.2 = g s := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := quarter_interp QM
  refine ⟨Q₀, fun Q hgr hQ l g => ?_⟩
  obtain ⟨hlo, hle, hint⟩ := hQ₀ Q hgr hQ
  have hQpos := hgr.1
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  set N : ℤ := ((Q * shiftK QM.T : ℕ) : ℤ)
  obtain ⟨Rp, hR0, hRw, hRv⟩ := hint l g
  set ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ := fun a u => (Rp a).coeff u.toNat
  refine ⟨fun p => ξ0 p.1.1 (p.1.2 + N), fun s => ?_⟩
  have htN : gpZ Q (Q / 4) s ^ N = 1 := by
    simp only [N]; rw [Nat.cast_mul, _root_.zpow_mul, zpow_natCast, zpow_natCast, gpZ_pow, one_pow]
  have hsh := evalArr_shift QM.T Q N ξ0 _ (gpZ_ne_zero Q _ s) htN hlo
  have hdf : digitFamily (fun a => loW QM.T Q a + N) (fun a => hiW QM.T Q a + N) ξ0 = Rp :=
    digitFamily_of_poly _ _ Rp fun a _ => ⟨hlo a, fun n hn => ⟨(hRw a n hn).1, by linarith [(hRw a n hn).2]⟩⟩
  rw [hdf] at hsh
  rw [← hRv s, Finset.sum_coe_sort (digIdx QM.T Q l) (fun p => ξ0 p.1 (p.2 + N) * gp Q s ^ p.2), digIdx,
    Finset.sum_sigma, gp_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrFun hsh a
  simp only [evalArr, evalFamily] at this
  exact this

theorem blockCounts : BlockCounts := by
  intro m₁ m₂ m₃ QM S3 l d F hCD hfi
  classical
  obtain ⟨hd, hF1, -, -, -, h7, -⟩ := hCD
  obtain ⟨hc₁, hc₂, hc₃⟩ := QM.counts
  have hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l := by
    intro l; fin_cases l
    · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
  choose B0 hB0 hB0u using hfi
  obtain ⟨k0, hk0⟩ := exists_k0 (hne l) hF1 h7 (B0 l) (hB0 l) (hB0u l)
  set gk : Fin d → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun k => atOne (rot (zetaD d k) F)
  refine ⟨∏ k ∈ Finset.univ.erase k0, gk k,
    EGeneric.prod _ _ (fun k hk => hk0 k (Finset.mem_erase.mp hk).1), ?_⟩
  obtain ⟨Qt, hQt⟩ := rows_target QM
  refine ⟨Qt, fun Q hgr h4d hQ B hB x0 hst hq => ?_⟩
  have hQpos := hgr.1
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  set R := Q / 4 with hRdef
  have hRM : R = Q / (4 * d) * d := by
    obtain ⟨e, he⟩ := h4d
    have e1 : 4 * d * e / 4 = d * e := by rw [mul_assoc]; exact Nat.mul_div_cancel_left _ (by norm_num)
    have e2 : 4 * d * e / (4 * d) = e := Nat.mul_div_cancel_left _ (by omega)
    rw [hRdef, he, e1, e2]; ring
  -- the phases at the start
  have hph0 : ∀ (n : Fin R) (j : Fin d), kidx d hd j n ≠ k0 → phaseVal QM.T Q d F j x0 (gp Q n) ≠ 0 := by
    intro n j hj h0
    rw [phaseVal_grid QM.T Q d hd hdQ] at h0
    apply hq n
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) h0
  -- the rows at the start
  have hX0 : ∀ n : Fin R, eval (evalArr QM.T Q x0 (gp Q n)) (B l) ≠ 0 := fun n => hst.bne l n
  choose c hc using fun k : Fin R => hQt Q hgr hQ l
    (fun n => if n = k then (eval (evalArr QM.T Q x0 (gp Q n)) (B l))⁻¹ else 0)
  have hrow0 : ∀ n k : Fin R, rowAt QM.T Q (S3.f l) l x0 (gp Q n) (c k) = if n = k then 1 else 0 := by
    intro n k
    rw [rowAt_apply]
    have hv : listSum l (evalArr QM.T Q x0 (gp Q n)) = 0 := hst.usum l n
    have he : ∀ p : digIdx QM.T Q l, evalAt QM.T Q x0 (gp Q n) (pderiv (some p.1.1) (S3.f l)) =
        eval (evalArr QM.T Q x0 (gp Q n)) (B l) := by
      intro p
      have hpl : listOf p.1.1 = l := (Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).1).2
      have := pderiv_at_one l (S3.f l) (B l) (hB l) _ hv p.1.1
      rw [if_pos hpl] at this
      change evalZX (gp Q n ^ Q, evalArr QM.T Q x0 (gp Q n)) _ = _
      rw [gp_pow Q hQpos]; exact this
    simp only [he, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ p : digIdx QM.T Q l, gp Q n ^ p.1.2 * c k p = ∑ p : digIdx QM.T Q l, c k p * gp Q n ^ p.1.2 by
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _, hc k n]
    split_ifs with h
    · exact mul_inv_cancel₀ (hX0 n)
    · exact mul_zero _
  -- the radii
  set δr : ℝ := 1 / (2 * (R + 1)) with hδr
  have hδr0 : 0 < δr := by positivity
  have e1 : ∀ (n : Fin R) (j : Fin d), ∃ ε > 0, kidx d hd j n ≠ k0 → ∀ x t,
      (∀ v u, u ∈ fullDigits QM.T Q v → ‖x v u - x0 v u‖ < ε) → ‖t - gp Q n‖ < ε →
        phaseVal QM.T Q d F j x t ≠ 0 := by
    intro n j
    by_cases hj : kidx d hd j n ≠ k0
    · have h0 := hph0 n j hj
      obtain ⟨ε, hε, hn⟩ := fun_near QM.T Q x0 (gp_ne_zero Q hQpos n)
        (fun p => eval (fun o => Option.elim o (zetaD d j * p.1 ^ (Q / d)) p.2) F)
        (continuous_evalPt F (fun t => zetaD d j * t ^ (Q / d)) (by fun_prop)).continuousAt
        (norm_pos_iff.mpr h0)
      refine ⟨ε, hε, fun _ x t hx ht h => ?_⟩
      have := hn x t hx ht
      change ‖phaseVal QM.T Q d F j x t - phaseVal QM.T Q d F j x0 (gp Q n)‖ < _ at this
      rw [h, zero_sub, norm_neg] at this
      exact lt_irrefl _ this
    · exact ⟨1, one_pos, fun h => absurd h hj⟩
  have e2 : ∀ n k : Fin R, ∃ ε > 0, ∀ x t,
      (∀ v u, u ∈ fullDigits QM.T Q v → ‖x v u - x0 v u‖ < ε) → ‖t - gp Q n‖ < ε →
        ‖rowAt QM.T Q (S3.f l) l x t (c k) - (if n = k then 1 else 0)‖ < δr := by
    intro n k
    obtain ⟨ε, hε, hn⟩ := fun_near QM.T Q x0 (gp_ne_zero Q hQpos n) (rowFun QM.T Q (S3.f l) l (c k))
      (continuousAt_rowFun _ _ _ _ _ _ (gp_ne_zero Q hQpos n)) hδr0
    refine ⟨ε, hε, fun x t hx ht => ?_⟩
    have := hn x t hx ht
    rwa [← rowAt_eq_rowFun, ← rowAt_eq_rowFun, hrow0] at this
  have e3 : ∀ n n' : Fin R, ∃ ε > 0, n ≠ n' → 2 * ε ≤ ‖gp Q n - gp Q n'‖ := by
    intro n n'
    by_cases h : n = n'
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · have : 0 < ‖gp Q n - gp Q n'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun he => h (gp_injective Q hQpos he))
      exact ⟨‖gp Q n - gp Q n'‖ / 2, by positivity, fun _ => by linarith⟩
  choose ε1 hε1 h1 using e1
  choose ε2 hε2 h2 using e2
  choose ε3 hε3 h3 using e3
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le_all
    (fun i : (Fin R × Fin d) ⊕ (Fin R × Fin R) ⊕ (Fin R × Fin R) ⊕ Fin R =>
      match i with
      | Sum.inl p => ε1 p.1 p.2
      | Sum.inr (Sum.inl p) => ε2 p.1 p.2
      | Sum.inr (Sum.inr (Sum.inl p)) => ε3 p.1 p.2
      | Sum.inr (Sum.inr (Sum.inr n)) => ‖gp Q n‖)
    (fun i => match i with
      | Sum.inl p => hε1 p.1 p.2
      | Sum.inr (Sum.inl p) => hε2 p.1 p.2
      | Sum.inr (Sum.inr (Sum.inl p)) => hε3 p.1 p.2
      | Sum.inr (Sum.inr (Sum.inr n)) => norm_pos_iff.mpr (gp_ne_zero Q hQpos n))
  refine ⟨ε, hε, fun x tm hnear hsys => ?_⟩
  obtain ⟨ht, hx⟩ := hnear
  have hxε : ∀ (η : ℝ), ε ≤ η → ∀ v u, u ∈ fullDigits QM.T Q v → ‖x v u - x0 v u‖ < η :=
    fun η hη v u hu => lt_of_lt_of_le (hx v u hu) hη
  have htε : ∀ (η : ℝ), ε ≤ η → ∀ n, ‖tm n - gp Q n‖ < η := fun η hη n => lt_of_lt_of_le (ht n) hη
  -- distinct, nonzero
  have hne0 : ∀ n, tm n ≠ 0 := by
    intro n h0
    have := htε _ (hεle (Sum.inr (Sum.inr (Sum.inr n)))) n
    rw [h0, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  have hinj : Function.Injective tm := by
    intro n n' he
    by_contra hnn
    have hb := h3 n n' hnn
    have ha1 := htε _ (hεle (Sum.inr (Sum.inr (Sum.inl (n, n'))))) n
    have ha2 := htε _ (hεle (Sum.inr (Sum.inr (Sum.inl (n, n'))))) n'
    have : ‖gp Q n - gp Q n'‖ ≤ ‖tm n - gp Q n‖ + ‖tm n' - gp Q n'‖ := by
      calc ‖gp Q n - gp Q n'‖ = ‖(tm n' - gp Q n') - (tm n - gp Q n)‖ := by rw [he]; congr 1; ring
        _ ≤ ‖tm n' - gp Q n'‖ + ‖tm n - gp Q n‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    simp only at ha1 ha2
    linarith
  -- phases
  have hphase : ∀ (n : Fin R) (j : Fin d), tm n ∈ phSet QM.T Q d F j x ↔ kidx d hd j n = k0 := by
    intro n j
    have hoff : ∀ j', kidx d hd j' n ≠ k0 → phaseVal QM.T Q d F j' x (tm n) ≠ 0 := fun j' hj' =>
      h1 n j' hj' x (tm n) (hxε _ (hεle (Sum.inl (n, j')))) (htε _ (hεle (Sum.inl (n, j'))) n)
    constructor
    · rintro ⟨-, h0⟩
      by_contra hj; exact hoff j hj h0
    · intro hj
      obtain ⟨j', hj'⟩ := (cover_root_iff QM.T hdQ h7 x (hne0 n)).mp (hsys n l)
      have hk : kidx d hd j' n = k0 := by by_contra h; exact hoff j' h hj'
      have : j = j' := kidx_inj_left d hd n (hj.trans hk.symm)
      subst this
      exact ⟨hne0 n, hj'⟩
  -- rows
  set A : Matrix (Fin R) (Fin R) ℂ := Matrix.of fun n k => rowAt QM.T Q (S3.f l) l x (tm n) (c k)
  have hA : ∀ n k, ‖A n k - (if n = k then 1 else 0)‖ < δr := fun n k =>
    h2 n k x (tm n) (hxε _ (hεle (Sum.inr (Sum.inl (n, k))))) (htε _ (hεle (Sum.inr (Sum.inl (n, k)))) n)
  have hRpos : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hδr2 : δr * (R + 1) = 1 / 2 := by rw [hδr]; field_simp
  have hdet : A.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    have hdiag : 1 - δr < ‖A k k‖ := by
      have := hA k k
      rw [if_pos rfl] at this
      have h' : ‖(1 : ℂ)‖ ≤ ‖A k k‖ + ‖A k k - 1‖ := by
        calc ‖(1 : ℂ)‖ = ‖A k k - (A k k - 1)‖ := by ring_nf
          _ ≤ ‖A k k‖ + ‖A k k - 1‖ := norm_sub_le _ _
      rw [norm_one] at h'
      linarith
    have hoffd : ∑ j ∈ Finset.univ.erase k, ‖A k j‖ ≤ (Finset.univ.erase k).card • δr := by
      refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
      have := hA k j
      rw [if_neg (Finset.mem_erase.mp hj).1.symm, sub_zero] at this
      exact this.le
    have hcard : ((Finset.univ.erase k).card : ℝ) ≤ R := by
      have : (Finset.univ.erase k).card ≤ R := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega
      exact_mod_cast this
    rw [nsmul_eq_mul] at hoffd
    nlinarith
  have hli : LinearIndependent ℂ (fun n => rowAt QM.T Q (S3.f l) l x (tm n)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hv : g ᵥ* A = 0 := by
      funext k
      have := congrArg (fun φ => φ (c k)) hg
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this
      simpa [Matrix.vecMul, dotProduct, A] using this
    exact congrFun (eq_zero_of_vecMul_eq_zero hdet hv)
  refine ⟨hinj, hne0, ?_, fun j => ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (linearIndepOn_range_iff hinj _).mpr hli
  · have hfil : (Finset.univ.filter fun n => tm n ∈ phSet QM.T Q d F j x) =
        Finset.univ.filter fun n : Fin R => kidx d hd j n = k0 := by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hphase]
    rw [hfil]
    exact card_kidx' d (Q / (4 * d)) R hd hRM j k0

end Circle.QE2
