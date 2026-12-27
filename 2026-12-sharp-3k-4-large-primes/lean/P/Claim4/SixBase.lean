import P.Claim4.SecCount
import P.Claim4.DetWeight
import P.Grid.GridRun
import P.Grid.OverlapPair

/-!
# The lower bound for the sections from the orders of the minors (paper Prop. bg, lower bound, two-sided)

For an adapted basis `D` of the grid pencil `secBase + δ secDir` over `ℂ(T)` (RankMax.lean), with `β = rank Γ`,
`q = r + β`, the array `𝒫_{I,J}` is the `δ^{2β}`-coefficient of the order-`q` minors of the grid block's
`𝓛(T, δ) = Grid.gridL` (`minorP`). Here:

* `minorP_map`: its image in `ℂ(T)` is the minor of `𝓛_*` (GridBridge.lean + `Adapted.lead_minor_adapted`);
* `gridL_degLE`, **`minorP_natDegree`**: the entry degrees `deg 𝓛_{(v,·),(w,·)} ≤ Q − W*_v − W*_w`
  (`e_u + e_v + e_w ≤ K + 1`), hence `deg 𝒫_{I,J} + ∑_I W* + ∑_J W* ≤ qQ` (handover item (d));
* **`sec_lower`**: if `(T − ζ^n)^{ord n}` divides every `𝒫_{I,J}` for each `n ∈ ℤ/Q`, then
  `∑_n ord n + 2 ∑_{(v,e)} W*_v − qQ ≤ dim secSpace(y) + dim secSpace(y^swap)` (`degree_count₂` and SecCount.lean);
* **`minorP_dvd_root`** ((O1), from the grid block's `gridL_minor_dvd`): `ord n ≥ q − 2ν` at every root;
  **`minorP_dvd_run`** ((O2), base order, from `gridL_minor_dvd_run_grid`): `ord s ≥ q` at the run roots.
-/

open Matrix Polynomial Module Kronecker

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

local notation "Kt" => Trio.RatT

local notation "φ" => algebraMap ℂ[X] Trio.RatT

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-! ### entry degrees -/

theorem endOf_eq (a : Idx m₁ m₂ m₃) : Grid.endOf T a = T.endOf a := by
  rcases a with i | j | k <;> rfl

/-- `⌊Q e_a⌋` -/
def topOf (a : Idx m₁ m₂ m₃) : ℤ := ⌊(Q : ℝ) * T.endOf a⌋

theorem degBound_eq (ok : T.GridOK Q) (a : Idx m₁ m₂ m₃) :
    (T.degBound Q a : ℤ) = T.topOf Q a - T.shiftOf Q a := by
  have h1 : (T.shiftOf Q a : ℝ) ≤ (T.topOf Q a : ℝ) := by
    rw [ok.hb a, topOf, ok.he a]
    exact mul_le_mul_of_nonneg_left (ok.hbe a) (Nat.cast_nonneg _)
  have h2 : T.shiftOf Q a ≤ ⌊(Q : ℝ) * T.endOf a⌋ := by exact_mod_cast h1
  rw [degBound, Int.toNat_of_nonneg (by omega)]
  rfl

theorem gridExp_le (ok : T.GridOK Q) (hL : T.LiftAvoid) {u v w : Idx m₁ m₂ m₃} (hJ : (Jform u v w : ℂ) ≠ 0)
    {d : ℤ} (hd : d ∈ Grid.repsOf T Q u) :
    Grid.gridExp T Q u v w d ≤ Q - T.degBound Q v - T.degBound Q w := by
  have hc := (Grid.carry_of_ne T hL hJ).2
  rw [endOf_eq, endOf_eq, endOf_eq] at hc
  have hdu := (Grid.reps_bounds T Q hd).2
  rw [endOf_eq] at hdu
  have hv := ok.he v
  have hw := ok.he w
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have key : (Grid.gridExp T Q u v w d : ℝ) ≤ (Q : ℝ) - (T.topOf Q v - T.shiftOf Q v) -
      (T.topOf Q w - T.shiftOf Q w) := by
    simp only [Grid.gridExp]
    rw [liftStart_eq T Q ok, liftStart_eq T Q ok]
    simp only [topOf]
    push_cast
    rw [hv, hw]
    nlinarith
  have key' : Grid.gridExp T Q u v w d ≤ (Q : ℤ) - (T.topOf Q v - T.shiftOf Q v) -
      (T.topOf Q w - T.shiftOf Q w) := by exact_mod_cast key
  rw [degBound_eq T Q ok, degBound_eq T Q ok]
  exact key'

theorem monomial_degLE {R : Type*} [CommRing R] (a : R) (k : ℕ) {b : ℝ} (hk : (k : ℝ) ≤ b) :
    (Matrix.degLE R).mem b (Polynomial.C a * X ^ k) := by
  intro n hn
  rw [Polynomial.coeff_C_mul_X_pow, if_neg]
  rintro rfl; linarith

/-- **entry degrees of `𝖬_y(T)`** -/
theorem gridMat_degLE (ok : T.GridOK Q) (hL : T.LiftAvoid) (c : Fin 3 → ZMod Q → ℂ) (v w : Idx m₁ m₂ m₃) :
    (Matrix.degLE ℂ).mem ((Q : ℝ) - T.degBound Q v - T.degBound Q w) (Grid.gridMat T Q c v w) := by
  refine (Matrix.degLE ℂ).sum_mem _ _ fun u _ => (Matrix.degLE ℂ).sum_mem _ _ fun d hd => ?_
  by_cases hJ : (Jform u v w : ℂ) = 0
  · rw [hJ, zero_mul, Polynomial.C_0, zero_mul]; exact (Matrix.degLE ℂ).zero_mem _
  refine monomial_degLE _ _ ?_
  have h0 := Grid.gridExp_nonneg T Q hL hJ hd
  have h1 := gridExp_le T Q ok hL hJ hd
  have : ((Grid.gridExp T Q u v w d).toNat : ℤ) ≤ Q - T.degBound Q v - T.degBound Q w := by omega
  exact_mod_cast this

theorem map_C_degLE {b : ℝ} {p : ℂ[X]} (h : (Matrix.degLE ℂ).mem b p) :
    (Matrix.degLE ℂ[X]).mem b (p.map Polynomial.C) := by
  intro n hn; rw [Polynomial.coeff_map, h n hn, Polynomial.C_0]

theorem const_degLE (a : ℂ[X]) : (Matrix.degLE ℂ[X]).mem 0 (Polynomial.C a) := by
  intro n hn
  rw [Polynomial.coeff_C, if_neg]
  rintro rfl; simp at hn

/-- **entry degrees of `𝓛(T, δ)`** -/
theorem gridL_degLE (ok : T.GridOK Q) (hL : T.LiftAvoid) {n₀ : ℕ} (c : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → Fin 3 → ZMod Q → ℂ) (a b : Idx m₁ m₂ m₃ × Aux n₀) :
    (Matrix.degLE ℂ[X]).mem ((Q : ℝ) - T.degBound Q a.1 - T.degBound Q b.1) (Grid.gridL T Q c y a b) := by
  have hM := fun c' => map_C_degLE (T.gridMat_degLE Q ok hL c' a.1 b.1)
  have hk : ∀ (A : Matrix (Aux n₀) (Aux n₀) ℂ), (Matrix.degLE ℂ[X]).mem 0 (A.map Grid.cst a.2 b.2) :=
    fun A => const_degLE _
  have h1 : (Matrix.degLE ℂ[X]).mem 0 ((1 : Matrix (Aux n₀) (Aux n₀) ℂ[X][X]) a.2 b.2) := by
    rw [Matrix.one_apply]; split_ifs
    · exact (Matrix.degLE ℂ[X]).one_mem
    · exact (Matrix.degLE ℂ[X]).zero_mem _
  have F := Matrix.degLE ℂ[X]
  simp only [Grid.gridL, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    smul_eq_mul, Matrix.map_apply]
  refine (Matrix.degLE ℂ[X]).add_mem ?_ ((Matrix.degLE ℂ[X]).sum_mem _ _ fun j _ => ?_)
  · simpa using (Matrix.degLE ℂ[X]).mul_mem (hM c) h1
  · have e : ((Q : ℝ) - T.degBound Q a.1 - T.degBound Q b.1) =
        0 + (((Q : ℝ) - T.degBound Q a.1 - T.degBound Q b.1) + 0) := by ring
    rw [e]
    refine (Matrix.degLE ℂ[X]).mul_mem (const_degLE _) ((Matrix.degLE ℂ[X]).add_mem ?_ ?_)
    · exact (Matrix.degLE ℂ[X]).mul_mem (hM _) (hk _)
    · exact (Matrix.degLE ℂ[X]).mul_mem (hM _) (hk _)

/-- the array `𝒫`: the `δ^{2β}`-coefficient of a minor of `𝓛(T, δ)` -/
def minorP {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (β : ℕ)
    {q : ℕ} (I J : Fin q → Idx m₁ m₂ m₃ × Aux n₀) : ℂ[X] :=
  coeffT (2 * β) ((Grid.gridL T Q (coefs Q x) (dirCoefs Q lj y)).submatrix I J).det

/-- **the degree bound for `𝒫`** -/
theorem minorP_natDegree (ok : T.GridOK Q) (hL : T.LiftAvoid) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (β : ℕ) {q : ℕ}
    (I J : Fin q → Idx m₁ m₂ m₃ × Aux n₀) (hP : T.minorP Q lj x y β I J ≠ 0) :
    (T.minorP Q lj x y β I J).natDegree + ∑ i, T.degBound Q (I i).1 + ∑ i, T.degBound Q (J i).1 ≤ q * Q := by
  have hdet := Claim4.det_weight (Matrix.degLE ℂ[X])
    ((Grid.gridL T Q (coefs Q x) (dirCoefs Q lj y)).submatrix I J)
    (fun i => (Q : ℝ) / 2 - T.degBound Q (I i).1) (fun j => (Q : ℝ) / 2 - T.degBound Q (J j).1)
    (fun i j => by
      have := T.gridL_degLE Q ok hL (coefs Q x) (dirCoefs Q lj y) (I i) (J j)
      rw [Matrix.submatrix_apply]
      convert this using 1; ring)
  have hlt : ((T.minorP Q lj x y β I J).natDegree : ℝ) ≤
      ∑ i, ((Q : ℝ) / 2 - T.degBound Q (I i).1) + ∑ j, ((Q : ℝ) / 2 - T.degBound Q (J j).1) := by
    by_contra h
    push_neg at h
    have h0 : (T.minorP Q lj x y β I J).coeff (T.minorP Q lj x y β I J).natDegree = 0 := by
      show (coeffT (2 * β) _).coeff _ = 0
      rw [coeffT_coeff, hdet _ h, Polynomial.coeff_zero]
    exact hP (Polynomial.leadingCoeff_eq_zero.1 h0)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have : ((T.minorP Q lj x y β I J).natDegree : ℝ) + ∑ i, (T.degBound Q (I i).1 : ℝ) +
      ∑ i, (T.degBound Q (J i).1 : ℝ) ≤ (q : ℝ) * Q := by linarith
  exact_mod_cast this

/-- **the image of `𝒫` is the minor of `𝓛_*`** -/
theorem minorP_map (ok : T.GridOK Q) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (D : Claim4.Adapted (T.secBase Q n₀ x) (T.secDir Q n₀ lj y))
    (I J : Fin (D.r + D.Γ.rank) → Idx m₁ m₂ m₃ × Aux n₀) :
    φ (T.minorP Q lj x y D.Γ.rank I J) = (D.lstar.submatrix I J).det := by
  obtain ⟨u, hu, hu0⟩ := D.lead_minor_adapted rfl le_rfl I J
  rw [minorP, ← coeff_psi, RingHom.map_det, RingHom.mapMatrix_apply,
    show ((Grid.gridL T Q (coefs Q x) (dirCoefs Q lj y)).submatrix I J).map psiT =
      ((Grid.gridL T Q (coefs Q x) (dirCoefs Q lj y)).map psiT).submatrix I J from rfl,
    T.gridL_map_psi Q ok lj x y, hu, ← hu0, mul_comm, ← Polynomial.coeff_zero_eq_eval_zero]
  simpa using Polynomial.coeff_mul_X_pow u (2 * D.Γ.rank) 0

/-! ### the degree count for the grid pencil -/

/-- **the lower bound for the two section spaces from the orders of `𝒫`** -/
theorem sec_lower (ok : T.GridOK Q) (hL : T.LiftAvoid) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ)
    (D : Claim4.Adapted (T.secBase Q n₀ x) (T.secDir Q n₀ lj y)) (ord : ZMod Q → ℕ)
    (hord : ∀ n (I J : Fin (D.r + D.Γ.rank) → Idx m₁ m₂ m₃ × Aux n₀),
      (X - Polynomial.C (Grid.ell Q n)) ^ ord n ∣ T.minorP Q lj x y D.Γ.rank I J) :
    (∑ n, (ord n : ℤ)) + 2 * ∑ i : Idx m₁ m₂ m₃ × Aux n₀, (T.degBound Q i.1 : ℤ) -
        ((D.r + D.Γ.rank : ℕ) : ℤ) * Q ≤
      finrank ℂ (T.secSpace Q n₀ lj x y) + finrank ℂ (T.secSpace Q n₀ lj x (swapDir Q y)) := by
  classical
  set q := D.r + D.Γ.rank
  set e := Fintype.equivFin (Idx m₁ m₂ m₃ × Aux n₀)
  set L := D.lstar.submatrix e.symm e.symm
  have hrank : L.rank = q := by
    rw [show L = Matrix.reindex e e D.lstar from rfl, Matrix.rank_reindex, D.rank_lstar]
  set W : Idx m₁ m₂ m₃ × Aux n₀ → ℕ := fun i => T.degBound Q i.1
  set P : (Fin q → Fin (Fintype.card (Idx m₁ m₂ m₃ × Aux n₀))) →
      (Fin q → Fin (Fintype.card (Idx m₁ m₂ m₃ × Aux n₀))) → ℂ[X] :=
    fun I J => T.minorP Q lj x y D.Γ.rank (e.symm ∘ I) (e.symm ∘ J)
  have hP : ∀ I J, φ (P I J) = (L.submatrix I J).det := fun I J => by
    rw [T.minorP_map Q ok lj x y D]; rfl
  set g : ℂ[X] := ∏ n, (X - Polynomial.C (Grid.ell Q n)) ^ ord n
  have hg : ∀ I J, g ∣ P I J := by
    intro I J
    refine Finset.prod_dvd_of_coprime ?_ fun n _ => hord n _ _
    intro n _ n' _ hnn
    refine IsCoprime.pow (Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_)
    exact (sub_ne_zero.2 fun h => hnn (Grid.ell_inj Q h)).isUnit
  have hdeg : ∀ I J, P I J ≠ 0 → (P I J).natDegree + ∑ j, (W ∘ e.symm) (I j) + ∑ j, (W ∘ e.symm) (J j) ≤
      q * Q := fun I J h => T.minorP_natDegree Q ok hL lj x y _ _ _ h
  have main := Claim4.degree_count₂ L hrank P hP g hg (W ∘ e.symm) Q hdeg
  have hgdeg : g.natDegree = ∑ n, ord n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun n _ => (Polynomial.monic_X_sub_C _).pow _]
    simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hW : ∑ v, ((W ∘ e.symm) v : ℤ) = ∑ i, (W i : ℤ) :=
    Equiv.sum_comp e.symm (fun i => (W i : ℤ))
  rw [hgdeg, hW, finrank_secY_eq D e W, finrank_secR_eq D e W, polySec_transpose,
    ← secSpace_eq_polySec] at main
  push_cast at main ⊢
  linarith

/-! ### the orders at the roots -/

theorem dirCoefs_off {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    ∀ j k l, l ≠ lj j → dirCoefs Q lj y j k l = fun _ => 0 := by
  intro j k l hl; funext u; simp [dirCoefs, coefsOn, hl]

/-- **(O1)**: every `𝒫_{I,J}` vanishes to order `≥ q − 2ν` at every `Q`-th root of unity -/
theorem minorP_dvd_root (hL : T.LiftAvoid) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (β : ℕ) {q : ℕ} (I J : Fin q → Idx m₁ m₂ m₃ × Aux n₀) (n : ZMod Q) :
    (X - Polynomial.C (Grid.ell Q n)) ^ (q - 2 * 2 ^ n₀) ∣ T.minorP Q lj x y β I J := by
  refine coeffT_dvd _ _ _ _ (Grid.gridL_minor_dvd T Q hL (coefs Q x) (dirCoefs Q lj y) lj
    (dirCoefs_off Q lj y) (Grid.ell_ne_zero Q n) ?_ I J)
  rw [Grid.ell, ← pow_mul, mul_comm, pow_mul, (Grid.zeta_prim Q).pow_eq_one, one_pow]

end Trio

/-- the inputs of `W_l` have digit support and vanish on the run -/
theorem coefs_W (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ) (f : ZMod Q → ℂ) (l : Fin 3)
    (hf : f ∈ Wspace Q (digits MM Q l) R) :
    (∀ u, u ∉ digits MM Q l → Grid.coefL Q u f = 0) ∧
      ∀ s ∈ Srun Q R, transformOf Q (fun u => Grid.coefL Q u f) s = 0 := by
  refine ⟨(Grid.eq_sum_coef Q _ hf.1).2, fun s hs => ?_⟩
  rw [Grid.transformOf_coef Q hf.1]
  exact hf.2 s hs

namespace Trio

variable (Q : ℕ) [NeZero Q]

/-- **(O2), base order**: at a run root, every `𝒫_{I,J}` vanishes to order `≥ q` -/
theorem minorP_dvd_run (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (x : Fin 3 → ZMod Q → ℂ) (hx : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (hy : ∀ j k, y j k ∈ Wspace Q (digits MM Q (lj j)) R)
    (β : ℕ) {q : ℕ} (I J : Fin q → Idx m₁ m₂ m₃ × Aux n₀) (s : ZMod Q) (hs : s ∈ Srun Q R) :
    (X - Polynomial.C (Grid.ell Q s)) ^ q ∣ MM.T.minorP Q lj x y β I J := by
  refine coeffT_dvd _ _ _ _ (Grid.gridL_minor_dvd_run_grid Q MM (coefs Q x) (dirCoefs Q lj y) s
    (fun l u hu => (coefs_W MM Q R (x l) l (hx l)).1 u hu)
    (fun l => (coefs_W MM Q R (x l) l (hx l)).2 s hs) ?_ ?_ I J)
  · intro j k l u hu
    simp only [dirCoefs, coefsOn]
    split_ifs with h
    · subst h; exact (coefs_W MM Q R _ _ (hy j k)).1 u hu
    · rfl
  · intro j k l
    by_cases h : l = lj j
    · subst h
      have := (coefs_W MM Q R _ _ (hy j k)).2 s hs
      have e : dirCoefs Q lj y j k (lj j) = fun u => Grid.coefL Q u (y j k) := by
        funext u; simp [dirCoefs, coefsOn]
      rw [e]; exact this
    · simp [dirCoefs, coefsOn, h, transformOf]

end Trio

end Circle
