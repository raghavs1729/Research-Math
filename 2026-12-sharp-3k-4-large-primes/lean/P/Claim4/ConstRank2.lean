import P.Claim4.ConstRank
import P.Grid.OverlapFinal

/-!
# Constant rank at the run roots, part 2: genericity (scalar test + B2.8)

* `bpoly_map_gen`: the grid block's polynomial matrix of the local test `Grid.Bpoly`, at the generic point, is the
  matrix `M₀ = ι_{x} S + ι_p J` of the scalar test (`Trio.ScalarTest`);
* `generic_btest`: given the surjectivity of B2.8 at the run frequencies (`hsurj`, as in `Grid.goodAt_generic`),
  for generic input coefficients the matrix of the simultaneous test at the data of every run frequency has rank at
  least `rank M₀`; with the scalar test, at least the generic rank of `ι_x τ_z`;
* **`hcr_generic`**: hence the constant-rank hypothesis of (O2) holds generically: for generic coefficients of the
  base input, at every run root, `rank_{ℂ(T)} secBase ≤ rank N₁(ζ^s)` (the second part of `Trio.RankHyps`).
-/

open Matrix Polynomial Module Kronecker MvPolynomial

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

local notation "Kt" => Trio.RatT

local notation "φ" => algebraMap ℂ[X] Trio.RatT

variable {m₁ m₂ m₃ : ℕ}

theorem algebraMap_Sexp (T : Trio m₁ m₂ m₃) (u v w : Idx m₁ m₂ m₃) :
    algebraMap ℂ (KE m₁ m₂ m₃) (T.Sexp (F := ℂ) u v w) = T.Sexp (F := KE m₁ m₂ m₃) u v w := by
  have hr : ∀ r : ℝ, algebraMap ℂ (KE m₁ m₂ m₃) (r : ℂ) = algebraMap ℝ (KE m₁ m₂ m₃) r := fun r => by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (KE m₁ m₂ m₃)]; rfl
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [Trio.Sexp, altExtend, hr]

theorem algebraMap_Jform (u v w : Idx m₁ m₂ m₃) :
    algebraMap ℂ (KE m₁ m₂ m₃) (Jform u v w : ℂ) = (Jform u v w : KE m₁ m₂ m₃) := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [Jform, altExtend]

/-- `Bpoly` at the generic point is the matrix of the scalar test -/
theorem bpoly_map_gen (T : Trio m₁ m₂ m₃) :
    (Grid.Bpoly T).map (eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim genPt genPt)) =
      contract (T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃) := by
  ext a b
  simp only [Matrix.map_apply, Grid.Bpoly, of_apply, Matrix.add_apply, contract]
  rw [map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [map_mul, map_sub, map_sum, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Sum.elim_inl,
      algebraMap_Sexp, genE4]
    rw [map_div₀, map_one, map_natCast]
    ring
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Sum.elim_inr, algebraMap_Jform]

/-- **the simultaneous test at generic data has at least the rank of the scalar test's matrix** -/
theorem generic_btest (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (R : ℕ)
    (hsurj : ∀ s ∈ Srun Q R, ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
      ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) R) ∧
        Grid.Vz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s) = e ∧
        ∀ l, listSum l (Grid.Pz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s)) = listSum l p) :
    Generically (σ := InVar Q R (digits MM Q)) (K := ℂ) fun c => ∀ s ∈ Srun Q R,
      (contract (MM.T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)).rank ≤
        (Grid.Btest MM.T (Grid.Vz MM.T Q (coefs Q (inputsOf Q R (digits MM Q) c)) (Grid.ell Q s))
          (Grid.Pz MM.T Q (coefs Q (inputsOf Q R (digits MM Q) c)) (Grid.ell Q s))).rank := by
  classical
  set M₀ := contract (MM.T.Sexp (F := KE m₁ m₂ m₃)) genE4 + contract Jform (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)
  set ρ := eval₂Hom (algebraMap ℂ (KE m₁ m₂ m₃)) (Sum.elim genPt genPt)
  obtain ⟨r, c₀, hdet⟩ := CirclePlan.Poly.exists_submatrix_det_ne_zero M₀
  set G := ((Grid.Bpoly MM.T).submatrix r c₀).det
  have hM : (Grid.Bpoly MM.T).map ρ = M₀ := bpoly_map_gen MM.T
  have e : ρ G = (M₀.submatrix r c₀).det := by
    simp only [G]
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact congrFun (congrFun hM (r i)) (c₀ j)
  have hG : G ≠ 0 := fun h0 => hdet (by rw [← e, h0, map_zero])
  obtain ⟨xp, hxp⟩ := MvPolynomial.exists_eval_ne_zero' hG
  set X0 := digits MM Q
  choose φd hφd using Grid.dataPt_poly Q MM R
  set Ψ : ZMod Q → MvPolynomial (InVar Q R X0) ℂ := fun s => aeval (φd s) G
  have hΨ : ∀ s c, eval c (Ψ s) = eval (Grid.dataPt Q MM R s c) G := by
    intro s c
    simp only [Ψ]
    rw [Grid.eval_aeval', show (fun k => eval c (φd s k)) = Grid.dataPt Q MM R s c from
      funext fun k => hφd s k c]
  have hevalG : ∀ xq : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ, eval xq G =
      ((Grid.Btest MM.T (projE' (fun a => xq (Sum.inl a))) (fun a => xq (Sum.inr a))).submatrix r c₀).det := by
    intro xq
    rw [← Grid.Bpoly_eval, show ((Grid.Bpoly MM.T).map (eval xq)).submatrix r c₀ =
      ((Grid.Bpoly MM.T).submatrix r c₀).map (eval xq) from rfl, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hΨne : ∀ s ∈ Srun Q R, Ψ s ≠ 0 := by
    intro s hs h0
    obtain ⟨x, hxW, hV, hP⟩ := hsurj s hs (projE' (fun a => xp (Sum.inl a))) (Grid.projE'_mem _)
      (fun a => xp (Sum.inr a))
    obtain ⟨c0, hc0⟩ := Grid.exists_inputsOf Q R X0 x hxW
    apply hxp
    have h1 := hΨ s c0
    rw [h0, map_zero, hevalG] at h1
    rw [hevalG, h1]
    simp only [Grid.dataPt, Sum.elim_inl, Sum.elim_inr]
    rw [show inputsOf Q R (digits MM Q) c0 = x from hc0, hV, Grid.projE'_of_mem (Grid.projE'_mem _)]
    rw [Grid.Btest_eq_of_sub_mem MM.T _ (show Grid.Pz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s) -
      (fun a => xp (Sum.inr a)) ∈ zeroSum from (Grid.mem_zeroSum_iff _).2 fun l => by
        rw [map_sub, hP l, sub_self])]
  refine ⟨∏ s ∈ Finset.univ.filter (fun s => s ∈ Srun Q R), Ψ s,
    Finset.prod_ne_zero_iff.2 fun s hs => hΨne s (Finset.mem_filter.1 hs).2, fun c hc s hs => ?_⟩
  rw [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff] at hc
  have hne := hc s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
  rw [hΨ, hevalG] at hne
  have hVz : Grid.Vz MM.T Q (coefs Q (inputsOf Q R X0 c)) (Grid.ell Q s) ∈ zeroSum :=
    Grid.Vz_mem_zeroSum Q MM _ (fun l u hu => (coefs_W MM Q R _ l (inputsOf_mem Q R X0 c l)).1 u hu)
      (fun l => (coefs_W MM Q R _ l (inputsOf_mem Q R X0 c l)).2 s hs)
  simp only [Grid.dataPt, Sum.elim_inl, Sum.elim_inr] at hne
  have hne' : ((Grid.Btest MM.T (Grid.Vz MM.T Q (coefs Q (inputsOf Q R X0 c)) (Grid.ell Q s))
      (Grid.Pz MM.T Q (coefs Q (inputsOf Q R X0 c)) (Grid.ell Q s))).submatrix r c₀).det ≠ 0 := by
    rw [← Grid.projE'_of_mem hVz]; exact hne
  exact CirclePlan.Poly.le_rank_of_det_submatrix_ne_zero _ r c₀ hne'

/-- **constant rank at the run roots, generically** (from the scalar test and the surjectivity of B2.8) -/
theorem hcr_generic (MM : MatchedMinimum m₁ m₂ m₃) (hsc : MM.T.ScalarTest) (Q : ℕ) [NeZero Q] (R : ℕ)
    (ok : MM.T.GridOK Q)
    (hsurj : ∀ s ∈ Srun Q R, ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
      ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) R) ∧
        Grid.Vz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s) = e ∧
        ∀ l, listSum l (Grid.Pz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s)) = listSum l p)
    (n₀ : ℕ) :
    Generically (σ := InVar Q R (digits MM Q)) (K := ℂ) fun c => ∀ s ∈ Srun Q R,
      (MM.T.secBase Q n₀ (inputsOf Q R (digits MM Q) c)).rank ≤
        ((MM.T.N1 Q (Grid.ell Q s) n₀ (inputsOf Q R (digits MM Q) c)).map (eval (Grid.ell Q s))).rank := by
  refine (generic_btest MM Q R hsurj).mono fun c hc s hs => ?_
  set x := inputsOf Q R (digits MM Q) c
  have hx : ∀ l, x l ∈ Wspace Q (digits MM Q l) R := inputsOf_mem Q R _ c
  have h1 : (MM.T.secBase Q n₀ x).rank = 2 ^ n₀ * ((MM.T.gridMat Q x).map φ).rank := by
    rw [Trio.secBase, Matrix.kronecker, rank_kron_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h2 : ((MM.T.N1 Q (Grid.ell Q s) n₀ x).map (eval (Grid.ell Q s))).rank =
      2 ^ n₀ * ((MM.T.G1 Q (Grid.ell Q s) (coefs Q x)).map (eval (Grid.ell Q s))).rank := by
    have e : (MM.T.N1 Q (Grid.ell Q s) n₀ x).map (eval (Grid.ell Q s)) =
        ((MM.T.G1 Q (Grid.ell Q s) (coefs Q x)).map (eval (Grid.ell Q s))) ⊗ₖ (1 : Matrix (Aux n₀) (Aux n₀) ℂ) := by
      ext a b
      simp only [Trio.N1, Matrix.map_apply, kroneckerMap_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [e, rank_kron_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h3 := rank_G1_root MM Q (coefs Q x) s (fun l u hu => (coefs_W MM Q R (x l) l (hx l)).1 u hu)
    (fun l => (coefs_W MM Q R (x l) l (hx l)).2 s hs)
  have h4 := MM.T.rank_gridMat_le_gen Q ok x
  rw [h1, h2, h3]
  exact Nat.mul_le_mul_left _ (h4.trans (hsc.trans (hc s hs)))

/-- the surjectivity of B2.8 for every large band and every admissible order (the grid block's
`simultaneous_generic` and `surj_run`, as in `Grid.overlapIdentity`) -/
theorem hsurj_of_sim (MM : MatchedMinimum m₁ m₂ m₃) :
    ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      ∀ s ∈ Srun Q R, ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
        ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) R) ∧
          Grid.Vz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s) = e ∧
          ∀ l, listSum l (Grid.Pz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s)) = listSum l p := by
  classical
  set M := m₁ + m₂ + m₃
  obtain ⟨qA, LA, hqA, hA⟩ := Grid.simultaneous_generic MM.T.A true 1
  obtain ⟨qB, LB, hqB, hB⟩ := Grid.simultaneous_generic MM.T.B true 1
  obtain ⟨qC, LC, hqC, hC⟩ := Grid.simultaneous_generic MM.T.C false 1
  refine ⟨LA + LB + LC + 2 * M, qA * qB * qC * (12 * (M + 1)),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hqA hqB) hqC) (by omega), fun L hL Q _ hqQ => ?_⟩
  intro R
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hadm : Admissible (qA * qB * qC * (12 * (M + 1))) Q := ⟨hQpos, hqQ⟩
  have h1Q : 1 ≤ Q := hQpos
  have hdA : Admissible qA Q := ⟨hQpos, dvd_trans ⟨qB * qC * (12 * (M + 1)), by ring⟩ hqQ⟩
  have hdB : Admissible qB Q := ⟨hQpos, dvd_trans ⟨qA * qC * (12 * (M + 1)), by ring⟩ hqQ⟩
  have hdC : Admissible qC Q := ⟨hQpos, dvd_trans ⟨qA * qB * (12 * (M + 1)), by ring⟩ hqQ⟩
  have hBm : MM.T.B.mass = MM.T.A.mass := MM.balanced.1.symm
  have hCm : MM.T.C.mass = MM.T.A.mass := MM.balanced.2.symm.trans MM.balanced.1.symm
  have hsA := hA Q hdA h1Q
  have hsB := hB Q hdB h1Q
  have hsC := hC Q hdC h1Q
  dsimp only at hsA hsB hsC
  rw [hBm] at hsB
  rw [hCm] at hsC
  exact Grid.surj_run Q MM R
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LA := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsA {s}
        (fun s' hs' => by rw [Finset.mem_singleton] at hs'; subst hs'; exact Grid.Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (Grid.not_mem_listDigits Q hu), fun s' hs' => hv s' (Grid.Srun_mono Q hle hs'),
        (hd s (Finset.mem_singleton_self s)).1, (hd s (Finset.mem_singleton_self s)).2⟩)
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LB := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsB {s}
        (fun s' hs' => by rw [Finset.mem_singleton] at hs'; subst hs'; exact Grid.Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (Grid.not_mem_listDigits Q hu), fun s' hs' => hv s' (Grid.Srun_mono Q hle hs'),
        (hd s (Finset.mem_singleton_self s)).1, (hd s (Finset.mem_singleton_self s)).2⟩)
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LC := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsC {s}
        (fun s' hs' => by rw [Finset.mem_singleton] at hs'; subst hs'; exact Grid.Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (Grid.not_mem_listDigits Q hu), fun s' hs' => hv s' (Grid.Srun_mono Q hle hs'),
        (hd s (Finset.mem_singleton_self s)).1, (hd s (Finset.mem_singleton_self s)).2⟩)

end Circle
