import P.QC.ShortTest2

/-!
# QC/ShortTest — Q22 `quarter_shortTest` (`w3-orbit.tex` prop:w3-short)

`quarter_shortTest_of`: the original statement for one quarter model, from the named input
`QuarterGroupInput QM` (the group input of the source's proof, `QC/ShortTest2`); `quarter_shortTest_proof`:
`quarter_shortTestStatement` from that input for every quarter model. the original hypothesis
`QuarterUnitaryRankBound` is not used.

Constants: `q₀` makes every endpoint a multiple of `1/q₀`; `η = 1/(16 q₀ n²)`, `Q₀ = 16 q₀ n⁴ + 4`,
`n = m₁ + m₂ + m₃`.
-/

open Polynomial Finset Matrix
open scoped Kronecker

noncomputable section

set_option linter.unusedSectionVars false

namespace Circle.QC

variable {m₁ m₂ m₃ : ℕ}

theorem card_listIdx_le (l : Fin 3) : Fintype.card (ListIdx m₁ m₂ m₃ l) ≤ m₁ + m₂ + m₃ := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp [Fintype.card_sum, add_assoc]

theorem two_le_card_listIdx (QM : QuarterModel m₁ m₂ m₃) (l : Fin 3) :
    2 ≤ Fintype.card (ListIdx m₁ m₂ m₃ l) := by
  obtain ⟨h1, h2, h3⟩ := QM.counts
  fin_cases l
  · show 2 ≤ Fintype.card (ListIdx m₁ m₂ m₃ 0)
    rw [Fintype.card_congr (listEquiv0 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)), Fintype.card_fin]; omega
  · show 2 ≤ Fintype.card (ListIdx m₁ m₂ m₃ 1)
    rw [Fintype.card_congr (listEquiv1 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)), Fintype.card_fin]; omega
  · show 2 ≤ Fintype.card (ListIdx m₁ m₂ m₃ 2)
    rw [Fintype.card_congr (listEquiv2 (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)), Fintype.card_fin]; omega

/-- the arithmetic of the constants -/
theorem consts_ok {n q₀ Q d mi mj : ℕ} (hq₀ : 0 < q₀) (hmi : mi ≤ n) (hmj : mj ≤ n)
    (h16 : 16 * q₀ * (n ^ 2 * d) ≤ Q) (hQ0 : 16 * q₀ * n ^ 4 + 4 ≤ Q) :
    mi * mj * (d + 2 * (mi * mj)) + mi * mj + Q / 4 < Q ∧
      4 * q₀ * (mi * mj * (d + 2 * (mi * mj))) < Q := by
  have hb : mi * mj ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hmi hmj
  have hb2 : (mi * mj) * (mi * mj) ≤ n ^ 4 := by
    rw [show n ^ 4 = n ^ 2 * n ^ 2 by ring]; exact Nat.mul_le_mul hb hb
  have hbd : mi * mj * d ≤ n ^ 2 * d := Nat.mul_le_mul_right _ hb
  have hn2 : n ^ 2 ≤ n ^ 4 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · exact Nat.pow_le_pow_right h (by norm_num)
  have hJ : mi * mj * (d + 2 * (mi * mj)) ≤ n ^ 2 * d + 2 * n ^ 4 := by
    rw [mul_add]; nlinarith
  set A := n ^ 2 * d
  set Bn := n ^ 4
  have hA : 16 * A ≤ Q := le_trans (by nlinarith) h16
  have hB : 16 * Bn + 4 ≤ Q := le_trans (by nlinarith) hQ0
  constructor
  · omega
  · have h1 : 4 * q₀ * (mi * mj * (d + 2 * (mi * mj))) ≤ 4 * (q₀ * A) + 8 * (q₀ * Bn) := by
      calc 4 * q₀ * (mi * mj * (d + 2 * (mi * mj))) ≤ 4 * q₀ * (A + 2 * Bn) := Nat.mul_le_mul_left _ hJ
        _ = 4 * (q₀ * A) + 8 * (q₀ * Bn) := by ring
    have h2 : 16 * (q₀ * A) ≤ Q := by nlinarith
    have h3 : 16 * (q₀ * Bn) + 4 ≤ Q := by nlinarith
    omega

/-- **`h(1) = 0`** (`Σ_u q^{ju}/D'(u) = 0` for `j + 1 < #digits`, Lagrange: `Lagrange.coeff_eq_sum` for `X^j`); so the
point `s = Q` (`T = 1`) carries a trivial relation -/
theorem Hval_one_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℕ} {q : ℂ} (hq : IsPrimitiveRoot q Q)
    (hQ : 0 < Q) (B E : ι → ℤ) (hwrap : ∀ a a', E a' < B a + Q) (j : ℕ) (hj : j + 1 < (digU B E).card) :
    Hval (q := q) B E (j : ℤ) 1 = 0 := by
  have hinj : Set.InjOn (fun u : ℤ => q ^ u) (digU B E : Set ℤ) := injOn_pow hq hQ B E hwrap
  have h := Lagrange.coeff_eq_sum (s := digU B E) (v := fun u : ℤ => q ^ u) hinj (P := Polynomial.X ^ j)
    (by rw [Polynomial.degree_X_pow]; exact_mod_cast (by omega : j < (digU B E).card))
  rw [Polynomial.coeff_X_pow, if_neg (by omega)] at h
  rw [Hval, h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [_root_.one_zpow, mul_one, Polynomial.eval_X_pow, dPr, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    mul_comm (u : ℤ)]

/-- **Q22 for one quarter model**, from the group input -/
theorem quarter_shortTest_of (QM : QuarterModel m₁ m₂ m₃) (hG : QuarterGroupInput QM) :
    ∃ (η : ℝ) (q₀ Q₀ : ℕ), 0 < η ∧ 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∀ c : Idx m₁ m₂ m₃ → Polynomial (Fp m₁ m₂ m₃), (∀ a, ((c a).natDegree : ℝ) ≤ η * Q) →
      (∀ s ∈ Finset.Ico (Q / 4) Q, ∀ i j : Fin 3, i ≠ j →
        let ev := fun a => (c a).eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)))
        let pv := fun a : Idx m₁ m₂ m₃ => algebraMap _ (Fp m₁ m₂ m₃) (MvPolynomial.X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
        let hv := fun a => algebraMap ℂ (Fp m₁ m₂ m₃) (hVec QM.T Q s a)
        let ls := fun (l : Fin 3) (w : Idx m₁ m₂ m₃ → Fp m₁ m₂ m₃) =>
          ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), hv a * w a
        ls i ev * ls j pv = ls i pv * ls j ev) →
      ∃ g : Polynomial (Fp m₁ m₂ m₃), ∀ a,
        c a = g * Polynomial.C (algebraMap _ (Fp m₁ m₂ m₃) (MvPolynomial.X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ)) := by
  classical
  obtain ⟨q₀, hq₀, Hgrid⟩ := exists_listGrid2 QM
  set n := m₁ + m₂ + m₃
  have hn : 0 < n := by have := QM.counts; omega
  refine ⟨1 / (16 * q₀ * n ^ 2), q₀, 16 * q₀ * n ^ 4 + 4, by positivity, hq₀, ?_⟩
  intro Q _ hadm hQ0 c hc hplanner
  have hQ : 0 < Q := hadm.1
  have hq2 : 2 * q₀ ≤ Q := by
    have : q₀ ≤ q₀ * n ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
    have : 16 * q₀ * n ^ 4 = 16 * (q₀ * n ^ 4) := by ring
    omega
  set d := ⌊1 / (16 * q₀ * n ^ 2 : ℝ) * Q⌋₊
  have hcd : ∀ a, (c a).natDegree ≤ d := fun a => Nat.le_floor (hc a)
  have h16 : 16 * q₀ * (n ^ 2 * d) ≤ Q := by
    have h1 : (d : ℝ) ≤ 1 / (16 * q₀ * n ^ 2 : ℝ) * Q := Nat.floor_le (by positivity)
    have hpos : (0 : ℝ) < 16 * q₀ * n ^ 2 := by positivity
    have h2 : (16 * q₀ * (n ^ 2 * d) : ℝ) ≤ Q := by
      calc (16 * q₀ * (n ^ 2 * d) : ℝ) = (16 * q₀ * n ^ 2) * d := by ring
        _ ≤ (16 * q₀ * n ^ 2) * (1 / (16 * q₀ * n ^ 2 : ℝ) * Q) := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = Q := by field_simp
    exact_mod_cast h2
  set pv : Idx m₁ m₂ m₃ → Fp m₁ m₂ m₃ := fun a =>
    algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃) (MvPolynomial.X a)
  have hpv : ∀ a, pv a ≠ 0 := fun a h =>
    MvPolynomial.X_ne_zero a ((IsFractionRing.injective (MvPolynomial (Idx m₁ m₂ m₃) ℂ) (Fp m₁ m₂ m₃))
      (h.trans (map_zero _).symm))
  -- one pair of lists
  have hpair : ∀ i j : Fin 3, i ≠ j → ∀ (x : ListIdx m₁ m₂ m₃ i) (y : ListIdx m₁ m₂ m₃ j),
      c x.1 * C (pv y.1) = C (pv x.1) * c y.1 := by
    intro i j hij
    obtain ⟨mi, ei, Bi, Ei, hBEi, hgapi, hwrapi, hdigi, hUi, hji, hRi, hBsi, hEsi, hBdi, hEdi, h4⟩ :=
      Hgrid Q hadm hq2 i
    obtain ⟨mj, ej, Bj, Ej, hBEj, hgapj, hwrapj, hdigj, hUj, hjj, hRj, hBsj, hEsj, hBdj, hEdj, -⟩ :=
      Hgrid Q hadm hq2 j
    have hq := isPrimitiveRoot_zeta Q
    have hcardi : Fintype.card (ListIdx m₁ m₂ m₃ i) = mi := by rw [Fintype.card_congr ei, Fintype.card_fin]
    have hcardj : Fintype.card (ListIdx m₁ m₂ m₃ j) = mj := by rw [Fintype.card_congr ej, Fintype.card_fin]
    have hmi2 := two_le_card_listIdx QM i
    have hmj2 := two_le_card_listIdx QM j
    rw [hcardi] at hmi2
    rw [hcardj] at hmj2
    have hmi := card_listIdx_le (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) i
    have hmj := card_listIdx_le (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) j
    rw [hcardi] at hmi
    rw [hcardj] at hmj
    obtain ⟨hJQ, hJ4⟩ := consts_ok hq₀ hmi hmj h16 hQ0
    have hpow : ∀ {ι : Type} (F : ι → ℤ), (∀ a, (Q : ℤ) ∣ F a * q₀) → ∀ a, (zeta Q ^ F a) ^ q₀ = 1 := by
      intro ι F hF a
      rw [← zpow_natCast, ← _root_.zpow_mul]
      exact (hq.zpow_eq_one_iff_dvd _).2 (hF a)
    refine pair_rel (k := Fp m₁ m₂ m₃) ei ej hq hQ Bi Ei hBEi hgapi hwrapi Bj Ej hBEj hgapj hwrapj
      (by omega) (by omega) hRi hRj h4.symm hq₀ (hpow Bi hBdi) (hpow Ei hEdi) (hpow Bj hBdj) (hpow Ej hEdj)
      (fun x => c x.1) (fun y => c y.1) (fun x => pv x.1) (fun y => pv y.1) (d := d)
      (J := mi * mj * (d + 2 * (mi * mj))) (fun x => hcd _) (fun y => hcd _) le_rfl hJQ hJ4 ?_ ?_ ?_
    · -- relations
      intro s hs1 hs2
      have hpl : let ev := fun a => (c a).eval (algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)))
          let pv := fun a : Idx m₁ m₂ m₃ =>
            algebraMap _ (Fp m₁ m₂ m₃) (MvPolynomial.X a : MvPolynomial (Idx m₁ m₂ m₃) ℂ)
          let hv := fun a => algebraMap ℂ (Fp m₁ m₂ m₃) (hVec QM.T Q s a)
          let ls := fun (l : Fin 3) (w : Idx m₁ m₂ m₃ → Fp m₁ m₂ m₃) =>
            ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), hv a * w a
          ls i ev * ls j pv = ls i pv * ls j ev := by
        rcases Nat.lt_or_ge s Q with hsQ | hsQ
        · exact hplanner s (Finset.mem_Ico.2 ⟨by omega, hsQ⟩) i j hij
        · -- `s = Q`: `h(ζ^Q) = h(1) = 0`, the relation is trivial
          have hsQ' : s = Q := le_antisymm hs2 hsQ
          have hQ4 : 1 ≤ Q / 4 := by omega
          have hz : ∀ (l : Fin 3) {m : ℕ} (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ),
              (∀ a, B a ≤ E a) → (∀ a a', e a < e a' → E a + 1 < B a') → (∀ a a', E a' + 1 < B a + Q) →
              (∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a)) →
              QM.T.digitsOfList Q (fun _ => true) l = digU B E →
              (∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) → ∑ a, (E a - B a).toNat = Q / 4 →
              ∀ x : ListIdx m₁ m₂ m₃ l, hVec QM.T Q s x.1 = 0 := by
            intro l m e B E hBE hgap hwrap hdig hU hj hR x
            rw [hVec_eq QM Q l e B E hBE (hord_of_gap e B E hgap) (hwrap_of B E hwrap) hdig hU hj s x, hv,
              hsQ', zpow_natCast, hq.pow_eq_one]
            refine Hval_one_eq_zero hq hQ B E (hwrap_of B E hwrap) _ ?_
            rw [card_digU' e hQ B E hBE hgap hwrap, hR]
            have := (e x).isLt
            omega
          intro ev pv hv ls
          have h0 : ∀ l, (l = i ∨ l = j) → ∀ w, ls l w = 0 := by
            intro l hl w
            refine Finset.sum_eq_zero fun a ha => ?_
            have hla := (Finset.mem_filter.1 ha).2
            have : hVec QM.T Q s a = 0 := by
              rcases hl with rfl | rfl
              · exact hz _ ei Bi Ei hBEi hgapi hwrapi hdigi hUi hji hRi ⟨a, hla⟩
              · exact hz _ ej Bj Ej hBEj hgapj hwrapj hdigj hUj hjj hRj ⟨a, hla⟩
            simp only [hv, this, map_zero, zero_mul]
          rw [h0 i (Or.inl rfl), h0 i (Or.inl rfl), zero_mul, zero_mul]
      simp only at hpl
      have hhv : ∀ (l : Fin 3) {m : ℕ} (e : ListIdx m₁ m₂ m₃ l ≃ Fin m) (B E : ListIdx m₁ m₂ m₃ l → ℤ),
          (∀ a, B a ≤ E a) → (∀ a a', e a < e a' → E a + 1 < B a') → (∀ a a', E a' + 1 < B a + Q) →
          (∀ a : ListIdx m₁ m₂ m₃ l, QM.T.digitsOfArc Q (fun _ => true) a.1 = Finset.Icc (B a) (E a)) →
          QM.T.digitsOfList Q (fun _ => true) l = digU B E →
          (∀ a : ListIdx m₁ m₂ m₃ l, jIndex a.1 = (e a : ℕ)) →
          ∀ x : ListIdx m₁ m₂ m₃ l, hk (k := Fp m₁ m₂ m₃) e (zeta Q) B E s x =
            algebraMap ℂ (Fp m₁ m₂ m₃) (hVec QM.T Q s x.1) := by
        intro l m e B E hBE hgap hwrap hdig hU hj x
        rw [hk, hVec_eq QM Q l e B E hBE (hord_of_gap e B E hgap) (hwrap_of B E hwrap) hdig hU hj s x]
      have ht : algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q) ^ s = algebraMap ℂ (Fp m₁ m₂ m₃) (zeta Q ^ (s : ℤ)) := by
        rw [zpow_natCast, map_pow]
      simp only [Hf, hhv i ei Bi Ei hBEi hgapi hwrapi hdigi hUi hji,
        hhv j ej Bj Ej hBEj hgapj hwrapj hdigj hUj hjj, ht, eval_sub, eval_mul, eval_C, Fintype.sum_prod_type]
      rw [sum_filter_list, sum_filter_list, sum_filter_list, sum_filter_list] at hpl
      rw [← sub_eq_zero] at hpl
      rw [← hpl]
      simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    · -- the group input
      have := hG i j hij (Fp m₁ m₂ m₃)
      rwa [← CBr_eq QM Q i ei Bi hji hBsi, ← CBr_eq QM Q j ej Bj hjj hBsj, ← CEr_eq QM Q i ei Ei hji hEsi,
        ← CEr_eq QM Q j ej Ej hjj hEsj] at this
    · -- genericity of `p`
      intro φm ψm h1 h2
      obtain ⟨x0, y0, hxy⟩ : ∃ x0 y0 : ListIdx m₁ m₂ m₃ i, x0 ≠ y0 := by
        have : 1 < Fintype.card (ListIdx m₁ m₂ m₃ i) := by rw [hcardi]; omega
        exact Fintype.exists_pair_of_one_lt_card this
      exact ⟨x0, hpv _, Or.inl ⟨y0, generic_p i j hij x0 y0 hxy φm ψm h1⟩⟩
  -- one `g` for all lists
  have hne : ∀ l : Fin 3, Nonempty (ListIdx m₁ m₂ m₃ l) := fun l =>
    Fintype.card_pos_iff.1 (by have := two_le_card_listIdx QM l; omega)
  obtain ⟨a0⟩ := hne 0
  obtain ⟨b0⟩ := hne 1
  have hkey : ∀ a : Idx m₁ m₂ m₃, c a * C (pv a0.1) = C (pv a) * c a0.1 := by
    intro a
    by_cases ha : listOf a = 0
    · -- through a coordinate of list `1`
      have e1 := hpair (listOf a) 1 (by rw [ha]; decide) ⟨a, rfl⟩ b0
      have e2 := hpair 0 1 (by decide) a0 b0
      simp only at e1 e2
      apply mul_left_cancel₀ (C_ne_zero.2 (hpv b0.1))
      linear_combination C (pv a0.1) * e1 - C (pv a) * e2
    · have := hpair (listOf a) 0 ha ⟨a, rfl⟩ a0
      simpa using this
  refine ⟨C (pv a0.1)⁻¹ * c a0.1, fun a => ?_⟩
  apply mul_right_cancel₀ (C_ne_zero.2 (hpv a0.1))
  rw [hkey a]
  rw [show C (pv a0.1)⁻¹ * c a0.1 * C (pv a) * C (pv a0.1) =
    (C (pv a0.1)⁻¹ * C (pv a0.1)) * (C (pv a) * c a0.1) by ring, ← C_mul, inv_mul_cancel₀ (hpv _), C_1,
    one_mul]

/-- **Q22, the original statement**, from the group input for every quarter model -/
theorem quarter_shortTest_proof
    (hG : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), QuarterGroupInput QM) :
    quarter_shortTestStatement :=
  fun _hQU QM => quarter_shortTest_of QM (hG QM)

end Circle.QC
