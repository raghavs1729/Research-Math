import P.S45.GapGraph
import P.QD.QGScalar
import P.QD.QSepPinned

/-!
# S45/GraphCore — `u_l ∣ F_l(1, x)` over any trio, and at the quarter (QuarterSkeleton's `qgap_graph`)

Source: w2-a7.tex proof of Step A:cover (l.794–806); at the quarter w3-norm.tex (eq:w3-sep l.235–238). The algebra of
`graph_of_NC` (`P/S45/GapGraph.lean`), split off as **`graph_core`** over any trio: from a lowest-terms
`S_* = Num/Den`, the multiplicity split `Num = (∏ F_l) Num₁`, the chart at one, and the non-vanishing of every factor of
`Num₁` involving `x` at the generic point `genE` of `E` (`hgen`), every `u_l` divides `F_l(1, x)`.
`hgen` is model specific: prop:w2-sep (b) (circle `sepBQ_of`, quarter `q_sepBQ_of`) with B4.7 (d).

* **`q_graph_of`**: the quarter's `qgap_graph` from `QSepInputsNC` (the quarter separation inputs, which carry
  `qgap_mult`) and `QTangentEAt`.
-/

open MvPolynomial UniqueFactorizationMonoid

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

/-- **`u_l ∣ F_l(1, x)`, the algebra** (any trio) -/
theorem graph_core {F : Fin 3 → Pwx m₁ m₂ m₃} (hFl : ∀ l, OnlyList l (F l)) {Num Den Num₁ : Pwx m₁ m₂ m₃}
    (hNum : Num = (∏ l, F l) * Num₁) (hN1 : ∀ l, ¬ F l ∣ Num₁) (hN1' : atOne Num ≠ 0) {c : ℂ}
    (hchart : atOne Num = C c * (∏ l, uPoly l) * atOne Den)
    (hgen : ∀ q, Irreducible q → q ∣ Num₁ → InvolvesX q → aeval genE (atOne q) ≠ 0)
    (hne : ∀ i, (listI m₁ m₂ m₃ i).Nonempty) (i : Fin 3) : uPoly i ∣ atOne (F i) := by
  classical
  have hNum0 : Num ≠ 0 := fun h0 => hN1' (by rw [h0]; simp [atOne])
  have hN10 : Num₁ ≠ 0 := fun h0 => hNum0 (by rw [hNum, h0, mul_zero])
  have hgenN : aeval genE (atOne Num₁) ≠ 0 := by
    apply aeval_genE_atOne_ne hN10
    intro q hq hqd
    by_cases hqx : InvolvesX q
    · exact hgen q hq hqd hqx
    · obtain ⟨k, hk⟩ := atOne_const (K := q) fun o ho => by
        cases o with
        | none => rfl
        | some a => exact absurd ⟨a, ho⟩ hqx
      have hk0 : k ≠ 0 := by
        rintro rfl
        apply hN1'
        obtain ⟨r, hr⟩ := hqd
        rw [hNum, hr]
        have e : atOne ((∏ l, F l) * (q * r)) = atOne (∏ l, F l) * (atOne q * atOne r) := by
          unfold atOne; rw [map_mul, map_mul]
        rw [e, hk, C_0, zero_mul, mul_zero]
      rw [hk, aeval_C]
      exact (map_ne_zero _).2 hk0
  have hu : uPoly i ∣ atOne Num := by
    rw [hchart, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact ⟨C c * (∏ l ∈ Finset.univ.erase i, uPoly l) * atOne Den, by ring⟩
  have hproj0 : projU i (atOne Num) = 0 := by
    obtain ⟨g, hg⟩ := hu
    rw [hg, map_mul, projU_uPoly i (hne i), zero_mul]
  have hsplit : atOne Num = atOne (F i) * ((∏ l ∈ Finset.univ.erase i, atOne (F l)) * atOne Num₁) := by
    rw [hNum]
    have e : atOne ((∏ l, F l) * Num₁) = (∏ l, atOne (F l)) * atOne Num₁ := by
      unfold atOne; rw [map_mul, map_prod]
    rw [e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    ring
  have hrest : projU i ((∏ l ∈ Finset.univ.erase i, atOne (F l)) * atOne Num₁) ≠ 0 := by
    rw [map_mul, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l hl => ?_) ?_
    · rw [projU_atOne_of_onlyList (Finset.ne_of_mem_erase hl) (hFl l)]
      intro h0
      apply hN1'
      rw [hsplit, Finset.prod_eq_zero hl h0, zero_mul, mul_zero]
    · intro h0
      apply hgenN
      rw [← aeval_genE_projU i, h0, map_zero]
  rw [hsplit, map_mul] at hproj0
  have hpz : projU i (atOne (F i)) = 0 := (mul_eq_zero.1 hproj0).resolve_right hrest
  have h := dvd_sub_projU i (atOne (F i))
  rwa [hpz, sub_zero] at h

end Sep

end S45

namespace QD

open S45 S45.Sep

variable {m₁ m₂ m₃ : ℕ}

theorem quarter_listI_nonempty (QM : QuarterModel m₁ m₂ m₃) (i : Fin 3) : (listI m₁ m₂ m₃ i).Nonempty := by
  have h₁ : 0 < m₁ := lt_of_lt_of_le (by norm_num) QM.counts.1
  have h₂ : 0 < m₂ := lt_of_lt_of_le (by norm_num) QM.counts.2.1
  have h₃ : 0 < m₃ := lt_of_lt_of_le (by norm_num) QM.counts.2.2
  fin_cases i
  · exact ⟨Sum.inl ⟨0, h₁⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  · exact ⟨Sum.inr (Sum.inl ⟨0, h₂⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  · exact ⟨Sum.inr (Sum.inr ⟨0, h₃⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **the quarter's `qgap_graph`**: `u_l ∣ F_l(1, x)` from the quarter separation inputs and B4.7 (d) -/
theorem q_graph_of (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (inp : QSepInputsNC QM S3 ED Δ Dx)
    (hE : QTangentEAt ED Δ) (l : Fin 3) : uPoly l ∣ atOne (inp.F l) := by
  classical
  set inq := inp.toPre.toIn hDx with hinq
  have hpos : 0 < Δ.card := Finset.card_pos.2 ⟨inp.s₀, inp.hs₀⟩
  have hFl : ∀ l, OnlyList l (inp.F l) := fun l =>
    onlyList_of_dvd_cover hpos (S3.hf l).2.1.ne_zero (S3.hf l).1.1 (inp.hF l).2.1
  obtain ⟨Num, Den, hDen, hrat, hcop⟩ := q_exists_rep_sval hΔ hDx inq
  obtain ⟨Num₁, hNum, hN1⟩ := inp.hmult Num Den hDen hrat hcop
  obtain ⟨-, hN1', c, -, hchart⟩ := inp.hchart Num Den hDen hrat hcop
  have hN1Num : Num₁ ∣ Num * Den := by rw [hNum]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  refine graph_core hFl hNum hN1 hN1' hchart (fun q hq hqd hqx => ?_) (quarter_listI_nonempty QM) l
  obtain ⟨e, τ, hτw, hτc⟩ := q_exists_e_tau hΔ inq
  let src : QSepSource QM S3 ED Δ Dx := ⟨inq.s₀, inq.hs₀, inq.AF, inq.hS, inq.hi, inq.hii, inq.hiii,
    inq.d, inq.hd, inq.w, inq.hw, e, τ, hτw, hτc, Num, Den, hDen, hrat, hcop, q_pol_of hΔ inq, inq.F,
    inq.sepA⟩
  have hq1 : q * 1 ≠ 0 := by rw [mul_one]; exact hq.ne_zero
  obtain ⟨𝒟, h𝒟0, h𝒟fac, hprim, htan, -⟩ := q_sepBQ_of hΔ hDx src q 1 hq1 fun r hr hrq => by
    rw [mul_one] at hrq
    have hass := hr.associated_of_dvd hq hrq
    refine ⟨hrq.trans (hqd.trans hN1Num), ?_, fun i hrF => ?_⟩
    · obtain ⟨a, ha⟩ := hqx
      obtain ⟨u, hu⟩ := hass
      exact ⟨a, vars_subset_none_of_mul_unit u.isUnit (hu ▸ ha)⟩
    · have hFq : inp.F i ∣ q := ((hr.associated_of_dvd (inp.hF i).1 hrF).symm.trans hass).dvd
      exact hN1 i (hFq.trans hqd)
  have hd : 0 < src.d := src.hd
  have hΛ := (isNormOf_normDown hd 𝒟).ne_zero hd h𝒟0
  have hLE : aeval genE (atOne (normDown src.d 𝒟)) ≠ 0 := aeval_genE_atOne_ne hΛ fun r hr hrd =>
    hE r hr (prim_of_dvd_prim hprim hrd) (involvesX_of_dvd_prim hr hprim hrd) (htan r hr hrd)
  have hq𝒟 : q ∣ 𝒟 := h𝒟fac q hq (by rw [mul_one])
  have hq𝒟' : atOne q ∣ atOne 𝒟 := by unfold atOne; exact map_dvd _ hq𝒟
  obtain ⟨g, hg⟩ := hq𝒟'.trans (atOne_dvd_atOne_normDown hd 𝒟)
  intro h0
  apply hLE
  rw [hg, map_mul, h0, zero_mul]

end QD

end Circle
