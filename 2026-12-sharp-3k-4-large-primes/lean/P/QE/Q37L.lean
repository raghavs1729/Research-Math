import P.QB.Q37Strong

/-!
# QE/Q37L — **Statement finding on `Q37Incidence`**, the corrected form `Q37IncidenceL`, and `Q37Strong` from it

## Statement finding (field `incidence` of `QuarterOpenHyps`, `Circle.QB.Q37Incidence`, `QB/Q37Strong.lean`)
`Q37Incidence` asks, for **every** generic property `G` of the coefficients of **all three lists**, for a point `x`
with `G(x)` and `Q/4 ≥ 1` points `t_ξ ≠ 0` with `f_i(t_ξ^Q, X_i(t_ξ)) = 0` for all three lists `i` (field `eq2`).
This is false: the root polynomials `P_i(T) = f_i(T^Q, X_i(T))` involve disjoint sets of coefficients, so for generic
coefficients `P_0` and `P_1` have no common nonzero root. (Fix generic `X_0`; `P_0` has finitely many nonzero roots
`t_1, …, t_k`; for each `t_j` the value `X_1(t_j)` ranges over all of `ℂ^{m}` and `f_1(t_j^Q, ·) ≢ 0`, since `f_1`
is irreducible, involves `x` and is not divisible by `z − t_j^Q`; so the set of coefficients with a common nonzero
root lies in a proper Zariski-closed set, the projection of an incidence variety of smaller dimension, and its
complement `G` is generic in the sense of `Generically`.) With that `G`, no point of the incidence exists.

The source claims less: `lem:w3-incidence`(a) (paper part w3-roots): the projection of the incidence `𝓘` to the
coefficients of **any one list** is a submersion near the start; `lem:w3-unmarked`: "the coefficients of list `i` at
a generic point of `𝓘` are generic". **Corrected statement `Q37IncidenceL`**: the same as `Q37Incidence`, with `G`
required to depend only on the coefficients of list `l` (`ListLocal l G`). Exact difference: the extra hypothesis
`ListLocal l G`. (`Q37Incidence → Q37IncidenceL` trivially: the corrected statement is weaker.)

The only use of the field, `q37Strong_of`, applies it to `G = GenericRows ∧ (list sums ≠ 0)`, which depends only
on list `l` (`genericRows_congr`, `sumNe_congr`); so `q37Strong_of'` gives `Q37Strong` from `Q37IncidenceL`.
-/

open MvPolynomial Module

noncomputable section

namespace Circle.QE

open Circle Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- `G` depends only on the coefficients of list `l` -/
def ListLocal (l : Fin 3) (G : (Idx m₁ m₂ m₃ × ℤ → ℂ) → Prop) : Prop :=
  ∀ ξ ξ' : Idx m₁ m₂ m₃ × ℤ → ℂ, (∀ v u, listOf v = l → ξ (v, u) = ξ' (v, u)) → G ξ → G ξ'

/-- **corrected `Q37Incidence`**: genericity of the coefficients of list `l` only (`lem:w3-incidence`(a)) -/
def Q37IncidenceL : Prop :=
  QuarterUnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T)
    (l : Fin 3), 1 / 2 < width QM.T 1 (S3.f l) → ∀ (d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ),
    CoverData1 QM S3 l d F →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, Admissible q₀ Q → 4 * d ∣ Q → Q₀ ≤ Q →
      ∀ G : (Idx m₁ m₂ m₃ × ℤ → ℂ) → Prop, Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) G →
        ListLocal l G →
        ∃ (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (tm : Fin (Q / 4) → ℂ),
          G (fun p => x p.1 p.2) ∧ IncidencePoint QM S3 l Q d F x tm

/-- the corrected statement is weaker than the original -/
theorem q37IncidenceL_of (h : Q37Incidence) : Q37IncidenceL := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₀, Q₀, hq₀, h'⟩ := h hQU QM S3 l hW d F hCD
  exact ⟨q₀, Q₀, hq₀, fun Q hQ h4 hQ0 G hG _ => h' Q hQ h4 hQ0 G hG⟩

/-! ### dependence on list `l` only -/

section Congr

variable {T : Trio m₁ m₂ m₃} {Q : ℕ} {l : Fin 3} {x x' : Idx m₁ m₂ m₃ → ℤ → ℂ}

theorem evalArr_congr (hx : ∀ v u, listOf v = l → x v u = x' v u) (t : ℂ) {v : Idx m₁ m₂ m₃}
    (hv : listOf v = l) : evalArr T Q x t v = evalArr T Q x' t v := by
  simp only [evalArr]
  exact Finset.sum_congr rfl fun u _ => by rw [hx v u hv]

theorem eval_congr_list {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : OnlyList l g)
    (hx : ∀ v u, listOf v = l → x v u = x' v u) (z t : ℂ) :
    eval (fun o => Option.elim o z (evalArr T Q x t)) g = eval (fun o => Option.elim o z (evalArr T Q x' t)) g := by
  rw [eval_eq, eval_eq]
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  refine Finset.prod_congr rfl fun o ho => ?_
  rcases o with _ | a
  · rfl
  · have ha : listOf a = l := hg c hc a (Finsupp.mem_support_iff.1 ho)
    simp only [Option.elim]
    rw [evalArr_congr hx t ha]

theorem onlyList_pderiv {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f) (v : Idx m₁ m₂ m₃) :
    OnlyList l (pderiv (some v) f) := by
  classical
  intro c hc a ha
  rw [mem_support_iff, coeff_pderiv] at hc
  refine hf _ (mem_support_iff.2 (left_ne_zero_of_mul hc)) a ?_
  simp only [Finsupp.add_apply]
  omega

theorem evalAt_congr {g : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hg : OnlyList l g)
    (hx : ∀ v u, listOf v = l → x v u = x' v u) (t : ℂ) : evalAt T Q x t g = evalAt T Q x' t g :=
  eval_congr_list hg hx _ t

theorem phSet_congr {d : ℕ} {F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hF : OnlyList l F)
    (hx : ∀ v u, listOf v = l → x v u = x' v u) (j : Fin d) : phSet T Q d F j x = phSet T Q d F j x' := by
  ext t
  simp only [phSet, Set.mem_setOf_eq, phaseVal]
  rw [eval_congr_list hF hx]

theorem rowAt_congr {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hf : OnlyList l f)
    (hx : ∀ v u, listOf v = l → x v u = x' v u) : rowAt T Q f l x = rowAt T Q f l x' := by
  funext t
  simp only [rowAt]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [evalAt_congr (onlyList_pderiv hf _) hx]

theorem genericRows_congr {d : ℕ} {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {W : ℝ} (hf : OnlyList l f)
    (hF : OnlyList l F) (hx : ∀ v u, listOf v = l → x v u = x' v u)
    (h : GenericRows T Q d f F l W x) : GenericRows T Q d f F l W x' := by
  have hph := phSet_congr (T := T) (Q := Q) (d := d) hF hx
  have hev := fun t => evalAt_congr (T := T) (Q := Q) hf hx t
  have hevd := fun v t => evalAt_congr (T := T) (Q := Q) (onlyList_pderiv hf v) hx t
  refine ⟨fun j => ?_, fun j => ?_, fun j j' t hjj => ?_, fun y hy => ?_, fun S S' hS hS' hc hi => ?_⟩
  · rw [← hph]; exact h.fin j
  · rw [← hph]; exact h.card j
  · rw [← hph, ← hph]; exact h.disj j j' t hjj
  · obtain ⟨c, hc⟩ := h.kernel_all y fun t ht hft => by
      rw [hev] at hft
      simpa only [hevd] using hy t ht hft
    exact ⟨c, fun v hv u hu => by rw [hc v hv u hu, hx v u hv]⟩
  · rw [← rowAt_congr hf hx] at hi ⊢
    refine h.sym S S' (fun t ht => ?_) (fun t ht => ?_) (fun j => ?_) hi
    · rw [hev]; exact hS t ht
    · rw [hev]; exact hS' t ht
    · rw [hph]; exact hc j

theorem sumNe_congr (hx : ∀ v u, listOf v = l → x v u = x' v u) (ζ : ℂ) :
    listSum l (evalArr T Q x ζ) = listSum l (evalArr T Q x' ζ) := by
  simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun v hv => evalArr_congr hx ζ (Finset.mem_filter.1 hv).2

end Congr

/-- **`Q37Strong` from `Q37Generic`, the corrected `Q37IncidenceL` and `quarter_cover`** (`q37Strong_of`
with the corrected input; the proof is the quarter reduction's, the generic property used is list-local) -/
theorem q37Strong_of' (hcov : CoverItem) (hgen : Q37Generic) (hinc : Q37IncidenceL) : Q37Strong := by
  intro hQU m₁ m₂ m₃ QM S3 l hW
  obtain ⟨d, hd, hF⟩ := hcov hQU QM S3
  obtain ⟨F, hF1, hF2, hF3, hF4, h7, hwid, -⟩ := hF l
  have hCD : CoverData1 QM S3 l d F := ⟨hd, hF1, hF2, hF3, hF4, h7, hwid⟩
  obtain ⟨q₁, Q₁, hq₁, hG⟩ := hgen hQU QM S3 l hW d F hCD
  obtain ⟨q₂, Q₂, hq₂, hI⟩ := hinc hQU QM S3 l hW d F hCD
  set W := width QM.T 1 (S3.f l) with hWdef
  have hm3 := three_le_mL QM l
  set m := mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l with hmdef
  obtain ⟨v₀, hv₀⟩ : ∃ v, listOf v = l := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < m by omega)
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  have hlen : 0 < QM.T.endOf v₀ - QM.T.startOf v₀ := by
    have := startOf_le_endOf QM.T v₀
    rcases v₀ with i | i | i
    · exact sub_pos.2 (QM.T.A.pos i)
    · exact sub_pos.2 (QM.T.B.pos i)
    · exact sub_pos.2 (QM.T.C.pos i)
  have hW2 : 0 < W - 1 / 2 := by linarith
  set Q₃ := ⌈((d : ℝ) * m) / (W - 1 / 2)⌉₊
  set Q₄ := ⌈1 / (QM.T.endOf v₀ - QM.T.startOf v₀)⌉₊
  refine ⟨4 * d * q₁ * q₂, Q₁ + Q₂ + Q₃ + Q₄, by positivity, fun Q hQ hQ0 => ?_⟩
  obtain ⟨hQpos, hdvd⟩ := hQ
  have h4d : 4 * d ∣ Q := dvd_trans (Dvd.intro (q₁ * q₂) (by ring)) hdvd
  have hA1 : Admissible q₁ Q := ⟨hQpos, dvd_trans (Dvd.intro (4 * d * q₂) (by ring)) hdvd⟩
  have hA2 : Admissible q₂ Q := ⟨hQpos, dvd_trans (Dvd.intro (4 * d * q₁) (by ring)) hdvd⟩
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have h4Q : 4 ∣ Q := dvd_trans (Dvd.intro d rfl) h4d
  have hQ3 : (Q₃ : ℝ) ≤ Q := by exact_mod_cast (show Q₃ ≤ Q by omega)
  have hQ4 : (Q₄ : ℝ) ≤ Q := by exact_mod_cast (show Q₄ ≤ Q by omega)
  have hdig : ⌈(Q : ℝ) * QM.T.startOf v₀⌉ ∈ fullDigits QM.T Q v₀ := by
    refine exists_digit QM.T v₀ ?_
    have h1 := Nat.le_ceil (1 / (QM.T.endOf v₀ - QM.T.startOf v₀))
    have h2 : 1 / (QM.T.endOf v₀ - QM.T.startOf v₀) ≤ Q := le_trans h1 hQ4
    rw [div_le_iff₀ hlen] at h2
    linarith
  have hf : OnlyList l (S3.f l) := (S3.hf l).1.1
  have hloc : ListLocal l fun ξ : Idx m₁ m₂ m₃ × ℤ → ℂ =>
      GenericRows QM.T Q d (S3.f l) F l (width QM.T 1 (S3.f l)) (fun a u => ξ (a, u)) ∧
        ∀ ζ : ℂ, ζ ^ Q = 1 → listSum l (evalArr QM.T Q (fun a u => ξ (a, u)) ζ) ≠ 0 := by
    intro ξ ξ' hξ ⟨h1, h2⟩
    refine ⟨genericRows_congr hf hF1 (fun v u hv => hξ v u hv) h1, fun ζ hζ => ?_⟩
    rw [← sumNe_congr (fun v u hv => hξ v u hv)]
    exact h2 ζ hζ
  obtain ⟨x, tm, ⟨hGx, hsum⟩, hP⟩ := hI Q hA2 h4d (by omega) _
    ((hG Q hA1 h4d (by omega)).and (generic_sumNe QM.T hQpos l hv₀ hdig)) hloc
  have hsum' : ∀ ζ : ℂ, ζ ^ Q = 1 → listSum l (evalArr QM.T Q x ζ) ≠ 0 := hsum
  refine ⟨x, tm, ⟨hP.inj, hP.ne_zero, hP.eq2, hP.off_grid, hP.rank_drop, hP.generic_rank,
    hP.unmarked, hsum', ?_⟩⟩
  -- (3)
  obtain ⟨n, hn⟩ := (S3.hf l).2.2.2
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  set j0 : Fin d := ⟨0, hd⟩
  set N := (phSet QM.T Q d F j0 x).ncard with hNdef
  have hNr : (N : ℝ) = Q * W / d := hGx.card j0
  have hN : ∀ j, (phSet QM.T Q d F j x).ncard = N := fun j => by
    have := hGx.card j
    exact_mod_cast this.trans hNr.symm
  have hxne : restr QM.T Q l x ≠ 0 := restr_ne_zero_of_sum (hsum' 1 (one_pow Q))
  have hQ4r : ((Q / 4 : ℕ) : ℝ) = Q / 4 := by
    rw [Nat.cast_div h4Q (by norm_num)]; norm_num
  have hQ4dr : ((Q / (4 * d) : ℕ) : ℝ) = Q / (4 * d) := by
    rw [Nat.cast_div h4d (by positivity)]; push_cast; ring
  have hdim : finrank ℂ (DV QM.T Q l) ≤ Q / 4 + m := by
    have h := finrank_DV_le QM.T Q l
    rw [listMass] at h
    have : (finrank ℂ (DV QM.T Q l) : ℝ) ≤ ((Q / 4 + m : ℕ) : ℝ) := by
      push_cast; rw [hQ4r]; linarith
    exact_mod_cast this
  have hcount : 2 * (Q / (4 * d)) + (m - 1) ≤ N := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hQd : (d : ℝ) * m ≤ Q * (W - 1 / 2) := by
      have h1 := Nat.le_ceil (((d : ℝ) * m) / (W - 1 / 2))
      have h2 : ((d : ℝ) * m) / (W - 1 / 2) ≤ Q := le_trans h1 hQ3
      rwa [div_le_iff₀ hW2] at h2
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have : ((2 * (Q / (4 * d)) + (m - 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      rw [hQ4dr, hm1, hNr]
      have : (Q : ℝ) / d * W - 2 * (Q / (4 * d)) = Q * (W - 1 / 2) / d := by field_simp; ring
      have h3 : (m : ℝ) ≤ Q * (W - 1 / 2) / d := by
        rw [le_div_iff₀ hdpos]; linarith
      have : (Q : ℝ) * W / d = Q / d * W := by ring
      linarith
    exact_mod_cast this
  exact eq3_of_genericRows QM.T hdQ hf hn h7 hGx tm hP.inj hP.ne_zero (fun ξ => hP.eq2 ξ l)
    hP.marked_indep hP.marked_phase hN hxne (by omega) hdim hcount

end Circle.QE
