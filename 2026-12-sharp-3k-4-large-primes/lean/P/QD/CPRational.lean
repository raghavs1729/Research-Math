import P.QD.QGScalarPre
import P.QD.CPFamily
import P.QD.CPGeneric

/-!
# QD/CPRational — `L_i ∩ ker n_i` has a spanning family polynomial in `(w, x)`; the list-level parametrization

Source: `w3-norm.tex` l.213–218. "The `n_i` are rational in `(w,x)` (`n_i` is proportional to `α_i = d_i log S_*`) and
`L_i` is the kernel on `D_i` of the differential of `x ↦ n`, so `L_i ∩ ker n_i` has a basis rational in `(w,x)`."

For the quarter separation data `pre : QSepCoverPre`, `(Num, Den)` a representation of `S_*` in `(w,x)`
(`q_exists_rep_sval`), `f : ℂ(w,x) → K̄` the extension of `evw w`:

* `mem_range_Dx`, `nv_mem_range`: the range of `f` is stable under `∂_b`; `n_i(a)` lies in it.
* `potKer_iff`: for `y` with `n_i(y) = 0`: `y ∈ L_i ⇔ y` is on list `i` and `Σ_a ∂_b n_i(a) y_a = 0` for all `b`.
* `exists_family`: `N_1, …, N_k : Idx → ℂ[w,x]` with `{y ∈ L_i : n_i(y) = 0} = {Σ_r c_r evw(N_r) : c ∈ K̄^k}`.
* `listParam_of_pre`: `ListParam i (pre.F i)` from `pre.hvan` and a generic point of `{F_i = 0}` in `L_i ∩ ker n_i`.
-/

open MvPolynomial

noncomputable section

namespace Circle.CP

open S45 S45.Sep QD

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

theorem evw_injective {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) :
    Function.Injective (evw (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) w) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra h0
  exact evw_ne_zero hd hw h0 hp

/-- the extension of `evw w` to `ℂ(w, x)` -/
def fW {w : 𝕂} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none)) : Kzx m₁ m₂ m₃ →+* 𝕂 :=
  IsFractionRing.lift (g := (evw w : Pwx m₁ m₂ m₃ →+* 𝕂)) (evw_injective hd hw)

section Range

variable {w : Kbar m₁ m₂ m₃} {d : ℕ} (hd : 0 < d) (hw : w ^ d = polyBar (X none))

theorem fW_algebraMap (p : Pwx m₁ m₂ m₃) :
    fW hd hw (algebraMap (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃) p) = evw w p := by
  exact IsFractionRing.lift_algebraMap _ p

theorem evw_mem (p : Pwx m₁ m₂ m₃) : evw w p ∈ (fW hd hw).fieldRange :=
  ⟨algebraMap (Pwx m₁ m₂ m₃) (Kzx m₁ m₂ m₃) p, fW_algebraMap hd hw p⟩

/-- the range of `f` is stable under the derivations -/
theorem mem_range_Dx (hDx : PdExt Dx) (b : Idx m₁ m₂ m₃) {x : 𝕂} (hx : x ∈ (fW hd hw).fieldRange) :
    Dx b x ∈ (fW hd hw).fieldRange := by
  obtain ⟨κ, rfl⟩ := hx
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := Pwx m₁ m₂ m₃) κ
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hv : evw w Q ≠ 0 := evw_ne_zero hd hw hQ0
  rw [map_div₀, fW_algebraMap, fW_algebraMap]
  -- `x v = u`
  have h1 : Dx b (evw w P / evw w Q * evw w Q) = Dx b (evw w P) := by rw [div_mul_cancel₀ _ hv]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : Dx b (evw w P / evw w Q) =
      (Dx b (evw w P) - evw w P / evw w Q * Dx b (evw w Q)) / evw w Q := by
    rw [eq_div_iff hv, ← h1]; ring
  rw [h2, Dx_evw hDx hd hw, Dx_evw hDx hd hw]
  exact div_mem (sub_mem (evw_mem hd hw _) (mul_mem (div_mem (evw_mem hd hw _) (evw_mem hd hw _))
    (evw_mem hd hw _))) (evw_mem hd hw _)

end Range

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)}

/-- `n_i(x_i) ≠ 0` -/
theorem s_ne (pre : QSepCoverPre QM S3 ED Δ Dx) (i : Fin 3) :
    ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = i), pre.AF.nv i b * xF 𝕂 QM.T b ≠ 0 := by
  have h := pre.hS
  rw [Sval] at h
  exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)

/-- **the conormals are rational in `(w, x)`** -/
theorem nv_mem_range (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (pre : QSepCoverPre QM S3 ED Δ Dx)
    (i : Fin 3) (a : Idx m₁ m₂ m₃) : pre.AF.nv i a ∈ (fW pre.hd pre.hw).fieldRange := by
  obtain ⟨Num, Den, hDen, hrat, -⟩ := q_exists_rep_sval hΔ hDx (pre.toIn hDx)
  have hrat' : Sval 𝕂 QM.T pre.AF.ρ pre.AF.nv * evw pre.w Den = evw pre.w Num := hrat
  set S := Sval 𝕂 QM.T pre.AF.ρ pre.AF.nv with hSdef
  have hS0 : S ≠ 0 := pre.hS
  have hDv : evw pre.w Den ≠ 0 := evw_ne_zero pre.hd pre.hw hDen
  have hSr : S ∈ (fW pre.hd pre.hw).fieldRange := by
    have : S = evw pre.w Num / evw pre.w Den := by rw [eq_div_iff hDv, hrat']
    rw [this]
    exact div_mem (evw_mem _ _ _) (evw_mem _ _ _)
  have hal : ∀ c, listOf c = i → alphaLog 𝕂 QM.T pre.AF.nv i c ∈ (fW pre.hd pre.hw).fieldRange := by
    intro c hc
    have h1 := pre.hi i c hc
    have : alphaLog 𝕂 QM.T pre.AF.nv i c = Dx c S / S := by rw [eq_div_iff hS0, h1]
    rw [this]
    exact div_mem (mem_range_Dx pre.hd pre.hw hDx c hSr) hSr
  set si := ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = i), pre.AF.nv i b * xF 𝕂 QM.T b
    with hsi
  have hsi0 : si ≠ 0 := s_ne pre i
  have hsr : si ∈ (fW pre.hd pre.hw).fieldRange := by
    have h1 := hal (pre.AF.e i) (pre.AF.e_list i)
    have h2 : alphaLog 𝕂 QM.T pre.AF.nv i (pre.AF.e i) = si⁻¹ := by
      show pre.AF.nv i (pre.AF.e i) / si = si⁻¹
      rw [pre.AF.normed, one_div]
    rw [h2] at h1
    have := inv_mem h1
    rwa [inv_inv] at this
  by_cases ha : listOf a = i
  · have h1 : pre.AF.nv i a = alphaLog 𝕂 QM.T pre.AF.nv i a * si := by
      show pre.AF.nv i a = pre.AF.nv i a / si * si
      rw [div_mul_cancel₀ _ hsi0]
    rw [h1]
    exact mul_mem (hal a ha) hsr
  · rw [nv_off pre.AF i a ha]
    exact zero_mem _

/-- for `y` with `n_i(y) = 0`: membership in `L_i` -/
theorem potKer_iff (pre : QSepCoverPre QM S3 ED Δ Dx) (i : Fin 3) (y : Idx m₁ m₂ m₃ → 𝕂)
    (hn : ∑ a, pre.AF.nv i a * y a = 0) :
    y ∈ potKer pre.AF i ↔ (∀ a, listOf a ≠ i → y a = 0) ∧ ∀ b, ∑ a, Dx b (pre.AF.nv i a) * y a = 0 := by
  have hal : ∑ a, alphaLog 𝕂 QM.T pre.AF.nv i a * y a = 0 := by
    have : ∀ a, alphaLog 𝕂 QM.T pre.AF.nv i a * y a = pre.AF.nv i a * y a /
        ∑ b ∈ Finset.univ.filter (fun b : Idx m₁ m₂ m₃ => listOf b = i), pre.AF.nv i b * xF 𝕂 QM.T b := by
      intro a
      show pre.AF.nv i a / _ * y a = _
      ring
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_div, hn, zero_div]
  have hlp : y = listPart i y ↔ ∀ a, listOf a ≠ i → y a = 0 := by
    constructor
    · intro h a ha
      rw [h]
      show (if listOf a = i then y a else 0) = 0
      rw [if_neg ha]
    · intro h
      funext a
      show y a = if listOf a = i then y a else 0
      split_ifs with ha
      · rfl
      · exact h a ha
  show (y = listPart i y ∧
    ∀ b, ∑ a, Dx b (pre.AF.nv i a) *
      ((y - (∑ a, alphaLog 𝕂 QM.T pre.AF.nv i a * y a) • listPart i (fun a => xBar a) :
        Idx m₁ m₂ m₃ → 𝕂)) a = 0) ↔ _
  rw [hal, zero_smul, sub_zero, hlp]

/-- **a spanning family of `L_i ∩ ker n_i`, polynomial in `(w, x)`** -/
theorem exists_family (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (pre : QSepCoverPre QM S3 ED Δ Dx)
    (i : Fin 3) :
    ∃ (k : ℕ) (N : Fin k → Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃),
      (∀ c : Fin k → 𝕂, (fun a => ∑ r, c r * evw pre.w (N r a)) ∈ potKer pre.AF i ∧
        ∑ a, pre.AF.nv i a * ∑ r, c r * evw pre.w (N r a) = 0) ∧
      ∀ y ∈ potKer pre.AF i, ∑ a, pre.AF.nv i a * y a = 0 →
        ∃ c : Fin k → 𝕂, ∀ a, y a = ∑ r, c r * evw pre.w (N r a) := by
  classical
  set f := fW pre.hd pre.hw with hf
  have h1 : ∀ a, ∃ ν : Kzx m₁ m₂ m₃, f ν = pre.AF.nv i a := fun a => nv_mem_range hΔ hDx pre i a
  choose ν hν using h1
  have h2 : ∀ b a, ∃ μ : Kzx m₁ m₂ m₃, f μ = Dx b (pre.AF.nv i a) := fun b a =>
    mem_range_Dx pre.hd pre.hw hDx b (nv_mem_range hΔ hDx pre i a)
  choose μ hμ using h2
  -- the system
  let A : Idx m₁ m₂ m₃ ⊕ (Unit ⊕ Idx m₁ m₂ m₃) → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ := fun r a =>
    match r with
    | Sum.inl a₀ => if a = a₀ ∧ listOf a₀ ≠ i then 1 else 0
    | Sum.inr (Sum.inl _) => ν a
    | Sum.inr (Sum.inr b) => μ b a
  have hrow : ∀ (y : Idx m₁ m₂ m₃ → 𝕂) (a₀ : Idx m₁ m₂ m₃),
      ∑ a, f (A (Sum.inl a₀) a) * y a = if listOf a₀ ≠ i then y a₀ else 0 := by
    intro y a₀
    by_cases h : listOf a₀ ≠ i
    · rw [if_pos h, Finset.sum_eq_single a₀]
      · show f (if a₀ = a₀ ∧ listOf a₀ ≠ i then 1 else 0) * y a₀ = y a₀
        rw [if_pos ⟨rfl, h⟩, map_one, one_mul]
      · intro a _ ha
        show f (if a = a₀ ∧ listOf a₀ ≠ i then 1 else 0) * y a = 0
        rw [if_neg (fun hh => ha hh.1), map_zero, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun a _ => ?_
      show f (if a = a₀ ∧ listOf a₀ ≠ i then 1 else 0) * y a = 0
      rw [if_neg (fun hh => h hh.2), map_zero, zero_mul]
  have hsys : ∀ y : Idx m₁ m₂ m₃ → 𝕂, (∀ r, ∑ a, f (A r a) * y a = 0) ↔
      (y ∈ potKer pre.AF i ∧ ∑ a, pre.AF.nv i a * y a = 0) := by
    intro y
    constructor
    · intro h
      have hn : ∑ a, pre.AF.nv i a * y a = 0 := by
        have := h (Sum.inr (Sum.inl ()))
        simpa only [A, hν] using this
      refine ⟨(potKer_iff pre i y hn).2 ⟨fun a ha => ?_, fun b => ?_⟩, hn⟩
      · have := h (Sum.inl a)
        rw [hrow, if_pos ha] at this
        exact this
      · have := h (Sum.inr (Sum.inr b))
        simpa only [A, hμ] using this
    · rintro ⟨hy, hn⟩ r
      obtain ⟨h3, h4⟩ := (potKer_iff pre i y hn).1 hy
      rcases r with a₀ | _ | b
      · rw [hrow]
        split_ifs with ha
        · exact h3 a₀ ha
        · rfl
      · simpa only [A, hν] using hn
      · simpa only [A, hμ] using h4 b
  obtain ⟨k, N, hN1, hN2⟩ := exists_poly_family (K₀ := Kzx m₁ m₂ m₃)
    (evw pre.w : Pwx m₁ m₂ m₃ →+* 𝕂) (evw_injective pre.hd pre.hw) A
  refine ⟨k, N, fun c => (hsys _).1 fun r => hN1 c r, fun y hy hn => hN2 y ((hsys y).2 ⟨hy, hn⟩)⟩

/-- **the list-level parametrization of `F_i`** from the vanishing of `F_i(w,·)` on `L_i ∩ ker n_i` (`pre.hvan`) and a
generic point of `{F_i = 0}` in `L_i ∩ ker n_i` -/
theorem listParam_of_pre (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx) (pre : QSepCoverPre QM S3 ED Δ Dx)
    (i : Fin 3)
    (hgen : ∃ y₀ ∈ potKer pre.AF i, ∑ a, pre.AF.nv i a * y₀ a = 0 ∧
      ∀ G : Pwx m₁ m₂ m₃, OnlyList i G → aeval (ptY pre.w i y₀) G = 0 → pre.F i ∣ G) :
    ListParam i (pre.F i) := by
  obtain ⟨k, N, hN1, hN2⟩ := exists_family hΔ hDx pre i
  have : Infinite 𝕂 := Infinite.of_injective (algebraMap ℂ 𝕂) (algebraMap ℂ 𝕂).injective
  have hpt : ∀ c : Fin k → 𝕂, ptC (evw pre.w) i N c = ptY pre.w i (fun a => ∑ r, c r * evw pre.w (N r a)) := by
    intro c
    funext o
    rcases o with _ | a
    · show evw pre.w (X none) = pre.w
      exact evw_X_none _
    · show (if listOf a = i then ∑ r, c r * evw pre.w (N r a) else evw pre.w (X (some a))) =
        if listOf a = i then ∑ r, c r * evw pre.w (N r a) else polyBar (X (some a))
      rw [evw_X_some]
  refine listParam_of_generic (evw pre.w) i N (evw_injective pre.hd pre.hw) (pre.F i) (fun c => ?_) ?_
  · rw [hpt]
    exact pre.hvan i _ (hN1 c).1 (hN1 c).2
  · obtain ⟨y₀, hy₀, hn₀, hG⟩ := hgen
    obtain ⟨c₀, hc₀⟩ := hN2 y₀ hy₀ hn₀
    refine ⟨c₀, fun G hGl hG0 => hG G hGl ?_⟩
    rw [hpt] at hG0
    have : y₀ = fun a => ∑ r, c₀ r * evw pre.w (N r a) := funext hc₀
    rw [this]
    exact hG0

end Circle.CP
