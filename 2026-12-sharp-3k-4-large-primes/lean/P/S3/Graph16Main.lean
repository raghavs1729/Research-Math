import P.S3.Graph16Pen

/-!
# S3/Graph16Main — B3.16, Form 1: `GraphInput` (the graph eigenform is polar on every regular vector)

`polar_Y`: for every `Y'` in the `Ω`-span of `H`, with regular entries and list sums reducing to `r g`, the
`s λ_s(Y')` (`d_s ≥ 1`) are integral and reduce to `0` or `g`; if `g ≠ 0` exactly one of them reduces to `g`, with
`d_s = 1`. (Reduction of `s^N χ(μ/s)/det ω_J` is `μ^{N−2}(μ − g)²`: `pencil_cong`, `kvt_pencil`.)

`graphPolar_exists`: one index `sℓ` works for all `Y'` (the `Y₁ + Y₂` argument of w2-a6 l.931–937): this is
`O15.GraphPolar MM.T S3.Rsp ED sℓ`. `graphInput_proof : UnitaryRankBound → O15.GraphInput`.
-/

open Matrix MvPolynomial Circle
open scoped Polynomial

noncomputable section

namespace S3.G16

open PV PI O15

variable {m₁ m₂ m₃ : ℕ}

/-! ## reductions -/

theorem regRed_unique {f : Kst m₁ m₂ m₃} {g g' : Kvt m₁ m₂ m₃} (h : RegRed f g) (h' : RegRed f g') :
    g = g' := by
  have h1 := (regRed_val h).2
  have h2 := (regRed_val h').2
  have h3 : val (ψ (g - g')) < 1 := by
    rw [map_sub, show ψ g - ψ g' = (φ f - ψ g') - (φ f - ψ g) by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h1)
  by_contra hne
  rw [val_ψ_unit (sub_ne_zero.2 hne)] at h3
  exact lt_irrefl _ h3

theorem regRed_zero : RegRed (0 : Kst m₁ m₂ m₃) 0 :=
  ⟨0, 1, by simp, by simp, by simp⟩

theorem regRed_sum {ι : Type*} (S : Finset ι) (f : ι → Kst m₁ m₂ m₃) (g : ι → Kvt m₁ m₂ m₃)
    (h : ∀ i, RegRed (f i) (g i)) : RegRed (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using regRed_zero
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact regRed_add (h i) ih

/-- `ι_y J` over any field, by list sums -/
theorem contractJ_listSum {F : Type*} [Field F] (y : Idx m₁ m₂ m₃ → F) (a b : Idx m₁ m₂ m₃) :
    contract (Jform (F := F)) y a b = ∑ l, listSum l y * Fuchs.lcF l (listOf a) (listOf b) := by
  classical
  simp only [contract, Fuchs.Jform_eq_lcF]
  rw [← Finset.sum_fiberwise Finset.univ listOf]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show listSum l y = ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), y v from rfl,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]

theorem Jr_apply {F : Type*} [Field F] (r : Fin 3 → F) (a b : Idx m₁ m₂ m₃) :
    Jr listOf r a b = ∑ l, r l * Fuchs.lcF l (listOf a) (listOf b) := by
  simp only [Jr, F3, Matrix.mul_apply, transpose_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-! ## the congruences of `A = ω_J/s` and `B = τ(Y')_J` -/

theorem A_cong (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (a b : J) :
    val (Aω T J a b) ≤ 1 ∧ val (Aω T J a b - ψ (algK (Mbar T a.1 b.1))) < 1 := by
  obtain ⟨ι, hι, hω⟩ := omega_expand T a.1 b.1
  have e : Aω T J a b = ψ (algK (Mbar T a.1 b.1)) + sΩ * ι := by
    simp only [Aω, hω]; field_simp [sΩ_ne]
  rw [e, add_sub_cancel_left]
  refine ⟨le_trans (Valuation.map_add _ _ _) (max_le (val_ψ_le _) ?_), ?_⟩
  · rw [map_mul]; exact mul_le_one' val_s_lt.le hι
  · rw [map_mul]
    calc val (sΩ : Ω m₁ m₂ m₃) * val ι ≤ val (sΩ : Ω m₁ m₂ m₃) * 1 := mul_le_mul' le_rfl hι
      _ < 1 := by rw [mul_one]; exact val_s_lt

theorem B_cong (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (yb : Idx m₁ m₂ m₃ → Kvt m₁ m₂ m₃) (hyb : ∀ a, RegRed (Y' a) (yb a)) (a b : J) :
    val (Bτ T J Y' a b) ≤ 1 ∧ val (Bτ T J Y' a b - ψ (contract (Jform (F := Kvt m₁ m₂ m₃)) yb a.1 b.1)) < 1 := by
  choose ρ hρ hτ using fun u => tau_expand T u a.1 b.1
  have hB : Bτ T J Y' a b = ∑ u, φ (Y' u) * (algebraMap ℂ (Ω m₁ m₂ m₃) ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a.1 b.1) +
      sΩ * algebraMap ℂ _ (T.Sneg (F := ℂ) u a.1 b.1) + sΩ ^ 2 * ρ u) := by
    simp only [Bτ, contract, map_sum, map_mul, tauZ_map, φ_zsE, hτ]
  have hJ : ψ (contract (Jform (F := Kvt m₁ m₂ m₃)) yb a.1 b.1) =
      ∑ u, ψ (yb u) * algebraMap ℂ (Ω m₁ m₂ m₃) ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a.1 b.1) := by
    simp only [contract, map_sum, map_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have : (Jform (F := Kvt m₁ m₂ m₃)) u a.1 b.1 = algebraMap ℂ (Kvt m₁ m₂ m₃) ((Jform (F := ℂ)) u a.1 b.1) := by
      simp only [Jform]; rw [map_altExtend]; simp
    rw [this, ψ_C]
  have hY : ∀ u, val (φ (Y' u)) ≤ 1 := fun u => (regRed_val (hyb u)).1
  have hYc : ∀ u, val (φ (Y' u) - ψ (yb u)) < 1 := fun u => (regRed_val (hyb u)).2
  refine ⟨?_, ?_⟩
  · rw [hB]
    refine Valuation.map_sum_le _ fun u _ => ?_
    rw [map_mul]
    refine mul_le_one' (hY u) (le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (val_algC _) ?_)) ?_))
    · rw [map_mul]; exact mul_le_one' val_s_lt.le (val_algC _)
    · rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one₀ (by simp) val_s_lt.le) (hρ u)
  · rw [hB, hJ, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun u _ => ?_
    have e : φ (Y' u) * (algebraMap ℂ (Ω m₁ m₂ m₃) ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a.1 b.1) +
        sΩ * algebraMap ℂ _ (T.Sneg (F := ℂ) u a.1 b.1) + sΩ ^ 2 * ρ u) -
        ψ (yb u) * algebraMap ℂ (Ω m₁ m₂ m₃) ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a.1 b.1) =
        (φ (Y' u) - ψ (yb u)) * algebraMap ℂ (Ω m₁ m₂ m₃) ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a.1 b.1) +
        sΩ * (φ (Y' u) * (algebraMap ℂ _ (T.Sneg (F := ℂ) u a.1 b.1) + sΩ * ρ u)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      calc val (φ (Y' u) - ψ (yb u)) * val (algebraMap ℂ (Ω m₁ m₂ m₃) ((Jform : Idx m₁ m₂ m₃ → _ → _ → ℂ) u a.1 b.1))
          ≤ val (φ (Y' u) - ψ (yb u)) * 1 := mul_le_mul' le_rfl (val_algC _)
        _ < 1 := by rw [mul_one]; exact hYc u
    · rw [map_mul]
      have h1 : val (φ (Y' u) * (algebraMap ℂ (Ω m₁ m₂ m₃) (T.Sneg (F := ℂ) u a.1 b.1) + sΩ * ρ u)) ≤ 1 := by
        rw [map_mul]
        refine mul_le_one' (hY u) (le_trans (Valuation.map_add _ _ _) (max_le (val_algC _) ?_))
        rw [map_mul]; exact mul_le_one' val_s_lt.le (hρ u)
      calc val (sΩ : Ω m₁ m₂ m₃) * _ ≤ val (sΩ : Ω m₁ m₂ m₃) * 1 := mul_le_mul' le_rfl h1
        _ < 1 := by rw [mul_one]; exact val_s_lt

/-! ## the reduction of the pencil of `Y'` -/

theorem quot_cong {p p' δ u r q : Ω m₁ m₂ m₃} (hu : val u = 1) (hδ : val (δ - u) < 1) (hp : val (p - p') < 1)
    (hp' : p' = u * r) (hr : val r ≤ 1) (hpδ : p = δ * q) : val (q - r) < 1 := by
  have hδ1 : val δ = 1 := by
    rw [← hu]; exact Valuation.map_eq_of_sub_lt _ (by rw [hu]; exact hδ)
  have hδ0 : δ ≠ 0 := by intro h; rw [h, map_zero] at hδ1; exact zero_ne_one hδ1
  have e : q - r = ((p - p') + (u - δ) * r) / δ := by
    rw [hpδ, hp']; field_simp; ring
  rw [e, map_div₀, hδ1, div_one]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hp ?_)
  rw [map_mul]
  calc val (u - δ) * val r ≤ val (u - δ) * 1 := mul_le_mul' le_rfl hr
    _ < 1 := by rw [mul_one, ← Valuation.map_neg, neg_sub]; exact hδ

theorem denP_ne (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse T Rsp) (l : Fin 3) : denP Rsp l ≠ 0 := by
  obtain ⟨c, hc, hcx⟩ := lineResponse_slice T Rsp hR hn
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero' hc
  obtain ⟨q₃, hq₃, h⟩ := hcx x₀ hx₀
  obtain ⟨p₀, hp₀⟩ := exists_ne_zero' hq₃
  intro h0
  have := congrArg (eval (Sum.elim (projE' x₀) (0 : Fin 3 → ℂ))) h0
  rw [eval_denP, wOf_of_mem (listSum_projE' x₀), map_zero] at this
  exact (h p₀ hp₀).1 l this

set_option maxHeartbeats 1000000 in
/-- **the reduced pencil of a regular kernel vector**: `Pfac ≡ X^{N−2}(X − g)²` coefficientwise -/
theorem polar_Y (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp)
    (ED : EigenData T) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (hW : (fun a => φ (Y' a)) ∈ Wsp T)
    (hreg : ∀ a, ∃ g, RegRed (Y' a) g) (g : Kvt m₁ m₂ m₃)
    (hs : ∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)) (k : ℕ) :
    val ((Pfac ED Y').coeff k - (Polynomial.X ^ (∑ s, 2 * ED.d s - 2) *
      (Polynomial.X - Polynomial.C (ψ g)) ^ 2 : (Ω m₁ m₂ m₃)[X]).coeff k) < 1 := by
  obtain ⟨-, J, hJ, hdJ, hDp⟩ := pencil_poly T hn hUT Rsp hR
  have hD := denP_ne T hn Rsp hR
  choose yb hyb using hreg
  have hsb : ∀ l, listSum l yb = rRespE T Rsp l * g := fun l => by
    have h1 : RegRed (usumE Y' l) (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), yb a) :=
      regRed_sum (Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l)) Y' yb hyb
    rw [Circle.listSum_apply]
    exact regRed_unique h1 (hs l)
  have hcJ : ∀ a b, contract (Jform (F := Kvt m₁ m₂ m₃)) yb a b = (g • Jr listOf (fun l => rRespE T Rsp l)) a b := by
    intro a b
    rw [contractJ_listSum, Matrix.smul_apply, Jr_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hsb]; ring
  set MK := ((MbM T).map algK).submatrix (Subtype.val : J → _) Subtype.val
  set BK := (g • Jr listOf (fun l => rRespE T Rsp l)).submatrix (Subtype.val : J → _) Subtype.val
  set A := Aω T J
  set B := Bτ T J Y'
  set A' : Matrix J J (Ω m₁ m₂ m₃) := MK.map ψ
  set B' : Matrix J J (Ω m₁ m₂ m₃) := BK.map ψ
  have hA : ∀ a b, val (A a b) ≤ 1 := fun a b => (A_cong T J a b).1
  have hB : ∀ a b, val (B a b) ≤ 1 := fun a b => (B_cong T J Y' yb hyb a b).1
  have hA' : ∀ a b, val (A' a b) ≤ 1 := fun a b => val_ψ_le _
  have hB' : ∀ a b, val (B' a b) ≤ 1 := fun a b => val_ψ_le _
  have hAA : ∀ a b, val (A a b - A' a b) < 1 := fun a b => (A_cong T J a b).2
  have hBB : ∀ a b, val (B a b - B' a b) < 1 := fun a b => by
    have := (B_cong T J Y' yb hyb a b).2
    rwa [hcJ] at this
  obtain ⟨-, hpk⟩ := pencil_cong A B A' B' hA hB hA' hB' hAA hBB k
  obtain ⟨hp'k, -⟩ := pencil_cong A' B' A' B' hA' hB' hA' hB' (fun a b => by simp) (fun a b => by simp) k
  -- `penΩ A' B'` is the image of the reduced pencil
  have hpen' : penΩ A' B' = Polynomial.C (ψ MK.det) * Polynomial.X ^ (J.card - 2) *
      (Polynomial.X - Polynomial.C (ψ g)) ^ 2 := by
    have e : penΩ A' B' = (Matrix.det ((Polynomial.X : (Kvt m₁ m₂ m₃)[X]) • MK.map Polynomial.C -
        BK.map Polynomial.C)).map ψ := by
      rw [penΩ, ← Polynomial.coe_mapRingHom, RingHom.map_det]
      congr 1; ext a b
      simp [A', B', Polynomial.map_sub, Polynomial.map_mul]
    rw [e, kvt_pencil T Rsp J hD hDp g]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X]
    rfl
  -- `det A ≡ ψ (det M̄_J)`, a unit
  have hdetA := (det_cong A A' hA hA' hAA).2
  have hdA' : A'.det = ψ MK.det := by rw [RingHom.map_det]; rfl
  have hu : val (ψ MK.det) = 1 := by
    refine val_ψ_unit ?_
    have : MK.det = algK ((MbM T).submatrix (Subtype.val : J → _) Subtype.val).det := by
      rw [RingHom.map_det]; rfl
    rw [this, Ne, IsFractionRing.to_map_eq_zero_iff]; exact hdJ
  have hN : J.card = ∑ s, 2 * ED.d s := by rw [hJ, ED.sum_d]; rfl
  set ref : (Ω m₁ m₂ m₃)[X] := Polynomial.X ^ (∑ s, 2 * ED.d s - 2) * (Polynomial.X - Polynomial.C (ψ g)) ^ 2
  have hp' : (penΩ A' B').coeff k = ψ MK.det * ref.coeff k := by
    rw [hpen', hN, mul_assoc, Polynomial.coeff_C_mul]
  have href : val (ref.coeff k) ≤ 1 := by
    have h1 := hp'k
    rw [hp', map_mul, hu, one_mul] at h1
    exact h1
  have hpf : (penΩ A B).coeff k = A.det * (Pfac ED Y').coeff k := by
    rw [pen_factor T ED J (by rw [hJ]; rfl) Y' hW, Polynomial.coeff_C_mul]
  rw [hdA'] at hdetA
  exact quot_cong hu hdetA hpk hp' href hpf

/-! ## the polar index, and its independence of `Y'` -/

/-- the hypotheses of `GraphPolar` on `(Y', g)` -/
def Good (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃)
    (g : Kvt m₁ m₂ m₃) : Prop :=
  (fun a => φ (Y' a)) ∈ Wsp T ∧ (∀ a, ∃ g, RegRed (Y' a) g) ∧ ∀ l, RegRed (usumE Y' l) (rRespE T Rsp l * g)

/-- `i` is the polar index of `Y'` -/
def PolarIdx {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (g : Kvt m₁ m₂ m₃)
    (i : Fin ED.n) : Prop :=
  ED.d i = 1 ∧ val (sΩ * lamΩ ED i (fun a => φ (Y' a)) - ψ g) < 1 ∧
    ∀ i', i' ≠ i → 1 ≤ ED.d i' → val (sΩ * lamΩ ED i' (fun a => φ (Y' a))) < 1

theorem polar_cases (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) (ED : EigenData T) {Y' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {g : Kvt m₁ m₂ m₃} (hG : Good T Rsp Y' g) :
    (∀ i, 1 ≤ ED.d i → val (sΩ * lamΩ ED i (fun a => φ (Y' a))) < 1 ∨
      val (sΩ * lamΩ ED i (fun a => φ (Y' a)) - ψ g) < 1) ∧
    (g ≠ 0 → ∃ i, PolarIdx ED Y' g i) := by
  have h := polar_Y T hn hUT Rsp hR ED Y' hG.1 hG.2.1 g hG.2.2
  refine ⟨(roots_cong (VS m₁ m₂ m₃) (fun i => sΩ * lamΩ ED i (fun a => φ (Y' a))) ED.d (val_ψ_le g) h).2,
    fun hg => ?_⟩
  obtain ⟨i₀, h1, h2, h3⟩ := roots_cong_unit (VS m₁ m₂ m₃) (fun i => sΩ * lamΩ ED i (fun a => φ (Y' a))) ED.d
    (val_ψ_unit hg) h
  exact ⟨i₀, h1, h2, h3⟩

theorem good_add {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Y₁ Y₂ : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃}
    {g₁ g₂ : Kvt m₁ m₂ m₃} (h₁ : Good T Rsp Y₁ g₁) (h₂ : Good T Rsp Y₂ g₂) : Good T Rsp (Y₁ + Y₂) (g₁ + g₂) := by
  refine ⟨?_, fun a => ?_, fun l => ?_⟩
  · have : (fun a => φ ((Y₁ + Y₂) a)) = (fun a => φ (Y₁ a)) + (fun a => φ (Y₂ a)) := by
      funext a; simp
    rw [this]; exact (Wsp T).add_mem h₁.1 h₂.1
  · obtain ⟨c₁, hc₁⟩ := h₁.2.1 a
    obtain ⟨c₂, hc₂⟩ := h₂.2.1 a
    exact ⟨c₁ + c₂, regRed_add hc₁ hc₂⟩
  · rw [usumE_add, mul_add]; exact regRed_add (h₁.2.2 l) (h₂.2.2 l)

theorem unit_of_cong {x y : Ω m₁ m₂ m₃} (hy : val y = 1) (h : val (x - y) < 1) : ¬ val x < 1 := by
  intro hx
  have : val x = 1 := by rw [← hy]; exact Valuation.map_eq_of_sub_lt _ (by rw [hy]; exact h)
  rw [this] at hx; exact lt_irrefl _ hx

/-- **the polar index does not depend on the section** (w2-a6 l.931–937) -/
theorem index_eq (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) (ED : EigenData T) {Ya Yb : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {ga gb : Kvt m₁ m₂ m₃} {ia ib : Fin ED.n}
    (hA : Good T Rsp Ya ga) (hB : Good T Rsp Yb gb) (hga : ga ≠ 0) (hgb : gb ≠ 0)
    (hab : ga + gb ≠ 0) (hia : PolarIdx ED Ya ga ia) (hib : PolarIdx ED Yb gb ib) : ia = ib := by
  by_contra hne
  obtain ⟨ic, hic⟩ := (polar_cases T hn hUT Rsp hR ED (good_add hA hB)).2 hab
  have hlam : ∀ i, sΩ * lamΩ ED i (fun a => φ ((Ya + Yb) a)) =
      sΩ * lamΩ ED i (fun a => φ (Ya a)) + sΩ * lamΩ ED i (fun a => φ (Yb a)) := fun i => by
    rw [lamΩ_add]; ring
  by_cases hc : ic = ia
  · -- the index `ib` must be small on `Ya + Yb`, but it is `≡ gb`
    have h1 := hic.2.2 ib (fun h => hne (hc ▸ h).symm) (by rw [hib.1])
    have h2 := hia.2.2 ib (Ne.symm hne) (by rw [hib.1])
    apply unit_of_cong (val_ψ_unit hgb) _ h1
    rw [hlam, show sΩ * lamΩ ED ib (fun a => φ (Ya a)) + sΩ * lamΩ ED ib (fun a => φ (Yb a)) - ψ gb =
      sΩ * lamΩ ED ib (fun a => φ (Ya a)) + (sΩ * lamΩ ED ib (fun a => φ (Yb a)) - ψ gb) by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 hib.2.1)
  · have h1 := hic.2.2 ia (Ne.symm hc) (by rw [hia.1])
    have h2 := hib.2.2 ia hne (by rw [hia.1])
    apply unit_of_cong (val_ψ_unit hga) _ h1
    rw [hlam, show sΩ * lamΩ ED ia (fun a => φ (Ya a)) + sΩ * lamΩ ED ia (fun a => φ (Yb a)) - ψ ga =
      (sΩ * lamΩ ED ia (fun a => φ (Ya a)) - ψ ga) + sΩ * lamΩ ED ia (fun a => φ (Yb a)) by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hia.2.1 h2)

/-- **the polar index of one good section is the global polar index** -/
theorem graphPolar_of_good (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) (ED : EigenData T)
    {Y₁ : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃} {g₁ : Kvt m₁ m₂ m₃} (hY₁ : Good T Rsp Y₁ g₁) (hg₁ : g₁ ≠ 0)
    {sℓ : Fin ED.n} (hsℓ : PolarIdx ED Y₁ g₁ sℓ) : GraphPolar T Rsp ED sℓ := by
  classical
  refine fun Y hW hreg g hs => ?_
  have hY : Good T Rsp Y g := ⟨hW, hreg, hs⟩
  by_cases hg : g = 0
  · subst hg
    rcases (polar_cases T hn hUT Rsp hR ED hY).1 sℓ (by rw [hsℓ.1]) with h | h
    · rwa [map_zero, sub_zero]
    · exact h
  · obtain ⟨j, hj⟩ := (polar_cases T hn hUT Rsp hR ED hY).2 hg
    suffices hjs : j = sℓ by rw [← hjs]; exact hj.2.1
    by_cases h1 : g₁ + g = 0
    · have hYY := good_add hY hY
      have hgg : g + g ≠ 0 := by
        intro h; apply hg
        have : (2 : Kvt m₁ m₂ m₃) * g = 0 := by rw [two_mul]; exact h
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      obtain ⟨k, hk⟩ := (polar_cases T hn hUT Rsp hR ED hYY).2 hgg
      have h3 : g + g + g ≠ 0 := by
        intro h; apply hg
        have : (3 : Kvt m₁ m₂ m₃) * g = 0 := by rw [← h]; ring
        exact (mul_eq_zero.1 this).resolve_left three_ne_zero
      have hkj : k = j := index_eq T hn hUT Rsp hR ED hYY hY hgg hg h3 hk hj
      have h4 : g₁ + (g + g) ≠ 0 := by rw [← add_assoc, h1, zero_add]; exact hg
      have := index_eq T hn hUT Rsp hR ED hY₁ hYY hg₁ hgg h4 hsℓ hk
      rw [← hkj, this]
    · exact (index_eq T hn hUT Rsp hR ED hY₁ hY hg₁ hg h1 hsℓ hj).symm


/-- **B3.16, Form 1**: one index `sℓ` is the polar index of every regular section -/
theorem graphPolar_exists (T : Trio m₁ m₂ m₃) (hn : Nonempty3 m₁ m₂ m₃) (hUT : twoR T ≤ twoK T + 2)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hR : IsLineResponse T Rsp) (ED : EigenData T) : ∃ sℓ, GraphPolar T Rsp ED sℓ := by
  classical
  by_cases hex : ∃ Y₁ g₁, Good T Rsp Y₁ g₁ ∧ g₁ ≠ 0
  · obtain ⟨Y₁, g₁, hY₁, hg₁⟩ := hex
    obtain ⟨sℓ, hsℓ⟩ := (polar_cases T hn hUT Rsp hR ED hY₁).2 hg₁
    refine ⟨sℓ, fun Y hW hreg g hs => ?_⟩
    have hY : Good T Rsp Y g := ⟨hW, hreg, hs⟩
    by_cases hg : g = 0
    · subst hg
      rcases (polar_cases T hn hUT Rsp hR ED hY).1 sℓ (by rw [hsℓ.1]) with h | h
      · rwa [map_zero, sub_zero]
      · exact h
    · obtain ⟨j, hj⟩ := (polar_cases T hn hUT Rsp hR ED hY).2 hg
      suffices hjs : j = sℓ by rw [← hjs]; exact hj.2.1
      by_cases h1 : g₁ + g = 0
      · -- use `Y + Y`
        have hYY := good_add hY hY
        have hgg : g + g ≠ 0 := by
          intro h; apply hg
          have : (2 : Kvt m₁ m₂ m₃) * g = 0 := by rw [two_mul]; exact h
          exact (mul_eq_zero.1 this).resolve_left two_ne_zero
        obtain ⟨k, hk⟩ := (polar_cases T hn hUT Rsp hR ED hYY).2 hgg
        have h3 : g + g + g ≠ 0 := by
          intro h; apply hg
          have : (3 : Kvt m₁ m₂ m₃) * g = 0 := by rw [← h]; ring
          exact (mul_eq_zero.1 this).resolve_left three_ne_zero
        have hkj : k = j := index_eq T hn hUT Rsp hR ED hYY hY hgg hg h3 hk hj
        have h4 : g₁ + (g + g) ≠ 0 := by rw [← add_assoc, h1, zero_add]; exact hg
        have := index_eq T hn hUT Rsp hR ED hY₁ hYY hg₁ hgg h4 hsℓ hk
        rw [← hkj, this]
      · exact (index_eq T hn hUT Rsp hR ED hY₁ hY hg₁ hg h1 hsℓ hj).symm
  · push Not at hex
    -- an index with `d ≥ 1`
    obtain ⟨h2r, -⟩ := pencil_poly T hn hUT Rsp hR
    obtain ⟨sℓ, hsℓ⟩ : ∃ s, 1 ≤ ED.d s := by
      by_contra h
      push Not at h
      have h0 : ∑ s, 2 * ED.d s = 0 := Finset.sum_eq_zero fun s _ => by have := h s; omega
      rw [ED.sum_d] at h0
      have : twoR T = 0 := h0
      omega
    refine ⟨sℓ, fun Y hW hreg g hs => ?_⟩
    have hY : Good T Rsp Y g := ⟨hW, hreg, hs⟩
    have hg : g = 0 := hex Y g hY
    subst hg
    rcases (polar_cases T hn hUT Rsp hR ED hY).1 sℓ hsℓ with h | h
    · rwa [map_zero, sub_zero]
    · exact h

/-- **`GraphInput` (B3.16, Form 1), proved from `UnitaryRankBound`** -/
theorem graphInput_proof (hU : UnitaryRankBound) : GraphInput := by
  intro m₁ m₂ m₃ MM S3 ED _
  exact graphPolar_exists MM.T (nonempty3_of_MM MM) (hU MM) S3.Rsp S3.hR ED

/-- B3.15 with the graph input discharged -/
theorem orbit15_graph (hU : UnitaryRankBound) (hS : Orb.SectionsInput) (hP : PolarInput) (hD : DegreeInput) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∃ sℓ, GraphPolar MM.T S3.Rsp ED sℓ ∧
        ∀ dF L q₀ : ℕ, 2 * m₃ + 1 ≤ L → 0 < q₀ → OrbitHypD MM S3 ED (orbitFinset ED sℓ) dF L q₀ :=
  orbit15 hS hP (graphInput_proof hU) hD

end S3.G16
