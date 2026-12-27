import P.QD.CPTransfer
import P.QD.Mixed
import P.S45.PdExist

/-!
# QD/BQVan — the fields `hvan` and `hsub` of `QSepCoverPre` (quarter)

Source: `w3-norm.tex` (`prop:w3-sep`, l.213–221), `w2-a7.tex` (`lem:w2-dual` l.692–737, `prop:w2-sep` (a)
l.757–760), paper.

**`hvan`** (`F_i(w,·)` vanishes on `L_i ∩ ker n_i`). The paper (`prop:w2-sep` (a)): the graph points with `n` fixed
fill an open subset of `L_i ∩ ker n_i`, and `F_i` is the equation of the projected graph. Algebraic form (the generic graph's
G2, `P/S45/GraphGen.lean`, ported here to an arbitrary trio): from the graph point `y`
(`CP.QGraphPointAt AF i y`), `L_i ∩ ker n_i` lies in a span of vectors with entries in a subfield `𝔑 ∋ w` over which
the coordinates of `y` are algebraically independent (`generic_of_point`); an `OnlyList` polynomial vanishing at `y`
vanishes on the whole span (`aeval_ptY_span_of_generic`, the lemma, copied). So
`hvan_of_point : QGraphPointAt AF i y → F_i(w, y) = 0 → OnlyList i F_i → hvan` (clause `i`).
The one hypothesis beyond `QGraphPointAt` is `F_i(w, y) = 0` at the graph point: the defining property of `F_i`
("the equation of the closure of the projected distinguished graph", `w2-a7.tex` l.740–742), i.e. the generic graph's (Y1)
with the factor `F_i` in place of `f_i(w^d, ·)`.

**`hsub`** (`Submersive AF`) is the field `submersive` of section 4's `Distinguished` (chart input (Sub)), which the quarter grid
derives from the chart (`QD.quarterDistinguished_of_chart : QuarterChartInput → QuarterDistinguished`). `preOfDist`
builds the whole of `QSepCoverPre` except the cover data (`d, w, F, hstab`) from a `Distinguished` form: `hS`, `hsub`
are fields of it, `hi`, `hii`, `hiii` come from `logEquations_of`, `hU` from `QuarterConormalUnique`, `hvan` from
`hvan_of_point`.

* `QuarterSepGraphInput` (named input): at every active orbit, for every `PdExt Dx` and every distinguished form, the
  cover data `d, w, F` (`F_l ∣ f_l(w^d, ·)`) with, on every list, a graph point on which `F_i` vanishes, and
  `QSepExtraIn` for the resulting data. `…D1`: the same with `∀ s, 1 ≤ ED.d s` (the padding audit).
* `quarterSepPoint_of_graph : QuarterDistinguished → QuarterConormalUnique → QuarterSepGraphInput →
  CP.QuarterSepPointInput`, and the `D1` form.
-/

open MvPolynomial

noncomputable section

namespace Circle.BQ

open S45 S45.Sep QD CP

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

section generic

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} {s₀ : Fin ED.n}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- `d_v` as a derivation -/
def dirDer (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (v : Idx m₁ m₂ m₃ → 𝕂) :
    Derivation ℂ 𝕂 𝕂 :=
  ∑ b, v b • Dx b

theorem dirDer_apply (v : Idx m₁ m₂ m₃ → 𝕂) (c : 𝕂) : dirDer Dx v c = dDir Dx v c := by
  unfold dirDer dDir
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

/-- the constants of the derivations `d_v`, `v ∈ Φ` -/
def constField (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃))
    (Φ : Set (Idx m₁ m₂ m₃ → 𝕂)) : Subfield 𝕂 where
  carrier := {c | ∀ v ∈ Φ, dirDer Dx v c = 0}
  mul_mem' := fun {a b} ha hb v hv => by
    rw [Derivation.leibniz, ha v hv, hb v hv, smul_zero, smul_zero, add_zero]
  one_mem' := fun v _ => Derivation.map_one_eq_zero _
  add_mem' := fun {a b} ha hb v hv => by rw [map_add, ha v hv, hb v hv, add_zero]
  zero_mem' := fun v _ => map_zero _
  neg_mem' := fun {a} ha v hv => by rw [map_neg, ha v hv, neg_zero]
  inv_mem' := fun a ha v hv => by rw [Derivation.leibniz_inv, ha v hv, smul_zero]

theorem mem_constField {Φ : Set (Idx m₁ m₂ m₃ → 𝕂)} {c : 𝕂} :
    c ∈ constField Dx Φ ↔ ∀ v ∈ Φ, dirDer Dx v c = 0 := Iff.rfl

/-- `W = {u on list i : n·u = 0, (∂_b n)·u = 0 for all b}` -/
def gaussSpace (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (i : Fin 3)
    (n : Idx m₁ m₂ m₃ → 𝕂) : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂) where
  carrier := {u | (∀ a, listOf a ≠ i → u a = 0) ∧ ∑ a, n a * u a = 0 ∧ ∀ b, ∑ a, Dx b (n a) * u a = 0}
  add_mem' := fun {u v} hu hv =>
    ⟨fun a h => by rw [Pi.add_apply, hu.1 a h, hv.1 a h, add_zero],
      by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu.2.1, hv.2.1, add_zero],
      fun b => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu.2.2 b, hv.2.2 b, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp, fun b => by simp⟩
  smul_mem' := fun c u hu =>
    ⟨fun a h => by rw [Pi.smul_apply, hu.1 a h, smul_zero],
      by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hu.2.1, mul_zero],
      fun b => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hu.2.2 b, mul_zero]⟩

theorem eq_listPart_iff {i : Fin 3} {u : Idx m₁ m₂ m₃ → 𝕂} :
    u = listPart i u ↔ ∀ a, listOf a ≠ i → u a = 0 := by
  constructor
  · intro h a ha
    rw [congrFun h a]
    simp [listPart, ha]
  · intro h
    funext a
    unfold listPart
    by_cases ha : listOf a = i
    · simp [ha]
    · simp [ha, h a ha]

/-- `potKer AF i ∩ ker n_i ⊆ W` -/
theorem potKer_le_gaussSpace {AF : ActiveForm ED Δ Dx s₀} {i : Fin 3} {p : Idx m₁ m₂ m₃ → 𝕂}
    (hp : p ∈ potKer AF i) (hnp : ∑ a, AF.nv i a * p a = 0) : p ∈ gaussSpace Dx i (AF.nv i) := by
  obtain ⟨hpl, hq⟩ := hp
  have hα : ∑ a, alphaLog 𝕂 T AF.nv i a * p a = 0 := by
    simp only [alphaLog, div_mul_eq_mul_div, ← Finset.sum_div, hnp, zero_div]
  refine ⟨eq_listPart_iff.1 hpl, hnp, fun b => ?_⟩
  have h := hq b
  simp only [hα, zero_smul, sub_zero] at h
  exact h

/-- **the graph point is a generic point of a span containing `L_i ∩ ker n_i`** (the G2, without (Y1)) -/
theorem generic_of_point (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) {w : 𝕂} {d : ℕ} (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) {y : Idx m₁ m₂ m₃ → 𝕂} (hy : QGraphPointAt AF i y) :
    ∃ (𝔑 : Subfield 𝕂) (r : ℕ) (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) (c : Fin r → 𝕂),
      w ∈ 𝔑 ∧ (∀ z : ℂ, algebraMap ℂ 𝕂 z ∈ 𝔑) ∧ (∀ k a, b k a ∈ 𝔑) ∧
      (∀ p ∈ potKer AF i, ∑ a, AF.nv i a * p a = 0 → ∃ t : Fin r → 𝕂, p = ∑ k, t k • b k) ∧
      AlgebraicIndependent 𝔑 c ∧ y = ∑ k, c k • b k := by
  classical
  obtain ⟨hyl, hY2, hY3a, hY3b⟩ := hy
  have hnoff : ∀ a, listOf a ≠ i → AF.nv i a = 0 := fun a h => nv_off AF i a h
  have hne : AF.nv i (AF.e i) = 1 := AF.normed i
  generalize hn : AF.nv i = n at hY2 hY3a hY3b hnoff hne
  have hpot : ∀ p ∈ potKer AF i, ∑ a, AF.nv i a * p a = 0 → p ∈ gaussSpace Dx i n := fun p hp hnp => by
    rw [← hn]
    exact potKer_le_gaussSpace hp hnp
  let Φ : Set (Idx m₁ m₂ m₃ → 𝕂) := {v | ∀ a, dDir Dx v (n a) = 0}
  let 𝒟 : Set (Derivation ℂ 𝕂 𝕂) := {δ | ∃ v ∈ Φ, δ = dirDer Dx v}
  have hN : ∀ a, (∀ δ ∈ 𝒟, δ a = 0) → a ∈ constField Dx Φ := fun a h v hv => h _ ⟨v, hv, rfl⟩
  -- `W` is stable
  have hWst : ∀ δ ∈ 𝒟, ∀ u ∈ gaussSpace Dx i n, (fun a => δ (u a)) ∈ gaussSpace Dx i n := by
    rintro δ ⟨v, hv, rfl⟩ u ⟨hu1, hu2, hu3⟩
    have hδn : ∀ a, dirDer Dx v (n a) = 0 := fun a => by rw [dirDer_apply]; exact hv a
    refine ⟨fun a h => by show dirDer Dx v (u a) = 0; rw [hu1 a h, map_zero], ?_, fun b => ?_⟩
    · have h := congrArg (dirDer Dx v) hu2
      rw [map_sum, map_zero] at h
      simp only [Derivation.leibniz, smul_eq_mul, hδn, mul_zero, add_zero] at h
      exact h
    · have e1 : ∀ a, dirDer Dx v (Dx b (n a)) = -∑ c, Dx c (n a) * Dx b (v c) := by
        intro a
        have h0 : Dx b (dDir Dx v (n a)) = 0 := by rw [hv a, map_zero]
        unfold dDir at h0
        rw [map_sum] at h0
        simp only [Derivation.leibniz, smul_eq_mul] at h0
        rw [Finset.sum_add_distrib] at h0
        have e : ∑ c, v c * Dx c (Dx b (n a)) = ∑ c, v c * Dx b (Dx c (n a)) :=
          Finset.sum_congr rfl fun c _ => by rw [pd_comm hDx]
        rw [dirDer_apply, eq_neg_iff_add_eq_zero]
        unfold dDir
        rw [e]
        exact h0
      have h := congrArg (dirDer Dx v) (hu3 b)
      rw [map_sum, map_zero] at h
      simp only [Derivation.leibniz, smul_eq_mul, e1] at h
      rw [Finset.sum_add_distrib] at h
      have h2 : ∑ a, u a * -∑ c, Dx c (n a) * Dx b (v c) = 0 := by
        simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, neg_eq_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun c _ => ?_
        calc ∑ a, u a * (Dx c (n a) * Dx b (v c)) = (∑ a, Dx c (n a) * u a) * Dx b (v c) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by ring
          _ = 0 := by rw [hu3 c, zero_mul]
      rw [h2, add_zero] at h
      exact h
  -- the graph point lies in `W`
  have hyW : y ∈ gaussSpace Dx i n := by
    refine ⟨eq_listPart_iff.1 hyl, hY2, fun b => ?_⟩
    have h := congrArg (Dx b) hY2
    rw [map_sum, map_zero] at h
    simp only [Derivation.leibniz, smul_eq_mul] at h
    rw [Finset.sum_add_distrib, hY3a b, zero_add] at h
    exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans h
  obtain ⟨r, bb, hbN, hbli, hbspan⟩ :=
    GraphGenAlg.exists_basis_const (constField Dx Φ) 𝒟 hN (gaussSpace Dx i n) hWst
  have hbW : ∀ k, bb k ∈ gaussSpace Dx i n := fun k => by
    rw [← hbspan]
    exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin r → 𝕂, ∑ k, c k • bb k = y :=
    (Submodule.mem_span_range_iff_exists_fun 𝕂).1 (by rw [hbspan]; exact hyW)
  have hlift : ∀ k, ∃ v : Idx m₁ m₂ m₃ → 𝕂, ∀ a, dDir Dx v (y a) = bb k a := fun k =>
    hY3b (bb k) (eq_listPart_iff.2 (hbW k).1) (hbW k).2.1
  choose vk hvk using hlift
  -- the second fundamental form is symmetric
  have key : ∀ b c', ∑ a, Dx b (n a) * Dx c' (y a) = -∑ a, n a * Dx b (Dx c' (y a)) := by
    intro b c'
    have h := congrArg (Dx b) (hY3a c')
    rw [map_sum, map_zero] at h
    simp only [Derivation.leibniz, smul_eq_mul] at h
    rw [Finset.sum_add_distrib] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    refine Eq.trans ?_ h
    congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hsym : ∀ b c', ∑ a, Dx b (n a) * Dx c' (y a) = ∑ a, Dx c' (n a) * Dx b (y a) := by
    intro b c'
    rw [key b c', key c' b]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [pd_comm hDx]
  have hB : ∀ v v' : Idx m₁ m₂ m₃ → 𝕂, ∑ a, dDir Dx v (n a) * dDir Dx v' (y a) =
      ∑ b, ∑ c', v b * v' c' * ∑ a, Dx b (n a) * Dx c' (y a) := by
    intro v v'
    unfold dDir
    simp only [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun a _ => by ring
  -- the lifts lie in `Φ`
  have hΦ : ∀ k, vk k ∈ Φ := by
    intro k a1
    have hφ : ∀ v', ∑ a, dDir Dx (vk k) (n a) * dDir Dx v' (y a) = 0 := by
      intro v'
      have h1 : ∑ a, dDir Dx (vk k) (n a) * dDir Dx v' (y a) =
          ∑ a, dDir Dx v' (n a) * dDir Dx (vk k) (y a) := by
        rw [hB, hB, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hsym b c']
        ring
      rw [h1]
      simp only [hvk]
      unfold dDir
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c' _ => ?_
      calc ∑ a, v' c' * Dx c' (n a) * bb k a = v' c' * ∑ a, Dx c' (n a) * bb k a := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [(hbW k).2.2 c', mul_zero]
    by_cases hl : listOf a1 = i
    · let u : Idx m₁ m₂ m₃ → 𝕂 := fun a => (if a = a1 then 1 else 0) - n a1 * (if a = AF.e i then 1 else 0)
      have hul : u = listPart i u := eq_listPart_iff.2 fun a h => by
        have h1 : a ≠ a1 := fun e => h (e ▸ hl)
        have h2 : a ≠ AF.e i := fun e => h (e ▸ AF.e_list i)
        simp [u, h1, h2]
      have hsum : ∀ f : Idx m₁ m₂ m₃ → 𝕂, ∑ a, f a * u a = f a1 - n a1 * f (AF.e i) := by
        intro f
        simp only [u, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · simp
        · simp [mul_comm]
      have hun : ∑ a, n a * u a = 0 := by rw [hsum n, hne, mul_one, sub_self]
      obtain ⟨v', hv'⟩ := hY3b u hul hun
      have h4 := hφ v'
      simp only [hv'] at h4
      have h6 := hsum fun a => dDir Dx (vk k) (n a)
      beta_reduce at h6
      rw [h4] at h6
      have h5 : dDir Dx (vk k) (n (AF.e i)) = 0 := by
        rw [hne]
        simp [dDir]
      rw [h5, mul_zero, sub_zero] at h6
      exact h6.symm
    · show dDir Dx (vk k) (n a1) = 0
      rw [hnoff a1 hl]
      simp [dDir]
  -- `d_{v_j} c_k = δ_{jk}`
  have hδc : ∀ j k, dirDer Dx (vk j) (c k) = if j = k then 1 else 0 := by
    intro j
    have hy_a : ∀ a, y a = ∑ k, c k * bb k a := fun a => by
      rw [← hc]
      simp [Finset.sum_apply]
    have h1 : ∀ a, bb j a = ∑ k, dirDer Dx (vk j) (c k) * bb k a := by
      intro a
      rw [← hvk j a, ← dirDer_apply, hy_a a, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mem_constField.1 (hbN k a) (vk j) (hΦ j), mul_zero,
        zero_add, mul_comm]
    have h2 : ∑ k, (dirDer Dx (vk j) (c k) - if j = k then 1 else 0) • bb k = 0 := by
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
      rw [← h1 a]
      simp
    intro k
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hbli _ h2 k)
  refine ⟨constField Dx Φ, r, bb, c, ?_, ?_, hbN, ?_, ?_, hc.symm⟩
  · intro v _
    rw [dirDer_apply]
    simp [dDir, Dx_w hDx hd hw]
  · intro z v _
    exact Derivation.map_algebraMap _ z
  · intro p hp hnp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).1
      (by rw [hbspan]; exact hpot p hp (by rw [hn]; exact hnp))
    exact ⟨t, ht.symm⟩
  · exact GraphGenAlg.algebraicIndependent_of_derivations (constField Dx Φ) (fun j => dirDer Dx (vk j))
      (fun j a ha => ha _ (hΦ j)) c hδc

/-- for a polynomial in `(w, x_i)` the point `ptY w i (∑ t_k b_k)` may be replaced by the linear point
(the lemma, copied) -/
theorem aeval_ptY_onlyList {i : Fin 3} {p : Pwx m₁ m₂ m₃} (hp : OnlyList i p) (w : 𝕂) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) (t : Fin r → 𝕂) :
    aeval (ptY w i (∑ k, t k • b k)) p =
      aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => ∑ k, t k * b k a) p := by
  rw [aeval_def, aeval_def]
  refine eval₂_congr (f := algebraMap ℂ (Kbar m₁ m₂ m₃)) _ _ ?_
  intro o c ho hc
  rcases o with _ | a
  · rfl
  · have hl : listOf a = i :=
      hp c (mem_support_iff.2 hc) a (Finsupp.mem_support_iff.1 ho)
    simp [ptY, hl, Finset.sum_apply]

/-- an `OnlyList` polynomial vanishing at a generic point of the span vanishes on the span (the lemma, copied) -/
theorem aeval_ptY_span_of_generic {i : Fin 3} {p : Pwx m₁ m₂ m₃} (hp : OnlyList i p) {w : 𝕂}
    (𝔑 : Subfield 𝕂) (hw : w ∈ 𝔑) (hC : ∀ z : ℂ, algebraMap ℂ 𝕂 z ∈ 𝔑) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) (hb : ∀ k a, b k a ∈ 𝔑) (c : Fin r → 𝕂)
    (hc : AlgebraicIndependent 𝔑 c) (h0 : aeval (ptY w i (∑ k, c k • b k)) p = 0) (t : Fin r → 𝕂) :
    aeval (ptY w i (∑ k, t k • b k)) p = 0 := by
  let φ : ℂ →+* 𝔑 := (algebraMap ℂ 𝕂).codRestrict 𝔑 hC
  let Q : Pwx m₁ m₂ m₃ →+* MvPolynomial (Fin r) 𝔑 :=
    eval₂Hom ((C : 𝔑 →+* MvPolynomial (Fin r) 𝔑).comp φ)
      (fun o : ZX m₁ m₂ m₃ => Option.elim o (C (⟨w, hw⟩ : 𝔑))
        fun a => ∑ k, C (⟨b k a, hb k a⟩ : 𝔑) * X k)
  have key : ∀ s : Fin r → 𝕂,
      aeval s (Q p) =
        aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => ∑ k, s k * b k a) p := by
    intro s
    have hh : ((aeval s : MvPolynomial (Fin r) 𝔑 →ₐ[𝔑] 𝕂) : MvPolynomial (Fin r) 𝔑 →+* 𝕂).comp Q =
        ((aeval (fun o : ZX m₁ m₂ m₃ => Option.elim o w fun a => ∑ k, s k * b k a) :
          Pwx m₁ m₂ m₃ →ₐ[ℂ] 𝕂) : Pwx m₁ m₂ m₃ →+* 𝕂) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro z
        simp only [RingHom.comp_apply, Q, coe_eval₂Hom, eval₂_C, RingHom.coe_coe, aeval_C]
        rfl
      · intro o
        rcases o with _ | a
        · simp only [RingHom.comp_apply, Q, coe_eval₂Hom, eval₂_X, RingHom.coe_coe, aeval_X,
            Option.elim, aeval_C]
          rfl
        · simp only [RingHom.comp_apply, Q, coe_eval₂Hom, eval₂_X, RingHom.coe_coe, aeval_X,
            Option.elim, map_sum, map_mul, aeval_C]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm]
          rfl
    exact congrArg (fun f : Pwx m₁ m₂ m₃ →+* 𝕂 => f p) hh
  have hq : Q p = 0 := by
    refine hc.eq_zero_of_aeval_eq_zero _ ?_
    rw [key c, ← aeval_ptY_onlyList hp]
    exact h0
  rw [aeval_ptY_onlyList hp, ← key t, hq, map_zero]

/-- **`hvan` from the graph point**: if `F_i` (a polynomial in `(w, x_i)`) vanishes at the graph point, it vanishes on
`L_i ∩ ker n_i` -/
theorem hvan_of_point (hDx : PdExt Dx) (AF : ActiveForm ED Δ Dx s₀) (i : Fin 3) {w : 𝕂} {d : ℕ} (hd : 0 < d)
    (hw : w ^ d = polyBar (X none)) {F : Pwx m₁ m₂ m₃} (hF : OnlyList i F) {y : Idx m₁ m₂ m₃ → 𝕂}
    (hy : QGraphPointAt AF i y) (hy0 : aeval (ptY w i y) F = 0) :
    ∀ p ∈ potKer AF i, ∑ a, AF.nv i a * p a = 0 → aeval (ptY w i p) F = 0 := by
  obtain ⟨𝔑, r, b, c, hwN, hC, hb, hspan, hc, hyc⟩ := generic_of_point hDx AF i hd hw hy
  intro p hp hnp
  obtain ⟨t, rfl⟩ := hspan p hp hnp
  exact aeval_ptY_span_of_generic hF 𝔑 hwN hC b hb c hc (hyc ▸ hy0) t

end generic

section quarter

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T} {Δ : Finset (Fin ED.n)}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **`QSepCoverPre` from a distinguished form, the cover data and the graph points**: `hS`, `hsub` are fields of
`Distinguished`, `hi`, `hii`, `hiii` come from `logEquations_of`, `hvan` from `hvan_of_point` -/
def preOfDist (hDx : PdExt Dx) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (D₀ : Distinguished ED Δ Dx s₀)
    (hds : ED.d s₀ ≠ 0) (hU : ConormalUnique ED s₀) (d : ℕ) (hd : 0 < d) (w : 𝕂)
    (hw : w ^ d = polyBar (X none)) (hcard : Δ.card = d) (hstab : ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀)
    (F : Fin 3 → Pwx m₁ m₂ m₃) (hFl : ∀ i, OnlyList i (F i))
    (hpt : ∀ i, ∃ y, QGraphPointAt D₀.AF i y ∧ aeval (ptY w i y) (F i) = 0) :
    QSepCoverPre QM S3 ED Δ Dx where
  s₀ := s₀
  hs₀ := hs₀
  AF := D₀.AF
  hS := D₀.S_ne
  hi := (logEquations_of hDx D₀.AF hds D₀.S_ne D₀.logEq D₀.submersive).2.1
  hii := (logEquations_of hDx D₀.AF hds D₀.S_ne D₀.logEq D₀.submersive).2.2.1
  hiii := (logEquations_of hDx D₀.AF hds D₀.S_ne D₀.logEq D₀.submersive).2.2.2
  hU := hU
  hsub := D₀.submersive
  d := d
  hd := hd
  w := w
  hw := hw
  hcard := hcard
  hstab := hstab
  F := F
  hvan := fun i => (hpt i).elim fun _ hy => hvan_of_point hDx D₀.AF i hd hw (hFl i) hy.1 hy.2

theorem preOfDist_AF (hDx : PdExt Dx) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (D₀ : Distinguished ED Δ Dx s₀)
    (hds : ED.d s₀ ≠ 0) (hU : ConormalUnique ED s₀) (d : ℕ) (hd : 0 < d) (w : 𝕂)
    (hw : w ^ d = polyBar (X none)) (hcard : Δ.card = d) (hstab : ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀)
    (F : Fin 3 → Pwx m₁ m₂ m₃) (hFl : ∀ i, OnlyList i (F i))
    (hpt : ∀ i, ∃ y, QGraphPointAt D₀.AF i y ∧ aeval (ptY w i y) (F i) = 0) :
    (preOfDist (QM := QM) (S3 := S3) hDx hs₀ D₀ hds hU d hd w hw hcard hstab F hFl hpt).AF = D₀.AF := rfl

end quarter

/-- the cover data and graph points at one active orbit, for one distinguished form (the body of the named input) -/
def GraphCoverAt {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (s₀ : Fin ED.n) (hs₀ : s₀ ∈ Δ) (D₀ : Distinguished ED Δ Dx s₀) : Prop :=
  ∃ (d : ℕ) (hd : 0 < d) (w : Kbar m₁ m₂ m₃) (hw : w ^ d = polyBar (X none)) (hcard : Δ.card = d)
    (hstab : ∀ σ : Gal m₁ m₂ m₃, σ w = w → Conj ED σ s₀ s₀) (F : Fin 3 → Pwx m₁ m₂ m₃)
    (hFd : ∀ l, F l ∣ coverSubst d (S3.f l))
    (hpt : ∀ i, ∃ y, QGraphPointAt D₀.AF i y ∧ aeval (ptY w i y) (F i) = 0),
    ∀ hU : ConormalUnique ED s₀,
      Nonempty (QSepExtraIn ((preOfDist (QM := QM) (S3 := S3) hDx hs₀ D₀
        (by rw [hΔ.2.1 s₀ hs₀]; exact one_ne_zero) hU d hd w hw hcard hstab F
        (fun l => onlyList_of_dvd_cover hd (S3.hf l).2.1.ne_zero (S3.hf l).1.1 (hFd l)) hpt).toIn hDx))

/-- **named input** (replaces `hvan`, `hsub` and the graph point of `CP.QuarterSepPointInput`): at every active orbit,
for every `PdExt Dx` and every distinguished form `D₀`, the cover data with graph points on which `F_i` vanishes, and
`QSepExtraIn` -/
def QuarterSepGraphInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (s₀ : Fin ED.n) (hs₀ : s₀ ∈ Δ) (D₀ : Distinguished ED Δ Dx s₀), GraphCoverAt QM S3 ED Δ hΔ Dx hDx s₀ hs₀ D₀

/-- `QuarterSepGraphInput` for eigen-data without padded indices (the audit A4) -/
def QuarterSepGraphInputD1 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ (Δ : Finset (Fin ED.n)) (hΔ : IsQuarterActive QM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    (s₀ : Fin ED.n) (hs₀ : s₀ ∈ Δ) (D₀ : Distinguished ED Δ Dx s₀), GraphCoverAt QM S3 ED Δ hΔ Dx hDx s₀ hs₀ D₀

/-- `CP.QuarterSepPointInput` for eigen-data without padded indices -/
def QuarterSepPointInputD1 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (S3 : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ (Δ : Finset (Fin ED.n)), IsQuarterActive QM S3 ED Δ →
    ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
      (pre : QSepCoverPre QM S3 ED Δ Dx), Nonempty (QSepExtraIn (pre.toIn hDx)) ∧
      ∀ i : Fin 3, ∃ y : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃, QGraphPointAt pre.AF i y

/-- one active orbit: the conclusion of `QuarterSepPointInput` from a distinguished form and `GraphCoverAt` -/
theorem sepPoint_at {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
    {Δ : Finset (Fin ED.n)} (hD : QuarterDistinguished) (hU : QuarterConormalUnique)
    (hΔ : IsQuarterActive QM S3 ED Δ)
    (hG : ∀ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
      (s₀ : Fin ED.n) (hs₀ : s₀ ∈ Δ) (D₀ : Distinguished ED Δ Dx s₀), GraphCoverAt QM S3 ED Δ hΔ Dx hDx s₀ hs₀ D₀) :
    ∃ (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
      (pre : QSepCoverPre QM S3 ED Δ Dx), Nonempty (QSepExtraIn (pre.toIn hDx)) ∧
      ∀ i : Fin 3, ∃ y : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃, QGraphPointAt pre.AF i y := by
  obtain ⟨Dx, hDx⟩ := exists_pdExt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
  obtain ⟨s₀, hs₀, ⟨D₀⟩⟩ := hD QM S3 ED Δ hΔ Dx hDx
  obtain ⟨d, hd, w, hw, hcard, hstab, F, hFd, hpt, hex⟩ := hG Dx hDx s₀ hs₀ D₀
  have hU₀ : ConormalUnique ED s₀ := hU QM S3 ED Δ hΔ s₀ hs₀
  refine ⟨Dx, hDx, _, hex hU₀, fun i => ?_⟩
  obtain ⟨y, hy, -⟩ := hpt i
  exact ⟨y, hy⟩

/-- **`CP.QuarterSepPointInput` from the chart's distinguished form, unique conormals and `QuarterSepGraphInput`**:
`hsub` and `hvan` are no longer inputs -/
theorem quarterSepPoint_of_graph (hD : QuarterDistinguished) (hU : QuarterConormalUnique)
    (hG : QuarterSepGraphInput) : QuarterSepPointInput :=
  fun QM S3 ED Δ hΔ => sepPoint_at hD hU hΔ (hG QM S3 ED Δ hΔ)

/-- the same without padded indices -/
theorem quarterSepPointD1_of_graph (hD : QuarterDistinguished) (hU : QuarterConormalUnique)
    (hG : QuarterSepGraphInputD1) : QuarterSepPointInputD1 :=
  fun QM S3 ED h1 Δ hΔ => sepPoint_at hD hU hΔ (hG QM S3 ED h1 Δ hΔ)

/-- **`QuarterScalarTInput` from the same inputs** (the hypothesis of `quarterScalarT_of_pre`) -/
theorem quarterScalarT_of_graph (hD : QuarterDistinguished) (hU : QuarterConormalUnique)
    (hG : QuarterSepGraphInput) : QuarterScalarTInput :=
  quarterScalarT_of_pre fun QM S3 ED Δ hΔ => by
    obtain ⟨Dx, hDx, pre, hex, -⟩ := quarterSepPoint_of_graph hD hU hG QM S3 ED Δ hΔ
    exact ⟨Dx, hDx, pre, hex⟩

end Circle.BQ
