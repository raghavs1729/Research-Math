import P.S45.SepFacGeneric
import P.S45.GraphGenAlg

/-!
# S45/GraphGen — `GraphGenericAt` from the graph point (chart input (Y))

Source: w2-a7.tex, `lem:w2-dual` (l.692–737) and `prop:w2-sep` (a) (l.757–758: "the graph points `y_i` with `n` fixed
lie in `L_i ∩ ker n_i`, of dimension `m_i − 1 − r_i`, which is also the dimension of that family").

**Statement finding `GraphGenericOfPoint`.** `GraphGenericAt S3 AF w i` (`S45/SepFacGeneric.lean`) names no graph
point and has no hypothesis linking `w`, `AF` and `S3`; it is not provable as a bare `Prop`. Corrected form:
`graphGenericAt_of_point`, with the graph point as the named hypothesis `GraphPointAt`.

**Chart input (Y)** `GraphPointAt S3 AF w i y` (the chart `x = y + Σ b_i h_i` of `ℓ` read at the generic point,
l.700–706): `y` lies on list `i`, (Y1) `f_i(w^{|Δ|}, y) = 0`, (Y2) `n_i(y) = 0` (homogeneity), (Y3a) `n_i(∂_b y) = 0`
(`n_i` is conormal to the projected graph), (Y3b) every `u` on list `i` with `n_i(u) = 0` is `d_v y` for some `v`
(`x ↦ y_i` is a submersion onto the projected graph).

**Proof of `graphGenericAt_of_point`** (differential algebra only). `W = {u on list i : n_i·u = 0, (∂_b n_i)·u = 0}`
contains `potKer AF i ∩ ker n_i`. `Φ = {v : d_v n_i = 0}`, `𝔑` the constants of `{d_v : v ∈ Φ}`. `W` is stable
under these `d_v`, so it has a basis `b_k` with entries in `𝔑` (`exists_basis_const`). `y ∈ W`. By (Y3b) pick `v_k`
with `d_{v_k} y = b_k`; `(∂_b n)·(∂_c y)` is symmetric, so `d_{v_k} n_i` kills `ker n_i` on list `i`, and
`n_i(e_i) = 1` gives `v_k ∈ Φ`. Then `d_{v_j} c_k = δ_{jk}` for `y = Σ c_k b_k`, and
`algebraicIndependent_of_derivations` gives the algebraic independence of `c` over `𝔑`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

/-- **chart input (Y)**: `y` is the graph point of list `i` at the generic point (w2-a7.tex l.700–706, l.757) -/
def GraphPointAt (S3 : S3Data MM.T) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) (i : Fin 3)
    (y : Idx m₁ m₂ m₃ → 𝕂) : Prop :=
  y = listPart i y ∧
  aeval (ptY w i y) (coverSubst Δ.card (S3.f i)) = 0 ∧
  ∑ a, AF.nv i a * y a = 0 ∧
  (∀ b, ∑ a, AF.nv i a * Dx b (y a) = 0) ∧
  (∀ u : Idx m₁ m₂ m₃ → 𝕂, u = listPart i u → ∑ a, AF.nv i a * u a = 0 →
    ∃ v : Idx m₁ m₂ m₃ → 𝕂, ∀ a, dDir Dx v (y a) = u a)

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

theorem mem_gaussSpace {i : Fin 3} {n u : Idx m₁ m₂ m₃ → 𝕂} :
    u ∈ gaussSpace Dx i n ↔
      (∀ a, listOf a ≠ i → u a = 0) ∧ ∑ a, n a * u a = 0 ∧ ∀ b, ∑ a, Dx b (n a) * u a = 0 := Iff.rfl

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
  have hα : ∑ a, alphaLog 𝕂 MM.T AF.nv i a * p a = 0 := by
    simp only [alphaLog, div_mul_eq_mul_div, ← Finset.sum_div, hnp, zero_div]
  refine ⟨eq_listPart_iff.1 hpl, hnp, fun b => ?_⟩
  have h := hq b
  simp only [hα, zero_smul, sub_zero] at h
  exact h

/-- **`GraphGenericAt` from the graph point** (the corrected form, finding `GraphGenericOfPoint`) -/
theorem graphGenericAt_of_point (hDx : PdExt Dx) (hs₀ : s₀ ∈ Δ) {AF : ActiveForm ED Δ Dx s₀} {w : 𝕂}
    (hw : w ^ Δ.card = polyBar (X none)) {i : Fin 3} {y : Idx m₁ m₂ m₃ → 𝕂}
    (hy : GraphPointAt S3 AF w i y) : GraphGenericAt S3 AF w i := by
  classical
  obtain ⟨hyl, hY1, hY2, hY3a, hY3b⟩ := hy
  have hnoff : ∀ a, listOf a ≠ i → AF.nv i a = 0 := fun a h => nv_off AF i a h
  have hne : AF.nv i (AF.e i) = 1 := AF.normed i
  generalize hn : AF.nv i = n at hY2 hY3a hY3b hnoff hne
  have hpot : ∀ p ∈ potKer AF i, ∑ a, AF.nv i a * p a = 0 → p ∈ gaussSpace Dx i n := fun p hp hnp => by
    rw [← hn]
    exact potKer_le_gaussSpace hp hnp
  have hd0 : Δ.card ≠ 0 := (Finset.card_pos.2 ⟨s₀, hs₀⟩).ne'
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
  -- `w` is a constant
  have hz0 : polyBar (X none : Pwx m₁ m₂ m₃) ≠ 0 := fun h =>
    X_ne_zero (none : ZX m₁ m₂ m₃) (IsFractionRing.injective _ (Kzx m₁ m₂ m₃)
      (by rw [(map_eq_zero (algebraMap (Kzx m₁ m₂ m₃) 𝕂)).1 h, map_zero]))
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hd0] at hw
    exact hz0 hw.symm
  have hDw : ∀ b, Dx b w = 0 := by
    intro b
    have hz : Dx b (polyBar (X none)) = 0 := by
      unfold polyBar
      rw [hDx b, pderiv_X_of_ne (Option.some_ne_none b).symm, map_zero, map_zero]
    have h := congrArg (Dx b) hw
    rw [Derivation.leibniz_pow, hz, nsmul_eq_mul, smul_eq_mul] at h
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hd0))).resolve_left
      (pow_ne_zero _ hw0)
  refine ⟨constField Dx Φ, r, bb, c, ?_, ?_, hbN, ?_, ?_, ?_⟩
  · intro v _
    rw [dirDer_apply]
    simp [dDir, hDw]
  · intro z v _
    exact Derivation.map_algebraMap _ z
  · intro p hp hnp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).1
      (by rw [hbspan]; exact hpot p hp hnp)
    exact ⟨t, ht.symm⟩
  · exact GraphGenAlg.algebraicIndependent_of_derivations (constField Dx Φ) (fun j => dirDer Dx (vk j))
      (fun j a ha => ha _ (hΦ j)) c hδc
  · rw [hc]
    exact hY1

/-- **`SepFactorExists` from the graph points** (with `sepFactorExists_of_generic`) -/
theorem sepFactorExists_of_points (hDx : PdExt Dx) (hs₀ : s₀ ∈ Δ) {AF : ActiveForm ED Δ Dx s₀} {w : 𝕂}
    (hw : w ^ Δ.card = polyBar (X none)) (h : ∀ i, ∃ y, GraphPointAt S3 AF w i y) :
    SepFactorExists S3 AF w :=
  sepFactorExists_of_generic hs₀ fun i => (h i).elim fun _ hy => graphGenericAt_of_point hDx hs₀ hw hy

end Sep

end S45

end Circle
