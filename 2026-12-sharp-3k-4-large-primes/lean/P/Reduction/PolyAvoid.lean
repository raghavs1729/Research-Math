import P.Reduction.Limit
import P.Reduction.Window

/-!
# B1.6, first part: avoidance from the triple constraints; goodness near a good configuration

* `warcs b e`, `wopen b e`: the closed and open arcs of endpoint arrays (zero widths allowed).
* `avoid_of_tri` (U5): the triple constraints `K ≤ bᵢ+bⱼ+b_k`, `eᵢ+eⱼ+e_k ≤ K+1` exclude `0` from each
  of the three sums with one open arc.
* `inArc_dil_of_close`, `warcs_close`: windows survive moving the endpoints by `δ` (length `+2hδ`).
* `good_of_close` (openness of goodness, U3): a strict trio whose first two lists are `δ`-close to
  sets in windows of total length `u + v` with `u + v + 4hδ < 1` is good (rectification).
* `good_of_approx` (closedness of goodness, U3): a trio approximated by good trios is good.
-/

open Set Pointwise MeasureTheory Filter Topology

noncomputable section

namespace Reduction

open Circle

/-- B1.4 (least form), as a hypothesis (the type of `RectLeast` of the linalg argument) -/
def RectLeastH : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃), 0 < m₁ → 0 < m₂ → T.Strict → ∀ (h : ℕ), 0 < h →
    ∀ (u v : ℝ), u + v < 1 → InArc (dil h T.A.toSet) u → InArc (dil h T.B.toSet) v → T.Good

/-- closed arcs of an endpoint array -/
def warcs {m : ℕ} (b e : Fin m → ℝ) : Set 𝕋 := ⋃ i, ((↑) : ℝ → 𝕋) '' Icc (b i) (e i)

/-- open arcs of an endpoint array -/
def wopen {m : ℕ} (b e : Fin m → ℝ) : Set 𝕋 := ⋃ i, ((↑) : ℝ → 𝕋) '' Ioo (b i) (e i)

theorem avoid_of_tri {m₁ m₂ m₃ : ℕ} (K : Fin m₁ → Fin m₂ → Fin m₃ → ℤ)
    (bA eA : Fin m₁ → ℝ) (bB eB : Fin m₂ → ℝ) (bC eC : Fin m₃ → ℝ)
    (hK : ∀ i j k, (K i j k : ℝ) ≤ bA i + bB j + bC k ∧ eA i + eB j + eC k ≤ K i j k + 1) :
    (0 : 𝕋) ∉ warcs bA eA + warcs bB eB + wopen bC eC ∧
    (0 : 𝕋) ∉ warcs bA eA + wopen bB eB + warcs bC eC ∧
    (0 : 𝕋) ∉ wopen bA eA + warcs bB eB + warcs bC eC := by
  have core : ∀ i j k (s t u : ℝ), s ∈ Icc (bA i) (eA i) → t ∈ Icc (bB j) (eB j) →
      u ∈ Icc (bC k) (eC k) → ((s : 𝕋) + (t : 𝕋) + (u : 𝕋) = 0) →
      (bA i < s ∧ s < eA i) ∨ (bB j < t ∧ t < eB j) ∨ (bC k < u ∧ u < eC k) → False := by
    intro i j k s t u hs ht hu h0 hint
    have h1 : ((s + t + u : ℝ) : 𝕋) = ((0 : ℝ) : 𝕋) := by
      rw [AddCircle.coe_add, AddCircle.coe_add, h0]; rfl
    obtain ⟨n, hn⟩ := coe_eq_coe_iff_int.1 h1
    have hK' := hK i j k
    have hlt : (K i j k : ℝ) < n ∧ (n : ℝ) < K i j k + 1 := by
      rcases hint with h | h | h <;> constructor <;>
        linarith [hs.1, hs.2, ht.1, ht.2, hu.1, hu.2, h.1, h.2, hK'.1, hK'.2]
    have h2 : K i j k < n := by exact_mod_cast hlt.1
    have h3 : n < K i j k + 1 := by exact_mod_cast hlt.2
    omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, h0⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hz
    exact core i j k s t u hs ht (Ioo_subset_Icc_self hu) h0 (Or.inr (Or.inr hu))
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, h0⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hz
    exact core i j k s t u hs (Ioo_subset_Icc_self ht) hu h0 (Or.inr (Or.inl ht))
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, h0⟩
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hz
    exact core i j k s t u (Ioo_subset_Icc_self hs) ht hu h0 (Or.inl hs)

theorem warcs_close {m : ℕ} {b e b' e' : Fin m → ℝ} {δ : ℝ} (hle' : ∀ i, b' i ≤ e' i)
    (hc : ∀ i, |b i - b' i| ≤ δ ∧ |e i - e' i| ≤ δ) :
    ∀ x ∈ warcs b e, ∃ s t : ℝ, (s : 𝕋) = x ∧ (t : 𝕋) ∈ warcs b' e' ∧ |s - t| ≤ δ := by
  intro x hx
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
  have h1 := hc i
  rw [abs_le, abs_le] at h1
  have hmem : ∀ t ∈ Icc (b' i) (e' i), ((t : ℝ) : 𝕋) ∈ warcs b' e' := fun t ht =>
    mem_iUnion.2 ⟨i, t, ht, rfl⟩
  by_cases hlt : s < b' i
  · exact ⟨s, b' i, rfl, hmem _ ⟨le_rfl, hle' i⟩, by
      rw [abs_le]; constructor <;> linarith [hs.1]⟩
  by_cases hgt : e' i < s
  · exact ⟨s, e' i, rfl, hmem _ ⟨hle' i, le_rfl⟩, by
      rw [abs_le]; constructor <;> linarith [hs.2]⟩
  push Not at hlt hgt
  exact ⟨s, s, rfl, hmem _ ⟨hlt, hgt⟩, by rw [sub_self, abs_zero]; linarith⟩

theorem inArc_dil_of_close {S S' : Set 𝕋} {h : ℕ} {δ ℓ : ℝ}
    (hclose : ∀ x ∈ S, ∃ s t : ℝ, (s : 𝕋) = x ∧ (t : 𝕋) ∈ S' ∧ |s - t| ≤ δ)
    (hin : InArc (dil h S') ℓ) : InArc (dil h S) (ℓ + 2 * h * δ) := by
  obtain ⟨c, hc⟩ := hin
  refine ⟨c - h * δ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, t, rfl, ht, hst⟩ := hclose x hx
  obtain ⟨r, hr, hrt⟩ := hc (dil_coe h ht)
  obtain ⟨k, hk⟩ := coe_eq_coe_iff_int.1 hrt
  rw [abs_le] at hst
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have h1 : (h : ℝ) * (s - t) ≤ h * δ := mul_le_mul_of_nonneg_left hst.2 hh0
  have h2 : -((h : ℝ) * δ) ≤ h * (s - t) := by nlinarith [hst.1]
  refine ⟨r + h * (s - t), ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
  show ((r + h * (s - t) : ℝ) : 𝕋) = h • ((s : ℝ) : 𝕋)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, coe_eq_coe_iff_int]
  exact ⟨k, by linarith⟩

/-- openness of goodness -/
theorem good_of_close (hrect : RectLeastH) {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hT : T.Strict) (bA' eA' : Fin m₁ → ℝ) (bB' eB' : Fin m₂ → ℝ)
    (hleA : ∀ i, bA' i ≤ eA' i) (hleB : ∀ j, bB' j ≤ eB' j) {h : ℕ} (hh : 0 < h) {u v δ : ℝ}
    (hcA : ∀ i, |T.A.b i - bA' i| ≤ δ ∧ |T.A.e i - eA' i| ≤ δ)
    (hcB : ∀ j, |T.B.b j - bB' j| ≤ δ ∧ |T.B.e j - eB' j| ≤ δ)
    (hA : InArc (dil h (warcs bA' eA')) u) (hB : InArc (dil h (warcs bB' eB')) v)
    (hsum : u + v + 4 * h * δ < 1) : T.Good := by
  have hA' := inArc_dil_of_close (S := T.A.toSet) (fun x hx => warcs_close hleA hcA x hx) hA
  have hB' := inArc_dil_of_close (S := T.B.toSet) (fun x hx => warcs_close hleB hcB x hx) hB
  exact hrect T hm₁ hm₂ hT h hh (u + 2 * h * δ) (v + 2 * h * δ) (by linarith) hA' hB'

/-- arrays of two trios within `ε` -/
def TrioClose {m₁ m₂ m₃ : ℕ} (T T' : Trio m₁ m₂ m₃) (ε : ℝ) : Prop :=
  (∀ i, |T.A.b i - T'.A.b i| ≤ ε ∧ |T.A.e i - T'.A.e i| ≤ ε) ∧
  (∀ j, |T.B.b j - T'.B.b j| ≤ ε ∧ |T.B.e j - T'.B.e j| ≤ ε) ∧
  (∀ k, |T.C.b k - T'.C.b k| ≤ ε ∧ |T.C.e k - T'.C.e k| ≤ ε)

lemma mass_close {m : ℕ} (X Y : ArcList m) {ε : ℝ}
    (h : ∀ i, |X.b i - Y.b i| ≤ ε ∧ |X.e i - Y.e i| ≤ ε) : |X.mass - Y.mass| ≤ 2 * m * ε := by
  unfold ArcList.mass
  rw [← Finset.sum_sub_distrib]
  calc |∑ i, ((X.e i - X.b i) - (Y.e i - Y.b i))|
      ≤ ∑ i, |(X.e i - X.b i) - (Y.e i - Y.b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, 2 * ε := Finset.sum_le_sum fun i _ => by
        have h1 := h i
        rw [abs_le, abs_le] at h1
        rw [abs_le]; constructor <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2]
    _ = 2 * m * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma inArc_mono {X : Set 𝕋} {ℓ ℓ' : ℝ} (hle : ℓ ≤ ℓ') (h : InArc X ℓ) : InArc X ℓ' :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.trans (image_mono (Icc_subset_Icc le_rfl (by linarith)))⟩

/-- closedness of goodness -/
theorem good_of_approx {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (happrox : ∀ ε > 0, ∃ T' : Trio m₁ m₂ m₃, T'.Good ∧ TrioClose T T' ε) : T.Good := by
  classical
  obtain ⟨w₀, hw₀, hw₀'⟩ := exists_pos_le (ι := Fin m₁) T.A.width (fun _ => True)
    (fun i _ => T.A.width_pos i)
  set i₀ : Fin m₁ := ⟨0, hm₁⟩
  set H := ⌈2 / w₀⌉₊
  set M : ℝ := ((m₁ + m₂ + m₃ : ℕ) : ℝ)
  have hM1 : (m₁ : ℝ) ≤ M := by simp only [M]; exact_mod_cast (by omega : m₁ ≤ m₁ + m₂ + m₃)
  have hM2 : (m₂ : ℝ) ≤ M := by simp only [M]; exact_mod_cast (by omega : m₂ ≤ m₁ + m₂ + m₃)
  have hM3 : (m₃ : ℝ) ≤ M := by simp only [M]; exact_mod_cast (by omega : m₃ ≤ m₁ + m₂ + m₃)
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  set K := 8 * M + 2 * H
  -- one approximation step
  have step : ∀ ε, 0 < ε → ε ≤ w₀ / 4 → ∀ T' : Trio m₁ m₂ m₃, T'.Good → TrioClose T T' ε →
      ∃ h : ℕ, 0 < h ∧ h ≤ H ∧
        InArc (dil h T.A.toSet) (T.A.mass + T.deficit + K * ε) ∧
        InArc (dil h T.B.toSet) (T.B.mass + T.deficit + K * ε) ∧
        InArc (dil h T.C.toSet) (T.C.mass + T.deficit + K * ε) := by
    rintro ε hε hεw T' ⟨h, hh, hgA, hgB, hgC⟩ ⟨hcA, hcB, hcC⟩
    have dA := mass_close T.A T'.A hcA
    have dB := mass_close T.B T'.B hcB
    have dC := mass_close T.C T'.C hcC
    rw [abs_le] at dA dB dC
    have hdef : T'.deficit ≤ T.deficit + 2 * M * ε ∧ T'.deficit ≥ T.deficit - 2 * M * ε := by
      have hMeq : 2 * M * ε = 2 * m₁ * ε + 2 * m₂ * ε + 2 * m₃ * ε := by
        simp only [M]; push_cast; ring
      unfold Trio.deficit
      constructor <;> linarith [dA.1, dA.2, dB.1, dB.2, dC.1, dC.2]
    have hb' : 0 < T'.B.mass :=
      Finset.sum_pos (fun j _ => sub_pos.2 (T'.B.pos j)) ⟨⟨0, hm₂⟩, Finset.mem_univ _⟩
    have hc' : 0 ≤ T'.C.mass := Finset.sum_nonneg (fun k _ => (sub_pos.2 (T'.C.pos k)).le)
    have hℓ1 : T'.A.mass + T'.deficit < 1 := by unfold Trio.deficit; linarith
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    obtain ⟨c, hc⟩ := hgA
    set w' := T'.A.e i₀ - T'.A.b i₀
    have hw' : w₀ / 2 ≤ w' := by
      have h1 := hcA i₀
      rw [abs_le, abs_le] at h1
      have := hw₀' i₀ trivial
      unfold ArcList.width at this
      simp only [w']; linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2]
    have hsub : ((↑) : ℝ → 𝕋) '' Icc (h * T'.A.b i₀) (h * T'.A.b i₀ + h * w') ⊆
        ((↑) : ℝ → 𝕋) '' Icc c (c + (T'.A.mass + T'.deficit)) := by
      rintro _ ⟨s, hs, rfl⟩
      have ht : ((s / h : ℝ) : 𝕋) ∈ T'.A.toSet := by
        refine mem_iUnion.2 ⟨i₀, s / h, ⟨?_, ?_⟩, rfl⟩
        · rw [le_div_iff₀ hhr]; linarith [hs.1]
        · rw [div_le_iff₀ hhr]; simp only [w'] at hs; nlinarith [hs.2]
      have := hc (dil_coe h ht)
      rwa [mul_div_cancel₀ s hhr.ne'] at this
    have hw'0 : 0 ≤ w' := by linarith
    have hℓ0 : 0 ≤ T'.A.mass + T'.deficit := by
      obtain ⟨r, hr, -⟩ := hsub ⟨h * T'.A.b i₀, ⟨le_rfl, by nlinarith⟩, rfl⟩
      linarith [hr.1, hr.2]
    have hhw := len_le_of_arc_subset (by positivity) hℓ0 hℓ1 hsub
    have hH : h ≤ H := by
      have h1 : (h : ℝ) * (w₀ / 2) < 1 := by nlinarith
      have h2 : (h : ℝ) < 2 / w₀ := by rw [lt_div_iff₀ hw₀]; linarith
      exact_mod_cast (h2.trans_le (Nat.le_ceil _)).le
    have hhH : (h : ℝ) ≤ H := by exact_mod_cast hH
    refine ⟨h, hh, hH, ?_, ?_, ?_⟩
    · refine inArc_mono ?_ (inArc_dil_of_close (S := T.A.toSet)
        (fun x hx => warcs_close (fun i => (T'.A.pos i).le) hcA x hx) ⟨c, hc⟩)
      nlinarith [dA.1, hdef.1]
    · refine inArc_mono ?_ (inArc_dil_of_close (S := T.B.toSet)
        (fun x hx => warcs_close (fun i => (T'.B.pos i).le) hcB x hx) hgB)
      nlinarith [dB.1, hdef.1]
    · refine inArc_mono ?_ (inArc_dil_of_close (S := T.C.toSet)
        (fun x hx => warcs_close (fun i => (T'.C.pos i).le) hcC x hx) hgC)
      nlinarith [dC.1, hdef.1]
  -- a sequence of approximations
  set εs : ℕ → ℝ := fun n => min (w₀ / 4) (1 / ((n : ℝ) + 1))
  have hεs : ∀ n, 0 < εs n := fun n => lt_min (by positivity) (by positivity)
  have hseq : ∀ n : ℕ, ∃ h : ℕ, 0 < h ∧ h ≤ H ∧
      InArc (dil h T.A.toSet) (T.A.mass + T.deficit + K * εs n) ∧
      InArc (dil h T.B.toSet) (T.B.mass + T.deficit + K * εs n) ∧
      InArc (dil h T.C.toSet) (T.C.mass + T.deficit + K * εs n) := by
    intro n
    obtain ⟨T', hg, hcl⟩ := happrox (εs n) (hεs n)
    exact step (εs n) (hεs n) (min_le_left _ _) T' hg hcl
  choose hs hs0 hsH hsA hsB hsC using hseq
  obtain ⟨h, hhs, hfreq⟩ : ∃ h ∈ Finset.Icc 1 H, ∃ᶠ n in atTop, hs n = h := by
    by_contra hcon
    push Not at hcon
    have hev : ∀ᶠ n in atTop, ∀ h ∈ Finset.Icc 1 H, hs n ≠ h :=
      (Filter.eventually_all_finset _).2 fun h hh => by
        simpa only [Filter.not_frequently] using hcon h hh
    obtain ⟨n, hn⟩ := hev.exists
    exact hn (hs n) (Finset.mem_Icc.2 ⟨hs0 n, hsH n⟩) rfl
  have hK0 : 0 ≤ K := by positivity
  have hwin : ∀ (X : Set 𝕋) (ℓ : ℝ), (∀ n, hs n = h → InArc (dil h X) (ℓ + K * εs n)) →
      InArc (dil h X) ℓ := by
    intro X ℓ hX
    refine inArc_of_forall_pos fun η hη => ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / η)
    obtain ⟨n, hnN, hn⟩ := (Filter.frequently_atTop.1 hfreq) N₀
    obtain ⟨q, hq⟩ := hX n hn
    refine ⟨q, hq.trans (image_mono (Icc_subset_Icc le_rfl ?_))⟩
    have h1 : εs n ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (a := (N₀ : ℝ) + 1) (by positivity)
        (by have : (N₀ : ℝ) ≤ n := by exact_mod_cast hnN
            linarith)
    have h3 : K * (1 / ((N₀ : ℝ) + 1)) < η := by
      rw [div_lt_iff₀ hη] at hN₀
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h4 : K * εs n ≤ K * (1 / ((N₀ : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) hK0
    linarith
  exact ⟨h, (Finset.mem_Icc.1 hhs).1, hwin _ _ fun n hn => hn ▸ hsA n,
    hwin _ _ fun n hn => hn ▸ hsB n, hwin _ _ fun n hn => hn ▸ hsC n⟩

end Reduction
