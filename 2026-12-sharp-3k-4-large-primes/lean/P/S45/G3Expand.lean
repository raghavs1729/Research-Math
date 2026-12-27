import P.S45.G3Chart
import P.S3.PolarIIMain

/-!
# S45/G3Expand — the chart expansion of a section's field at any centre (item 5.2 of the `PolarPairVal0TN` plan)

At `T = τ ≡ ζ^n` in the chart (`n` in the band-free range, `n = 0` allowed), the field of a section `c` is an
integral `Ω`-combination of regular sections of the positive plane: `ε(fieldX c) = Σ Φ_j φ(b_j)`, `val Φ_j ≤ 1`,
`b_j` regular with list sums `r_l g_j` (`polar_i_posPlane`); if some list sum `y_l(c, ζ^n)` is nonzero, the residue
`Σ Φ_j ψ(g_j)` is a unit. The proof is the block in `polarIIaGap_of_transport` (PolarIIMain.lean; `descent_expand`,
`exists_satBasis`, `coeffs_integral_Ω`, `eps_fieldX`, `P_generic`) with the conclusion kept instead of the
contradiction. Source: w2-a6.tex l.863–876 (`lem:w2-polar` (a)).

Main results: `S_bound0`, **`chart_expand`**.
-/

open MvPolynomial Circle Finset
open Circle.Trio (KT varT varX)
open scoped Matrix

noncomputable section

namespace S3.PII

open PV PI S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Ωm" => Ω m₁ m₂ m₃
local notation "cΩ" => algebraMap ℂ (Ω m₁ m₂ m₃)
local notation "vΩ" => PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)

theorem S_bound0 (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hQ : IK.QInt T Q) (hbal : T.Balanced) {L : ℕ}
    (hL : 2 * m₃ + 1 ≤ L) {n : ℕ} (hn : n + L ≤ ⌊T.A.mass * Q⌋₊) (l : Fin 3) (a' : Idx m₁ m₂ m₃)
    (ha' : listOf a' = l) : jIndex a' + n + 1 < (T.digitsOfList Q IK.cl l).card := by
  have hn1 : (n : ℝ) + L ≤ T.A.mass * Q := by
    have h1 : n + L ≤ ⌊T.A.mass * Q⌋₊ := hn
    have h2 : (⌊T.A.mass * Q⌋₊ : ℝ) ≤ T.A.mass * Q :=
      Nat.floor_le (mul_nonneg (Finset.sum_nonneg fun i _ => (T.A.width_pos i).le) (Nat.cast_nonneg _))
    have : ((n + L : ℕ) : ℝ) ≤ ⌊T.A.mass * Q⌋₊ := by exact_mod_cast h1
    push_cast at this; linarith
  have hL' : (2 * m₃ + 1 : ℝ) ≤ L := by exact_mod_cast hL
  have hcard := IK.card_digitsOfList T Q hQ l
  obtain ⟨s0, s1, s2⟩ := IK.sum_filter_list (M := ℝ) (fun a : Idx m₁ m₂ m₃ =>
    Q * (T.endOf a - T.startOf a) + (if IK.cl l then 1 else -1))
  obtain ⟨hab, hbc⟩ := hbal
  suffices hR : ((jIndex a' + n + 1 : ℕ) : ℝ) < ((T.digitsOfList Q IK.cl l).card : ℝ) by exact_mod_cast hR
  rw [hcard]
  push_cast
  rcases a' with i | i | i <;> simp only [listOf] at ha' <;> subst ha'
  · rw [s0]
    simp only [Trio.endOf, Trio.startOf, jIndex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show IK.cl 0 = true from rfl, if_pos rfl]
    have hi : (i.val : ℝ) + 1 ≤ m₁ := by exact_mod_cast i.isLt
    have : ∑ x : Fin m₁, (T.A.e x - T.A.b x) = T.A.mass := rfl
    rw [this]; nlinarith
  · rw [s1]
    simp only [Trio.endOf, Trio.startOf, jIndex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show IK.cl 1 = true from rfl, if_pos rfl]
    have hi : (i.val : ℝ) + 1 ≤ m₂ := by exact_mod_cast i.isLt
    have : ∑ x : Fin m₂, (T.B.e x - T.B.b x) = T.B.mass := rfl
    rw [this, ← hab]; nlinarith
  · rw [s2]
    simp only [Trio.endOf, Trio.startOf, jIndex, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show IK.cl 2 = false from rfl, if_neg (by decide)]
    have hi : (i.val : ℝ) + 1 ≤ m₃ := by exact_mod_cast i.isLt
    have : ∑ x : Fin m₃, (T.C.e x - T.C.b x) = T.C.mass := rfl
    rw [this, ← hbc, ← hab]; nlinarith

/-- the digit bound at a centre `n` with `n + L ≤ ⌊mass·Q⌋` -/
theorem hn_of_bound (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hQint : IK.QInt MM.T Q) {L : ℕ}
    (hL : 2 * m₃ + 1 ≤ L) (hdig : ∀ a, (MM.T.digitsOfArc Q IK.cl a).Nonempty) {n : ℕ}
    (hnL : n + L ≤ ⌊MM.T.A.mass * Q⌋₊) :
    ∀ l, n + Fintype.card (Al m₁ m₂ m₃ l) < (MM.T.digitsOfList Q IK.cl l).card := by
  intro l
  obtain ⟨a₁, ha₁⟩ := exists_arc_of_MM MM l
  have hb1 := S_bound0 MM.T Q hQint MM.balanced hL hnL l a₁ ha₁
  have hpos := card_Al_pos MM.T Q hdig (l := l) (by omega)
  obtain ⟨a, ha⟩ := exists_jIndex (l := l) (k := Fintype.card (Al m₁ m₂ m₃ l) - 1) (Nat.sub_lt hpos one_pos)
  have := S_bound0 MM.T Q hQint MM.balanced hL hnL l a.1 a.2
  rw [ha] at this
  omega

/-- **the chart expansion of a section's field at `τ ≡ ζ^n`** -/
theorem chart_expand (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (Q : ℕ) [NeZero Q] (hQint : IK.QInt MM.T Q)
    (L dF k : ℕ) (hL : 2 * m₃ + 1 ≤ L) (hLk : L ≤ k)
    (hstab : ∀ w ∈ MM.T.GammaSpan S3.Rsp Q IK.cl L dF k,
      (fun a => σn Q 1 (w a)) ∈ MM.T.GammaSpan S3.Rsp Q IK.cl L dF k)
    (hdig : ∀ a, (MM.T.digitsOfArc Q IK.cl a).Nonempty)
    {c : Idx m₁ m₂ m₃ → ℤ → MvPolynomial (Idx m₁ m₂ m₃) ℂ}
    (hcX : MM.T.fieldX Q IK.cl c ∈ MM.T.GammaSpan S3.Rsp Q IK.cl L dF k)
    {n : ℕ} (hn' : ∀ l, n + Fintype.card (Al m₁ m₂ m₃ l) < (MM.T.digitsOfList Q IK.cl l).card)
    {τ : Ωm} (hτ : τ ^ Q = 1 + sΩ) (hτn : vΩ (τ - cΩ (zeta Q ^ n)) < 1) :
    ∃ (r : ℕ) (b : Fin r → Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (g : Fin r → Kvt m₁ m₂ m₃) (Φ : Fin r → Ωm),
      (∀ j, RegSecE (MM.T.posPlane S3.Rsp Q ![true, true, false] L dF k) (b j) ∧
        ∀ l, RegRed (usumE (b j) l) (rRespE MM.T S3.Rsp l * g j)) ∧
      (∀ j, vΩ (Φ j) ≤ 1) ∧
      (∀ a, eps Q hτ (MM.T.fieldX Q IK.cl c a) = ∑ j, Φ j * φ (b j a)) ∧
      (∀ l, MM.T.yAt Q IK.cl c n l ≠ 0 → vΩ (∑ j, Φ j * ψ (g j)) = 1) := by
  classical
  -- descent
  obtain ⟨F, hF, hFeq⟩ := descent_expand Q MM.T S3.Rsp IK.cl L dF k hstab hcX
  -- saturated basis
  obtain ⟨r, b, bb, hbV, hbb, hli, hspan⟩ := exists_satBasis
    (polarFields (MM.T.posPlane S3.Rsp Q IK.cl L dF k)) (regular_polarFields _)
  have hreg : ∀ j, RegSecE (MM.T.posPlane S3.Rsp Q IK.cl L dF k) (b j) := fun j =>
    ⟨hbV j, fun a => ⟨_, hbb j a⟩⟩
  choose g hg using fun j => polar_i_posPlane MM S3 Q L dF k hQint hL hLk (b j) (hreg j)
  set P : Idx m₁ m₂ m₃ → Ωm := fun a => eps Q hτ (MM.T.pOfX Q IK.cl a)
  obtain ⟨hPint, hPgen⟩ := P_generic MM.T Q hdig hn' hτ hτn P (fun l a => eps_pOfX MM.T Q hdig hn' hτ hτn l a)
  have hτv := tau_val Q hτn
  have hPP : ∀ a, vΩ (P a - P a) < 1 := fun a => by rw [sub_self, map_zero]; exact zero_lt_one
  set Y : Idx m₁ m₂ m₃ → Ωm := fun a => eps Q hτ (MM.T.fieldX Q IK.cl c a)
  have hY : ∀ a, Y a = ∑ u ∈ MM.T.digitsOfArc Q IK.cl a, aeval P (c a u) * τ ^ u :=
    fun a => eps_fieldX MM.T Q hτ c a
  have hYint : ∀ a, vΩ (Y a) ≤ 1 := by
    intro a
    rw [hY a]
    refine Valuation.map_sum_le _ fun u _ => ?_
    beta_reduce
    rw [Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)), map_zpow₀, hτv, one_zpow, mul_one]
    exact (aeval_cong (c a u) hPint hPint hPP).1
  -- the expansion along the saturated basis
  choose ψc hψc using fun i => (Submodule.mem_span_range_iff_exists_fun (Kst m₁ m₂ m₃)).1
    (hspan (iota_mem_span (hF i)))
  set Φ : Fin r → Ωm := fun j => ∑ i ∈ range Q, (Q : Ωm)⁻¹ * τ ^ (-(i : ℤ)) * φ (ψc i j)
  have hYexp : ∀ a, Y a = ∑ j, Φ j * φ (b j a) := by
    intro a
    show eps Q hτ (MM.T.fieldX Q IK.cl c a) = _
    rw [hFeq a, map_sum]
    simp only [map_mul, map_inv₀, map_natCast, map_zpow₀, eps_varT, eps_psiQ]
    have hι : ∀ i, ι (F i a) = ∑ j, ψc i j * b j a := by
      intro i
      have := congrFun (hψc i) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    simp only [hι, map_sum, map_mul, mul_sum, Φ, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have hΦ := coeffs_integral_Ω b bb hbb hli Φ (fun a => by rw [← hYexp a]; exact hYint a)
  refine ⟨r, b, g, Φ, fun j => ⟨hreg j, hg j⟩, hΦ, hYexp, fun l₀ hy => ?_⟩
  -- the list sum at `l₀` is a unit
  have hsum1 : vΩ (∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l₀), Y a) = 1 := by
    refine val_eq_one_of_cong (hPgen _ hy) ?_
    rw [Trio.yAt, map_sum, ← sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun a _ => ?_
    beta_reduce
    rw [hY a, map_sum, ← sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun u _ => ?_
    beta_reduce
    rw [map_mul, aeval_C, ← mul_sub (aeval P (c a u)), Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
    obtain ⟨S, hS1, -, hS3⟩ := zpow_taylor (pow_ne_zero n zeta_ne_zero') hτn u
    have e : algebraMap ℂ Ωm ((zeta Q ^ (n : ℤ)) ^ u) = cΩ (zeta Q ^ n) ^ u := by
      rw [map_zpow₀, zpow_natCast]
    rw [e, hS3, Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_cong (c a u) hPint hPint hPP).1)
      (lt_of_le_of_lt (mul_le_of_le_one_right' hS1) hτn)
  -- the same sum is `≡ ψ(r_{l₀}) · Σ Φ_j ψ(g_j)`
  set G : Ωm := ∑ j, Φ j * ψ (g j) with hG
  have hcong : vΩ (∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l₀), Y a -
      ψ (rRespE MM.T S3.Rsp l₀) * G) < 1 := by
    simp only [hYexp]
    rw [sum_comm, hG, mul_sum, ← sum_sub_distrib]
    by_cases hr : r = 0
    · subst hr; simp
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    have e : ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l₀), Φ j * φ (b j a) -
        ψ (rRespE MM.T S3.Rsp l₀) * (Φ j * ψ (g j)) =
        Φ j * (φ (usumE (b j) l₀) - ψ (rRespE MM.T S3.Rsp l₀ * g j)) := by
      rw [usumE, map_sum, map_mul, mul_sub, mul_sum]; ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hΦ j)) (regRed_val (hg j l₀)).2
  have hGle : vΩ G ≤ 1 := Valuation.map_sum_le _ fun j _ => by
    rw [map_mul]; exact mul_le_one (hΦ j) (val_ψ_le _)
  have h1 : vΩ (ψ (rRespE MM.T S3.Rsp l₀) * G) = 1 :=
    val_eq_one_of_cong hsum1 (by rw [Valuation.map_sub_swap]; exact hcong)
  rw [map_mul] at h1
  have hr1 := val_ψ_le (rRespE MM.T S3.Rsp l₀)
  by_contra hne
  have hlt : vΩ G < 1 := lt_of_le_of_ne hGle hne
  have := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hr1 hlt zero_le zero_lt_one
  rw [h1, one_mul] at this
  exact lt_irrefl _ this

end S3.PII
