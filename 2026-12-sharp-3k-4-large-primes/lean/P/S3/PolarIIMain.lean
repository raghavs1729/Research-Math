import P.S3.PolarIIEps
import P.S3.PolarIITransport

/-!
# S3/PolarIIMain — B3.14 (ii) on the positive plane, from the transport statement

Source: w2-a6.tex, proof of Lemma `lem:w2-polar`(a), l.863–876. `polarIIaGap_of_transport`: if `GammaSpan k` is
`σ`-stable at the gap twists (`TransportGap`, B3.12), then `PolarIIaGap`. Proof: a nonzero section `c` has nonzero
list sums `y_{l₀}(ζ^n)` at some `n ∈ 𝒮` (`section_zero_of_sums`); its field is a `ℂ(T)`-combination of
positive-plane vectors (`descent_expand`); take a saturated basis `b_j` of `ℂ(s,v,t) ⊗ posPlane` (`exists_satBasis`).
If all reductions `b̄_j` had zero list sums, then at `T = τ ≡ ζ^n` in `Ω` the field `ε(fieldX c) = Σ Φ_j b_j` would
have integral `Φ_j` (`coeffs_integral_Ω`) and list sum `≡ 0`, while that list sum is `≡ y_{l₀}(ζ^n)(P)`, a unit
(`P_generic`). So some `b_j` has a nonzero reduced list sum, and by (i) (`polar_i_posPlane`) it is `r g`, `g ≠ 0`.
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

theorem S_bound (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hQ : IK.QInt T Q) (hbal : T.Balanced) {L : ℕ}
    (hL : 2 * m₃ + 1 ≤ L) {n : ℕ} (hn : n ∈ Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L)) (l : Fin 3) (a' : Idx m₁ m₂ m₃)
    (ha' : listOf a' = l) : jIndex a' + n + 1 < (T.digitsOfList Q IK.cl l).card := by
  rw [Finset.mem_Icc] at hn
  have hn1 : (n : ℝ) + L ≤ T.A.mass * Q := by
    have h1 : n + L ≤ ⌊T.A.mass * Q⌋₊ := by omega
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



/-- vectors of the positive plane go into the span of its substituted polynomial fields -/
theorem iota_mem_span {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} {F : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃}
    (hF : F ∈ 𝒰) : (fun a => ι (F a)) ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields 𝒰) := by
  classical
  obtain ⟨δ, hδ⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ)) F
  choose Y hY using hδ
  have hδ0 : algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (δ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero δ.2 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  have hYU : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ 𝒰 := by
    have : (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) = (δ : MvPolynomial (ZX m₁ m₂ m₃) ℂ) • F := by
      funext a; rw [hY a]; rfl
    rw [this]; exact Submodule.smul_of_tower_mem _ _ hF
  have hmem : subVecE Y ∈ polarFields 𝒰 := ⟨Y, hYU, rfl⟩
  have : (fun a => ι (F a)) =
      (ι (algebraMap (MvPolynomial (ZX m₁ m₂ m₃) ℂ) (Kzx m₁ m₂ m₃) (δ : MvPolynomial (ZX m₁ m₂ m₃) ℂ)))⁻¹ • subVecE Y := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, subVecE, ← ι_alg, hY a, Algebra.smul_def, map_mul, ← mul_assoc,
      inv_mul_cancel₀ ((map_ne_zero ι).2 hδ0), one_mul]
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

theorem regular_polarFields (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) :
    ∀ y ∈ polarFields 𝒰, ∀ a, ∃ g, RegRed (y a) g := by
  rintro _ ⟨Y, -, rfl⟩ a
  exact ⟨_, regRed_alg _⟩

theorem exists_Q₂ (T : Trio m₁ m₂ m₃) : ∃ Q₂ : ℕ, ∀ a, 2 ≤ (Q₂ : ℝ) * (T.endOf a - T.startOf a) := by
  refine ⟨⌈∑ a, 2 / (T.endOf a - T.startOf a)⌉₊, fun a => ?_⟩
  have hw : 0 < T.endOf a - T.startOf a := sub_pos.2 (IK.startOf_lt_endOf T a)
  have h1 : 2 / (T.endOf a - T.startOf a) ≤ ∑ a, 2 / (T.endOf a - T.startOf a) :=
    Finset.single_le_sum (f := fun a => 2 / (T.endOf a - T.startOf a))
      (fun b _ => div_nonneg zero_le_two (sub_pos.2 (IK.startOf_lt_endOf T b)).le) (mem_univ a)
  have h2 := le_trans h1 (Nat.le_ceil _)
  rw [div_le_iff₀ hw] at h2
  linarith

theorem gammaSpan_ne_bot (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (closed : Fin 3 → Bool) (L dF k : ℕ) (h : T.posPlane Rsp Q closed L dF k ≠ ⊥) :
    T.GammaSpan Rsp Q closed L dF k ≠ ⊥ := by
  intro hb
  apply h
  rw [Trio.posPlane, Submodule.span_eq_bot]
  rintro _ ⟨Y, rfl, hY⟩
  rw [hb, Submodule.mem_bot] at hY
  funext a
  have := congrFun hY a
  simp only [Pi.zero_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at this
  have h0 : Y a = 0 := IK.substTQ_injective Q (by rw [this, substTQ_zero])
  rw [h0, map_zero]; rfl

theorem exists_section (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (closed : Fin 3 → Bool) (L dF k : ℕ) (h : T.GammaSpan Rsp Q closed L dF k ≠ ⊥) :
    ∃ c ∈ T.GammaSet Rsp Q closed L dF k, ∃ a u, c a u ≠ 0 := by
  by_contra h'
  push Not at h'
  apply h
  rw [Trio.GammaSpan, Submodule.span_eq_bot]
  rintro _ ⟨c, hc, rfl⟩
  funext a
  simp only [Trio.fieldX, h' c hc, map_zero, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

/-- **B3.14 (ii) from the transport statement** -/
theorem polarIIaGap_of_transport (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hT : TransportGap MM.T S3.Rsp) : PolarIIaGap MM S3.Rsp := by
  classical
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := hT dF L q₀ hq hL η hη
  obtain ⟨Q₂, hQ₂⟩ := exists_Q₂ MM.T
  set D := Fintype.card (Idx m₁ m₂ m₃)
  refine ⟨max (max Q₁ Q₂) (⌈((L + D + 1 : ℕ) : ℝ) / η⌉₊), fun Q _ hQ hA hQint k hk hgap hne => ?_⟩
  -- sizes
  have hkL : L + D + 1 ≤ k := by
    have h1 : ((L + D + 1 : ℕ) : ℝ) / η ≤ Q :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hQ)
    have h2 : ((L + D + 1 : ℕ) : ℝ) ≤ η * Q := by rw [div_le_iff₀ hη] at h1; linarith
    exact_mod_cast h2.trans hk
  have hdig : ∀ a, (MM.T.digitsOfArc Q IK.cl a).Nonempty := by
    intro a
    rw [← Finset.card_pos]
    have h1 := IK.card_digitsOfArc MM.T Q IK.cl hQint a
    have h2 : (2 : ℝ) ≤ Q * (MM.T.endOf a - MM.T.startOf a) := le_trans (hQ₂ a)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hQ))
        (sub_pos.2 (IK.startOf_lt_endOf MM.T a)).le)
    have : (0 : ℝ) < (MM.T.digitsOfArc Q IK.cl a).card := by rw [h1]; split_ifs <;> linarith
    exact_mod_cast this
  have hstab := hQ₁ Q (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hQ)) hA hQint k hk hgap
  obtain ⟨c, hc, hc0⟩ := exists_section MM.T S3.Rsp Q IK.cl L dF k (gammaSpan_ne_bot MM.T S3.Rsp Q IK.cl L dF k hne)
  -- the point `n` and the list `l₀`
  obtain ⟨n, hnS, l₀, hy⟩ : ∃ n ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), ∃ l, MM.T.yAt Q IK.cl c n l ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, u, hau⟩ := hc0
    exact hau (section_zero_of_sums MM.T S3.Rsp Q L dF k hQint MM.balanced hkL hc h a u)
  -- descent
  obtain ⟨F, hF, hFeq⟩ := descent_expand Q MM.T S3.Rsp IK.cl L dF k hstab
    (Submodule.subset_span ⟨c, hc, rfl⟩ : MM.T.fieldX Q IK.cl c ∈ MM.T.GammaSpan S3.Rsp Q IK.cl L dF k)
  -- saturated basis
  obtain ⟨r, b, bb, hbV, hbb, hli, hspan⟩ := exists_satBasis
    (polarFields (MM.T.posPlane S3.Rsp Q IK.cl L dF k)) (regular_polarFields _)
  have hLk : L ≤ k := by omega
  by_cases hex : ∃ j l, ∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), bb j a ≠ 0
  · obtain ⟨j, l, hjl⟩ := hex
    have hreg : RegSecE (MM.T.posPlane S3.Rsp Q IK.cl L dF k) (b j) := ⟨hbV j, fun a => ⟨_, hbb j a⟩⟩
    obtain ⟨g, hg⟩ := polar_i_posPlane MM S3 Q L dF k hQint hL hLk (b j) hreg
    refine ⟨b j, hreg, g, fun hg0 => hjl ?_, hg⟩
    have h1 : RegRed (usumE (b j) l) (∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), bb j a) :=
      regRed_sum _ _ _ fun a _ => hbb j a
    rw [← regRed_unique (hg l) h1, hg0, mul_zero]
  exfalso
  push Not at hex
  obtain ⟨τ, hτ, hτn⟩ := exists_tau (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q n
  have hn' : ∀ l, n + Fintype.card (Al m₁ m₂ m₃ l) < (MM.T.digitsOfList Q IK.cl l).card := by
    intro l
    obtain ⟨a₁, ha₁⟩ := exists_arc_of_MM MM l
    have hb1 := S_bound MM.T Q hQint MM.balanced hL hnS l a₁ ha₁
    have hpos := card_Al_pos MM.T Q hdig (l := l) (by omega)
    obtain ⟨a, ha⟩ := exists_jIndex (l := l) (k := Fintype.card (Al m₁ m₂ m₃ l) - 1) (Nat.sub_lt hpos one_pos)
    have := S_bound MM.T Q hQint MM.balanced hL hnS l a.1 a.2
    rw [ha] at this
    omega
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
  have hsmall : vΩ (∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l₀), Y a) < 1 := by
    simp only [hYexp]
    rw [sum_comm]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    beta_reduce
    rw [← mul_sum, ← map_sum, Valuation.map_mul (PV.val (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))]
    have hR : RegRed (∑ a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l₀), b j a) 0 := by
      have := regRed_sum _ _ _ fun a (_ : a ∈ univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l₀)) => hbb j a
      rwa [hex j l₀] at this
    have h2 := (regRed_val hR).2
    rw [map_zero, sub_zero] at h2
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hΦ j)) h2
  rw [hsum1] at hsmall
  exact lt_irrefl _ hsmall

/-- **`PolarIIGap` from transport and (iii)** -/
theorem polarIIGap_of_transport (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hT : TransportGap MM.T S3.Rsp) (hB : PolarIIbH MM.T S3.Rsp) : PolarIIGap MM S3.Rsp :=
  polarIIGap_of_cut MM S3.Rsp (polarIIaGap_of_transport MM S3 hT) hB

end S3.PII
