import P.Bridge.Windows.AboveRem

/-!
# Above four: Lemma noreversal, part 1 (minimal reversed pair and its first consequences)

`b ≤ a`, `Q = b - supp V`. A *reversed pair* is `q ∈ Q`, `u ∈ supp U` with `q < u`.
* `min_pair`: if a reversed pair exists, there is one with no point of `supp U` and none of `Q` in
  `(q,u)` (w5: "the infimum of `u - q` is attained and positive"; contacts of the first kind are
  isolated from reversed pairs, then compactness).
* `gap_core`, `gap_facts`: for such a pair, `a = b`, `E = 0`, `u - q = Δ = 2 - a`,
  `F_A = F_B` on `[0,a]`, `f_A = f_B = 0` on `(q,u)`, equality in (pe2) at `u` and at `v = b - q`.
* `PU_refl`, `PV_refl`: under the reflection `S ↦ D - S` the primitives of `U` and `V` exchange.
-/

open Set

namespace BridgePlan.Above

lemma PU_refl (C : Cfg) (a b x : ℝ) : PU (C.refl a b) (a + b) x = PV C (a + b) x := by
  unfold PU PV Sbar
  rw [Cfg.refl_S, Cfg.refl_S]; ring_nf

lemma PV_refl (C : Cfg) (a b x : ℝ) : PV (C.refl a b) (a + b) x = PU C (a + b) x := by
  unfold PU PV Sbar
  simp only [Cfg.refl_S]; ring_nf

lemma PU_swap (C : Cfg) (a b : ℝ) : PU C.swap (b + a) = PU C (a + b) := by rw [add_comm]; rfl
lemma PV_swap (C : Cfg) (a b : ℝ) : PV C.swap (b + a) = PV C (a + b) := by rw [add_comm]; rfl

namespace Kept

variable {C : Cfg} {a b : ℝ} (h : Kept C a b)
include h

lemma sigma_le : C.S (a + b) - C.S 0 ≤ 3 := by
  have h1 := C.monoS (show a + b ≤ C.L by linarith [h.ha2, h.hb2, h.L4])
  have h2 := C.perS 0
  rw [zero_add] at h2
  linarith

/-- **The minimal reversed pair.** -/
theorem min_pair (hba : b ≤ a)
    (hex : ∃ u v, InSupp (PU C (a + b)) u ∧ InSupp (PV C (a + b)) v ∧ b - v < u) :
    ∃ q u, InSupp (PU C (a + b)) u ∧ InSupp (PV C (a + b)) (b - q) ∧ q < u ∧
      (∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x) ∧
      (∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) := by
  set SU := {x | InSupp (PU C (a + b)) x}
  set SQ := {x | InSupp (PV C (a + b)) (b - x)}
  have hSU : IsClosed SU := isClosed_supp (PU_mono C _)
  have hSQ : IsClosed SQ := (isClosed_supp (PV_mono C _)).preimage (continuous_const.sub continuous_id)
  set T1 := {u | InSupp (PU C (a + b)) u ∧ InSupp (PV C (a + b)) (b - u)}
  set k := a - b
  set W : Set (ℝ × ℝ) := ⋃ c ∈ T1, Ioo (c - k / 2) (c + k / 2) ×ˢ Ioo (c - k / 2) (c + k / 2)
  have hW : IsOpen W := isOpen_biUnion fun c _ => isOpen_Ioo.prod isOpen_Ioo
  set K := {p : ℝ × ℝ | p.1 ∈ SQ ∧ p.2 ∈ SU ∧ p.1 ≤ p.2} ∩ Wᶜ
  have hbdd : ∀ p ∈ K, p ∈ Icc (b - (a + b - 2)) b ×ˢ Icc 0 (a + b - 2) := by
    rintro ⟨q, u⟩ ⟨⟨hq, hu, -⟩, -⟩
    simp only [SQ, SU, mem_setOf_eq] at hq hu
    obtain ⟨h1, h2, -⟩ := h.supp_PV hq
    obtain ⟨h3, h4, -⟩ := h.supp_PU hu
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, h3, h4⟩
  have hKc : IsCompact K := by
    apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ hbdd
    apply IsClosed.inter _ hW.isClosed_compl
    exact (hSQ.preimage continuous_fst).inter ((hSU.preimage continuous_snd).inter
      (isClosed_le continuous_fst continuous_snd))
  -- reversed pairs avoid the neighbourhoods of contacts
  have avoid : ∀ q u, q ∈ SQ → u ∈ SU → q < u → (q, u) ∉ W := by
    intro q u hq hu hqu hW'
    simp only [W, mem_iUnion, mem_prod, mem_Ioo] at hW'
    obtain ⟨c, hc, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hW'
    obtain ⟨ha2, -, -, hU, hQ⟩ := h.contact1 hba hc.1 hc.2
    have hk : 0 < k := by
      have := h.hmin; rw [ha2, min_eq_right h.hb2] at this; simp only [k]; linarith
    have hu' : u ≤ c := by
      by_contra hlt; push Not at hlt
      exact hU u hlt (by linarith) hu
    have hq' : c ≤ q := by
      by_contra hlt; push Not at hlt
      exact hQ q (by linarith) hlt hq
    linarith
  -- pairs in `K` are reversed
  have strictK : ∀ p ∈ K, p.1 < p.2 := by
    rintro ⟨q, u⟩ ⟨⟨hq, hu, hle⟩, hWc⟩
    simp only at hq hu hle ⊢
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso; apply hWc
      simp only [W, mem_iUnion, mem_prod, mem_Ioo]
      have hk : 0 < k := by
        have hc : u ∈ T1 := ⟨hu, by rw [← heq]; exact hq⟩
        have ha2 := (h.contact1 hba hc.1 hc.2).1
        have := h.hmin; rw [ha2, min_eq_right h.hb2] at this; simp only [k]; linarith
      exact ⟨u, ⟨hu, by rw [← heq]; exact hq⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨u₀, v₀, hu₀, hv₀, hlt₀⟩ := hex
  have hmem : (b - v₀, u₀) ∈ K := ⟨⟨by show InSupp _ (b - (b - v₀)); rwa [sub_sub_cancel],
    hu₀, hlt₀.le⟩, avoid _ _ (by show InSupp _ (b - (b - v₀)); rwa [sub_sub_cancel]) hu₀ hlt₀⟩
  obtain ⟨⟨q, u⟩, hpK, hmin⟩ := hKc.exists_isMinOn ⟨_, hmem⟩
    (continuous_snd.sub continuous_fst).continuousOn
  have hqu := strictK _ hpK
  obtain ⟨⟨hq, hu, -⟩, -⟩ := hpK
  simp only at hqu hq hu
  refine ⟨q, u, hu, hq, hqu, fun x hx hs => ?_, fun x hx hs => ?_⟩
  · have hm : (q, x) ∈ K := ⟨⟨hq, hs, hx.1.le⟩, avoid q x hq hs hx.1⟩
    have : u - q ≤ x - q := by simpa [mem_setOf_eq, Pi.sub_apply] using hmin hm
    linarith [hx.2]
  · have hm : (x, u) ∈ K := ⟨⟨hs, hu, hx.2.le⟩, avoid x u hs hu hx.2⟩
    have : u - q ≤ u - x := by simpa [mem_setOf_eq, Pi.sub_apply] using hmin hm
    linarith [hx.1]

/-- First consequences of a gap pair (one orientation). -/
theorem gap_core (hba : b ≤ a) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    a = b ∧ C.A u = C.A q ∧ C.S (a + b) - C.S 0 = 3 ∧ C.B u - C.B q = u - q - (2 - a) := by
  obtain ⟨hu0, huh, -⟩ := h.supp_PU hu
  obtain ⟨hv0, hvh, -⟩ := h.supp_PV hq
  have hq0 : 0 ≤ q := by linarith [h.ha2]
  have hub : u ≤ b := by linarith [h.hhb]
  have cU : PU C (a + b) q = PU C (a + b) u :=
    eq_of_no_supp (PU_mono C _) (PU_cont C _) hqu.le gU
  have cV : PV C (a + b) (b - u) = PV C (a + b) (b - q) := by
    apply eq_of_no_supp (PV_mono C _) (PV_cont C _) (by linarith)
    intro x hx hs
    exact gQ (b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by rwa [sub_sub_cancel])
  have rB := (h.rem_B_bounds hq0 hqu.le hub).2
  rw [PJA_swap, PJA_swap] at rB
  have p1 := h.pe2U hu
  have p2 := h.pe2V hq
  rw [show a - (b - q) = q + (a - b) by ring, show b - (b - q) = q by ring] at p2
  have hσ3 := h.sigma_le
  have hk : a - b ≤ 0 := by
    by_contra hk; push Not at hk
    rcases le_total (q + (a - b)) u with h1 | h1
    · have := C.monoA h1; linarith
    · have := C.lipA u (q + (a - b)) h1; linarith
  have hab : a = b := by linarith
  rw [← hab, sub_self, add_zero] at p2
  have m := C.monoA hqu.le
  refine ⟨hab, by linarith, by linarith, ?_⟩
  linarith

/-- Monotone function with total increment equal to an inner increment is flat outside. -/
lemma flat_out {Ψ : ℝ → ℝ} {a x y : ℝ} (hm : MonotoneOn Ψ (Icc 0 a)) (h0 : 0 ≤ x) (hxy : x ≤ y)
    (hya : y ≤ a) (heq : Ψ y - Ψ x = Ψ a - Ψ 0) : Ψ x = Ψ 0 ∧ Ψ a = Ψ y := by
  have m1 := hm ⟨le_rfl, h0.trans (hxy.trans hya)⟩ ⟨h0, hxy.trans hya⟩ h0
  have m2 := hm ⟨h0.trans hxy, hya⟩ ⟨h0.trans (hxy.trans hya), le_rfl⟩ hya
  constructor <;> linarith

/-- **Consequences of a gap pair.** -/
theorem gap_facts (hba : b ≤ a) {q u : ℝ} (hu : InSupp (PU C (a + b)) u)
    (hq : InSupp (PV C (a + b)) (b - q)) (hqu : q < u)
    (gU : ∀ x ∈ Ioo q u, ¬ InSupp (PU C (a + b)) x)
    (gQ : ∀ x ∈ Ioo q u, ¬ InSupp (PV C (a + b)) (b - x)) :
    a = b ∧ C.S (a + b) - C.S 0 = 3 ∧ u - q = 2 - a ∧ C.A u = C.A q ∧ C.B u = C.B q ∧
      (∀ t, 0 ≤ t → t ≤ a → C.A t - C.A 0 = C.B t - C.B 0) ∧
      (C.A u - C.A 0) + (C.B u - C.B 0) = u ∧ (C.A q - C.A 0) + (C.B q - C.B 0) = 2 - a + q := by
  obtain ⟨hab, hAuq, hσ, hBuq⟩ := h.gap_core hba hu hq hqu gU gQ
  subst hab
  obtain ⟨-, hBuq', -, hAuq'⟩ := h.swap.gap_core le_rfl (q := q) (u := u)
    (by rw [PU_swap]; exact hu) (by rw [PV_swap]; exact hq) hqu
    (by rw [PU_swap]; exact gU) (by rw [PV_swap]; exact gQ)
  simp only [Cfg.swap] at hBuq' hAuq'
  have hd : u - q = 2 - a := by linarith
  obtain ⟨hu0, huh, -⟩ := h.supp_PU hu
  obtain ⟨hv0, hvh, -⟩ := h.supp_PV hq
  have hq0 : 0 ≤ q := by linarith [h.ha2]
  have hua : u ≤ a := by linarith [h.hha]
  have p1 := h.pe2U hu
  have p2 := h.pe2V hq
  rw [show a - (a - q) = q by ring] at p2
  have e1 : (C.A u - C.A 0) + (C.B u - C.B 0) = u := by linarith
  have e2 : (C.A q - C.A 0) + (C.B q - C.B 0) = 2 - a + q := by linarith
  -- the remainders vanish off `(q,u)`
  have cU : PU C (a + a) q = PU C (a + a) u :=
    eq_of_no_supp (PU_mono C _) (PU_cont C _) hqu.le gU
  have cV : PV C (a + a) (a - u) = PV C (a + a) (a - q) := by
    apply eq_of_no_supp (PV_mono C _) (PV_cont C _) (by linarith)
    intro x hx hs
    exact gQ (a - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by rwa [sub_sub_cancel])
  have totA : PJA C a a u - PJA C a a q = PJA C a a a - PJA C a a 0 := by
    rw [h.PJA_end, h.PJA_zero]; unfold PJA; rw [cU, cV, hAuq]; linarith
  obtain ⟨fA1, fA2⟩ := h.flat_out h.rem_A hq0 hqu.le hua totA
  have totB : PJA C.swap a a u - PJA C.swap a a q = PJA C.swap a a a - PJA C.swap a a 0 := by
    rw [h.swap.PJA_end, h.swap.PJA_zero]
    rw [PJA_swap, PJA_swap, cU, cV, hBuq']
    simp only [Cfg.swap]; linarith
  obtain ⟨fB1, fB2⟩ := h.flat_out h.swap.rem_A hq0 hqu.le hua totB
  have hmA := h.rem_A
  have hmB := h.swap.rem_A
  -- `F_A = F_B` on `[0,a]`
  have eqAB : ∀ t, 0 ≤ t → t ≤ a → C.A t - C.A 0 = C.B t - C.B 0 := by
    intro t ht0 hta
    have z1 := PJA_zero h; have z2 := PJA_zero h.swap
    rcases le_total t q with htq | htq
    · -- `PJA` and `PJB` vanish on `[0, t]`
      have a1 := hmA ⟨le_rfl, by linarith⟩ ⟨ht0, hta⟩ ht0
      have a2 := hmA ⟨ht0, hta⟩ ⟨hq0, by linarith⟩ htq
      have b1 := hmB ⟨le_rfl, by linarith⟩ ⟨ht0, hta⟩ ht0
      have b2 := hmB ⟨ht0, hta⟩ ⟨hq0, by linarith⟩ htq
      have hA0 : PJA C a a t = 0 := by linarith
      have hB0 : PJA C.swap a a t = 0 := by linarith
      rw [PJA_swap] at hB0
      unfold PJA at hA0
      try simp only [Cfg.swap] at hB0
      unfold PU at hA0 hB0
      linarith
    rcases le_total t u with htu | htu
    · have m1 := C.monoA htq; have m2 := C.monoA htu
      have m3 := C.monoB htq; have m4 := C.monoB htu
      have hAt : C.A t = C.A q := by linarith
      have hBt : C.B t = C.B q := by linarith
      rw [hAt, hBt]
      -- at `q`
      have a1 := hmA ⟨le_rfl, by linarith⟩ ⟨hq0, by linarith⟩ hq0
      have b1 := hmB ⟨le_rfl, by linarith⟩ ⟨hq0, by linarith⟩ hq0
      have hA0 : PJA C a a q = 0 := by linarith
      have hB0 : PJA C.swap a a q = 0 := by linarith
      rw [PJA_swap] at hB0
      unfold PJA at hA0
      try simp only [Cfg.swap] at hB0
      linarith
    · have a1 := hmA ⟨by linarith, hua⟩ ⟨ht0, hta⟩ htu
      have a2 := hmA ⟨ht0, hta⟩ ⟨by linarith, le_rfl⟩ hta
      have b1 := hmB ⟨by linarith, hua⟩ ⟨ht0, hta⟩ htu
      have b2 := hmB ⟨ht0, hta⟩ ⟨by linarith, le_rfl⟩ hta
      have hAe : PJA C a a t = PJA C a a u := by linarith
      have hBe : PJA C.swap a a t = PJA C.swap a a u := by linarith
      have a3 := hmA ⟨le_rfl, by linarith⟩ ⟨hq0, by linarith⟩ hq0
      have b3 := hmB ⟨le_rfl, by linarith⟩ ⟨hq0, by linarith⟩ hq0
      have hA0 : PJA C a a q = 0 := by linarith
      have hB0 : PJA C.swap a a q = 0 := by linarith
      rw [PJA_swap] at hB0
      unfold PJA at hA0
      rw [PJA_swap, PJA_swap] at hBe
      unfold PJA at hAe
      try simp only [Cfg.swap] at hBe
      linarith
  exact ⟨rfl, hσ, hd, hAuq, hBuq', eqAB, e1, e2⟩

end Kept

end BridgePlan.Above
