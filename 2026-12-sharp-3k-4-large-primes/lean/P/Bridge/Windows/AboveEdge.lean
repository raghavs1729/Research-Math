import P.Bridge.Windows.AboveNR5

/-!
# Above four: edge bounds and (pe4) (w5 "Edge bounds")

`zU = max (0 ∪ supp U)`, `wV = max (0 ∪ supp V)`. Under `Kept`: `zU ≤ min(a,b) - wV` (noreversal in
the right orientation) and `zU + wV ≤ h` (`edge`). `J^ℓ_A(ρ) = PJA ρ`, `J^r_A(ρ) = PJA a - PJA (a-ρ)`,
and the same for `B` through the exchange. (pe4): `C(v) + 2J^ℓ_B(v) ≤ J^ℓ_A(z) + J^ℓ_B(z)` on `[0,z]`
(`pe4a`) and `C(y) ≥ Δ_B - J^r_A(w) - J^r_B(w)` on `[b-w, b]` (`pe4b`, by reflection), where
`C(x) = 2F_B(x) - x`.
-/

open Set

namespace BridgePlan.Above

/-- `max (0 ∪ supp U)`. -/
noncomputable def zU (C : Cfg) (D : ℝ) : ℝ := sSup (insert 0 {x | InSupp (PU C D) x})
/-- `max (0 ∪ supp V)`. -/
noncomputable def wV (C : Cfg) (D : ℝ) : ℝ := sSup (insert 0 {x | InSupp (PV C D) x})

lemma zU_refl (C : Cfg) (a b : ℝ) : zU (C.refl a b) (a + b) = wV C (a + b) := by
  unfold zU wV; rw [show PU (C.refl a b) (a + b) = PV C (a + b) from funext (PU_refl C a b)]
lemma wV_refl (C : Cfg) (a b : ℝ) : wV (C.refl a b) (a + b) = zU C (a + b) := by
  unfold zU wV; rw [show PV (C.refl a b) (a + b) = PU C (a + b) from funext (PV_refl C a b)]
lemma zU_swap (C : Cfg) (a b : ℝ) : zU C.swap (b + a) = zU C (a + b) := by
  unfold zU; rw [PU_swap]
lemma wV_swap (C : Cfg) (a b : ℝ) : wV C.swap (b + a) = wV C (a + b) := by
  unfold wV; rw [PV_swap]

/-- `PJA` of the reflected configuration is the terminal remainder. -/
lemma PJA_refl (C : Cfg) (a b x : ℝ) :
    PJA (C.refl a b) a b x = PJA C a b a - PJA C a b (a - x) := by
  unfold PJA
  rw [Cfg.refl_A, Cfg.refl_A, show PU (C.refl a b) (a + b) = PV C (a + b) from funext (PU_refl C a b),
    show PV (C.refl a b) (a + b) = PU C (a + b) from funext (PV_refl C a b)]
  have e1 : PV C (a + b) 0 = 0 := by unfold PV; rw [clamp_of_le le_rfl, sub_zero, sub_self]
  rw [sub_zero, sub_self, sub_sub_cancel, e1]; ring

lemma PJAB_refl (C : Cfg) (a b x : ℝ) :
    PJA (C.refl a b).swap b a x = PJA C.swap b a b - PJA C.swap b a (b - x) := by
  rw [PJA_swap, PJA_swap, PJA_swap, Cfg.refl_B, Cfg.refl_B,
    show PU (C.refl a b) (a + b) = PV C (a + b) from funext (PU_refl C a b),
    show PV (C.refl a b) (a + b) = PU C (a + b) from funext (PV_refl C a b)]
  have e1 : PV C (a + b) 0 = 0 := by unfold PV; rw [clamp_of_le le_rfl, sub_zero, sub_self]
  rw [sub_zero, sub_self, sub_sub_cancel, e1]; ring

namespace Kept

variable {C : Cfg} {a b : ℝ} (h : Kept C a b)
include h

lemma zU_props : 0 ≤ zU C (a + b) ∧ zU C (a + b) ≤ a + b - 2 ∧
    (∀ u, InSupp (PU C (a + b)) u → u ≤ zU C (a + b)) ∧
    (zU C (a + b) = 0 ∨ InSupp (PU C (a + b)) (zU C (a + b))) := by
  set T := insert (0 : ℝ) {x | InSupp (PU C (a + b)) x}
  have hT : IsCompact T := by
    apply IsCompact.insert
    apply (isCompact_Icc (a := 0) (b := a + b - 2)).of_isClosed_subset (isClosed_supp (PU_mono C _))
    intro x hx; exact ⟨(h.supp_PU hx).1, (h.supp_PU hx).2.1⟩
  have hne : T.Nonempty := ⟨0, mem_insert _ _⟩
  have hmem := hT.sSup_mem hne
  refine ⟨le_csSup hT.bddAbove (mem_insert _ _), ?_, fun u hu => le_csSup hT.bddAbove
    (mem_insert_of_mem _ hu), ?_⟩
  · rcases hmem with h0 | hs
    · unfold zU; rw [h0]; exact h.hh0
    · exact (h.supp_PU hs).2.1
  · rcases hmem with h0 | hs
    · left; exact h0
    · right; exact hs

lemma wV_props : 0 ≤ wV C (a + b) ∧ wV C (a + b) ≤ a + b - 2 ∧
    (∀ v, InSupp (PV C (a + b)) v → v ≤ wV C (a + b)) ∧
    (wV C (a + b) = 0 ∨ InSupp (PV C (a + b)) (wV C (a + b))) := by
  have := h.reflect.zU_props
  rwa [zU_refl, show PU (C.refl a b) (a + b) = PV C (a + b) from funext (PU_refl C a b)] at this

/-- No reversal in either orientation: `u ≤ min(a,b) - v`. -/
lemma noRev {u v : ℝ} (hu : InSupp (PU C (a + b)) u) (hv : InSupp (PV C (a + b)) v) :
    u ≤ min a b - v := by
  rcases le_total b a with hba | hab
  · rw [min_eq_right hba]; exact h.noreversal hba hu hv
  · rw [min_eq_left hab]
    exact h.swap.noreversal hab (by rw [PU_swap]; exact hu) (by rw [PV_swap]; exact hv)

/-- **Edge bounds.** -/
theorem edge : zU C (a + b) ≤ min a b - wV C (a + b) ∧ zU C (a + b) + wV C (a + b) ≤ a + b - 2 := by
  obtain ⟨z0, zh, zle, zs⟩ := h.zU_props
  obtain ⟨w0, wh, wle, ws⟩ := h.wV_props
  set z := zU C (a + b)
  set w := wV C (a + b)
  have hm1 : a + b - 2 ≤ min a b := le_min h.hha h.hhb
  have e1 : z ≤ min a b - w := by
    rcases zs with hz | hz
    · rw [hz]; linarith
    rcases ws with hw | hw
    · rw [hw]; linarith
    exact h.noRev hz hw
  refine ⟨e1, ?_⟩
  have ma := min_le_left a b; have mb := min_le_right a b
  have p1 : (C.A z - C.A 0) + (C.B z - C.B 0) ≤ z := by
    rcases zs with hz | hz
    · rw [hz]; simp
    · exact h.pe2U hz
  have p2 : 2 - w ≤ (C.A (a - w) - C.A 0) + (C.B (b - w) - C.B 0) := by
    rcases ws with hw | hw
    · rw [hw, sub_zero, sub_zero, sub_zero, h.massA, h.massB]; norm_num
    · exact h.pe2V hw
  have l1 := C.lipA z (a - w) (by linarith)
  have l2 := C.lipB z (b - w) (by linarith)
  linarith

/-- `PU` is flat beyond `z`, `PV` beyond `w`. -/
lemma PU_flat {x y : ℝ} (hx : zU C (a + b) ≤ x) (hxy : x ≤ y) : PU C (a + b) x = PU C (a + b) y := by
  apply eq_of_no_supp (PU_mono C _) (PU_cont C _) hxy
  intro t ht hs
  have := h.zU_props.2.2.1 t hs
  linarith [ht.1]

lemma PV_flat {x y : ℝ} (hx : wV C (a + b) ≤ x) (hxy : x ≤ y) : PV C (a + b) x = PV C (a + b) y := by
  apply eq_of_no_supp (PV_mono C _) (PV_cont C _) hxy
  intro t ht hs
  have := h.wV_props.2.2.1 t hs
  linarith [ht.1]

/-- **(pe4), initial part.** -/
theorem pe4a {v : ℝ} (hv0 : 0 ≤ v) (hvz : v ≤ zU C (a + b)) :
    2 * (C.B v - C.B 0) - v + 2 * PJA C.swap b a v ≤ PJA C a b (zU C (a + b)) + PJA C.swap b a (zU C (a + b)) := by
  obtain ⟨z0, zh, zle, zs⟩ := h.zU_props
  obtain ⟨w0, wh, wle, ws⟩ := h.wV_props
  obtain ⟨e1, e2⟩ := h.edge
  set z := zU C (a + b)
  set w := wV C (a + b)
  have ma := min_le_left a b; have mb := min_le_right a b
  have hmA := h.rem_A
  have hmB := h.swap.rem_A
  rcases zs with hz | hz
  · have hv : v = 0 := by linarith
    subst hv; rw [hz, PJA_zero h, PJA_zero h.swap]; simp
  -- the least point of `supp U` above `v`
  set Z := Icc v z ∩ {x | InSupp (PU C (a + b)) x}
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_supp (PU_mono C _))
  have hZne : Z.Nonempty := ⟨z, ⟨hvz, le_rfl⟩, hz⟩
  set u₀ := sInf Z
  have hu₀ : u₀ ∈ Z := hZc.sInf_mem hZne
  have cPU : PU C (a + b) v = PU C (a + b) u₀ := by
    apply eq_of_no_supp (PU_mono C _) (PU_cont C _) hu₀.1.1
    intro x hx hs
    have := csInf_le hZc.bddBelow (show x ∈ Z from ⟨⟨hx.1.le, by linarith [hx.2, hu₀.1.2]⟩, hs⟩)
    linarith [hx.2]
  have p := h.pe2U hu₀.2
  have fV1 : PV C (a + b) (b - v) = PV C (a + b) b := h.PV_flat (by linarith) (by linarith)
  have fV2 : PV C (a + b) (b - u₀) = PV C (a + b) b := h.PV_flat (by linarith [hu₀.1.2]) (by linarith [hu₀.1.1])
  have fV3 : PV C (a + b) (a - u₀) = PV C (a + b) a := h.PV_flat (by linarith [hu₀.1.2]) (by linarith [hu₀.1.1])
  have m1 := hmA ⟨by linarith [hu₀.1.1], by linarith [hu₀.1.2]⟩ ⟨z0, by linarith⟩ hu₀.1.2
  have m2 := hmB ⟨by linarith [hu₀.1.1], by linarith [hu₀.1.2]⟩ ⟨z0, by linarith⟩ hu₀.1.2
  rw [PJA_swap, PJA_swap] at m2 ⊢
  unfold PJA at m1 ⊢
  rw [fV1, cPU]
  rw [fV2] at m2
  rw [fV3] at m1
  linarith [hu₀.1.1]

/-- **(pe4), terminal part** (by reflection). -/
theorem pe4b {y : ℝ} (hy1 : b - wV C (a + b) ≤ y) (hyb : y ≤ b) :
    2 - b - (PJA C a b a - PJA C a b (a - wV C (a + b))) -
      (PJA C.swap b a b - PJA C.swap b a (b - wV C (a + b))) ≤ 2 * (C.B y - C.B 0) - y := by
  obtain ⟨w0, wh, wle, ws⟩ := h.wV_props
  have r := h.reflect.pe4a (v := b - y) (by linarith) (by rw [zU_refl]; linarith)
  rw [zU_refl, PJA_refl, PJAB_refl, PJAB_refl, Cfg.refl_B, Cfg.refl_B, sub_zero,
    show b - (b - y) = y by ring] at r
  have hB := h.massB
  have hJ := (h.rem_B_bounds (show 0 ≤ y by linarith [h.hhb]) hyb le_rfl).1
  linarith

end Kept

end BridgePlan.Above
