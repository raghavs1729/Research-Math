import P.Bridge.Finite2.Runs3.Enum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Canonical tables of a presentation

A table function `G : ℤ → ℤ → ℤ` with `G (j + b) l = G j l + 3 = G j (l + c)` (`PerTab`) is sampled as
`tab b c G`. Index shifts, reflection and transposition of sampled tables are sampled shifts of
`reflF G = 1 - G(-·, -·)` and `transF G` (`shiftTab_tab`, `shiftTab_reflTab_tab`, `transTab_tab`).
`lexLE`, `tabLE` are total orders (`tabLE_total`, `tabLE_trans`), so a finite nonempty list of tables has
a least element (`exists_min`).
-/

namespace BridgePlan.Finite2.SysB

/-! ### The orders -/

theorem lexLE_refl : ∀ r : List ℤ, lexLE r r = true
  | [] => rfl
  | a :: r => by simp [lexLE, lexLE_refl r]

theorem lexLE_total : ∀ r s : List ℤ, lexLE r s = true ∨ lexLE s r = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: r, b :: s => by
    simp only [lexLE, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · rcases lexLE_total r s with h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inr (Or.inl h)

theorem lexLE_antisymm : ∀ r s : List ℤ, lexLE r s = true → lexLE s r = true → r = s
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [lexLE] at h
  | _ :: _, [], h, _ => by simp [lexLE] at h
  | a :: r, b :: s, h1, h2 => by
    simp only [lexLE, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rcases h2 with h2 | ⟨rfl, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd h1 (lt_irrefl _)
    · rcases h2 with h2 | ⟨-, h2⟩
      · exact absurd h2 (lt_irrefl _)
      · rw [lexLE_antisymm r s h1 h2]

theorem lexLE_trans : ∀ r s t : List ℤ, lexLE r s = true → lexLE s t = true → lexLE r t = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lexLE] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLE] at h
  | a :: r, b :: s, c :: t, h1, h2 => by
    simp only [lexLE, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, lexLE_trans r s t h1 h2⟩

/-- Rows compare strictly or are equal. -/
theorem row_cases (r s : List ℤ) :
    (lexLE r s = true ∧ lexLE s r = false) ∨ r = s ∨ (lexLE s r = true ∧ lexLE r s = false) := by
  rcases lexLE_total r s with h | h
  · by_cases h' : lexLE s r = true
    · exact Or.inr (Or.inl (lexLE_antisymm r s h h'))
    · exact Or.inl ⟨h, by simpa using h'⟩
  · by_cases h' : lexLE r s = true
    · exact Or.inr (Or.inl (lexLE_antisymm r s h' h))
    · exact Or.inr (Or.inr ⟨h, by simpa using h'⟩)

theorem tabLE_refl : ∀ F : Table, tabLE F F = true
  | [] => rfl
  | r :: F => by simp [tabLE, tabLE_refl F]

theorem tabLE_total : ∀ F G : Table, tabLE F G = true ∨ tabLE G F = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | r :: F, s :: G => by
    simp only [tabLE, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    rcases row_cases r s with ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · rcases tabLE_total F G with h | h
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

theorem tabLE_trans : ∀ F G H : Table, tabLE F G = true → tabLE G H = true → tabLE F H = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [tabLE] at h
  | _ :: _, _ :: _, [], _, h => by simp [tabLE] at h
  | r :: F, s :: G, t :: H, h1, h2 => by
    simp only [tabLE, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1 h2 ⊢
    rcases h1 with ⟨h1, h1'⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨rfl, h2⟩
    · left; refine ⟨lexLE_trans _ _ _ h1 h2, ?_⟩
      by_contra hc; simp only [Bool.not_eq_false] at hc
      have := lexLE_trans _ _ _ hc h1
      rw [h2'] at this; exact absurd this (by simp)
    · exact Or.inl ⟨h1, h1'⟩
    · exact Or.inl ⟨h2, h2'⟩
    · exact Or.inr ⟨rfl, tabLE_trans F G H h1 h2⟩

/-- A least element of a nonempty list of tables. -/
theorem exists_min : ∀ L : List Table, L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, tabLE m x = true
  | [], h => absurd rfl h
  | [F], _ => ⟨F, List.mem_singleton_self F, fun x hx => by
      rw [List.mem_singleton.1 hx]; exact tabLE_refl F⟩
  | F :: G :: L, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min (G :: L) (List.cons_ne_nil _ _)
    rcases tabLE_total F m with h | h
    · refine ⟨F, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact tabLE_refl _
      · exact tabLE_trans _ _ _ h (hmin x hx)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact hmin x hx

/-! ### Table functions and their samples -/

/-- Periodicity of a table function. -/
structure PerTab (b c : ℕ) (G : ℤ → ℤ → ℤ) : Prop where
  pl : ∀ j l, G (j + b) l = G j l + 3
  pr : ∀ j l, G j (l + c) = G j l + 3

/-- The sample of a table function. -/
def tab (b c : ℕ) (G : ℤ → ℤ → ℤ) : Table :=
  (List.range b).map fun j : ℕ => (List.range c).map fun l : ℕ => G (j : ℤ) (l : ℤ)

variable {b c : ℕ} {G : ℤ → ℤ → ℤ}

theorem PerTab.mul_l (hG : PerTab b c G) (j l q : ℤ) : G (j + b * q) l = G j l + 3 * q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [show j + b * (q + 1) = j + b * q + b by ring, hG.pl, ih]; ring
  | pred q ih =>
    have := hG.pl (j + b * (-q - 1)) l
    rw [show j + b * (-q - 1) + b = j + b * -q by ring, ih] at this; linarith

theorem PerTab.mul_r (hG : PerTab b c G) (j l q : ℤ) : G j (l + c * q) = G j l + 3 * q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [show l + c * (q + 1) = l + c * q + c by ring, hG.pr, ih]; ring
  | pred q ih =>
    have := hG.pr j (l + c * (-q - 1))
    rw [show l + c * (-q - 1) + c = l + c * -q by ring, ih] at this; linarith

theorem getD_tab {i l : ℕ} (hi : i < b) (hl : l < c) :
    ((tab b c G).getD i []).getD l 0 = G i l := by
  unfold tab
  simp [List.getD_eq_getElem?_getD, List.getElem?_range, hi, hl]

theorem decomp_mod {k : ℕ} (hk : 0 < k) (j : ℤ) :
    (j % k).toNat < k ∧ j = ((j % k).toNat : ℤ) + k * (j / k) := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have h0 := Int.emod_nonneg j hk'.ne'
  have h1 := Int.emod_lt_of_pos j hk'
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_of_nonneg h0]; have := Int.emod_add_ediv_mul j k; linarith

/-- The periodic extension of a sample is the function. -/
theorem tget_tab (hb : 0 < b) (hc : 0 < c) (hG : PerTab b c G) (j l : ℤ) :
    tget b c (tab b c G) j l = G j l := by
  obtain ⟨hj, ej⟩ := decomp_mod hb j
  obtain ⟨hl, el⟩ := decomp_mod hc l
  unfold tget
  rw [getD_tab hj hl]
  conv_rhs => rw [ej, el, hG.mul_l, hG.mul_r]
  ring

/-! ### Transformations -/

/-- Index shift with normalization. -/
def shiftF (G : ℤ → ℤ → ℤ) (s t : ℤ) : ℤ → ℤ → ℤ := fun j l => G (j + s) (l + t) - G s t
/-- Reflection. -/
def reflF (G : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ := fun j l => 1 - G (-j) (-l)
/-- Transposition. -/
def transF (G : ℤ → ℤ → ℤ) : ℤ → ℤ → ℤ := fun j l => G l j

theorem PerTab.shiftF (hG : PerTab b c G) (s t : ℤ) : PerTab b c (shiftF G s t) :=
  ⟨fun j l => by unfold SysB.shiftF; rw [show j + b + s = j + s + b by ring, hG.pl]; ring,
   fun j l => by unfold SysB.shiftF; rw [show l + c + t = l + t + c by ring, hG.pr]; ring⟩

theorem PerTab.reflF (hG : PerTab b c G) : PerTab b c (reflF G) :=
  ⟨fun j l => by
    unfold SysB.reflF
    have := hG.pl (-(j + b)) (-l); rw [show -(j + b) + b = -j by ring] at this; linarith,
   fun j l => by
    unfold SysB.reflF
    have := hG.pr (-j) (-(l + c)); rw [show -(l + c) + c = -l by ring] at this; linarith⟩

theorem PerTab.transF (hG : PerTab b c G) : PerTab c b (transF G) :=
  ⟨fun j l => hG.pr l j, fun j l => hG.pl l j⟩

theorem shiftF_shiftF (G : ℤ → ℤ → ℤ) (s t s' t' : ℤ) :
    shiftF (shiftF G s t) s' t' = shiftF G (s + s') (t + t') := by
  funext j l; unfold shiftF; simp only [add_assoc, add_comm s', add_comm t']; ring

theorem shiftF_const (G : ℤ → ℤ → ℤ) (κ s t : ℤ) :
    shiftF (fun j l => κ + G j l) s t = shiftF G s t := by
  funext j l; unfold shiftF; ring

theorem reflF_shiftF (G : ℤ → ℤ → ℤ) (s t : ℤ) :
    reflF (shiftF G s t) = fun j l => 1 + shiftF (reflF G) (-s) (-t) j l := by
  funext j l; unfold reflF shiftF; simp only [neg_neg]; ring_nf

theorem transF_shiftF (G : ℤ → ℤ → ℤ) (s t : ℤ) : transF (shiftF G s t) = shiftF (transF G) t s := by
  funext j l; rfl

theorem reflF_reflF (G : ℤ → ℤ → ℤ) : reflF (reflF G) = G := by
  funext j l; unfold reflF; simp

theorem transF_transF (G : ℤ → ℤ → ℤ) : transF (transF G) = G := rfl

theorem reflF_transF (G : ℤ → ℤ → ℤ) : reflF (transF G) = transF (reflF G) := rfl

theorem shiftF_periodic (hG : PerTab b c G) (s t q q' : ℤ) :
    shiftF G (s + b * q) (t + c * q') = shiftF G s t := by
  funext j l; unfold shiftF
  rw [show j + (s + b * q) = j + s + b * q by ring, show l + (t + c * q') = l + t + c * q' by ring,
    hG.mul_l, hG.mul_r, hG.mul_l, hG.mul_r]; ring

/-! ### Sampled transformations -/

theorem shiftTab_tab (hb : 0 < b) (hc : 0 < c) (hG : PerTab b c G) (s t : ℕ) :
    shiftTab b c (tab b c G) s t = tab b c (shiftF G s t) := by
  unfold shiftTab
  simp only [gget, tget_tab hb hc hG]
  rfl

theorem reflTab_tab (G : ℤ → ℤ → ℤ) :
    reflTab (tab b c G) = tab b c (fun j l => -G (b - 1 - j) (c - 1 - l)) := by
  unfold reflTab tab
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.length_map, List.length_reverse, List.length_range] at h1 h2
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
      List.length_range]
    apply List.ext_getElem
    · simp
    · intro l h3 h4
      simp only [List.length_map, List.length_reverse, List.length_range] at h3 h4
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
        List.length_range]
      congr 2 <;> omega

theorem shiftTab_reflTab_tab (hb : 0 < b) (hc : 0 < c) (hG : PerTab b c G) (s t : ℕ) :
    shiftTab b c (reflTab (tab b c G)) s t = tab b c (shiftF (reflF G) (s + 1) (t + 1)) := by
  rw [reflTab_tab]
  have hR : PerTab b c (fun j l => -G (b - 1 - j) (c - 1 - l)) :=
    ⟨fun j l => by
      have := hG.pl (b - 1 - (j + b)) (c - 1 - l)
      rw [show b - 1 - (j + b) + b = b - 1 - j by ring] at this; linarith,
     fun j l => by
      have := hG.pr (b - 1 - j) (c - 1 - (l + c))
      rw [show c - 1 - (l + c) + c = c - 1 - l by ring] at this; linarith⟩
  rw [shiftTab_tab hb hc hR]
  congr 1
  funext j l
  unfold shiftF reflF
  have e1 : ∀ x y : ℤ, G (b - 1 - x) (c - 1 - y) = G (-(x + 1)) (-(y + 1)) + 6 := by
    intro x y
    have := hG.mul_l (-(x + 1)) (c - 1 - y) 1
    have h2 := hG.mul_r (-(x + 1)) (-(y + 1)) 1
    rw [show -(x + 1) + b * 1 = b - 1 - x by ring] at this
    rw [show -(y + 1) + c * 1 = c - 1 - y by ring] at h2
    linarith
  beta_reduce
  rw [e1, e1]
  ring_nf

theorem transTab_tab (G : ℤ → ℤ → ℤ) : transTab b c (tab b c G) = tab c b (transF G) := by
  unfold transTab tab
  refine List.map_congr_left fun l hl => List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hl hj
  have := getD_tab (G := G) (b := b) (c := c) hj hl
  unfold tab at this
  rw [this]; rfl

end BridgePlan.Finite2.SysB
