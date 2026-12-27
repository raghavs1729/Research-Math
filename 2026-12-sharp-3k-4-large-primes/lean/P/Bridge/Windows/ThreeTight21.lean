import P.Bridge.Windows.ThreeTight20

/-!
# Three tight cores, case B1: propagation (w5 Step 9)

`FullL P`, `FullU P`: every lower (upper) slice of `P` is invariant under all of `H`.
`fullU_of_big`, `fullL_of_big`: an end fibre of mass `> 1/2` makes the parts compared with its help full.
`bigU_of_full`, `bigL_of_full`: a full part has positive mass near its end, hence a full end fibre.
-/

open Set MeasureTheory Topology Filter
open scoped Pointwise ENNReal

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

variable {F : FailSeq} {hG : GoodLimit F} {χ : ContinuousAddMonoidHom Amb 𝕋}

attribute [local instance] compact_kerIn

/-- All lower slices are `H`-invariant. -/
def FullL (q : Amb) (P : Set Amb) : Prop :=
  ∀ g ∈ hG.L.G, theta χ g ∈ Ioo 0 (theta χ q - 1 / 2) →
    ∀ γ, γ ∈ CptGrp.stab (fibre (kerIn hG.L.G χ) g P)

/-- All upper slices are `H`-invariant. -/
def FullU (q : Amb) (P : Set Amb) : Prop :=
  ∀ g ∈ hG.L.G, theta χ g ∈ Ioo (theta χ q - 1 / 2) (1 / 2) →
    ∀ γ, γ ∈ CptGrp.stab (fibre (kerIn hG.L.G χ) g P)

/-- A full slice structure: a nonempty slice is everything. -/
lemma slice_univ {P : Set Amb} {g : Amb} (htop : ∀ γ, γ ∈ CptGrp.stab (fibre (kerIn hG.L.G χ) g P))
    (hne : 0 < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P)) :
    haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) g P) = 1 := by
  obtain ⟨f₀, hf₀⟩ := nonempty_of_measure_ne_zero hne.ne'
  rw [CptGrp.full_of_stab_top htop hf₀, haarH_univ]

namespace T3Data

variable {X Y Z KX KY KZ : Set Amb} {uX uY uZ q : Amb}
  (D : T3Data hG χ X Y Z KX KY KZ uX uY uZ q)
include D

/-- **A large fibre over `0` makes the compared upper parts full.** -/
lemma fullU_of_big (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P) (hL : IsClosed L)
    (hPG : P ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hbig : ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) 0 N)) :
    FullU (hG := hG) (χ := χ) q P := fun g hg hθ =>
  CptGrp.stab_top (haarH _) (haarH_univ _) (isClosed_fibre _ g hP)
    (D.stab_up_of ht hP hL hPG hPK hN0 hLn hT hmP hmL hg hθ) hbig

/-- **A large fibre over `u` makes the compared lower parts full.** -/
lemma fullL_of_big (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P) (hL : IsClosed L)
    (hPG : P ⊆ hG.L.G) (hPK : P ⊆ KP) {u : Amb} (hu : u ∈ N) (huG : u ∈ hG.L.G)
    (huθ : theta χ u = 1 / 2)
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hbig : ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) u N)) :
    FullL (hG := hG) (χ := χ) q P := fun g hg hθ =>
  CptGrp.stab_top (haarH _) (haarH_univ _) (isClosed_fibre _ g hP)
    (D.stab_low_of ht hP hL hPG hPK hu huG huθ hLn hT hmP hmL hg hθ) hbig

/-- **A full upper part has a full end fibre.** -/
lemma bigU_of_full (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P) (hL : IsClosed L)
    (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP) (hN0 : (0 : Amb) ∈ N)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L)
    (hmP : hm hG χ P (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    (hmL : hm hG χ L (Icc (theta χ q - 1 / 2) (1 / 2)) = (1 - theta χ q) / 2)
    {uP : Amb} (huP : uP ∈ hG.L.G) (huPθ : theta χ uP = 1 / 2)
    (hfull : FullU (hG := hG) (χ := χ) q P) :
    ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) uP P) := by
  have h1 := theta_lt_one χ q
  have hH := D.hyp_up_ext ht hP hL hPG hNG hPK hN0 hNreg hNb hLn hT hmP hmL
  set Dl := 1 / 2 - (theta χ q - 1 / 2) with hDl
  have hDl0 : 0 < Dl := by rw [hDl]; linarith
  have htot : 0 < hm hG χ P (Icc (theta χ q - 1 / 2 + 0) (theta χ q - 1 / 2 + Dl)) := by
    rw [add_zero, show theta χ q - 1 / 2 + Dl = 1 / 2 by rw [hDl]; ring, hmP]; linarith
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (show (1 / 2 : ℝ) < 1 by norm_num)
    |>.trans_le ?_
  rw [ENNReal.ofReal_one]
  refine fibre_ge_of_near D.surj hP huP fun δ hδ => ?_
  set e := min (δ / 2) Dl with he
  have he0 : 0 < e := lt_min (by linarith) hDl0
  have heD : e ≤ Dl := min_le_right _ _
  have heδ : e < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpos := hH.pos_end hDl0 htot he0 heD
  rw [show theta χ q - 1 / 2 + (Dl - e) = 1 / 2 - e by rw [hDl]; ring,
    show theta χ q - 1 / 2 + Dl = 1 / 2 by rw [hDl]; ring] at hpos
  rw [← hm_Ioo_eq_Icc hG D.surj P hP.measurableSet (by linarith)] at hpos
  unfold hm at hpos
  rw [inter_comm] at hpos
  obtain ⟨g, hg, hgθ, hgm⟩ := exists_big_slice D.surj hP.measurableSet (a := 1 / 2 - e) (b := 1 / 2)
    (by linarith) (by linarith) (by norm_num) le_rfl (c := 0) (by rw [zero_mul]; exact hpos)
  rw [ENNReal.ofReal_zero] at hgm
  have hs' : theta χ q - 1 / 2 < theta χ g := by
    have := hgθ.1; rw [hDl] at heD; linarith
  refine ⟨g, hg, ?_, (slice_univ (hfull g hg ⟨hs', hgθ.2⟩) hgm).ge⟩
  rw [huPθ, abs_lt]; constructor <;> linarith [hgθ.1, hgθ.2]

/-- **A full lower part has a full end fibre.** -/
lemma bigL_of_full (ht : 1 / 2 < theta χ q) {P N L KP : Set Amb} (hP : IsClosed P) (hL : IsClosed L)
    (hPG : P ⊆ hG.L.G) (hNG : N ⊆ hG.L.G) (hPK : P ⊆ KP)
    (hNreg : N ⊆ closure (gint hG.L.G N)) (hNb : ∀ x ∈ N, theta χ x ∈ Icc 0 (1 / 2))
    (hLn : (hG.L.μ : Measure Amb) (L \ gint hG.L.G L) = 0)
    (hT : ∀ a ∈ KP, ∀ b ∈ N, q - (a + b) ∉ gint hG.L.G L) {u : Amb} (hu : u ∈ N)
    (huθ : theta χ u = 1 / 2)
    (hmP : hm hG χ P (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hmL : hm hG χ L (Icc 0 (theta χ q - 1 / 2)) = (theta χ q - 1 / 2) / 2)
    (hfull : FullL (hG := hG) (χ := χ) q P) :
    ENNReal.ofReal (1 / 2) < haarH (kerIn hG.L.G χ) (fibre (kerIn hG.L.G χ) 0 P) := by
  have hH := D.hyp_low_ext ht hP hL hPG hNG hPK hNreg hNb hLn hT hu huθ hmP hmL
  set Dl := theta χ q - 1 / 2 with hDl
  have hDl0 : 0 < Dl := by rw [hDl]; linarith
  have htot : 0 < hm hG χ P (Icc (Dl - Dl) (Dl - 0)) := by
    rw [sub_self, sub_zero, hmP]; linarith
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (show (1 / 2 : ℝ) < 1 by norm_num)
    |>.trans_le ?_
  rw [ENNReal.ofReal_one]
  refine fibre_ge_of_near D.surj hP hG.L.G.zero_mem fun δ hδ => ?_
  set e := min (δ / 2) Dl with he
  have he0 : 0 < e := lt_min (by linarith) hDl0
  have heD : e ≤ Dl := min_le_right _ _
  have heδ : e < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpos := hH.pos_end hDl0 htot he0 heD
  rw [sub_self, show Dl - (Dl - e) = e by ring] at hpos
  rw [← hm_Ioo_eq_Icc hG D.surj P hP.measurableSet he0] at hpos
  unfold hm at hpos
  rw [inter_comm] at hpos
  obtain ⟨g, hg, hgθ, hgm⟩ := exists_big_slice D.surj hP.measurableSet (a := 0) (b := e) le_rfl he0
    (by rw [hDl] at heD; linarith [theta_lt_one χ q]) le_rfl (c := 0) (by rw [zero_mul]; exact hpos)
  rw [ENNReal.ofReal_zero] at hgm
  have hθ0 : theta χ (0 : Amb) = 0 := theta_eq_of_chi χ le_rfl one_pos (by rw [map_zero]; simp)
  have hs' : theta χ g < theta χ q - 1 / 2 := by
    have := hgθ.2; rw [hDl] at heD; linarith
  refine ⟨g, hg, ?_, (slice_univ (hfull g hg ⟨hgθ.1, hs'⟩) hgm).ge⟩
  rw [hθ0, sub_zero, abs_lt]; constructor <;> linarith [hgθ.1, hgθ.2]

end T3Data

end BridgePlan.Windows
