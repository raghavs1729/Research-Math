import P.S3.OutputsBound
import P.S3.OrbitCount

/-!
# S3/OutputsSpec — input (O) on the input family `x(T_n, p)`: `S3.Orb.OutputsHyp` PROVED

w2-a6.tex l.762–768: "For a fixed generic `p` the conditions are those of (O) for the inputs `x_i(·, p)`: these
vanish on `𝒮` by Lemma `w2-inputs`(a), and the conditions of (O) are rational in the inputs, so the rank bound
behind (O) persists under this specialization wherever the coefficients are defined".

* `gP T Q p`: the digit vector of the inputs `x_a(T, p)` (coefficient of `T^u` for the digit `u` of list `l`:
  `Σ_{a'} p_{a'} q^{j(a') u} / D'_l(q^u)`), indexed by residues (distinct within a list, `IK.zeta_injOn`).
* `Opt_eq`: `S3.Orb.Opt MM.T Rsp Q L p = OptG MM.T Rsp Q L (gP MM.T Q p)` (the evaluations of `xAt`, `rNum`,
  `rDen` at `p` are the grid data of `gP`: `v = Vz`, `t − b·v = u(Pz)`).
* `gP` lies in `Π W_l` (`IK.inputs_vanish`, Lemma `w2-inputs`(a)), so it is `gIn c` for some `c`, and
  `S3.Out.optG_bound` applies.
* `outputsHyp`: **`OutputsHyp MM S3 L` for every `L ≥ L₀`** (the bound holds at every `p`; the hypothesis
  `rDen ≠ 0` is not needed, since `Opt` is the cross-multiplied system).
-/

open Finset Module MvPolynomial Matrix Circle Circle.OGrid

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace S3.Out

variable {m₁ m₂ m₃ : ℕ}

section Family

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (p : Idx m₁ m₂ m₃ → ℂ)

local notation "cl" => (![true, true, false] : Fin 3 → Bool)

/-- coefficient of `T^u` in the inputs of list `l` -/
def coefP (l : Fin 3) (u : ℤ) : ℂ :=
  ∑ a' ∈ univ.filter (fun a' : Idx m₁ m₂ m₃ => listOf a' = l),
    p a' * zeta Q ^ ((jIndex a' : ℤ) * u) / T.Dprime Q cl l u

/-- the digit vector of the inputs `x(T, p)`, by residues -/
def gP : Fin 3 → ZMod Q → ℂ := fun l w =>
  ∑ u ∈ T.digitsOfList Q cl l, if ((u : ZMod Q) = w) then coefP T Q p l u else 0

theorem eval_xAt (s : ℕ) (a : Idx m₁ m₂ m₃) :
    eval p (T.xAt Q cl s a) =
      ∑ u ∈ T.digitsOfArc Q cl a, coefP T Q p (listOf a) u * (zeta Q ^ (s : ℤ)) ^ u := by
  simp only [Trio.xAt, map_sum, map_mul, eval_C, eval_X, Trio.gAt, coefP]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun a' _ => by ring

theorem eval_xDerAt (s : ℕ) (a : Idx m₁ m₂ m₃) :
    eval p (T.xDerAt Q cl s a) =
      ∑ u ∈ T.digitsOfArc Q cl a, coefP T Q p (listOf a) u * (u : ℂ) * (zeta Q ^ (s : ℤ)) ^ (u - 1) := by
  simp only [Trio.xDerAt, map_sum, map_mul, eval_C, eval_X, Trio.gDerAt, coefP]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun a' _ => by ring

theorem mem_digitsOfList {a : Idx m₁ m₂ m₃} {u : ℤ} (hu : u ∈ T.digitsOfArc Q cl a) :
    u ∈ T.digitsOfList Q cl (listOf a) := by
  unfold Trio.digitsOfList
  exact mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, rfl⟩, hu⟩

/-- residues of the digits of one list are distinct -/
theorem residue_inj {l : Fin 3} {u d : ℤ} (hu : u ∈ T.digitsOfList Q cl l) (hd : d ∈ T.digitsOfList Q cl l)
    (h : (u : ZMod Q) = (d : ZMod Q)) : u = d := by
  refine IK.zeta_injOn T Q cl l hu hd ?_
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub d u Q).1 h.symm
  have hk' : u = d + Q * k := by omega
  simp only
  rw [hk', zpow_add₀ zeta_ne_zero', _root_.zpow_mul, zpow_natCast, (zeta_prim Q).pow_eq_one, _root_.one_zpow, mul_one]

theorem gP_digit {a : Idx m₁ m₂ m₃} {d : ℤ} (hd : d ∈ T.digitsOfArc Q cl a) :
    gP T Q p (listOf a) (d : ZMod Q) = coefP T Q p (listOf a) d := by
  have hd' := mem_digitsOfList T Q hd
  rw [gP, Finset.sum_eq_single d]
  · simp
  · intro u hu hne
    rw [if_neg]
    exact fun h => hne (residue_inj T Q hu hd' h)
  · intro h; exact absurd hd' h

theorem vG_gP (s : ℕ) (a : Idx m₁ m₂ m₃) : vG T Q (gP T Q p) s a = eval p (T.xAt Q cl s a) := by
  rw [eval_xAt, vG, Vz]
  have : repsOf T Q a = T.digitsOfArc Q cl a := by rcases a with i | i | i <;> rfl
  rw [this]
  refine sum_congr rfl fun d hd => ?_
  rw [gP_digit T Q p hd, zpow_eq_ell]

theorem pG_gP (s : ℕ) (a : Idx m₁ m₂ m₃) : pG T Q (gP T Q p) s a =
    ∑ u ∈ T.digitsOfArc Q cl a, ((u : ℂ) / Q - (T.startOf a : ℂ)) * coefP T Q p (listOf a) u *
      (zeta Q ^ (s : ℤ)) ^ u := by
  rw [pG, Pz]
  have : repsOf T Q a = T.digitsOfArc Q cl a := by rcases a with i | i | i <;> rfl
  rw [this]
  refine sum_congr rfl fun d hd => ?_
  rw [gP_digit T Q p hd, zpow_eq_ell]

theorem eval_aeval_xAt (s : ℕ) (q : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    eval p (aeval (T.xAt Q cl s) q) = eval (vG T Q (gP T Q p) s) q := by
  have hv : vG T Q (gP T Q p) s = fun a => eval p (T.xAt Q cl s a) := funext (vG_gP T Q p s)
  rw [hv]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X q j hq => simp [hq]

theorem eval_rDen (Rsp : SeparatedResponse m₁ m₂ m₃) (s : ℕ) (l : Fin 3) :
    eval p (T.rDen Rsp Q cl s l) = rDG T Rsp Q (gP T Q p) s l :=
  eval_aeval_xAt T Q p s _

theorem eval_lsum_xAt (s : ℕ) (l : Fin 3) :
    eval p (lsum l (T.xAt Q cl s)) = listSum l (vG T Q (gP T Q p) s) := by
  simp only [lsum, map_sum, listSum, LinearMap.coe_mk, AddHom.coe_mk, vG_gP]

theorem listSum_pG (s : ℕ) (l : Fin 3) :
    listSum l (pG T Q (gP T Q p) s) =
      eval p (lsum l (T.xDerAt Q cl s)) * (1 / ((Q : ℂ) * (zeta Q ^ (s : ℤ)) ^ (Q - 1))) -
        eval p (lsum l (fun a => C ((T.startOf a : ℝ) : ℂ) * T.xAt Q cl s a)) := by
  have hz0 : zeta Q ^ (s : ℤ) ≠ 0 := zpow_ne_zero _ zeta_ne_zero'
  have hzQ : (zeta Q ^ (s : ℤ)) ^ Q = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast (zeta Q) Q,
      (zeta_prim Q).pow_eq_one, _root_.one_zpow]
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have hinv : (zeta Q ^ (s : ℤ)) ^ (Q - 1) = (zeta Q ^ (s : ℤ))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)), hzQ]
  have hzz : ∀ u : ℤ, (zeta Q ^ (s : ℤ)) ^ (u - 1) * (1 / ((Q : ℂ) * (zeta Q ^ (s : ℤ)) ^ (Q - 1))) =
      (zeta Q ^ (s : ℤ)) ^ u / Q := by
    intro u
    rw [hinv, zpow_sub₀ hz0, zpow_one]
    field_simp
  simp only [lsum, map_sum, map_mul, eval_C, listSum, LinearMap.coe_mk, AddHom.coe_mk, pG_gP, eval_xAt,
    eval_xDerAt, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
  rw [mul_assoc (coefP T Q p (listOf a) u * (u : ℂ)), hzz u]
  ring

theorem eval_rNum (Rsp : SeparatedResponse m₁ m₂ m₃) (s : ℕ) (l : Fin 3) :
    eval p (T.rNum Rsp Q cl s l) = rNG T Rsp Q (gP T Q p) s l := by
  simp only [Trio.rNum, map_sub, map_add, map_mul, eval_C, rNG]
  rw [eval_aeval_xAt, eval_aeval_xAt, listSum_pG]
  ring

theorem gP_supp (MM : MatchedMinimum m₁ m₂ m₃) (l : Fin 3) (w : ZMod Q) (hw : w ∉ digits MM Q l) :
    gP MM.T Q p l w = 0 := by
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [if_neg]
  rintro rfl
  apply hw
  unfold Trio.digitsOfList at hu
  obtain ⟨a, ha, hua⟩ := mem_biUnion.1 hu
  have hal := (mem_filter.1 ha).2
  subst hal
  rcases a with i | i | i
  · show _ ∈ listDigits Q MM.T.A true
    rw [listDigits_eq, OGrid.digitsOf, mem_biUnion]
    exact ⟨i, mem_univ _, mem_image.2 ⟨u, hua, rfl⟩⟩
  · show _ ∈ listDigits Q MM.T.B true
    rw [listDigits_eq, OGrid.digitsOf, mem_biUnion]
    exact ⟨i, mem_univ _, mem_image.2 ⟨u, hua, rfl⟩⟩
  · show _ ∈ listDigits Q MM.T.C false
    rw [listDigits_eq, OGrid.digitsOf, mem_biUnion]
    exact ⟨i, mem_univ _, mem_image.2 ⟨u, hua, rfl⟩⟩

theorem xG_gP (MM : MatchedMinimum m₁ m₂ m₃) (s : ℕ) (l : Fin 3) :
    xG Q (gP MM.T Q p) s l = eval p (lsum l (MM.T.xAt Q cl s)) := by
  rw [eval_lsum_xAt, vG, listSum_Vz Q MM _ (gP_supp Q p MM) l]
  rfl

end Family

/-! ### the family is `Opt` -/

theorem Opt_eq (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ)
    (p : Idx m₁ m₂ m₃ → ℂ) : S3.Orb.Opt MM.T Rsp Q L p = OptG MM.T Rsp Q L (gP MM.T Q p) := by
  ext Y
  show (_ ∧ _) ↔ (_ ∧ _)
  simp only [← xG_gP Q p MM, eval_rNum, eval_rDen]
  rfl

/-- the digit vector of `x(·, p)` lies in `Π W_l` (Lemma `w2-inputs`(a)) -/
theorem gP_mem (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ) (hQ : IK.QInt MM.T Q)
    (hL : 2 * m₃ + 1 ≤ L) (p : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3) :
    transformOf Q (gP MM.T Q p l) ∈ Wspace Q (digits MM Q l) (RG MM Q L) := by
  refine Submodule.mem_inf.2 ⟨transformOf_mem_Vspace Q _ (gP_supp Q p MM l), fun t ht => ?_⟩
  have h1 : transformOf Q (gP MM.T Q p l) t = xG Q (gP MM.T Q p) t.val l := by
    rw [xG, ZMod.natCast_zmod_val]
  rw [h1, xG_gP, IK.inputs_vanish MM.T Q hQ MM.balanced hL (mem_Icc.2 ⟨ht.1, ht.2⟩) l, map_zero]

/-- **input (O), `OutputsHyp`, PROVED** for every band `L ≥ L₀` (w1-rank.tex `prop:outputs`, rank clause;
w2-a6.tex l.762–768) -/
theorem outputsHyp (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) :
    ∃ L₀ : ℕ, 2 * m₃ + 1 ≤ L₀ ∧ ∀ L ≥ L₀, _root_.S3.Orb.OutputsHyp MM S3 L := by
  obtain ⟨L₁, h⟩ := optG_bound MM S3.Rsp S3.hR
  obtain ⟨D, hD, hDQ⟩ := _root_.S3.exists_denom MM
  refine ⟨max L₁ (2 * m₃ + 1), le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨q₀, C, hq₀, hb⟩ := h L (le_trans (le_max_left _ _) hL)
  refine ⟨C, q₀ * D, Nat.mul_pos hq₀ hD, fun Q _ hadm p _ => ?_⟩
  have hQ := hDQ Q (dvd_trans (dvd_mul_left _ _) hadm.2)
  obtain ⟨c, hc⟩ := exists_gIn MM Q L (gP MM.T Q p)
    (gP_mem MM Q L hQ (le_trans (le_max_right _ _) hL) p)
  rw [Opt_eq, ← hc]
  exact hb Q ⟨hadm.1, dvd_trans (dvd_mul_right _ _) hadm.2⟩ c

/-- the form consumed by `S3.Orb.sectionsInput_of` and `outputsInput_of` -/
theorem outputsHyp_exists (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) :
    ∃ L, 2 * m₃ + 1 ≤ L ∧ _root_.S3.Orb.OutputsHyp MM S3 L := by
  obtain ⟨L₀, hL₀, h⟩ := outputsHyp MM S3
  exact ⟨L₀, hL₀, h L₀ le_rfl⟩

end S3.Out
