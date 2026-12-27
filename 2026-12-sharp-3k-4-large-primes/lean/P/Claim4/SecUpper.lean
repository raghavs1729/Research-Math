import P.Claim4.SecRoots

/-!
# The sections inject into the multipliers (paper Prop. bg "Upper bound"; secondsections.md l.214–228)

For a section `Y` and an auxiliary index `e`, put `ŷ_b(n) = Y_{(b,e)}(ζ^n) ζ^{n Qb_b}` and `y^{(l)}_e(n) = ∑_{b ∈ l} ŷ_b(n)`.
* `y^{(l)}_e ∈ V_l` once the open-list boundary coefficients vanish (`secSpace0`; `yl_mem_Vspace`);
* by the kernel equation, `x_l y^{(l')}_e = x_{l'} y^{(l)}_e` at every frequency (`yl_prop`);
* so `f_e = y^{(0)}_e / x_0` on `Ω` (zero on the run) is a multiplier (`fe_mem`), and `Y ↦ (f_e)_e` is injective on
  `secSpace0` (`secMult_injective`), using grid fact (a) (injectivity of restriction to `Ω` on `V_l`, a hypothesis
  here: `Circle.Vspace_inj_on_Omega` in the outline, proved);
* the open-list conditions cost at most `2 ν m₃` dimensions (`finrank_secSpace_le`).

Main result `secDim_le`: `secDim ≤ 2ν dim P + 4ν m₃`, the hypothesis `hinj` of `upper_of_multipliers` with
`N = ν = 2^{n₀}`, `D = 4ν m₃`.
-/

open Finset Polynomial Matrix Module

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃) {Q : ℕ} [NeZero Q]

/-- `ŷ_b(n)` -/
def yHat {n₀ : ℕ} (Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]) (e : Aux n₀) (n : ZMod Q) (b : Idx m₁ m₂ m₃) : ℂ :=
  (Y (b, e)).eval (omg Q n) * omg Q n ^ T.shiftOf Q b

/-- `y^{(l)}_e` -/
def yl {n₀ : ℕ} (Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]) (e : Aux n₀) (l : Fin 3) : ZMod Q → ℂ :=
  fun n => listSum l (T.yHat Y e n)

theorem yl_add {n₀ : ℕ} (Y Y' : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]) (e : Aux n₀) (l : Fin 3) :
    T.yl (Q := Q) (Y + Y') e l = T.yl Y e l + T.yl Y' e l := by
  funext n
  simp only [yl, Pi.add_apply]
  rw [← map_add]; congr 1
  funext b; simp only [yHat, Pi.add_apply, eval_add, add_mul]

theorem yl_smul {n₀ : ℕ} (c : ℂ) (Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]) (e : Aux n₀) (l : Fin 3) :
    T.yl (Q := Q) (c • Y) e l = c • T.yl Y e l := by
  funext n
  simp only [yl, Pi.smul_apply]
  rw [← map_smul]; congr 1
  funext b; simp only [yHat, Pi.smul_apply, eval_smul, smul_eq_mul, mul_assoc]

variable (Q)

/-- sections whose open-list boundary coefficients vanish (the paper's `𝒴₀`) -/
def secSpace0 (n₀ : ℕ) (l : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    Submodule ℂ (Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]) :=
  T.secSpace Q n₀ l x y ⊓
    { carrier := {Y | ∀ a e, listOf a = 2 → (Y (a, e)).coeff 0 = 0 ∧ (Y (a, e)).coeff (T.degBound Q a) = 0}
      zero_mem' := fun a e _ => by simp
      add_mem' := fun {Y Y'} hY hY' a e ha => by
        simp [coeff_add, (hY a e ha).1, (hY a e ha).2, (hY' a e ha).1, (hY' a e ha).2]
      smul_mem' := fun c Y hY a e ha => by simp [Polynomial.coeff_smul, (hY a e ha).1, (hY a e ha).2] }

/-! ### Digits of sections -/

theorem shift_eq (ok : T.GridOK Q) (a : Idx m₁ m₂ m₃) :
    ⌈(Q : ℝ) * T.startOf a⌉ = T.shiftOf Q a := by
  rw [← ok.hb a, Int.ceil_intCast]

theorem top_eq (ok : T.GridOK Q) (a : Idx m₁ m₂ m₃) :
    ⌊(Q : ℝ) * T.endOf a⌋ = T.shiftOf Q a + T.degBound Q a := by
  have hle : T.shiftOf Q a ≤ ⌊(Q : ℝ) * T.endOf a⌋ := by
    have h1 : ((T.shiftOf Q a : ℤ) : ℝ) ≤ ((⌊(Q : ℝ) * T.endOf a⌋ : ℤ) : ℝ) := by
      rw [ok.hb, ok.he]
      exact mul_le_mul_of_nonneg_left (ok.hbe a) (Nat.cast_nonneg _)
    exact_mod_cast h1
  rw [degBound, Int.toNat_of_nonneg (sub_nonneg.2 hle)]; ring

theorem ceil_top_eq (ok : T.GridOK Q) (a : Idx m₁ m₂ m₃) :
    ⌈(Q : ℝ) * T.endOf a⌉ = ⌊(Q : ℝ) * T.endOf a⌋ := by
  rw [← ok.he a, Int.ceil_intCast, Int.floor_intCast]

/-- a nonzero coefficient of a section in `secSpace0` sits at a digit -/
theorem coeff_digit (ok : T.GridOK Q) {n₀ : ℕ} {l : Fin n₀ → Fin 3} {x : Fin 3 → ZMod Q → ℂ}
    {y : Fin n₀ → Fin 2 → ZMod Q → ℂ} {Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]} (hY : Y ∈ T.secSpace0 Q n₀ l x y)
    (a : Idx m₁ m₂ m₃) (e : Aux n₀) (k : ℕ) (hk : (Y (a, e)).coeff k ≠ 0) :
    (k : ℤ) + T.shiftOf Q a ∈ T.digs Q a := by
  have hdeg : k ≤ T.degBound Q a := (le_natDegree_of_ne_zero hk).trans (hY.1.1 (a, e))
  unfold digs digitsOfArc
  split_ifs with hc
  · rw [Finset.mem_Icc, T.shift_eq Q ok, T.top_eq Q ok]
    constructor <;> omega
  · have h2 : listOf a = 2 := by
      revert hc
      rcases a with a | a | a <;> simp [listOf, closedConv]
    have hb := hY.2 a e h2
    have hk0 : k ≠ 0 := fun h => hk (h ▸ hb.1)
    have hkW : k ≠ T.degBound Q a := fun h => hk (h ▸ hb.2)
    rw [Finset.mem_Ioo, T.ceil_top_eq Q ok, T.top_eq Q ok]
    unfold shiftOf
    constructor <;> omega

/-- `ŷ` as a sum over the digits -/
theorem yHat_digits (ok : T.GridOK Q) {n₀ : ℕ} {l : Fin n₀ → Fin 3} {x : Fin 3 → ZMod Q → ℂ}
    {y : Fin n₀ → Fin 2 → ZMod Q → ℂ} {Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]} (hY : Y ∈ T.secSpace0 Q n₀ l x y)
    (e : Aux n₀) (n : ZMod Q) (b : Idx m₁ m₂ m₃) :
    T.yHat Y e n b = ∑ d ∈ T.digs Q b, (Y (b, e)).coeff (d - T.shiftOf Q b).toNat * zeta Q ^ ((n.val : ℤ) * d) := by
  have hlt : (Y (b, e)).natDegree < T.degBound Q b + 1 := Nat.lt_succ_of_le (hY.1.1 (b, e))
  rw [yHat, eval_eq_sum_range' hlt, Finset.sum_mul]
  apply Finset.sum_bij_ne_zero (fun (k : ℕ) _ _ => ((k : ℤ) + T.shiftOf Q b))
  · intro k _ hk
    exact T.coeff_digit Q ok hY b e k (left_ne_zero_of_mul (left_ne_zero_of_mul hk))
  · intro k₁ _ _ k₂ _ _ h; exact_mod_cast add_right_cancel h
  · intro d hd hg
    have hc : (Y (b, e)).coeff (d - T.shiftOf Q b).toNat ≠ 0 := left_ne_zero_of_mul hg
    have hs := T.shift_le_of_mem_digs Q hd
    refine ⟨(d - T.shiftOf Q b).toNat, Finset.mem_range.2 (Nat.lt_succ_of_le
      ((le_natDegree_of_ne_zero hc).trans (hY.1.1 (b, e)))), ?_, ?_⟩
    · rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hs),
        ← zpow_add₀ (omg_ne_zero n), sub_add_cancel, omg_zpow]
      exact mul_ne_zero hc (zpow_ne_zero _ zeta_ne_zero')
    · rw [Int.toNat_of_nonneg (sub_nonneg.2 hs)]; ring
  · intro k _ _
    simp only [add_sub_cancel_right, Int.toNat_natCast]
    rw [mul_assoc, ← zpow_natCast (omg Q n), ← zpow_add₀ (omg_ne_zero n), omg_zpow]

theorem exp_mem_Vspace (X0 : Finset (ZMod Q)) {d : ℤ} (hd : (d : ZMod Q) ∈ X0) :
    (fun n : ZMod Q => zeta Q ^ ((n.val : ℤ) * d)) ∈ Vspace Q X0 := by
  refine ⟨Pi.single ⟨(d : ZMod Q), hd⟩ 1, ?_⟩
  funext n
  simp only [fourierOn, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single ⟨(d : ZMod Q), hd⟩ (fun u _ hu => by simp [Pi.single_apply, hu])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same, one_mul]
  rw [← zpow_natCast]
  apply zeta_zpow_eq_of_dvd
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  simp

theorem yl_eq_sum (ok : T.GridOK Q) {n₀ : ℕ} {lj : Fin n₀ → Fin 3} {x : Fin 3 → ZMod Q → ℂ}
    {y : Fin n₀ → Fin 2 → ZMod Q → ℂ} {Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]} (hY : Y ∈ T.secSpace0 Q n₀ lj x y)
    (e : Aux n₀) (l : Fin 3) :
    T.yl Y e l = ∑ b ∈ univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l), ∑ d ∈ T.digs Q b,
      (Y (b, e)).coeff (d - T.shiftOf Q b).toNat • (fun n : ZMod Q => zeta Q ^ ((n.val : ℤ) * d)) := by
  funext n
  simp only [yl, listSum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => T.yHat_digits Q ok hY e n b

/-- **`y^{(l)}_e ∈ V_l`** -/
theorem yl_mem_Vspace (ok : T.GridOK Q) {n₀ : ℕ} {lj : Fin n₀ → Fin 3} {x : Fin 3 → ZMod Q → ℂ}
    {y : Fin n₀ → Fin 2 → ZMod Q → ℂ} {Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]} (hY : Y ∈ T.secSpace0 Q n₀ lj x y)
    (e : Aux n₀) (l : Fin 3) : T.yl Y e l ∈ Vspace Q (T.resDigs Q l) := by
  rw [T.yl_eq_sum Q ok hY e l]
  refine Submodule.sum_mem _ fun b hb => Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
  apply exp_mem_Vspace
  exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨b, hb, hd⟩)

/-- the kernel equation of a section, entrywise over `ℂ[T]` -/
theorem secSpace_kernel {n₀ : ℕ} {lj : Fin n₀ → Fin 3} {x : Fin 3 → ZMod Q → ℂ}
    {y : Fin n₀ → Fin 2 → ZMod Q → ℂ} {Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]} (hY : Y ∈ T.secSpace Q n₀ lj x y)
    (e : Aux n₀) : contr (T.gridTensor Q) (T.inputVec Q x fun _ => True) *ᵥ (fun b => Y (b, e)) = 0 := by
  funext a
  have h := congr_fun hY.2.1 (a, e)
  simp only [secBase, Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Matrix.map_apply, Pi.zero_apply] at h
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  have h2 : algebraMap ℂ[X] RatT ((contr (T.gridTensor Q) (T.inputVec Q x fun _ => True) *ᵥ
      (fun b => Y (b, e))) a) = 0 := by
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rfl
  rw [Pi.zero_apply]
  exact (map_eq_zero_iff _ (IsFractionRing.injective ℂ[X] RatT)).1 h2

/-- **proportionality**: `x_l y^{(l')}_e = x_{l'} y^{(l)}_e` -/
theorem yl_prop (ok : T.GridOK Q) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) {n₀ : ℕ}
    {lj : Fin n₀ → Fin 3} {x : Fin 3 → ZMod Q → ℂ} (hx : ∀ l, x l ∈ Vspace Q (T.resDigs Q l))
    {y : Fin n₀ → Fin 2 → ZMod Q → ℂ} {Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]} (hY : Y ∈ T.secSpace Q n₀ lj x y)
    (e : Aux n₀) (n : ZMod Q) (l l' : Fin 3) : x l n * T.yl Y e l' n = x l' n * T.yl Y e l n := by
  have hk := T.eval_gridKernel Q ok _ _ (T.secSpace_kernel Q hY e) n
  have hc := cross_of_ker h₁ h₂ h₃ _ _ hk l l'
  rw [T.listSum_inputHat Q ok x hx, T.listSum_inputHat Q ok x hx] at hc
  exact hc

theorem coefOf_sum {ι : Type*} (s : Finset ι) (F : ι → ZMod Q → ℂ) (d₀ : ℤ) :
    coefOf Q (∑ i ∈ s, F i) d₀ = ∑ i ∈ s, coefOf Q (F i) d₀ := by
  simp only [coefOf, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem coefOf_smul_exp (c : ℂ) (d d₀ : ℤ) :
    coefOf Q (c • fun n : ZMod Q => zeta Q ^ ((n.val : ℤ) * d)) d₀ =
      if (Q : ℤ) ∣ d - d₀ then c else 0 := by
  simp only [coefOf, Pi.smul_apply, smul_eq_mul]
  have e : ∀ n : ZMod Q, c * zeta Q ^ ((n.val : ℤ) * d) * zeta Q ^ (-((n.val : ℤ) * d₀)) =
      c * zeta Q ^ ((n.val : ℤ) * (d - d₀)) := fun n => by
    rw [mul_assoc, ← zpow_add₀ zeta_ne_zero']; congr 2; ring
  simp only [e, ← Finset.mul_sum, sum_zeta_zpow]
  have hQ : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Q)
  split_ifs with h
  · field_simp
  · simp

open Classical in
/-- the multiplier `f_e = y^{(0)}_e / x_0` on `Ω`, zero on the run -/
def fe (R : ℕ) (x : Fin 3 → ZMod Q → ℂ) {n₀ : ℕ} (Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]) (e : Aux n₀) :
    ZMod Q → ℂ :=
  fun n => if n ∈ Omega Q R then T.yl Y e 0 n / x 0 n else 0

/-- **`f_e` is a multiplier** -/
theorem fe_mem (ok : T.GridOK Q) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (R : ℕ) {n₀ : ℕ}
    {lj : Fin n₀ → Fin 3} {x : Fin 3 → ZMod Q → ℂ} (hx : ∀ l, x l ∈ Vspace Q (T.resDigs Q l))
    (hx0 : ∀ s ∈ Omega Q R, x 0 s ≠ 0)
    {y : Fin n₀ → Fin 2 → ZMod Q → ℂ} {Y : Idx m₁ m₂ m₃ × Aux n₀ → ℂ[X]} (hY : Y ∈ T.secSpace0 Q n₀ lj x y)
    (e : Aux n₀) : T.fe Q R x Y e ∈ multipliers Q R (T.resDigs Q) x := by
  refine ⟨fun s hs => ?_, fun l => ⟨T.yl Y e l, T.yl_mem_Vspace Q ok hY e l, fun s hs => ?_⟩⟩
  · have : s ∉ Omega Q R := fun h => h hs
    simp [fe, this]
  · have hp := T.yl_prop Q ok h₁ h₂ h₃ hx hY.1 e s 0 l
    have h0 := hx0 s hs
    simp only [fe, if_pos hs]
    rw [div_mul_eq_mul_div, div_eq_iff h0]
    linear_combination (-1 : ℂ) * hp

/-- **the map `Y ↦ (f_e)_e`** -/
def secMult (ok : T.GridOK Q) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (R : ℕ) (n₀ : ℕ)
    (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (hx : ∀ l, x l ∈ Vspace Q (T.resDigs Q l))
    (hx0 : ∀ s ∈ Omega Q R, x 0 s ≠ 0) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    T.secSpace0 Q n₀ lj x y →ₗ[ℂ] (Aux n₀ → multipliers Q R (T.resDigs Q) x) where
  toFun Y e := ⟨T.fe Q R x Y.1 e, T.fe_mem Q ok h₁ h₂ h₃ R hx hx0 Y.2 e⟩
  map_add' Y Y' := by
    funext e
    apply Subtype.ext
    funext n
    simp only [fe, Submodule.coe_add, yl_add, Pi.add_apply]
    split_ifs <;> simp [add_div]
  map_smul' c Y := by
    funext e
    apply Subtype.ext
    funext n
    simp only [fe, Submodule.coe_smul, yl_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [mul_div_assoc]

/-- **injectivity** (uses grid fact (a) as `hVinj`) -/
theorem secMult_injective (ok : T.GridOK Q) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (R : ℕ) (n₀ : ℕ)
    (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (hx : ∀ l, x l ∈ Vspace Q (T.resDigs Q l))
    (hx0 : ∀ s ∈ Omega Q R, x 0 s ≠ 0) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ)
    (hVinj : ∀ l (g : ZMod Q → ℂ), g ∈ Vspace Q (T.resDigs Q l) → (∀ s ∈ Omega Q R, g s = 0) → g = 0) :
    Function.Injective (T.secMult Q ok h₁ h₂ h₃ R n₀ lj x hx hx0 y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Y hY0
  have hf : ∀ e, ∀ s ∈ Omega Q R, T.yl (Q := Q) Y.1 e 0 s = 0 := by
    intro e s hs
    have := congr_arg (fun F => (F e : ZMod Q → ℂ) s) hY0
    simp only [secMult, LinearMap.coe_mk, AddHom.coe_mk, fe, if_pos hs, Pi.zero_apply,
      Submodule.coe_zero] at this
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h (hx0 s hs)
  have hyl : ∀ e l, T.yl (Q := Q) Y.1 e l = 0 := by
    intro e l
    apply hVinj l _ (T.yl_mem_Vspace Q ok Y.2 e l)
    intro s hs
    have hp := T.yl_prop Q ok h₁ h₂ h₃ hx Y.2.1 e s 0 l
    rw [hf e s hs, mul_zero] at hp
    exact (mul_eq_zero.1 hp).resolve_left (hx0 s hs)
  apply Subtype.ext
  funext ⟨b, e⟩
  apply Polynomial.ext
  intro k
  rw [Submodule.coe_zero, Pi.zero_apply, coeff_zero]
  by_contra hk
  have hd := T.coeff_digit Q ok Y.2 b e k hk
  have hc := congr_arg (fun F => coefOf Q F ((k : ℤ) + T.shiftOf Q b)) (hyl e (listOf b))
  rw [T.yl_eq_sum Q ok Y.2 e (listOf b), coefOf_sum] at hc
  simp only [coefOf_sum, coefOf_smul_exp] at hc
  rw [Finset.sum_eq_single b, Finset.sum_eq_single ((k : ℤ) + T.shiftOf Q b)] at hc
  · simp only [sub_self, dvd_zero, if_true, add_sub_cancel_right, Int.toNat_natCast] at hc
    exact hk (by simpa [coefOf] using hc)
  · intro d hdb hne
    rw [if_neg]
    intro hdv
    exact hne (ok.sep b b rfl d hdb _ hd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
      (by simpa using hdv) |>.symm)).2
  · intro h; exact absurd hd h
  · intro b' hb' hne
    refine Finset.sum_eq_zero fun d hdb => ?_
    rw [if_neg]
    intro hdv
    exact hne (ok.sep b' b (Finset.mem_filter.1 hb').2 d hdb _ hd
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by simpa using hdv) |>.symm)).1
  · intro h; exact absurd (by simp) h

/-- the sections form a finite-dimensional space -/
theorem secSpace_finite (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) : FiniteDimensional ℂ (T.secSpace Q n₀ lj x y) := by
  set B := univ.sup (T.degBound Q)
  let cm : T.secSpace Q n₀ lj x y →ₗ[ℂ] (Idx m₁ m₂ m₃ × Aux n₀ → Fin (B + 1) → ℂ) :=
    { toFun := fun Y i k => (Y.1 i).coeff k
      map_add' := fun Y Y' => by funext i k; simp
      map_smul' := fun c Y => by funext i k; simp }
  refine Module.Finite.of_injective cm ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Y hY
  apply Subtype.ext
  funext i
  apply Polynomial.ext
  intro k
  rw [Submodule.coe_zero, Pi.zero_apply, coeff_zero]
  by_cases hk : k ≤ B
  · exact congr_fun (congr_fun hY i) ⟨k, Nat.lt_succ_of_le hk⟩
  · apply coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt ((Y.2.1 i).trans (Finset.le_sup (f := T.degBound Q) (Finset.mem_univ i.1)))
      (not_le.1 hk)

/-- **the open-list conditions cost at most `2 ν m₃`** -/
theorem finrank_secSpace_le (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) :
    finrank ℂ (T.secSpace Q n₀ lj x y) ≤ finrank ℂ (T.secSpace0 Q n₀ lj x y) + m₃ * (2 ^ n₀ * 2) := by
  haveI := T.secSpace_finite Q n₀ lj x y
  haveI : FiniteDimensional ℂ (T.secSpace0 Q n₀ lj x y) := Submodule.finiteDimensional_of_le inf_le_left
  let β : T.secSpace Q n₀ lj x y →ₗ[ℂ] (Fin m₃ × Aux n₀ × Fin 2 → ℂ) :=
    { toFun := fun Y p => (Y.1 (Sum.inr (Sum.inr p.1), p.2.1)).coeff
        (if p.2.2 = 0 then 0 else T.degBound Q (Sum.inr (Sum.inr p.1)))
      map_add' := fun Y Y' => by funext p; simp only [Submodule.coe_add, Pi.add_apply, coeff_add]
      map_smul' := fun c Y => by
        funext p; simp only [Submodule.coe_smul, Pi.smul_apply, Polynomial.coeff_smul, smul_eq_mul, RingHom.id_apply] }
  have h1 := LinearMap.finrank_range_add_finrank_ker β
  have h2 : finrank ℂ (LinearMap.range β) ≤ m₃ * (2 ^ n₀ * 2) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card]
    simp [Fintype.card_prod, Fintype.card_fun]
  let ι : LinearMap.ker β →ₗ[ℂ] T.secSpace0 Q n₀ lj x y :=
    { toFun := fun Y => ⟨Y.1.1, Y.1.2, fun a e ha => by
        rcases a with a | a | k
        · simp [listOf] at ha
        · simp [listOf] at ha
        · have hY := Y.2
          rw [LinearMap.mem_ker] at hY
          have e0 := congr_fun hY (k, e, 0)
          have e1 := congr_fun hY (k, e, 1)
          simp only [β, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Fin.isValue, ↓reduceIte,
            one_ne_zero, if_false] at e0 e1
          exact ⟨e0, e1⟩⟩
      map_add' := fun Y Y' => rfl
      map_smul' := fun c Y => rfl }
  have hι : Function.Injective ι := fun Y Y' h =>
    Subtype.ext (Subtype.ext (congr_arg (fun Z : T.secSpace0 Q n₀ lj x y => Z.1) h))
  have h3 := LinearMap.finrank_le_finrank_of_injective hι
  omega

/-- **the bound behind `upper`**: `secDim ≤ 2ν dim P + 4ν m₃`, `ν = 2^{n₀}` -/
theorem secDim_le (ok : T.GridOK Q) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (R : ℕ) (n₀ : ℕ)
    (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (hx : ∀ l, x l ∈ Vspace Q (T.resDigs Q l))
    (hx0 : ∀ s ∈ Omega Q R, x 0 s ≠ 0) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ)
    (hVinj : ∀ l (g : ZMod Q → ℂ), g ∈ Vspace Q (T.resDigs Q l) → (∀ s ∈ Omega Q R, g s = 0) → g = 0) :
    (T.secDim Q n₀ lj x y : ℝ) ≤
      2 * (2 ^ n₀ : ℕ) * (finrank ℂ (multipliers Q R (T.resDigs Q) x) : ℝ) + 4 * (2 ^ n₀ : ℕ) * m₃ := by
  have hinj := T.secMult_injective Q ok h₁ h₂ h₃ R n₀ lj x hx hx0 y hVinj
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  have hcard : Fintype.card (Aux n₀) = 2 ^ n₀ := by simp [Aux, Fintype.card_fun]
  rw [hcard] at h1
  have h2 := T.finrank_secSpace_le Q n₀ lj x y
  have h3 : T.secDim Q n₀ lj x y ≤ 2 * (2 ^ n₀) * finrank ℂ (multipliers Q R (T.resDigs Q) x) +
      4 * 2 ^ n₀ * m₃ := by
    rw [secDim]; nlinarith
  exact_mod_cast h3

end Trio

end Circle
