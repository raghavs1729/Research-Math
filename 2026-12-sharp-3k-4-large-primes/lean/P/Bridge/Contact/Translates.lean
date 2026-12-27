import P.Bridge.Contact.Quarter

/-!
# §8 (`not_three_translates`), part A: the circle (paper w6-c8.tex, Lemmas starts and traceD)

`starts_comb`: the combinatorics of the left contacts of three translates of one set with three
components. Label triples are classified (`decide`) into bijections (excluded: `λ = 0`), constants
(type (iii)) and arrows (type (ii)); the balance of a contact measure with uniform marginals and the
exclusion of cycles (`6λ ≠ 0`) give a constant `h` and a path `h → i → j`, whence `4λ = 0`.
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

set_option linter.unusedSectionVars false

/-- the number of sides carrying label `k` -/
def cnt3 (κ : Fin 3 → Fin 3) (k : Fin 3) : ℕ := (univ.filter fun q => κ q = k).card

def isBij (κ : Fin 3 → Fin 3) : Bool := decide (Function.Injective κ)
def isConst (κ : Fin 3 → Fin 3) (h : Fin 3) : Bool := decide (∀ q, κ q = h)
/-- arrow `x → y`: label `y` twice, label `x` missing -/
def isArrow (κ : Fin 3 → Fin 3) (x y : Fin 3) : Bool := decide (cnt3 κ y = 2 ∧ cnt3 κ x = 0)

theorem kinds : ∀ κ : Fin 3 → Fin 3, ∀ k : Fin 3, ((cnt3 κ k : ℤ) - 1) =
    (∑ h, if isConst κ h then (if k = h then 2 else -1) else 0) +
    (∑ x, ∑ y, if isArrow κ x y then ((if k = y then 1 else 0) - (if k = x then 1 else 0)) else 0) := by
  decide

theorem kind_bij : ∀ κ : Fin 3 → Fin 3, isBij κ = true → ∀ k, cnt3 κ k = 1 := by decide
theorem kind_const : ∀ κ : Fin 3 → Fin 3, ∀ h, isConst κ h = true → ∀ k,
    cnt3 κ k = if k = h then 3 else 0 := by decide
theorem kind_arrow : ∀ κ : Fin 3 → Fin 3, ∀ x y, isArrow κ x y = true → x ≠ y ∧ ∀ k,
    cnt3 κ k = if k = y then 2 else if k = x then 0 else 1 := by decide
theorem kind_cover : ∀ κ : Fin 3 → Fin 3, isBij κ = true ∨ (∃ h, isConst κ h = true) ∨
    ∃ x y, isArrow κ x y = true := by decide
theorem kinds1 : ∀ κ : Fin 3 → Fin 3, (1 : ℤ) = (if isBij κ then 1 else 0) +
    (∑ h, if isConst κ h then 1 else 0) + (∑ x, ∑ y, if isArrow κ x y then 1 else 0) := by decide
theorem arrow_diag : ∀ κ : Fin 3 → Fin 3, ∀ x, isArrow κ x x = false := by decide
theorem fin3_third : ∀ x y : Fin 3, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y ∧ ∀ w, w = x ∨ w = y ∨ w = z := by
  decide

lemma sum_fin3_perm' {G : Type*} [AddCommMonoid G] {f : Fin 3 → G} {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) : ∑ q, f q = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> abel

/-- regrouping a sum over sides by labels -/
lemma sum_by_label {G : Type*} [AddCommGroup G] (σ : Fin 3 → G) (κ : Fin 3 → Fin 3) :
    ∑ q, σ (κ q) = ∑ k, cnt3 κ k • σ k := by
  rw [← Finset.sum_fiberwise univ κ (fun q => σ (κ q))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.1 hq).2]), Finset.sum_const]
  rfl

lemma sum_mul_ite {C : Type*} [Fintype C] (π : C → ℝ) (P : C → Prop) [DecidablePred P] (v : ℝ) :
    ∑ c, π c * (if P c then v else 0) = v * ∑ c ∈ univ.filter P, π c := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

/-- **Lemma starts, combinatorial core** -/
theorem starts_comb {G : Type*} [AddCommGroup G] {C : Type*} [Fintype C] (σ : Fin 3 → G) (θ : G)
    (h6 : 6 • (θ - ∑ k, σ k) ≠ 0) (π : C → ℝ) (hπ : ∀ c, 0 ≤ π c) (κ : C → Fin 3 → Fin 3) (m : ℝ)
    (hm : 0 < m) (hmarg : ∀ q k, ∑ c ∈ univ.filter (fun c => κ c q = k), π c = m)
    (hcon : ∀ c, 0 < π c → ∑ q, σ (κ c q) = θ) :
    ∃ h i j : Fin 3, h ≠ i ∧ i ≠ j ∧ h ≠ j ∧ 3 • σ h = θ ∧ σ i = σ h + (θ - ∑ k, σ k) ∧
      σ j = σ i + (θ - ∑ k, σ k) ∧ 4 • (θ - ∑ k, σ k) = 0 := by
  classical
  set lam := θ - ∑ k, σ k with hlam
  have hpos : ∀ {s : Finset C}, 0 < ∑ c ∈ s, π c → ∃ c ∈ s, 0 < π c := fun h => by
    by_contra hc; push_neg at hc
    exact absurd (Finset.sum_nonpos hc) (not_le.2 h)
  -- masses of the kinds
  set a : Fin 3 → Fin 3 → ℝ := fun x y => ∑ c ∈ univ.filter (fun c => isArrow (κ c) x y = true), π c
  set b : Fin 3 → ℝ := fun h => ∑ c ∈ univ.filter (fun c => isConst (κ c) h = true), π c
  set i0 : ℝ := ∑ c ∈ univ.filter (fun c => isBij (κ c) = true), π c
  have ha0 : ∀ x y, 0 ≤ a x y := fun x y => Finset.sum_nonneg fun c _ => hπ c
  have hb0 : ∀ h, 0 ≤ b h := fun h => Finset.sum_nonneg fun c _ => hπ c
  have hi00 : 0 ≤ i0 := Finset.sum_nonneg fun c _ => hπ c
  have hSum : ∑ k, σ k = θ - lam := by rw [hlam]; abel
  -- relations
  have relA : ∀ x y, 0 < a x y → x ≠ y ∧ σ y - σ x = lam := by
    intro x y h
    obtain ⟨c, hc, hpc⟩ := hpos h
    have hk := (Finset.mem_filter.1 hc).2
    obtain ⟨hxy, hcnt⟩ := kind_arrow _ x y hk
    refine ⟨hxy, ?_⟩
    have := hcon c hpc
    rw [sum_by_label, Finset.sum_congr rfl (fun k _ => by rw [hcnt k])] at this
    obtain ⟨z, hzx, hzy, hall⟩ := fin3_third x y hxy
    have e1 := sum_fin3_perm' (f := fun k => (if k = y then 2 else if k = x then 0 else 1) • σ k)
      hxy hzy.symm hzx.symm
    have e2 := sum_fin3_perm' (f := σ) hxy hzy.symm hzx.symm
    rw [e1] at this
    simp only [if_neg hxy, if_neg hzy, if_neg hzx, if_neg (Ne.symm hxy), ↓reduceIte, zero_smul,
      one_smul, zero_add] at this
    rw [hlam, e2, ← this, two_smul]; abel
  have relB : ∀ h, 0 < b h → 3 • σ h = θ := by
    intro h hb
    obtain ⟨c, hc, hpc⟩ := hpos hb
    have hk := (Finset.mem_filter.1 hc).2
    have := hcon c hpc
    rw [sum_by_label, Finset.sum_congr rfl (fun k _ => by rw [kind_const _ h hk k])] at this
    rw [← this]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hi0 : i0 = 0 := by
    by_contra hne
    obtain ⟨c, hc, hpc⟩ := hpos (lt_of_le_of_ne hi00 (Ne.symm hne))
    have hk := (Finset.mem_filter.1 hc).2
    have := hcon c hpc
    rw [sum_by_label, Finset.sum_congr rfl (fun k _ => by rw [kind_bij _ hk k])] at this
    simp only [one_smul] at this
    exact h6 (by rw [show lam = 0 by rw [hlam, this, sub_self], smul_zero])
  have hdiag : ∀ x, a x x = 0 := fun x => by
    simp [a, arrow_diag]
  -- totals and balance
  have htot : ∑ c, π c = 3 * m := by
    rw [← Finset.sum_fiberwise univ (fun c => κ c 0) π]
    simp only [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hcnt : ∀ k, ∑ c, π c * (cnt3 (κ c) k : ℝ) = 3 * m := by
    intro k
    have : ∀ c, (cnt3 (κ c) k : ℝ) = ∑ q, if κ c q = k then 1 else 0 := fun c => by
      simp [cnt3, Finset.sum_ite, Finset.filter_filter]
    simp only [this, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_filter, hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; norm_num
  have hbal : ∀ k, (∑ x, a x k) - (∑ y, a k y) + 3 * b k - ∑ h, b h = 0 := by
    intro k
    have h1 : ∑ c, π c * ((cnt3 (κ c) k : ℝ) - 1) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hcnt, htot, sub_self]
    have h2 : ∀ c, ((cnt3 (κ c) k : ℝ) - 1) = (∑ h, if isConst (κ c) h then
        (if k = h then 2 else -1) else 0) + (∑ x, ∑ y, if isArrow (κ c) x y then
        ((if k = y then 1 else 0) - (if k = x then 1 else 0)) else 0) := fun c => by
      exact_mod_cast kinds (κ c) k
    have h1' : ∑ c, π c * ((cnt3 (κ c) k : ℝ) - 1) = ∑ h, (if k = h then (2:ℝ) else -1) * b h +
        ∑ x, ∑ y, ((if k = y then (1:ℝ) else 0) - (if k = x then 1 else 0)) * a x y := by
      simp only [h2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => sum_mul_ite π _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => sum_mul_ite π _ _
    rw [h1'] at h1
    have e1 : ∑ h, (if k = h then (2:ℝ) else -1) * b h = 3 * b k - ∑ h, b h := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]; fin_cases k <;> simp <;> ring
    have e2 : ∑ x, ∑ y, ((if k = y then (1:ℝ) else 0) - (if k = x then 1 else 0)) * a x y =
        (∑ x, a x k) - ∑ y, a k y := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ]
      rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
    linarith
  -- the total mass
  have htotk : ∑ c, π c = i0 + ∑ h, b h + ∑ x, ∑ y, a x y := by
    have e : ∀ c, π c = π c * ((if isBij (κ c) then (1:ℝ) else 0) +
        (∑ h, if isConst (κ c) h then (1:ℝ) else 0) +
        (∑ x, ∑ y, if isArrow (κ c) x y then (1:ℝ) else 0)) := fun c => by
      rw [show ((if isBij (κ c) then (1:ℝ) else 0) + (∑ h, if isConst (κ c) h then (1:ℝ) else 0) +
        (∑ x, ∑ y, if isArrow (κ c) x y then (1:ℝ) else 0)) = 1 by exact_mod_cast (kinds1 (κ c)).symm,
        mul_one]
    rw [Finset.sum_congr rfl (fun c _ => e c)]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    · rw [sum_mul_ite]; ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ => by rw [sum_mul_ite]; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by rw [sum_mul_ite]; ring
  -- no cycles
  have six2 : 2 • lam = 0 → False := fun h => h6 (by
    rw [show (6 : ℕ) = 3 * 2 from rfl, mul_smul, h, smul_zero])
  have six3 : 3 • lam = 0 → False := fun h => h6 (by
    rw [show (6 : ℕ) = 2 * 3 from rfl, mul_smul, h, smul_zero])
  have h2c : ∀ x y, 0 < a x y → 0 < a y x → False := fun x y h1 h2 => by
    have r1 := (relA x y h1).2
    have r2 := (relA y x h2).2
    exact six2 (by
      calc 2 • lam = (σ y - σ x) + (σ x - σ y) := by rw [r1, r2, two_smul]
        _ = 0 := by abel)
  have h3c : ∀ x y z, 0 < a x y → 0 < a y z → 0 < a z x → False := fun x y z h1 h2 h3 => by
    have r1 := (relA x y h1).2
    have r2 := (relA y z h2).2
    have r3 := (relA z x h3).2
    exact six3 (by
      calc 3 • lam = (σ y - σ x) + (σ z - σ y) + (σ x - σ z) := by rw [r1, r2, r3]; abel
        _ = 0 := by abel)
  have hnz : ∀ x, ¬ 0 < a x x := fun x h => by rw [hdiag] at h; exact lt_irrefl _ h
  have hex : ∀ {f : Fin 3 → ℝ}, 0 < ∑ y, f y → ∃ y, 0 < f y := fun h => by
    by_contra hc; push_neg at hc
    exact absurd (Finset.sum_nonpos fun y _ => hc y) (not_le.2 h)
  have hin_ge : ∀ x k, a x k ≤ ∑ x', a x' k := fun x k =>
    Finset.single_le_sum (f := fun x' => a x' k) (fun x' _ => ha0 x' k) (Finset.mem_univ x)
  have hout0 : ∀ k, 0 ≤ ∑ y, a k y := fun k => Finset.sum_nonneg fun y _ => ha0 k y
  -- a path from a constant
  have hpath : ∃ h i j, h ≠ i ∧ i ≠ j ∧ h ≠ j ∧ 0 < b h ∧ 0 < a h i ∧ 0 < a i j := by
    by_cases hB : ∑ h, b h = 0
    · exfalso
      have hb' : ∀ h, b h = 0 := fun h =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => hb0 h)).1 hB h (Finset.mem_univ h)
      have hbal' : ∀ k, ∑ x, a x k = ∑ y, a k y := fun k => by
        have := hbal k; rw [hb', hB] at this; linarith
      have hA : 0 < ∑ x, ∑ y, a x y := by rw [hi0, hB] at htotk; linarith
      obtain ⟨x, hx⟩ := hex hA
      obtain ⟨y, hxy⟩ := hex hx
      have hy : 0 < ∑ z, a y z := by rw [← hbal']; linarith [hin_ge x y]
      obtain ⟨z, hyz⟩ := hex hy
      have hz : 0 < ∑ w, a z w := by rw [← hbal']; linarith [hin_ge y z]
      obtain ⟨w, hzw⟩ := hex hz
      have dxy : x ≠ y := fun e => hnz x (by rw [e] at hxy ⊢; exact hxy)
      have dyz : y ≠ z := fun e => hnz y (by rw [e] at hyz ⊢; exact hyz)
      have dxz : z ≠ x := fun e => h2c x y hxy (by rw [e] at hyz; exact hyz)
      obtain ⟨z', hz'x, hz'y, hall⟩ := fin3_third x y dxy
      rcases hall w with e | e | e
      · rw [e] at hzw; exact h3c x y z hxy hyz hzw
      · rw [e] at hzw; exact h2c y z hyz hzw
      · rcases hall z with e' | e' | e'
        · exact dxz e'
        · exact dyz e'.symm
        · rw [e, ← e'] at hzw; exact hnz z hzw
    · have hBpos : 0 < ∑ h, b h := lt_of_le_of_ne (Finset.sum_nonneg fun h _ => hb0 h) (Ne.symm hB)
      obtain ⟨h0, hh0⟩ := hex hBpos
      have perm : ∀ u v w : Fin 3, u ≠ v → v ≠ w → u ≠ w → θ - lam = σ u + σ v + σ w :=
        fun u v w h1 h2 h3 => by rw [← hSum]; exact sum_fin3_perm' h1 h2 h3
      by_cases hone : ∀ h', h' ≠ h0 → b h' = 0
      · have hBh : ∑ h, b h = b h0 :=
          Finset.sum_eq_single h0 (fun h' _ hne => hone h' hne) (by simp)
        have ho : 0 < ∑ y, a h0 y := by
          have := hbal h0; rw [hBh] at this
          linarith [Finset.sum_nonneg fun x (_ : x ∈ (univ : Finset (Fin 3))) => ha0 x h0]
        obtain ⟨i, hi⟩ := hex ho
        have dhi : h0 ≠ i := fun e => hnz h0 (by rw [← e] at hi; exact hi)
        obtain ⟨j, hjh, hji, hall⟩ := fin3_third h0 i dhi
        have hinj : 0 < ∑ x, a x j := by
          have := hbal j; rw [hBh, hone j hjh] at this; linarith [hout0 j]
        obtain ⟨x, hx⟩ := hex hinj
        rcases hall x with e | e | e
        · exfalso
          rw [e] at hx
          have r0 := relB h0 hh0
          have ri := (relA h0 i hi).2
          have rj := (relA h0 j hx).2
          have hp := perm h0 i j dhi hji.symm hjh.symm
          rw [show σ i = σ h0 + lam by rw [← ri]; abel,
            show σ j = σ h0 + lam by rw [← rj]; abel, ← r0] at hp
          exact six3 (by
            calc 3 • lam = -((3 • σ h0 - lam) - (σ h0 + (σ h0 + lam) + (σ h0 + lam))) := by abel
              _ = 0 := by rw [hp, sub_self, neg_zero])
        · rw [e] at hx
          exact ⟨h0, i, j, dhi, hji.symm, hjh.symm, hh0, hi, hx⟩
        · rw [e] at hx; exact absurd hx (hnz j)
      · exfalso
        push_neg at hone
        obtain ⟨h1, hne, hb1⟩ := hone
        have hh1 : 0 < b h1 := lt_of_le_of_ne (hb0 h1) (Ne.symm hb1)
        obtain ⟨g, hg0, hg1, hall⟩ := fin3_third h0 h1 hne.symm
        have noTwo : ∀ u v, u ≠ v → v ≠ g → u ≠ g → 0 < b u → 0 < b v → 0 < a u g → False := by
          intro u v huv hvg hug hu hv hug'
          have r0 := relB u hu
          have r1 := relB v hv
          have rg := (relA u g hug').2
          have hp := perm u v g huv hvg hug
          rw [show σ g = σ u + lam by rw [← rg]; abel] at hp
          have z1 : 3 • σ u - θ = 0 := sub_eq_zero.2 r0
          have z2 : 3 • σ v - θ = 0 := sub_eq_zero.2 r1
          have z3 : σ u + σ v + (σ u + lam) - (θ - lam) = 0 := sub_eq_zero.2 hp.symm
          exact h6 (by
            have : 6 • lam = 3 • (σ u + σ v + (σ u + lam) - (θ - lam)) - 2 • (3 • σ u - θ) -
                (3 • σ v - θ) := by abel
            rw [z3, z1, z2] at this
            simpa using this)
        have hbg : b g = 0 := by
          by_contra hne'
          have hg : 0 < b g := lt_of_le_of_ne (hb0 g) (Ne.symm hne')
          have hp := perm h0 h1 g hne.symm hg1.symm hg0.symm
          have z0 : 3 • σ h0 - θ = 0 := sub_eq_zero.2 (relB h0 hh0)
          have z1 : 3 • σ h1 - θ = 0 := sub_eq_zero.2 (relB h1 hh1)
          have z2 : 3 • σ g - θ = 0 := sub_eq_zero.2 (relB g hg)
          have z3 : σ h0 + σ h1 + σ g - (θ - lam) = 0 := sub_eq_zero.2 hp.symm
          exact six3 (by
            have : 3 • lam = 3 • (σ h0 + σ h1 + σ g - (θ - lam)) - (3 • σ h0 - θ) -
                (3 • σ h1 - θ) - (3 • σ g - θ) := by abel
            rw [z3, z0, z1, z2] at this
            simpa using this)
        have hing : 0 < ∑ x, a x g := by
          have := hbal g; rw [hbg] at this; linarith [hout0 g]
        obtain ⟨x, hx⟩ := hex hing
        rcases hall x with e | e | e
        · rw [e] at hx; exact noTwo h0 h1 hne.symm hg1.symm hg0.symm hh0 hh1 hx
        · rw [e] at hx; exact noTwo h1 h0 hne hg0.symm hg1.symm hh1 hh0 hx
        · rw [e] at hx; exact hnz g hx
  obtain ⟨h, i, j, dhi, dij, dhj, hbh, hai, haj⟩ := hpath
  have r0 := relB h hbh
  have e1 : σ i = σ h + lam := by rw [← (relA h i hai).2]; abel
  have e2 : σ j = σ i + lam := by rw [← (relA i j haj).2]; abel
  refine ⟨h, i, j, dhi, dij, dhj, r0, e1, e2, ?_⟩
  have hp : θ - lam = σ h + σ i + σ j := by rw [← hSum]; exact sum_fin3_perm' dhi dij dhj
  rw [e2, e1] at hp
  have z0 : 3 • σ h - θ = 0 := sub_eq_zero.2 r0
  have z3 : σ h + (σ h + lam) + (σ h + lam + lam) - (θ - lam) = 0 := sub_eq_zero.2 hp.symm
  have : 4 • lam = (σ h + (σ h + lam) + (σ h + lam + lam) - (θ - lam)) -
      (3 • σ h - θ) := by abel
  rw [z3, z0] at this
  simpa using this

variable {N : ℝ} [hN : Fact (0 < N)]

/-- a point of order dividing `4` but not `6` on `ℝ/4ℤ` is `±1` -/
lemma four_torsion (hN4 : N = 4) (lam : AddCircle N) (h4 : 4 • lam = 0) (h6 : 6 • lam ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ lam = ((ε : ℝ) : AddCircle N) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective lam
  have hy : ((toIcoMod hN.out 0 x : ℝ) : AddCircle N) = (x : AddCircle N) := coe_toIcoMod hN.out 0 x
  have hy0 := toIcoMod_mem_Ico hN.out 0 x
  set y := toIcoMod hN.out 0 x
  rw [← hy] at h4 h6 ⊢
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h4
  obtain ⟨n, hn⟩ := h4
  have hyn : y = n := by rw [nsmul_eq_mul, zsmul_eq_mul, hN4] at hn; push_cast at hn; linarith
  have h0 : 0 ≤ n := by have := hy0.1; rw [hyn] at this; exact_mod_cast this
  have h3 : n ≤ 3 := by
    have := hy0.2; rw [hyn, hN4, zero_add] at this
    have : n < 4 := by exact_mod_cast this
    omega
  rw [hyn] at h6 ⊢
  interval_cases n
  · exact absurd (by simp) h6
  · exact ⟨1, Or.inl rfl, by simp⟩
  · exfalso; apply h6
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨3, by rw [hN4]; norm_num⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    exact coe_eq_of_shift (d := N) (AddCircle.coe_period N) (by rw [hN4]; norm_num)

/-- **Lemma starts, normal form**: three components with real left ends `σr` and widths `w`, and a
contact measure on label triples as in `starts_comb`; after a translation the components start at
`0, ε, 2ε` -/
lemma normal_form (hN4 : N = 4) (σr w : Fin 3 → ℝ) {C : Type*} [Fintype C] (θ : AddCircle N)
    (h6 : 6 • (θ - ∑ k, ((σr k : ℝ) : AddCircle N)) ≠ 0) (π : C → ℝ) (hπ : ∀ c, 0 ≤ π c)
    (κ : C → Fin 3 → Fin 3) (m : ℝ) (hm : 0 < m)
    (hmarg : ∀ q k, ∑ c ∈ univ.filter (fun c => κ c q = k), π c = m)
    (hcon : ∀ c, 0 < π c → ∑ q, ((σr (κ c q) : ℝ) : AddCircle N) = θ) :
    ∃ (h i j : Fin 3) (ε : ℝ), h ≠ i ∧ i ≠ j ∧ h ≠ j ∧ (ε = 1 ∨ ε = -1) ∧
      3 • ((σr h : ℝ) : AddCircle N) = θ ∧
      ((-σr h : ℝ) : AddCircle N) +ᵥ ⋃ k, arc N (σr k) (w k) =
        arc N 0 (w h) ∪ arc N ε (w i) ∪ arc N (2 * ε) (w j) := by
  obtain ⟨h, i, j, dhi, dij, dhj, r0, ri, rj, h4⟩ :=
    starts_comb (fun k => ((σr k : ℝ) : AddCircle N)) θ h6 π hπ κ m hm hmarg hcon
  set lam := θ - ∑ k, ((σr k : ℝ) : AddCircle N)
  obtain ⟨ε, hε, hle⟩ := four_torsion hN4 lam h4 h6
  refine ⟨h, i, j, ε, dhi, dij, dhj, hε, r0, ?_⟩
  rw [Set.vadd_set_iUnion]
  have hU : ∀ f : Fin 3 → Set (AddCircle N), (⋃ k, f k) = f h ∪ f i ∪ f j := fun f => by
    ext v
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨z, hzh, hzi, hall⟩ := fin3_third h i dhi
      rcases hall k with e | e | e
      · rw [e] at hk; exact Or.inl (Or.inl hk)
      · rw [e] at hk; exact Or.inl (Or.inr hk)
      · rcases hall j with e' | e' | e'
        · exact absurd e' (Ne.symm dhj)
        · exact absurd e' (Ne.symm dij)
        · rw [e, ← e'] at hk; exact Or.inr hk
    · rintro ((hk | hk) | hk)
      · exact ⟨h, hk⟩
      · exact ⟨i, hk⟩
      · exact ⟨j, hk⟩
  rw [hU (fun k => ((-σr h : ℝ) : AddCircle N) +ᵥ arc N (σr k) (w k)), vadd_arc_coe, vadd_arc_coe,
    vadd_arc_coe]
  congr 1
  · congr 1
    · congr 1; ring
    · apply arc_eq_of_coe_eq
      rw [← hle, show -σr h + σr i = σr i - σr h by ring, AddCircle.coe_sub, ri]; abel
  · apply arc_eq_of_coe_eq
    rw [show -σr h + σr j = σr j - σr h by ring, AddCircle.coe_sub, rj, ri,
      show (2 * ε : ℝ) = ε + ε by ring, AddCircle.coe_add, ← hle]; abel

/-! ### Sorted representations of translates (independent copies of helpers of `QuarterN3b/c`,
kept here to keep the import chain short) -/

lemma sorted_shift8 {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) (c : ℝ) :
    Sorted N m (fun k => s k + c) (fun k => e k + c) :=
  ⟨h.pos, fun k hk => by linarith [h.lt_se k hk], fun k hk => by linarith [h.lt_es k hk],
    by linarith [h.wrap]⟩

lemma sunion_shift8 {m : ℕ} (s e : ℕ → ℝ) (c : ℝ) :
    sunion N m (fun k => s k + c) (fun k => e k + c) = ((c : ℝ) : AddCircle N) +ᵥ sunion N m s e := by
  rw [sunion, sunion, Set.vadd_set_iUnion]
  refine iUnion_congr fun k => ?_
  rw [vadd_arc_coe]; congr 1 <;> ring

/-- two sorted representations of one set (or of a set and its reflection) match -/
lemma match8 {m : ℕ} {s e s' e' : ℕ → ℝ} (hs : Sorted N m s e) (hs' : Sorted N m s' e')
    (hlen : ∀ k : Fin m, 2 * (e k - s k) < N) (hlen' : ∀ k : Fin m, 2 * (e' k - s' k) < N)
    (G : Fin m → Set (AddCircle N)) (hG : ∀ k, G k = arc N (s k) (e k - s k) ∨
      G k = -(arc N (s k) (e k - s k)))
    (hX : (⋃ k, G k) = sunion N m s' e') (hGc : ∀ k, IsPreconnected (G k) ∧ (G k).Nonempty ∧
      IsClosed (G k)) (hGd : Pairwise fun q r => Disjoint (G q) (G r)) :
    ∃ σ : Fin m ≃ Fin m, ∀ y : Fin m, arc N (s' y) (e' y - s' y) = G (σ y) := by
  have mt : ∀ y : Fin m, ∃ x : Fin m, arc N (s' y) (e' y - s' y) = G x :=
    family_match _ _ (fun x => ⟨isPreconnected_arc _ _, ⟨_, mem_arc_self _ _
      (by linarith [hs'.lt_se x x.2])⟩, isClosed_arc _ _⟩) hGc hs'.disjoint_arcs hGd
      (by rw [hX]; rfl)
  choose σ hσ using mt
  have inj : Function.Injective σ := match_inj hσ
    (fun x => ⟨_, mem_arc_self _ _ (by linarith [hs'.lt_se x x.2])⟩) hs'.disjoint_arcs
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj), hσ⟩

lemma same_match {m : ℕ} {s e s' e' : ℕ → ℝ} (hs : Sorted N m s e) (hs' : Sorted N m s' e')
    (hX : sunion N m s e = sunion N m s' e') (hlen : ∀ k : Fin m, 2 * (e k - s k) < N)
    (hlen' : ∀ k : Fin m, 2 * (e' k - s' k) < N) :
    ∃ σ : Fin m ≃ Fin m, ∀ y : Fin m, ((s' y : ℝ) : AddCircle N) = ((s (σ y) : ℝ) : AddCircle N) ∧
      ((e' y : ℝ) : AddCircle N) = ((e (σ y) : ℝ) : AddCircle N) := by
  obtain ⟨σ, hσ⟩ := match8 hs hs' hlen hlen' (fun k => arc N (s k) (e k - s k)) (fun k => Or.inl rfl)
    hX (fun k => ⟨isPreconnected_arc _ _, ⟨_, mem_arc_self _ _ (by linarith [hs.lt_se k k.2])⟩,
      isClosed_arc _ _⟩) hs.disjoint_arcs
  refine ⟨σ, fun y => ?_⟩
  have h := hσ y
  have l1 := hs'.lt_se y y.2
  have l2 := hs.lt_se (σ y) (σ y).2
  obtain ⟨hl, hst⟩ := arc_ext_eq (by linarith) (by linarith) (hlen' y) (hlen (σ y)) h
  refine ⟨hst, ?_⟩
  have : e' y = s' y + (e' y - s' y) := by ring
  rw [this, AddCircle.coe_add, hst, hl, ← AddCircle.coe_add]
  congr 1; ring

lemma neg_match8 {m : ℕ} {s e s' e' : ℕ → ℝ} (hs : Sorted N m s e) (hs' : Sorted N m s' e')
    (hX : -(sunion N m s e) = sunion N m s' e') (hlen : ∀ k : Fin m, 2 * (e k - s k) < N)
    (hlen' : ∀ k : Fin m, 2 * (e' k - s' k) < N) :
    ∃ σ : Fin m ≃ Fin m, ∀ y : Fin m,
      ((e' y : ℝ) : AddCircle N) = ((-(s (σ y)) : ℝ) : AddCircle N) := by
  obtain ⟨σ, hσ⟩ := match8 hs hs' hlen hlen' (fun k => -(arc N (s k) (e k - s k)))
    (fun k => Or.inr rfl) (by rw [← hX, sunion, Set.iUnion_neg])
    (fun k => by rw [neg_arc]; exact ⟨isPreconnected_arc _ _, ⟨_, mem_arc_self _ _
      (by linarith [hs.lt_se k k.2])⟩, isClosed_arc _ _⟩)
    (fun y y' hyy => by
      show Disjoint _ _
      rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
      exact (Set.disjoint_image_iff neg_injective).2 (hs.disjoint_arcs hyy))
  refine ⟨σ, fun y => ?_⟩
  have h := hσ y
  rw [neg_arc] at h
  have l1 := hs'.lt_se y y.2
  have l2 := hs.lt_se (σ y) (σ y).2
  obtain ⟨hl, hst⟩ := arc_ext_eq (by linarith) (by linarith) (hlen' y) (hlen (σ y)) h
  have : e' y = s' y + (e' y - s' y) := by ring
  rw [this, AddCircle.coe_add, hst, hl, ← AddCircle.coe_add]
  congr 1; ring

variable {F : FailSeq}

/-- the normalized set of §8 -/
def Enorm (N ε : ℝ) (w : Fin 3 → ℝ) : Set (AddCircle N) :=
  arc N 0 (w 0) ∪ arc N ε (w 1) ∪ arc N (2 * ε) (w 2)

lemma six_ne_zero (hN4 : N = 4) : ((6 : ℝ) : AddCircle N) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  rw [zsmul_eq_mul, hN4] at hn
  have h1 : (n : ℝ) = 3 / 2 := by linarith
  have h2 : (1 : ℝ) < n := by rw [h1]; norm_num
  have h3 : (n : ℝ) < 2 := by rw [h1]; norm_num
  have : (1 : ℤ) < n := by exact_mod_cast h2
  have : n < (2 : ℤ) := by exact_mod_cast h3
  omega

/-- equal per-component masses on three cores with three components each -/
lemma equal_mass {m : Fin 3 → ℕ} (hm3 : ∀ i, m i = 3) {T : Type*} [Fintype T]
    (p : T → (i : Fin 3) → Fin (m i)) (lam : T → ℝ) (θ : Fin 3 → ℝ)
    (h : ∀ i (j : Fin (m i)), ∑ t ∈ univ.filter (fun t => p t i = j), lam t = 1 + θ i) (i : Fin 3) :
    1 + θ i = 1 + θ 0 := by
  have h1 := total_mass p lam θ h i
  have h2 := total_mass p lam θ h 0
  rw [hm3] at h1 h2
  push_cast at h1 h2
  linarith

/-- **Lemma starts** for a circle model whose cores are translates of one set with three
components: a common normal form `E = [0,w₀] ∪ [ε,ε+w₁] ∪ [2ε,2ε+w₂]`, possibly reflected, with
translations summing to zero -/
theorem translates_normal (M : CircleModel F) (hα : M.α = 1 / 4) (hcnt : ∀ i, M.cnt i = 3)
    (τ : Fin 3 → AddCircle M.N) (hτ : ∀ i, M.A i = τ i +ᵥ M.A 0) :
    ∃ (refl : Bool) (u : Fin 3 → AddCircle M.N) (ε : ℝ) (w : Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ k, 0 < w k) ∧ w 0 + w 1 + w 2 = 1 ∧ u 0 + u 1 + u 2 = 0 ∧
      ∀ i, M.A i = u i +ᵥ (if refl then -Enorm M.N ε w else Enorm M.N ε w) := by
  classical
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hN4 := N_eq_four M hα
  obtain ⟨s, e, hs, hX, lam, θw, hlam, hθw, -, -, hmarg⟩ := exists_contact_weights M
  have hs3 : ∀ i, Sorted M.N 3 (s i) (e i) := fun i => by have := hs i; rwa [hcnt i] at this
  have hX3 : ∀ i, M.A i = sunion M.N 3 (s i) (e i) := fun i => by
    have := hX i; rwa [hcnt i] at this
  have lsum : ∀ i, ∑ k : Fin 3, (e i k - s i k) = 1 := fun i => sum_len_one M hα i (hs3 i) (hX3 i)
  have hlen : ∀ i (k : Fin 3), 2 * (e i k - s i k) < M.N := fun i k => by
    have := Finset.single_le_sum (f := fun k : Fin 3 => e i k - s i k)
      (fun k _ => by linarith [(hs3 i).lt_se k k.2]) (Finset.mem_univ k)
    rw [lsum i] at this; linarith
  set σr : Fin 3 → ℝ := fun k => s 0 k
  set w : Fin 3 → ℝ := fun k => e 0 k - s 0 k
  have hw0 : ∀ k, 0 < w k := fun k => by simp only [w]; linarith [(hs3 0).lt_se k k.2]
  have hwsum : ∑ k, w k = 1 := lsum 0
  choose τr hτr using fun i => QuotientAddGroup.mk_surjective (τ i)
  have hτr' : ∀ i, ((τr i : ℝ) : AddCircle M.N) = τ i := hτr
  set θ : AddCircle M.N := -(τ 0 + τ 1 + τ 2)
  have hshift : ∀ i, M.A i = sunion M.N 3 (fun k => s 0 k + τr i) (fun k => e 0 k + τr i) :=
    fun i => by rw [sunion_shift8, hτ i, hX3 0, hτr']
  have hlenS : ∀ i (k : Fin 3), 2 * ((e 0 k + τr i) - (s 0 k + τr i)) < M.N := fun i k => by
    rw [add_sub_add_right_eq_sub]; exact hlen 0 k
  have hU3 : ∀ (f : Fin 3 → ℝ) (g : Fin 3 → ℝ), (∑ k, f k) = f 0 + f 1 + f 2 := fun f _ =>
    Fin.sum_univ_three f
  by_cases h6 : 6 • (θ - ∑ k, ((σr k : ℝ) : AddCircle M.N)) ≠ 0
  · -- left contacts
    obtain ⟨s', e', hs', hX', lam', θ', hlam', hθ', -, -, hmarg'⟩ := exists_left_contact_weights M
    have hs3' : ∀ i, Sorted M.N 3 (s' i) (e' i) := fun i => by have := hs' i; rwa [hcnt i] at this
    have hX3' : ∀ i, -M.A i = sunion M.N 3 (s' i) (e' i) := fun i => by
      have := hX' i; rwa [hcnt i] at this
    have lsum' : ∀ i, ∑ k : Fin 3, (e' i k - s' i k) = 1 := fun i => by
      have hv := vol_one M hα i
      rw [← volume_neg, hX3' i, (hs3' i).volume_sunion, ENNReal.ofReal_eq_one] at hv
      exact hv
    have hlen' : ∀ i (k : Fin 3), 2 * (e' i k - s' i k) < M.N := fun i k => by
      have := Finset.single_le_sum (f := fun k : Fin 3 => e' i k - s' i k)
        (fun k _ => by linarith [(hs3' i).lt_se k k.2]) (Finset.mem_univ k)
      rw [lsum' i] at this; linarith
    have mt : ∀ i, ∃ σ : Fin 3 ≃ Fin 3, ∀ y : Fin 3,
        ((e' i y : ℝ) : AddCircle M.N) = ((-(s 0 (σ y) + τr i)) : ℝ) := fun i =>
      neg_match8 (sorted_shift8 (hs3 0) (τr i)) (hs3' i) (by rw [← hshift i, hX3' i]) (hlenS i)
        (hlen' i)
    choose σ hσ using mt
    let κ : RContact (N := M.N) M.cnt e' → Fin 3 → Fin 3 := fun c q => σ q (Fin.cast (hcnt q) (c.1 q))
    have hcon : ∀ c, 0 < lam' c → ∑ q, ((σr (κ c q) : ℝ) : AddCircle M.N) = θ := by
      intro c _
      have h0 := c.2
      have hq : ∀ q, ((e' q (c.1 q) : ℝ) : AddCircle M.N) =
          ((-(σr (κ c q) + τr q)) : ℝ) := fun q => hσ q (Fin.cast (hcnt q) (c.1 q))
      simp only [Fin.sum_univ_three, AddCircle.coe_add] at h0
      rw [hq 0, hq 1, hq 2] at h0
      simp only [AddCircle.coe_neg, AddCircle.coe_add, hτr'] at h0
      rw [Fin.sum_univ_three, ← sub_eq_zero]
      rw [show ((σr (κ c 0) : ℝ) : AddCircle M.N) + ((σr (κ c 1) : ℝ) : AddCircle M.N) +
          ((σr (κ c 2) : ℝ) : AddCircle M.N) - θ =
          -(-(((σr (κ c 0) : ℝ) : AddCircle M.N) + τ 0) + -(((σr (κ c 1) : ℝ) : AddCircle M.N) + τ 1) +
            -(((σr (κ c 2) : ℝ) : AddCircle M.N) + τ 2)) by simp only [θ]; abel, h0, neg_zero]
    have hm' : ∀ q k, ∑ c ∈ univ.filter (fun c => κ c q = k), lam' c = 1 + θ' 0 := by
      intro q k
      rw [← equal_mass hcnt _ lam' θ' hmarg' q, ← hmarg' q (Fin.cast (hcnt q).symm ((σ q).symm k))]
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, κ]
      constructor
      · intro h; rw [← h]; ext; simp
      · intro h; rw [h]; simp
    obtain ⟨h, i, j, ε, dhi, dij, dhj, hε, r0, hE⟩ := normal_form hN4 σr w θ h6 lam' hlam' κ
      (1 + θ' 0) (by linarith [hθ' 0]) hm' hcon
    refine ⟨false, fun q => τ q + ((σr h : ℝ) : AddCircle M.N), ε, ![w h, w i, w j], hε,
      fun k => by fin_cases k <;> simp [hw0], ?_, ?_, fun q => ?_⟩
    · have := sum_fin3_perm' (f := w) dhi dij dhj
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons]
      rw [← this, hwsum]
    · rw [show τ 0 + ((σr h : ℝ) : AddCircle M.N) + (τ 1 + ((σr h : ℝ) : AddCircle M.N)) +
        (τ 2 + ((σr h : ℝ) : AddCircle M.N)) = (τ 0 + τ 1 + τ 2) + 3 • ((σr h : ℝ) : AddCircle M.N)
        by abel, r0]
      simp only [θ]; abel
    · have hE' : Enorm M.N ε ![w h, w i, w j] = arc M.N 0 (w h) ∪ arc M.N ε (w i) ∪
          arc M.N (2 * ε) (w j) := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hE', ← hE]
      rw [vadd_vadd, show τ q + ((σr h : ℝ) : AddCircle M.N) + ((-σr h : ℝ) : AddCircle M.N) = τ q by
        rw [AddCircle.coe_neg]; abel, hτ q, hX3 0]
      rfl
  · -- the reflection: right contacts
    push_neg at h6
    have mt : ∀ i, ∃ σ : Fin 3 ≃ Fin 3, ∀ y : Fin 3,
        ((s i y : ℝ) : AddCircle M.N) = ((s 0 (σ y) + τr i : ℝ) : AddCircle M.N) ∧
        ((e i y : ℝ) : AddCircle M.N) = ((e 0 (σ y) + τr i : ℝ) : AddCircle M.N) := fun i =>
      same_match (sorted_shift8 (hs3 0) (τr i)) (hs3 i) (by rw [← hshift i, hX3 i]) (hlenS i)
        (hlen i)
    choose σ hσ using mt
    let κ : RContact (N := M.N) M.cnt e → Fin 3 → Fin 3 := fun c q => σ q (Fin.cast (hcnt q) (c.1 q))
    set σr' : Fin 3 → ℝ := fun k => -(e 0 k)
    set θ'' : AddCircle M.N := -θ
    have hcon : ∀ c, 0 < lam c → ∑ q, ((σr' (κ c q) : ℝ) : AddCircle M.N) = θ'' := by
      intro c _
      have h0 := c.2
      have hq : ∀ q, ((e q (c.1 q) : ℝ) : AddCircle M.N) =
          ((e 0 (κ c q) + τr q : ℝ) : AddCircle M.N) := fun q => (hσ q (Fin.cast (hcnt q) (c.1 q))).2
      simp only [Fin.sum_univ_three, AddCircle.coe_add] at h0
      rw [hq 0, hq 1, hq 2] at h0
      simp only [AddCircle.coe_add, hτr'] at h0
      rw [Fin.sum_univ_three, ← sub_eq_zero]
      simp only [σr', AddCircle.coe_neg, θ'', θ]
      rw [show -((e 0 (κ c 0) : ℝ) : AddCircle M.N) + -((e 0 (κ c 1) : ℝ) : AddCircle M.N) +
          -((e 0 (κ c 2) : ℝ) : AddCircle M.N) - - -(τ 0 + τ 1 + τ 2) =
          -((((e 0 (κ c 0) : ℝ) : AddCircle M.N) + τ 0) + (((e 0 (κ c 1) : ℝ) : AddCircle M.N) + τ 1) +
            (((e 0 (κ c 2) : ℝ) : AddCircle M.N) + τ 2)) by abel, h0, neg_zero]
    have hm' : ∀ q k, ∑ c ∈ univ.filter (fun c => κ c q = k), lam c = 1 + θw 0 := by
      intro q k
      rw [← equal_mass hcnt _ lam θw hmarg q, ← hmarg q (Fin.cast (hcnt q).symm ((σ q).symm k))]
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, κ]
      constructor
      · intro h; rw [← h]; ext; simp
      · intro h; rw [h]; simp
    have h6' : 6 • (θ'' - ∑ k, ((σr' k : ℝ) : AddCircle M.N)) ≠ 0 := by
      have e1 : θ'' - ∑ k, ((σr' k : ℝ) : AddCircle M.N) =
          -(θ - ∑ k, ((σr k : ℝ) : AddCircle M.N)) + ((∑ k, w k : ℝ) : AddCircle M.N) := by
        simp only [θ'', σr', σr, w, Fin.sum_univ_three, AddCircle.coe_neg, AddCircle.coe_add,
          AddCircle.coe_sub]
        abel
      rw [e1, hwsum, smul_add, smul_neg, h6, neg_zero, zero_add, ← AddCircle.coe_nsmul,
        show (6 • (1 : ℝ)) = 6 by norm_num]
      exact six_ne_zero hN4
    obtain ⟨h, i, j, ε, dhi, dij, dhj, hε, r0, hE⟩ := normal_form hN4 σr' w θ'' h6' lam hlam κ
      (1 + θw 0) (by linarith [hθw 0]) hm' hcon
    have hDneg : -M.A 0 = ⋃ k, arc M.N (σr' k) (w k) := by
      rw [hX3 0, sunion, Set.iUnion_neg]
      refine iUnion_congr fun k => ?_
      rw [neg_arc]; congr 1; simp only [σr', w]; ring
    refine ⟨true, fun q => τ q - ((σr' h : ℝ) : AddCircle M.N), ε, ![w h, w i, w j], hε,
      fun k => by fin_cases k <;> simp [hw0], ?_, ?_, fun q => ?_⟩
    · have := sum_fin3_perm' (f := w) dhi dij dhj
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons]
      rw [← this, hwsum]
    · rw [show τ 0 - ((σr' h : ℝ) : AddCircle M.N) + (τ 1 - ((σr' h : ℝ) : AddCircle M.N)) +
        (τ 2 - ((σr' h : ℝ) : AddCircle M.N)) = (τ 0 + τ 1 + τ 2) - 3 • ((σr' h : ℝ) : AddCircle M.N)
        by abel, r0]
      simp only [θ'', θ]; abel
    · have hE' : Enorm M.N ε ![w h, w i, w j] = arc M.N 0 (w h) ∪ arc M.N ε (w i) ∪
          arc M.N (2 * ε) (w j) := rfl
      simp only [↓reduceIte, hE', ← hE, ← hDneg]
      rw [neg_vadd_set', neg_neg (M.A 0), vadd_vadd, show τ q - ((σr' h : ℝ) : AddCircle M.N) +
        -((-σr' h : ℝ) : AddCircle M.N) = τ q by rw [AddCircle.coe_neg, neg_neg]; abel, hτ q]

/-! ### Avoidance and widths in the normal form -/

lemma oarc_sub_int {S : Set (AddCircle N)} {c ℓ : ℝ} (h : arc N c ℓ ⊆ S) : oarc N c ℓ ⊆ interior S :=
  interior_maximal ((oarc_subset_arc c ℓ).trans h) (isOpen_oarc c ℓ)

lemma Enorm_arc0 (ε : ℝ) (w : Fin 3 → ℝ) : arc N 0 (w 0) ⊆ Enorm N ε w :=
  subset_union_left.trans subset_union_left
lemma Enorm_arc1 (ε : ℝ) (w : Fin 3 → ℝ) : arc N ε (w 1) ⊆ Enorm N ε w :=
  subset_union_right.trans subset_union_left
lemma Enorm_arc2 (ε : ℝ) (w : Fin 3 → ℝ) : arc N (2 * ε) (w 2) ⊆ Enorm N ε w := subset_union_right

lemma mem_oarc_of {c ℓ x : ℝ} (h1 : c < x) (h2 : x < c + ℓ) : ((x : ℝ) : AddCircle N) ∈ oarc N c ℓ :=
  ⟨x, ⟨h1, h2⟩, rfl⟩

/-- avoidance in the normal form -/
theorem avoid_norm (M : CircleModel F) (refl : Bool) (u : Fin 3 → AddCircle M.N) (ε : ℝ)
    (w : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0)
    (hA : ∀ i, M.A i = u i +ᵥ (if refl then -Enorm M.N ε w else Enorm M.N ε w)) :
    (0 : AddCircle M.N) ∉ interior (Enorm M.N ε w) + interior (Enorm M.N ε w) +
      interior (Enorm M.N ε w) := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  intro h0
  apply M.avoid
  set S := if refl then -Enorm M.N ε w else Enorm M.N ε w
  have hint : ∀ i, interior (M.A i) = u i +ᵥ interior S := fun i => by rw [hA i, interior_vadd]
  rw [hint 0, hint 1, hint 2, vadd_add_vadd, vadd_add_vadd, hu]
  rw [zero_vadd]
  cases refl
  · simpa [S] using h0
  · simp only [S, ↓reduceIte, interior_neg', ← neg_add]
    rw [Set.mem_neg, neg_zero]; exact h0

/-- **the width constraints** of Lemma starts -/
theorem widths (hN4 : N = 4) (ε : ℝ) (w : Fin 3 → ℝ) (hε : ε = 1 ∨ ε = -1) (hw : ∀ k, 0 < w k)
    (hsum : w 0 + w 1 + w 2 = 1)
    (hav : (0 : AddCircle N) ∉ interior (Enorm N ε w) + interior (Enorm N ε w) +
      interior (Enorm N ε w)) :
    (ε = 1 → 3 * w 1 ≤ 1 ∧ 3 * w 2 ≤ 2) ∧ (ε = -1 → w 0 = w 2 ∧ 2 * w 0 + w 1 = 1) := by
  have pts : ∀ x1 x2 x3 : ℝ, ((x1 : ℝ) : AddCircle N) ∈ interior (Enorm N ε w) →
      ((x2 : ℝ) : AddCircle N) ∈ interior (Enorm N ε w) →
      ((x3 : ℝ) : AddCircle N) ∈ interior (Enorm N ε w) →
      ((x1 + x2 + x3 : ℝ) : AddCircle N) ≠ 0 := fun x1 x2 x3 h1 h2 h3 h => by
    apply hav
    rw [← h, AddCircle.coe_add, AddCircle.coe_add]
    exact Set.add_mem_add (Set.add_mem_add h1 h2) h3
  have i0 := oarc_sub_int (Enorm_arc0 (N := N) ε w)
  have i1 := oarc_sub_int (Enorm_arc1 (N := N) ε w)
  have i2 := oarc_sub_int (Enorm_arc2 (N := N) ε w)
  have h4 : ((4 : ℝ) : AddCircle N) = 0 := by rw [← hN4]; exact AddCircle.coe_period N
  have h8 : ((8 : ℝ) : AddCircle N) = 0 := by
    rw [show (8 : ℝ) = 4 + 4 by norm_num, AddCircle.coe_add, h4, add_zero]
  have hm4 : ((-4 : ℝ) : AddCircle N) = 0 := by rw [AddCircle.coe_neg, h4, neg_zero]
  have w0 := hw 0
  have w1 := hw 1
  have w2 := hw 2
  refine ⟨fun he => ⟨?_, ?_⟩, fun he => ?_⟩
  · by_contra hc; push_neg at hc
    have hm := i1 (mem_oarc_of (x := 1 + 1 / 3) (by rw [he]; norm_num) (by rw [he]; linarith))
    exact pts _ _ _ hm hm hm (by rw [show (1 + 1 / 3 + (1 + 1 / 3) + (1 + 1 / 3) : ℝ) = 4 by norm_num, h4])
  · by_contra hc; push_neg at hc
    have hm := i2 (mem_oarc_of (x := 2 + 2 / 3) (by rw [he]; norm_num) (by rw [he]; linarith))
    exact pts _ _ _ hm hm hm (by rw [show (2 + 2 / 3 + (2 + 2 / 3) + (2 + 2 / 3) : ℝ) = 8 by norm_num, h8])
  · have a1 : 2 * w 0 + w 1 ≤ 1 := by
      by_contra hc; push_neg at hc
      set t := 1 / (2 * w 0 + w 1)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; exact hc
      have ht : 2 * (w 0 * t) + w 1 * t = 1 := by
        simp only [t]; field_simp
      have m0 := i0 (mem_oarc_of (x := w 0 * t) (by positivity) (by nlinarith))
      have m1 := i1 (mem_oarc_of (x := -1 + w 1 * t) (by rw [he]; nlinarith) (by rw [he]; nlinarith))
      exact pts _ _ _ m0 m0 m1 (by
        rw [show w 0 * t + w 0 * t + (-1 + w 1 * t) = 0 by linarith, AddCircle.coe_zero])
    have a2 : w 1 + 2 * w 2 ≤ 1 := by
      by_contra hc; push_neg at hc
      set t := 1 / (w 1 + 2 * w 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; exact hc
      have ht : w 1 * t + 2 * (w 2 * t) = 1 := by
        simp only [t]; field_simp
      have m1 := i1 (mem_oarc_of (x := -1 + w 1 * t) (by rw [he]; nlinarith) (by rw [he]; nlinarith))
      have m2 := i2 (mem_oarc_of (x := -2 + w 2 * t) (by rw [he]; nlinarith) (by rw [he]; nlinarith))
      exact pts _ _ _ m1 m2 m2 (by
        rw [show -1 + w 1 * t + (-2 + w 2 * t) + (-2 + w 2 * t) = -4 by linarith, hm4])
    constructor <;> linarith

/-! ### Lemma traceD -/

lemma coe_four_mul_int (hN4 : N = 4) (m : ℤ) : ((4 * (m : ℝ) : ℝ) : AddCircle N) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]; exact ⟨m, by rw [zsmul_eq_mul, hN4]; ring⟩

lemma four_smul_E (hN4 : N = 4) {ε : ℝ} {w : Fin 3 → ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw : ∀ k, w k ≤ 1 / 2) {s : AddCircle N} (hs : s ∈ Enorm N ε w) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 / 2 ∧ 4 • s = ((4 * y : ℝ) : AddCircle N) := by
  have key : ∀ (m : ℤ) (c : ℝ), c = m → ∀ k : Fin 3, s ∈ arc N c (w k) →
      ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 / 2 ∧ 4 • s = ((4 * y : ℝ) : AddCircle N) := by
    rintro m c rfl k ⟨z, hz, rfl⟩
    refine ⟨z - m, by linarith [hz.1], by linarith [hz.2, hw k], ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, show ((4 : ℕ) : ℝ) * z = 4 * (z - m) + 4 * (m : ℝ) by
      push_cast; ring, AddCircle.coe_add, coe_four_mul_int hN4, add_zero]
  rcases hs with (h | h) | h
  · exact key 0 0 (by simp) 0 h
  · rcases hε with rfl | rfl
    · exact key 1 1 (by simp) 1 h
    · exact key (-1) (-1) (by simp) 1 h
  · rcases hε with rfl | rfl
    · exact key 2 (2 * 1) (by norm_num) 2 h
    · exact key (-2) (2 * -1) (by norm_num) 2 h

/-- `w* > 1/2`: otherwise every core, dilated by `4`, lies in a half circle -/
theorem wstar (M : CircleModel F) (hα : M.α = 1 / 4) (hS : NoSemicircles M) (refl : Bool)
    (u : Fin 3 → AddCircle M.N) (ε : ℝ) (w : Fin 3 → ℝ) (hε : ε = 1 ∨ ε = -1)
    (hA : ∀ i, M.A i = u i +ᵥ (if refl then -Enorm M.N ε w else Enorm M.N ε w)) :
    1 / 2 < w 0 ∨ 1 / 2 < w 1 ∨ 1 / 2 < w 2 := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hN4 := N_eq_four M hα
  by_contra hc
  push_neg at hc
  have hw : ∀ k, w k ≤ 1 / 2 := fun k => by
    fin_cases k
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
  apply hS 4 (by norm_num)
  intro i
  obtain ⟨ur, hur⟩ := QuotientAddGroup.mk_surjective (u i)
  have hur' : ((ur : ℝ) : AddCircle M.N) = u i := hur
  cases refl
  · refine ⟨4 * ur, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hA i] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨y, hy0, hy1, hy⟩ := four_smul_E hN4 hε hw hs
    refine ⟨4 * ur + 4 * y, ⟨by linarith, by rw [hN4]; linarith⟩, ?_⟩
    show _ = (4 : ℕ) • (u i + s)
    rw [smul_add, hy, ← hur', ← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul]
    push_cast; ring_nf
  · refine ⟨4 * ur - 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hA i] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    simp only [↓reduceIte] at hs
    obtain ⟨y, hy0, hy1, hy⟩ := four_smul_E hN4 hε hw (Set.mem_neg.1 hs)
    refine ⟨4 * ur - 4 * y, ⟨by linarith, by rw [hN4]; linarith⟩, ?_⟩
    show _ = (4 : ℕ) • (u i + s)
    rw [smul_add, show (4 : ℕ) • s = -((4 : ℕ) • -s) by rw [smul_neg, neg_neg], hy, ← hur',
      ← AddCircle.coe_nsmul, ← AddCircle.coe_neg, ← AddCircle.coe_add, nsmul_eq_mul]
    push_cast; ring_nf

lemma sum2 {a b la lb x : ℝ} (hla : 0 < la) (hlb : 0 < lb) (h1 : a + b < x)
    (h2 : x < a + b + la + lb) : ((x : ℝ) : AddCircle N) ∈ oarc N a la + oarc N b lb := by
  set t := (x - a - b) / (la + lb)
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hx : x = (a + la * t) + (b + lb * t) := by
    simp only [t]; field_simp; ring
  rw [hx, AddCircle.coe_add]
  exact Set.add_mem_add (mem_oarc_of (by nlinarith) (by nlinarith))
    (mem_oarc_of (by nlinarith) (by nlinarith))

/-- **Lemma traceD**: every point outside `−E` is a sum of two interior points of `E` -/
theorem cover_negE (hN4 : N = 4) (ε : ℝ) (w : Fin 3 → ℝ) (hε : ε = 1 ∨ ε = -1) (hw : ∀ k, 0 < w k)
    (hsum : w 0 + w 1 + w 2 = 1) (hw1 : ε = 1 → 3 * w 1 ≤ 1 ∧ 3 * w 2 ≤ 2)
    (hw2 : ε = -1 → w 0 = w 2 ∧ 2 * w 0 + w 1 = 1) (hstar : 1 / 2 < w 0 ∨ 1 / 2 < w 1 ∨ 1 / 2 < w 2) :
    ∀ v : AddCircle N, v ∉ -Enorm N ε w → v ∈ interior (Enorm N ε w) + interior (Enorm N ε w) := by
  intro v hv
  obtain ⟨x0, rfl⟩ := QuotientAddGroup.mk_surjective v
  have hx := coe_toIcoMod hN.out 0 x0
  have hxI := toIcoMod_mem_Ico hN.out 0 x0
  set x := toIcoMod hN.out 0 x0
  rw [hN4, zero_add] at hxI
  change ((x0 : ℝ) : AddCircle N) ∉ _ at hv
  change ((x0 : ℝ) : AddCircle N) ∈ _
  rw [← hx] at hv ⊢
  have i0 := oarc_sub_int (Enorm_arc0 (N := N) ε w)
  have i1 := oarc_sub_int (Enorm_arc1 (N := N) ε w)
  have i2 := oarc_sub_int (Enorm_arc2 (N := N) ε w)
  have h4 : ((4 : ℝ) : AddCircle N) = 0 := by rw [← hN4]; exact AddCircle.coe_period N
  have inS : ∀ {a b la lb : ℝ} (x' : ℝ), oarc N a la ⊆ interior (Enorm N ε w) →
      oarc N b lb ⊆ interior (Enorm N ε w) → 0 < la → 0 < lb → a + b < x' →
      x' < a + b + la + lb → ((x' : ℝ) : AddCircle N) = ((x : ℝ) : AddCircle N) →
      ((x : ℝ) : AddCircle N) ∈ interior (Enorm N ε w) + interior (Enorm N ε w) :=
    fun x' ha hb hla hlb h1 h2 he => by
      rw [← he]; exact Set.add_subset_add ha hb (sum2 hla hlb h1 h2)
  have inNeg : ∀ {c ℓ : ℝ} (z : ℝ), arc N c ℓ ⊆ Enorm N ε w → c ≤ z → z ≤ c + ℓ →
      ((z : ℝ) : AddCircle N) = ((-x : ℝ) : AddCircle N) → False :=
    fun z hE h1 h2 he => hv (Set.mem_neg.2 (by rw [← AddCircle.coe_neg, ← he]; exact hE ⟨z, ⟨h1, h2⟩, rfl⟩))
  have sh : ∀ d : ℝ, ((d : ℝ) : AddCircle N) = 0 → ∀ y : ℝ,
      ((y + d : ℝ) : AddCircle N) = ((y : ℝ) : AddCircle N) := fun d hd y => by
    rw [AddCircle.coe_add, hd, add_zero]
  have hm4 : ((-4 : ℝ) : AddCircle N) = 0 := by rw [AddCircle.coe_neg, h4, neg_zero]
  have w0 := hw 0
  have w1 := hw 1
  have w2 := hw 2
  have hx1 := hxI.1
  have hx2 := hxI.2
  rcases hε with he | he
  · obtain ⟨a1, a2⟩ := hw1 he
    subst he
    have hs' : 1 / 2 < w 0 ∨ 1 / 2 < w 2 := by
      rcases hstar with h | h | h
      · exact Or.inl h
      · exfalso; linarith
      · exact Or.inr h
    rcases lt_or_ge x (2 - w 2) with c1 | c1
    · rcases eq_or_lt_of_le hx1 with c0 | c0
      · exact (inNeg (c := 0) (ℓ := w 0) 0 (Enorm_arc0 _ w) le_rfl (by linarith)
          (by rw [← c0, neg_zero])).elim
      rcases lt_or_ge x (2 * w 0) with c2 | c2
      · exact inS x i0 i0 w0 w0 (by linarith) (by linarith) rfl
      rcases lt_or_ge x (2 * w 2) with c3 | c3
      · exact inS (x + 4) i2 i2 w2 w2 (by linarith) (by linarith) (sh 4 h4 x)
      · have : 1 < x := by rcases hs' with h | h <;> linarith
        exact inS x i0 i1 w0 w1 (by linarith) (by linarith) rfl
    rcases le_or_gt x 2 with c2 | c2
    · exact (inNeg (-x + 4) (Enorm_arc2 _ w) (by linarith) (by linarith)
        (by rw [add_comm, ← sub_eq_add_neg]; exact (sh (-4) hm4 _).symm.trans (by congr 1; ring))).elim
    rcases lt_or_ge x (3 - w 1) with c3 | c3
    · exact inS x i0 i2 w0 w2 (by linarith) (by linarith) rfl
    rcases le_or_gt x 3 with c4 | c4
    · exact (inNeg (-x + 4) (Enorm_arc1 _ w) (by linarith) (by linarith)
        (by rw [add_comm, ← sub_eq_add_neg]; exact (sh (-4) hm4 _).symm.trans (by congr 1; ring))).elim
    rcases lt_or_ge x (4 - w 0) with c5 | c5
    · exact inS x i1 i2 w1 w2 (by linarith) (by linarith) rfl
    · exact (inNeg (-x + 4) (Enorm_arc0 _ w) (by linarith) (by linarith)
        (by rw [add_comm, ← sub_eq_add_neg]; exact (sh (-4) hm4 _).symm.trans (by congr 1; ring))).elim
  · obtain ⟨a1, a2⟩ := hw2 he
    subst he
    have hw1' : 1 / 2 < w 1 := by
      rcases hstar with h | h | h
      · exfalso; linarith
      · exact h
      · exfalso; linarith
    rcases eq_or_lt_of_le hx1 with c0 | c0
    · exact (inNeg (c := 0) (ℓ := w 0) 0 (Enorm_arc0 _ w) le_rfl (by linarith)
        (by rw [← c0, neg_zero])).elim
    rcases lt_or_ge x (2 * w 0) with c1 | c1
    · exact inS x i0 i0 w0 w0 (by linarith) (by linarith) rfl
    rcases le_or_gt x 1 with c2 | c2
    · exact (inNeg (-x) (Enorm_arc1 _ w) (by linarith) (by linarith) rfl).elim
    rcases lt_or_ge x (2 - w 0) with c3 | c3
    · exact inS (x - 4) i1 i2 w1 w2 (by linarith) (by linarith)
        (by rw [sub_eq_add_neg]; exact sh (-4) hm4 x)
    rcases le_or_gt x 2 with c4 | c4
    · exact (inNeg (-x) (Enorm_arc2 _ w) (by linarith) (by linarith) rfl).elim
    rcases lt_or_ge x (2 + 2 * w 1) with c5 | c5
    · exact inS (x - 4) i1 i1 w1 w1 (by linarith) (by linarith)
        (by rw [sub_eq_add_neg]; exact sh (-4) hm4 x)
    rcases lt_or_ge x (4 - w 0) with c6 | c6
    · exact inS (x - 4) i0 i1 w0 w1 (by linarith) (by linarith)
        (by rw [sub_eq_add_neg]; exact sh (-4) hm4 x)
    · exact (inNeg (-x + 4) (Enorm_arc0 _ w) (by linarith) (by linarith)
        (by rw [add_comm, ← sub_eq_add_neg]; exact (sh (-4) hm4 _).symm.trans (by congr 1; ring))).elim

/-- **traces equal cores** (Lemma traceD) -/
theorem traces_eq (M : CircleModel F) (refl : Bool) (u : Fin 3 → AddCircle M.N) (ε : ℝ)
    (w : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0)
    (hA : ∀ i, M.A i = u i +ᵥ (if refl then -Enorm M.N ε w else Enorm M.N ε w))
    (hcov : ∀ v : AddCircle M.N, v ∉ -Enorm M.N ε w →
      v ∈ interior (Enorm M.N ε w) + interior (Enorm M.N ε w)) (i : Fin 3) : M.K i = M.A i := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  refine le_antisymm (fun x hx => ?_) (core_sub_trace M i)
  obtain ⟨j, k, hij, hjk, hik⟩ : ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hT := M.traceEq' i j k hij hjk hik
  have hsum3 : u i + u j + u k = 0 := by
    have := sum_fin3_perm' (f := u) hij hjk hik
    rw [Fin.sum_univ_three, hu] at this; exact this.symm
  by_contra hxA
  set v := x - u i
  -- `−v = s + s'` with `s` in the model set and `s'` in its interior
  obtain ⟨s, hs, s', hs', hss⟩ : ∃ s ∈ (if refl then -Enorm M.N ε w else Enorm M.N ε w),
      ∃ s' ∈ interior (if refl then -Enorm M.N ε w else Enorm M.N ε w), s + s' = -v := by
    cases refl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hv : -v ∉ -Enorm M.N ε w := fun h => hxA (by
        rw [hA i]; refine ⟨v, ?_, ?_⟩
        · simpa using h
        · show u i + v = x; simp [v])
      obtain ⟨a, ha, b, hb, hab⟩ := hcov (-v) hv
      exact ⟨a, interior_subset ha, b, hb, hab⟩
    · simp only [↓reduceIte]
      have hv : v ∉ -Enorm M.N ε w := fun h => hxA (by
        rw [hA i]; exact ⟨v, h, by show u i + v = x; simp [v]⟩)
      obtain ⟨a, ha, b, hb, hab⟩ := hcov v hv
      refine ⟨-a, by simpa using interior_subset ha, -b, ?_, by rw [← hab, neg_add]⟩
      rw [interior_neg']; simpa using hb
  have hmem : x + (u j + s) ∈ M.K i + M.A j :=
    Set.add_mem_add hx (by rw [hA j]; exact ⟨s, hs, rfl⟩)
  rw [hT] at hmem
  apply hmem
  have hint : u k + s' ∈ interior (M.A k) := by rw [hA k, interior_vadd]; exact ⟨s', hs', rfl⟩
  rw [Set.mem_neg]
  convert hint using 1
  have : s' = -v - s := by rw [← hss]; abel
  rw [this, ← sub_eq_zero, show -(x + (u j + s)) - (u k + (-v - s)) = -(u i + u j + u k) by
    simp only [v]; abel, hsum3, neg_zero]

end BridgePlan.Contact
