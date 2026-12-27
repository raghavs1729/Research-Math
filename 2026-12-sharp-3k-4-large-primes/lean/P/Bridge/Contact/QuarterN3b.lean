import P.Bridge.Contact.QuarterN3

/-!
# 7.1–7.3, Prop. n3, the case `j = 3` (paper w6-c7.tex)

`n = l = 3` and the components alternate. The dual data (roles of `Y` and `W` exchanged, `A`
reflected) shows that every gap of `W` contains exactly one component of `Y`. The low cells
`Y_x + [0, a]` and high cells `Y_x + [t, t + b]` lie in gaps `Lw x ≠ Hw x` of `W`; the contact
measures (right and left) form circulations on the graph of `Lw⁻¹ ∘ Hw`, which force every low cell
to fill its gap (so `a = 2/3`) and the high cells on the cycle to fill theirs (so `a = b`).
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

set_option linter.unusedSectionVars false

/-- a fixed-point-free self-map of a three-element set: a nonempty set it maps onto itself contains
the image of the square -/
theorem cyc3 : ∀ (φ : Fin 3 → Fin 3) (S : Fin 3 → Bool), (∀ x, φ x ≠ x) → (∃ x, S x = true) →
    (∀ x, S x = true → S (φ x) = true) → (∀ y, S y = true → ∃ x, S x = true ∧ φ x = y) →
    ∀ x, (∃ y, φ (φ y) = x) → S x = true := by decide

lemma cyc3' {m : ℕ} (hm : m = 3) (φ : Fin m → Fin m) (S : Fin m → Bool) (h0 : ∀ x, φ x ≠ x)
    (h1 : ∃ x, S x = true) (h2 : ∀ x, S x = true → S (φ x) = true)
    (h3 : ∀ y, S y = true → ∃ x, S x = true ∧ φ x = y) :
    ∀ x, (∃ y, φ (φ y) = x) → S x = true := by
  subst hm; exact cyc3 φ S h0 h1 h2 h3

/-- **the circulation lemma**: a contact measure whose `A`-component decides the gap through a
bijection `Lw` (long component) or a map `Hw` without coincidences (short component) puts positive
mass on every long contact and on the short contacts over the image of `(Lw⁻¹ ∘ Hw)²` -/
lemma flow_support {m : ℕ} (hm : m = 3) {κ T : Type*} [Fintype κ] [Fintype T] [DecidableEq κ]
    (lam : T → ℝ) (hlam : ∀ c, 0 ≤ lam c) (μ ν : ℝ) (hμ : 0 < μ)
    (pY : T → Fin m) (pW : T → κ) (long : T → Bool)
    (mY : ∀ x, ∑ c ∈ univ.filter (fun c => pY c = x), lam c = μ)
    (mW : ∀ r, ∑ c ∈ univ.filter (fun c => pW c = r), lam c = μ)
    (mL : ∑ c ∈ univ.filter (fun c => long c = true), lam c = ν)
    (mS : ∑ c ∈ univ.filter (fun c => long c = false), lam c = ν)
    (Lw : Fin m ≃ κ) (Hw : Fin m → κ) (hfix : ∀ x, Hw x ≠ Lw x)
    (link : ∀ c, pW c = if long c then Lw (pY c) else Hw (pY c)) :
    (∀ x, ∃ c, pY c = x ∧ long c = true ∧ 0 < lam c) ∧
    (∀ x, (∃ y, Lw.symm (Hw (Lw.symm (Hw y))) = x) → ∃ c, pY c = x ∧ long c = false ∧ 0 < lam c) := by
  classical
  set φ : Fin m → Fin m := fun x => Lw.symm (Hw x)
  have hφ : ∀ x, φ x ≠ x := fun x h => hfix x (by have := congrArg Lw h; simpa [φ] using this)
  set f : Fin m → ℝ := fun x => ∑ c ∈ univ.filter (fun c => pY c = x ∧ long c = false), lam c
  set g : Fin m → ℝ := fun x => ∑ c ∈ univ.filter (fun c => pY c = x ∧ long c = true), lam c
  have hf0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun c _ => hlam c
  have hfg : ∀ x, f x + g x = μ := fun x => by
    rw [← mY x, ← Finset.sum_filter_add_sum_filter_not (univ.filter fun c => pY c = x)
      (fun c => long c = false)]
    simp only [f, g, Finset.filter_filter, Bool.not_eq_false]
  -- totals
  have htot : ∑ c, lam c = m * μ := by
    rw [← Finset.sum_fiberwise univ pY lam]
    simp only [mY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htot' : ∑ c, lam c = 2 * ν := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun c => long c = true)]
    simp only [Bool.not_eq_true, mL, mS]; ring
  have hm3 : (m : ℝ) = 3 := by exact_mod_cast hm
  rw [hm3] at htot
  have hsumf : ∑ x, f x = ν := by
    rw [← mS, ← Finset.sum_fiberwise (univ.filter fun c => long c = false) pY lam]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [f, Finset.filter_filter]
    congr 1; ext c; simp [and_comm]
  -- the flow equation
  have hflow : ∀ y, f y = ∑ x ∈ univ.filter (fun x => φ x = y), f x := by
    intro y
    have hsplit : univ.filter (fun c => pW c = Lw y) =
        univ.filter (fun c => pY c = y ∧ long c = true) ∪
          univ.filter (fun c => φ (pY c) = y ∧ long c = false) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, link c]
      cases long c
      · simp only [Bool.false_eq_true, if_false, and_false, and_true, false_or, φ]
        constructor
        · intro h; rw [h]; simp
        · intro h; rw [← h]; simp
      · simp only [if_true, and_true, Bool.true_eq_false, and_false, or_false]
        exact Lw.injective.eq_iff
    have hdisj : Disjoint (univ.filter (fun c => pY c = y ∧ long c = true))
        (univ.filter (fun c => φ (pY c) = y ∧ long c = false)) := by
      rw [Finset.disjoint_filter]; intro c _ h1 h2; rw [h1.2] at h2; exact Bool.noConfusion h2.2
    have h1 := mW (Lw y)
    rw [hsplit, Finset.sum_union hdisj] at h1
    have h2 : ∑ c ∈ univ.filter (fun c => φ (pY c) = y ∧ long c = false), lam c =
        ∑ x ∈ univ.filter (fun x => φ x = y), f x := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := pY) (t := univ.filter (fun x => φ x = y))
        (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc.1)]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [f, Finset.filter_filter]
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨by rw [h']; exact hx, h⟩, h'⟩
    have := hfg y
    simp only [g] at this
    linarith
  have hmono : ∀ x, f x ≤ f (φ x) := fun x => by
    rw [hflow (φ x)]
    exact Finset.single_le_sum (fun x _ => hf0 x) (by simp)
  have hpos : ∀ {s : Finset T}, 0 < ∑ c ∈ s, lam c → ∃ c ∈ s, 0 < lam c := fun h => by
    by_contra hc; push_neg at hc
    exact absurd (Finset.sum_nonpos hc) (not_le.2 h)
  constructor
  · intro x
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ {x, φ x})
      (fun x _ _ => hf0 x)
    rw [Finset.sum_pair (hφ x).symm, hsumf] at hpair
    have hg : 0 < g x := by
      have := hmono x; have := hfg x; linarith
    obtain ⟨c, hc, hlc⟩ := hpos hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨c, hc.1, hc.2, hlc⟩
  · intro x hx
    have hS := cyc3' hm φ (fun x => decide (0 < f x)) hφ (by
        by_contra h; push_neg at h
        have : ∀ x, f x = 0 := fun x => le_antisymm (by simpa using h x) (hf0 x)
        have hs : ∑ x, f x = 0 := Finset.sum_eq_zero fun x _ => this x
        linarith)
      (fun x hx => by simp only [decide_eq_true_eq] at hx ⊢; linarith [hmono x])
      (fun y hy => by
        simp only [decide_eq_true_eq] at hy ⊢
        rw [hflow y] at hy
        by_contra hc
        refine absurd (Finset.sum_nonpos fun x hx => ?_) (not_le.2 hy)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_contra h; push_neg at h
        exact hc ⟨x, by simpa using h, hx⟩) x hx
    simp only [decide_eq_true_eq] at hS
    obtain ⟨c, hc, hlc⟩ := hpos hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨c, hc.1, hc.2, hlc⟩

variable {N : ℝ} [hN : Fact (0 < N)]

lemma Sorted.shift {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) (c : ℝ) :
    Sorted N m (fun k => s k + c) (fun k => e k + c) :=
  ⟨h.pos, fun k hk => by linarith [h.lt_se k hk],
    fun k hk => by linarith [h.lt_es k hk], by linarith [h.wrap]⟩

lemma snext_shift {m : ℕ} (s : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    snext N m (fun k => s k + c) k = snext N m s k + c := by
  unfold snext; split_ifs <;> ring

lemma sunion_shift {m : ℕ} (s e : ℕ → ℝ) (c : ℝ) :
    sunion N m (fun k => s k + c) (fun k => e k + c) = ((c : ℝ) : AddCircle N) +ᵥ sunion N m s e := by
  rw [sunion, sunion, Set.vadd_set_iUnion]
  refine iUnion_congr fun k => ?_
  rw [vadd_arc_coe]; congr 1 <;> ring

namespace N3D

variable (D : N3D N)

lemma dual_hA : ((D.a : ℝ) : AddCircle N) +ᵥ -D.A = arc N 0 D.a ∪ arc N (N + D.a - D.b - D.t) D.b := by
  rw [D.hA, union_neg, vadd_set_union, neg_arc, neg_arc, vadd_arc_coe, vadd_arc_coe]
  congr 1
  · congr 1; ring
  · apply arc_eq_of_coe_eq
    exact coe_eq_of_shift (d := -N) (by rw [AddCircle.coe_neg, AddCircle.coe_period, neg_zero])
      (by ring)

/-- **the dual data**: `Y` and `W` exchanged, `A` reflected and renormalized -/
noncomputable def dual : N3D N where
  A := ((D.a : ℝ) : AddCircle N) +ᵥ -D.A
  Y := ((-D.a : ℝ) : AddCircle N) +ᵥ D.W
  W := D.Y
  KY := ((-D.a : ℝ) : AddCircle N) +ᵥ D.KW
  KW := D.KY
  hN := D.hN
  a := D.a
  b := D.b
  t := N + D.a - D.b - D.t
  hb := D.hb
  hba := D.hba
  hab := D.hab
  ht1 := by linarith [D.ht2]
  ht2 := by linarith [D.ht1]
  hA := D.dual_hA
  n := D.l
  l := D.n
  sY := fun k => D.sW k + -D.a
  eY := fun k => D.eW k + -D.a
  sW := D.sY
  eW := D.eY
  hsY := D.hsW.shift (-D.a)
  hsW := D.hsY
  hY := by rw [sunion_shift, D.hW]
  hW := D.hY
  lenY := by simp only [add_sub_add_right_eq_sub]; exact D.lenW
  lenW := D.lenY
  n3 := D.l3
  l3 := D.n3
  R1 := by
    rw [vadd_add_vadd, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero, zero_vadd, add_comm,
      ← sub_eq_add_neg]
    exact D.R2
  R2 := by
    rw [sub_eq_add_neg, neg_vadd_set', neg_neg, ← AddCircle.coe_neg, add_vadd_comm, add_comm D.Y, D.R1,
      vadd_set_compl, interior_vadd]
  KYA := by
    rw [vadd_add_vadd, ← AddCircle.coe_add, neg_add_cancel, AddCircle.coe_zero, zero_vadd,
      ← sub_eq_add_neg]
    exact D.KWA
  KWA := by
    rw [sub_eq_add_neg, neg_vadd_set', neg_neg, ← AddCircle.coe_neg, add_vadd_comm, interior_vadd,
      ← vadd_set_compl]
    exact Set.vadd_set_mono D.KYA
  pair := by
    intro σ τ ℓ₁ ℓ₂ h ⟨h1, h2⟩
    refine D.pair τ (D.a + σ) ℓ₂ ℓ₁ (by linarith) ⟨h2, fun x hx => ?_⟩
    have := h1 ⟨x, hx, rfl⟩
    rw [← vadd_arc_coe]
    refine ⟨_, this, ?_⟩
    show ((D.a : ℝ) : AddCircle N) + (((-D.a : ℝ) : AddCircle N) + x) = x
    rw [AddCircle.coe_neg]; abel
  aper := D.aperY
  aperY := by
    intro s hs
    apply D.aper
    calc s +ᵥ D.W = ((D.a : ℝ) : AddCircle N) +ᵥ (s +ᵥ (((-D.a : ℝ) : AddCircle N) +ᵥ D.W)) := by
          rw [vadd_vadd, vadd_vadd, AddCircle.coe_neg]; congr 1; abel
      _ = D.W := by rw [hs, vadd_vadd, AddCircle.coe_neg, add_neg_cancel, zero_vadd]

lemma dual_n : D.dual.n = D.l := rfl
lemma dual_l : D.dual.l = D.n := rfl

lemma dual_g (r : Fin D.l) : D.dual.g r = D.gW r := by
  show snext N D.l (fun k => D.sW k + -D.a) r - (D.eW r + -D.a) = snext N D.l D.sW r - D.eW r
  rw [snext_shift]; ring

/-- if every gap contains a component and there are as many gaps as components, every gap
contains exactly one -/
lemma card_one (hj : D.j = D.n) (hnl : D.n = D.l) (q : Fin D.n) : (D.Fq q).card = 1 := by
  classical
  have hJ : D.Jset = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hj)
  have hge : ∀ q, 1 ≤ (D.Fq q).card := fun q => by
    have : q ∈ D.Jset := by rw [hJ]; exact Finset.mem_univ q
    simp only [Jset, Finset.mem_filter] at this
    exact Finset.card_pos.2 this.2
  by_contra hq
  have : ∑ q : Fin D.n, (fun _ => 1) q < ∑ q, (D.Fq q).card :=
    Finset.sum_lt_sum (fun q _ => hge q) ⟨q, Finset.mem_univ _, by have := hge q; omega⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  rw [D.sum_card_Fq] at this; omega

/-- in the case `j = 3`: `n = l = 3` -/
lemma j3_nl (hj : D.j = 3) : D.n = 3 ∧ D.l = 3 := by
  have hjn := D.j_le_n
  have hjl := D.j_le_l
  by_contra h
  have hlt : 2 * D.j < D.n + D.l := by omega
  have h1 := D.cost.2 hlt
  rw [hj] at h1; push_cast at h1
  have h7 : (7 : ℝ) ≤ D.n + D.l := by exact_mod_cast (by omega : 7 ≤ D.n + D.l)
  have : D.b ≤ ((D.n : ℝ) + D.l - 2 * 3) * D.b := by nlinarith [D.hb]
  linarith [D.hab, D.hba]

/-- the possible values of `j` -/
lemma j_eq_three : D.j = 3 := by
  have h1 := D.one_le_j
  have h2 := D.j_ne_one
  have h3 := D.j_ne_two
  have h4 := D.j_lt_four
  omega

end N3D

theorem cyc3b : ∀ (φ : Fin 3 → Fin 3), (∀ x, φ x ≠ x) →
    (∃ x, ∃ y, φ (φ y) = x) ∧ (∀ x, (∃ y, φ (φ y) = x) → ∃ y, φ (φ y) = φ x) ∧
    (∀ x, (∃ y, φ (φ y) = x) → ∃ x', (∃ y, φ (φ y) = x') ∧ φ x' = x) ∧
    (∀ x x', (∃ y, φ (φ y) = x) → (∃ y, φ (φ y) = x') → φ x = φ x' → x = x') := by decide

lemma cyc3b' {m : ℕ} (hm : m = 3) (φ : Fin m → Fin m) (h0 : ∀ x, φ x ≠ x) :
    (∃ x, ∃ y, φ (φ y) = x) ∧ (∀ x, (∃ y, φ (φ y) = x) → ∃ y, φ (φ y) = φ x) ∧
    (∀ x, (∃ y, φ (φ y) = x) → ∃ x', (∃ y, φ (φ y) = x') ∧ φ x' = x) ∧
    (∀ x x', (∃ y, φ (φ y) = x) → (∃ y, φ (φ y) = x') → φ x = φ x' → x = x') := by
  subst hm; exact cyc3b φ h0

/-- an arc inside an arc, with the same ends, has the same length -/
lemma fill_eq {σ z L G : ℝ} (hL : 0 ≤ L) (hG : G < N) (h : arc N σ L ⊆ arc N z G)
    (h1 : ((σ : ℝ) : AddCircle N) = z) (h2 : ((σ + L : ℝ) : AddCircle N) = ((z + G : ℝ) : AddCircle N)) :
    L = G := by
  obtain ⟨y, hy, he⟩ := start_mem_of_subset hN.out hL hG h
  have hy1 := hy.1
  have hy2 := hy.2
  have hyz : y = z := eq_of_coe_eq hN.out (he.trans h1) (by rw [abs_lt]; constructor <;> linarith)
  have h3 : ((z + L : ℝ) : AddCircle N) = ((z + G : ℝ) : AddCircle N) := by
    rw [← h2]; simp only [AddCircle.coe_add]; rw [h1]
  have := eq_of_coe_eq hN.out h3 (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- the common part of a contact measure -/
structure CM (D : N3D N) where
  T : Type
  [fin : Fintype T]
  lam : T → ℝ
  nonneg : ∀ c, 0 ≤ lam c
  μ : ℝ
  μW : ℝ
  ν : ℝ
  μpos : 0 < μ
  hμ : (D.n : ℝ) * μ = D.l * μW
  pY : T → Fin D.n
  pW : T → Fin D.l
  long : T → Bool
  mY : ∀ x, ∑ c ∈ univ.filter (fun c => pY c = x), lam c = μ
  mW : ∀ r, ∑ c ∈ univ.filter (fun c => pW c = r), lam c = μW
  mL : ∑ c ∈ univ.filter (fun c => long c = true), lam c = ν
  mS : ∑ c ∈ univ.filter (fun c => long c = false), lam c = ν

attribute [instance] CM.fin

/-- right contacts: the cell `A' + Y_x` ends where the gap `pW` of `W` ends -/
structure RC (D : N3D N) extends CM D where
  end_eq : ∀ c, ((D.eY (pY c) + (if long c then D.a else D.t + D.b) : ℝ) : AddCircle N) =
    ((snext N D.l D.sW (pW c) : ℝ) : AddCircle N)

/-- left contacts: the cell `A' + Y_x` starts where the gap `pW` of `W` starts -/
structure LC (D : N3D N) extends CM D where
  end_eq : ∀ c, ((D.sY (pY c) + (if long c then 0 else D.t) : ℝ) : AddCircle N) =
    ((D.eW (pW c) : ℝ) : AddCircle N)

namespace N3D

variable (D : N3D N)

/-- the length of `Y_x` -/
noncomputable def lY (x : Fin D.n) : ℝ := D.eY x - D.sY x

lemma lY_pos (x : Fin D.n) : 0 < D.lY x := by simp only [lY]; linarith [D.hsY.lt_se x x.2]

/-- the low cell `[0, a] + Y_x` and the high cell `[t, t + b] + Y_x` -/
noncomputable def lowc (x : Fin D.n) : Set (AddCircle N) := arc N (D.sY x) (D.a + D.lY x)
noncomputable def highc (x : Fin D.n) : Set (AddCircle N) := arc N (D.t + D.sY x) (D.b + D.lY x)

lemma Yx_sub (x : Fin D.n) : arc N (D.sY x) (D.lY x) ⊆ D.Y := by
  rw [D.hY]; exact subset_iUnion (fun k : Fin D.n => arc N (D.sY k) (D.eY k - D.sY k)) x

lemma lowc_sub (x : Fin D.n) : D.lowc x ⊆ ⋃ r : Fin D.l, arc N (D.eW r) (D.gW r) := by
  rw [← D.compl_intW, ← D.R1, lowc, show arc N (D.sY x) (D.a + D.lY x) =
    arc N (0 + D.sY x) (D.a + D.lY x) by rw [zero_add], ← arc_add_arc (by linarith [D.hb, D.hba])
    (D.lY_pos x).le]
  exact Set.add_subset_add (D.hA ▸ subset_union_left) (D.Yx_sub x)

lemma highc_sub (x : Fin D.n) : D.highc x ⊆ ⋃ r : Fin D.l, arc N (D.eW r) (D.gW r) := by
  rw [← D.compl_intW, ← D.R1, highc, ← arc_add_arc D.hb.le (D.lY_pos x).le]
  exact Set.add_subset_add (D.hA ▸ subset_union_right) (D.Yx_sub x)

lemma highc_gap (x : Fin D.n) : ∃ r : Fin D.l, D.highc x ⊆ arc N (D.eW r) (D.gW r) :=
  subset_one_of_preconnected (isPreconnected_arc _ _)
    ⟨_, mem_arc_self _ _ (by linarith [D.hb, D.lY_pos x])⟩ _ (fun r => isClosed_arc _ _) D.gapsW_dis
    (D.highc_sub x)

/-- the gap of `W` containing the high cell -/
noncomputable def Hw (x : Fin D.n) : Fin D.l := (D.highc_gap x).choose

lemma highc_in (x : Fin D.n) : D.highc x ⊆ arc N (D.eW (D.Hw x)) (D.gW (D.Hw x)) :=
  (D.highc_gap x).choose_spec

lemma gapW_eq {r r' : Fin D.l} {p : AddCircle N} (h1 : p ∈ arc N (D.eW r) (D.gW r))
    (h2 : p ∈ arc N (D.eW r') (D.gW r')) : r = r' := by
  by_contra h; exact Set.disjoint_left.1 (D.gapsW_dis h) h1 h2

/-- the gap of `W` containing the low cell: the gap of the dual data containing `Y_x` -/
noncomputable def Lw (x : Fin D.n) : Fin D.l := D.dual.gp x

lemma Lw_spec (x : Fin D.n) :
    arc N (D.sY x) (D.lY x) ⊆ arc N (D.eW (D.Lw x) + -D.a) (D.gW (D.Lw x)) := by
  have h : arc N (D.sY x) (D.eY x - D.sY x) ⊆ arc N (D.eW (D.Lw x) + -D.a)
      (snext N D.l (fun k => D.sW k + -D.a) (D.Lw x) - (D.eW (D.Lw x) + -D.a)) := D.dual.gp_spec x
  rw [snext_shift] at h
  convert h using 2
  show snext N D.l D.sW (D.Lw x) - D.eW (D.Lw x) = _; ring
  rfl

lemma lowc_in (x : Fin D.n) : D.lowc x ⊆ arc N (D.eW (D.Lw x)) (D.gW (D.Lw x)) := by
  obtain ⟨r', hr'⟩ := subset_one_of_preconnected (isPreconnected_arc _ _)
    ⟨_, mem_arc_self _ _ (by linarith [D.hb, D.hba, D.lY_pos x])⟩ _ (fun r => isClosed_arc _ _)
    D.gapsW_dis (D.lowc_sub x)
  suffices h : r' = D.Lw x by rw [← h]; exact hr'
  obtain ⟨y, hy, he⟩ := D.Lw_spec x (mem_arc_self _ _ (D.lY_pos x).le)
  have hy1 := hy.1
  have hy2 := hy.2
  refine D.gapW_eq (p := ((D.sY x + D.a : ℝ) : AddCircle N)) (hr' ⟨D.sY x + D.a, ⟨by linarith [D.hb,
    D.hba], by linarith [D.hb, D.hba, D.lY_pos x]⟩, rfl⟩) ⟨y + D.a, ⟨by linarith, by linarith⟩, ?_⟩
  simp only [AddCircle.coe_add] at he ⊢; rw [he]

end N3D

namespace N3D

variable (D : N3D N)

lemma Lw_inj (hn : D.n = 3) (hl : D.l = 3) : Function.Injective D.Lw := by
  intro x x' h
  have hj' : D.dual.j = D.dual.n := by rw [D.dual.j_eq_three, dual_n, hl]
  have h1 := D.dual.card_one hj' (by rw [dual_n, dual_l, hn, hl]) (D.Lw x)
  have hx : x ∈ D.dual.Fq (D.Lw x) := D.dual.mem_Fq.2 rfl
  have hx' : x' ∈ D.dual.Fq (D.Lw x) := D.dual.mem_Fq.2 h.symm
  exact Finset.card_le_one.1 h1.le x hx x' hx'

lemma Lw_bij (hn : D.n = 3) (hl : D.l = 3) : Function.Bijective D.Lw :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨D.Lw_inj hn hl, by simp [hn, hl]⟩

lemma slack_nonneg (x : Fin D.n) : 0 ≤ D.gW (D.Lw x) - (D.a + D.lY x) := by
  have := len_le_of_sub (by linarith [D.hb, D.hba, D.lY_pos x])
    (by linarith [D.gW_le (D.Lw x), D.hN]) (D.lowc_in x)
  linarith

lemma sum_lY : ∑ x, D.lY x = 1 := D.lenY

lemma slack_le (hn : D.n = 3) (hl : D.l = 3) (x : Fin D.n) :
    D.gW (D.Lw x) - (D.a + D.lY x) ≤ D.b := by
  have hsum : ∑ x, (D.gW (D.Lw x) - (D.a + D.lY x)) = 2 - 3 * D.a := by
    rw [Finset.sum_sub_distrib, (D.Lw_bij hn hl).sum_comp D.gW, D.sum_gW, Finset.sum_add_distrib,
      D.sum_lY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hn, nsmul_eq_mul]
    push_cast; ring
  have := Finset.single_le_sum (fun x _ => D.slack_nonneg x) (Finset.mem_univ x)
  rw [hsum] at this
  linarith [D.hab, D.hba]

/-- the high cell is not in the gap of the low cell -/
lemma Hw_ne (hn : D.n = 3) (hl : D.l = 3) (x : Fin D.n) : D.Hw x ≠ D.Lw x := by
  intro h
  have hN4 := D.hN
  have hsl := D.slack_le hn hl x
  have hlow := D.lowc_in x
  have hhigh := D.highc_in x
  rw [h] at hhigh
  have hg := D.gW_le (D.Lw x)
  obtain ⟨y1, hy1, he1⟩ := start_mem_of_subset hN.out (by linarith [D.hb, D.hba, D.lY_pos x])
    (by linarith) hlow
  obtain ⟨y2, hy2, he2⟩ := start_mem_of_subset hN.out (by linarith [D.hb, D.lY_pos x])
    (by linarith) hhigh
  have hc : ((D.t : ℝ) : AddCircle N) = ((y2 - y1 : ℝ) : AddCircle N) := by
    rw [AddCircle.coe_sub, he1, he2, AddCircle.coe_add]; abel
  have a1 := hy1.1
  have a2 := hy1.2
  have a3 := hy2.1
  have a4 := hy2.2
  have := eq_of_coe_eq hN.out hc (by
    rw [abs_lt]; constructor <;> linarith [D.ht1, D.ht2, D.hb, D.hba])
  linarith [D.ht1]

lemma end_mem (r : Fin D.l) :
    ((snext N D.l D.sW r : ℝ) : AddCircle N) ∈ arc N (D.eW r) (D.gW r) :=
  ⟨D.eW r + D.gW r, ⟨by linarith [D.gW_pos r], le_refl _⟩, by congr 1; simp only [gW]; ring⟩

lemma rc_link (R : RC D) (c : R.T) :
    R.pW c = if R.long c then D.Lw (R.pY c) else D.Hw (R.pY c) := by
  have he := R.end_eq c
  have hx := D.lY_pos (R.pY c)
  cases hlc : R.long c
  · simp only [hlc, Bool.false_eq_true, ↓reduceIte] at he ⊢
    refine (D.gapW_eq (p := ((D.eY (R.pY c) + (D.t + D.b) : ℝ) : AddCircle N))
      (D.highc_in (R.pY c) ⟨D.t + D.sY (R.pY c) + (D.b + D.lY (R.pY c)),
        ⟨by linarith [D.hb], le_refl _⟩, ?_⟩) (by rw [he]; exact D.end_mem _)).symm
    congr 1; simp only [lY]; ring
  · simp only [hlc, ↓reduceIte] at he ⊢
    refine (D.gapW_eq (p := ((D.eY (R.pY c) + D.a : ℝ) : AddCircle N))
      (D.lowc_in (R.pY c) ⟨D.sY (R.pY c) + (D.a + D.lY (R.pY c)),
        ⟨by linarith [D.hb, D.hba], le_refl _⟩, ?_⟩) (by rw [he]; exact D.end_mem _)).symm
    congr 1; simp only [lY]; ring

lemma lc_link (L : LC D) (c : L.T) :
    L.pW c = if L.long c then D.Lw (L.pY c) else D.Hw (L.pY c) := by
  have he := L.end_eq c
  have hx := D.lY_pos (L.pY c)
  have hst : ((D.eW (L.pW c) : ℝ) : AddCircle N) ∈ arc N (D.eW (L.pW c)) (D.gW (L.pW c)) :=
    mem_arc_self _ _ (D.gW_pos _).le
  cases hlc : L.long c
  · simp only [hlc, Bool.false_eq_true, ↓reduceIte] at he ⊢
    exact (D.gapW_eq (p := ((D.sY (L.pY c) + D.t : ℝ) : AddCircle N))
      (D.highc_in (L.pY c) ⟨D.sY (L.pY c) + D.t, ⟨by linarith, by linarith [D.hb]⟩, rfl⟩)
      (by rw [he]; exact hst)).symm
  · simp only [hlc, ↓reduceIte] at he ⊢
    exact (D.gapW_eq (p := ((D.sY (L.pY c) + 0 : ℝ) : AddCircle N))
      (D.lowc_in (L.pY c) ⟨D.sY (L.pY c) + 0, ⟨by linarith, by linarith [D.hb, D.hba]⟩, rfl⟩)
      (by rw [he]; exact hst)).symm

/-- **Prop. n3, `j = 3`**, hence **Prop. n3**: data with right and left contact measures do not
exist -/
theorem false_of_contacts (R : RC D) (L : LC D) : False := by
  classical
  obtain ⟨hn, hl⟩ := D.j3_nl D.j_eq_three
  have hN4 := D.hN
  let LwE : Fin D.n ≃ Fin D.l := Equiv.ofBijective D.Lw (D.Lw_bij hn hl)
  have hfix : ∀ x, D.Hw x ≠ LwE x := fun x => D.Hw_ne hn hl x
  have eR : R.μW = R.μ := by
    have := R.hμ; rw [hn, hl] at this; push_cast at this; linarith
  have eL : L.μW = L.μ := by
    have := L.hμ; rw [hn, hl] at this; push_cast at this; linarith
  have fR := flow_support hn R.lam R.nonneg R.μ R.ν R.μpos R.pY R.pW R.long R.mY
    (fun r => (R.mW r).trans eR) R.mL R.mS LwE D.Hw hfix (fun c => D.rc_link R c)
  have fL := flow_support hn L.lam L.nonneg L.μ L.ν L.μpos L.pY L.pW L.long L.mY
    (fun r => (L.mW r).trans eL) L.mL L.mS LwE D.Hw hfix (fun c => D.lc_link L c)
  -- every low cell fills its gap
  have hlow : ∀ x, D.a + D.lY x = D.gW (D.Lw x) := by
    intro x
    obtain ⟨c, hc1, hc2, -⟩ := fR.1 x
    obtain ⟨c', hc1', hc2', -⟩ := fL.1 x
    have e1 := R.end_eq c
    have e2 := L.end_eq c'
    have k1 := D.rc_link R c
    have k2 := D.lc_link L c'
    rw [hc1, hc2] at e1 k1
    rw [hc1', hc2'] at e2 k2
    simp only [↓reduceIte] at e1 e2 k1 k2
    rw [k1] at e1
    rw [k2] at e2
    refine fill_eq (by linarith [D.hb, D.hba, D.lY_pos x]) (by linarith [D.gW_le (D.Lw x)])
      (D.lowc_in x) (by rw [← e2, add_zero]) ?_
    rw [show D.sY x + (D.a + D.lY x) = D.eY x + D.a by simp only [lY]; ring, e1]
    congr 1; simp only [gW]; ring
  have ha : D.a = 2 / 3 := by
    have := congrArg (fun f => ∑ x, f x) (funext hlow)
    simp only at this
    rw [Finset.sum_add_distrib, D.sum_lY, (D.Lw_bij hn hl).sum_comp D.gW, D.sum_gW, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hn, nsmul_eq_mul] at this
    push_cast at this; linarith
  -- the high cells over the cycle fill their gaps
  set φ : Fin D.n → Fin D.n := fun x => LwE.symm (D.Hw x)
  have hφ : ∀ x, φ x ≠ x := fun x h => hfix x (by
    have := congrArg LwE h; simpa [φ] using this)
  have hhigh : ∀ x, (∃ y, φ (φ y) = x) → D.b + D.lY x = D.a + D.lY (φ x) := by
    intro x hx
    obtain ⟨c, hc1, hc2, -⟩ := fR.2 x hx
    obtain ⟨c', hc1', hc2', -⟩ := fL.2 x hx
    have e1 := R.end_eq c
    have e2 := L.end_eq c'
    have k1 := D.rc_link R c
    have k2 := D.lc_link L c'
    rw [hc1, hc2] at e1 k1
    rw [hc1', hc2'] at e2 k2
    simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2 k1 k2
    rw [k1] at e1
    rw [k2] at e2
    have hHw : D.Hw x = D.Lw (φ x) := by
      show D.Hw x = LwE (LwE.symm (D.Hw x)); rw [Equiv.apply_symm_apply]
    have := fill_eq (by linarith [D.hb, D.lY_pos x]) (by linarith [D.gW_le (D.Hw x)])
      (D.highc_in x) (by rw [← e2, add_comm]) (by
        rw [show D.t + D.sY x + (D.b + D.lY x) = D.eY x + (D.t + D.b) by simp only [lY]; ring, e1]
        congr 1; simp only [gW]; ring)
    rw [this, hHw, ← hlow]
  obtain ⟨⟨x0, hx0⟩, -, hsurj, hinj⟩ := cyc3b' hn φ hφ
  set S := univ.filter (fun x => ∃ y, φ (φ y) = x)
  have hSφ : S.image φ = S := by
    ext x
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x', hx', rfl⟩; exact (cyc3b' hn φ hφ).2.1 x' hx'
    · intro hx; exact hsurj x hx
  have hsum : ∑ x ∈ S, (D.b + D.lY x) = ∑ x ∈ S, (D.a + D.lY (φ x)) :=
    Finset.sum_congr rfl fun x hx => hhigh x (Finset.mem_filter.1 hx).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_image (g := φ) (f := D.lY)
    (fun x hx x' hx' h => hinj x x' (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2 h), hSφ,
    Finset.sum_const, Finset.sum_const] at hsum
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨x0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
  have hb' : D.b = D.a := by
    have hc : (0 : ℝ) < S.card := by exact_mod_cast hcard
    simp only [nsmul_eq_mul] at hsum
    have : (S.card : ℝ) * (D.b - D.a) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  linarith [D.hab]

end N3D

end BridgePlan.Contact
