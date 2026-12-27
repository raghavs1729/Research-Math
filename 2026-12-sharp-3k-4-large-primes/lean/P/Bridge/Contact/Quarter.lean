import P.Bridge.Contact.Final

/-!
# 7.1–7.3 (`cnt_ne_two`), paper w6-c7.tex: helpers and Prop. l3

Prop. l3 (`n = 2`, `l = 3`), second half: once `B = A` (a core with two arcs), the three components
of `A + B`, a trace point outside the cores, the point `I`, and tripling. Stated on an abstract
structure `L3D` (closed sums, traces, (Q5) at `d = 3`, the pair bound at `h = 1`), which is
closed under translations and negation (the paper's "reversal").
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

set_option linter.unusedSectionVars false

variable {N : ℝ} [hN : Fact (0 < N)]

/-! ### arcs with explicit real positions -/

lemma coe_mem_arc_of {z σ ℓ : ℝ} (k : ℤ) (h1 : σ ≤ z + k * N) (h2 : z + k * N ≤ σ + ℓ) :
    ((z : ℝ) : AddCircle N) ∈ arc N σ ℓ :=
  ⟨z + k * N, ⟨h1, h2⟩, by
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
      add_zero]⟩

lemma arc_sub_arc {σ ℓ ρ L : ℝ} (k : ℤ) (h1 : ρ ≤ σ + k * N) (h2 : σ + k * N + ℓ ≤ ρ + L) :
    arc N σ ℓ ⊆ arc N ρ L := by
  rintro _ ⟨y, hy, rfl⟩
  exact coe_mem_arc_of k (by linarith [hy.1]) (by linarith [hy.2])

lemma not_mem_arc {z σ ℓ : ℝ} (h1 : σ + ℓ < z) (h2 : z < σ + N) :
    ((z : ℝ) : AddCircle N) ∉ arc N σ ℓ := by
  rintro ⟨y, hy, he⟩
  have := eq_of_coe_eq hN.out he (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
  linarith [hy.2]

lemma disjoint_arc_arc {σ ℓ σ' ℓ' : ℝ} (h0 : 0 ≤ ℓ) (h1 : σ + ℓ < σ') (h2 : σ' + ℓ' < σ + N) :
    Disjoint (arc N σ ℓ) (arc N σ' ℓ') := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
  have := eq_of_coe_eq hN.out he (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2])
  linarith [hy.2, hy'.1]

lemma vadd_arc_coe (w σ ℓ : ℝ) : ((w : ℝ) : AddCircle N) +ᵥ arc N σ ℓ = arc N (w + σ) ℓ :=
  (arc_eq_vadd (by rw [AddCircle.coe_add])).symm

/-- a moved arc inside an arc: the position of the mover -/
lemma mover_mem {w : AddCircle N} {σ ℓ τ g : ℝ} (hℓ : 0 ≤ ℓ) (hg : g < N)
    (h : w +ᵥ arc N σ ℓ ⊆ arc N τ g) : w ∈ arc N (τ - σ) (g - ℓ) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
  have h' : arc N (x + σ) ℓ ⊆ arc N τ g := by rw [← vadd_arc_coe]; exact h
  have := start_mem_of_subset hN.out hℓ hg h'
  obtain ⟨y, hy, he⟩ := this
  refine ⟨y - σ, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  rw [AddCircle.coe_sub, he, ← AddCircle.coe_sub]; congr 1; ring

lemma len_nonneg_of_mem_arc {w : AddCircle N} {σ ℓ : ℝ} (h : w ∈ arc N σ ℓ) : 0 ≤ ℓ := by
  obtain ⟨y, hy, -⟩ := h; linarith [hy.1, hy.2]

/-! ### the structure of Prop. l3, second half -/

/-- the data used in the second half of Prop. l3 -/
structure L3D (N : ℝ) where
  A : Set (AddCircle N)
  B : Set (AddCircle N)
  C : Set (AddCircle N)
  KA : Set (AddCircle N)
  KB : Set (AddCircle N)
  hN : N = 4
  sAB : A + B = (-(interior C))ᶜ
  sBC : B + C = (-(interior A))ᶜ
  kA : KA + B = A + B
  kB : KB + A = A + B
  AK : A ⊆ KA
  BK : B ⊆ KB
  Ccl : C ⊆ closure (interior C)
  semi3 : ¬ (InArc N (dil 3 A) 2 ∧ InArc N (dil 3 B) 2 ∧ InArc N (dil 3 C) 2)
  pair : ∀ σ τ ℓ₁ ℓ₂ : ℝ, ℓ₁ + ℓ₂ < N → ¬ (KA ⊆ arc N σ ℓ₁ ∧ KB ⊆ arc N τ ℓ₂)

lemma interior_vadd' (u : AddCircle N) (X : Set (AddCircle N)) :
    interior (u +ᵥ X) = u +ᵥ interior X := by
  rw [← Set.image_vadd, ← Set.image_vadd]
  exact ((Homeomorph.addLeft u).image_interior X).symm

lemma closure_vadd' (u : AddCircle N) (X : Set (AddCircle N)) :
    closure (u +ᵥ X) = u +ᵥ closure X := by
  rw [← Set.image_vadd, ← Set.image_vadd]
  exact ((Homeomorph.addLeft u).image_closure X).symm

lemma inArc_vadd {X : Set (AddCircle N)} {ℓ : ℝ} (u : AddCircle N) (k : ℕ)
    (h : InArc N (dil k X) ℓ) : InArc N (dil k (u +ᵥ X)) ℓ := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨c + k * e, ?_⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨y, hy, he⟩ := hc ⟨x, hx, rfl⟩
  refine ⟨y + k * e, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  simp only [vadd_eq_add, smul_add]
  rw [AddCircle.coe_add, he, ← nsmul_eq_mul, AddCircle.coe_nsmul]; simp only; abel

lemma inArc_neg {X : Set (AddCircle N)} {ℓ : ℝ} (k : ℕ) (h : InArc N (dil k X) ℓ) :
    InArc N (dil k (-X)) ℓ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨-(c + ℓ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := hc ⟨-x, hx, rfl⟩
  refine ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
  simp only at he ⊢
  rw [AddCircle.coe_neg, he, smul_neg, neg_neg]

lemma neg_vadd_set' (u : AddCircle N) (X : Set (AddCircle N)) : -(u +ᵥ X) = (-u) +ᵥ (-X) := by
  ext x
  simp only [Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
  rw [show -u + -x = -(u + x) by abel]

lemma vadd_compl' (u : AddCircle N) (X : Set (AddCircle N)) : u +ᵥ Xᶜ = (u +ᵥ X)ᶜ := by
  ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]

lemma mem_arc_of_add_mem {e σ ℓ : ℝ} {x : AddCircle N} (h : (e : AddCircle N) + x ∈ arc N σ ℓ) :
    x ∈ arc N (σ - e) ℓ := by
  obtain ⟨y, hy, he⟩ := h
  refine ⟨y - e, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  rw [AddCircle.coe_sub, he]; abel

namespace L3D

/-- translation by `u` of `A`, `KA`, by `v` of `B`, `KB`, by `−(u + v)` of `C` -/
def translate (D : L3D N) (u v : AddCircle N) : L3D N where
  A := u +ᵥ D.A
  B := v +ᵥ D.B
  C := (-(u + v)) +ᵥ D.C
  KA := u +ᵥ D.KA
  KB := v +ᵥ D.KB
  hN := D.hN
  sAB := by
    rw [vadd_add_vadd, D.sAB, interior_vadd', neg_vadd_set', neg_neg, vadd_compl']
  sBC := by
    rw [vadd_add_vadd, D.sBC, interior_vadd', neg_vadd_set', vadd_compl']
    congr 3; abel
  kA := by rw [vadd_add_vadd, vadd_add_vadd, D.kA]
  kB := by rw [vadd_add_vadd, vadd_add_vadd, D.kB, add_comm v u]
  AK := Set.vadd_set_mono D.AK
  BK := Set.vadd_set_mono D.BK
  Ccl := by rw [interior_vadd', closure_vadd']; exact Set.vadd_set_mono D.Ccl
  semi3 := fun ⟨h1, h2, h3⟩ => D.semi3 ⟨by have := inArc_vadd (-u) 3 h1; rwa [neg_vadd_vadd] at this,
    by have := inArc_vadd (-v) 3 h2; rwa [neg_vadd_vadd] at this,
    by have := inArc_vadd (u + v) 3 h3; rwa [vadd_neg_vadd] at this⟩
  pair := fun σ τ ℓ₁ ℓ₂ hl ⟨h1, h2⟩ => by
    obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact D.pair (σ - e) (τ - f) ℓ₁ ℓ₂ hl ⟨fun x hx => mem_arc_of_add_mem (h1 (Set.vadd_mem_vadd_set hx)),
      fun y hy => mem_arc_of_add_mem (h2 (Set.vadd_mem_vadd_set hy))⟩

/-- negation of everything -/
def neg (D : L3D N) : L3D N where
  A := -D.A
  B := -D.B
  C := -D.C
  KA := -D.KA
  KB := -D.KB
  hN := D.hN
  sAB := by rw [← neg_add, D.sAB, interior_neg', Set.compl_neg]
  sBC := by rw [← neg_add, D.sBC, interior_neg', Set.compl_neg]
  kA := by rw [← neg_add, ← neg_add, D.kA]
  kB := by rw [← neg_add, ← neg_add, D.kB]
  AK := Set.neg_subset_neg.2 D.AK
  BK := Set.neg_subset_neg.2 D.BK
  Ccl := by rw [interior_neg', closure_neg']; exact Set.neg_subset_neg.2 D.Ccl
  semi3 := fun ⟨h1, h2, h3⟩ => D.semi3 ⟨by simpa using inArc_neg 3 h1, by simpa using inArc_neg 3 h2,
    by simpa using inArc_neg 3 h3⟩
  pair := fun σ τ ℓ₁ ℓ₂ hl ⟨h1, h2⟩ => D.pair (-(σ + ℓ₁)) (-(τ + ℓ₂)) ℓ₁ ℓ₂ hl
    ⟨fun x hx => by rw [← neg_arc]; exact h1 (by simpa using hx),
     fun y hy => by rw [← neg_arc]; exact h2 (by simpa using hy)⟩

end L3D

/-- an arc moved by `w` inside a union of three pairwise disjoint closed arcs lies in one -/
lemma in_three {X : Set (AddCircle N)} (hX : IsPreconnected X) (hne : X.Nonempty)
    {G₀ G₁ G₂ : Set (AddCircle N)} (c₀ : IsClosed G₀) (c₁ : IsClosed G₁) (c₂ : IsClosed G₂)
    (d01 : Disjoint G₀ G₁) (d02 : Disjoint G₀ G₂) (d12 : Disjoint G₁ G₂) (h : X ⊆ G₀ ∪ G₁ ∪ G₂) :
    X ⊆ G₀ ∨ X ⊆ G₁ ∨ X ⊆ G₂ := by
  set G : Fin 3 → Set (AddCircle N) := ![G₀, G₁, G₂]
  obtain ⟨q, hq⟩ := subset_one_of_preconnected hX hne G
    (fun q => by fin_cases q <;> assumption)
    (fun q r hqr => by
      fin_cases q <;> fin_cases r <;> simp_all [G] <;>
        first | exact d01 | exact d02 | exact d12 | exact d01.symm | exact d02.symm | exact d12.symm)
    (fun x hx => by
      rcases h hx with (h | h) | h
      · exact mem_iUnion.2 ⟨0, h⟩
      · exact mem_iUnion.2 ⟨1, h⟩
      · exact mem_iUnion.2 ⟨2, h⟩)
  fin_cases q
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr hq)

lemma isPreconnected_vadd_arc (w : AddCircle N) (σ ℓ : ℝ) : IsPreconnected (w +ᵥ arc N σ ℓ) := by
  rw [← Set.image_vadd]
  exact (isPreconnected_arc σ ℓ).image _ (continuous_const_vadd w).continuousOn

lemma vadd_arc_nonempty (w : AddCircle N) (σ : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (w +ᵥ arc N σ ℓ).Nonempty := ⟨_, Set.vadd_mem_vadd_set (mem_arc_self σ ℓ hℓ)⟩

namespace L3D

/-- **Prop. l3, second half** (normalized: `A = B = [0, a] ∪ [t, t + b]`, `2a < t < 1 + a`) -/
theorem false_caseI (D : L3D N) {a b t : ℝ} (hb : 0 < b) (hba : b ≤ a) (hab : a + b = 1)
    (ht1 : 2 * a < t) (ht2 : t < 1 + a) (hA : D.A = arc N 0 a ∪ arc N t b) (hB : D.B = D.A) :
    False := by
  have hN4 := D.hN
  have ha2 : 1 / 2 ≤ a := by linarith
  set S := D.A + D.B with hSdef
  have hS : S = arc N 0 (2 * a) ∪ arc N t 1 ∪ arc N (2 * t) (2 * b) := by
    rw [hSdef, hB, hA, Set.union_add, Set.add_union, Set.add_union,
      arc_add_arc (by linarith) (by linarith), arc_add_arc (by linarith) (by linarith),
      arc_add_arc (by linarith) (by linarith), arc_add_arc (by linarith) (by linarith)]
    have e1 : arc N (0 + 0) (a + a) = arc N 0 (2 * a) := by congr 1 <;> ring
    have e2 : arc N (0 + t) (a + b) = arc N t 1 := by congr 1 <;> linarith
    have e3 : arc N (t + 0) (b + a) = arc N t 1 := by congr 1 <;> linarith
    have e4 : arc N (t + t) (b + b) = arc N (2 * t) (2 * b) := by congr 1 <;> ring
    rw [e1, e2, e3, e4]
    ext x; simp only [Set.mem_union]; tauto
  have c0 : IsClosed (arc N 0 (2 * a)) := isClosed_arc _ _
  have c1 : IsClosed (arc N t 1) := isClosed_arc _ _
  have c2 : IsClosed (arc N (2 * t) (2 * b)) := isClosed_arc _ _
  have d01 : Disjoint (arc N 0 (2 * a)) (arc N t 1) := disjoint_arc_arc (by linarith) (by linarith)
    (by linarith)
  have d02 : Disjoint (arc N 0 (2 * a)) (arc N (2 * t) (2 * b)) :=
    disjoint_arc_arc (by linarith) (by linarith) (by linarith)
  have d12 : Disjoint (arc N t 1) (arc N (2 * t) (2 * b)) :=
    disjoint_arc_arc (by linarith) (by linarith) (by linarith)
  have three : ∀ (w : AddCircle N) (σ ℓ : ℝ), 0 ≤ ℓ → w +ᵥ arc N σ ℓ ⊆ S →
      w +ᵥ arc N σ ℓ ⊆ arc N 0 (2 * a) ∨ w +ᵥ arc N σ ℓ ⊆ arc N t 1 ∨
        w +ᵥ arc N σ ℓ ⊆ arc N (2 * t) (2 * b) := fun w σ ℓ hℓ h =>
    in_three (isPreconnected_vadd_arc w σ ℓ) (vadd_arc_nonempty w σ hℓ) c0 c1 c2 d01 d02 d12
      (hS ▸ h)
  have hAsub : D.A ⊆ arc N 0 (t + b) := by
    rw [hA]
    exact union_subset (arc_mono_len (by linarith)) (arc_sub_arc 0 (by simp; linarith) (by simp))
  -- a trace point outside the cores
  obtain ⟨w, hwA, hwS⟩ : ∃ w, w ∉ D.A ∧ w +ᵥ D.A ⊆ S := by
    by_contra hno
    push_neg at hno
    refine D.pair 0 0 (t + b) (t + b) (by linarith) ⟨fun x hx => ?_, fun y hy => ?_⟩
    · by_cases hxA : x ∈ D.A
      · exact hAsub hxA
      · have : x +ᵥ D.A ⊆ S := by
          rintro _ ⟨z, hz, rfl⟩
          rw [hSdef, ← D.kA]
          exact Set.add_mem_add hx (hB ▸ hz)
        exact absurd this (hno x hxA)
    · by_cases hyA : y ∈ D.A
      · exact hAsub hyA
      · have : y +ᵥ D.A ⊆ S := by
          rintro _ ⟨z, hz, rfl⟩
          rw [hSdef, ← D.kB]
          exact Set.add_mem_add hy hz
        exact absurd this (hno y hyA)
  have h0 : w +ᵥ arc N 0 a ⊆ S :=
    (Set.vadd_set_mono (hA ▸ subset_union_left)).trans hwS
  have h1 : w +ᵥ arc N t b ⊆ S :=
    (Set.vadd_set_mono (hA ▸ subset_union_right)).trans hwS
  have inA0 : arc N 0 a ⊆ D.A := hA ▸ subset_union_left
  have inA1 : arc N t b ⊆ D.A := hA ▸ subset_union_right
  have hI1 : w ∈ arc N (2 * t) (2 * b - a) := by
    rcases three w 0 a (by linarith) h0 with h | h | h
    · have := mover_mem (by linarith) (by linarith) h
      rw [show (0 : ℝ) - 0 = 0 by ring, show 2 * a - a = a by ring] at this
      exact absurd (inA0 this) hwA
    · have := mover_mem (by linarith) (by linarith) h
      rw [show t - 0 = t by ring, show 1 - a = b by linarith] at this
      exact absurd (inA1 this) hwA
    · have := mover_mem (by linarith) (by linarith) h
      rwa [show 2 * t - 0 = 2 * t by ring] at this
  have hI2 : w ∈ arc N (-t) (2 * a - b) := by
    rcases three w t b (by linarith) h1 with h | h | h
    · have := mover_mem (by linarith) (by linarith) h
      rwa [show (0 : ℝ) - t = -t by ring] at this
    · have := mover_mem (by linarith) (by linarith) h
      rw [show t - t = 0 by ring, show 1 - b = a by linarith] at this
      exact absurd (inA0 this) hwA
    · have := mover_mem (by linarith) (by linarith) h
      rw [show 2 * t - t = t by ring, show 2 * b - b = b by ring] at this
      exact absurd (inA1 this) hwA
  have h2b : 0 ≤ 2 * b - a := len_nonneg_of_mem_arc hI1
  obtain ⟨x, hx, rfl⟩ := hI1
  obtain ⟨y, hy, hxy⟩ := hI2
  have hxy' : x = y + N := by
    refine eq_of_coe_eq hN.out ?_ (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero, hxy]
  set L := max (2 * t) (N - t)
  set R := min (2 * t + (2 * b - a)) (N - t + (2 * a - b))
  have hLx : L ≤ x := max_le hx.1 (by linarith [hy.1])
  have hxR : x ≤ R := le_min hx.2 (by linarith [hy.2])
  have hLR : L = R := by
    by_contra hne
    have hlt : L < R := lt_of_le_of_ne (hLx.trans hxR) hne
    have mem : ∀ z : ℝ, L < z → z < R →
        ((z : ℝ) : AddCircle N) +ᵥ D.A ⊆ S ∧ ((z : ℝ) : AddCircle N) ∉ D.A := by
      intro z hz1 hz2
      have z1 : 2 * t < z := lt_of_le_of_lt (le_max_left _ _) hz1
      have z2 : N - t < z := lt_of_le_of_lt (le_max_right _ _) hz1
      have z3 : z < 2 * t + (2 * b - a) := lt_of_lt_of_le hz2 (min_le_left _ _)
      have z4 : z < N - t + (2 * a - b) := lt_of_lt_of_le hz2 (min_le_right _ _)
      refine ⟨?_, ?_⟩
      · rw [hA, Set.vadd_set_union, hS, vadd_arc_coe, vadd_arc_coe]
        refine union_subset (fun p hp => Or.inr (arc_sub_arc 0 (by simp; linarith)
          (by simp; linarith) hp)) (fun p hp => Or.inl (Or.inl (arc_sub_arc (-1)
            (by push_cast; linarith) (by push_cast; linarith) hp)))
      · rw [hA]
        rintro (h | h)
        · exact not_mem_arc (by linarith) (by linarith) h
        · exact not_mem_arc (by linarith) (by linarith) h
    -- the open arc `−J`
    set U : Set (AddCircle N) := -(oarc N L (R - L))
    have hU : IsOpen U := (isOpen_oarc _ _).neg
    have hUne : U.Nonempty := ⟨-(((L + R) / 2 : ℝ) : AddCircle N), by
      simp only [U, Set.neg_mem_neg]; exact ⟨(L + R) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
    have hUv : ∀ v ∈ U, ∃ z : ℝ, L < z ∧ z < R ∧ v = -((z : ℝ) : AddCircle N) := by
      intro v hv
      obtain ⟨z, hz, he⟩ := (Set.mem_neg.1 hv)
      exact ⟨z, hz.1, by linarith [hz.2], by rw [he, neg_neg]⟩
    have hdisj : U ∩ (D.B + interior D.C) = ∅ := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hv hvBC
      obtain ⟨z, hz1, hz2, rfl⟩ := hUv v hv
      obtain ⟨bb, hbb, c, hc, he⟩ := hvBC
      have h1 := (mem z hz1 hz2).1 (Set.vadd_mem_vadd_set (hB ▸ hbb : bb ∈ D.A))
      rw [hSdef, D.sAB] at h1
      apply h1
      have he' : bb + c = -((z : ℝ) : AddCircle N) := he
      rw [vadd_eq_add, show ((z : ℝ) : AddCircle N) + bb = -c by
        rw [eq_neg_iff_add_eq_zero, add_assoc, he']; abel]
      exact Set.neg_mem_neg.2 hc
    have hsub : D.B + D.C ⊆ closure (D.B + interior D.C) := by
      rintro _ ⟨bb, hbb, c, hc, rfl⟩
      have h1 : bb +ᵥ closure (interior D.C) ⊆ closure (bb +ᵥ interior D.C) := by
        rw [closure_vadd']
      have h2 : bb +ᵥ interior D.C ⊆ D.B + interior D.C := by
        rintro _ ⟨c', hc', rfl⟩; exact Set.add_mem_add hbb hc'
      exact closure_mono h2 (h1 (Set.vadd_mem_vadd_set (D.Ccl hc)))
    obtain ⟨v, hv⟩ := hUne
    have hvBC : v ∈ D.B + D.C := by
      rw [D.sBC]
      obtain ⟨z, hz1, hz2, rfl⟩ := hUv v hv
      intro h'
      rw [Set.neg_mem_neg] at h'
      exact (mem z hz1 hz2).2 (interior_subset h')
    have := hU.inter_closure ⟨hv, hsub hvBC⟩
    rw [hdisj, closure_empty] at this
    exact this
  -- the endpoint relation
  have hLR' : max (2 * t) (N - t) = min (2 * t + (2 * b - a)) (N - t + (2 * a - b)) := hLR
  have hrel : 3 * t = 2 + 3 * a ∨ a = 2 / 3 := by
    rcases max_cases (2 * t) (N - t) with ⟨hm, -⟩ | ⟨hm, -⟩ <;>
      rcases min_cases (2 * t + (2 * b - a)) (N - t + (2 * a - b)) with ⟨hm', -⟩ | ⟨hm', -⟩
    · right; have : 2 * t = 2 * t + (2 * b - a) := by rw [hm, hm'] at hLR'; exact hLR'
      linarith
    · exfalso; have : 2 * t = N - t + (2 * a - b) := by rw [hm, hm'] at hLR'; exact hLR'
      linarith
    · left; have : N - t = 2 * t + (2 * b - a) := by rw [hm, hm'] at hLR'; exact hLR'
      linarith
    · exfalso; have : N - t = N - t + (2 * a - b) := by rw [hm, hm'] at hLR'; exact hLR'
      linarith
  -- the core `C` lies in the negated gaps of `S`
  set G := arc N (2 * a) (t - 2 * a) ∪ arc N (t + 1) (t - 1) ∪ arc N (2 * t + 2 * b) (N - 2 * t - 2 * b)
  have hGc : IsClosed G := ((isClosed_arc _ _).union (isClosed_arc _ _)).union (isClosed_arc _ _)
  have hSc : Sᶜ ⊆ G := by
    intro p hp
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective p
    set y' := toIcoMod hN.out 0 y
    have hy' : ((y' : ℝ) : AddCircle N) = (y : AddCircle N) := coe_toIcoMod hN.out 0 y
    have hm := toIcoMod_mem_Ico hN.out 0 y
    change ((y : ℝ) : AddCircle N) ∉ S at hp
    rw [← hy'] at hp ⊢
    rw [hS] at hp
    simp only [G, Set.mem_union]
    by_cases i1 : y' ≤ 2 * a
    · exact absurd (Or.inl (Or.inl (coe_mem_arc_of 0 (by simp; linarith [hm.1]) (by simp; linarith))))
        hp
    by_cases i2 : y' ≤ t
    · exact Or.inl (Or.inl (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith)))
    by_cases i3 : y' ≤ t + 1
    · exact absurd (Or.inl (Or.inr (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith)))) hp
    by_cases i4 : y' ≤ 2 * t
    · exact Or.inl (Or.inr (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith)))
    by_cases i5 : y' ≤ 2 * t + 2 * b
    · exact absurd (Or.inr (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith))) hp
    · exact Or.inr (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith [hm.2]))
  have hCG : ∀ c ∈ D.C, -c ∈ G := by
    have hint : interior D.C ⊆ -G := by
      intro c hc
      apply hSc
      intro h'
      rw [hSdef, D.sAB] at h'
      exact h' (Set.neg_mem_neg.2 hc)
    have h2 : closure (-G) ⊆ -G := by rw [closure_neg']; exact Set.neg_subset_neg.2 hGc.closure_subset
    exact fun c hc => h2 (closure_mono hint (D.Ccl hc))
  -- tripling
  have trip : ∀ {X : Set (AddCircle N)} {ρ : ℝ}, (∀ x ∈ X, 3 • x ∈ arc N ρ 2) → InArc N (dil 3 X) 2 :=
    fun {X ρ} h => ⟨ρ, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  have tripC : ∀ {ρ : ℝ}, (∀ g ∈ G, 3 • g ∈ arc N ρ 2) → InArc N (dil 3 D.C) 2 := by
    intro ρ h
    refine trip (ρ := -(ρ + 2)) fun c hc => ?_
    have := h _ (hCG c hc)
    rw [← neg_arc]
    rw [smul_neg] at this
    simpa using this
  have n3 : ∀ {g : AddCircle N} {σ ℓ ρ : ℝ} (k : ℤ), g ∈ arc N σ ℓ →
      ρ ≤ 3 * σ + k * N → 3 * σ + k * N + 3 * ℓ ≤ ρ + 2 → 3 • g ∈ arc N ρ 2 := by
    intro g σ ℓ ρ k hg h1 h2
    have := nsmul_mem_arc 3 hg
    push_cast at this
    exact arc_sub_arc k h1 h2 this
  apply D.semi3
  rcases hrel with h3 | ha3
  · -- `3t = 2 + 3a`
    have hA3 : ∀ x ∈ D.A, 3 • x ∈ arc N (3 * a - 2) 2 := by
      intro x hx
      rw [hA] at hx
      rcases hx with hx | hx
      · exact n3 0 hx (by simp; linarith) (by simp)
      · exact n3 (-1) hx (by push_cast; linarith) (by push_cast; linarith)
    refine ⟨trip hA3, trip (hB ▸ hA3), tripC (ρ := 2) fun g hg => ?_⟩
    rcases hg with (hg | hg) | hg
    · exact n3 0 hg (by simp; linarith) (by simp; linarith)
    · exact n3 (-1) hg (by push_cast; linarith) (by push_cast; linarith)
    · exact n3 (-2) hg (by push_cast; linarith) (by push_cast; linarith)
  · -- `a = 2/3`
    have hb3 : b = 1 / 3 := by linarith
    have hA3 : ∀ x ∈ D.A, 3 • x ∈ arc N 0 2 := by
      intro x hx
      rw [hA] at hx
      rcases hx with hx | hx
      · exact n3 0 hx (by simp) (by simp; linarith)
      · exact n3 (-1) hx (by push_cast; linarith) (by push_cast; linarith)
    refine ⟨trip hA3, trip (hB ▸ hA3), tripC (ρ := 2 * (3 * t - N) - 2) fun g hg => ?_⟩
    rcases hg with (hg | hg) | hg
    · exact n3 (-1) hg (by push_cast; linarith) (by push_cast; linarith)
    · exact n3 (-2) hg (by push_cast; linarith) (by push_cast; linarith)
    · exact n3 (-3) hg (by push_cast; linarith) (by push_cast; linarith)

end L3D

namespace L3D

/-- **Prop. l3, second half**, both positions of `t` (the second by reversal) -/
theorem false_norm (D : L3D N) {a b t : ℝ} (hb : 0 < b) (hba : b ≤ a) (hab : a + b = 1)
    (ht0 : a < t) (ht4 : t < N - b) (hA : D.A = arc N 0 a ∪ arc N t b) (hB : D.B = D.A)
    (d01 : Disjoint (arc N 0 (2 * a)) (arc N t 1))
    (d02 : Disjoint (arc N 0 (2 * a)) (arc N (2 * t) (2 * b))) : False := by
  have hN4 := D.hN
  have m0 : ∀ {ℓ : ℝ}, 0 ≤ ℓ → ((0 : ℝ) : AddCircle N) ∈ arc N 0 ℓ := fun h => mem_arc_self 0 _ h
  have h1 : 2 * a < t := by
    by_contra h; push_neg at h
    exact Set.disjoint_left.1 d01 (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith))
      (mem_arc_self t 1 zero_le_one)
  have h2 : t + 1 < N := by
    by_contra h; push_neg at h
    exact Set.disjoint_left.1 d01 (m0 (by linarith))
      (coe_mem_arc_of (k := 1) (z := 0) (by push_cast; linarith) (by push_cast; linarith))
  have h3 : t < 1 + a ∨ 2 + a < t := by
    by_contra h; push_neg at h
    obtain ⟨h31, h32⟩ := h
    by_cases h4 : 2 * t < N
    · exact Set.disjoint_left.1 d02 (m0 (by linarith))
        (coe_mem_arc_of (k := 1) (z := 0) (by push_cast; linarith) (by push_cast; linarith))
    · exact Set.disjoint_left.1 d02 (coe_mem_arc_of (z := 2 * t) (-1) (by push_cast; linarith)
        (by push_cast; linarith)) (mem_arc_self _ _ (by linarith))
  rcases h3 with h3 | h3
  · exact D.false_caseI hb hba hab h1 h3 hA hB
  · -- reversal
    set D' := D.neg.translate ((a : ℝ) : AddCircle N) ((a : ℝ) : AddCircle N)
    have hA' : D'.A = arc N 0 a ∪ arc N (N + a - b - t) b := by
      simp only [D', translate, neg, hA, Set.union_neg, neg_arc, Set.vadd_set_union, vadd_arc_coe]
      congr 1
      · congr 1; ring
      · exact arc_eq_of_coe_eq (by
          rw [show a + -(t + b) = N + a - b - t + (-1 : ℤ) * N by push_cast; ring,
            AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
            add_zero])
    have hB' : D'.B = D'.A := by simp only [D', translate, neg, hB]
    exact D'.false_caseI hb hba hab (by linarith) (by linarith) hA' hB'

end L3D

/-! ### Prop. l3, first half: the cells -/

lemma len_le_of_arc_subset {σ ℓ τ g : ℝ} (hℓ : 0 ≤ ℓ) (hg : g < N)
    (h : arc N σ ℓ ⊆ arc N τ g) : ℓ ≤ g := by
  have := len_nonneg_of_mem_arc (start_mem_of_subset hN.out hℓ hg h); linarith

/-- two cells of one row in a component of length `2a`: the column arcs would meet -/
lemma row_contra {α β β' a c c' z g : ℝ} (hc : 0 < c) (hc' : 0 < c') (hcc : c + c' = 1)
    (ha : a < 1) (ha0 : 0 ≤ a) (hg : g = 2 * a) (hgN : g < N)
    (h1 : arc N (α + β) (a + c) ⊆ arc N z g) (h2 : arc N (α + β') (a + c') ⊆ arc N z g)
    (hd : Disjoint (arc N β c) (arc N β' c')) : False := by
  obtain ⟨y1, hy1, e1⟩ := start_mem_of_subset hN.out (by linarith) hgN h1
  obtain ⟨y2, hy2, e2⟩ := start_mem_of_subset hN.out (by linarith) hgN h2
  have hb' : ((β' : ℝ) : AddCircle N) = ((β + (y2 - y1) : ℝ) : AddCircle N) := by
    simp only [AddCircle.coe_add, AddCircle.coe_sub] at e1 e2 ⊢
    rw [e1, e2]; abel
  rw [arc_eq_of_coe_eq hb'] at hd
  rcases le_or_gt 0 (y2 - y1) with hδ | hδ
  · exact Set.disjoint_left.1 hd (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith [hy1.1, hy2.2]))
      (mem_arc_self _ _ hc'.le)
  · exact Set.disjoint_left.1 hd (mem_arc_self _ _ hc.le)
      (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith [hy1.2, hy2.1]))

variable {F : FailSeq}

lemma sum_len_one (M : CircleModel F) (hα : M.α = 1 / 4) (i : Fin 3) {m : ℕ} {s e : ℕ → ℝ}
    (hs : Sorted M.N m s e) (hA : M.A i = sunion M.N m s e) :
    ∑ k : Fin m, (e k - s k) = 1 := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hv := vol_one M hα i
  rw [hA, hs.volume_sunion, ENNReal.ofReal_eq_one] at hv
  exact hv

lemma sunion_two {s e : ℕ → ℝ} : sunion N 2 s e = arc N (s 0) (e 0 - s 0) ∪ arc N (s 1) (e 1 - s 1) := by
  rw [sunion, iUnion_fin_two']; rfl

lemma coe_eq_of_shift {x y d : ℝ} (hd : ((d : ℝ) : AddCircle N) = 0) (h : x = y + d) :
    ((x : ℝ) : AddCircle N) = y := by rw [h, AddCircle.coe_add, hd, add_zero]

lemma coe_sub_eq_zero {x y : ℝ} (h : ((x : ℝ) : AddCircle N) = y) : ((x - y : ℝ) : AddCircle N) = 0 := by
  rw [AddCircle.coe_sub, h, sub_self]

lemma coe_two_mul_zero {d : ℝ} (h : ((d : ℝ) : AddCircle N) = 0) : ((2 * d : ℝ) : AddCircle N) = 0 := by
  rw [two_mul, AddCircle.coe_add, h, add_zero]

/-- the opposite case of the cells: `B = A + τ`, and the normalized shape -/
lemma l3_opp (M : CircleModel F) {i j : Fin 3} {α α' a1 a2 β β' : ℝ} (h1 : 0 < a1) (h2 : 0 < a2)
    (h12 : a1 + a2 = 1)
    (hpos : (α + a1 < α' ∧ α' + a2 < α + M.N) ∨ (α' + a2 < α ∧ α + a1 < α' + M.N))
    (hA : M.A i = arc M.N α a1 ∪ arc M.N α' a2) (hB : M.A j = arc M.N β a2 ∪ arc M.N β' a1)
    (hβ' : ((β' : ℝ) : AddCircle M.N) = ((α + β - α' : ℝ) : AddCircle M.N))
    (d1 : Disjoint (arc M.N (α + β) 1) (arc M.N (α + β') (2 * a1)))
    (d2 : Disjoint (arc M.N (α + β) 1) (arc M.N (α' + β) (2 * a2)))
    (d3 : Disjoint (arc M.N (α + β') (2 * a1)) (arc M.N (α' + β) (2 * a2))) :
    ∃ p a b t τ : ℝ, 0 < b ∧ b ≤ a ∧ a + b = 1 ∧ a < t ∧ t < M.N - b ∧
      M.A i = arc M.N p a ∪ arc M.N (p + t) b ∧ M.A j = ((τ : ℝ) : AddCircle M.N) +ᵥ M.A i ∧
      Disjoint (arc M.N (2 * p + τ) (2 * a)) (arc M.N (2 * p + t + τ) 1) ∧
      Disjoint (arc M.N (2 * p + τ) (2 * a)) (arc M.N (2 * p + 2 * t + τ) (2 * b)) := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  set τ := β - α'
  have hBτ : M.A j = ((τ : ℝ) : AddCircle M.N) +ᵥ M.A i := by
    rw [hB, hA, Set.vadd_set_union, vadd_arc_coe, vadd_arc_coe, Set.union_comm]
    congr 1
    · exact arc_eq_of_coe_eq (by rw [hβ']; congr 1; simp only [τ]; ring)
    · congr 1; simp only [τ]; ring
  have cN : ∀ x : ℝ, ((x + M.N : ℝ) : AddCircle M.N) = (x : AddCircle M.N) := fun x => by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have eβ' : ∀ c : ℝ, arc M.N (α + β') c = arc M.N (2 * α + τ) c := fun c =>
    arc_eq_of_coe_eq (by rw [AddCircle.coe_add, hβ', ← AddCircle.coe_add]; congr 1; simp only [τ]; ring)
  rcases le_total a2 a1 with ha | ha
  · -- `p = α`
    obtain ⟨t, ht1, ht2, htc⟩ : ∃ t : ℝ, a1 < t ∧ t < M.N - a2 ∧
        ((α + t : ℝ) : AddCircle M.N) = α' := by
      rcases hpos with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact ⟨α' - α, by linarith, by linarith, by congr 1; ring⟩
      · exact ⟨α' + M.N - α, by linarith, by linarith, by rw [← cN α']; congr 1; ring⟩
    refine ⟨α, a1, a2, t, τ, h2, ha, h12, ht1, ht2, ?_, hBτ, ?_, ?_⟩
    · rw [hA, arc_eq_of_coe_eq htc]
    · rw [← eβ']
      have : arc M.N (2 * α + t + τ) 1 = arc M.N (α + β) 1 := arc_eq_of_coe_eq
        (coe_eq_of_shift (coe_sub_eq_zero htc) (by simp only [τ]; ring))
      rw [this]; exact d1.symm
    · rw [← eβ']
      have hz := coe_sub_eq_zero htc
      have : arc M.N (2 * α + 2 * t + τ) (2 * a2) = arc M.N (α' + β) (2 * a2) := arc_eq_of_coe_eq
        (coe_eq_of_shift (d := 2 * (α + t - α')) (coe_two_mul_zero hz) (by simp only [τ]; ring))
      rw [this]; exact d3
  · -- `p = α'`
    obtain ⟨t, ht1, ht2, htc⟩ : ∃ t : ℝ, a2 < t ∧ t < M.N - a1 ∧
        ((α' + t : ℝ) : AddCircle M.N) = α := by
      rcases hpos with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact ⟨α + M.N - α', by linarith, by linarith, by rw [← cN α]; congr 1; ring⟩
      · exact ⟨α - α', by linarith, by linarith, by congr 1; ring⟩
    refine ⟨α', a2, a1, t, τ, h1, ha, by linarith, ht1, ht2, ?_, ?_, ?_, ?_⟩
    · rw [hA, arc_eq_of_coe_eq htc, Set.union_comm]
    · rw [hBτ, hA, Set.union_comm]
    · have e1 : arc M.N (2 * α' + τ) (2 * a2) = arc M.N (α' + β) (2 * a2) := by
        congr 1; simp only [τ]; ring
      have e2 : arc M.N (2 * α' + t + τ) 1 = arc M.N (α + β) 1 := arc_eq_of_coe_eq (by
        rw [show 2 * α' + t + τ = (α' + t) + β by simp only [τ]; ring, AddCircle.coe_add,
          htc, ← AddCircle.coe_add])
      rw [e1, e2]; exact d2.symm
    · have e1 : arc M.N (2 * α' + τ) (2 * a2) = arc M.N (α' + β) (2 * a2) := by
        congr 1; simp only [τ]; ring
      have e2 : arc M.N (2 * α' + 2 * t + τ) (2 * a1) = arc M.N (α + β') (2 * a1) := by
        rw [eβ']
        exact arc_eq_of_coe_eq (coe_eq_of_shift (d := 2 * (α' + t - α))
          (coe_two_mul_zero (coe_sub_eq_zero htc)) (by simp only [τ]; ring))
      rw [e1, e2]; exact d3.symm

lemma fin2_ne : ∀ r1 r2 : Fin 2, r1 ≠ r2 → (r1 = 0 ∧ r2 = 1) ∨ (r1 = 1 ∧ r2 = 0) := by decide

lemma fin3_rest : ∀ Q : Fin 3, ∃ q' q'' : Fin 3, q' ≠ Q ∧ q'' ≠ Q ∧ q'' ≠ q' := by decide

lemma fin3_all : ∀ Q q' q'' : Fin 3, q' ≠ Q → q'' ≠ Q → q'' ≠ q' → ∀ q, q = Q ∨ q = q' ∨ q = q'' := by
  decide

/-- **Prop. l3, first half**: the four cells in the three components of `A + B` force `B = A + τ`;
the normalized shape and the disjointness of the three components -/
theorem l3_shape (M : CircleModel F) (hα : M.α = 1 / 4) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (hi : M.cnt i = 2) (hj : M.cnt j = 2) (hk : M.cnt k = 3) :
    ∃ p a b t τ : ℝ, 0 < b ∧ b ≤ a ∧ a + b = 1 ∧ a < t ∧ t < M.N - b ∧
      M.A i = arc M.N p a ∪ arc M.N (p + t) b ∧ M.A j = ((τ : ℝ) : AddCircle M.N) +ᵥ M.A i ∧
      Disjoint (arc M.N (2 * p + τ) (2 * a)) (arc M.N (2 * p + t + τ) 1) ∧
      Disjoint (arc M.N (2 * p + τ) (2 * a)) (arc M.N (2 * p + 2 * t + τ) (2 * b)) := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hN4 := N_eq_four M hα
  obtain ⟨sA, eA, hsA, hA⟩ := core_sorted M i
  obtain ⟨sB, eB, hsB, hB⟩ := core_sorted M j
  obtain ⟨sC, eC, hsC, hC⟩ := core_sorted M k
  have lA := sum_len_one M hα i hsA hA
  have lB := sum_len_one M hα j hsB hB
  have lC := sum_len_one M hα k hsC hC
  rw [hi] at hsA hA lA
  rw [hj] at hsB hB lB
  rw [hk] at hsC hC lC
  set la : Fin 2 → ℝ := fun r => eA r - sA r with hla
  set lb : Fin 2 → ℝ := fun s => eB s - sB s with hlb
  have la1 : la 0 + la 1 = 1 := by rw [← lA, Fin.sum_univ_two]
  have lb1 : lb 0 + lb 1 = 1 := by rw [← lB, Fin.sum_univ_two]
  have la0 : ∀ r, 0 < la r := fun r => by simp only [la]; linarith [hsA.lt_se r r.2]
  have lb0 : ∀ s, 0 < lb s := fun s => by simp only [lb]; linarith [hsB.lt_se s s.2]
  have sum2 : ∀ (f : Fin 2 → ℝ) (r1 r2 : Fin 2), r1 ≠ r2 → f r1 + f r2 = f 0 + f 1 := by
    intro f r1 r2 h
    rcases fin2_ne r1 r2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ring
  set g : Fin 3 → ℝ := fun q => snext M.N 3 sC q - eC q with hgdef
  have hg : ∑ q, g q = 3 := by
    have := hsC.sum_gaps; rw [lC] at this; simp only [g]; rw [this, hN4]; norm_num
  have hg0 : ∀ q : Fin 3, 0 < g q := fun q => by simp only [g]; linarith [hsC.e_lt_snext q.2]
  have hgle : ∀ q : Fin 3, g q ≤ 3 := fun q => by
    rw [← hg]; exact Finset.single_le_sum (fun q _ => (hg0 q).le) (Finset.mem_univ q)
  set H : Fin 3 → Set (AddCircle M.N) := fun q => arc M.N (-(eC q + g q)) (g q) with hHdef
  have hHn : ∀ q : Fin 3, -(arc M.N (eC q) (g q)) = H q := fun q => neg_arc _ _
  have hsum : M.A i + M.A j = ⋃ q, H q := by
    rw [M.sumEq i j k hij hjk hik, hC, hsC.interior_sunion, ← Set.compl_neg, hsC.compl_sounion,
      Set.iUnion_neg]
    exact iUnion_congr fun q => hHn q
  have hHc : ∀ q, IsClosed (H q) := fun q => isClosed_arc _ _
  have hHd : Pairwise fun q r => Disjoint (H q) (H r) := fun q r hqr => by
    show Disjoint (H q) (H r)
    rw [← hHn, ← hHn, ← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
    exact (Set.disjoint_image_iff neg_injective).2 (hsC.gaps_sorted.disjoint_arcs hqr)
  have hHeq : ∀ {q q' : Fin 3} {v : AddCircle M.N}, v ∈ H q → v ∈ H q' → q = q' := by
    intro q q' v h h'
    by_contra hne; exact Set.disjoint_left.1 (hHd hne) h h'
  -- the cells
  set ℓ : Fin 2 × Fin 2 → ℝ := fun p => la p.1 + lb p.2 with hℓdef
  set cell : Fin 2 × Fin 2 → Set (AddCircle M.N) := fun p => arc M.N (sA p.1 + sB p.2) (ℓ p)
  have hℓ0 : ∀ p, 0 < ℓ p := fun p => by simp only [ℓ]; linarith [la0 p.1, lb0 p.2]
  have hℓ2 : ∀ p, ℓ p ≤ 2 := fun p => by
    have h1 : la p.1 ≤ 1 := by have := sum2 la p.1 (1 - p.1) (by omega); linarith [la0 (1 - p.1)]
    have h2 : lb p.2 ≤ 1 := by have := sum2 lb p.2 (1 - p.2) (by omega); linarith [lb0 (1 - p.2)]
    simp only [ℓ]; linarith
  have hcells : M.A i + M.A j = ⋃ p, cell p := by
    rw [hA, hB, sunion, sunion, Set.iUnion_add]
    simp_rw [Set.add_iUnion]
    ext v
    simp only [mem_iUnion]
    constructor
    · rintro ⟨r, s, hv⟩
      rw [arc_add_arc (la0 r).le (lb0 s).le] at hv
      exact ⟨(r, s), hv⟩
    · rintro ⟨⟨r, s⟩, hv⟩
      refine ⟨r, s, ?_⟩
      rw [arc_add_arc (la0 r).le (lb0 s).le]; exact hv
  have hcellsub : ∀ p, cell p ⊆ ⋃ q, H q := fun p => by
    rw [← hsum, hcells]; exact subset_iUnion cell p
  have comp : ∀ p, ∃ q, cell p ⊆ H q := fun p =>
    subset_one_of_preconnected (isPreconnected_arc _ _) ⟨_, mem_arc_self _ _ (hℓ0 p).le⟩ H hHc hHd
      (hcellsub p)
  choose cp hcp using comp
  have surj : ∀ q, ∃ p, cp p = q := by
    intro q
    have hz : ((-(eC q + g q) : ℝ) : AddCircle M.N) ∈ H q := mem_arc_self _ _ (hg0 q).le
    have : ((-(eC q + g q) : ℝ) : AddCircle M.N) ∈ ⋃ p, cell p := by
      rw [← hcells, hsum]; exact mem_iUnion.2 ⟨q, hz⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 this
    exact ⟨p, hHeq (hcp p hp) hz⟩
  have dcell : ∀ {p p' : Fin 2 × Fin 2}, cp p ≠ cp p' → Disjoint (cell p) (cell p') :=
    fun h => (hHd h).mono (hcp _) (hcp _)
  obtain ⟨p1, p2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt cp (by simp)
  obtain ⟨q', q'', h1, h2, h3⟩ := fin3_rest (cp p1)
  obtain ⟨x, hx⟩ := surj q'
  obtain ⟨y, hy⟩ := surj q''
  have dx1 : x ≠ p1 := fun e => h1 (by rw [← hx, e])
  have dx2 : x ≠ p2 := fun e => h1 (by rw [← hx, e, heq])
  have dy1 : y ≠ p1 := fun e => h2 (by rw [← hy, e])
  have dy2 : y ≠ p2 := fun e => h2 (by rw [← hy, e, heq])
  have dxy : y ≠ x := fun e => h3 (by rw [← hy, ← hx, e])
  have all4 : ∀ p, p = p1 ∨ p = p2 ∨ p = x ∨ p = y := by
    have n1 : p1 ∉ ({p2, x, y} : Finset (Fin 2 × Fin 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg; exact ⟨hne, dx1.symm, dy1.symm⟩
    have n2 : p2 ∉ ({x, y} : Finset (Fin 2 × Fin 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg; exact ⟨dx2.symm, dy2.symm⟩
    have hc : ({p1, p2, x, y} : Finset (Fin 2 × Fin 2)).card = 4 := by
      rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_pair dxy.symm]
    have hu := Finset.eq_univ_of_card _ (hc.trans (by simp))
    intro p
    have hp := Finset.mem_univ p
    rw [← hu] at hp
    simpa using hp
  have all3 := fin3_all (cp p1) q' q'' h1 h2 h3
  -- single components
  have single : ∀ {z : Fin 2 × Fin 2} {q : Fin 3}, cp z = q → (∀ p, cp p = q → p = z) →
      g q = ℓ z := by
    intro z q hz hu
    have k1 : cell z ⊆ H q := hz ▸ hcp z
    have k2 : H q ⊆ cell z := by
      intro v hv
      have : v ∈ ⋃ p, cell p := by rw [← hcells, hsum]; exact mem_iUnion.2 ⟨q, hv⟩
      obtain ⟨p, hp⟩ := mem_iUnion.1 this
      have := hHeq (hcp p hp) hv
      rw [hu p this] at hp; exact hp
    exact le_antisymm (len_le_of_arc_subset (hg0 q).le (by linarith [hℓ2 z]) k2)
      (len_le_of_arc_subset (hℓ0 z).le (by linarith [hgle q]) k1)
  have gq' : g q' = ℓ x := single hx fun p hp => by
    rcases all4 p with rfl | rfl | rfl | rfl
    · exact absurd hp.symm h1
    · exact absurd (heq ▸ hp).symm h1
    · rfl
    · exact absurd (hy ▸ hp) h3
  have gq'' : g q'' = ℓ y := single hy fun p hp => by
    rcases all4 p with rfl | rfl | rfl | rfl
    · exact absurd hp.symm h2
    · exact absurd (heq ▸ hp).symm h2
    · exact absurd (hx ▸ hp).symm h3
    · rfl
  have hgsum : g (cp p1) + g q' + g q'' = 3 := by
    have hu : (Finset.univ : Finset (Fin 3)) = {cp p1, q', q''} := by
      ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact all3 q
    have n1 : cp p1 ∉ ({q', q''} : Finset (Fin 3)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg; exact ⟨h1.symm, h2.symm⟩
    rw [← hg, hu, Finset.sum_insert n1, Finset.sum_pair h3.symm, add_assoc]
  have hℓsum : ℓ p1 + ℓ p2 + ℓ x + ℓ y = 4 := by
    have h4 : ∑ p, ℓ p = 4 := by
      rw [Fintype.sum_prod_type]
      simp only [ℓ, Fin.sum_univ_two]; linarith
    have hu : (Finset.univ : Finset (Fin 2 × Fin 2)) = {p1, p2, x, y} := by
      ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact all4 p
    have n1 : p1 ∉ ({p2, x, y} : Finset (Fin 2 × Fin 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg; exact ⟨hne, dx1.symm, dy1.symm⟩
    have n2 : p2 ∉ ({x, y} : Finset (Fin 2 × Fin 2)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; push_neg; exact ⟨dx2.symm, dy2.symm⟩
    rw [hu, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair dxy.symm] at h4
    linarith
  have hgQ : g (cp p1) = ℓ p1 + ℓ p2 - 1 := by linarith
  have c1 : cell p1 ⊆ H (cp p1) := hcp p1
  have c2 : cell p2 ⊆ H (cp p1) := heq ▸ hcp p2
  obtain ⟨r1, s1⟩ := p1
  obtain ⟨r2, s2⟩ := p2
  by_cases hr : r1 = r2
  · subst hr
    have hs : s1 ≠ s2 := fun e => hne (by rw [e])
    exfalso
    have hsb := sum2 lb s1 s2 hs
    have hla : la r1 < 1 := by have := sum2 la r1 (1 - r1) (by omega); linarith [la0 (1 - r1)]
    refine row_contra (α := sA r1) (β := sB s1) (β' := sB s2) (a := la r1) (c := lb s1) (c' := lb s2)
      (z := -(eC (cp (r1, s1)) + g (cp (r1, s1)))) (g := g (cp (r1, s1))) (lb0 s1) (lb0 s2) (by linarith) hla (la0 r1).le (by rw [hgQ]; simp only [ℓ]; linarith)
      (lt_of_le_of_lt (hgle _) (by rw [hN4]; norm_num)) c1 c2 ?_
    exact hsB.disjoint_arcs hs
  by_cases hs : s1 = s2
  · subst hs
    exfalso
    have hsa := sum2 la r1 r2 hr
    have hlb : lb s1 < 1 := by have := sum2 lb s1 (1 - s1) (by omega); linarith [lb0 (1 - s1)]
    refine row_contra (N := M.N) (α := sB s1) (β := sA r1) (β' := sA r2) (a := lb s1) (c := la r1) (c' := la r2)
      (z := -(eC (cp (r1, s1)) + g (cp (r1, s1)))) (g := g (cp (r1, s1))) (la0 r1) (la0 r2) (by linarith) hlb (lb0 s1).le (by rw [hgQ]; simp only [ℓ]; linarith)
      (lt_of_le_of_lt (hgle _) (by rw [hN4]; norm_num)) ?_ ?_ ?_
    · simpa only [cell, ℓ, add_comm] using c1
    · simpa only [cell, ℓ, add_comm] using c2
    · exact hsA.disjoint_arcs hr
  -- the opposite case
  have hsa := sum2 la r1 r2 hr
  have hsb := sum2 lb s1 s2 hs
  have hg1 : g (cp (r1, s1)) = 1 := by rw [hgQ]; simp only [ℓ]; linarith
  have e1 : ℓ (r1, s1) = 1 := le_antisymm (hg1 ▸ len_le_of_arc_subset (hℓ0 _).le (by linarith) c1)
    (by linarith [len_le_of_arc_subset (hℓ0 (r2, s2)).le (by linarith) c2, hg1])
  have e2 : ℓ (r2, s2) = 1 := by simp only [ℓ] at e1 ⊢; linarith
  have q1 : cell (r1, s1) = H (cp (r1, s1)) := by
    show arc M.N _ (ℓ (r1, s1)) = arc M.N _ (g (cp (r1, s1)))
    have c1' := c1
    simp only [cell, H] at c1'
    rw [e1, hg1] at c1' ⊢
    exact arc_eq_of_subset zero_le_one (by linarith) c1'
  have q2 : cell (r2, s2) = H (cp (r1, s1)) := by
    show arc M.N _ (ℓ (r2, s2)) = arc M.N _ (g (cp (r1, s1)))
    have c2' := c2
    simp only [cell, H] at c2'
    rw [e2, hg1] at c2' ⊢
    exact arc_eq_of_subset zero_le_one (by linarith) c2'
  have hst : ((sA r1 + sB s1 : ℝ) : AddCircle M.N) = ((sA r2 + sB s2 : ℝ) : AddCircle M.N) := by
    have h12 : cell (r1, s1) = cell (r2, s2) := q1.trans q2.symm
    simp only [cell] at h12
    rw [e1, e2] at h12
    exact arc_start_eq zero_le_one (by linarith) h12
  have hb1 : lb s1 = la r2 := by simp only [ℓ] at e1; linarith
  have hb2 : lb s2 = la r1 := by simp only [ℓ] at e2; linarith
  -- the other two cells
  have o1 : (r1, s2) = x ∨ (r1, s2) = y := by
    rcases all4 (r1, s2) with h | h | h | h
    · exact absurd (Prod.ext_iff.1 h).2 (Ne.symm hs)
    · exact absurd (Prod.ext_iff.1 h).1 hr
    · exact Or.inl h
    · exact Or.inr h
  have o2 : (r2, s1) = x ∨ (r2, s1) = y := by
    rcases all4 (r2, s1) with h | h | h | h
    · exact absurd (Prod.ext_iff.1 h).1 (Ne.symm hr)
    · exact absurd (Prod.ext_iff.1 h).2 hs
    · exact Or.inl h
    · exact Or.inr h
  have o12 : (r1, s2) ≠ (r2, s1) := fun h => hr (Prod.ext_iff.1 h).1
  have co1 : cp (r1, s2) ≠ cp (r1, s1) := by
    rcases o1 with h | h
    · rw [h, hx]; exact h1
    · rw [h, hy]; exact h2
  have co2 : cp (r2, s1) ≠ cp (r1, s1) := by
    rcases o2 with h | h
    · rw [h, hx]; exact h1
    · rw [h, hy]; exact h2
  have co12 : cp (r1, s2) ≠ cp (r2, s1) := by
    rcases o1 with h | h <;> rcases o2 with h' | h'
    · exact absurd (h.trans h'.symm) o12
    · rw [h, h', hx, hy]; exact h3.symm
    · rw [h, h', hx, hy]; exact h3
    · exact absurd (h.trans h'.symm) o12
  have d1 := dcell co1.symm
  have d2 := dcell co2.symm
  have d3 := dcell co12
  simp only [cell, ℓ, e1] at d1 d2 d3
  rw [show la r1 + lb s2 = 2 * la r1 by rw [hb2]; ring] at d1 d3
  rw [show la r2 + lb s1 = 2 * la r2 by rw [hb1]; ring] at d2 d3
  refine l3_opp M (la0 r1) (la0 r2) (by linarith) ?_ ?_ ?_ ?_ d1 d2 d3
  · have f1 : eA 0 < sA 1 := hsA.lt_es 0 (by norm_num)
    have f2 : eA 1 < sA 0 + M.N := hsA.wrap
    rcases fin2_ne r1 r2 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; simp only [la, Fin.isValue, Fin.val_zero, Fin.val_one]; constructor <;> linarith
    · right; simp only [la, Fin.isValue, Fin.val_zero, Fin.val_one]; constructor <;> linarith
  · rw [hA, sunion_two]
    rcases fin2_ne r1 r2 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Set.union_comm _ _
  · rw [hB, sunion_two]
    rcases fin2_ne s1 s2 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [lb] at hb1 hb2; rw [← hb1, ← hb2]; rfl
    · simp only [lb] at hb1 hb2; rw [← hb1, ← hb2]; exact Set.union_comm _ _
  · have : ((sB s2 : ℝ) : AddCircle M.N) = ((sA r1 + sB s1 : ℝ) : AddCircle M.N) - sA r2 := by
      rw [hst, AddCircle.coe_add]; abel
    rw [this, ← AddCircle.coe_sub]

lemma disjoint_vadd' {X Y : Set (AddCircle N)} (w : AddCircle N) (h : Disjoint X Y) :
    Disjoint (w +ᵥ X) (w +ᵥ Y) := by
  rw [← Set.image_vadd, ← Set.image_vadd]
  exact (Set.disjoint_image_iff (fun a b e => by simpa using e)).2 h

lemma fin3_cover : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ q, q = i ∨ q = j ∨ q = k := by decide

lemma core_sub_trace (M : CircleModel F) (i : Fin 3) : M.A i ⊆ M.K i := by
  rw [M.hA i, M.hK i]; exact Set.image_mono (Set.image_mono (M.coreSubTrace i))

lemma core_sub_closure_interior (M : CircleModel F) (i : Fin 3) :
    M.A i ⊆ closure (interior (M.A i)) := by
  obtain ⟨s, e, hs, hA⟩ := core_sorted M i
  rw [hA, hs.interior_sunion, closure_sounion hs]

/-- the trace pair bound at `h = 1` for the pair `(i, j)` (from (Q6)) -/
def PairOne (M : CircleModel F) (i j : Fin 3) : Prop :=
  ∀ σ τ ℓ₁ ℓ₂ : ℝ, ℓ₁ + ℓ₂ < M.N → ¬ (M.K i ⊆ arc M.N σ ℓ₁ ∧ M.K j ⊆ arc M.N τ ℓ₂)

/-- **Prop. l3**: at four, counts `2, 2, 3` are impossible -/
theorem l3_false (M : CircleModel F) (hα : M.α = 1 / 4) (hS : NoSemicircles M) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hi : M.cnt i = 2) (hj : M.cnt j = 2)
    (hk : M.cnt k = 3) (hP : PairOne M i j) : False := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hN4 := N_eq_four M hα
  obtain ⟨p, a, b, t, τ, hb, hba, hab, ht0, ht4, hA, hB, d1, d2⟩ :=
    l3_shape M hα hij hjk hik hi hj hk
  let D0 : L3D M.N :=
    { A := M.A i, B := M.A j, C := M.A k, KA := M.K i, KB := M.K j, hN := hN4
      sAB := M.sumEq i j k hij hjk hik
      sBC := M.sumEq j k i hjk hik.symm hij.symm
      kA := by rw [M.traceEq' i j k hij hjk hik, M.sumEq i j k hij hjk hik]
      kB := by rw [M.traceEq' j i k hij.symm hik hjk, M.sumEq i j k hij hjk hik]
      AK := core_sub_trace M i
      BK := core_sub_trace M j
      Ccl := core_sub_closure_interior M k
      semi3 := fun ⟨h1, h2, h3⟩ => hS 3 (by norm_num) fun q => by
        rw [show M.N / 2 = 2 by rw [hN4]; norm_num]
        rcases fin3_cover i j k hij hjk hik q with rfl | rfl | rfl
        exacts [h1, h2, h3]
      pair := hP }
  set D := D0.translate ((-p : ℝ) : AddCircle M.N) ((-p - τ : ℝ) : AddCircle M.N)
  have hA' : D.A = arc M.N 0 a ∪ arc M.N t b := by
    simp only [D, L3D.translate, D0, hA, Set.vadd_set_union, vadd_arc_coe]
    congr 2 <;> ring
  have hB' : D.B = D.A := by
    simp only [D, L3D.translate, D0, hB, vadd_vadd, ← AddCircle.coe_add]
    congr 2; ring
  have w : ∀ (σ ℓ : ℝ), ((-2 * p - τ : ℝ) : AddCircle M.N) +ᵥ arc M.N σ ℓ =
      arc M.N (-2 * p - τ + σ) ℓ := fun σ ℓ => vadd_arc_coe _ _ _
  have d01 := disjoint_vadd' ((-2 * p - τ : ℝ) : AddCircle M.N) d1
  have d02 := disjoint_vadd' ((-2 * p - τ : ℝ) : AddCircle M.N) d2
  rw [w, w] at d01 d02
  rw [show -2 * p - τ + (2 * p + τ) = 0 by ring, show -2 * p - τ + (2 * p + t + τ) = t by ring] at d01
  rw [show -2 * p - τ + (2 * p + τ) = 0 by ring,
    show -2 * p - τ + (2 * p + 2 * t + τ) = 2 * t by ring] at d02
  exact D.false_norm hb hba hab ht0 ht4 hA' hB' d01 d02

/-! ### Prop. l2: contacts and cells -/

/-- two families of nonempty preconnected closed pairwise disjoint sets with the same union match -/
lemma family_match {X : Type*} [TopologicalSpace X] {n n' : ℕ} (F : Fin n → Set X)
    (G : Fin n' → Set X) (hF : ∀ q, IsPreconnected (F q) ∧ (F q).Nonempty ∧ IsClosed (F q))
    (hG : ∀ q, IsPreconnected (G q) ∧ (G q).Nonempty ∧ IsClosed (G q))
    (dF : Pairwise fun q r => Disjoint (F q) (F r)) (dG : Pairwise fun q r => Disjoint (G q) (G r))
    (h : (⋃ q, F q) = ⋃ q, G q) : ∀ q, ∃ q', F q = G q' := by
  intro q
  obtain ⟨q', hq'⟩ := subset_one_of_preconnected (hF q).1 (hF q).2.1 G (fun r => (hG r).2.2) dG
    ((subset_iUnion F q).trans h.le)
  obtain ⟨q'', hq''⟩ := subset_one_of_preconnected (hG q').1 (hG q').2.1 F (fun r => (hF r).2.2) dF
    ((subset_iUnion G q').trans h.ge)
  have : q = q'' := by
    by_contra hne
    obtain ⟨x, hx⟩ := (hF q).2.1
    exact Set.disjoint_left.1 (dF hne) hx (hq'' (hq' hx))
  subst this
  exact ⟨q', Set.Subset.antisymm hq' hq''⟩

lemma sum_fin3_perm {f : Fin 3 → ℝ} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∑ q, f q = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

/-- **mass lemma**: with constant marginals and two components on each side, if every contact
attached to `q` uses `r` and `s`, some contact of positive mass attached to `q'` uses `r'` and
`s'` -/
lemma mass_two {m : Fin 3 → ℕ} {T : Type*} [Fintype T] (pt : T → (i : Fin 3) → Fin (m i))
    (lam : T → ℝ) (c : Fin 3 → ℝ) (hlam : ∀ t, 0 ≤ lam t) (hc : ∀ i, 0 < c i)
    (hmarg : ∀ i (q : Fin (m i)), ∑ t ∈ univ.filter (fun t => pt t i = q), lam t = c i)
    {i j k : Fin 3} (hi : m i = 2) (hj : m j = 2) (hk : m k = 2)
    {r r' : Fin (m i)} {s s' : Fin (m j)} {q q' : Fin (m k)}
    (hr : ∀ x, x = r ∨ x = r') (hs : ∀ x, x = s ∨ x = s') (hqq : q ≠ q')
    (hsingle : ∀ t, pt t k = q → pt t i = r ∧ pt t j = s) :
    ∃ t, 0 < lam t ∧ pt t k = q' ∧ pt t i = r' ∧ pt t j = s' := by
  classical
  have tot : ∀ i', ∑ t, lam t = m i' * c i' := fun i' => by
    rw [← Finset.sum_fiberwise univ (fun t => pt t i') lam]
    simp only [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have cik : c i = c k := by have := (tot i).symm.trans (tot k); rw [hi, hk] at this; push_cast at this; linarith
  have cjk : c j = c k := by have := (tot j).symm.trans (tot k); rw [hj, hk] at this; push_cast at this; linarith
  -- contacts using `r` but not attached to `q` have mass zero
  have zero_i : ∀ t, pt t i = r → pt t k ≠ q → lam t = 0 := by
    have hsub : univ.filter (fun t => pt t k = q) ⊆ univ.filter (fun t => pt t i = r) :=
      fun t ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                     exact (hsingle t ht).1
    have hd := Finset.sum_sdiff hsub (f := lam)
    rw [hmarg, hmarg, cik] at hd
    have h0 : ∑ t ∈ univ.filter (fun t => pt t i = r) \ univ.filter (fun t => pt t k = q), lam t = 0 := by
      linarith
    intro t h1 h2
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hlam t)).1 h0 t (by simp [h1, h2])
  have zero_j : ∀ t, pt t j = s → pt t k ≠ q → lam t = 0 := by
    have hsub : univ.filter (fun t => pt t k = q) ⊆ univ.filter (fun t => pt t j = s) :=
      fun t ht => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                     exact (hsingle t ht).2
    have hd := Finset.sum_sdiff hsub (f := lam)
    rw [hmarg, hmarg, cjk] at hd
    have h0 : ∑ t ∈ univ.filter (fun t => pt t j = s) \ univ.filter (fun t => pt t k = q), lam t = 0 := by
      linarith
    intro t h1 h2
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hlam t)).1 h0 t (by simp [h1, h2])
  have hpos : 0 < ∑ t ∈ univ.filter (fun t => pt t k = q'), lam t := by rw [hmarg]; exact hc k
  obtain ⟨t, ht, hlt⟩ := Finset.exists_lt_of_sum_lt (s := univ.filter (fun t => pt t k = q'))
    (f := fun _ => (0 : ℝ)) (g := lam) (by simpa using hpos)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have hqk : pt t k ≠ q := fun e => hqq (e.symm.trans ht)
  refine ⟨t, hlt, ht, ?_, ?_⟩
  · rcases hr (pt t i) with h | h
    · exact absurd (zero_i t h hqk) hlt.ne'
    · exact h
  · rcases hs (pt t j) with h | h
    · exact absurd (zero_j t h hqk) hlt.ne'
    · exact h

/-- the components of `X i + X j` from a sorted representation of `X k` -/
lemma sum_eq_gaps {m : ℕ} {s e : ℕ → ℝ} (hs : Sorted N m s e) {X Y Z : Set (AddCircle N)}
    (hZ : Z = sunion N m s e) (hsum : X + Y = (-(interior Z))ᶜ) :
    X + Y = ⋃ q : Fin m, -(arc N (e q) (snext N m s q - e q)) := by
  rw [hsum, hZ, hs.interior_sunion, ← Set.compl_neg, hs.compl_sounion, Set.iUnion_neg]

lemma gaps_disjoint {m : ℕ} {s e : ℕ → ℝ} (hs : Sorted N m s e) :
    Pairwise fun q r : Fin m => Disjoint (-(arc N (e q) (snext N m s q - e q)))
      (-(arc N (e r) (snext N m s r - e r))) := fun q r hqr => by
  show Disjoint _ _
  rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
  exact (Set.disjoint_image_iff neg_injective).2 (hs.gaps_sorted.disjoint_arcs hqr)

/-- a right contact: its cell lies in the component of `X i + X j` with right end `−e_k` -/
lemma contact_cell {m : Fin 3 → ℕ} {s e : Fin 3 → ℕ → ℝ} (hs : ∀ i, Sorted N (m i) (s i) (e i))
    {X : Fin 3 → Set (AddCircle N)} (hX : ∀ i, X i = sunion N (m i) (s i) (e i)) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hsum : X i + X j = (-(interior (X k)))ᶜ)
    (t : RContact (N := N) m e) :
    arc N (s i (t.1 i) + s j (t.1 j)) ((e i (t.1 i) - s i (t.1 i)) + (e j (t.1 j) - s j (t.1 j))) ⊆
      -(arc N (e k (t.1 k)) (snext N (m k) (s k) (t.1 k) - e k (t.1 k))) := by
  have l1 := (hs i).lt_se (t.1 i) (t.1 i).2
  have l2 := (hs j).lt_se (t.1 j) (t.1 j).2
  have hcell : arc N (s i (t.1 i) + s j (t.1 j)) ((e i (t.1 i) - s i (t.1 i)) +
      (e j (t.1 j) - s j (t.1 j))) ⊆ ⋃ q : Fin (m k), -(arc N (e k q) (snext N (m k) (s k) q - e k q)) := by
    rw [← sum_eq_gaps (hs k) (hX k) hsum, ← arc_add_arc (by linarith) (by linarith), hX i, hX j]
    exact Set.add_subset_add (subset_iUnion (fun q : Fin (m i) => arc N (s i q) (e i q - s i q)) _)
      (subset_iUnion (fun q : Fin (m j) => arc N (s j q) (e j q - s j q)) _)
  obtain ⟨q, hq⟩ := subset_one_of_preconnected (isPreconnected_arc _ _)
    ⟨_, mem_arc_self _ _ (by linarith)⟩ _ (fun q => (isClosed_arc _ _).neg) (gaps_disjoint (hs k)) hcell
  -- the right end of the cell
  have hend : ((e i (t.1 i) + e j (t.1 j) : ℝ) : AddCircle N) = -((e k (t.1 k) : ℝ) : AddCircle N) := by
    have h0 := t.2
    rw [sum_fin3_perm (f := fun q => e q (t.1 q)) hij hjk hik] at h0
    rw [eq_neg_iff_add_eq_zero, ← AddCircle.coe_add]; exact h0
  have hp : ((e i (t.1 i) + e j (t.1 j) : ℝ) : AddCircle N) ∈ arc N (s i (t.1 i) + s j (t.1 j))
      ((e i (t.1 i) - s i (t.1 i)) + (e j (t.1 j) - s j (t.1 j))) :=
    ⟨e i (t.1 i) + e j (t.1 j), ⟨by linarith, by linarith⟩, rfl⟩
  have hp' : ((e i (t.1 i) + e j (t.1 j) : ℝ) : AddCircle N) ∈
      -(arc N (e k (t.1 k)) (snext N (m k) (s k) (t.1 k) - e k (t.1 k))) := by
    rw [hend, Set.neg_mem_neg]
    exact mem_arc_self _ _ (by linarith [(hs k).e_lt_snext (t.1 k).2])
  have : q = t.1 k := by
    by_contra hne
    exact Set.disjoint_left.1 (gaps_disjoint (hs k) hne) (hq hp) hp'
  rw [← this]; exact hq

/-- if a component of `X i + X j` contains only the cell `(r, s₀)`, the opposite cell lies in the
other component and has its right end -/
lemma single_right {m : Fin 3 → ℕ} {s e : Fin 3 → ℕ → ℝ} (hs : ∀ i, Sorted N (m i) (s i) (e i))
    {X : Fin 3 → Set (AddCircle N)} (hX : ∀ i, X i = sunion N (m i) (s i) (e i)) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hsum : X i + X j = (-(interior (X k)))ᶜ)
    (lam : RContact (N := N) m e → ℝ) (c : Fin 3 → ℝ) (hlam : ∀ t, 0 ≤ lam t) (hc : ∀ i, 0 < c i)
    (hmarg : ∀ i (q : Fin (m i)),
      ∑ t ∈ univ.filter (fun t : RContact (N := N) m e => t.1 i = q), lam t = c i)
    (hi : m i = 2) (hj : m j = 2) (hk : m k = 2) {q q' : Fin (m k)} (hqq : q ≠ q')
    {r r' : Fin (m i)} (hr : ∀ x, x = r ∨ x = r') {s₀ s₀' : Fin (m j)} (hs₀ : ∀ x, x = s₀ ∨ x = s₀')
    (hsingle : ∀ (x : Fin (m i)) (y : Fin (m j)),
      arc N (s i x + s j y) ((e i x - s i x) + (e j y - s j y)) ⊆
        -(arc N (e k q) (snext N (m k) (s k) q - e k q)) → x = r ∧ y = s₀) :
    arc N (s i r' + s j s₀') ((e i r' - s i r') + (e j s₀' - s j s₀')) ⊆
        -(arc N (e k q') (snext N (m k) (s k) q' - e k q')) ∧
      ((e i r' + e j s₀' : ℝ) : AddCircle N) = -((e k q' : ℝ) : AddCircle N) := by
  have hcon : ∀ t : RContact (N := N) m e, t.1 k = q → t.1 i = r ∧ t.1 j = s₀ := fun t ht => by
    have := contact_cell hs hX hij hjk hik hsum t
    rw [ht] at this
    exact hsingle _ _ this
  obtain ⟨t, -, htk, hti, htj⟩ := mass_two (fun t : RContact (N := N) m e => t.1) lam c hlam hc hmarg
    hi hj hk hr hs₀ hqq hcon
  have h1 := contact_cell hs hX hij hjk hik hsum t
  rw [htk, hti, htj] at h1
  refine ⟨h1, ?_⟩
  have h0 := t.2
  rw [sum_fin3_perm (f := fun q => e q (t.1 q)) hij hjk hik] at h0
  rw [htk, hti, htj] at h0
  rw [eq_neg_iff_add_eq_zero, ← AddCircle.coe_add]; exact h0

lemma arc_start_eq' {σ σ' g : ℝ} (hg0 : 0 ≤ g) (hgN : g < N) (h : arc N σ g ⊆ arc N σ' g) :
    ((σ : ℝ) : AddCircle N) = σ' := by
  obtain ⟨y, hy, he⟩ := start_mem_of_subset hN.out hg0 hgN h
  have : y = σ' := by linarith [hy.1, hy.2]
  rw [← he, this]

lemma arc_ext_eq {σ ℓ σ' ℓ' : ℝ} (h0 : 0 ≤ ℓ) (h0' : 0 ≤ ℓ') (hN1 : 2 * ℓ < N) (hN2 : 2 * ℓ' < N)
    (h : arc N σ ℓ = arc N σ' ℓ') : ℓ = ℓ' ∧ ((σ : ℝ) : AddCircle N) = σ' := by
  have e1 := len_le_of_arc_subset h0 (by linarith) h.le
  have e2 := len_le_of_arc_subset h0' (by linarith) h.ge
  have hl : ℓ = ℓ' := le_antisymm e1 e2
  subst hl
  exact ⟨rfl, arc_start_eq h0 hN1 h⟩

lemma fin_two_cases {n : ℕ} (h : n = 2) (r : Fin n) : ∃ r' : Fin n, r' ≠ r ∧ ∀ x, x = r ∨ x = r' := by
  subst h
  fin_cases r
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

lemma sum_two_of {n : ℕ} {q q' : Fin n} (hq : q ≠ q') (h : ∀ x, x = q ∨ x = q') (f : Fin n → ℝ) :
    ∑ x, f x = f q + f q' := by
  have hu : (Finset.univ : Finset (Fin n)) = {q, q'} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact h x
  rw [hu, Finset.sum_pair hq]

/-- an injective map between two two-element types sends the other element to the other element -/
lemma other_of_inj {n n' : ℕ} {σ : Fin n → Fin n'} (hσ : Function.Injective σ) {x x' : Fin n}
    {y y' : Fin n'} (hxx : x' ≠ x) (hy : ∀ z, z = y ∨ z = y') (hσx : σ x = y) : σ x' = y' := by
  rcases hy (σ x') with h | h
  · exact absurd (hσ (h.trans hσx.symm)) hxx
  · exact h

/-- a matching between two sorted families with the same union is injective and onto -/
lemma match_inj {X : Type*} [TopologicalSpace X] {n n' : ℕ} {F : Fin n → Set X} {G : Fin n' → Set X}
    {σ : Fin n → Fin n'} (hσ : ∀ x, F x = G (σ x)) (hne : ∀ x, (F x).Nonempty)
    (dF : Pairwise fun q r => Disjoint (F q) (F r)) : Function.Injective σ := by
  intro x x' h
  by_contra hne'
  obtain ⟨v, hv⟩ := hne x
  have : v ∈ F x' := by rw [hσ x', ← h, ← hσ x]; exact hv
  exact Set.disjoint_left.1 (dF hne') hv this

/-- **Prop. l2, first step**: no component of `A + B` consists of a single cell -/
theorem l2_no_single (M : CircleModel F) (hα : M.α = 1 / 4) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (hi : M.cnt i = 2) (hj : M.cnt j = 2) (hk : M.cnt k = 2)
    {s e : Fin 3 → ℕ → ℝ} (hs : ∀ i, Sorted M.N (M.cnt i) (s i) (e i))
    (hX : ∀ i, M.A i = sunion M.N (M.cnt i) (s i) (e i))
    (lam : RContact (N := M.N) M.cnt e → ℝ) (θ : Fin 3 → ℝ) (hlam : ∀ t, 0 ≤ lam t)
    (hθ : ∀ i, 0 ≤ θ i)
    (hmarg : ∀ i (q : Fin (M.cnt i)),
      ∑ t ∈ univ.filter (fun t : RContact (N := M.N) M.cnt e => t.1 i = q), lam t = 1 + θ i)
    (q : Fin (M.cnt k)) (r : Fin (M.cnt i)) (s₀ : Fin (M.cnt j))
    (hsingle : ∀ (x : Fin (M.cnt i)) (y : Fin (M.cnt j)),
      arc M.N (s i x + s j y) ((e i x - s i x) + (e j y - s j y)) ⊆
        -(arc M.N (e k q) (snext M.N (M.cnt k) (s k) q - e k q)) → x = r ∧ y = s₀) : False := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hN4 := N_eq_four M hα
  obtain ⟨q', hq'q, hq⟩ := fin_two_cases hk q
  obtain ⟨r', hr'r, hr⟩ := fin_two_cases hi r
  obtain ⟨s₀', hs'0, hs₀⟩ := fin_two_cases hj s₀
  have hc : ∀ i, 0 < 1 + θ i := fun i => by linarith [hθ i]
  have hsum := M.sumEq i j k hij hjk hik
  -- right contacts
  obtain ⟨hR1, hR2⟩ := single_right hs hX hij hjk hik hsum lam (fun i => 1 + θ i) hlam hc hmarg
    hi hj hk hq'q.symm hr hs₀ hsingle
  -- notation
  set g : Fin (M.cnt k) → ℝ := fun w => snext M.N (M.cnt k) (s k) w - e k w
  set H : Fin (M.cnt k) → Set (AddCircle M.N) := fun w => -(arc M.N (e k w) (g w))
  set cell : Fin (M.cnt i) → Fin (M.cnt j) → Set (AddCircle M.N) := fun x y =>
    arc M.N (s i x + s j y) ((e i x - s i x) + (e j y - s j y))
  set ℓ : Fin (M.cnt i) → Fin (M.cnt j) → ℝ := fun x y => (e i x - s i x) + (e j y - s j y)
  have hg0 : ∀ w, 0 < g w := fun w => by simp only [g]; linarith [(hs k).e_lt_snext w.2]
  have lsum : ∀ i', ∑ x : Fin (M.cnt i'), (e i' x - s i' x) = 1 := fun i' =>
    sum_len_one M hα i' (hs i') (hX i')
  have hgsum : g q + g q' = 3 := by
    have := (hs k).sum_gaps; rw [lsum k] at this
    rw [← sum_two_of hq'q.symm hq g]; simp only [g]; rw [this, hN4]; norm_num
  have hℓsum : ℓ r s₀ + ℓ r' s₀' = 2 := by
    have h1 := lsum i; have h2 := lsum j
    rw [sum_two_of hr'r.symm hr] at h1; rw [sum_two_of hs'0.symm hs₀] at h2
    simp only [ℓ]; linarith
  have hl0 : ∀ x y, 0 < ℓ x y := fun x y => by
    simp only [ℓ]; linarith [(hs i).lt_se x x.2, (hs j).lt_se y y.2]
  have pA : ∀ x : Fin (M.cnt i), 0 < e i x - s i x := fun x => by linarith [(hs i).lt_se x x.2]
  have pB : ∀ y : Fin (M.cnt j), 0 < e j y - s j y := fun y => by linarith [(hs j).lt_se y y.2]
  have lA1 : ∀ x : Fin (M.cnt i), e i x - s i x ≤ 1 := fun x => by
    have h1 := lsum i; rw [sum_two_of hr'r.symm hr] at h1
    rcases hr x with h | h <;> rw [h] <;> linarith [pA r, pA r']
  have lB1 : ∀ y : Fin (M.cnt j), e j y - s j y ≤ 1 := fun y => by
    have h1 := lsum j; rw [sum_two_of hs'0.symm hs₀] at h1
    rcases hs₀ y with h | h <;> rw [h] <;> linarith [pB s₀, pB s₀']
  have hl2 : ∀ x y, ℓ x y ≤ 2 := fun x y => by simp only [ℓ]; linarith [lA1 x, lB1 y]
  have lA1s : ∀ x : Fin (M.cnt i), e i x - s i x < 1 := fun x => by
    have h1 := lsum i; rw [sum_two_of hr'r.symm hr] at h1
    rcases hr x with h | h <;> rw [h] <;> linarith [pA r, pA r']
  have lB1s : ∀ y : Fin (M.cnt j), e j y - s j y < 1 := fun y => by
    have h1 := lsum j; rw [sum_two_of hs'0.symm hs₀] at h1
    rcases hs₀ y with h | h <;> rw [h] <;> linarith [pB s₀, pB s₀']
  have hl2s : ∀ x y, ℓ x y < 2 := fun x y => by simp only [ℓ]; linarith [lA1s x, lB1s y]
  have hgle : ∀ w, g w ≤ 3 := fun w => by
    rcases hq w with h | h <;> rw [h] <;> linarith [hg0 q, hg0 q']
  have hHd : Pairwise fun w w' => Disjoint (H w) (H w') := gaps_disjoint (hs k)
  have hsumH : M.A i + M.A j = ⋃ w, H w := sum_eq_gaps (hs k) (hX k) hsum
  have hcells : M.A i + M.A j = ⋃ x, ⋃ y, cell x y := by
    rw [hX i, hX j, sunion, sunion, Set.iUnion_add]
    simp_rw [Set.add_iUnion]
    exact iUnion_congr fun x => iUnion_congr fun y => arc_add_arc (pA x).le (pB y).le
  have hcsub : ∀ x y, cell x y ⊆ ⋃ w, H w := fun x y => by
    rw [← hsumH, hcells]
    exact (subset_iUnion (fun y => cell x y) y).trans (subset_iUnion (fun x => ⋃ y, cell x y) x)
  have hcomp : ∀ x y, ∃ w, cell x y ⊆ H w := fun x y =>
    subset_one_of_preconnected (isPreconnected_arc _ _) ⟨_, mem_arc_self _ _ (hl0 x y).le⟩ H
      (fun w => (isClosed_arc _ _).neg) hHd (hcsub x y)
  -- the single component is its cell
  have inq : ∀ v ∈ H q, v ∈ cell r s₀ ∧ cell r s₀ ⊆ H q := by
    intro v hv
    have : v ∈ ⋃ x, ⋃ y, cell x y := by rw [← hcells, hsumH]; exact mem_iUnion.2 ⟨q, hv⟩
    obtain ⟨x, hx⟩ := mem_iUnion.1 this
    obtain ⟨y, hy⟩ := mem_iUnion.1 hx
    obtain ⟨w', hw'⟩ := hcomp x y
    have hwq : w' = q := by
      by_contra hne; exact Set.disjoint_left.1 (hHd hne) (hw' hy) hv
    rw [hwq] at hw'
    obtain ⟨h1, h2⟩ := hsingle x y hw'
    rw [h1, h2] at hy hw'
    exact ⟨hy, hw'⟩
  have hHneg : ∀ w, H w = arc M.N (-(e k w + g w)) (g w) := fun w => neg_arc _ _
  have hHq : g q = ℓ r s₀ := by
    have v0 : ((-(e k q + g q) : ℝ) : AddCircle M.N) ∈ H q := by
      rw [hHneg]; exact mem_arc_self _ _ (hg0 q).le
    have k1 : cell r s₀ ⊆ H q := (inq _ v0).2
    have k2 : H q ⊆ cell r s₀ := fun v hv => (inq v hv).1
    rw [hHneg] at k1 k2
    exact le_antisymm (len_le_of_arc_subset (hg0 q).le (by linarith [hl2 r s₀]) k2)
      (len_le_of_arc_subset (hl0 r s₀).le (by linarith [hgle q]) k1)
  -- left contacts: the negated cores with their own sorted representation
  obtain ⟨s', e', hs', hX', lam', θ', hlam', hθ', -, -, hmarg'⟩ := exists_left_contact_weights M
  have hsum' : -M.A i + -M.A j = (-(interior (-M.A k)))ᶜ := by
    rw [← neg_add, hsum, interior_neg', Set.compl_neg]
  -- matchings
  have mt : ∀ i' : Fin 3, ∀ x : Fin (M.cnt i'), ∃ y : Fin (M.cnt i'),
      arc M.N (s' i' x) (e' i' x - s' i' x) = -(arc M.N (s i' y) (e i' y - s i' y)) := by
    intro i'
    refine family_match _ _ (fun x => ⟨isPreconnected_arc _ _, ⟨_, mem_arc_self _ _
      (by linarith [(hs' i').lt_se x x.2])⟩, isClosed_arc _ _⟩) (fun y => by
        rw [neg_arc]; exact ⟨isPreconnected_arc _ _, ⟨_, mem_arc_self _ _
          (by linarith [(hs i').lt_se y y.2])⟩, isClosed_arc _ _⟩) (hs' i').disjoint_arcs
      (fun y y' hyy => by
        show Disjoint _ _
        rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
        exact (Set.disjoint_image_iff neg_injective).2 ((hs i').disjoint_arcs hyy)) ?_
    have := hX' i'
    rw [sunion] at this
    rw [← this, hX i', sunion, Set.iUnion_neg]
  choose σ hσ using mt
  have mtk : ∀ z : Fin (M.cnt k), ∃ w : Fin (M.cnt k),
      -(arc M.N (e' k z) (snext M.N (M.cnt k) (s' k) z - e' k z)) = -(H w) := by
    refine family_match _ _ (fun z => by
        rw [neg_arc]; exact ⟨isPreconnected_arc _ _, ⟨_, mem_arc_self _ _
          (by linarith [(hs' k).e_lt_snext z.2])⟩, isClosed_arc _ _⟩)
      (fun w => by
        simp only [H, neg_neg]; exact ⟨isPreconnected_arc _ _, ⟨_, mem_arc_self _ _ (hg0 w).le⟩,
          isClosed_arc _ _⟩) (gaps_disjoint (hs' k))
      (fun w w' hww => by
        show Disjoint _ _
        rw [← Set.image_neg_eq_neg, ← Set.image_neg_eq_neg]
        exact (Set.disjoint_image_iff neg_injective).2 (hHd hww)) ?_
    rw [← sum_eq_gaps (hs' k) (hX' k) hsum', ← Set.iUnion_neg, ← hsumH, neg_add]
  choose σk hσk using mtk
  have inj : ∀ i', Function.Injective (σ i') := fun i' =>
    match_inj (G := fun y : Fin (M.cnt i') => -(arc M.N (s i' y) (e i' y - s i' y))) (hσ i') (fun x => ⟨_, mem_arc_self _ _ (by linarith [(hs' i').lt_se x x.2])⟩)
      (hs' i').disjoint_arcs
  have nzk : ∀ z : Fin (M.cnt k),
      (-(arc M.N (e' k z) (snext M.N (M.cnt k) (s' k) z - e' k z))).Nonempty := by
    intro z
    rw [neg_arc]
    exact ⟨_, mem_arc_self _ _ (by linarith [(hs' k).e_lt_snext z.2])⟩
  have injk : Function.Injective σk := match_inj (G := fun w => -(H w)) hσk nzk (gaps_disjoint (hs' k))
  have surj : ∀ i', Function.Surjective (σ i') := fun i' => Finite.surjective_of_injective (inj i')
  have surjk : Function.Surjective σk := Finite.surjective_of_injective injk
  obtain ⟨x0, hx0⟩ := surj i r
  obtain ⟨y0, hy0⟩ := surj j s₀
  obtain ⟨z0, hz0⟩ := surjk q
  -- cells of the negated representation
  have cellneg : ∀ (x : Fin (M.cnt i)) (y : Fin (M.cnt j)),
      arc M.N (s' i x + s' j y) ((e' i x - s' i x) + (e' j y - s' j y)) = -(cell (σ i x) (σ j y)) := by
    intro x y
    rw [← arc_add_arc (by linarith [(hs' i).lt_se x x.2]) (by linarith [(hs' j).lt_se y y.2]),
      hσ i x, hσ j y, ← neg_add, arc_add_arc (pA _).le (pB _).le]
  have hsingle' : ∀ (x : Fin (M.cnt i)) (y : Fin (M.cnt j)),
      arc M.N (s' i x + s' j y) ((e' i x - s' i x) + (e' j y - s' j y)) ⊆
        -(arc M.N (e' k z0) (snext M.N (M.cnt k) (s' k) z0 - e' k z0)) → x = x0 ∧ y = y0 := by
    intro x y hxy
    rw [cellneg, hσk, hz0, Set.neg_subset_neg] at hxy
    obtain ⟨h1, h2⟩ := hsingle _ _ hxy
    exact ⟨inj i (h1.trans hx0.symm), inj j (h2.trans hy0.symm)⟩
  obtain ⟨z1, hz1, hz⟩ := fin_two_cases hk z0
  obtain ⟨x1, hx1, hx⟩ := fin_two_cases hi x0
  obtain ⟨y1, hy1, hy⟩ := fin_two_cases hj y0
  have hc' : ∀ i, 0 < 1 + θ' i := fun i => by linarith [hθ' i]
  obtain ⟨hL1, hL2⟩ := single_right hs' hX' hij hjk hik hsum' lam' (fun i => 1 + θ' i) hlam' hc'
    hmarg' hi hj hk hz1.symm hx hy hsingle'
  have sx1 : σ i x1 = r' := other_of_inj (inj i) hx1 hr hx0
  have sy1 : σ j y1 = s₀' := other_of_inj (inj j) hy1 hs₀ hy0
  have sz1 : σk z1 = q' := other_of_inj injk hz1 hq hz0
  -- the left end of the opposite cell is the left end of the other component
  set σ0 := s i r' + s j s₀'
  set ℓ0 := ℓ r' s₀'
  have c1 := cellneg x1 y1
  rw [sx1, sy1] at c1
  have c1' : arc M.N (s' i x1 + s' j y1) ((e' i x1 - s' i x1) + (e' j y1 - s' j y1)) =
      arc M.N (-(σ0 + ℓ0)) ℓ0 := by rw [c1]; exact neg_arc _ _
  set ℓ' := (e' i x1 - s' i x1) + (e' j y1 - s' j y1)
  have hl'0 : 0 ≤ ℓ' := by simp only [ℓ']; linarith [(hs' i).lt_se x1 x1.2, (hs' j).lt_se y1 y1.2]
  have hl0' := hl0 r' s₀'
  have hl2' : ℓ0 < 2 := hl2s r' s₀'
  have k1 := len_le_of_arc_subset hl'0 (by rw [hN4]; linarith) c1'.le
  have k2 := len_le_of_arc_subset hl0'.le (by rw [hN4]; linarith) c1'.ge
  have hl' : ℓ' = ℓ0 := le_antisymm k1 k2
  rw [hl'] at c1'
  have hs1 := arc_start_eq hl0'.le (by rw [hN4]; linarith) c1'
  -- the other component
  have c2 := hσk z1
  rw [sz1] at c2
  set g' := snext M.N (M.cnt k) (s' k) z1 - e' k z1
  have hg'0 : 0 < g' := by simp only [g']; linarith [(hs' k).e_lt_snext z1.2]
  have c2' : arc M.N (-(e' k z1 + g')) g' = arc M.N (e k q') (g q') := by
    rw [← neg_arc, c2]; simp only [H, neg_neg]
  have k3 := len_le_of_arc_subset hg'0.le (by rw [hN4]; linarith [hgle q']) c2'.le
  have k4 := len_le_of_arc_subset (hg0 q').le (by rw [hN4]; linarith [hgle q']) c2'.ge
  have hg' : g' = g q' := le_antisymm k3 k4
  rw [hg'] at c2'
  have hs2 := arc_start_eq' (hg0 q').le (by rw [hN4]; linarith [hgle q']) c2'.le
  -- the computation of the left end
  have ee : e' i x1 + e' j y1 = (s' i x1 + s' j y1) + ℓ' := by simp only [ℓ']; ring
  have hleft : ((σ0 : ℝ) : AddCircle M.N) = ((-(e k q' + g q') : ℝ) : AddCircle M.N) := by
    have h1 : ((e' i x1 + e' j y1 : ℝ) : AddCircle M.N) = ((-σ0 : ℝ) : AddCircle M.N) := by
      rw [ee, hl', AddCircle.coe_add, hs1, ← AddCircle.coe_add]; congr 1; ring
    rw [hL2] at h1
    have h2 : -((e' k z1 : ℝ) : AddCircle M.N) = ((e k q' + g q' : ℝ) : AddCircle M.N) := by
      have := hs2
      rw [AddCircle.coe_neg, AddCircle.coe_add, neg_add] at this
      rw [AddCircle.coe_add, ← this]; abel
    rw [h2] at h1
    symm
    rw [AddCircle.coe_neg, h1, AddCircle.coe_neg, neg_neg]
  have hright : ((σ0 + ℓ0 : ℝ) : AddCircle M.N) = -((e k q' : ℝ) : AddCircle M.N) := by
    rw [← hR2]; congr 1; simp only [σ0, ℓ0, ℓ]; ring
  have hcoe : ((ℓ0 : ℝ) : AddCircle M.N) = ((g q' : ℝ) : AddCircle M.N) := by
    have : ((ℓ0 : ℝ) : AddCircle M.N) = ((σ0 + ℓ0 : ℝ) : AddCircle M.N) - σ0 := by
      rw [← AddCircle.coe_sub]; congr 1; ring
    rw [this, hright, hleft, AddCircle.coe_neg, AddCircle.coe_add]; abel
  have hlg := eq_of_coe_eq M.Npos hcoe (by
    rw [abs_lt]; constructor <;> linarith [hgle q', hg0 q', hl0' , hl2'])
  linarith [hgsum, hHq, hℓsum]

/-! ### Prop. l2: the diagonal case -/

lemma arc_union_arc {σ ℓ σ' ℓ' : ℝ} (h1 : σ' ≤ σ + ℓ) (h2 : σ ≤ σ' + ℓ') :
    arc N σ ℓ ∪ arc N σ' ℓ' = arc N (min σ σ') (max (σ + ℓ) (σ' + ℓ') - min σ σ') := by
  simp only [arc]
  rw [← Set.image_union, Set.Icc_union_Icc' h1 h2]
  congr 2; ring

/-- the arithmetic of the doubling (paper: `max{|s|,|v|} + max{|s'|,|v'|} = 1`) -/
lemma l2_ineq {a b c d s v : ℝ} (hab : a + b = 1) (hcd : c + d = 1)
    (h : (max (a + c) (s + v + b + d) - min 0 (s + v)) +
      (max (v + a + d) (s + b + c) - min s v) = 3) :
    max a (s + b) - min 0 s ≤ 1 ∧ max c (v + d) - min 0 v ≤ 1 ∧
      2 + max (min 0 (s + v)) (min s v) -
        min (max (a + c) (s + v + b + d)) (max (v + a + d) (s + b + c)) ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  rcases max_cases (a + c) (s + v + b + d) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases min_cases 0 (s + v) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases max_cases (v + a + d) (s + b + c) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases min_cases s v with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  simp only [h1, h2, h3, h4] at h ⊢ <;>
  first
  | (rcases max_cases a (s + b) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
     rcases min_cases 0 s with ⟨h6, _⟩ | ⟨h6, _⟩ <;> simp only [h5, h6] <;> linarith)
  | (rcases max_cases c (v + d) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
     rcases min_cases 0 v with ⟨h6, _⟩ | ⟨h6, _⟩ <;> simp only [h5, h6] <;> linarith)
  | (rcases max_cases (min 0 (s + v)) (min s v) with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
     rcases min_cases (max (a + c) (s + v + b + d)) (max (v + a + d) (s + b + c)) with
       ⟨h6, _⟩ | ⟨h6, _⟩ <;> simp only [h1, h2, h3, h4] at h5 h6 <;> simp only [h5, h6] <;> linarith)
  | linarith

/-- **Prop. l2, diagonal case**: doubling puts the three cores in arcs of length two -/
theorem l2_double {A B C : Set (AddCircle N)} (hN4 : N = 4) {a b c d s v α β z1 g1 z2 g2 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hab : a + b = 1) (hcd : c + d = 1)
    (hs1 : a - 2 < s) (hs2 : s < 2 - b) (hv1 : c - 2 < v) (hv2 : v < 2 - d)
    (hA : A = arc N α a ∪ arc N (α + 2 + s) b) (hB : B = arc N β c ∪ arc N (β + 2 + v) d)
    (i1 : (arc N (α + β) (a + c) ∩ arc N (α + β + 4 + s + v) (b + d)).Nonempty)
    (i2 : (arc N (α + β + 2 + v) (a + d) ∩ arc N (α + β + 2 + s) (b + c)).Nonempty)
    (d1 : Disjoint (arc N (α + β) (a + c) ∪ arc N (α + β + 4 + s + v) (b + d))
      (arc N (α + β + 2 + v) (a + d) ∪ arc N (α + β + 2 + s) (b + c)))
    (hQ1 : arc N (α + β) (a + c) ∪ arc N (α + β + 4 + s + v) (b + d) = arc N z1 g1)
    (hQ2 : arc N (α + β + 2 + v) (a + d) ∪ arc N (α + β + 2 + s) (b + c) = arc N z2 g2)
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hg : g1 + g2 = 3)
    (hsum : A + B = (-(interior C))ᶜ) (hCcl : C ⊆ closure (interior C)) :
    InArc N (dil 2 A) 2 ∧ InArc N (dil 2 B) 2 ∧ InArc N (dil 2 C) 2 := by
  set O := α + β with hO
  have cN : ∀ x : ℝ, ((x + N : ℝ) : AddCircle N) = (x : AddCircle N) := fun x => by
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have e22 : arc N (O + 4 + s + v) (b + d) = arc N (O + s + v) (b + d) :=
    arc_eq_of_coe_eq (by rw [← cN (O + s + v), hN4]; congr 1; ring)
  rw [e22] at i1 d1 hQ1
  have dj : ∀ {X Y : Set (AddCircle N)} {p : AddCircle N}, X ⊆ arc N O (a + c) ∪ arc N (O + s + v) (b + d) →
      Y ⊆ arc N (O + 2 + v) (a + d) ∪ arc N (O + 2 + s) (b + c) → p ∈ X → p ∈ Y → False :=
    fun hX hY hp hq => Set.disjoint_left.1 d1 (hX hp) (hY hq)
  have L11 := @subset_union_left _ (arc N O (a + c)) (arc N (O + s + v) (b + d))
  have L22 := @subset_union_right _ (arc N O (a + c)) (arc N (O + s + v) (b + d))
  have L12 := @subset_union_left _ (arc N (O + 2 + v) (a + d)) (arc N (O + 2 + s) (b + c))
  have L21 := @subset_union_right _ (arc N (O + 2 + v) (a + d)) (arc N (O + 2 + s) (b + c))
  -- (1) the diagonal cells `(1,1)`, `(2,2)` meet in the right lift
  have hsv : s + v ≤ a + c ∧ 0 ≤ s + v + b + d := by
    obtain ⟨p, ⟨y, hy, rfl⟩, ⟨y', hy', he⟩⟩ := i1
    have := eq_of_coe_eq hN.out he (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2])
    constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
  -- (3) the positions of the off-diagonal cells
  have p1 : a + c < 2 + v := by
    by_contra h; push_neg at h
    exact dj L11 L12 (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith)) (mem_arc_self _ _ (by linarith))
  have p2 : 2 + v + a + d < 4 := by
    by_contra h; push_neg at h
    exact dj L11 L12 (mem_arc_self _ _ (by linarith))
      (coe_mem_arc_of (z := O) 1 (by push_cast; linarith) (by push_cast; linarith))
  have p3 : a + c < 2 + s := by
    by_contra h; push_neg at h
    exact dj L11 L21 (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith)) (mem_arc_self _ _ (by linarith))
  have p4 : 2 + s + b + c < 4 := by
    by_contra h; push_neg at h
    exact dj L11 L21 (mem_arc_self _ _ (by linarith))
      (coe_mem_arc_of (z := O) 1 (by push_cast; linarith) (by push_cast; linarith))
  have p5 : s + v + b + d < 2 + v := by
    by_contra h; push_neg at h
    exact dj L22 L12 (coe_mem_arc_of (z := O + 2 + v) 0 (by simp; linarith) (by simp; linarith))
      (mem_arc_self _ _ (by linarith))
  have p6 : s + v + b + d < 2 + s := by
    by_contra h; push_neg at h
    exact dj L22 L21 (coe_mem_arc_of (z := O + 2 + s) 0 (by simp; linarith) (by simp; linarith))
      (mem_arc_self _ _ (by linarith))
  have p7 : 2 + v + a + d < 4 + s + v := by
    by_contra h; push_neg at h
    exact dj L22 L12 (coe_mem_arc_of (z := O + 4 + s + v) (-1) (by push_cast; linarith)
      (by push_cast; linarith)) (coe_mem_arc_of (z := O + 4 + s + v) 0 (by simp; linarith) (by simp; linarith))
  have p8 : 2 + s + b + c < 4 + s + v := by
    by_contra h; push_neg at h
    exact dj L22 L21 (coe_mem_arc_of (z := O + 4 + s + v) (-1) (by push_cast; linarith)
      (by push_cast; linarith)) (coe_mem_arc_of (z := O + 4 + s + v) 0 (by simp; linarith) (by simp; linarith))
  -- (4) the off-diagonal cells meet
  have hvs : s ≤ v + a + d ∧ v ≤ s + b + c := by
    obtain ⟨p, ⟨y, hy, rfl⟩, ⟨y', hy', he⟩⟩ := i2
    have := eq_of_coe_eq hN.out he (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2])
    constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
  -- (2) the components as single arcs
  have u1o := arc_union_arc (N := N) (σ := O) (ℓ := a + c) (σ' := O + s + v) (ℓ' := b + d)
    (by linarith) (by linarith)
  have u2o := arc_union_arc (N := N) (σ := O + 2 + v) (ℓ := a + d) (σ' := O + 2 + s) (ℓ' := b + c)
    (by linarith) (by linarith)
  rw [u1o] at hQ1
  rw [u2o] at hQ2
  have m1 : max (O + (a + c)) (O + s + v + (b + d)) = O + max (a + c) (s + v + b + d) := by
    rw [← max_add_add_left]; congr 1; ring
  have m2 : min O (O + s + v) = O + min 0 (s + v) := by
    rw [← min_add_add_left]; congr 1 <;> ring
  have m3 : max (O + 2 + v + (a + d)) (O + 2 + s + (b + c)) = O + 2 + max (v + a + d) (s + b + c) := by
    rw [← max_add_add_left]; congr 1 <;> ring
  have m4 : min (O + 2 + v) (O + 2 + s) = O + 2 + min s v := by
    rw [← min_add_add_left, min_comm]
  rw [m1, m2] at hQ1 u1o
  rw [m3, m4] at hQ2 u2o
  set Pl := min 0 (s + v)
  set Pr := max (a + c) (s + v + b + d)
  set Ql := min s v
  set Qr := max (v + a + d) (s + b + c)
  have hPl1 : Pl ≤ 0 := min_le_left _ _
  have hPl2 : Pl ≤ s + v := min_le_right _ _
  have hPr1 : a + c ≤ Pr := le_max_left _ _
  have hPr2 : s + v + b + d ≤ Pr := le_max_right _ _
  have hQl1 : Ql ≤ s := min_le_left _ _
  have hQl2 : Ql ≤ v := min_le_right _ _
  have hQr1 : v + a + d ≤ Qr := le_max_left _ _
  have hQr2 : s + b + c ≤ Qr := le_max_right _ _
  have hPr3 : Pr ≤ 2 := max_le (by linarith) (by linarith)
  have hQr3 : Qr < 2 := max_lt (by linarith) (by linarith)
  have hPlQl : Pl - 2 < Ql := by linarith [show -2 < Ql from lt_min (by linarith) (by linarith)]
  have len1 : g1 = O + Pr - (O + Pl) := by
    have k1 := len_le_of_arc_subset (by linarith) (by rw [hN4]; linarith) hQ1.le
    have k2 := len_le_of_arc_subset hg1 (by rw [hN4]; linarith [hg2]) hQ1.ge
    linarith
  have len2 : g2 = O + 2 + Qr - (O + 2 + Ql) := by
    have k1 := len_le_of_arc_subset (by linarith) (by rw [hN4]; linarith) hQ2.le
    have k2 := len_le_of_arc_subset hg2 (by rw [hN4]; linarith [hg1]) hQ2.ge
    linarith
  obtain ⟨ia, ib, ic⟩ := l2_ineq hab hcd (show (Pr - Pl) + (Qr - Ql) = 3 by linarith)
  -- doubling of `A` and `B`
  have dbl : ∀ {γ m M ℓ₁ ℓ₂ e : ℝ} {x : AddCircle N}, m ≤ 0 → ℓ₁ ≤ M → m ≤ e → e + ℓ₂ ≤ M →
      M - m ≤ 1 → (x ∈ arc N γ ℓ₁ ∨ x ∈ arc N (γ + 2 + e) ℓ₂) → 2 • x ∈ arc N (2 * (γ + m)) 2 := by
    intro γ m M ℓ₁ ℓ₂ e x h1 h2 h3 h4 h5 hx
    rcases hx with hx | hx
    · have := nsmul_mem_arc 2 hx; push_cast at this
      exact arc_sub_arc 0 (by simp; linarith) (by simp; linarith) this
    · have := nsmul_mem_arc 2 hx; push_cast at this
      exact arc_sub_arc (-1) (by push_cast; linarith) (by push_cast; linarith) this
  have hA2 : InArc N (dil 2 A) 2 := ⟨2 * (α + min 0 s), by
    rintro _ ⟨x, hx, rfl⟩
    rw [hA] at hx
    exact dbl (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _) ia hx⟩
  have hB2 : InArc N (dil 2 B) 2 := ⟨2 * (β + min 0 v), by
    rintro _ ⟨x, hx, rfl⟩
    rw [hB] at hx
    exact dbl (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _) ib hx⟩
  -- the core `C`: the negated gaps of `A + B`
  have hAB : A + B = arc N (O + Pl) (O + Pr - (O + Pl)) ∪ arc N (O + 2 + Ql) (O + 2 + Qr - (O + 2 + Ql)) := by
    have f1 : arc N (α + (β + 2 + v)) (a + d) = arc N (O + 2 + v) (a + d) := by congr 1; simp only [O]; ring
    have f2 : arc N (α + 2 + s + β) (b + c) = arc N (O + 2 + s) (b + c) := by congr 1; simp only [O]; ring
    have f3 : arc N (α + 2 + s + (β + 2 + v)) (b + d) = arc N (O + s + v) (b + d) := by
      rw [← e22]; congr 1; simp only [O]; ring
    rw [hA, hB, Set.union_add, Set.add_union, Set.add_union,
      arc_add_arc ha.le hc.le, arc_add_arc ha.le hd.le, arc_add_arc hb.le hc.le,
      arc_add_arc hb.le hd.le, f1, f2, f3, ← u1o, ← u2o]
    ext x; simp only [Set.mem_union]; tauto
  set G := arc N (O + Pr) (2 + Ql - Pr) ∪ arc N (O + 2 + Qr) (2 + Pl - Qr)
  have hGc : IsClosed G := (isClosed_arc _ _).union (isClosed_arc _ _)
  have hcomp : (A + B)ᶜ ⊆ G := by
    intro p hp
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective p
    set y' := toIcoMod hN.out (O + Pl) y
    have hy' : ((y' : ℝ) : AddCircle N) = (y : AddCircle N) := coe_toIcoMod hN.out _ y
    have hm := toIcoMod_mem_Ico hN.out (O + Pl) y
    change ((y : ℝ) : AddCircle N) ∉ A + B at hp
    rw [← hy'] at hp ⊢
    rw [hAB] at hp
    simp only [G, Set.mem_union]
    by_cases i1' : y' ≤ O + Pr
    · exact absurd (Or.inl (coe_mem_arc_of 0 (by simp; linarith [hm.1]) (by simp; linarith))) hp
    by_cases i2' : y' ≤ O + 2 + Ql
    · exact Or.inl (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith))
    by_cases i3' : y' ≤ O + 2 + Qr
    · exact absurd (Or.inr (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith))) hp
    · exact Or.inr (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith [hm.2]))
  have hCG : ∀ x ∈ C, -x ∈ G := by
    have hint : interior C ⊆ -G := by
      intro x hx
      apply hcomp
      intro h'
      rw [hsum] at h'
      exact h' (Set.neg_mem_neg.2 hx)
    have h2 : closure (-G) ⊆ -G := by rw [closure_neg']; exact Set.neg_subset_neg.2 hGc.closure_subset
    exact fun x hx => h2 (closure_mono hint (hCcl hx))
  set mR := min Pr Qr
  set MR := 2 + max Pl Ql
  have hmR1 : mR ≤ Pr := min_le_left _ _
  have hmR2 : mR ≤ Qr := min_le_right _ _
  have hMR1 : 2 + Pl ≤ MR := by simp only [MR]; linarith [le_max_left Pl Ql]
  have hMR2 : 2 + Ql ≤ MR := by simp only [MR]; linarith [le_max_right Pl Ql]
  have hC2 : InArc N (dil 2 C) 2 := ⟨-(2 * (O + mR) + 2), by
    rintro _ ⟨x, hx, rfl⟩
    have hg := hCG x hx
    have h2g : 2 • (-x) ∈ arc N (2 * (O + mR)) 2 := by
      rcases hg with hg | hg
      · have := nsmul_mem_arc 2 hg; push_cast at this
        exact arc_sub_arc 0 (by simp; linarith) (by simp; linarith [ic]) this
      · have := nsmul_mem_arc 2 hg; push_cast at this
        exact arc_sub_arc (-1) (by push_cast; linarith) (by push_cast; linarith [ic]) this
    rw [smul_neg] at h2g
    have := Set.neg_mem_neg.2 h2g
    rw [neg_neg, neg_arc] at this
    exact this⟩
  exact ⟨hA2, hB2, hC2⟩

/-- two cells of one row in a component of length `g`: `g > 1 + a` -/
lemma row_len {α β β' a c c' z g : ℝ} (hc : 0 < c) (hc' : 0 < c') (hcc : c + c' = 1)
    (ha0 : 0 ≤ a) (hgN : g < N)
    (h1 : arc N (α + β) (a + c) ⊆ arc N z g) (h2 : arc N (α + β') (a + c') ⊆ arc N z g)
    (hd : Disjoint (arc N β c) (arc N β' c')) : 1 + a < g := by
  by_contra hg; push_neg at hg
  obtain ⟨y1, hy1, e1⟩ := start_mem_of_subset hN.out (by linarith) hgN h1
  obtain ⟨y2, hy2, e2⟩ := start_mem_of_subset hN.out (by linarith) hgN h2
  have hb' : ((β' : ℝ) : AddCircle N) = ((β + (y2 - y1) : ℝ) : AddCircle N) := by
    simp only [AddCircle.coe_add, AddCircle.coe_sub] at e1 e2 ⊢
    rw [e1, e2]; abel
  rw [arc_eq_of_coe_eq hb'] at hd
  rcases le_or_gt 0 (y2 - y1) with hδ | hδ
  · exact Set.disjoint_left.1 hd (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith [hy1.1, hy2.2]))
      (mem_arc_self _ _ hc'.le)
  · exact Set.disjoint_left.1 hd (mem_arc_self _ _ hc.le)
      (coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith [hy1.2, hy2.1]))

/-- a component equal to the union of two closed arcs: the arcs meet -/
lemma meet_of_union {X Y Z : Set (AddCircle N)} (hZ : IsPreconnected Z) (hX : X.Nonempty)
    (hY : Y.Nonempty) (cX : IsClosed X) (cY : IsClosed Y) (h : X ∪ Y = Z) : (X ∩ Y).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hd : Disjoint X Y := Set.disjoint_iff_inter_eq_empty.2 hne
  obtain ⟨q, hq⟩ := subset_one_of_preconnected hZ (h ▸ hX.mono subset_union_left) ![X, Y]
    (fun q => by fin_cases q <;> assumption)
    (fun q r hqr => by fin_cases q <;> fin_cases r <;> simp_all [hd.symm])
    (by rw [← h]; intro v hv; rcases hv with hv | hv
        · exact mem_iUnion.2 ⟨0, hv⟩
        · exact mem_iUnion.2 ⟨1, hv⟩)
  fin_cases q
  · obtain ⟨y, hy⟩ := hY
    exact Set.disjoint_left.1 hd (hq (h ▸ Or.inr hy)) hy
  · obtain ⟨x, hx⟩ := hX
    exact Set.disjoint_left.1 hd hx (hq (h ▸ Or.inl hx))

/-- **Prop. l2**: at four, counts `2, 2, 2` are impossible -/
theorem l2_false (M : CircleModel F) (hα : M.α = 1 / 4) (hS : NoSemicircles M) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hi : M.cnt i = 2) (hj : M.cnt j = 2)
    (hk : M.cnt k = 2) : False := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hN4 := N_eq_four M hα
  obtain ⟨s, e, hs, hX, lam, θ, hlam, hθ, -, -, hmarg⟩ := exists_contact_weights M
  have hsum := M.sumEq i j k hij hjk hik
  set g : Fin (M.cnt k) → ℝ := fun w => snext M.N (M.cnt k) (s k) w - e k w
  set H : Fin (M.cnt k) → Set (AddCircle M.N) := fun w => -(arc M.N (e k w) (g w))
  set cell : Fin (M.cnt i) → Fin (M.cnt j) → Set (AddCircle M.N) := fun x y =>
    arc M.N (s i x + s j y) ((e i x - s i x) + (e j y - s j y))
  have hg0 : ∀ w, 0 < g w := fun w => by simp only [g]; linarith [(hs k).e_lt_snext w.2]
  have pA : ∀ x : Fin (M.cnt i), 0 < e i x - s i x := fun x => by linarith [(hs i).lt_se x x.2]
  have pB : ∀ y : Fin (M.cnt j), 0 < e j y - s j y := fun y => by linarith [(hs j).lt_se y y.2]
  have lsum : ∀ i', ∑ x : Fin (M.cnt i'), (e i' x - s i' x) = 1 := fun i' =>
    sum_len_one M hα i' (hs i') (hX i')
  set r0 : Fin (M.cnt i) := ⟨0, by omega⟩
  set r1 : Fin (M.cnt i) := ⟨1, by omega⟩
  set s0 : Fin (M.cnt j) := ⟨0, by omega⟩
  set s1 : Fin (M.cnt j) := ⟨1, by omega⟩
  have hr01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
  have hs01 : s0 ≠ s1 := by simp [s0, s1, Fin.ext_iff]
  have hr : ∀ x : Fin (M.cnt i), x = r0 ∨ x = r1 := fun x => by
    rcases x with ⟨x, hx⟩; simp only [r0, r1, Fin.mk.injEq]; omega
  have hsx : ∀ y : Fin (M.cnt j), y = s0 ∨ y = s1 := fun y => by
    rcases y with ⟨y, hy⟩; simp only [s0, s1, Fin.mk.injEq]; omega
  have la1 : (e i r0 - s i r0) + (e i r1 - s i r1) = 1 := by
    have := lsum i; rw [sum_two_of hr01 hr] at this; exact this
  have lb1 : (e j s0 - s j s0) + (e j s1 - s j s1) = 1 := by
    have := lsum j; rw [sum_two_of hs01 hsx] at this; exact this
  have hHd : Pairwise fun w w' => Disjoint (H w) (H w') := gaps_disjoint (hs k)
  have hsumH : M.A i + M.A j = ⋃ w, H w := sum_eq_gaps (hs k) (hX k) hsum
  have hcells : M.A i + M.A j = ⋃ x, ⋃ y, cell x y := by
    rw [hX i, hX j, sunion, sunion, Set.iUnion_add]
    simp_rw [Set.add_iUnion]
    exact iUnion_congr fun x => iUnion_congr fun y => arc_add_arc (pA x).le (pB y).le
  have hcsub : ∀ x y, cell x y ⊆ ⋃ w, H w := fun x y => by
    rw [← hsumH, hcells]
    exact (subset_iUnion (fun y => cell x y) y).trans (subset_iUnion (fun x => ⋃ y, cell x y) x)
  have hcomp : ∀ x y, ∃ w, cell x y ⊆ H w := fun x y =>
    subset_one_of_preconnected (isPreconnected_arc _ _)
      ⟨_, mem_arc_self _ _ (by linarith [pA x, pB y])⟩ H (fun w => (isClosed_arc _ _).neg) hHd (hcsub x y)
  choose cp hcp using hcomp
  have cne : ∀ x y, (cell x y).Nonempty := fun x y => ⟨_, mem_arc_self _ _ (by linarith [pA x, pB y])⟩
  have cpeq : ∀ x y w, cell x y ⊆ H w → cp x y = w := fun x y w h => by
    by_contra hne
    obtain ⟨v, hv⟩ := cne x y
    exact Set.disjoint_left.1 (hHd hne) (hcp x y hv) (h hv)
  have pts : ∀ w, ∀ v ∈ H w, ∃ x y, v ∈ cell x y ∧ cp x y = w := by
    intro w v hv
    have : v ∈ ⋃ x, ⋃ y, cell x y := by rw [← hcells, hsumH]; exact mem_iUnion.2 ⟨w, hv⟩
    obtain ⟨x, hx⟩ := mem_iUnion.1 this
    obtain ⟨y, hy⟩ := mem_iUnion.1 hx
    refine ⟨x, y, hy, ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (hHd hne) (hcp x y hy) hv
  have Hne : ∀ w, (H w).Nonempty := fun w => ⟨_, by
    simp only [H]; rw [neg_arc]; exact mem_arc_self _ _ (hg0 w).le⟩
  have hHneg : ∀ w, H w = arc M.N (-(e k w + g w)) (g w) := fun w => neg_arc _ _
  -- no component consists of one cell
  have nosingle := fun w x y => l2_no_single M hα hij hjk hik hi hj hk hs hX lam θ hlam hθ hmarg w x y
  set w0 := cp r0 s0
  obtain ⟨w1, hw10, hw⟩ := fin_two_cases hk w0
  have hgsum : g w0 + g w1 = 3 := by
    have := (hs k).sum_gaps; rw [lsum k] at this
    rw [← sum_two_of hw10.symm hw g]; simp only [g]; rw [this, hN4]; norm_num
  have hgN : ∀ w, g w < M.N := fun w => by
    rcases hw w with h | h <;> rw [h, hN4] <;> linarith [hg0 w0, hg0 w1]
  have hsub : ∀ x y, cell x y ⊆ H (cp x y) := hcp
  have cellw : ∀ {x y w}, cp x y = w → cell x y ⊆ arc M.N (-(e k w + g w)) (g w) := fun {x y w} h => by
    rw [← hHneg, ← h]; exact hcp x y
  have hgsum' : g w0 + g w1 = 3 := hgsum
  -- (a) two cells of a row in `w0`
  by_cases hA : cp r0 s1 = w0
  · have notr0 : ∀ y, cp r0 y ≠ w1 := fun y hy => by
      rcases hsx y with h | h <;> rw [h] at hy
      · exact hw10 hy.symm
      · exact hw10 (hy.symm.trans hA)
    have inw1 : ∀ x y, cp x y = w1 → x = r1 := fun x y h => by
      rcases hr x with hx | hx
      · rw [hx] at h; exact absurd h (notr0 y)
      · exact hx
    have hA1 : cp r1 s0 = w1 ∧ cp r1 s1 = w1 := by
      by_contra hno
      obtain ⟨v, hv⟩ := Hne w1
      obtain ⟨x', y', -, hx'⟩ := pts w1 v hv
      have ex' := inw1 x' y' hx'
      apply nosingle w1 r1 y'
      intro x'' y'' hc
      have h1 := cpeq x'' y'' w1 hc
      have ex'' := inw1 x'' y'' h1
      refine ⟨ex'', ?_⟩
      by_contra hy
      apply hno
      rw [ex'] at hx'; rw [ex''] at h1
      rcases hsx y' with e1 | e1 <;> rcases hsx y'' with e2 | e2
      · exact absurd (e2.trans e1.symm) hy
      · rw [e1] at hx'; rw [e2] at h1; exact ⟨hx', h1⟩
      · rw [e1] at hx'; rw [e2] at h1; exact ⟨h1, hx'⟩
      · exact absurd (e2.trans e1.symm) hy
    have k0 := row_len (α := s i r0) (β := s j s0) (β' := s j s1) (a := e i r0 - s i r0)
      (c := e j s0 - s j s0) (c' := e j s1 - s j s1) (pB s0) (pB s1) lb1 (pA r0).le (hgN w0)
      (cellw rfl) (cellw hA) ((hs j).disjoint_arcs hs01)
    have k1 := row_len (α := s i r1) (β := s j s0) (β' := s j s1) (a := e i r1 - s i r1)
      (c := e j s0 - s j s0) (c' := e j s1 - s j s1) (pB s0) (pB s1) lb1 (pA r1).le (hgN w1)
      (cellw hA1.1) (cellw hA1.2) ((hs j).disjoint_arcs hs01)
    linarith
  -- (b) two cells of a column in `w0`
  by_cases hB : cp r1 s0 = w0
  · have nots0 : ∀ x, cp x s0 ≠ w1 := fun x hx => by
      rcases hr x with h | h <;> rw [h] at hx
      · exact hw10 hx.symm
      · exact hw10 (hx.symm.trans hB)
    have inw1 : ∀ x y, cp x y = w1 → y = s1 := fun x y h => by
      rcases hsx y with hy | hy
      · rw [hy] at h; exact absurd h (nots0 x)
      · exact hy
    have hB1 : cp r0 s1 = w1 ∧ cp r1 s1 = w1 := by
      by_contra hno
      obtain ⟨v, hv⟩ := Hne w1
      obtain ⟨x', y', -, hx'⟩ := pts w1 v hv
      have ey' := inw1 x' y' hx'
      apply nosingle w1 x' s1
      intro x'' y'' hc
      have h1 := cpeq x'' y'' w1 hc
      have ey'' := inw1 x'' y'' h1
      refine ⟨?_, ey''⟩
      by_contra hx
      apply hno
      rw [ey'] at hx'; rw [ey''] at h1
      rcases hr x' with e1 | e1 <;> rcases hr x'' with e2 | e2
      · exact absurd (e2.trans e1.symm) hx
      · rw [e1] at hx'; rw [e2] at h1; exact ⟨hx', h1⟩
      · rw [e1] at hx'; rw [e2] at h1; exact ⟨h1, hx'⟩
      · exact absurd (e2.trans e1.symm) hx
    have sw : ∀ {x y w}, cp x y = w →
        arc M.N (s j y + s i x) ((e j y - s j y) + (e i x - s i x)) ⊆ arc M.N (-(e k w + g w)) (g w) :=
      fun {x y w} h => by
        have := cellw h
        simp only [cell] at this
        rwa [add_comm (s i x), add_comm (e i x - s i x)] at this
    have k0 := row_len (α := s j s0) (β := s i r0) (β' := s i r1) (a := e j s0 - s j s0)
      (c := e i r0 - s i r0) (c' := e i r1 - s i r1) (pA r0) (pA r1) la1 (pB s0).le (hgN w0)
      (sw rfl) (sw hB) ((hs i).disjoint_arcs hr01)
    have k1 := row_len (α := s j s1) (β := s i r0) (β' := s i r1) (a := e j s1 - s j s1)
      (c := e i r0 - s i r0) (c' := e i r1 - s i r1) (pA r0) (pA r1) la1 (pB s1).le (hgN w1)
      (sw hB1.1) (sw hB1.2) ((hs i).disjoint_arcs hr01)
    linarith
  -- (c) the diagonal case
  have hA' : cp r0 s1 = w1 := by rcases hw (cp r0 s1) with h | h; exacts [absurd h hA, h]
  have hB' : cp r1 s0 = w1 := by rcases hw (cp r1 s0) with h | h; exacts [absurd h hB, h]
  have hC' : cp r1 s1 = w0 := by
    by_contra hne
    have h11 : cp r1 s1 = w1 := by rcases hw (cp r1 s1) with h | h; exacts [absurd h hne, h]
    apply nosingle w0 r0 s0
    intro x y hc
    have h1 := cpeq x y w0 hc
    rcases hr x with ex | ex <;> rcases hsx y with ey | ey <;> rw [ex, ey] at h1 ⊢
    · exact ⟨rfl, rfl⟩
    · exact absurd (hA'.symm.trans h1) hw10
    · exact absurd (hB'.symm.trans h1) hw10
    · exact absurd (h11.symm.trans h1) hw10
  have Q0 : cell r0 s0 ∪ cell r1 s1 = H w0 := by
    refine Set.Subset.antisymm (union_subset (hcp r0 s0) (hC' ▸ hcp r1 s1)) ?_
    intro v hv
    obtain ⟨x, y, hv', hxy⟩ := pts w0 v hv
    rcases hr x with ex | ex <;> rcases hsx y with ey | ey <;> rw [ex, ey] at hv' hxy
    · exact Or.inl hv'
    · exact absurd (hA'.symm.trans hxy) hw10
    · exact absurd (hB'.symm.trans hxy) hw10
    · exact Or.inr hv'
  have Q1 : cell r0 s1 ∪ cell r1 s0 = H w1 := by
    refine Set.Subset.antisymm (union_subset (hA' ▸ hcp r0 s1) (hB' ▸ hcp r1 s0)) ?_
    intro v hv
    obtain ⟨x, y, hv', hxy⟩ := pts w1 v hv
    rcases hr x with ex | ex <;> rcases hsx y with ey | ey <;> rw [ex, ey] at hv' hxy
    · exact absurd hxy.symm hw10
    · exact Or.inl hv'
    · exact Or.inr hv'
    · exact absurd (hC'.symm.trans hxy).symm hw10
  -- coordinates
  set α := s i r0
  set a := e i r0 - s i r0
  set b := e i r1 - s i r1
  set sv := s i r1 - s i r0 - 2
  set β := s j s0
  set c := e j s0 - s j s0
  set d := e j s1 - s j s1
  set v := s j s1 - s j s0 - 2
  have r0v : ((r0 : Fin (M.cnt i)) : ℕ) = 0 := rfl
  have r1v : ((r1 : Fin (M.cnt i)) : ℕ) = 1 := rfl
  have s0v : ((s0 : Fin (M.cnt j)) : ℕ) = 0 := rfl
  have s1v : ((s1 : Fin (M.cnt j)) : ℕ) = 1 := rfl
  have hsA := hs i
  have hsB := hs j
  rw [hi] at hsA
  rw [hj] at hsB
  have fA1 : e i 0 < s i 1 := hsA.lt_es 0 (by norm_num)
  have fA2 : e i 1 < s i 0 + M.N := hsA.wrap
  have fB1 : e j 0 < s j 1 := hsB.lt_es 0 (by norm_num)
  have fB2 : e j 1 < s j 0 + M.N := hsB.wrap
  have hs1 : a - 2 < sv := by simp only [a, sv, r0v, r1v]; linarith
  have hs2 : sv < 2 - b := by simp only [b, sv, r0v, r1v]; linarith
  have hv1 : c - 2 < v := by simp only [c, v, s0v, s1v]; linarith
  have hv2 : v < 2 - d := by simp only [d, v, s0v, s1v]; linarith
  have hAi : M.A i = arc M.N α a ∪ arc M.N (α + 2 + sv) b := by
    have := hX i
    rw [hi, sunion_two] at this
    rw [this]; simp only [α, a, b, sv, r0v, r1v]; congr 2; ring
  have hBj : M.A j = arc M.N β c ∪ arc M.N (β + 2 + v) d := by
    have := hX j
    rw [hj, sunion_two] at this
    rw [this]; simp only [β, c, d, v, s0v, s1v]; congr 2; ring
  have e11 : cell r0 s0 = arc M.N (α + β) (a + c) := rfl
  have e22 : cell r1 s1 = arc M.N (α + β + 4 + sv + v) (b + d) := by
    simp only [cell]; congr 1; simp only [α, β, sv, v]; ring
  have e12 : cell r0 s1 = arc M.N (α + β + 2 + v) (a + d) := by
    simp only [cell]; congr 1; simp only [α, β, v]; ring
  have e21 : cell r1 s0 = arc M.N (α + β + 2 + sv) (b + c) := by
    simp only [cell]; congr 1; simp only [α, β, sv]; ring
  have pc : ∀ w, IsPreconnected (H w) := fun w => by rw [hHneg]; exact isPreconnected_arc _ _
  have i1 := meet_of_union (pc w0) (cne r0 s0) (cne r1 s1) (isClosed_arc _ _) (isClosed_arc _ _) Q0
  have i2 := meet_of_union (pc w1) (cne r0 s1) (cne r1 s0) (isClosed_arc _ _) (isClosed_arc _ _) Q1
  have d1 : Disjoint (cell r0 s0 ∪ cell r1 s1) (cell r0 s1 ∪ cell r1 s0) := by
    rw [Q0, Q1]; exact hHd hw10.symm
  rw [e11, e22] at i1 Q0
  rw [e12, e21] at i2 Q1
  rw [e11, e22, e12, e21] at d1
  rw [hHneg] at Q0 Q1
  obtain ⟨h2A, h2B, h2C⟩ := l2_double hN4 (pA r0) (pA r1) (pB s0) (pB s1) la1 lb1 hs1 hs2 hv1 hv2
    hAi hBj i1 i2 d1 Q0 Q1 (hg0 w0).le (hg0 w1).le hgsum hsum (core_sub_closure_interior M k)
  refine hS 2 (by norm_num) fun q => ?_
  rw [show M.N / 2 = 2 by rw [hN4]; norm_num]
  rcases fin3_cover i j k hij hjk hik q with rfl | rfl | rfl
  exacts [h2A, h2B, h2C]

end BridgePlan.Contact
