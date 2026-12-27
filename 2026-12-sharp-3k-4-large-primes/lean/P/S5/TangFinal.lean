import P.S5.TangCore
import P.S5.RootsCount

/-!
# S5/TangFinal — B5.8 (corrected) from named inputs

**Statement finding (B5.8, second correction).** `TangencyHyp` assumed only `MarkedNbhd` (the
conclusion of B5.7). That is not enough for the source's argument: `MarkedNbhd`'s (a) holds at one
fixed radius (the good point must be found within any smaller radius), and it carries no derivative
information at the moved marked points (needed for B5.7(b) off the grid). The source works at "a
generic point of the B5.7 neighbourhood" built from a *generic initial tuple*; B5.7's proof constructs
exactly such a tuple (`InitTuple`: `u`-sums zero at the marked roots, `B_l(X0(ξ_s)) ≠ 0`, simple
marked roots). `TangencyHyp'` takes `InitTuple` as its hypothesis.

Named inputs of `tangencyHyp'_of` (owners): `h5` (B3.18, section 3), `CylinderRank'` (B3.9(a)/
w2-a7 Lemma (focaleq)(b): maximal rank on a dense open subset of the cylinder `f_i = 0`, section 3),
`TangencyB39` (B3.9(b), section 3), `MonodromyTransfer` (library: monodromy/Galois group, B5.5),
`hpos` (normalization of the lifts, finding 3 of the width argument).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

/-- the generic initial tuple of B5.7 (as built in its proof) -/
def InitTuple (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (Q m : ℕ) (ξs : Fin m → ℂ)
    (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) : Prop :=
  ∃ B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ, (∀ l, atOne (S3.f l) = uPoly l * B l) ∧
    (∀ l s, listSum l (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0) (ξs s)) = 0) ∧
    (∀ l s, MvPolynomial.eval (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0) (ξs s)) (B l)
      ≠ 0) ∧
    (∀ l s, rootDer (loW MM.T Q) (hiW MM.T Q) Q (S3.f l) ξs ξ0 s ≠ 0)

/-- **section 3 input** (w2-a7, Lemma (focaleq)(b); B3.9): off a proper closed subset `g = 0` of the
cylinder `f_i(z, x_i) = 0` (`g` single-list, homogeneous in `x` — the exceptional set is a cone), some
values of the other two lists give the contraction its maximal rank `2r` -/
def CylinderRank' (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) : Prop :=
  ∃ g : MvPolynomial (ZX m₁ m₂ m₃) ℂ, OnlyList i g ∧ HomogX g ∧ ¬ (S3.f i ∣ g) ∧
    ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), z ≠ 0 → evalZX (z, x) (S3.f i) = 0 → evalZX (z, x) g ≠ 0 →
      ∃ y : Idx m₁ m₂ m₃ → ℂ, (∀ a, listOf a = i → y a = x a) ∧
        (omegaAt MM.T z y).rank = twoR MM.T

/-- **B5.8, corrected** (hypothesis: the initial tuple of B5.7) -/
def TangencyHyp' (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  ∀ (i : Fin 3) (D' : ℝ), DWindow MM S3 i D' →
    ∃ Q₀ : ℕ, ∀ Q, Q.Prime → Q₀ ≤ Q → ∀ ξs : Fin ⌊Q * D'⌋₊ → ℂ, Function.Injective ξs →
      (∀ s, ξs s ^ Q = 1) → ∀ ξ0, InitTuple MM S3 Q _ ξs ξ0 →
        ∀ ε', 0 < ε' → ∃ t ξ, GoodPoint MM S3 i Q _ ξs ξ0 ε' t ξ

theorem uPoly_ne_zero (l : Fin 3) (hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l) :
    (uPoly l : MvPolynomial (Idx m₁ m₂ m₃) ℂ) ≠ 0 := by
  classical
  obtain ⟨a1, ha1⟩ := hl
  intro h0
  have h1 := listSum_eq_eval l (fun a => if a = a1 then (1 : ℂ) else 0)
  rw [h0, map_zero] at h1
  change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), _ = _ at h1
  rw [Finset.sum_ite_eq'] at h1
  simp [ha1] at h1

theorem atOne_ne_zero (l : Fin 3) (hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (h5 : ∃ B, atOne f = uPoly l * B ∧ ¬ uPoly l ∣ B) :
    atOne f ≠ 0 := by
  obtain ⟨B, hB, hBu⟩ := h5
  rw [hB]
  refine mul_ne_zero (uPoly_ne_zero l hl) fun h => hBu (by rw [h]; exact dvd_zero _)

/-- the hypotheses of B5.4 for a projected equation -/
theorem rootHyp_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (l : Fin 3)
    (hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (h5 : ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B) : RootHyp MM.T l (S3.f l) := by
  obtain ⟨⟨hO, -⟩, hI, hL, hH⟩ := S3.hf l
  refine ⟨hO, hL, hI, hH, ?_, h5⟩
  by_contra h0
  push Not at h0
  obtain ⟨c, hc⟩ : ∃ c, S3.f l = MvPolynomial.C c :=
    ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h0)⟩
  obtain ⟨B, hB, hBu⟩ := h5
  have hB' : MvPolynomial.C c = uPoly l * B := by
    rw [← hB, hc, atOne, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have h2 := congrArg (MvPolynomial.eval (0 : Idx m₁ m₂ m₃ → ℂ)) hB'
  rw [MvPolynomial.eval_C, map_mul, ← listSum_eq_eval, (listSum l).map_zero, zero_mul] at h2
  rw [h2, map_zero] at hB'
  have hB := hB'
  have hB0 : B = 0 := (mul_eq_zero.mp hB.symm).resolve_left (uPoly_ne_zero l hl)
  exact hBu (by rw [hB0]; exact dvd_zero _)

/-- `M ≤ Q a` -/
theorem trimCount_le (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) :
    (trimCount MM Q l : ℝ) ≤ Q * MM.T.A.mass := by
  unfold trimCount
  push_cast
  rw [← listMass_eq MM.T MM.balanced l, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := Int.le_ceil ((Q : ℝ) * MM.T.startOf a)
  have h2 := Int.floor_le ((Q : ℝ) * MM.T.endOf a)
  simp only [loW, hiW]
  linarith

/-- **B5.8 (corrected), from the named inputs** (monodromy needed only at primes `Q > deg f_i`) -/
theorem tangencyHyp'_of_large (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a)
    (h5 : ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hcyl : ∀ i, CylinderRank' MM S3 i)
    (hmono : ∀ i, ∃ Q₀ : ℕ, ∀ (Q : ℕ), Q.Prime → Q₀ ≤ Q → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      MonodromyTransfer Q (S3.f i) lo hi)
    (htang : TangencyB39 MM S3) : TangencyHyp' MM S3 := by
  classical
  intro i D' hD
  obtain ⟨hD1, hD2, hD3⟩ := hD
  have ha3 := MM.le_third
  obtain ⟨hc₁, hc₂, hc₃⟩ := MM.counts
  have hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l := by
    intro l; fin_cases l
    · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
  have hD0 : 0 ≤ D' := by linarith
  have hf := rootHyp_of MM S3 i (hne i) (h5 i)
  have hOnly : ∀ l, OnlyList l (S3.f l) := fun l => (S3.hf l).1.1
  set w := width MM.T 1 (S3.f i) with hw_def
  have hwa : MM.T.A.mass < w := by linarith
  have hgap : 0 < w - MM.T.A.mass - D' := by linarith
  obtain ⟨C, hC⟩ := Circle.S5.roots_count MM.T i (S3.f i) hf 1
  obtain ⟨Q₁, hQ₁⟩ := roots_independent_of_monodromy_large MM.T i (S3.f i) hf hwa 1 (hmono i)
  obtain ⟨Q₄₀, hQ₄₀⟩ := injOn_digitSet MM.T 0 1
  obtain ⟨Q₄₁, hQ₄₁⟩ := injOn_digitSet MM.T 1 1
  obtain ⟨Q₄₂, hQ₄₂⟩ := injOn_digitSet MM.T 2 1
  obtain ⟨Q₉, hQ₉⟩ := trimCount_pos MM hpos i (hne i)
  set Q₅ := ⌈∑ v, 2 / (MM.T.endOf v - MM.T.startOf v)⌉₊ with hQ₅
  set Q₆ := ⌈2 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) / (MM.T.A.mass - D')⌉₊ with hQ₆
  set Q₇ := ⌈|C| / (w - MM.T.A.mass - D')⌉₊ with hQ₇
  obtain ⟨g, hgO, hgH, hfg, hgcyl⟩ := hcyl i
  refine ⟨Q₁ + Q₄₀ + Q₄₁ + Q₄₂ + Q₅ + Q₆ + Q₇ + Q₉ + (S3.f i).totalDegree + 1,
    fun Q hQp hQ ξs hinj hroot ξ0 hinit ε' hε' => ?_⟩
  have : Fact Q.Prime := ⟨hQp⟩
  have hQpos : 0 < Q := hQp.pos
  obtain ⟨B, hB, hI1, hI2, hI3⟩ := hinit
  -- windows
  have hQ2 : ∀ v, 2 ≤ (Q : ℝ) * (MM.T.endOf v - MM.T.startOf v) := by
    intro v
    have hev := sub_pos.mpr (startOf_lt_endOf MM.T v)
    have h1' : 2 / (MM.T.endOf v - MM.T.startOf v) ≤ ∑ v, 2 / (MM.T.endOf v - MM.T.startOf v) :=
      Finset.single_le_sum (f := fun v => 2 / (MM.T.endOf v - MM.T.startOf v))
        (fun v _ => div_nonneg (by norm_num) (sub_pos.mpr (startOf_lt_endOf MM.T v)).le)
        (Finset.mem_univ v)
    have h2 := Nat.le_ceil (∑ v, 2 / (MM.T.endOf v - MM.T.startOf v))
    have h3 : (Q₅ : ℝ) ≤ Q := by exact_mod_cast (show Q₅ ≤ Q by omega)
    rw [← div_le_iff₀ hev]
    linarith
  have hwinN : ∀ l, WindowNear MM.T Q l 1 (loW MM.T Q) (hiW MM.T Q) :=
    windowNear_loW MM.T hpos Q hQ2
  have hlo : ∀ a, 0 ≤ loW MM.T Q a := fun a => (hwinN (listOf a) a rfl).1
  have hwin : ∀ a, loW MM.T Q a ≤ hiW MM.T Q a := fun a => (hwinN (listOf a) a rfl).2.1
  have hres : ∀ l : Fin 3, Set.InjOn (fun d : Idx m₁ m₂ m₃ × ℕ => (d.2 : ZMod Q))
      (digitSet l (loW MM.T Q) (hiW MM.T Q)) := by
    intro l; fin_cases l
    · exact hQ₄₀ Q (by omega) _ _ (hwinN 0)
    · exact hQ₄₁ Q (by omega) _ _ (hwinN 1)
    · exact hQ₄₂ Q (by omega) _ _ (hwinN 2)
  have hQ6' : 2 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) ≤ Q * (MM.T.A.mass - D') := by
    have hpos' : 0 < MM.T.A.mass - D' := by linarith
    have h2 := Nat.le_ceil (2 * (Fintype.card (Idx m₁ m₂ m₃) : ℝ) / (MM.T.A.mass - D'))
    have h3 : (Q₆ : ℝ) ≤ Q := by exact_mod_cast (show Q₆ ≤ Q by omega)
    rw [← div_le_iff₀ hpos']
    linarith
  have hm : ∀ l, ⌊(Q : ℝ) * D'⌋₊ ≤ (digitSet l (loW MM.T Q) (hiW MM.T Q)).card := fun l =>
    floor_le_card_digitSet MM.T MM.balanced l D' hD2 hD0 Q hQ6' fun a _ => ⟨hlo a, hwin a⟩
  have hint : ∀ l, InterpOK (loW MM.T Q) (hiW MM.T Q) ξs l := fun l =>
    interpOK_of Q _ _ l (hres l) ξs hroot hinj (hm l)
  -- the generic conditions of list `i`
  have hQf : (S3.f i).totalDegree < Q := by omega
  obtain ⟨hirr, hcount⟩ := hC Q hQp hQf _ _ (hwinN i)
  have hav := root_avoid (Q := Q) (loW MM.T Q) (hiW MM.T Q) (S3.f i) g hirr hf.2.1.1 hf.2.2.2.1 hgH
    (fun c _ a _ => ⟨hlo a, hwin a⟩) (fun c _ a _ => ⟨hlo a, hwin a⟩) hfg
  have hgen := listGood_generic MM S3 i Q hQpos g C hcount
    (hQ₁ Q hQp (by omega) _ _ (hwinN i)) hav
    (fun ζ' hζ => generic_eval_ne Q hQpos _ _ hwin (S3.f i) (atOne_ne_zero i (hne i) _ (h5 i)) ζ' hζ)
  -- the count
  have hcnt : ∀ N : ℕ, |(N : ℝ) - Q * w| ≤ C →
      ((⌊(Q : ℝ) * D'⌋₊ : ℕ) : ℤ) + trimCount MM Q i ≤ N := by
    intro N hN
    have h1 : (⌊(Q : ℝ) * D'⌋₊ : ℝ) ≤ Q * D' := Nat.floor_le (by positivity)
    have h2 := trimCount_le MM Q i
    have h3 : (Q : ℝ) * w - C ≤ N := by rw [abs_le] at hN; linarith
    have h4 : |C| / (w - MM.T.A.mass - D') ≤ Q := by
      have := Nat.le_ceil (|C| / (w - MM.T.A.mass - D'))
      have h5' : (Q₇ : ℝ) ≤ Q := by exact_mod_cast (show Q₇ ≤ Q by omega)
      linarith
    rw [div_le_iff₀ hgap] at h4
    have h6 := le_abs_self C
    have : ((⌊(Q : ℝ) * D'⌋₊ : ℝ) + (trimCount MM Q i : ℝ)) ≤ N := by nlinarith
    exact_mod_cast this
  obtain ⟨t, ξ, hrp⟩ := rankPoint_core MM S3 i Q hQp ξs ξ0 hlo hwin hOnly B hB hroot hinj hI1 hI2 hI3
    hint g hgO hgcyl C hgen hcnt hne ε' hε'
  exact ⟨t, ξ, goodPoint_of_rankPoint' MM S3 htang i Q _ ξs ξ0 ε' t ξ hrp (hQ₉ Q (by omega))⟩

/-- **B5.8 (corrected), from the named inputs** -/
theorem tangencyHyp'_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T)
    (hpos : ∀ a, 0 ≤ MM.T.startOf a)
    (h5 : ∀ l, ∃ B, atOne (S3.f l) = uPoly l * B ∧ ¬ uPoly l ∣ B)
    (hcyl : ∀ i, CylinderRank' MM S3 i)
    (hmono : ∀ i (Q : ℕ), Q.Prime → ∀ lo hi, WindowNear MM.T Q i 1 lo hi →
      MonodromyTransfer Q (S3.f i) lo hi)
    (htang : TangencyB39 MM S3) : TangencyHyp' MM S3 :=
  tangencyHyp'_of_large MM S3 hpos h5 hcyl (fun i => ⟨0, fun Q hQ _ => hmono i Q hQ⟩) htang

end Circle.S5c
