import P.Grid.Digits

/-!
# Grid/PairOffsets — B2.12, from the values at a unit to equal starts
(minimuminputs.md l.106–135)

`const_of_fullRank`: if `x_i + y_j` depends only on `k` over the left contacts `(i, j, k)`, full left
rank makes `x` and `y` constant (the solution space of the incidence system is spanned by the two
trivial solutions).

`pairOffsets_of_values`: on a grid containing all starts and ends (`Q b, Q e ∈ ℤ`), suppose
`A_i + B_j + (u+v)/Q` depends only on the residue of `u + v` over representatives `u ∈ I_{Ai}`,
`v ∈ I_{Bj}` (the conclusion of `unit_values_at`). Then (left contacts and full left rank)
`A_i + b_i` and `B_j + b'_j` are constant, and two pair intervals `[b_i + b'_j, e_i + e'_j]` that meet
modulo one have starts differing by exactly the integer translation (`PairOffsets`): "all intervals
in a component of `A + B` have the same start".
-/

open Finset Matrix

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- pair intervals meeting modulo one: their starts differ by the same integer -/
def PairOffsets (T : Trio m₁ m₂ m₃) : Prop :=
  ∀ (i i' : Fin m₁) (j j' : Fin m₂) (x x' : ℝ),
    x ∈ Set.Icc (T.A.b i + T.B.b j) (T.A.e i + T.B.e j) →
    x' ∈ Set.Icc (T.A.b i' + T.B.b j') (T.A.e i' + T.B.e j') →
    (∃ n : ℤ, x - x' = n) →
    (T.A.b i + T.B.b j) - (T.A.b i' + T.B.b j') = x - x'

theorem incidence_dot (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) (x : Fin m₁ → ℝ) (y : Fin m₂ → ℝ)
    (z : Fin m₃ → ℝ) :
    Trio.incidence i j k ⬝ᵥ Sum.elim x (Sum.elim y z) = x i + y j + z k := by
  simp [Trio.incidence, dotProduct, Fintype.sum_sum_type, Pi.single_apply, add_assoc]

/-- **full left rank**: only the trivial solutions -/
theorem const_of_fullRank (T : Trio m₁ m₂ m₃) (hfr : T.FullRank T.LeftContact)
    (h1 : 0 < m₁) (h2 : 0 < m₂) (x : Fin m₁ → ℝ) (y : Fin m₂ → ℝ)
    (hxy : ∀ i j k i' j', T.LeftContact i j k → T.LeftContact i' j' k → x i + y j = x i' + y j') :
    (∀ i i', x i = x i') ∧ ∀ j j', y j = y j' := by
  classical
  set ι := Fin m₁ ⊕ Fin m₂ ⊕ Fin m₃
  let z : Fin m₃ → ℝ := fun k =>
    if h : ∃ ij : Fin m₁ × Fin m₂, T.LeftContact ij.1 ij.2 k then -(x h.choose.1 + y h.choose.2) else 0
  have hz : ∀ i j k, T.LeftContact i j k → x i + y j + z k = 0 := by
    intro i j k hc
    have h : ∃ ij : Fin m₁ × Fin m₂, T.LeftContact ij.1 ij.2 k := ⟨(i, j), hc⟩
    simp only [z, dif_pos h]
    rw [hxy i j k _ _ hc h.choose_spec]; ring
  -- the incidence matrix on the contacts
  let Cs := {t : Fin m₁ × Fin m₂ × Fin m₃ // T.LeftContact t.1 t.2.1 t.2.2}
  let M : Matrix Cs ι ℝ := Matrix.of fun t => Trio.incidence t.1.1 t.1.2.1 t.1.2.2
  have hrows : Set.range M.row = {r | ∃ i j k, T.LeftContact i j k ∧ r = Trio.incidence i j k} := by
    ext r; constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, _, _, t.2, rfl⟩
    · rintro ⟨i, j, k, hc, rfl⟩; exact ⟨⟨(i, j, k), hc⟩, rfl⟩
  have hrank : M.rank = m₁ + m₂ + m₃ - 2 := by
    rw [← finrank_span_range_row, hrows]; exact hfr
  have hker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [finrank_range_mulVecLin, hrank, Module.finrank_fintype_fun_eq_card] at this
    have hc : Fintype.card ι = m₁ + m₂ + m₃ := by simp [ι, add_assoc]
    rw [hc] at this
    have := T.A.pos ⟨0, h1⟩
    omega
  have hmem : ∀ x' : Fin m₁ → ℝ, ∀ y' : Fin m₂ → ℝ, ∀ z' : Fin m₃ → ℝ,
      (∀ i j k, T.LeftContact i j k → x' i + y' j + z' k = 0) →
      Sum.elim x' (Sum.elim y' z') ∈ LinearMap.ker M.mulVecLin := by
    intro x' y' z' h
    rw [LinearMap.mem_ker, mulVecLin_apply]
    funext t
    simp only [M, mulVec, of_apply, Pi.zero_apply]
    rw [incidence_dot]; exact h _ _ _ t.2
  set t1 : ι → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0) (fun _ => -1))
  set t2 : ι → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => -1))
  have ht1 := hmem (fun _ => 1) (fun _ => 0) (fun _ => -1) (fun _ _ _ _ => by ring)
  have ht2 := hmem (fun _ => 0) (fun _ => 1) (fun _ => -1) (fun _ _ _ _ => by ring)
  have hind : LinearIndependent ℝ ![t1, t2] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have e1 := congrFun hab (Sum.inl ⟨0, h1⟩)
    have e2 := congrFun hab (Sum.inr (Sum.inl ⟨0, h2⟩))
    simp [t1, t2] at e1 e2
    exact ⟨e1, e2⟩
  have hspan : Submodule.span ℝ {t1, t2} = LinearMap.ker M.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      intro v hv
      rcases hv with rfl | rfl
      · exact ht1
      · exact ht2
    · have hset : ({t1, t2} : Set (ι → ℝ)) = Set.range ![t1, t2] := by
        ext v; simp [eq_comm, or_comm]
      rw [hker, hset, finrank_span_eq_card hind]; simp
  have hv := hmem x y z hz
  rw [← hspan, Submodule.mem_span_pair] at hv
  obtain ⟨a, b, hab⟩ := hv
  refine ⟨fun i i' => ?_, fun j j' => ?_⟩
  · have e := congrFun hab (Sum.inl i); have e' := congrFun hab (Sum.inl i')
    simp [t1, t2] at e e'
    rw [← e, ← e']
  · have e := congrFun hab (Sum.inr (Sum.inl j)); have e' := congrFun hab (Sum.inr (Sum.inl j'))
    simp [t1, t2] at e e'
    rw [← e, ← e']

theorem mem_arcReps_true {m : ℕ} {Q : ℕ} {X : ArcList m} {i : Fin m} {zb ze : ℤ}
    (hb : (Q : ℝ) * X.b i = zb) (he : (Q : ℝ) * X.e i = ze) (u : ℤ) :
    u ∈ arcReps Q X true i ↔ zb ≤ u ∧ u ≤ ze := by
  simp [arcReps, hb, he]

theorem le_of_int_eq {m : ℕ} {Q : ℕ} (hQ : (0 : ℝ) < Q) {X : ArcList m} {i : Fin m} {zb ze : ℤ}
    (hb : (Q : ℝ) * X.b i = zb) (he : (Q : ℝ) * X.e i = ze) : zb ≤ ze := by
  have h := X.pos i
  have : (zb : ℝ) ≤ ze := by rw [← hb, ← he]; nlinarith
  exact_mod_cast this

theorem cast_div_eq {Q : ℕ} (hQc : (Q : ℂ) ≠ 0) {z : ℤ} {r : ℝ} (h : (Q : ℝ) * r = z) :
    (z : ℂ) / Q = r := by
  have : (z : ℂ) = Q * (r : ℂ) := by
    have := congrArg (fun t : ℝ => (t : ℂ)) h
    push_cast at this; rw [← this]
  rw [this]; field_simp

/-- **from the values at a unit to equal starts** -/
theorem pairOffsets_of_values (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (hA : ∀ i, (∃ z : ℤ, (Q : ℝ) * MM.T.A.b i = z) ∧ ∃ z : ℤ, (Q : ℝ) * MM.T.A.e i = z)
    (hB : ∀ j, (∃ z : ℤ, (Q : ℝ) * MM.T.B.b j = z) ∧ ∃ z : ℤ, (Q : ℝ) * MM.T.B.e j = z)
    (hC : ∀ k, ∃ z : ℤ, (Q : ℝ) * MM.T.C.b k = z)
    (α : Fin m₁ → ℂ) (β : Fin m₂ → ℂ)
    (hval : ∀ (i i' : Fin m₁) (j j' : Fin m₂), ∀ uu ∈ arcReps Q MM.T.A true i,
      ∀ vv ∈ arcReps Q MM.T.B true j, ∀ uu' ∈ arcReps Q MM.T.A true i',
      ∀ vv' ∈ arcReps Q MM.T.B true j', ((uu + vv : ℤ) : ZMod Q) = ((uu' + vv' : ℤ) : ZMod Q) →
        α i + β j + ((uu + vv : ℤ) : ℂ) / Q = α i' + β j' + ((uu' + vv' : ℤ) : ℂ) / Q) :
    PairOffsets MM.T := by
  classical
  choose ab hab using fun i => (hA i).1
  choose ae hae using fun i => (hA i).2
  choose bb hbb using fun j => (hB j).1
  choose be hbe using fun j => (hB j).2
  choose cb hcb using hC
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  have memA := fun i => mem_arcReps_true (hab i) (hae i)
  have memB := fun j => mem_arcReps_true (hbb j) (hbe j)
  have leA := fun i => le_of_int_eq hQ (hab i) (hae i)
  have leB := fun j => le_of_int_eq hQ (hbb j) (hbe j)
  have hm1 : 0 < m₁ := by have := MM.counts; omega
  have hm2 : 0 < m₂ := by have := MM.counts; omega
  -- step 1: left contacts and full left rank
  set x : Fin m₁ → ℂ := fun i => α i + MM.T.A.b i
  set y : Fin m₂ → ℂ := fun j => β j + MM.T.B.b j
  have hres : ∀ i j k, MM.T.LeftContact i j k → ab i + bb j + cb k = Q * MM.T.K i j k := by
    intro i j k hc
    have h := congrArg (fun t => (Q : ℝ) * t) hc
    simp only [mul_add, hab, hbb, hcb] at h
    exact_mod_cast h
  have hxy : ∀ i j k i' j', MM.T.LeftContact i j k → MM.T.LeftContact i' j' k →
      x i + y j = x i' + y j' := by
    intro i j k i' j' hc hc'
    have hr : ((ab i + bb j : ℤ) : ZMod Q) = ((ab i' + bb j' : ℤ) : ZMod Q) := by
      rw [show ab i + bb j = Q * MM.T.K i j k - cb k by linarith [hres i j k hc],
        show ab i' + bb j' = Q * MM.T.K i' j' k - cb k by linarith [hres i' j' k hc']]
      push_cast; simp
    have e := hval i i' j j' (ab i) ((memA i _).2 ⟨le_refl _, leA i⟩) (bb j)
      ((memB j _).2 ⟨le_refl _, leB j⟩) (ab i') ((memA i' _).2 ⟨le_refl _, leA i'⟩) (bb j')
      ((memB j' _).2 ⟨le_refl _, leB j'⟩) hr
    have h1 : ((ab i + bb j : ℤ) : ℂ) / Q = MM.T.A.b i + MM.T.B.b j := by
      push_cast; rw [add_div, cast_div_eq hQc (hab i), cast_div_eq hQc (hbb j)]
    have h2 : ((ab i' + bb j' : ℤ) : ℂ) / Q = MM.T.A.b i' + MM.T.B.b j' := by
      push_cast; rw [add_div, cast_div_eq hQc (hab i'), cast_div_eq hQc (hbb j')]
    rw [h1, h2] at e
    simp only [x, y]; linear_combination e
  have hre := const_of_fullRank MM.T MM.leftRank hm1 hm2 (fun i => (x i).re) (fun j => (y j).re)
    (fun i j k i' j' hc hc' => by
      have := congrArg Complex.re (hxy i j k i' j' hc hc'); simpa using this)
  have him := const_of_fullRank MM.T MM.leftRank hm1 hm2 (fun i => (x i).im) (fun j => (y j).im)
    (fun i j k i' j' hc hc' => by
      have := congrArg Complex.im (hxy i j k i' j' hc hc'); simpa using this)
  have hx : ∀ i i', x i = x i' := fun i i' => Complex.ext (hre.1 i i') (him.1 i i')
  have hy : ∀ j j', y j = y j' := fun j j' => Complex.ext (hre.2 j j') (him.2 j j')
  -- step 2: pair intervals meeting modulo one
  intro i i' j j' X X' hX hX' ⟨n, hn⟩
  have hS : ((ab i + bb j : ℤ) : ℝ) = Q * (MM.T.A.b i + MM.T.B.b j) := by
    push_cast; rw [← hab, ← hbb]; ring
  have hE : ((ae i + be j : ℤ) : ℝ) = Q * (MM.T.A.e i + MM.T.B.e j) := by
    push_cast; rw [← hae, ← hbe]; ring
  have hS' : ((ab i' + bb j' : ℤ) : ℝ) = Q * (MM.T.A.b i' + MM.T.B.b j') := by
    push_cast; rw [← hab, ← hbb]; ring
  have hE' : ((ae i' + be j' : ℤ) : ℝ) = Q * (MM.T.A.e i' + MM.T.B.e j') := by
    push_cast; rw [← hae, ← hbe]; ring
  obtain ⟨hX1, hX2⟩ := hX
  obtain ⟨hX1', hX2'⟩ := hX'
  have i1 : ab i + bb j ≤ ae i' + be j' + Q * n := by
    have : ((ab i + bb j : ℤ) : ℝ) ≤ ((ae i' + be j' + Q * n : ℤ) : ℝ) := by
      rw [hS]; push_cast; rw [← hae, ← hbe]; nlinarith
    exact_mod_cast this
  have i2 : ab i' + bb j' + Q * n ≤ ae i + be j := by
    have : ((ab i' + bb j' + Q * n : ℤ) : ℝ) ≤ ((ae i + be j : ℤ) : ℝ) := by
      rw [hE]; push_cast; rw [← hab, ← hbb]; nlinarith
    exact_mod_cast this
  have la := leA i; have lb := leB j; have la' := leA i'; have lb' := leB j'
  set w := max (ab i + bb j) (ab i' + bb j' + Q * n)
  set uu := min (ae i) (w - bb j)
  set uu' := min (ae i') (w - Q * n - bb j')
  have huu : uu ∈ arcReps Q MM.T.A true i := (memA i _).2 ⟨by omega, by omega⟩
  have hvv : w - uu ∈ arcReps Q MM.T.B true j := (memB j _).2 ⟨by omega, by omega⟩
  have huu' : uu' ∈ arcReps Q MM.T.A true i' := (memA i' _).2 ⟨by omega, by omega⟩
  have hvv' : w - Q * n - uu' ∈ arcReps Q MM.T.B true j' := (memB j' _).2 ⟨by omega, by omega⟩
  have hr : ((uu + (w - uu) : ℤ) : ZMod Q) = ((uu' + (w - Q * n - uu') : ℤ) : ZMod Q) := by
    rw [show uu + (w - uu) = w by ring, show uu' + (w - Q * n - uu') = w - Q * n by ring]
    push_cast; simp
  have e := hval i i' j j' uu huu (w - uu) hvv uu' huu' (w - Q * n - uu') hvv' hr
  rw [show uu + (w - uu) = w by ring, show uu' + (w - Q * n - uu') = w - Q * n by ring] at e
  have hxi := hx i i'
  have hyj := hy j j'
  simp only [x, y] at hxi hyj
  have hc : (((MM.T.A.b i + MM.T.B.b j) - (MM.T.A.b i' + MM.T.B.b j') : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    push_cast at e ⊢
    have hd : ((w : ℂ) - Q * n) / Q = (w : ℂ) / Q - n := by field_simp
    rw [hd] at e
    linear_combination hxi + hyj - e
  rw [hn]
  exact_mod_cast hc

theorem int_of_den_dvd {Q : ℕ} {q : ℚ} (h : q.den ∣ Q) : ∃ z : ℤ, (Q : ℝ) * (q : ℝ) = z := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  have h1 : ((q.den : ℚ) * q : ℚ) = q.num := Rat.den_mul_eq_num q
  have h2 : ((q.den : ℝ) * (q : ℝ)) = q.num := by exact_mod_cast h1
  push_cast
  rw [mul_comm (q.den : ℝ) t, mul_assoc, h2]

/-- a common denominator of the starts and ends of `A`, `B` and the starts of `C` -/
theorem exists_common_den (MM : MatchedMinimum m₁ m₂ m₃) : ∃ D : ℕ, 0 < D ∧ ∀ Q : ℕ, D ∣ Q →
    (∀ i, (∃ z : ℤ, (Q : ℝ) * MM.T.A.b i = z) ∧ ∃ z : ℤ, (Q : ℝ) * MM.T.A.e i = z) ∧
    (∀ j, (∃ z : ℤ, (Q : ℝ) * MM.T.B.b j = z) ∧ ∃ z : ℤ, (Q : ℝ) * MM.T.B.e j = z) ∧
    (∀ k, ∃ z : ℤ, (Q : ℝ) * MM.T.C.b k = z) := by
  classical
  obtain ⟨hA, hB, hC⟩ := MM.rational
  choose qAb hqAb using fun i => (hA i).1
  choose qAe hqAe using fun i => (hA i).2
  choose qBb hqBb using fun j => (hB j).1
  choose qBe hqBe using fun j => (hB j).2
  choose qCb hqCb using fun k => (hC k).1
  set DA := ∏ i, ((qAb i).den * (qAe i).den)
  set DB := ∏ j, ((qBb j).den * (qBe j).den)
  set DC := ∏ k, (qCb k).den
  refine ⟨DA * DB * DC, by positivity, fun Q hQ => ?_⟩
  have hDA : DA ∣ Q := dvd_trans (dvd_trans (dvd_mul_right DA DB) (dvd_mul_right (DA * DB) DC)) hQ
  have hDB : DB ∣ Q := dvd_trans (dvd_trans (dvd_mul_left DB DA) (dvd_mul_right (DA * DB) DC)) hQ
  have hDC : DC ∣ Q := dvd_trans (dvd_mul_left DC (DA * DB)) hQ
  have pA : ∀ i, (qAb i).den * (qAe i).den ∣ Q := fun i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun i => (qAb i).den * (qAe i).den) (mem_univ i)) hDA
  have pB : ∀ j, (qBb j).den * (qBe j).den ∣ Q := fun j =>
    dvd_trans (Finset.dvd_prod_of_mem (fun j => (qBb j).den * (qBe j).den) (mem_univ j)) hDB
  have pC : ∀ k, (qCb k).den ∣ Q := fun k =>
    dvd_trans (Finset.dvd_prod_of_mem (fun k => (qCb k).den) (mem_univ k)) hDC
  refine ⟨fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, fun k => ?_⟩
  · rw [hqAb]; exact int_of_den_dvd (dvd_trans (dvd_mul_right _ _) (pA i))
  · rw [hqAe]; exact int_of_den_dvd (dvd_trans (dvd_mul_left _ _) (pA i))
  · rw [hqBb]; exact int_of_den_dvd (dvd_trans (dvd_mul_right _ _) (pB j))
  · rw [hqBe]; exact int_of_den_dvd (dvd_trans (dvd_mul_left _ _) (pB j))
  · rw [hqCb]; exact int_of_den_dvd (pC k)

end Circle.Grid
