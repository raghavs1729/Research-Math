import P.S5.TangGen

/-!
# S5/TangCore — the core of B5.8: a `RankPoint` near a nondegenerate initial tuple

graphroots.md l.124–174; w2-a89.tex "Tangency at the unmarked roots". At one prime `Q`, with the
initial tuple of B5.7 (`u`-sums zero at the marked roots, `B_l(X0(ξ_s)) ≠ 0`, simple marked roots,
interpolation on every list), the generic conditions of list `i` (`ListGood`, generic), the section 3
input at the cylinder (`hcyl`) and the root count (`hcnt`), `rankPoint_core` finds, within any radius,
a solution of (3) with:
1. list `i` generic: B5.7(a) (`marked_a`) at a generic point `η` of the list-`i` coefficients;
2. at each `Q`-th root of unity and at each unmarked root of `P = f_i(T^Q, X_i(T))`, the other two
   lists moved by `move_step` (moved B5.7(b), `moved_b`, with the marked points kept) until the
   `u`-sums are nonzero, resp. the rank is `2r` (`hcyl` gives the target values, `root_avoid`
   guarantees that `hcyl` applies); the finitely many open conditions are kept (`fold_conditions`).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle Circle.S5

variable {m₁ m₂ m₃ : ℕ}

theorem exists_other_two (i : Fin 3) :
    ∃ j1 j2 : Fin 3, j1 ≠ i ∧ j2 ≠ i ∧ j1 ≠ j2 ∧ ∀ l : Fin 3, l = i ∨ l = j1 ∨ l = j2 := by
  fin_cases i <;> decide

theorem listSum_eq_eval (l : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ) :
    listSum l v = MvPolynomial.eval v (uPoly l) := (eval_uPoly l v).symm

/-- **the core of B5.8 at one prime** -/
theorem rankPoint_core (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (i : Fin 3) (Q : ℕ)
    (hQp : Q.Prime) {m : ℕ} (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (hlo : ∀ a, 0 ≤ loW MM.T Q a) (hwin : ∀ a, loW MM.T Q a ≤ hiW MM.T Q a)
    (hOnly : ∀ l, OnlyList l (S3.f l))
    (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : ∀ l, atOne (S3.f l) = uPoly l * B l)
    (hξQ : ∀ s, ξs s ^ Q = 1) (hinj : Function.Injective ξs)
    (hI1 : ∀ l s, listSum l (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0) (ξs s)) = 0)
    (hI2 : ∀ l s,
      MvPolynomial.eval (evalFamily (digitFamily (loW MM.T Q) (hiW MM.T Q) ξ0) (ξs s)) (B l) ≠ 0)
    (hI3 : ∀ l s, rootDer (loW MM.T Q) (hiW MM.T Q) Q (S3.f l) ξs ξ0 s ≠ 0)
    (hint : ∀ l, InterpOK (loW MM.T Q) (hiW MM.T Q) ξs l)
    (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hg : OnlyList i g)
    (hcyl : ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), z ≠ 0 → evalZX (z, x) (S3.f i) = 0 →
      evalZX (z, x) g ≠ 0 → ∃ y : Idx m₁ m₂ m₃ → ℂ, (∀ a, listOf a = i → y a = x a) ∧
        (omegaAt MM.T z y).rank = twoR MM.T)
    (C : ℝ) (hgen : Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
      ListGood MM S3 i Q g C (digitFamily (loW MM.T Q) (hiW MM.T Q) (fun a u => ξ (a, u))))
    (hcnt : ∀ N : ℕ, |(N : ℝ) - Q * width MM.T 1 (S3.f i)| ≤ C → (m : ℤ) + trimCount MM Q i ≤ N)
    (hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (ε' : ℝ) (hε' : 0 < ε') :
    ∃ t ξ, RankPoint MM S3 i Q m ξs ξ0 ε' t ξ := by
  classical
  set lo := loW MM.T Q with hlo_def
  set hi := hiW MM.T Q with hhi_def
  have hQ : 0 < Q := hQp.pos
  obtain ⟨j1, j2, hj1, hj2, hj12, hall⟩ := exists_other_two i
  -- 1. radius of the moves
  obtain ⟨ε₁, hε₁, hmov⟩ := moved_b lo hi hlo hwin Q S3.f hOnly ξs ξ0 B hB hξQ hI1 hI2 hint
  -- 2. radius for distinct nonzero marked points
  have hξn : ∀ s, ‖ξs s‖ = 1 := fun s => by
    have h := congrArg (‖·‖) (hξQ s)
    simp only [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hQ.ne').mp h
  obtain ⟨ρt, hρt, hρtle⟩ := exists_pos_le_fintype
    (fun p : Fin m × Fin m => if p.1 = p.2 then (1 / 2 : ℝ) else ‖ξs p.1 - ξs p.2‖ / 2)
    (fun p => by
      split_ifs with h
      · norm_num
      · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne h))) two_pos)
  set ε₂ := min (min ε' ε₁) ρt with hε₂
  have hε₂pos : 0 < ε₂ := lt_min (lt_min hε' hε₁) hρt
  have hε₂ε' : ε₂ ≤ ε' := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₂ε₁ : ε₂ ≤ ε₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε₂ρ : ε₂ ≤ ρt := min_le_right _ _
  -- 3. B5.7(a) for list `i` at radius `ε₂/2`
  have hinterp : ∀ (l : Fin 3) (gg : Fin m → ℂ), ∃ γ : digs lo hi → ℂ,
      (∀ d : digs lo hi, listOf d.1.1 ≠ l → γ d = 0) ∧
      ∀ s, listSum l (evalFamily (pertPoly γ) (ξs s)) = gg s := by
    intro l gg
    obtain ⟨R, hR0, hRw, hRv⟩ := hint l gg
    refine ⟨coefOf _ _ R, fun d hd => ?_, fun s => ?_⟩
    · simp only [coefOf, hR0 _ hd, coeff_zero]
    · rw [← uValL_apply, uValL_coefOf _ _ hlo ξs l l R hR0 hRw s, if_pos rfl]
      exact hRv s
  obtain ⟨δa, hδa, hA⟩ := marked_a lo hi Q S3.f ξs ξ0 B hB hξQ hI1 hI2 hI3 hinterp i (ε₂ / 2)
    (by positivity)
  -- 4. a generic point of list `i` near `ξ0`
  obtain ⟨p, hp0, hp⟩ := hgen
  obtain ⟨ηv, hηv, hηp⟩ := exists_near_eval_ne_zero p hp0 (fun q => ξ0 q.1 q.2) hδa
  let η' : Idx m₁ m₂ m₃ → ℤ → ℂ := fun a u =>
    if u ∈ Finset.Icc (lo a) (hi a) then ηv (a, u) else ξ0 a u
  have hfamη : digitFamily lo hi η' = digitFamily lo hi (fun a u => ηv (a, u)) := by
    funext a
    simp only [digitFamily, η']
    exact Finset.sum_congr rfl fun u hu => by rw [if_pos hu]
  have hgoodη : ListGood MM S3 i Q g C (digitFamily lo hi η') := by rw [hfamη]; exact hp _ hηp
  obtain ⟨t, ξ1, hsys1, hξ1i, ht1, hξ1c⟩ := hA η' (fun a u _ => by
    simp only [η']
    split_ifs
    · exact hηv (a, u)
    · simpa using hδa)
  let ξ1' : Idx m₁ m₂ m₃ → ℤ → ℂ := fun a u =>
    if u ∈ Finset.Icc (lo a) (hi a) then ξ1 a u else ξ0 a u
  have hfam1 : digitFamily lo hi ξ1' = digitFamily lo hi ξ1 := by
    funext a
    simp only [digitFamily, ξ1']
    exact Finset.sum_congr rfl fun u hu => by rw [if_pos hu]
  -- 5. the states
  let Inv : (Idx m₁ m₂ m₃ → ℤ → ℂ) → Prop := fun ξ =>
    MarkedSystem S3.f Q m lo hi t ξ ∧ (∀ a u, listOf a = i → ξ a u = η' a u) ∧
      (∀ a u, u ∉ Finset.Icc (lo a) (hi a) → ξ a u = ξ0 a u) ∧ (∀ a u, ‖ξ a u - ξ0 a u‖ < ε₂)
  have hInv1 : Inv ξ1' := by
    refine ⟨fun l s => ?_, fun a u ha => ?_, fun a u hu => ?_, fun a u => ?_⟩
    · show evalZX _ _ = 0
      rw [hfam1]
      exact hsys1 l s
    · simp only [ξ1']
      split_ifs with hu
      · rw [hξ1i a u ha]
      · simp only [η', if_neg hu]
    · simp only [ξ1', if_neg hu]
    · simp only [ξ1']
      split_ifs
      · exact lt_trans (hξ1c a u) (half_lt_self hε₂pos)
      · simpa using hε₂pos
  have hfam_i : ∀ ξ, Inv ξ → ∀ a, listOf a = i → digitFamily lo hi ξ a = digitFamily lo hi η' a := by
    intro ξ hξ a ha
    simp only [digitFamily, hξ.2.1 a _ ha]
  set P0 := rootPoly Q (S3.f i) (digitFamily lo hi η') with hP0
  have hPξ : ∀ ξ, Inv ξ → rootPoly Q (S3.f i) (digitFamily lo hi ξ) = P0 := fun ξ hξ =>
    rootPoly_congr (hOnly i) Q (hfam_i ξ hξ)
  obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := hgoodη
  -- the marked points
  have hP0t : ∀ s, P0.eval (t s) = 0 := by
    intro s
    rw [← hPξ ξ1' hInv1, eval_rootPoly]
    exact hInv1.1 i s
  have htQ : ∀ s, t s ^ Q ≠ 1 := fun s h => hg5 (t s) h (hP0t s)
  have htc : ∀ s, ‖t s - ξs s‖ < ε₂ := fun s => lt_trans (ht1 s) (half_lt_self hε₂pos)
  have htn : ∀ s, t s ≠ 0 := by
    intro s h0
    have h1 := htc s
    have h2 := hρtle (s, s)
    simp only [if_true] at h2
    rw [h0, zero_sub, norm_neg, hξn s] at h1
    linarith
  have htinj : Function.Injective t := by
    intro s s' hss
    by_contra hne'
    have h2 := hρtle (s, s')
    simp only [if_neg hne'] at h2
    have h3 : ‖ξs s - ξs s'‖ ≤ ‖t s - ξs s‖ + ‖t s' - ξs s'‖ := by
      calc ‖ξs s - ξs s'‖ = ‖(t s' - ξs s') - (t s - ξs s)‖ := by rw [hss]; congr 1; ring
        _ ≤ ‖t s' - ξs s'‖ + ‖t s - ξs s‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith [htc s, htc s']
  -- 6. one move of list `j ≠ i` at a point `x` off the marked points
  have hmove : ∀ ξ, Inv ξ → ∀ j, j ≠ i → ∀ x : ℂ, x ≠ 0 → (∀ s, x ≠ t s) →
      ∀ (q : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (w0 : Idx m₁ m₂ m₃ → ℂ),
      (∀ a, listOf a ≠ j → w0 a = (digitFamily lo hi ξ a).eval x) → MvPolynomial.eval w0 q ≠ 0 →
      ∀ ρ > 0, ∃ ξ', Inv ξ' ∧ (∀ a u, ‖ξ' a u - ξ a u‖ < ρ) ∧
        (∀ a u, listOf a ≠ j → ξ' a u = ξ a u) ∧
        MvPolynomial.eval (evalFamily (digitFamily lo hi ξ') x) q ≠ 0 := by
    intro ξ hξ j hj x hx hxt q w0 hw0 hq ρ hρ
    obtain ⟨σ, hσ, hσle⟩ := exists_pos_le_fintype
      (fun d : digs lo hi => ε₂ - ‖ξ d.1.1 d.1.2 - ξ0 d.1.1 d.1.2‖)
      (fun d => sub_pos.mpr (hξ.2.2.2 _ _))
    have hm := hmov t ξ hξ.1 (fun s => lt_of_lt_of_le (htc s) hε₂ε₁)
      (fun a u => lt_of_lt_of_le (hξ.2.2.2 a u) hε₂ε₁) j x hx hxt
    obtain ⟨ξ', hsys', hoff', hdig', hcl', hq'⟩ :=
      move_step lo hi Q S3.f t ξ j x hm q w0 hw0 hq (min ρ σ) (lt_min hρ hσ)
    refine ⟨ξ', ⟨hsys', fun a u ha => ?_, fun a u hu => ?_, fun a u => ?_⟩,
      fun a u => lt_of_lt_of_le (hcl' a u) (min_le_left _ _), hoff', hq'⟩
    · rw [hoff' a u (by rw [ha]; exact hj.symm)]; exact hξ.2.1 a u ha
    · rw [hdig' a u hu]; exact hξ.2.2.1 a u hu
    · by_cases hu : u ∈ Finset.Icc (lo a) (hi a)
      · have h1 := hσle ⟨(a, u), mem_digs.mpr hu⟩
        have h2 := lt_of_lt_of_le (hcl' a u) (min_le_right _ _)
        calc ‖ξ' a u - ξ0 a u‖ = ‖(ξ' a u - ξ a u) + (ξ a u - ξ0 a u)‖ := by ring_nf
          _ ≤ ‖ξ' a u - ξ a u‖ + ‖ξ a u - ξ0 a u‖ := norm_add_le _ _
          _ < ε₂ := by simp only at h1; linarith
      · rw [hdig' a u hu, hξ.2.2.1 a u hu, sub_self, norm_zero]; exact hε₂pos
  -- 7. the targets and their conditions
  set U := (nzRoots P0).filter (fun r => ∀ s, r ≠ t s) with hU
  let Cond : ℂ → (Idx m₁ m₂ m₃ → ℤ → ℂ) → Prop := fun x ξ =>
    (x ^ Q = 1 → ∀ j, listSum j (evalFamily (digitFamily lo hi ξ) x) ≠ 0) ∧
      (x ∈ U → (omegaAt MM.T (x ^ Q) (evalFamily (digitFamily lo hi ξ) x)).rank = twoR MM.T)
  have hU0 : ∀ x ∈ U, x ≠ 0 := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hUt : ∀ x ∈ U, ∀ s, x ≠ t s := fun x hx => (Finset.mem_filter.mp hx).2
  have hUP : ∀ x ∈ U, P0.eval x = 0 := fun x hx => by
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    exact (mem_roots'.mp (Multiset.mem_toFinset.mp h)).2
  have hUQ : ∀ x ∈ U, x ^ Q ≠ 1 := fun x hx h => hg5 x h (hUP x hx)
  -- list `i` at the roots of unity
  have hlisti : ∀ ξ, Inv ξ → ∀ x : ℂ, x ^ Q = 1 →
      listSum i (evalFamily (digitFamily lo hi ξ) x) ≠ 0 := by
    intro ξ hξ x hx h0
    apply hg5 x hx
    rw [show rootPoly Q (S3.f i) (digitFamily lo hi η') = rootPoly Q (S3.f i) (digitFamily lo hi ξ)
      from (hPξ ξ hξ).symm, eval_rootPoly, hx, ← eval_atOne, hB i, map_mul, ← listSum_eq_eval, h0, zero_mul]
  have hopen : ∀ x ξ, Inv ξ → Cond x ξ → ∃ ρ > 0, ∀ ξ', (∀ a u, ‖ξ' a u - ξ a u‖ < ρ) →
      Cond x ξ' := by
    intro x ξ hξ hc
    have hg' : ∀ j : Fin 3, ∃ ρ > 0, ∀ ξ', (∀ a u, ‖ξ' a u - ξ a u‖ < ρ) →
        (x ^ Q = 1 → listSum j (evalFamily (digitFamily lo hi ξ') x) ≠ 0) := by
      intro j
      by_cases hx : x ^ Q = 1
      · have h := hc.1 hx j
        rw [listSum_eq_eval] at h
        obtain ⟨ρ, hρ, hρ'⟩ := open_eval lo hi ξ x (uPoly j) h
        exact ⟨ρ, hρ, fun ξ' h' _ => by rw [listSum_eq_eval]; exact hρ' ξ' h'⟩
      · exact ⟨1, one_pos, fun _ _ h => absurd h hx⟩
    choose ρg hρg hρg' using hg'
    obtain ⟨ρ1, hρ1, hρ1le⟩ := exists_pos_le_fintype ρg hρg
    have hr' : ∃ ρ > 0, ∀ ξ', (∀ a u, ‖ξ' a u - ξ a u‖ < ρ) → (x ∈ U →
        (omegaAt MM.T (x ^ Q) (evalFamily (digitFamily lo hi ξ') x)).rank = twoR MM.T) := by
      by_cases hx : x ∈ U
      · obtain ⟨e, he⟩ := exists_minor_of_rank MM.T _ _ (hc.2 hx)
        rw [← eval_minorPoly] at he
        obtain ⟨ρ, hρ, hρ'⟩ := open_eval lo hi ξ x (minorPoly MM.T (x ^ Q) e) he
        refine ⟨ρ, hρ, fun ξ' h' _ => ?_⟩
        have h2 := hρ' ξ' h'
        rw [eval_minorPoly] at h2
        exact rank_eq_of_minor MM.T _ (pow_ne_zero _ (hU0 x hx)) _ e h2
      · exact ⟨1, one_pos, fun _ _ h => absurd h hx⟩
    obtain ⟨ρ2, hρ2, hρ2'⟩ := hr'
    refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, fun ξ' h' => ⟨fun hx j => ?_, ?_⟩⟩
    · exact hρg' j ξ' (fun a u => lt_of_lt_of_le (h' a u) ((min_le_left _ _).trans (hρ1le j))) hx
    · exact hρ2' ξ' (fun a u => lt_of_lt_of_le (h' a u) (min_le_right _ _))
  -- witnesses for nonzero list sums
  have hwit : ∀ (j : Fin 3) (cur : Idx m₁ m₂ m₃ → ℂ), ∃ w0 : Idx m₁ m₂ m₃ → ℂ,
      (∀ a, listOf a ≠ j → w0 a = cur a) ∧ MvPolynomial.eval w0 (uPoly j) ≠ 0 := by
    intro j cur
    obtain ⟨a1, ha1⟩ := hne j
    refine ⟨fun a => if listOf a = j then (if a = a1 then 1 else 0) else cur a,
      fun a ha => by simp only [if_neg ha], ?_⟩
    rw [← listSum_eq_eval]
    change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = j), _ ≠ 0
    rw [Finset.sum_congr rfl fun a ha => if_pos (Finset.mem_filter.mp ha).2, Finset.sum_ite_eq']
    simp [ha1]
  have hclose : ∀ (ξ ξa ξb : Idx m₁ m₂ m₃ → ℤ → ℂ) (ρ : ℝ),
      (∀ a u, ‖ξa a u - ξ a u‖ < ρ / 2) → (∀ a u, ‖ξb a u - ξa a u‖ < ρ / 2) →
      ∀ a u, ‖ξb a u - ξ a u‖ < ρ := fun ξ ξa ξb ρ h1 h2 a u =>
    calc ‖ξb a u - ξ a u‖ ≤ ‖ξb a u - ξa a u‖ + ‖ξa a u - ξ a u‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρ / 2 + ρ / 2 := add_lt_add (h2 a u) (h1 a u)
      _ = ρ := add_halves ρ
  have hach : ∀ x ξ, Inv ξ → ∀ ρ > 0, ∃ ξ', Inv ξ' ∧ (∀ a u, ‖ξ' a u - ξ a u‖ < ρ) ∧
      Cond x ξ' := by
    intro x ξ hξ ρ hρ
    by_cases hxG : x ^ Q = 1
    · have hx0 : x ≠ 0 := by
        rintro rfl; rw [zero_pow hQ.ne'] at hxG; exact zero_ne_one hxG
      have hxt : ∀ s, x ≠ t s := fun s h => htQ s (h ▸ hxG)
      have hxU : x ∉ U := fun h => hUQ x h hxG
      obtain ⟨w1, hw1, hw1q⟩ := hwit j1 (evalFamily (digitFamily lo hi ξ) x)
      obtain ⟨ξa, hξa, hcla, hoffa, hqa⟩ := hmove ξ hξ j1 hj1 x hx0 hxt (uPoly j1) w1 hw1 hw1q
        (ρ / 2) (half_pos hρ)
      obtain ⟨w2, hw2, hw2q⟩ := hwit j2 (evalFamily (digitFamily lo hi ξa) x)
      obtain ⟨ξb, hξb, hclb, hoffb, hqb⟩ := hmove ξa hξa j2 hj2 x hx0 hxt (uPoly j2) w2 hw2 hw2q
        (ρ / 2) (half_pos hρ)
      refine ⟨ξb, hξb, hclose ξ ξa ξb ρ hcla hclb, fun _ j => ?_, fun h => absurd h hxU⟩
      rcases hall j with rfl | rfl | rfl
      · exact hlisti ξb hξb x hxG
      · have hsame : listSum j (evalFamily (digitFamily lo hi ξb) x) =
            listSum j (evalFamily (digitFamily lo hi ξa) x) := by
          change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = j), _ =
            ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = j), _
          refine Finset.sum_congr rfl fun a ha => ?_
          simp only [evalFamily, digitFamily,
            hoffb a _ (by rw [(Finset.mem_filter.mp ha).2]; exact hj12)]
        rw [hsame, listSum_eq_eval]
        exact hqa
      · rw [listSum_eq_eval]; exact hqb
    · by_cases hxU : x ∈ U
      · have hx0 := hU0 x hxU
        have hxt := hUt x hxU
        have hxQ := hUQ x hxU
        set cur := evalFamily (digitFamily lo hi ξ) x with hcur
        have hcurη : ∀ a, listOf a = i → cur a = evalFamily (digitFamily lo hi η') x a :=
          fun a ha => by simp only [cur, evalFamily, hfam_i ξ hξ a ha]
        have hf0 : evalZX (x ^ Q, cur) (S3.f i) = 0 := by
          rw [hcur, ← eval_rootPoly, hPξ ξ hξ]; exact hUP x hxU
        have hgx : evalZX (x ^ Q, cur) g ≠ 0 := by
          rw [evalZX_congr_list hg _ hcurη]; exact hg4 x (Finset.mem_filter.mp hxU).1
        obtain ⟨y, hyi, hyr⟩ := hcyl (x ^ Q) cur (pow_ne_zero _ hx0) hf0 hgx
        obtain ⟨e, he⟩ := exists_minor_of_rank MM.T _ _ hyr
        have hqy : MvPolynomial.eval y (minorPoly MM.T (x ^ Q) e) ≠ 0 := by
          rw [eval_minorPoly]; exact he
        let q1 := MvPolynomial.aeval
          (fun a => if listOf a = j2 then MvPolynomial.C (y a) else MvPolynomial.X a)
          (minorPoly MM.T (x ^ Q) e)
        have hq1 : ∀ v, MvPolynomial.eval v q1 = MvPolynomial.eval
            (fun a => if listOf a = j2 then y a else v a) (minorPoly MM.T (x ^ Q) e) := by
          intro v
          rw [eval_aeval_subst]
          refine congrArg (fun z => MvPolynomial.eval z (minorPoly MM.T (x ^ Q) e))
            (funext fun a => ?_)
          split_ifs <;> simp
        obtain ⟨ξa, hξa, hcla, hoffa, hqa⟩ := hmove ξ hξ j1 hj1 x hx0 hxt q1
          (fun a => if listOf a = j1 then y a else cur a) (fun a ha => by simp only [if_neg ha]; rfl)
          (by
            rw [hq1]
            convert hqy using 2
            congr 1
            funext a
            rcases hall (listOf a) with h | h | h
            · rw [if_neg (by rw [h]; exact hj2.symm), if_neg (by rw [h]; exact hj1.symm)]
              exact (hyi a h).symm
            · rw [if_neg (by rw [h]; exact hj12), if_pos h]
            · rw [if_pos h])
          (ρ / 2) (half_pos hρ)
        obtain ⟨ξb, hξb, hclb, hoffb, hqb⟩ := hmove ξa hξa j2 hj2 x hx0 hxt
          (minorPoly MM.T (x ^ Q) e)
          (fun a => if listOf a = j2 then y a else (digitFamily lo hi ξa a).eval x)
          (fun a ha => by simp only [if_neg ha]) (by rw [hq1] at hqa; exact hqa)
          (ρ / 2) (half_pos hρ)
        refine ⟨ξb, hξb, hclose ξ ξa ξb ρ hcla hclb, fun h => absurd h hxQ, fun _ => ?_⟩
        rw [eval_minorPoly] at hqb
        exact rank_eq_of_minor MM.T _ (pow_ne_zero _ hx0) _ e hqb
      · exact ⟨ξ, hξ, fun a u => by simpa using hρ, fun h => absurd h hxG, fun h => absurd h hxU⟩
  -- 8. all conditions at once
  obtain ⟨ξf, hξf, hcf⟩ := fold_conditions Inv (fun ξ' ξ ρ => ∀ a u, ‖ξ' a u - ξ a u‖ < ρ) Cond
    (fun _ _ _ _ h hle a u => lt_of_lt_of_le (h a u) hle) hopen hach
    ((Polynomial.nthRoots Q (1 : ℂ)).toFinset ∪ U) ξ1' hInv1
  have hPf := hPξ ξf hξf
  refine ⟨t, ξf, hξf.1, fun s => lt_of_lt_of_le (htc s) hε₂ε',
    fun a u => lt_of_lt_of_le (hξf.2.2.2 a u) hε₂ε', htQ, htinj, htn, ?_, ?_, ?_, ?_, ?_⟩
  · intro j ζ' hζ
    exact (hcf ζ' (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hQ).mpr hζ)))).1 hζ j
  · show ∀ r ∈ nzRoots (rootPoly Q (S3.f i) (digitFamily lo hi ξf)), _
    rw [hPf]; exact hg1
  · show (m : ℤ) + trimCount MM Q i ≤ (nzRoots (rootPoly Q (S3.f i) (digitFamily lo hi ξf))).card
    rw [hPf]; exact hcnt _ hg2
  · intro R hR hRc Y hY0 hYw hev
    rw [hPf] at hR
    exact hg3 R hR hRc Y hY0 hYw (fun r hr => by
      rw [← jacPoly_congr (hOnly i) Q (hfam_i ξf hξf)]; exact hev r hr)
  · intro r hr hrt
    rw [hPf] at hr
    exact (hcf r (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, hrt⟩))).2
      (Finset.mem_filter.mpr ⟨hr, hrt⟩)

end Circle.S5c
