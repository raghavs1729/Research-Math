import P.S5.TangCore

/-!
# QE2/CoreT — `rankPoint_core` for any trio, any `Q > 0`, and any list-local generic condition

The proof is the width argument's (`S5/TangCore.lean`), shortened: the generic condition `Good` of list `i` (list-local) replaces
`ListGood`; only the maximal rank at the unmarked roots is produced (no list sums at roots of unity). Inputs used
from `Good`: at a good point no nonzero root of `P = f_i(T^Q, X(T))` lies on `g = 0`, and `P` does not vanish at
the `Q`-th roots of unity (so the marked points stay off the grid).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.QE2

open Circle Circle.S5 Circle.S5c

variable {m₁ m₂ m₃ : ℕ}

/-- **the core of B5.8**, general form -/
theorem rankPoint_coreT (T : Trio m₁ m₂ m₃) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (i : Fin 3) (Q : ℕ)
    {m : ℕ} (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (lo hi : Idx m₁ m₂ m₃ → ℤ) (hlo : ∀ a, 0 ≤ lo a) (hwin : ∀ a, lo a ≤ hi a)
    (hOnly : ∀ l, OnlyList l (f l))
    (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : ∀ l, atOne (f l) = uPoly l * B l)
    (hξQ : ∀ s, ξs s ^ Q = 1) (hξ0 : ∀ s, ξs s ≠ 0) (hinj : Function.Injective ξs)
    (hI1 : ∀ l s, listSum l (evalFamily (digitFamily lo hi ξ0) (ξs s)) = 0)
    (hI2 : ∀ l s, MvPolynomial.eval (evalFamily (digitFamily lo hi ξ0) (ξs s)) (B l) ≠ 0)
    (hI3 : ∀ l s, rootDer lo hi Q (f l) ξs ξ0 s ≠ 0)
    (hint : ∀ l, InterpOK lo hi ξs l)
    (g : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hg : OnlyList i g)
    (hcyl : ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), z ≠ 0 → evalZX (z, x) (f i) = 0 →
      evalZX (z, x) g ≠ 0 → ∃ y : Idx m₁ m₂ m₃ → ℂ, (∀ a, listOf a = i → y a = x a) ∧
        (omegaAt T z y).rank = twoR T)
    (Good : (Idx m₁ m₂ m₃ × ℤ → ℂ) → Prop) (hgen : Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) Good)
    (hloc : ∀ ξ ξ' : Idx m₁ m₂ m₃ × ℤ → ℂ, (∀ a u, listOf a = i → ξ (a, u) = ξ' (a, u)) → Good ξ → Good ξ')
    (hGood : ∀ ξ, Good ξ →
      (∀ r ∈ nzRoots (rootPoly Q (f i) (digitFamily lo hi (fun a u => ξ (a, u)))),
        evalZX (r ^ Q, evalFamily (digitFamily lo hi (fun a u => ξ (a, u))) r) g ≠ 0) ∧
      ∀ ζ' : ℂ, ζ' ^ Q = 1 → (rootPoly Q (f i) (digitFamily lo hi (fun a u => ξ (a, u)))).eval ζ' ≠ 0)
    (hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (ε' : ℝ) (hε' : 0 < ε') :
    ∃ (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ), MarkedSystem f Q m lo hi t ξ ∧
      (∀ s, ‖t s - ξs s‖ < ε') ∧ (∀ a u, ‖ξ a u - ξ0 a u‖ < ε') ∧ (∀ s, t s ^ Q ≠ 1) ∧
      Function.Injective t ∧ (∀ s, t s ≠ 0) ∧ Good (fun p => ξ p.1 p.2) ∧
      ∀ r ∈ nzRoots (rootPoly Q (f i) (digitFamily lo hi ξ)), (∀ s, r ≠ t s) →
        (omegaAt T (r ^ Q) (evalFamily (digitFamily lo hi ξ) r)).rank = twoR T := by
  classical
  obtain ⟨j1, j2, hj1, hj2, hj12, hall⟩ := exists_other_two i
  -- 1. radius of the moves
  obtain ⟨ε₁, hε₁, hmov⟩ := moved_b lo hi hlo hwin Q f hOnly ξs ξ0 B hB hξQ hI1 hI2 hint
  -- 2. radius for distinct nonzero marked points
  obtain ⟨ρt, hρt, hρtle⟩ := exists_pos_le_fintype
    (fun p : Fin m × Fin m => if p.1 = p.2 then ‖ξs p.1‖ / 2 else ‖ξs p.1 - ξs p.2‖ / 2)
    (fun p => by
      split_ifs with h
      · exact div_pos (norm_pos_iff.mpr (hξ0 _)) two_pos
      · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne h))) two_pos)
  set ε₂ := min (min ε' ε₁) ρt with hε₂
  have hε₂pos : 0 < ε₂ := lt_min (lt_min hε' hε₁) hρt
  have hε₂ε' : ε₂ ≤ ε' := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₂ε₁ : ε₂ ≤ ε₁ := le_trans (min_le_left _ _) (min_le_right _ _)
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
  obtain ⟨δa, hδa, hA⟩ := marked_a lo hi Q f ξs ξ0 B hB hξQ hI1 hI2 hI3 hinterp i (ε₂ / 2)
    (by positivity)
  -- 4. a generic point of list `i` near `ξ0`
  obtain ⟨p, hp0, hp⟩ := hgen
  obtain ⟨ηv, hηv, hηp⟩ := exists_near_eval_ne_zero p hp0 (fun q => ξ0 q.1 q.2) hδa
  let η' : Idx m₁ m₂ m₃ → ℤ → ℂ := fun a u => ηv (a, u)
  have hgoodη : Good ηv := hp _ hηp
  obtain ⟨t, ξ1, hsys1, hξ1i, ht1, hξ1c⟩ := hA η' (fun a u _ => hηv (a, u))
  -- 5. the states
  let Inv : (Idx m₁ m₂ m₃ → ℤ → ℂ) → Prop := fun ξ =>
    MarkedSystem f Q m lo hi t ξ ∧ (∀ a u, listOf a = i → ξ a u = η' a u) ∧
      (∀ a u, ‖ξ a u - ξ0 a u‖ < ε₂)
  have hInv1 : Inv ξ1 := ⟨hsys1, hξ1i, fun a u => lt_trans (hξ1c a u) (half_lt_self hε₂pos)⟩
  have hfam_i : ∀ ξ, Inv ξ → ∀ a, listOf a = i → digitFamily lo hi ξ a = digitFamily lo hi η' a := by
    intro ξ hξ a ha
    simp only [digitFamily, hξ.2.1 a _ ha]
  set P0 := rootPoly Q (f i) (digitFamily lo hi η') with hP0
  have hPξ : ∀ ξ, Inv ξ → rootPoly Q (f i) (digitFamily lo hi ξ) = P0 := fun ξ hξ =>
    rootPoly_congr (hOnly i) Q (hfam_i ξ hξ)
  obtain ⟨hg4, hg5⟩ := hGood ηv hgoodη
  -- the marked points
  have hP0t : ∀ s, P0.eval (t s) = 0 := by
    intro s
    rw [← hPξ ξ1 hInv1, eval_rootPoly]
    exact hInv1.1 i s
  have htQ : ∀ s, t s ^ Q ≠ 1 := fun s h => hg5 (t s) h (hP0t s)
  have htc : ∀ s, ‖t s - ξs s‖ < ε₂ := fun s => lt_trans (ht1 s) (half_lt_self hε₂pos)
  have htn : ∀ s, t s ≠ 0 := by
    intro s h0
    have h1 := htc s
    have h2 := hρtle (s, s)
    simp only [if_true] at h2
    rw [h0, zero_sub, norm_neg] at h1
    have h3 : ε₂ ≤ ρt := min_le_right _ _
    have h4 := norm_pos_iff.mpr (hξ0 s)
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
    have h4 : ε₂ ≤ ρt := min_le_right _ _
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
      (fun d => sub_pos.mpr (hξ.2.2 _ _))
    have hm := hmov t ξ hξ.1 (fun s => lt_of_lt_of_le (htc s) hε₂ε₁)
      (fun a u => lt_of_lt_of_le (hξ.2.2 a u) hε₂ε₁) j x hx hxt
    obtain ⟨ξ', hsys', hoff', hdig', hcl', hq'⟩ :=
      move_step lo hi Q f t ξ j x hm q w0 hw0 hq (min ρ σ) (lt_min hρ hσ)
    refine ⟨ξ', ⟨hsys', fun a u ha => ?_, fun a u => ?_⟩,
      fun a u => lt_of_lt_of_le (hcl' a u) (min_le_left _ _), hoff', hq'⟩
    · rw [hoff' a u (by rw [ha]; exact hj.symm)]; exact hξ.2.1 a u ha
    · by_cases hu : u ∈ Finset.Icc (lo a) (hi a)
      · have h1 := hσle ⟨(a, u), mem_digs.mpr hu⟩
        have h2 := lt_of_lt_of_le (hcl' a u) (min_le_right _ _)
        calc ‖ξ' a u - ξ0 a u‖ = ‖(ξ' a u - ξ a u) + (ξ a u - ξ0 a u)‖ := by ring_nf
          _ ≤ ‖ξ' a u - ξ a u‖ + ‖ξ a u - ξ0 a u‖ := norm_add_le _ _
          _ < ε₂ := by simp only at h1; linarith
      · rw [hdig' a u hu]; exact hξ.2.2 a u
  -- 7. the targets and their conditions
  set U := (nzRoots P0).filter (fun r => ∀ s, r ≠ t s) with hU
  let Cond : ℂ → (Idx m₁ m₂ m₃ → ℤ → ℂ) → Prop := fun x ξ =>
    x ∈ U → (omegaAt T (x ^ Q) (evalFamily (digitFamily lo hi ξ) x)).rank = twoR T
  have hU0 : ∀ x ∈ U, x ≠ 0 := fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hUt : ∀ x ∈ U, ∀ s, x ≠ t s := fun x hx => (Finset.mem_filter.mp hx).2
  have hUP : ∀ x ∈ U, P0.eval x = 0 := fun x hx => by
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    exact (mem_roots'.mp (Multiset.mem_toFinset.mp h)).2
  have hopen : ∀ x ξ, Inv ξ → Cond x ξ → ∃ ρ > 0, ∀ ξ', (∀ a u, ‖ξ' a u - ξ a u‖ < ρ) →
      Cond x ξ' := by
    intro x ξ hξ hc
    by_cases hx : x ∈ U
    · obtain ⟨e, he⟩ := exists_minor_of_rank T _ _ (hc hx)
      rw [← eval_minorPoly] at he
      obtain ⟨ρ, hρ, hρ'⟩ := open_eval lo hi ξ x (minorPoly T (x ^ Q) e) he
      refine ⟨ρ, hρ, fun ξ' h' _ => ?_⟩
      have h2 := hρ' ξ' h'
      rw [eval_minorPoly] at h2
      exact rank_eq_of_minor T _ (pow_ne_zero _ (hU0 x hx)) _ e h2
    · exact ⟨1, one_pos, fun _ _ h => absurd h hx⟩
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
    by_cases hxU : x ∈ U
    · have hx0 := hU0 x hxU
      have hxt := hUt x hxU
      set cur := evalFamily (digitFamily lo hi ξ) x with hcur
      have hcurη : ∀ a, listOf a = i → cur a = evalFamily (digitFamily lo hi η') x a :=
        fun a ha => by simp only [cur, evalFamily, hfam_i ξ hξ a ha]
      have hf0 : evalZX (x ^ Q, cur) (f i) = 0 := by
        rw [hcur, ← eval_rootPoly, hPξ ξ hξ]; exact hUP x hxU
      have hgx : evalZX (x ^ Q, cur) g ≠ 0 := by
        rw [evalZX_congr_list hg _ hcurη]; exact hg4 x (Finset.mem_filter.mp hxU).1
      obtain ⟨y, hyi, hyr⟩ := hcyl (x ^ Q) cur (pow_ne_zero _ hx0) hf0 hgx
      obtain ⟨e, he⟩ := exists_minor_of_rank T _ _ hyr
      have hqy : MvPolynomial.eval y (minorPoly T (x ^ Q) e) ≠ 0 := by
        rw [eval_minorPoly]; exact he
      let q1 := MvPolynomial.aeval
        (fun a => if listOf a = j2 then MvPolynomial.C (y a) else MvPolynomial.X a)
        (minorPoly T (x ^ Q) e)
      have hq1 : ∀ v, MvPolynomial.eval v q1 = MvPolynomial.eval
          (fun a => if listOf a = j2 then y a else v a) (minorPoly T (x ^ Q) e) := by
        intro v
        rw [eval_aeval_subst]
        refine congrArg (fun z => MvPolynomial.eval z (minorPoly T (x ^ Q) e))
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
        (minorPoly T (x ^ Q) e)
        (fun a => if listOf a = j2 then y a else (digitFamily lo hi ξa a).eval x)
        (fun a ha => by simp only [if_neg ha]) (by rw [hq1] at hqa; exact hqa)
        (ρ / 2) (half_pos hρ)
      refine ⟨ξb, hξb, hclose ξ ξa ξb ρ hcla hclb, fun _ => ?_⟩
      rw [eval_minorPoly] at hqb
      exact rank_eq_of_minor T _ (pow_ne_zero _ hx0) _ e hqb
    · exact ⟨ξ, hξ, fun a u => by simpa using hρ, fun h => absurd h hxU⟩
  -- 8. all conditions at once
  obtain ⟨ξf, hξf, hcf⟩ := fold_conditions Inv (fun ξ' ξ ρ => ∀ a u, ‖ξ' a u - ξ a u‖ < ρ) Cond
    (fun _ _ _ _ h hle a u => lt_of_lt_of_le (h a u) hle) hopen hach U ξ1 hInv1
  have hPf := hPξ ξf hξf
  refine ⟨t, ξf, hξf.1, fun s => lt_of_lt_of_le (htc s) hε₂ε',
    fun a u => lt_of_lt_of_le (hξf.2.2 a u) hε₂ε', htQ, htinj, htn, ?_, ?_⟩
  · exact hloc ηv _ (fun a u ha => (hξf.2.1 a u ha).symm) hgoodη
  · intro r hr hrt
    rw [hPf] at hr
    exact hcf r (Finset.mem_filter.mpr ⟨hr, hrt⟩) (Finset.mem_filter.mpr ⟨hr, hrt⟩)

end Circle.QE2
