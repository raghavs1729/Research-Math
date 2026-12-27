import P.Grid.OverlapAt
import P.Grid.GoodGeneric
import P.Grid.Simultaneous

/-!
# Grid/OverlapFinal — BLUEPRINT B2.11, `overlapIdentity` (gradientoverlap.md l.186–229)

Statement of `Circle.overlapIdentity` (`LineStatements.lean`), proved with
`L₀ = L_A + L_B + L_C + 2M` and, for each `L ≥ L₀`, `q₀ = q_A q_B q_C · 12(M+1)` (constants of B2.8 for the three lists,
`Grid.simultaneous_generic` with one frequency). B2.8 gives the surjectivity needed by
`goodAt_generic`; with `generic_max` this makes `overlap_at` apply at generic inputs. The hypotheses
`hU` and `hstrip` are not used.
-/

open Finset Matrix Module

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- the size bounds of the grid used by `overlap_at` -/
theorem grid_bounds (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (hL : 2 * (m₁ + m₂ + m₃) ≤ L)
    (Q : ℕ) [NeZero Q] (hQ : 12 * (m₁ + m₂ + m₃ + 1) ≤ Q) :
    ⌊MM.T.A.mass * Q⌋₊ - L < Q ∧ (∀ l, ⌊MM.T.A.mass * Q⌋₊ - L < (digits MM Q l).card) ∧
      ⌊MM.T.A.mass * Q⌋₊ - L ≤ (runDigits Q MM.T.A true 1).card ∧
      ⌊MM.T.A.mass * Q⌋₊ - L ≤ (runDigits Q MM.T.B true 1).card := by
  set M := m₁ + m₂ + m₃
  set R := ⌊MM.T.A.mass * Q⌋₊ - L with hRdef
  have hLr : (2 * M : ℝ) ≤ L := by exact_mod_cast hL
  set a := MM.T.A.mass with ha
  have hQr : (12 * (M + 1) : ℝ) ≤ Q := by exact_mod_cast hQ
  have ha1 : 1 / 4 < a := MM.quarter_lt
  have ha2 : a ≤ 1 / 3 := MM.le_third
  have hB : MM.T.B.mass = a := MM.balanced.1.symm
  have hC : MM.T.C.mass = a := MM.balanced.2.symm.trans MM.balanced.1.symm
  have hm₁ : (m₁ : ℝ) ≤ M := by exact_mod_cast (show m₁ ≤ M by omega)
  have hm₂ : (m₂ : ℝ) ≤ M := by exact_mod_cast (show m₂ ≤ M by omega)
  have hm₃ : (m₃ : ℝ) ≤ M := by exact_mod_cast (show m₃ ≤ M by omega)
  have hM1 : (1 : ℝ) ≤ M := by
    have := MM.counts; exact_mod_cast (show 1 ≤ M by omega)
  have haQ : 0 ≤ a * Q := by positivity
  have hfl1 : (⌊a * Q⌋₊ : ℝ) ≤ a * Q := Nat.floor_le haQ
  -- `R ≤ aQ − L`, or `R = 0`
  have hR' : (R : ℝ) ≤ max 0 (a * Q - L) := by
    rcases le_or_gt ⌊a * Q⌋₊ L with h | h
    · have : R = 0 := by omega
      rw [this]; simp
    · have : (R : ℝ) = ⌊a * Q⌋₊ - L := by rw [hRdef]; push_cast [h.le]; ring
      rw [this]; exact le_max_of_le_right (by linarith)
  have hRle : (R : ℝ) ≤ a * Q - 2 * M ∨ R = 0 := by
    rcases le_or_gt ⌊a * Q⌋₊ L with h | h
    · right; omega
    · left
      have : (R : ℝ) = ⌊a * Q⌋₊ - L := by rw [hRdef]; push_cast [h.le]; ring
      linarith
  have hpos : (3 : ℝ) * M < a * Q := by nlinarith
  refine ⟨?_, fun l => ?_, ?_, ?_⟩
  · have : (R : ℝ) < Q := by
      rcases hRle with h | h
      · nlinarith
      · rw [h]; simp; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    exact_mod_cast this
  · have key : ∀ (m : ℕ) (c : ℕ), (m : ℝ) ≤ M → (Q : ℝ) * a - m ≤ c → R < c := by
      intro m c hm hc
      have hcomm : (Q : ℝ) * a = a * Q := mul_comm _ _
      have : (R : ℝ) < c := by
        rcases hRle with h | h
        · linarith
        · rw [h, Nat.cast_zero]; linarith
      exact_mod_cast this
    fin_cases l
    · exact key m₁ _ hm₁ (card_listDigits_ge Q MM.T.A true)
    · exact key m₂ _ hm₂ (by have := card_listDigits_ge Q MM.T.B true; rw [hB] at this; exact this)
    · exact key m₃ _ hm₃ (by have := card_listDigits_ge Q MM.T.C false; rw [hC] at this; exact this)
  · have hc := card_runDigits_ge Q MM.T.A true 1
    have : (R : ℝ) ≤ (runDigits Q MM.T.A true 1).card := by
      push_cast at hc
      rcases hRle with h | h
      · nlinarith
      · rw [h]; simp
    exact_mod_cast this
  · have hc := card_runDigits_ge Q MM.T.B true 1
    rw [hB] at hc
    have : (R : ℝ) ≤ (runDigits Q MM.T.B true 1).card := by
      push_cast at hc
      rcases hRle with h | h
      · nlinarith
      · rw [h]; simp
    exact_mod_cast this

variable (Q : ℕ) [NeZero Q]

theorem coefL_transformOf {X0 : Finset (ZMod Q)} {a : ZMod Q → ℂ} (ha : ∀ u ∉ X0, a u = 0)
    (u : ZMod Q) : coefL Q u (transformOf Q a) = a u := by
  have h : transformOf Q a = fourierOn Q X0 (fun v => a v.1) := by
    funext s
    simp only [transformOf, fourierOn, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_coe_sort X0 (fun v => a v * zeta Q ^ (s.val * v.val))]
    exact (Finset.sum_subset (subset_univ X0) fun v _ hv => by rw [ha v hv, zero_mul]).symm
  rw [h, coefL_fourierOn]
  by_cases hu : u ∈ X0
  · simp [ext, hu]
  · simp [ext, hu, ha u hu]

theorem not_mem_listDigits {m : ℕ} {X : ArcList m} {closed : Bool} {u : ZMod Q}
    (hu : u ∉ listDigits Q X closed) : ∀ i, u ∉ (arcReps Q X closed i).image ((↑) : ℤ → ZMod Q) := by
  intro i hi
  apply hu
  rw [listDigits_eq, digitsOf, mem_biUnion]
  exact ⟨i, mem_univ _, hi⟩

/-- the surjectivity of B2.8 at one run frequency, assembled from the three lists -/
theorem surj_run (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ)
    (hA : ∀ s ∈ Srun Q R, ∀ (w : Fin m₁ → ℂ) (ρ : ℂ), ∑ i, w i = 0 → ∃ a : ZMod Q → ℂ,
      (∀ u ∉ digits MM Q 0, a u = 0) ∧ (∀ s' ∈ Srun Q R, transformOf Q a s' = 0) ∧
      vData Q (arcReps Q MM.T.A true) a s = w ∧ pData Q MM.T.A (arcReps Q MM.T.A true) a s = ρ)
    (hB : ∀ s ∈ Srun Q R, ∀ (w : Fin m₂ → ℂ) (ρ : ℂ), ∑ i, w i = 0 → ∃ a : ZMod Q → ℂ,
      (∀ u ∉ digits MM Q 1, a u = 0) ∧ (∀ s' ∈ Srun Q R, transformOf Q a s' = 0) ∧
      vData Q (arcReps Q MM.T.B true) a s = w ∧ pData Q MM.T.B (arcReps Q MM.T.B true) a s = ρ)
    (hC : ∀ s ∈ Srun Q R, ∀ (w : Fin m₃ → ℂ) (ρ : ℂ), ∑ i, w i = 0 → ∃ a : ZMod Q → ℂ,
      (∀ u ∉ digits MM Q 2, a u = 0) ∧ (∀ s' ∈ Srun Q R, transformOf Q a s' = 0) ∧
      vData Q (arcReps Q MM.T.C false) a s = w ∧ pData Q MM.T.C (arcReps Q MM.T.C false) a s = ρ) :
    ∀ s ∈ Srun Q R, ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
      ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) R) ∧
        Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s) = e ∧
        ∀ l, listSum l (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) = listSum l p := by
  intro s hs e he p
  have he' := (mem_zeroSum_iff e).1 he
  obtain ⟨aA, sA, vA, dA, pA⟩ := hA s hs (fun i => e (Sum.inl i)) (listSum 0 p)
    (by rw [← listSum_zero]; exact he' 0)
  obtain ⟨aB, sB, vB, dB, pB⟩ := hB s hs (fun j => e (Sum.inr (Sum.inl j))) (listSum 1 p)
    (by rw [← listSum_one]; exact he' 1)
  obtain ⟨aC, sC, vC, dC, pC⟩ := hC s hs (fun k => e (Sum.inr (Sum.inr k))) (listSum 2 p)
    (by rw [← listSum_two]; exact he' 2)
  set af : Fin 3 → ZMod Q → ℂ := ![aA, aB, aC]
  have hsupp : ∀ l u, u ∉ digits MM Q l → af l u = 0 := by
    intro l u hu; fin_cases l
    · exact sA u hu
    · exact sB u hu
    · exact sC u hu
  have hvan : ∀ l, ∀ s' ∈ Srun Q R, transformOf Q (af l) s' = 0 := by
    intro l; fin_cases l
    · exact vA
    · exact vB
    · exact vC
  refine ⟨fun l => transformOf Q (af l), fun l => ⟨transformOf_mem_Vspace Q _ (hsupp l),
    fun s' hs' => hvan l s' hs'⟩, ?_⟩
  have hco : (fun l u => coefL Q u (transformOf Q (af l))) = af := by
    funext l u; exact coefL_transformOf Q (hsupp l) u
  rw [hco, ← gridV_eq, ← gridP_eq]
  refine ⟨?_, fun l => ?_⟩
  · funext k
    rcases k with i | j | k
    · simp only [gridV, assemble, Sum.elim_inl]
      exact congrFun dA i
    · simp only [gridV, assemble, Sum.elim_inr, Sum.elim_inl]
      exact congrFun dB j
    · simp only [gridV, assemble, Sum.elim_inr]
      exact congrFun dC k
  · fin_cases l
    · show listSum 0 (gridP MM Q af s) = listSum 0 p
      rw [listSum_zero]; simp only [gridP, assemble, Sum.elim_inl]; exact pA
    · show listSum 1 (gridP MM Q af s) = listSum 1 p
      rw [listSum_one]; simp only [gridP, assemble, Sum.elim_inr, Sum.elim_inl]; exact pB
    · show listSum 2 (gridP MM Q af s) = listSum 2 p
      rw [listSum_two]; simp only [gridP, assemble, Sum.elim_inr]; exact pC

theorem Srun_mono {R R' : ℕ} (h : R ≤ R') {s : ZMod Q} (hs : s ∈ Srun Q R) : s ∈ Srun Q R' :=
  ⟨hs.1, hs.2.trans h⟩

theorem lineCoord_eq (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (a : Fin 3 → ZMod Q → ℂ) (l : Fin 3) (s : ZMod Q) :
    lineCoord MM Rsp Q a l s = rco Rsp (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s)) l := by
  simp only [lineCoord, rco, gridV_eq, gridP_eq]

omit [NeZero Q] in
/-- **B2.11** (statement of `Circle.overlapIdentity`) -/
theorem overlapIdentity (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      let X0 := digits MM Q
      Generically (fun c =>
        let x := inputsOf Q R X0 c
        let a := fun l => Circle.digitsOf Q (x l)
        let run := Finset.univ.filter (fun s : ZMod Q => s ∈ Srun Q R)
        let om := Finset.univ.filter (fun t : ZMod Q => t ∈ Omega Q R)
        ∀ u : ZMod Q → (ZMod Q → ℂ) →ₗ[ℂ] ℂ,
          (∀ s ∈ Srun Q R, ∀ f ∈ multipliers Q R X0 x, ∀ l Y, IsExt Q R X0 x l f Y →
            Y s = lineCoord MM Rsp Q a l s * u s f) →
          ∀ (nb : ℕ) (fb gb : Fin nb → ZMod Q → ℂ),
            (∀ b, fb b ∈ multipliers Q R X0 x) → (∀ b, gb b ∈ multipliers Q R X0 x) →
            let H := fun t => ∑ b, fb b t * gb b t
            let h := fun s => ∑ b, u s (fb b) * u s (gb b)
            let φ := fun w : ℤ => -∑ t ∈ om, x 2 t * H t * zeta Q ^ (t.val * (w : ZMod Q).val)
            ∃ d : ZMod Q → ℂ, ∀ (i : Fin m₁) (j : Fin m₂),
              ∀ uu ∈ arcReps Q MM.T.A true i, ∀ vv ∈ arcReps Q MM.T.B true j,
                φ (uu + vv) = ∑ s ∈ run,
                  (h s * lineCoord MM Rsp Q a 2 s *
                      (alpha MM.T Rsp 1 0 (gridV MM Q a s) (Sum.inl i) +
                        alpha MM.T Rsp 1 1 (gridV MM Q a s) (Sum.inr (Sum.inl j)) +
                        ((uu + vv : ℤ) : ℂ) / Q) + d s) *
                    zeta Q ^ (s.val * (((uu + vv : ℤ)) : ZMod Q).val)) := by
  classical
  set M := m₁ + m₂ + m₃
  obtain ⟨qA, LA, hqA, hA⟩ := simultaneous_generic MM.T.A true 1
  obtain ⟨qB, LB, hqB, hB⟩ := simultaneous_generic MM.T.B true 1
  obtain ⟨qC, LC, hqC, hC⟩ := simultaneous_generic MM.T.C false 1
  refine ⟨LA + LB + LC + 2 * M, fun L hL => ⟨qA * qB * qC * (12 * (M + 1)),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hqA hqB) hqC) (by omega), ?_⟩⟩
  intro Q _ hadm
  dsimp only
  set R := ⌊MM.T.A.mass * Q⌋₊ - L with hRdef
  have hQ : 12 * (M + 1) ≤ Q := Nat.le_of_dvd hadm.1 (dvd_trans (Dvd.intro_left _ rfl) hadm.2)
  obtain ⟨hRQ, hbig, hRA, hRB⟩ := grid_bounds MM L (by omega) Q hQ
  have h1Q : 1 ≤ Q := hadm.1
  have hdA : Admissible qA Q := ⟨hadm.1, dvd_trans ⟨qB * qC * (12 * (M + 1)), by ring⟩ hadm.2⟩
  have hdB : Admissible qB Q := ⟨hadm.1, dvd_trans ⟨qA * qC * (12 * (M + 1)), by ring⟩ hadm.2⟩
  have hdC : Admissible qC Q := ⟨hadm.1, dvd_trans ⟨qA * qB * (12 * (M + 1)), by ring⟩ hadm.2⟩
  have hBm : MM.T.B.mass = MM.T.A.mass := MM.balanced.1.symm
  have hCm : MM.T.C.mass = MM.T.A.mass := MM.balanced.2.symm.trans MM.balanced.1.symm
  have hsA := hA Q hdA h1Q
  have hsB := hB Q hdB h1Q
  have hsC := hC Q hdC h1Q
  dsimp only at hsA hsB hsC
  rw [hBm] at hsB
  rw [hCm] at hsC
  have hsurj := surj_run Q MM R
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LA := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsA {s}
        (fun s' hs' => by rw [mem_singleton] at hs'; subst hs'; exact Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (not_mem_listDigits Q hu), fun s' hs' => hv s' (Srun_mono Q hle hs'),
        (hd s (mem_singleton_self s)).1, (hd s (mem_singleton_self s)).2⟩)
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LB := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsB {s}
        (fun s' hs' => by rw [mem_singleton] at hs'; subst hs'; exact Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (not_mem_listDigits Q hu), fun s' hs' => hv s' (Srun_mono Q hle hs'),
        (hd s (mem_singleton_self s)).1, (hd s (mem_singleton_self s)).2⟩)
    (fun s hs w ρ hw => by
      have hle : R ≤ ⌊MM.T.A.mass * Q⌋₊ - LC := by omega
      obtain ⟨a, ha, hv, hd⟩ := hsC {s}
        (fun s' hs' => by rw [mem_singleton] at hs'; subst hs'; exact Srun_mono Q hle hs)
        (by simp) (fun _ => w) (fun _ => ρ) (fun _ _ => hw)
      exact ⟨a, fun u hu => ha u (not_mem_listDigits Q hu), fun s' hs' => hv s' (Srun_mono Q hle hs'),
        (hd s (mem_singleton_self s)).1, (hd s (mem_singleton_self s)).2⟩)
  refine ((generic_max Q R (digits MM Q)).and (goodAt_generic Q MM Rsp R hR hsurj)).mono
    fun c ⟨hsys, hgood⟩ => ?_
  intro u hu nb fb gb hf hg
  set x := inputsOf Q R (digits MM Q) c
  have ha : (fun l => Circle.digitsOf Q (x l)) = fun l u => coefL Q u (x l) := by
    funext l u; exact digitsOf_eq Q _ u
  rw [ha] at hu ⊢
  have hu' : ∀ s ∈ Srun Q R, ∀ f ∈ multipliers Q R (digits MM Q) x, ∀ l Y,
      IsExt Q R (digits MM Q) x l f Y →
        Y s = rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
          (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) l * u s f := by
    intro s hs f hf' l Y hY
    rw [← lineCoord_eq]; exact hu s hs f hf' l Y hY
  obtain ⟨d, hd⟩ := overlap_at Q MM Rsp R hRQ hRA hRB x (inputsOf_mem Q R _ c) hbig hsys hgood u hu'
    fb gb hf hg
  refine ⟨d, fun i j uu huu vv hvv => ?_⟩
  simp only [lineCoord_eq, gridV_eq]
  exact hd i j uu huu vv hvv

end Circle.Grid

namespace Circle.Grid

/-- `overlapIdentity` with the decidability instances of file (`open Classical`) -/
theorem overlapIdentity_planner : Circle.overlapIdentityStatement := by
  intro m₁ m₂ m₃ hU hstrip MM Rsp hR
  obtain ⟨L₀, h⟩ := overlapIdentity hU hstrip MM Rsp hR
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨q₀, hq₀, h⟩ := h L hL
  refine ⟨q₀, hq₀, fun Q _ hadm => ?_⟩
  have h' := h Q hadm
  dsimp only at h' ⊢
  convert h'

end Circle.Grid
