import P.QE2.Counts2
import P.S5.Germ

/-!
# QE2/RankDrop — **Block (B)** (`lem:w3-incidence`(b), w3-roots.tex l.119–123): near a chart-generic start, every
point of the incidence with marked points off the grid has rank `2k = 2r − 2 < 2r` at the marked points

The start values `X0(ξ)` lie in `E`, are chart-generic, and `B_j(X0(ξ)) ≠ 0`; the germ lemma (`germ_rank`) at the
focal chart through `X0(ξ)` gives rank `2k` at every common zero `(z, x)` of the three equations near `(1, X0(ξ))`
with `z ≠ 1`; the marked points are such zeros.
-/

open MvPolynomial Finset

noncomputable section

namespace Circle.QE2

open Circle Circle.S5 Circle.S5c Circle.QB Circle.QE

variable {m₁ m₂ m₃ : ℕ}

/-- `chart_poly` for `ChartsHypT` (same proof) -/
theorem chart_polyT (T : Trio m₁ m₂ m₃) (S3 : S3Data T) (hc : ChartsHypT T S3) :
    ∃ (q : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (vs : Idx m₁ m₂ m₃ → ℂ), (∀ l, listSum l vs = 0) ∧
      MvPolynomial.eval vs q ≠ 0 ∧ ∀ v : Idx m₁ m₂ m₃ → ℂ, (∀ l, listSum l v = 0) →
        MvPolynomial.eval v q ≠ 0 → ∃ G : FocalChart m₁ m₂ m₃, G.v₀ = v ∧
          IsFocalChart T S3.Rsp G ∧
          AnalyticAt ℂ (fun q : ℂ × (Idx m₁ m₂ m₃ → ℂ) => G.p q.1 q.2) (0, G.v₀) ∧
          ∀ l, ∀ pt ∈ G.graphPoints T, evalZX pt (S3.f l) = 0 := by
  obtain ⟨p, hp0, hp⟩ := hc
  obtain ⟨x0, hx0⟩ : ∃ x0, MvPolynomial.eval x0 p ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hp0 (MvPolynomial.funext fun x => by simpa using hne x)
  set k : Idx m₁ m₂ m₃ → ℂ := x0 - projE' x0 with hk
  let q : MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
    MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (k a)) p
  have hq : ∀ v, MvPolynomial.eval v q = MvPolynomial.eval (v + k) p := by
    intro v
    have key : ∀ r : MvPolynomial (Idx m₁ m₂ m₃) ℂ, MvPolynomial.eval v
        (MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (k a)) r) =
        MvPolynomial.eval (v + k) r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => simp
      | add r r' hr hr' => simp only [map_add, hr, hr']
      | mul_X r a hr => simp only [map_mul, hr, MvPolynomial.aeval_X, MvPolynomial.eval_X,
          map_add, MvPolynomial.eval_C, Pi.add_apply]
    exact key p
  have hπk : projE' k = 0 := by
    have h1 : projE' k = projE' x0 - projE' (projE' x0) := by
      rw [hk]; exact map_sub (piEl (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) x0 (projE' x0)
    rw [h1, projE'_of_mem _ (fun l => listSum_projE' l x0), sub_self]
  refine ⟨q, projE' x0, fun l => listSum_projE' l x0, ?_, fun v hv hqv => ?_⟩
  · rw [hq]
    have : projE' x0 + k = x0 := by rw [hk]; abel
    rw [this]; exact hx0
  · obtain ⟨G, hG0, hG⟩ := hp (v + k) (by rw [← hq]; exact hqv)
    refine ⟨G, ?_, hG⟩
    rw [hG0]
    have : projE' (v + k) = projE' v + projE' k := map_add (piEl (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) v k
    rw [this, hπk, add_zero, projE'_of_mem v hv]

theorem blockRankDrop : BlockRankDrop := by
  intro m₁ m₂ m₃ QM S3 h1 _hfi hch
  classical
  obtain ⟨hc₁, hc₂, hc₃⟩ := QM.counts
  have hne : ∀ l : Fin 3, ∃ a : Idx m₁ m₂ m₃, listOf a = l := by
    intro l; fin_cases l
    · exact ⟨Sum.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨0, by omega⟩), rfl⟩
  obtain ⟨q, vs, hvs, hqvs, hchart⟩ := chart_polyT QM.T S3 hch
  refine ⟨q, ⟨vs, hvs, hqvs⟩, 0, fun Q hgr _ B hB x0 hst hq => ?_⟩
  have hQpos := hgr.1
  set X0 : Fin (Q / 4) → Idx m₁ m₂ m₃ → ℂ := fun n => evalArr QM.T Q x0 (gp Q n)
  -- germ radii
  have hG : ∀ n, ∃ δ > 0, ∀ (z : ℂ) (x : Idx m₁ m₂ m₃ → ℂ), ‖z - 1‖ < δ → ‖x - X0 n‖ < δ →
      z ≠ 1 → (∀ l, evalZX (z, x) (S3.f l) = 0) → (omegaAt QM.T z x).rank = twoK QM.T := by
    intro n
    obtain ⟨G, hGv, hGc, hGa, hGvan⟩ := hchart (X0 n) (fun l => hst.usum l n) (hq n)
    have h := germ_rank QM.T S3.Rsp G hGc hGa S3.f B hB (by rw [hGv]; exact fun l => hst.bne l n) hne hGvan
    rw [hGv] at h
    exact h
  choose δs hδs hgerm using hG
  -- continuity radii
  have hc : ∀ n, ∃ ε > 0, ∀ x t, (∀ v u, u ∈ fullDigits QM.T Q v → ‖x v u - x0 v u‖ < ε) →
      ‖t - gp Q n‖ < ε → ‖t ^ Q - 1‖ < δs n ∧ ‖evalArr QM.T Q x t - X0 n‖ < δs n := by
    intro n
    obtain ⟨ε₁, hε₁, h₁⟩ := fun_near QM.T Q x0 (gp_ne_zero Q hQpos n) (fun p => p.1 ^ Q)
      (by fun_prop) (hδs n)
    obtain ⟨ε₂, hε₂, h₂⟩ := evalArr_near QM.T Q x0 (gp_ne_zero Q hQpos n) (half_pos (hδs n))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x t hx ht => ⟨?_, ?_⟩⟩
    · have := h₁ x t (fun v u hu => lt_of_lt_of_le (hx v u hu) (min_le_left _ _))
        (lt_of_lt_of_le ht (min_le_left _ _))
      simpa [gp_pow Q hQpos n] using this
    · have := (h₂ x t (fun v u hu => lt_of_lt_of_le (hx v u hu) (min_le_right _ _))
        (lt_of_lt_of_le ht (min_le_right _ _))).2
      refine lt_of_le_of_lt ?_ (half_lt_self (hδs n))
      exact (pi_norm_le_iff_of_nonneg (half_pos (hδs n)).le).mpr fun v => (this v).le
  choose εs hεs hεc using hc
  obtain ⟨ε, hε, hεle⟩ := exists_pos_le_all εs hεs
  refine ⟨ε, hε, fun x tm hnear hsys n hn1 => ?_⟩
  obtain ⟨hz, hx⟩ := hεc n x (tm n) (fun v u hu => lt_of_lt_of_le (hnear.2 v u hu) (hεle n))
    (lt_of_lt_of_le (hnear.1 n) (hεle n))
  have hr := hgerm n (tm n ^ Q) (evalArr QM.T Q x (tm n)) hz hx hn1 (fun l => hsys n l)
  change (omegaAt QM.T (tm n ^ Q) (evalArr QM.T Q x (tm n))).rank < twoR QM.T
  rw [hr, h1]
  omega

end Circle.QE2
