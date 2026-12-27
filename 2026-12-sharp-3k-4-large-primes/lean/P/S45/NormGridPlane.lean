import P.S45.NormGridDescent

/-!
# S45/NormGridPlane — `PlaneSection` proved (from `CoeffPolyInput`)

* a section `c` of `Γ(k)` with `fSec ≠ 0` for the orbit coefficient `e_{|Δ|}` (if `fSec` vanished on all sections it
  would vanish on the twisted span, hence `∏_{t∈Δ} λ_t` on `𝒰`; but each `λ_t`, `t ∈ Δ`, is nonzero on `𝒰`, and a
  product of nonzero linear forms is nonzero on a vector space over an infinite field);
* descent with `ℂ(T)`-coefficients for that section (`descent_RF`, at the `σ`-stable span: the orbit argument's
  `stable_of_gap`), plus a finite spanning family of `𝒰` from its polynomial generators (coefficients `0`);
* `ρ₀ N̂ₓ = fSec ≠ 0` (`fSec_eq`), so `N̂ₓ ≠ 0`, and `N̂ = N̂ₓ(x = G(T)ᵀp)` with `G(T)` invertible over `ℂ(T)`.

Paper: w2-a6.tex l.757–758, 797–814 (descent), w2-a7.tex l.581–583 and w2-a6.tex l.916 (`N̂ ≠ 0`).
-/

open MvPolynomial Circle S3 S3.O15

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "RX" => MvPolynomial (Idx m₁ m₂ m₃) RF
local notation "KTT" => Trio.KT m₁ m₂ m₃

/-! ### a product of nonzero linear forms is nonzero somewhere on the space -/

theorem exists_all_ne {T : Trio m₁ m₂ m₃} (ED : EigenData T) (𝒰 : Submodule K (Idx m₁ m₂ m₃ → K))
    (Δ : Finset (Fin ED.n)) (h : ∀ t ∈ Δ, ∃ Y ∈ 𝒰, ED.lam t (toBar Y) ≠ 0) :
    ∃ Y ∈ 𝒰, ∀ t ∈ Δ, ED.lam t (toBar Y) ≠ 0 := by
  classical
  choose! Yt hYt hne using h
  set P : MvPolynomial (Fin ED.n) Kb :=
    ∏ t ∈ Δ, ∑ s ∈ Δ, MvPolynomial.C (ED.lam t (toBar (Yt s))) * X s
  have hev : ∀ x : Fin ED.n → Kb, MvPolynomial.eval x P =
      ∏ t ∈ Δ, ∑ s ∈ Δ, ED.lam t (toBar (Yt s)) * x s := by
    intro x; simp [P, map_prod, map_sum]
  have hP0 : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun t ht h0 => hne t ht ?_
    have := congrArg (MvPolynomial.eval (Pi.single t 1)) h0
    rw [map_sum, map_zero, Finset.sum_eq_single t] at this
    · simpa using this
    · intro s _ hst; simp [Pi.single_apply, hst]
    · intro h'; exact absurd ht h'
  obtain ⟨x, hx, hxP⟩ : ∃ x ∈ Set.pi Set.univ (fun _ => Set.range (algebraMap K Kb)),
      MvPolynomial.eval x P ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hP0 (MvPolynomial.funext_set (fun _ => Set.range (algebraMap K Kb))
      (fun _ => Set.infinite_range_of_injective (algebraMap K Kb).injective) fun x hx => by
        rw [hall x hx, map_zero])
  choose a ha using fun i => hx i (Set.mem_univ i)
  refine ⟨∑ s ∈ Δ, a s • Yt s, Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (hYt s hs), ?_⟩
  have hlam : ∀ t, ED.lam t (toBar (∑ s ∈ Δ, a s • Yt s)) = ∑ s ∈ Δ, ED.lam t (toBar (Yt s)) * x s := by
    intro t
    have e : toBar (∑ s ∈ Δ, a s • Yt s) = ∑ s ∈ Δ, algebraMap K Kb (a s) • toBar (Yt s) := by
      funext b; simp [toBar, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, smul_eq_mul, ha s, mul_comm]
  intro t ht
  rw [hlam]
  rw [hev] at hxP
  exact (Finset.prod_ne_zero_iff.1 hxP) t ht

/-! ### a section with `fSec ≠ 0` -/

theorem exists_sec_ne {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} {dF L Q : ℕ} [NeZero Q] {k : ℕ}
    (hU : MM.T.posPlane S3.Rsp Q clO L dF k ≤ Hgen MM.T)
    (hact : ED.active (MM.T.posPlane S3.Rsp Q clO L dF k) = ↑Δ) {s : Fin ED.n} (hΔs : orbitFinset ED s = Δ)
    {c : MvPolynomial (Idx m₁ m₂ m₃) K} (hc : CoeffPoly ED s Δ.card c) :
    ∃ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k, fSec MM.T Q c sec ≠ 0 := by
  by_contra hno
  push_neg at hno
  have hvan : ∀ w ∈ MM.T.GammaSpan S3.Rsp Q clO L dF k,
      MvPolynomial.eval w (MvPolynomial.map (IK.psiQ Q) c) = 0 := by
    have hf0 : MM.T.fieldX Q clO 0 = 0 := by funext a; simp [Trio.fieldX]
    refine eval_span_zero (MM.T.fieldX Q clO '' MM.T.GammaSet S3.Rsp Q clO L dF k)
      ⟨0, gammaSet_zero MM.T S3.Rsp Q L dF k, hf0⟩ ?_ ?_ _ ?_
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨x + y, gammaSet_add MM.T S3.Rsp Q L dF k hx hy, fieldX_add MM.T Q x y⟩
    · rintro r _ ⟨x, hx, rfl⟩
      exact ⟨r • x, gammaSet_smul MM.T S3.Rsp Q L dF k r hx, fieldX_smul MM.T Q r x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hno x hx
  have hzero : ∀ Y ∈ MM.T.posPlane S3.Rsp Q clO L dF k, ∏ t ∈ Δ, ED.lam t (toBar Y) = 0 := by
    intro Y hY
    have hYT := psiQ_posPlane MM.T S3.Rsp Q L dF k hY
    have h1 : IK.psiQ Q (MvPolynomial.eval Y c) = 0 := by
      rw [← hvan _ hYT, MvPolynomial.eval_map]
      show IK.psiQ Q (MvPolynomial.eval₂ (RingHom.id _) Y c) =
        MvPolynomial.eval₂ (IK.psiQ Q) (fun a => IK.psiQ Q (Y a)) c
      rw [MvPolynomial.eval₂_comp_left]; rfl
    have h0 : MvPolynomial.eval Y c = 0 := (IK.psiQ Q).injective (h1.trans (map_zero _).symm)
    have := hc Y (hU hY)
    rw [h0, map_zero, ← hΔs, orbEsymm_card] at this
    rw [← hΔs]; exact this.symm
  obtain ⟨Y, hY, hYne⟩ := exists_all_ne ED _ Δ fun t ht => by
    have : t ∈ ED.active (MM.T.posPlane S3.Rsp Q clO L dF k) := by rw [hact]; exact ht
    exact this
  exact (Finset.prod_ne_zero_iff.2 hYne) (hzero Y hY)

/-! ### from `x` to `p` -/

section XP

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- `x ↦ G(T)ᵀ p` on `ℂ(T)[x]` -/
def θG : RX →ₐ[RF] RX := aeval fun a => ∑ a', MvPolynomial.C (Gc T Q clO a' a) * X a'

/-- the inverse substitution -/
def θH : RX →ₐ[RF] RX := aeval fun a' => ∑ b, MvPolynomial.C (Hinv T Q clO a' b) * X b

theorem θH_θG (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty) (F : RX) : θH T Q (θG T Q F) = F := by
  have hinv : (Gm T Q clO).transpose * Hinv T Q clO = 1 := by
    refine Matrix.mul_nonsing_inv _ ?_
    rw [Matrix.det_transpose]; exact (Gm_det_ne_zero T Q clO hne).isUnit
  have hX : ∀ a', θH T Q (X a') = ∑ b, MvPolynomial.C (Hinv T Q clO a' b) * X b := fun a' => by
    rw [θH, aeval_X]
  have hC : ∀ g : RF, θH T Q (MvPolynomial.C g) = MvPolynomial.C g := fun g => (θH T Q).commutes g
  have : (θH T Q).comp (θG T Q) = AlgHom.id RF RX := by
    refine MvPolynomial.algHom_ext fun a => ?_
    calc θH T Q (θG T Q (X a))
        = ∑ a', MvPolynomial.C (Gc T Q clO a' a) * ∑ b, MvPolynomial.C (Hinv T Q clO a' b) * X b := by
          rw [θG, aeval_X, map_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [map_mul, hC, hX]
      _ = ∑ b, MvPolynomial.C (((Gm T Q clO).transpose * Hinv T Q clO) a b) * X b := by
          simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          rfl
      _ = X a := by
          rw [hinv]
          simp [Matrix.one_apply]
  exact congrArg (fun f : RX →ₐ[RF] RX => f F) this

theorem θG_substX : ((θG T Q).restrictScalars ℂ).comp (substX Q) = substG T Q clO := by
  refine MvPolynomial.algHom_ext fun o => ?_
  rcases o with _ | a
  · simp [θG, substX, substG]
  · simp [θG, substX, substG]

theorem normHatG_eq {r : ℕ} (Np : MvPolynomial (Fin r) Rx) (φc : Fin r → RF) :
    normHatG T Q clO Np φc = θG T Q (normHatX Q Np φc) := by
  rw [normHatX, ← AlgHom.coe_toRingHom, eval₂_comp_left, normHatG]
  congr 1
  · have := congrArg AlgHom.toRingHom (θG_substX T Q)
    rw [← this]; rfl
  · funext j; simp [θG]

end XP

/-! ### a finite polynomial spanning family of `𝒰` -/

theorem exists_span_family (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (L dF k : ℕ) :
    ∃ (r' : ℕ) (Z : Fin r' → Idx m₁ m₂ m₃ → Rx),
      (∀ i, (fun a => algebraMap Rx K (Z i a)) ∈ T.posPlane Rsp Q clO L dF k) ∧
      T.posPlane Rsp Q clO L dF k ≤ Submodule.span K (Set.range fun i a => algebraMap Rx K (Z i a)) := by
  classical
  set S : Set (Idx m₁ m₂ m₃ → K) := {Y' | ∃ Y : Idx m₁ m₂ m₃ → Rx, Y' = (fun a => algebraMap Rx K (Y a)) ∧
    (fun a => algebraMap Rx KTT (substTQ Q (Y a))) ∈ T.GammaSpan Rsp Q clO L dF k}
  have hP : T.posPlane Rsp Q clO L dF k = Submodule.span K S := rfl
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K S
  have hfin : b.Finite := LinearIndependent.setFinite hli
  have hmem : ∀ v : hfin.toFinset, ∃ Y : Idx m₁ m₂ m₃ → Rx,
      (v : Idx m₁ m₂ m₃ → K) = (fun a => algebraMap Rx K (Y a)) ∧
      (fun a => algebraMap Rx KTT (substTQ Q (Y a))) ∈ T.GammaSpan Rsp Q clO L dF k :=
    fun v => hbS ((Set.Finite.mem_toFinset hfin).1 v.2)
  choose Y hY using hmem
  refine ⟨hfin.toFinset.card, fun i => Y (hfin.toFinset.equivFin.symm i), fun i => ?_, ?_⟩
  · rw [hP, ← (hY _).1]
    exact Submodule.subset_span (hbS ((Set.Finite.mem_toFinset hfin).1 (hfin.toFinset.equivFin.symm i).2))
  · rw [hP, ← hspan]
    refine Submodule.span_mono fun v hv => ?_
    set v' : hfin.toFinset := ⟨v, (Set.Finite.mem_toFinset hfin).2 hv⟩
    refine ⟨hfin.toFinset.equivFin v', ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ((hY v').1).symm

/-! ### `PlaneSection` -/

/-- **`PlaneSection` proved**, from step 1 (`CoeffPolyInput`, Galois invariance of the orbit coefficients) -/
theorem planeSection_of (h1 : CoeffPolyInput) {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T}
    {ED : EigenData MM.T} {Δ : Finset (Fin ED.n)} : PlaneSection MM S3 ED Δ := by
  classical
  intro hd1 hOrb dF L q₀ _ hL η hη
  obtain ⟨Qb, hQb⟩ := Orb.exists_big MM.T
  refine ⟨Qb + ⌈((9 * dF + 8 : ℕ) : ℝ) / η⌉₊, fun Q _ hQ k hg => ?_⟩
  have hI : IK.QInt MM.T Q := hg.qint
  have hne : ∀ a, (MM.T.digitsOfArc Q clO a).Nonempty :=
    Orb.digits_nonempty MM.T Q clO hI (hQb Q (by omega))
  have hin : ∀ n ∈ Finset.Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), ∀ l, lsum l (MM.T.xAt Q clO n) = 0 :=
    fun n hn l => IK.inputs_vanish MM.T Q hI MM.balanced hL hn l
  have hηQ : ((9 * dF + 8 : ℕ) : ℝ) ≤ η * Q := by
    have h1 : ((9 * dF + 8 : ℕ) : ℝ) / η ≤ Q :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈((9 * dF + 8 : ℕ) : ℝ) / η⌉₊ ≤ Q by omega))
    rw [div_le_iff₀ hη] at h1; linarith
  have hg9 : 9 * dF + 8 ≤ ⌈η * Q⌉₊ := by
    have := le_trans hηQ (Nat.le_ceil (η * Q)); exact_mod_cast this
  have hgk : ⌈η * Q⌉₊ ≤ k := Nat.ceil_le.2 hg.hk
  have hstab := Orb.stable_of_gap MM.T Q clO hne S3.Rsp hg9 hgk hin hg.gap
  obtain ⟨s, hs⟩ := hOrb.1
  have hΔs : orbitFinset ED s = Δ := orbitFinset_of hOrb hg.le hg.act hs
  obtain ⟨c, hc⟩ := h1 MM.T ED hd1 s Δ.card
  obtain ⟨sec, hsec, hne0⟩ := exists_sec_ne hg.le hg.act hΔs hc
  obtain ⟨Yd, φd, hYd, hcomb⟩ := descent_RF MM.T Q hne hstab hsec
  obtain ⟨r', Z, hZ, hZspan⟩ := exists_span_family MM.T S3.Rsp Q L dF k
  set Y : Fin (Q + r') → Idx m₁ m₂ m₃ → Rx := Fin.append Yd Z
  set φa : Fin (Q + r') → RF := Fin.append φd (fun _ => 0)
  have hY : SpansWith (MM.T.posPlane S3.Rsp Q clO L dF k) Y := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun e => ?_) (fun j => ?_) i
      · simp only [Y, Fin.append_left]; exact hYd e
      · simp only [Y, Fin.append_right]; exact hZ j
    · refine hZspan.trans (Submodule.span_mono ?_)
      rintro _ ⟨j, rfl⟩
      exact ⟨Fin.natAdd Q j, by simp only [Y, Fin.append_right]⟩
  have hcombY : CombRel MM.T Q Y sec φa := by
    intro a
    rw [hcomb a, Fin.sum_univ_add]
    simp [Y, φa, Fin.append_left, Fin.append_right]
  refine ⟨Q + r', Y, hY, sec, hsec, φa, hcombY, fun Np hNp h0 => hne0 ?_⟩
  rw [normHatG_eq] at h0
  rw [fSec_eq MM.T Q hΔs hc hg.le hY hNp hcombY]
  have : normHatX Q Np φa = 0 := by
    have := congrArg (θH MM.T Q) h0
    rwa [θH_θG MM.T Q hne, map_zero] at this
  rw [this, map_zero]

/-- **`NormGridHypDL`, final form**: from `CoeffPolyInput` (step 1), the degree steps `Step3`, `Step4B`,
`OrdBound` and the restated `Step4O1` (`StepsInputL'`), and the polar inputs `ChartIdent`, `PolarGap`,
`PolarAllGap` -/
theorem normGridHypDL_final (h1 : CoeffPolyInput) (hsteps : StepsInputL')
    (hch : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T), ChartIdent MM S3)
    (hpol : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃),
      PolarGap MM Rsp)
    (hall : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃),
      PolarAllGap MM Rsp) : NormGridHypDL :=
  normGridHypDL_of_chart (fun _ _ _ _ _ => planeSection_of h1) h1 hsteps hch hpol hall

end NG

end S45

end Circle
