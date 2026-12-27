import P.S45.RamPuiseux

/-!
# S45/RamFrac — B4.5 (i) at the Puiseux extension: `ord ℓ(Y) ≥ 1` (branch "inertia moves `ℓ`")

`ramification_i_puiseux`: under the hypotheses of `ramification_iii_puiseux`, `w(ℓ(Y)) ≤ expNeg 1`.
`ramification_iii_puiseux` gives `ord ℓ(Y) > 0`; an order `θ ∈ (0,1)` is excluded by
`IF.moved_no_fractional_w` (activelog: the order `θ − 1` part of the log equation gives
`θ dP ≡ −q d_iP`, impossible at an index off list `i`), with the decomposition
`D α_b = φ ∂_bD + D s_b` from `HT.logDer_split` (`φ = D α_{c}/∂_{c}D` for some `c` in list `i` with
`∂_cD ≠ 0`, else `φ = q`).
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle

namespace S45

attribute [-instance] HahnSeries.powerSeriesAlgebra

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s s' : Fin ED.n}

open HT

variable (hDx : PdExt Dx) (hD : Irreducible D)
  (a : Idx m₁ m₂ m₃) (ξ : Kbar m₁ m₂ m₃)
  (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
  (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) (ι : Kbar m₁ m₂ m₃ →+* HahnSeries ℚ (Kbar m₁ m₂ m₃))
  (hιp : ∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r)
  (hint : ∀ b (y : Kbar m₁ m₂ m₃), ThB Dx D a ξ b (ι y) = ι (thD D Dx b y))

theorem ge_sub' {r : ℚ} {x y : HahnSeries ℚ 𝕂} (hx : Ge r x) (hy : Ge r y) : Ge r (x - y) :=
  le_trans (le_min hx hy) HahnSeries.min_orderTop_le_orderTop_sub

theorem fin3_ne_succ : ∀ x : Fin 3, x ≠ x + 1 := by decide

include hDx hD hDξ hDa hξ hιp hint in
/-- **B4.5 (i), branch "inertia moves `ℓ`", at the Puiseux extension**: `ord ℓ(Y) ≥ 1` -/
theorem ramification_i_puiseux (hst : GStable ED Δ)
    (AF : ActiveForm ED Δ Dx s) (AF' : ActiveForm ED Δ Dx s')
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0) (hS' : Sval 𝕂 T AF'.ρ AF'.nv ≠ 0)
    (hi : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hi' : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF'.nv i a * Sval 𝕂 T AF'.ρ AF'.nv = Dx a (Sval 𝕂 T AF'.ρ AF'.nv))
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (hii' : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF'.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF'.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF'.nv i a * g a) = 0)
    (hiii : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF.nv i a * g a = ED.lam s g)
    (hiii' : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF'.nv i a * g a = ED.lam s' g)
    (htw : ι (Sval 𝕂 T AF'.ρ AF'.nv) = tw (ι (Sval 𝕂 T AF.ρ AF.nv)))
    (hne : ∃ b, Dx b (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv ≠
      Dx b (Sval 𝕂 T AF'.ρ AF'.nv) / Sval 𝕂 T AF'.ρ AF'.nv)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hYG : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Gsp ED Δ)
    (hYH : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ kerF 𝕂 T)
    (hγ : wH 𝕂 (ι (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))))  ≤ 1)
    (hnil : ∀ x : Fin 3 → 𝕂, (∀ i, wH 𝕂 (ι (x i)) ≤ 1) →
      ∃ N : ℕ, ∀ b, wH 𝕂 (ι (((Matrix.of fun b a =>
          Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec
        (fun a => ∑ i, x i * if listOf a = i then polyBar (pderiv (some a) D) else 0) b)) < 1) :
    wH 𝕂 (ι (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)))) ≤ expNeg 1 := by
  obtain ⟨hlt, hdiv⟩ := ramification_iii_puiseux hDx hD a ξ hDξ hDa hξ ι hιp hint hst AF AF' hS hS' hi hi' hii hii' hiii hiii' htw hne Y hYG hYH hγ hnil
  set S := Sval 𝕂 T AF.ρ AF.nv
  set w := (wH 𝕂).comap ι
  have hwv : ∀ y, w y = wH 𝕂 (ι y) := fun y => rfl
  have hw : IsPadicExt D w := isPadicExt_w hD a ξ hDξ hDa hξ ι hιp
  set Yb : Idx m₁ m₂ m₃ → 𝕂 := toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)
  have hYb : ∀ a, Yb a = pb (Y a) := fun a => rfl
  set γ := ED.lam s Yb
  by_cases hγ0 : γ = 0
  · rw [hγ0, map_zero, map_zero]; simp
  have hιγ0 : ι γ ≠ 0 := (map_ne_zero ι).2 hγ0
  set θ := (ι γ).order with hθdef
  have hθT : (ι γ).orderTop = (θ : WithTop ℚ) := (HahnSeries.order_eq_orderTop_of_ne_zero hιγ0).symm
  rw [wH_of_orderTop hθT] at hlt ⊢
  have hθ0 : 0 < θ := by
    rw [← expNeg_zero] at hlt
    rcases lt_or_ge 0 θ with h | h
    · exact h
    · exact absurd ((expNeg_le_iff _ _).2 h) (not_le.2 hlt)
  rw [expNeg_le_iff]
  by_contra hθ1
  push_neg at hθ1
  -- data at the embedding
  have hD0 : pb D ≠ 0 := (map_ne_zero_iff _ pb_injective).2 hD.ne_zero
  set u := JD m₁ m₂ m₃ a ξ D
  have hu1 : u.orderTop = (1 : ℚ) := JD_orderTop_one hD a ξ hDξ hDa hξ
  have hrat : ∀ x : ℚ, x ≠ 0 → w (x : 𝕂) = 1 := fun x hx => by
    rw [hwv, map_ratCast, ← map_ratCast (HahnSeries.C (R := 𝕂) (Γ := ℚ)),
      wH_of_orderTop (orderTop_C_ne (by exact_mod_cast hx)), expNeg_zero]
  have hunit : ∀ x : ℚ, w (x : 𝕂) ≤ 1 := fun x => by
    by_cases h : x = 0
    · simp [h]
    · exact (hrat x h).le
  have ha1 : w (pb (pderiv (some a) D)) = 1 := by
    have hnd : ¬ D ∣ pderiv (some a) D := by
      rintro ⟨r, hr⟩; apply hDa; rw [hr, map_mul, hDξ, zero_mul]
    rw [hwv, hιp, wH_of_orderTop (orderTop_JD hDξ hDa hξ (r := pderiv (some a) D)
      (r' := pderiv (some a) D) (n := 0) (by rw [pow_zero, one_mul]) hnd), Nat.cast_zero,
      expNeg_zero]
  obtain ⟨π, hπ0, hπ, hπT⟩ := exists_pow_rat hD a ξ hDξ hDa hξ ι hιp hDx θ
  have hιπ0 : ι π ≠ 0 := (map_ne_zero ι).2 hπ0
  have hπpos : (0 : Γq) < w π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hπ0)
  have habθ : ∀ x : HahnSeries ℚ 𝕂, Ge 1 x → wH 𝕂 x < wH 𝕂 (ι π) := fun x hx =>
    wH_lt_of_above (lt_of_lt_of_le (by exact_mod_cast hθ1) hx) hπT
  set i : Fin 3 := listOf a + 1
  have hai : listOf a ≠ i := fin3_ne_succ _
  set L := Finset.univ.filter fun b : Idx m₁ m₂ m₃ => listOf b = i
  have haL : a ∉ L := fun h => hai (Finset.mem_filter.1 h).2
  have hlogS : ∀ b, listOf b = i → alphaLog 𝕂 T AF.nv i b = Dx b S / S := fun b h => by
    rw [eq_div_iff hS]; exact hi i b h
  obtain ⟨q, Φ, R, hΦ, hΦq, hR, hsplit⟩ := logDer_split hDx hD a ξ hDξ hDa hξ ι hιp hint hS
  have hupos : Above 0 u := by unfold Above; rw [hu1]; exact_mod_cast zero_lt_one
  -- the decomposition `D α_b = φ ∂_b D + D s_b` on list `i`
  have hdec : ∃ (φ : 𝕂) (sb : Idx m₁ m₂ m₃ → 𝕂), w φ ≤ 1 ∧ w (φ - q) < 1 ∧
      (∀ b, w (pb D * sb b) < w π) ∧
      ∀ b ∈ L, pb D * alphaLog 𝕂 T AF.nv i b = φ * pb (pderiv (some b) D) + pb D * sb b := by
    by_cases hex : ∃ c ∈ L, pderiv (some c) D ≠ 0
    · obtain ⟨c, hcL, hc0⟩ := hex
      have hQc : (JD m₁ m₂ m₃ a ξ (pderiv (some c) D)).orderTop = ((0 : ℚ) : WithTop ℚ) := by
        have := orderTop_JD hDξ hDa hξ (r := pderiv (some c) D) (r' := pderiv (some c) D) (n := 0)
          (by rw [pow_zero, one_mul]) (PD.not_dvd_pderiv hc0)
        simpa using this
      have hQc0 : JD m₁ m₂ m₃ a ξ (pderiv (some c) D) ≠ 0 := fun h => by
        rw [h, HahnSeries.orderTop_zero] at hQc; exact WithTop.top_ne_coe hQc
      have hpc0 : pb (pderiv (some c) D) ≠ 0 := fun h => hQc0 (by rw [← hιp, h, map_zero])
      have hQci : Pos (JD m₁ m₂ m₃ a ξ (pderiv (some c) D))⁻¹ := by
        unfold Pos; rw [orderTop_inv_eq hQc0 hQc, neg_zero]; rfl
      set φ := pb D * (Dx c S / S) / pb (pderiv (some c) D)
      have hιφ : ι φ = Φ + u * R c * (JD m₁ m₂ m₃ a ξ (pderiv (some c) D))⁻¹ := by
        rw [map_div₀, hsplit c, hιp]; field_simp; rw [mul_comm (R c)]
      refine ⟨φ, fun b => if listOf b = i then Dx b S / S - φ * pb (pderiv (some b) D) / pb D else 0,
        ?_, ?_, fun b => ?_, fun b hb => ?_⟩
      · rw [hwv, wH_le_one_iff, hιφ]
        exact pos_add hΦ (pos_mul (pos_mul hupos.le (hR c)) hQci)
      · rw [hwv, map_sub, hιφ, map_ratCast, ← map_ratCast (HahnSeries.C (R := 𝕂) (Γ := ℚ))]
        refine wH_lt_one_of_pos ?_
        have h1 : Above 0 (u * R c * (JD m₁ m₂ m₃ a ξ (pderiv (some c) D))⁻¹) :=
          above_mul (t := 0) (above_mul (t := 0) hupos (pos_le (hR c)) (by ring)) (pos_le hQci) (by ring)
        have := above_add hΦq h1
        rw [show Φ - HahnSeries.C (q : 𝕂) + u * R c * (JD m₁ m₂ m₃ a ξ (pderiv (some c) D))⁻¹ = Φ + u * R c * (JD m₁ m₂ m₃ a ξ (pderiv (some c) D))⁻¹ - HahnSeries.C (q : 𝕂)
          by ring] at this
        exact_mod_cast this
      · dsimp only
        split_ifs with hb
        · show wH 𝕂 (ι _) < wH 𝕂 (ι π)
          refine habθ _ ?_
          have e1 : ι (pb D * (Dx b S / S - φ * pb (pderiv (some b) D) / pb D)) =
              u * (R b - R c * (JD m₁ m₂ m₃ a ξ (pderiv (some c) D))⁻¹ * JD m₁ m₂ m₃ a ξ (pderiv (some b) D)) := by
            rw [show pb D * (Dx b S / S - φ * pb (pderiv (some b) D) / pb D) =
              pb D * (Dx b S / S) - φ * pb (pderiv (some b) D) by field_simp, map_sub, hsplit b,
              map_mul ι, hιφ, hιp]
            ring
          rw [e1]
          refine ge_mul hu1.ge (ge_sub' (pos_le (hR b)) ?_) (by ring)
          exact ge_mul (ge_mul (pos_le (hR c)) (pos_le hQci) rfl) (pos_le (pos_phi_ps _)) (by ring)
        · rw [mul_zero, map_zero]; exact hπpos
      · have hb' := (Finset.mem_filter.1 hb).2
        dsimp only; rw [if_pos hb', hlogS b hb']; field_simp; ring
    · push_neg at hex
      refine ⟨q, fun b => if listOf b = i then Dx b S / S else 0, hunit q, by
        rw [sub_self, map_zero]; exact zero_lt_one, fun b => ?_, fun b hb => ?_⟩
      · dsimp only
        split_ifs with hb
        · show wH 𝕂 (ι _) < wH 𝕂 (ι π)
          refine habθ _ ?_
          rw [hsplit b, hex b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩), map_zero, mul_zero,
            zero_add]
          exact ge_mul hu1.ge (pos_le (hR b)) (by ring)
        · rw [mul_zero, map_zero]; exact hπpos
      · have hb' := (Finset.mem_filter.1 hb).2
        dsimp only; rw [if_pos hb', hlogS b hb', hex b hb, map_zero, mul_zero, zero_add]
  obtain ⟨φ, sb, hφ, hφq, hsb, hα⟩ := hdec
  -- the remaining inputs
  have hJ : ∀ b, w (∑ c ∈ L, Dx b (Yb c) * pb (pderiv (some c) D)) ≤ w (pb D) := fun b => by
    obtain ⟨g, hg⟩ := hdiv i b
    have e : ∑ c ∈ L, Dx b (Yb c) * pb (pderiv (some c) D) =
        pb (∑ c ∈ L, pderiv (some b) (Y c) * pderiv (some c) D) := by
      simp only [hYb, Dx_pb hDx, map_sum, map_mul]
    rw [e, hg, map_mul, map_mul]
    exact mul_le_of_le_one_right' (by rw [pb_eq]; exact v_polyBar_le_one hD hw _)
  have hγsum : ∑ c, alphaLog 𝕂 T AF.nv i c * Yb c = γ := hiii i Yb hYH
  set l0 := γ / π
  have hl0T : (ι l0).orderTop = ((0 : ℚ) : WithTop ℚ) := by
    rw [map_div₀, div_eq_mul_inv, HahnSeries.orderTop_mul, hθT, orderTop_inv_eq hιπ0 hπT,
      ← WithTop.coe_add, add_neg_cancel]
  have hl0pos : Pos (ι l0) := by unfold Pos; rw [hl0T]; rfl
  have hDπ : w (pb D) < w π := by
    rw [hwv, hιp]
    exact wH_lt_of_above (lt_of_lt_of_le (by exact_mod_cast hθ1) hu1.ge) hπT
  exact IF.moved_no_fractional_w w Dx L (alphaLog 𝕂 T AF.nv i) (pb D) π (θ : 𝕂) φ (q : 𝕂) l0 0
    (fun c => pb (pderiv (some c) D)) sb Yb
    (fun c hc => alphaLog_off AF fun h => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    (by rw [pb_eq, v_polyBar_D hD hw]; exact expNeg_one_lt_one) hπ0 hDπ hπ hφ hφq hsb hα
    (fun c => v_polyBar_le_one hD hw _)
    (fun c b => by rw [hYb, Dx_pb hDx]; exact v_polyBar_le_one hD hw _) hJ
    (by rw [hγsum, hwv, wH_of_orderTop hθT, ← expNeg_zero, expNeg_le_iff]; exact hθ0.le)
    (by rw [hγsum, add_zero]; simp only [l0]; field_simp)
    (by rw [hwv, wH_of_orderTop hl0T, expNeg_zero])
    (fun b => by
      show wH 𝕂 (ι (pb D * Dx b l0)) < 1
      rw [iota_Dmul a ξ ι hint]; exact wH_lt_one_of_pos (thB_pos hD a ξ hDξ hDa hξ b hl0pos))
    (by rw [map_zero]; exact hπpos) (fun b => by rw [map_zero, mul_zero, map_zero]; exact hπpos)
    (fun b => logEq_single' AF hii i hYG b) (hrat θ hθ0.ne') a haL ha1

end S45

end Circle
