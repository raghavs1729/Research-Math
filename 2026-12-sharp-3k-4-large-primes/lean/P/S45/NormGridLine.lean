import P.S45.NormGridFSec

/-!
# S45/NormGridLine — `NormLine` from the degree steps of the orbit argument

`N̂(T)` at a generic `p` is `evp p (N̂_x)` and `ρ₀ N̂_x = fSec c sec` for the orbit coefficient `c = e_{|Δ|}`
(`NormGridFSec`). The regularity statements of `NormLine` come from statements about `fSec` in the parameter frame:

* `Step3` (verbatim): `fSec · det G^E ∈ ℂ[p][T^±]` — regular at every `t ≠ 0` off the finitely many roots
  of `det G` (no condition on `p`, `det G ∈ ℂ[T^±]`);
* `OrdBound` (verbatim): regular at `0`, order `≥ |Δ| k − C` at `∞`;
* `Step4B` (verbatim): pole order `≤ |Δ|` at the band;
* `Step4O1` (restated `Step4O`, w2-a6 l.946–948): regular at every `u ∉ {1} ∪ 𝒮 ∪ band`, and pole order `≤ j` at
  `u = 1` (with grid `det G_l(1) = 0`, a polar point with vacuous value condition);
* `Step4P` (the polar step, w2-a6 l.854–902, l.921–927 and `prop:w2-orbit` first paragraph): for the orbit `Δ`
  (all `d = 1`, active on `𝒰`), `(T − T_n) fSec` is regular at `T_n`, `n ∈ 𝒮` (at most one polar eigenform, of order
  `≤ 1`).

Every `PRegAt` gives regularity of `N̂` at generic `p` (`regAt_of_pReg`): finitely many conditions on `p`.

Proved here (compiles, standard axioms): `normLine_of_steps : NormLine` from `CoeffPolyInput`, `Step3`, `Step4B`,
`Step4O1`, `Step4P`, `OrdBound`.
-/

open MvPolynomial Circle S3 S3.O15

noncomputable section

namespace Circle

namespace S45

namespace NG

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "Rx" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "RX" => MvPolynomial (Idx m₁ m₂ m₃) RF

/-! ### the two restated / added step statements -/

/-- **step 4 elsewhere, restated** (`u = 1` treated like the band): `f` regular at every `u ∉ {1} ∪ 𝒮 ∪ band`,
`(T − 1)^j f` regular at `1` -/
def Step4O1At (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
    (∀ u : ℂˣ, (u : ℂ) ≠ 1 → (∀ n ∈ sPts MM.T Q L ∪ IK.band MM.T Q L, (u : ℂ) ≠ zeta Q ^ n) →
      PRegAt MM.T Q u (fSec MM.T Q c sec)) ∧
    PRegAt MM.T Q 1 (phiQ MM.T Q (lin 1) ^ j * fSec MM.T Q c sec)

def Step4O1 (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => Step4O1At MM S3 ED dF L Q k)

/-- **the polar step at `𝒮`** for an orbit `Δ` active on `𝒰`: simple poles at the `T_n` -/
def Step4PAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (Δ : Finset (Fin ED.n))
    (dF L Q : ℕ) [NeZero Q] (k : ℕ) : Prop :=
  ED.active (MM.T.posPlane S3.Rsp Q clO L dF k) = ↑Δ → ∀ s, orbitFinset ED s = Δ →
    ∀ c, CoeffPoly ED s Δ.card c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k, ∀ n ∈ sPts MM.T Q L,
      PRegAt MM.T Q (zU Q n) (phiQ MM.T Q (lin (zeta Q ^ n)) * fSec MM.T Q c sec)

def Step4P (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (Δ : Finset (Fin ED.n)) :
    Prop :=
  (∀ s ∈ Δ, ED.d s = 1) → GapFrame MM S3.Rsp (fun dF L Q _ k => Step4PAt MM S3 ED Δ dF L Q k)

/-! ### combining finitely many generic conditions -/

theorem exists_common {ι : Type*} (S : Finset ι) (P : ι → (Idx m₁ m₂ m₃ → ℂ) → Prop)
    (h : ∀ i ∈ S, ∃ hh : Rp, hh ≠ 0 ∧ ∀ p, MvPolynomial.eval p hh ≠ 0 → P i p) :
    ∃ hh : Rp, hh ≠ 0 ∧ ∀ p, MvPolynomial.eval p hh ≠ 0 → ∀ i ∈ S, P i p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun p _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a S ha ih =>
    obtain ⟨h₁, hh₁, H₁⟩ := h a (Finset.mem_insert_self a S)
    obtain ⟨h₂, hh₂, H₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨h₁ * h₂, mul_ne_zero hh₁ hh₂, fun p hp i hi => ?_⟩
    rw [map_mul] at hp
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact H₁ p (left_ne_zero_of_mul hp)
    · exact H₂ p (right_ne_zero_of_mul hp) i hi

/-! ### small identities -/

theorem evp_ιX_lin (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)
    (p : Idx m₁ m₂ m₃ → ℂ) (w : ℂ) :
    evp T Q clO p (ιX T Q clO (lin w)) = RatFunc.X - RatFunc.C w := by
  rw [lin, map_sub, map_sub, evp_ιX_T, zpow_one, ιX_C, evp_ιc T Q clO hne, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval_C]

theorem orbitFinset_of {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)} (hOrb : ED.IsOrbit ↑Δ)
    {𝒰 : Submodule K (Idx m₁ m₂ m₃ → K)} (hU : 𝒰 ≤ Hgen T) (hact : ED.active 𝒰 = ↑Δ) {s : Fin ED.n}
    (hs : s ∈ Δ) : orbitFinset ED s = Δ := by
  ext t
  rw [← Finset.mem_coe, coe_orbitFinset]
  constructor
  · intro ht
    have := active_orbit ED hU (by rw [hact]; exact hs) ht
    rw [hact] at this; exact this
  · intro ht
    exact hOrb.2 s hs t ht

/-! ### the assembly -/

theorem phi_lin_mul (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)
    (w : ℂ) (j : ℕ) (F : RX) :
    phiQ T Q (lin w) ^ j * ρ₀ F = ρ₀ (ιX T Q clO (lin w) ^ j * F) := by
  rw [map_mul, map_pow, ρ₀_ιX T Q clO hne]

theorem evp_lin_mul (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)
    (p : Idx m₁ m₂ m₃ → ℂ) (w : ℂ) (j : ℕ) (F : RX) :
    evp T Q clO p (ιX T Q clO (lin w) ^ j * F) = (RatFunc.X - RatFunc.C w) ^ j * evp T Q clO p F := by
  rw [map_mul, map_pow, evp_ιX_lin T Q hne]

/-- **`NormLine` from the degree steps** -/
theorem normLine_of_steps {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    {Δ : Finset (Fin ED.n)} (h1 : CoeffPolyInput) (h3 : Step3 MM S3 ED) (h4B : Step4B MM S3 ED)
    (h4O : Step4O1 MM S3 ED) (h4P : (∀ s, 1 ≤ ED.d s) → Step4P MM S3 ED Δ) (h5 : OrdBound MM S3 ED) :
    NormLine MM S3 ED Δ := by
  classical
  intro hd1 hOrb hdΔ dF L q₀ hq hL
  obtain ⟨C, hC⟩ := h5 dF L q₀ hq hL
  refine ⟨C, fun η hη => ?_⟩
  obtain ⟨Q₃, hQ₃⟩ := h3 dF L q₀ hq hL η hη
  obtain ⟨QB, hQB⟩ := h4B dF L q₀ hq hL η hη
  obtain ⟨QO, hQO⟩ := h4O dF L q₀ hq hL η hη
  obtain ⟨QP, hQP⟩ := h4P hd1 hdΔ dF L q₀ hq hL η hη
  obtain ⟨Q₅, hQ₅⟩ := hC η hη
  obtain ⟨Qb, hQb⟩ := Orb.exists_big MM.T
  refine ⟨Q₃ + QB + QO + QP + Q₅ + Qb, fun Q _ hQ k hg r Y hY Np hNp sec hsec φ hcomb => ?_⟩
  have hA := hg.adm
  have hI : IK.QInt MM.T Q := hg.qint
  have g3 := hQ₃ Q (by omega) hA hI k hg.hk hg.gap hg.ne
  have gB := hQB Q (by omega) hA hI k hg.hk hg.gap hg.ne
  have gO := hQO Q (by omega) hA hI k hg.hk hg.gap hg.ne
  have gP := hQP Q (by omega) hA hI k hg.hk hg.gap hg.ne hg.act
  have g5 := hQ₅ Q (by omega) hA hI k hg.hk hg.gap hg.ne
  have hne : ∀ a, (MM.T.digitsOfArc Q clO a).Nonempty :=
    Orb.digits_nonempty MM.T Q clO hI (hQb Q (by omega))
  obtain ⟨s, hs⟩ := hOrb.1
  have hΔs : orbitFinset ED s = Δ := orbitFinset_of hOrb hg.le hg.act hs
  obtain ⟨c, hc⟩ := h1 MM.T ED hd1 s Δ.card
  have hj1 : 1 ≤ Δ.card := Finset.card_pos.2 ⟨s, hs⟩
  have hjn : Δ.card ≤ ED.n := by simpa using Finset.card_le_univ Δ
  set F := normHatX Q Np φ
  have hF : fSec MM.T Q c sec = ρ₀ F := fSec_eq MM.T Q hΔs hc hg.le hY hNp hcomb
  -- step 3 and step 5
  obtain ⟨E, P, hEP⟩ := g3 s Δ.card hj1 hjn c hc sec hsec
  set g := (Orb.det0 MM.T Q clO) ^ E
  have hDg : Dg MM.T Q ^ E = Orb.κ g := by rw [map_pow]; rfl
  have hg0 : g ≠ 0 := pow_ne_zero _ fun h => Orb.det0_ne_zero MM.T Q clO hne (by rw [h, map_zero])
  have hEP' : ρ₀ F * phiQ MM.T Q (Orb.κ g) = phiQ MM.T Q P := by rw [← hF, ← hDg]; exact hEP
  obtain ⟨Z, hZ⟩ := reg_off_finite MM.T Q hne F g hg0 P hEP'
  obtain ⟨hP0, hPinf⟩ := g5 s Δ.card hj1 hjn c hc sec hsec E P hEP
  rw [hDg] at hP0 hPinf
  obtain ⟨gO1, gO2⟩ := gO s Δ.card hj1 hjn c hc sec hsec
  -- the generic conditions: the exceptional roots of `det G`, `𝒮`, the band, `1`
  obtain ⟨h₁, hh₁, H₁⟩ := exists_common (Z.filter fun u => u ≠ 0 ∧ u ∉ Tpts MM.T Q L ∧ u ∉ bandPts MM.T Q L ∧ u ≠ 1)
    (fun u p => RegAt (evp MM.T Q clO p F) u) fun u hu => by
      obtain ⟨-, hu0, huT, huB, hu1⟩ := Finset.mem_filter.1 hu
      have := gO1 (Units.mk0 u hu0) hu1 fun n hn h => by
        have h' : u = zeta Q ^ n := h
        rcases Finset.mem_union.1 hn with hn | hn
        · exact huT (h' ▸ Finset.mem_image_of_mem (fun s : ℕ => zeta Q ^ s) hn)
        · exact huB (h' ▸ Finset.mem_image_of_mem (fun s : ℕ => zeta Q ^ s) hn)
      rw [hF] at this
      exact regAt_of_pReg MM.T Q hne F this
  obtain ⟨h₂, hh₂, H₂⟩ := exists_common (sPts MM.T Q L)
    (fun n p => RegAt ((RatFunc.X - RatFunc.C (zeta Q ^ n)) ^ 1 * evp MM.T Q clO p F) (zeta Q ^ n))
    fun n hn => by
      have := gP s hΔs c hc sec hsec n hn
      rw [hF, ← pow_one (phiQ MM.T Q (lin (zeta Q ^ n))), phi_lin_mul MM.T Q hne] at this
      obtain ⟨hh, hh0, H⟩ := regAt_of_pReg MM.T Q hne _ this
      exact ⟨hh, hh0, fun p hp => by rw [← evp_lin_mul MM.T Q hne]; exact H p hp⟩
  obtain ⟨h₃, hh₃, H₃⟩ := exists_common (IK.band MM.T Q L)
    (fun n p => RegAt ((RatFunc.X - RatFunc.C (zeta Q ^ n)) ^ Δ.card * evp MM.T Q clO p F) (zeta Q ^ n))
    fun n hn => by
      have := gB s Δ.card hj1 hjn c hc sec hsec n hn
      rw [hF, phi_lin_mul MM.T Q hne] at this
      obtain ⟨hh, hh0, H⟩ := regAt_of_pReg MM.T Q hne _ this
      exact ⟨hh, hh0, fun p hp => by rw [← evp_lin_mul MM.T Q hne]; exact H p hp⟩
  obtain ⟨h₄, hh₄, H₄⟩ : ∃ hh : Rp, hh ≠ 0 ∧ ∀ p, MvPolynomial.eval p hh ≠ 0 →
      RegAt ((RatFunc.X - RatFunc.C 1) ^ Δ.card * evp MM.T Q clO p F) 1 := by
    have := gO2
    rw [hF, phi_lin_mul MM.T Q hne] at this
    obtain ⟨hh, hh0, H⟩ := regAt_of_pReg MM.T Q hne _ this
    exact ⟨hh, hh0, fun p hp => by rw [← evp_lin_mul MM.T Q hne]; exact H p hp⟩
  refine ⟨h₁ * h₂ * h₃ * h₄, mul_ne_zero (mul_ne_zero (mul_ne_zero hh₁ hh₂) hh₃) hh₄, fun p hp => ?_⟩
  simp only [map_mul] at hp
  have hp₄ := right_ne_zero_of_mul hp
  have hp₃ := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hp₂ := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
  have hp₁ := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
  have evF : evp MM.T Q clO p F = normHat MM.T Q ![true, true, false] Np φ p := evp_normHatX _ _ _ _ _ _
  obtain ⟨R0, Rdeg⟩ := reg0_deg MM.T Q hne F g hg0 P hEP' C Δ.card k hP0 hPinf p
  rw [evF] at R0 Rdeg
  have R1 : ∀ t : ℂ, t ≠ 0 → t ∉ Tpts MM.T Q L → t ∉ bandPts MM.T Q L → t ≠ 1 →
      RegAt (normHat MM.T Q ![true, true, false] Np φ p) t := by
    intro t ht0 htT htB ht1
    rw [← evF]
    by_cases htZ : t ∈ Z
    · exact H₁ p hp₁ t (Finset.mem_filter.2 ⟨htZ, ht0, htT, htB, ht1⟩)
    · exact hZ t ht0 htZ p
  have R2 : ∀ t ∈ Tpts MM.T Q L,
      RegAt ((RatFunc.X - RatFunc.C t) * normHat MM.T Q ![true, true, false] Np φ p) t := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
    have := H₂ p hp₂ n hn
    rwa [pow_one, evF] at this
  have R3 : ∀ t ∈ bandPts MM.T Q L,
      RegAt ((RatFunc.X - RatFunc.C t) ^ Δ.card * normHat MM.T Q ![true, true, false] Np φ p) t := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ht
    have := H₃ p hp₃ n hn
    rwa [evF] at this
  have R4 := H₄ p hp₄
  rw [evF] at R4
  exact ⟨R1, R2, R3, R4, R0, Rdeg⟩

/-- the degree steps for every positive active orbit -/
def StepsInputL : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)), IsPositiveActiveL MM S3 ED Δ →
    Step3 MM S3 ED ∧ Step4B MM S3 ED ∧ Step4O1 MM S3 ED ∧ ((∀ s, 1 ≤ ED.d s) → Step4P MM S3 ED Δ) ∧
      OrdBound MM S3 ED

/-- **`NormGridHypDL` from `PlaneSection` and the degree steps** -/
theorem normGridHypDL_of_steps
    (hS : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
      (Δ : Finset (Fin ED.n)), IsPositiveActiveL MM S3 ED Δ → PlaneSection MM S3 ED Δ)
    (h1 : CoeffPolyInput) (hsteps : StepsInputL) : NormGridHypDL :=
  normGridHypDL_of_inputs hS fun MM S3 ED Δ hPA =>
    let ⟨a, b, c, d, e⟩ := hsteps MM S3 ED Δ hPA
    normLine_of_steps h1 a b c d e

end NG

end S45

end Circle
