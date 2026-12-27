import P.S3.Orbit15Main

/-!
# S3/DegreeGlue — `DegreeInput` (w2-a6 l.939–955) from the orbit coefficients and their vanishing on sections

Source (Proposition `w2-orbit`, proof, second paragraph): for an orbit `Λ` put `Π_Λ(Z;Y) = ∏_{λ∈Λ}(Z − λ(Y))`, with
coefficients `c_j ∈ 𝕂[Y]`; one shows `c_j = 0` on `𝒰` for `j ≥ 1` by applying `c_j` to the fields of the sections
of `𝓕` on the `T`-line; then `Π_Λ = Z^{|Λ|}` on `𝒰` and every `λ ∈ Λ` vanishes on `𝒰`.

Named statements (NOT proved here):
* step 1, `CoeffPolyInput`: the `j`-th elementary symmetric function of an orbit, on `H`, is a polynomial `c` over
  `K = ℂ(z,x)` (`CoeffPoly`; Galois invariance);
* steps 2–6 together, `SecVanishAt` (one frame): for an orbit integral on every regular section of `𝒰`, `c`
  vanishes, after `z = T^Q`, on the field of every section of `Γ(k)` (`fSec = 0`); `DegreeSteps.lean` cuts it.

Proved here (compiles, standard axioms): `degreeAt_of_sec` (one frame), `orbitDegree_of_sec` (`OrbitDegree`
from `CoeffPolyInput` and `SectionVanish`), `degreeInput_of_sec`. Ingredients: `GammaSet` is a `ℂ`-space and
`fieldX` is `ℂ`-linear; a polynomial vanishing on a `ℂ`-subspace vanishes on its span (`eval_span_zero`);
`ψ_Q(𝒰) ⊆ GammaSpan` (`psiQ_posPlane`); all `e_j = 0` (`1 ≤ j ≤ |Λ|`) forces the roots to vanish
(`zero_of_esymm`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- the closed/open pattern of the lists (PROOF.md: closed, closed, open) -/
abbrev clO : Fin 3 → Bool := ![true, true, false]

/-! ## step 1: the orbit coefficients -/

/-- `e_j(λ_t(h) : t ∈ orbit(s))` -/
def orbEsymm {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (j : ℕ) (h : Idx m₁ m₂ m₃ → K) : Kb :=
  ((orbitFinset ED s).val.map fun t => ED.lam t (toBar h)).esymm j

/-- `c` represents `e_j` of the orbit of `s` on `H` -/
def CoeffPoly {T : Trio m₁ m₂ m₃} (ED : EigenData T) (s : Fin ED.n) (j : ℕ) (c : MvPolynomial (Idx m₁ m₂ m₃) K) :
    Prop :=
  ∀ h ∈ Hgen T, algebraMap K Kb (MvPolynomial.eval h c) = orbEsymm ED s j h

/-- **step 1** (w2-a6 l.940–941: "coefficients `c_j(Y) ∈ 𝕂[Y]`"): Galois invariance of `Π_Λ` -/
def CoeffPolyInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (ED : EigenData T), (∀ s, 1 ≤ ED.d s) →
    ∀ s j, ∃ c : MvPolynomial (Idx m₁ m₂ m₃) (Kzx m₁ m₂ m₃), CoeffPoly ED s j c

/-! ## the value on a section and the statement of steps 2–6 -/

/-- `c(ψ_Q, Y_sec)`: the coefficient `c` (coefficients `z ↦ T^Q`) at the field of a section -/
def fSec (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (c : MvPolynomial (Idx m₁ m₂ m₃) K)
    (sec : Idx m₁ m₂ m₃ → ℤ → Rp) : Trio.KT m₁ m₂ m₃ :=
  MvPolynomial.eval (T.fieldX Q clO sec) (MvPolynomial.map (IK.psiQ Q) c)

/-- the hypothesis of `DegreeAt`: every member of the orbit of `s` is integral on every regular section of `𝒰` -/
def OrbIntegral {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    (𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)) (s : Fin ED.n) : Prop :=
  ∀ t ∈ orbitSet ED s, ∀ Y', RegSecE 𝒰 Y' → val (lamΩ ED t (fun a => φ (Y' a))) ≤ 1

/-- **steps 2–6 at one frame**: for an integral orbit, every coefficient `c_j` (`1 ≤ j ≤ n`) vanishes on the
fields of the sections of `Γ(k)` -/
def SecVanishAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ s, OrbIntegral ED (MM.T.posPlane S3.Rsp Q clO L dF k) s → ∀ j, 1 ≤ j → j ≤ ED.n →
    ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k, fSec MM.T Q c sec = 0

/-- a statement at every gap frame (the frame of `PolarGap`), with access to `dF, L, Q, k` -/
def GapFrame (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (P : ℕ → ℕ → (Q : ℕ) → [NeZero Q] → ℕ → Prop) : Prop :=
  ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
    ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt MM.T Q → ∀ k : ℕ, η * Q ≤ k →
      MM.T.GammaSpan Rsp Q clO L dF (k - ⌈η * Q⌉₊) = MM.T.GammaSpan Rsp Q clO L dF k →
      MM.T.posPlane Rsp Q clO L dF k ≠ ⊥ → P dF L Q k

/-- **steps 2–6** at every gap frame -/
def SectionVanish (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => SecVanishAt MM S3 ED dF L Q k)

/-! ## `GammaSet` is a `ℂ`-space, `fieldX` is `ℂ`-linear -/

section lin

variable (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L dF k : ℕ)

theorem yAt_add (c c' : Idx m₁ m₂ m₃ → ℤ → Rp) (s : ℕ) (l : Fin 3) :
    T.yAt Q clO (c + c') s l = T.yAt Q clO c s l + T.yAt Q clO c' s l := by
  simp only [Trio.yAt, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem yAt_smul (r : ℂ) (c : Idx m₁ m₂ m₃ → ℤ → Rp) (s : ℕ) (l : Fin 3) :
    T.yAt Q clO (r • c) s l = MvPolynomial.C r * T.yAt Q clO c s l := by
  simp only [Trio.yAt, Pi.smul_apply, Finset.mul_sum, smul_eq_C_mul, mul_assoc]

theorem multiHomog_add {f g : Rp} {deg : Fin 3 → ℕ} (hf : MultiHomog f deg) (hg : MultiHomog g deg) :
    MultiHomog (f + g) deg := fun m hm l => by
  classical
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  exacts [hf m h l, hg m h l]

theorem multiHomog_smul {f : Rp} {deg : Fin 3 → ℕ} (r : ℂ) (hf : MultiHomog f deg) : MultiHomog (r • f) deg :=
  fun m hm l => hf m (MvPolynomial.support_smul hm) l

theorem gammaSet_zero : (0 : Idx m₁ m₂ m₃ → ℤ → Rp) ∈ T.GammaSet Rsp Q clO L dF k := by
  refine ⟨fun a u h => absurd rfl h, fun a u m hm => by simp at hm, fun s _ l l' => ?_, fun s _ l l' => ?_⟩ <;>
    simp [Trio.yAt]

theorem gammaSet_add {c c' : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q clO L dF k)
    (hc' : c' ∈ T.GammaSet Rsp Q clO L dF k) : c + c' ∈ T.GammaSet Rsp Q clO L dF k := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  obtain ⟨h1', h2', h3', h4'⟩ := hc'
  refine ⟨fun a u hne => ?_, fun a u => multiHomog_add (h2 a u) (h2' a u), fun s hs l l' => ?_,
    fun s hs l l' => ?_⟩
  · by_cases h : c a u = 0
    · have : c' a u ≠ 0 := by simpa [h] using hne
      exact h1' a u this
    · exact h1 a u h
  · rw [yAt_add, yAt_add, add_mul, add_mul, h3 s hs l l', h3' s hs l l']
  · rw [yAt_add, yAt_add, add_mul, add_mul, add_mul, add_mul, h4 s hs l l', h4' s hs l l']

theorem gammaSet_smul (r : ℂ) {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q clO L dF k) :
    r • c ∈ T.GammaSet Rsp Q clO L dF k := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨fun a u hne => h1 a u (fun h => hne (by simp [h])), fun a u => multiHomog_smul r (h2 a u),
    fun s hs l l' => ?_, fun s hs l l' => ?_⟩
  · rw [yAt_smul, yAt_smul]; linear_combination MvPolynomial.C r * h3 s hs l l'
  · rw [yAt_smul, yAt_smul]; linear_combination MvPolynomial.C r * h4 s hs l l'

theorem fieldX_add (c c' : Idx m₁ m₂ m₃ → ℤ → Rp) :
    T.fieldX Q clO (c + c') = T.fieldX Q clO c + T.fieldX Q clO c' := by
  funext a
  simp only [Trio.fieldX, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem fieldX_smul (r : ℂ) (c : Idx m₁ m₂ m₃ → ℤ → Rp) :
    T.fieldX Q clO (r • c) = algebraMap ℂ (Trio.KT m₁ m₂ m₃) r • T.fieldX Q clO c := by
  funext a
  simp only [Trio.fieldX, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C, mul_assoc]

end lin

/-! ## polynomials vanishing on a `ℂ`-subspace vanish on its span -/

theorem eval_span_zero {L n : Type*} [Field L] [Algebra ℂ L] [Fintype n] (S : Set (n → L))
    (h0 : (0 : n → L) ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hsmul : ∀ r : ℂ, ∀ x ∈ S, algebraMap ℂ L r • x ∈ S) (P : MvPolynomial n L)
    (hP : ∀ x ∈ S, MvPolynomial.eval x P = 0) : ∀ w ∈ Submodule.span L S, MvPolynomial.eval w P = 0 := by
  classical
  intro w hw
  obtain ⟨r, f, g, rfl⟩ := Submodule.mem_span_set'.1 hw
  let B : Fin r → n → L := fun i => (g i : n → L)
  let Qp : MvPolynomial (Fin r) L := aeval (fun a => ∑ i, X i * C (B i a)) P
  have hQ : ∀ c, MvPolynomial.eval c Qp = MvPolynomial.eval (∑ i, c i • B i) P := by
    intro c
    have key : ∀ p : MvPolynomial n L, MvPolynomial.eval c (aeval (fun a => ∑ i, X i * C (B i a)) p) =
        MvPolynomial.eval (∑ i, c i • B i) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C x => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p a hp => simp [hp, Finset.sum_apply]
    exact key P
  have hmem : ∀ (t : Finset (Fin r)) (c : Fin r → ℂ), ∑ i ∈ t, algebraMap ℂ L (c i) • B i ∈ S := by
    intro t c
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd _ (hsmul _ _ (g i).2) _ ih
  have hQ0 : Qp = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap ℂ L))
      (fun _ => Set.infinite_range_of_injective (algebraMap ℂ L).injective) fun x hx => ?_
    choose c hc using fun i => hx i (Set.mem_univ i)
    rw [hQ, map_zero]
    have e : (∑ i, x i • B i) = ∑ i ∈ Finset.univ, algebraMap ℂ L (c i) • B i := by
      simp only [hc]
    rw [e]; exact hP _ (hmem _ _)
  have e : (∑ i, f i • (g i : n → L)) = ∑ i, f i • B i := rfl
  rw [e, ← hQ, hQ0, map_zero]

/-! ## `ψ_Q(𝒰) ⊆ GammaSpan` -/

theorem psiQ_posPlane (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L dF k : ℕ)
    {Y : Idx m₁ m₂ m₃ → K} (hY : Y ∈ T.posPlane Rsp Q clO L dF k) :
    (fun a => IK.psiQ Q (Y a)) ∈ T.GammaSpan Rsp Q clO L dF k := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y₀, rfl, hY₀⟩ := hx
    have e : (fun a => IK.psiQ Q (algebraMap _ (Kzx m₁ m₂ m₃) (Y₀ a))) =
        fun a => algebraMap _ (Trio.KT m₁ m₂ m₃) (substTQ Q (Y₀ a)) := by
      funext a; exact IK.psiQ_algebraMap Q _
    rw [e]; exact hY₀
  | zero =>
    have e : (fun a => IK.psiQ Q ((0 : Idx m₁ m₂ m₃ → K) a)) = 0 := by funext a; simp
    rw [e]; exact (T.GammaSpan Rsp Q clO L dF k).zero_mem
  | add x y _ _ hx hy =>
    have e : (fun a => IK.psiQ Q ((x + y) a)) = (fun a => IK.psiQ Q (x a)) + fun a => IK.psiQ Q (y a) := by
      funext a; simp
    rw [e]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : (fun a => IK.psiQ Q ((r • x) a)) = IK.psiQ Q r • fun a => IK.psiQ Q (x a) := by
      funext a; simp
    rw [e]; exact Submodule.smul_mem _ _ hx

/-! ## the last step: vanishing elementary symmetric functions -/

theorem zero_of_esymm {R : Type*} [Field R] (m : Multiset R)
    (h : ∀ j, 1 ≤ j → j ≤ Multiset.card m → m.esymm j = 0) {a : R} (ha : a ∈ m) : a = 0 := by
  have hP : (m.map fun t => Polynomial.X - Polynomial.C t).prod = Polynomial.X ^ Multiset.card m := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      rw [h j (by omega) (by have := Finset.mem_range.1 hj; omega)]
      simp
    · intro h0; simp at h0
  have := congrArg (Polynomial.eval a) hP
  rw [Polynomial.eval_multiset_prod, Polynomial.eval_pow, Polynomial.eval_X] at this
  have h0 : (Multiset.map (Polynomial.eval a) (m.map fun t => Polynomial.X - Polynomial.C t)).prod = 0 := by
    apply Multiset.prod_eq_zero
    rw [Multiset.map_map]
    exact Multiset.mem_map.2 ⟨a, ha, by simp⟩
  rw [h0] at this
  exact pow_eq_zero_iff'.1 this.symm |>.1

/-! ## the glue -/

/-- **`DegreeAt` at one frame from steps 1 and 2–6** -/
theorem degreeAt_of_sec {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} (ED : EigenData MM.T)
    (hcoef : ∀ s j, ∃ c, CoeffPoly ED s j c) {Q : ℕ} [NeZero Q] {dF L k : ℕ}
    (hU : MM.T.posPlane S3.Rsp Q clO L dF k ≤ Hgen MM.T) (hsv : SecVanishAt MM S3 ED dF L Q k) :
    DegreeAt ED (MM.T.posPlane S3.Rsp Q clO L dF k) := by
  intro s hint Y hY
  have hz : ∀ j, 1 ≤ j → j ≤ ED.n → orbEsymm ED s j Y = 0 := by
    intro j hj1 hjn
    obtain ⟨c, hc⟩ := hcoef s j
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
        exact hsv s hint j hj1 hjn c hc x hx
    have hYT := psiQ_posPlane MM.T S3.Rsp Q L dF k hY
    have h1 : IK.psiQ Q (MvPolynomial.eval Y c) = 0 := by
      rw [← hvan _ hYT, MvPolynomial.eval_map]
      show IK.psiQ Q (MvPolynomial.eval₂ (RingHom.id _) Y c) = MvPolynomial.eval₂ (IK.psiQ Q) (fun a => IK.psiQ Q (Y a)) c
      rw [MvPolynomial.eval₂_comp_left]; rfl
    have h0 : MvPolynomial.eval Y c = 0 := by
      have := (IK.psiQ Q).injective (h1.trans (map_zero _).symm); exact this
    rw [← hc Y (hU hY), h0, map_zero]
  have hcard : Multiset.card ((orbitFinset ED s).val.map fun t => ED.lam t (toBar Y)) ≤ ED.n := by
    rw [Multiset.card_map, Finset.card_val]
    exact (Finset.card_le_univ _).trans (by simp)
  apply zero_of_esymm ((orbitFinset ED s).val.map fun t => ED.lam t (toBar Y))
    (fun j hj1 hj => hz j hj1 (hj.trans hcard))
  refine Multiset.mem_map.2 ⟨s, ?_, rfl⟩
  rw [Finset.mem_val, ← Finset.mem_coe, coe_orbitFinset]
  exact mem_orbitSet_self ED s

/-- **`OrbitDegree` from steps 1 and 2–6** -/
theorem orbitDegree_of_sec {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} (ED : EigenData MM.T)
    (hcoef : ∀ s j, ∃ c, CoeffPoly ED s j c) (hsv : SectionVanish MM S3 ED) : OrbitDegree MM S3 ED := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, hQ₁⟩ := hsv dF L q₀ hq hL η hη
  obtain ⟨Q₂, hQ₂⟩ := atGaps_le_H MM S3.Rsp dF L q₀ hq hL η hη
  exact ⟨max Q₁ Q₂, fun Q _ hQ hA hI k hk hg hne =>
    degreeAt_of_sec ED hcoef (hQ₂ Q (le_trans (le_max_right _ _) hQ) hA hI k hk hg hne)
      (hQ₁ Q (le_trans (le_max_left _ _) hQ) hA hI k hk hg hne)⟩

/-- **steps 2–6 at every frame**, quantified -/
def SectionVanishInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → SectionVanish MM S3 ED

/-- **`DegreeInput` from step 1 and steps 2–6** -/
theorem degreeInput_of_sec (h1 : CoeffPolyInput) (h26 : SectionVanishInput) : DegreeInput := by
  intro m₁ m₂ m₃ MM S3 ED hd
  exact orbitDegree_of_sec ED (h1 MM.T ED hd) (h26 MM S3 ED hd)

end S3.O15
