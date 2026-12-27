import P.S3.OrbitCond
import P.S3.OrbitUnisolve
import P.S3.OrbitInputs

/-!
# S3/OrbitCount — B3.11: many global sections (w2-a6.tex, Proposition `lem:w2-posfields`, "Global sections")

Source: "For a fixed generic `p` the conditions are those of (O) for the inputs `x_i(·, p)` … at each generic `p` the
conditions on the `N` values have rank at most `N − (4a−1)Q + O(1)` … they hold identically if they hold at
`n_{𝖽+c}` suitably generic points `p` … Hence the space of global sections has dimension at least
`N n_𝖽 − n_{𝖽+c}(N − (4a−1)Q + O(1))` … a fixed `𝖽` gives at least `εQ` global sections."

Here the count is done directly at twist `k = ⌈εQ⌉` (the source's "Splitting", first line, then needs no bundle
theory): the unknowns are the coefficients `c_{a,u} ∈ Hs(d_F + e_{list a})` for the digits `u` of `a` with `u + k ≤ E_a`
(at least `N − s k` of them), and `SectionsInput` follows (`sectionsInput_of`) from two named inputs:
* `OutputsHyp` — the rank clause of (O) (w1-rank.tex, Proposition `prop:outputs`, section 2 block, Step A:dim),
  specialized to the input family `x(T_n, p)`: at every `p` where the responses are defined (all `rDen(s, l)(p) ≠ 0`),
  the space `Opt p` of output digit vectors satisfying the value conditions at `p` has dimension `≥ (4a−1)Q − C`;
* `InputsGeneric` — `∏_{s ∈ 𝒮, l} rDen(s, l) ≠ 0` as a polynomial in `p` (the responses are defined at generic `p`:
  Lemma `w2-inputs`(b) — `G_l(T_s)ᵀ` has image `E_l` — with `IsLineResponse`, `den ≠ 0` on `E`; B3.11, not proved here).
-/

open Finset Circle MvPolynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace S3.Orb

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

section Count

variable (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ)

/-- output digit vectors -/
abbrev Out := (Σ a : Idx m₁ m₂ m₃, ↥(T.digitsOfArc Q ![true, true, false] a)) → ℂ

/-- output sum of list `l` at `T_s` -/
def yv (Y : Out T Q) (s : ℕ) (l : Fin 3) : ℂ :=
  ∑ a ∈ arcsOf (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l, ∑ u : ↥(T.digitsOfArc Q ![true, true, false] a),
    Y ⟨a, u⟩ * (zeta Q ^ (s : ℤ)) ^ (u : ℤ)

theorem yv_add (Y Y' : Out T Q) (s : ℕ) (l : Fin 3) : yv T Q (Y + Y') s l = yv T Q Y s l + yv T Q Y' s l := by
  simp only [yv, Pi.add_apply, add_mul, sum_add_distrib]

theorem yv_smul (r : ℂ) (Y : Out T Q) (s : ℕ) (l : Fin 3) : yv T Q (r • Y) s l = r * yv T Q Y s l := by
  simp only [yv, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

/-- **the pointwise solution space** of (O) at `p` -/
def Opt (p : Idx m₁ m₂ m₃ → ℂ) : Submodule ℂ (Out T Q) where
  carrier := {Y | (∀ s ∈ Icc (⌊T.A.mass * Q⌋₊ + 1) Q, ∀ l l' : Fin 3,
      yv T Q Y s l * eval p (lsum l' (T.xAt Q ![true, true, false] s)) =
        yv T Q Y s l' * eval p (lsum l (T.xAt Q ![true, true, false] s))) ∧
    (∀ s ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l l' : Fin 3,
      yv T Q Y s l * eval p (T.rNum Rsp Q ![true, true, false] s l') * eval p (T.rDen Rsp Q ![true, true, false] s l) =
        yv T Q Y s l' * eval p (T.rNum Rsp Q ![true, true, false] s l) * eval p (T.rDen Rsp Q ![true, true, false] s l'))}
  zero_mem' := ⟨fun s _ l l' => by simp [yv], fun s _ l l' => by simp [yv]⟩
  add_mem' := by
    rintro Y Y' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun s hs l l' => ?_, fun s hs l l' => ?_⟩
    · rw [yv_add, yv_add]; linear_combination h1 s hs l l' + h1' s hs l l'
    · rw [yv_add, yv_add]; linear_combination h2 s hs l l' + h2' s hs l l'
  smul_mem' := by
    rintro r Y ⟨h1, h2⟩
    refine ⟨fun s hs l l' => ?_, fun s hs l l' => ?_⟩
    · rw [yv_smul, yv_smul]; linear_combination r * h1 s hs l l'
    · rw [yv_smul, yv_smul]; linear_combination r * h2 s hs l l'

end Count

/-- **input (O)** (w1-rank.tex `prop:outputs`, rank clause, section 2 block), on the input family `x(T_n, p)` -/
def OutputsHyp (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (L : ℕ) : Prop :=
  ∃ (C : ℝ) (q₀ : ℕ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → ∀ p : Idx m₁ m₂ m₃ → ℂ,
    (∀ s ∈ Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), ∀ l, eval p (MM.T.rDen S3.Rsp Q ![true, true, false] s l) ≠ 0) →
    (4 * MM.T.A.mass - 1) * Q - C ≤ finrank ℂ (Opt MM.T S3.Rsp Q L p)

/-- **input (Lemma `w2-inputs`(b) with `IsLineResponse`)**: the responses are defined at generic `p` -/
def InputsGeneric (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (L : ℕ) : Prop :=
  ∃ (q₀ Q₀ : ℕ), 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Q₀ ≤ Q → Admissible q₀ Q →
    ∏ s ∈ Icc 1 (⌊MM.T.A.mass * Q⌋₊ - L), ∏ l : Fin 3, MM.T.rDen S3.Rsp Q ![true, true, false] s l ≠ 0

section Core

variable (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L dF k : ℕ)

/-- allowed digits at twist `k` -/
def Ua (a : Idx m₁ m₂ m₃) : Finset ℤ :=
  (T.digitsOfArc Q ![true, true, false] a).filter fun u => ∃ u' ∈ T.digitsOfArc Q ![true, true, false] a, u + k ≤ u'

/-- the space of unknowns -/
abbrev Csp := ∀ i : (Σ a : Idx m₁ m₂ m₃, ↥(Ua T Q k a)), ↥(Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (degA dF i.1))

/-- unknowns as a section -/
def emb : Csp T Q dF k →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℤ → Rp) where
  toFun c := fun a u => if h : u ∈ Ua T Q k a then (c ⟨a, ⟨u, h⟩⟩ : Rp) else 0
  map_add' c c' := by funext a u; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r c := by funext a u; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem emb_twist (c : Csp T Q dF k) (a : Idx m₁ m₂ m₃) (u : ℤ) (h : emb T Q dF k c a u ≠ 0) :
    u ∈ T.digitsOfArc Q ![true, true, false] a ∧ ∃ u' ∈ T.digitsOfArc Q ![true, true, false] a, u + k ≤ u' := by
  simp only [emb, LinearMap.coe_mk, AddHom.coe_mk] at h
  split_ifs at h with hu
  · exact (mem_filter.1 hu)
  · exact absurd rfl h

theorem emb_homog (c : Csp T Q dF k) (a : Idx m₁ m₂ m₃) (u : ℤ) : MultiHomog (emb T Q dF k c a u) (degA dF a) := by
  rw [multiHomog_iff]
  simp only [emb, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hu
  · exact (c ⟨a, ⟨u, hu⟩⟩).2
  · exact isWeightedHomogeneous_zero _ _ _

theorem emb_injective : Function.Injective (emb T Q dF k) := by
  intro c c' h
  funext i
  obtain ⟨a, u, hu⟩ := i
  have := congrFun (congrFun h a) u
  simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hu] at this
  exact Subtype.ext this

/-- values of the unknowns at a point -/
def evP (p : Idx m₁ m₂ m₃ → ℂ) : Csp T Q dF k →ₗ[ℂ] Out T Q where
  toFun c := fun i => eval p (emb T Q dF k c i.1 i.2)
  map_add' c c' := by funext i; simp
  map_smul' r c := by funext i; simp

theorem eval_yAt (p : Idx m₁ m₂ m₃ → ℂ) (c : Csp T Q dF k) (s : ℕ) (l : Fin 3) :
    eval p (T.yAt Q ![true, true, false] (emb T Q dF k c) s l) = yv T Q (evP T Q dF k p c) s l := by
  simp only [Trio.yAt, yv, map_sum, map_mul, eval_C, evP, LinearMap.coe_mk, AddHom.coe_mk]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_coe_sort (T.digitsOfArc Q ![true, true, false] a)]

/-- the condition spaces -/
def condSp (d : Fin 3 → ℕ) : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) → Submodule ℂ Rp
  | Sum.inl ll => Hs (degΩ dF ll.1 ll.2)
  | Sum.inr ll => Hs (degS dF d ll.1 ll.2)

instance (d : Fin 3 → ℕ) (i : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) :
    FiniteDimensional ℂ (condSp (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF d i) := by
  have hfd : ∀ δ : Fin 3 → ℕ, FiniteDimensional ℂ (Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ) := fun δ =>
    Submodule.finiteDimensional_of_le (Hs_le_span (D := ∑ l, δ l)
      (fun l => single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (mem_univ l)))
  rcases i with ll | ll
  · exact hfd _
  · exact hfd _

/-- **interpolation**: unknowns whose values satisfy (O) at a unisolvent set of points give a section -/
theorem emb_mem (d : Fin 3 → ℕ) (hdeg : ∀ l, (Rsp.num l).IsHomogeneous (d l + 1) ∧ (Rsp.den l).IsHomogeneous (d l))
    (P : Finset (Idx m₁ m₂ m₃ → ℂ))
    (hP : ∀ i, ∀ f ∈ condSp (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF d i, (∀ p ∈ P, eval p f = 0) → f = 0)
    (c : Csp T Q dF k) (hc : ∀ p ∈ P, evP T Q dF k p c ∈ Opt T Rsp Q L p) :
    emb T Q dF k c ∈ T.GammaSet Rsp Q ![true, true, false] L dF k := by
  have hh := emb_homog T Q dF k c
  refine ⟨emb_twist T Q dF k c, hh, fun s hs l l' => ?_, fun s hs l l' => ?_⟩
  · have hm := condΩ_mem T Q ![true, true, false] hh s l l'
    have h0 := hP (Sum.inl (l, l')) _ hm fun p hp => by
      rw [map_sub, map_mul, map_mul, eval_yAt, eval_yAt, sub_eq_zero]
      exact (hc p hp).1 s hs l l'
    exact sub_eq_zero.1 h0
  · have hm := condS_mem T Q ![true, true, false] Rsp hdeg hh s l l'
    have h0 := hP (Sum.inr (l, l')) _ hm fun p hp => by
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, eval_yAt, eval_yAt, sub_eq_zero]
      exact (hc p hp).2 s hs l l'
    exact sub_eq_zero.1 h0

end Core

section Exists

variable (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L dF k : ℕ)

theorem Hs_fd (δ : Fin 3 → ℕ) : FiniteDimensional ℂ (Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ) :=
  Submodule.finiteDimensional_of_le (Hs_le_span (D := ∑ l, δ l)
    (fun l => single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (mem_univ l)))

instance Csp_fd : FiniteDimensional ℂ (Csp T Q dF k) := by
  haveI := fun i : (Σ a : Idx m₁ m₂ m₃, ↥(Ua T Q k a)) => Hs_fd (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (degA dF i.1)
  infer_instance

theorem finrank_condSp_le (h3 : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (d : Fin 3 → ℕ) (D : ℕ) (hD : ∀ l, d l ≤ D)
    (i : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) :
    finrank ℂ (condSp (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF d i) ≤ fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (dF + 2 * (D + 1)) := by
  have key : ∀ δ : Fin 3 → ℕ, (∀ j, δ j ≤ dF + 2 * (D + 1)) →
      finrank ℂ (Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) δ) ≤ fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (dF + 2 * (D + 1)) := by
    intro δ hδ
    have := finrank_Hs_mono h3 δ (fun j => dF + 2 * (D + 1) - δ j)
    have e : δ + (fun j => dF + 2 * (D + 1) - δ j) = fun _ => dF + 2 * (D + 1) := by
      funext j; simp only [Pi.add_apply]; have := hδ j; omega
    rwa [e] at this
  rcases i with ⟨l, l'⟩ | ⟨l, l'⟩
  · exact key _ fun j => (degΩ_le dF l l' j).trans (by omega)
  · exact key _ fun j => degS_le dF d D hD l l' j

/-- **a nonzero section from (O)** at one order `Q`, given the size condition -/
theorem exists_section_of (h3 : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (d : Fin 3 → ℕ)
    (hdeg : ∀ l, (Rsp.num l).IsHomogeneous (d l + 1) ∧ (Rsp.den l).IsHomogeneous (d l)) (D : ℕ) (hD : ∀ l, d l ≤ D)
    (C : ℝ) (hO : ∀ p : Idx m₁ m₂ m₃ → ℂ,
      (∀ s ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l, eval p (T.rDen Rsp Q ![true, true, false] s l) ≠ 0) →
      (4 * T.A.mass - 1) * Q - C ≤ finrank ℂ (Opt T Rsp Q L p))
    (hg : ∏ s ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∏ l : Fin 3, T.rDen Rsp Q ![true, true, false] s l ≠ 0)
    (hX : (0 : ℝ) ≤ (Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(T.digitsOfArc Q ![true, true, false] a)) : ℝ) -
      ((4 * T.A.mass - 1) * Q - C))
    (hbig : (fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (dF + 2 * (D + 1)) : ℝ) *
        ((Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(T.digitsOfArc Q ![true, true, false] a)) : ℝ) -
          ((4 * T.A.mass - 1) * Q - C)) < finrank ℂ (Csp T Q dF k)) :
    ∃ c ∈ T.GammaSet Rsp Q ![true, true, false] L dF k, c ≠ 0 := by
  classical
  haveI := fun i => (inferInstance : FiniteDimensional ℂ (condSp (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF d i))
  obtain ⟨P, hPc, hPg, hP⟩ := unisolvent (condSp (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF d) hg _
    (finrank_condSp_le dF h3 d D hD)
  have hden : ∀ p ∈ P, ∀ s ∈ Icc 1 (⌊T.A.mass * Q⌋₊ - L), ∀ l,
      eval p (T.rDen Rsp Q ![true, true, false] s l) ≠ 0 := by
    intro p hp s hs l
    have := hPg p hp
    rw [map_prod] at this
    have h1 := (prod_ne_zero_iff.1 this) s hs
    rw [map_prod] at h1
    exact (prod_ne_zero_iff.1 h1) l (mem_univ _)
  set N := Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(T.digitsOfArc Q ![true, true, false] a))
  have hfin := finrank_le_iInf_comap (V := Csp T Q dF k) (J := ↥P) (fun _ => Out T Q)
    (fun p => evP T Q dF k p.1) (fun p => Opt T Rsp Q L p.1)
  set W := ⨅ p : ↥P, (Opt T Rsp Q L p.1).comap (evP T Q dF k p.1)
  have hOut : finrank ℂ (Out T Q) = N := by simp [N]
  have hterm : ∀ p : ↥P, ((finrank ℂ (Out T Q) - finrank ℂ (Opt T Rsp Q L p.1) : ℕ) : ℝ) ≤
      (N : ℝ) - ((4 * T.A.mass - 1) * Q - C) := by
    intro p
    have h1 := hO p.1 (hden p.1 p.2)
    have h2 : finrank ℂ (Opt T Rsp Q L p.1) ≤ finrank ℂ (Out T Q) := Submodule.finrank_le _
    rw [Nat.cast_sub h2, hOut]; linarith
  have hsum : ((∑ p : ↥P, (finrank ℂ (Out T Q) - finrank ℂ (Opt T Rsp Q L p.1)) : ℕ) : ℝ) ≤
      (fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (dF + 2 * (D + 1)) : ℝ) * ((N : ℝ) - ((4 * T.A.mass - 1) * Q - C)) := by
    push_cast
    refine (sum_le_sum fun p _ => hterm p).trans ?_
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPc) hX
  have hWpos : 0 < finrank ℂ W := by
    have h1 : (finrank ℂ (Csp T Q dF k) : ℝ) ≤ finrank ℂ W +
        ((∑ p : ↥P, (finrank ℂ (Out T Q) - finrank ℂ (Opt T Rsp Q L p.1)) : ℕ) : ℝ) := by exact_mod_cast hfin
    have : (0 : ℝ) < finrank ℂ W := by linarith
    exact_mod_cast this
  obtain ⟨c, hcW, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 hWpos)
  refine ⟨emb T Q dF k c, emb_mem T Rsp Q L dF k d hdeg P hP c fun p hp => ?_, fun h => hc0 ?_⟩
  · have := (Submodule.mem_iInf _).1 hcW ⟨p, hp⟩
    exact this
  · exact emb_injective T Q dF k (h.trans (map_zero _).symm)

end Exists

section Final

/-- `dim Csp ≥ #unknown positions · f(d_F)` -/
theorem finrank_Csp_ge (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (dF k : ℕ) (h3 : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) :
    Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(Ua T Q k a)) * fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF ≤
      finrank ℂ (Csp T Q dF k) := by
  haveI := fun i : (Σ a : Idx m₁ m₂ m₃, ↥(Ua T Q k a)) => Hs_fd (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (degA dF i.1)
  rw [Module.finrank_pi_fintype]
  have e : Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(Ua T Q k a)) * fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF =
      ∑ _i : (Σ a : Idx m₁ m₂ m₃, ↥(Ua T Q k a)), fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF := by
    rw [sum_const, card_univ, smul_eq_mul]
  rw [e]
  refine sum_le_sum fun i _ => ?_
  have := finrank_Hs_mono h3 (fun _ => dF) (eL (listOf i.1))
  rwa [← degA_eq] at this

theorem card_Ua_ge (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (k : ℕ)
    (hne : ∀ a, (T.digitsOfArc Q ![true, true, false] a).Nonempty) (a : Idx m₁ m₂ m₃) :
    ((T.digitsOfArc Q ![true, true, false] a).card : ℤ) - k ≤ (Ua T Q k a).card := by
  have hd := digitsOfArc_eq T Q ![true, true, false] hne a
  set B := IK.firstDigit T Q ![true, true, false] hne a
  set E := lastDigit T Q ![true, true, false] hne a
  have hBE := first_le_last T Q ![true, true, false] hne a
  have hsub : Icc B (E - k) ⊆ Ua T Q k a := by
    intro u hu
    rw [mem_Icc] at hu
    rw [Ua, mem_filter, hd, mem_Icc]
    refine ⟨⟨hu.1, by omega⟩, E, mem_Icc.2 ⟨hBE, le_rfl⟩, by omega⟩
  have h1 : ((Icc B (E - k)).card : ℤ) ≤ (Ua T Q k a).card := by exact_mod_cast card_le_card hsub
  have hcD : ((T.digitsOfArc Q ![true, true, false] a).card : ℤ) = E + 1 - B := by
    rw [hd, Int.card_Icc]; exact Int.toNat_of_nonneg (by omega)
  have hcI : (E - k + 1 - B : ℤ) ≤ ((Icc B (E - k)).card : ℤ) := by
    rw [Int.card_Icc]; exact Int.self_le_toNat _
  omega

theorem card_out_bounds (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hQ : IK.QInt T Q) (hbal : T.Balanced) :
    3 * T.A.mass * Q - Fintype.card (Idx m₁ m₂ m₃) ≤
        (Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(T.digitsOfArc Q ![true, true, false] a)) : ℝ) ∧
      (Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(T.digitsOfArc Q ![true, true, false] a)) : ℝ) ≤
        3 * T.A.mass * Q + Fintype.card (Idx m₁ m₂ m₃) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  have hc : ∀ a, |((T.digitsOfArc Q ![true, true, false] a).card : ℝ) - Q * (T.endOf a - T.startOf a)| ≤ 1 := by
    intro a
    rw [IK.card_digitsOfArc T Q _ hQ a]
    split_ifs <;> simp
  have hsum : ∑ a : Idx m₁ m₂ m₃, (Q : ℝ) * (T.endOf a - T.startOf a) = 3 * T.A.mass * Q := by
    rw [← mul_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Trio.endOf, Trio.startOf]
    have e1 : ∑ x : Fin m₁, (T.A.e x - T.A.b x) = T.A.mass := rfl
    have e2 : ∑ x : Fin m₂, (T.B.e x - T.B.b x) = T.B.mass := rfl
    have e3 : ∑ x : Fin m₃, (T.C.e x - T.C.b x) = T.C.mass := rfl
    rw [e1, e2, e3, ← hbal.1, ← hbal.2, ← hbal.1]; ring
  have hcard : ((Fintype.card (Idx m₁ m₂ m₃) : ℕ) : ℝ) = ∑ _a : Idx m₁ m₂ m₃, (1 : ℝ) := by simp
  push_cast
  have hlo : ∑ a : Idx m₁ m₂ m₃, ((Q : ℝ) * (T.endOf a - T.startOf a) - 1) ≤
      ∑ a : Idx m₁ m₂ m₃, ((T.digitsOfArc Q ![true, true, false] a).card : ℝ) :=
    sum_le_sum fun a _ => by have := hc a; rw [abs_le] at this; linarith
  have hhi : ∑ a : Idx m₁ m₂ m₃, ((T.digitsOfArc Q ![true, true, false] a).card : ℝ) ≤
      ∑ a : Idx m₁ m₂ m₃, ((Q : ℝ) * (T.endOf a - T.startOf a) + 1) :=
    sum_le_sum fun a _ => by have := hc a; rw [abs_le] at this; linarith
  rw [sum_sub_distrib, hsum, ← hcard] at hlo
  rw [sum_add_distrib, hsum, ← hcard] at hhi
  exact ⟨hlo, hhi⟩

/-- **B3.11 (many sections) from (O) and the genericity of the responses** -/
theorem sectionsInput_of
    (h : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T),
      ∃ L, 2 * m₃ + 1 ≤ L ∧ OutputsHyp MM S3 L ∧ InputsGeneric MM S3 L) : SectionsInput := by
  intro m₁ m₂ m₃ MM S3
  obtain ⟨L, hL, ⟨C, q₁, hq₁, hO⟩, ⟨q₂, Q₂, hq₂, hG⟩⟩ := h MM S3
  have h3 : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ := by have := MM.counts; omega
  choose d hdeg using S3.Rsp.homog
  set D := ∑ l, d l
  have hD : ∀ l, d l ≤ D := fun l => single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ l)
  set a := MM.T.A.mass
  have ha1 : 1 / 4 < a := MM.quarter_lt
  have ha2 : a ≤ 1 / 3 := MM.le_third
  have ha0 : 0 < a := by linarith
  set sI := Fintype.card (Idx m₁ m₂ m₃)
  have hs1 : (1 : ℝ) ≤ sI := by
    have : 1 ≤ sI := by
      simp only [sI, Fintype.card_sum, Fintype.card_fin]; omega
    exact_mod_cast this
  set θ : ℝ := (4 * a - 1) / (6 * a)
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  have hθa : θ * (3 * a) = (4 * a - 1) / 2 := by simp only [θ]; field_simp; ring
  obtain ⟨dF, hgood⟩ := exists_good_degree h3 θ hθ (2 * (D + 1))
  set ε : ℝ := (4 * a - 1) / (4 * sI)
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hsε : (sI : ℝ) * ε = (4 * a - 1) / 4 := by simp only [ε]; field_simp
  obtain ⟨Dd, hDd, hDdQ⟩ := exists_denom MM
  obtain ⟨Qb, hQb⟩ := exists_big MM.T
  set K : ℝ := θ * sI + 2 * sI + (1 + θ) * |C| + 1
  set Q₃ : ℕ := ⌈4 * K / (4 * a - 1) + 3 * (sI + |C|)⌉₊
  refine ⟨L, dF, q₁ * q₂ * Dd, max (max Q₂ Qb) Q₃, ε, hε, by positivity, hL, fun Q _ hQ hA => ?_⟩
  have hQ2 : Q₂ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
  have hQb' : Qb ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
  have hQ3 : Q₃ ≤ Q := le_trans (le_max_right _ _) hQ
  have hQint : IK.QInt MM.T Q := hDdQ Q (dvd_trans (dvd_mul_left _ _) hA.2)
  have hne := digits_nonempty MM.T Q ![true, true, false] hQint (hQb Q hQb')
  have hO' := hO Q ⟨hA.1, dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hA.2⟩
  have hG' := hG Q hQ2 ⟨hA.1, dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) hA.2⟩
  set k := ⌈ε * Q⌉₊
  have hk : (k : ℝ) ≤ ε * Q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨hNlo, hNhi⟩ := card_out_bounds MM.T Q hQint MM.balanced
  set N : ℝ := (Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(MM.T.digitsOfArc Q ![true, true, false] a)) : ℝ)
  have hQr : 4 * K / (4 * a - 1) + 3 * (sI + |C|) ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast hQ3)
  have h4a : 0 < 4 * a - 1 := by linarith
  have hKQ : 4 * K ≤ (4 * a - 1) * Q := by
    have h1 : 4 * K / (4 * a - 1) ≤ Q := by
      have : 0 ≤ 3 * ((sI : ℝ) + |C|) := by positivity
      linarith
    rw [div_le_iff₀ h4a] at h1; linarith
  have hQC : 3 * ((sI : ℝ) + |C|) ≤ Q := by
    have : 0 ≤ 4 * K / (4 * a - 1) := div_nonneg (by positivity) h4a.le
    linarith
  set f₀ := (fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF : ℝ)
  have hf₀ : 1 ≤ f₀ := by
    have := one_le_finrank_Hs (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) h3 (fun _ => dF)
    show (1 : ℝ) ≤ (fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF : ℝ)
    unfold fdim; exact_mod_cast this
  set M := (fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (dF + 2 * (D + 1)) : ℝ)
  have hX : 0 ≤ N - ((4 * a - 1) * Q - C) := by
    have := neg_abs_le C
    have haQ : a * Q ≤ (1 / 3) * Q := mul_le_mul_of_nonneg_right ha2 (Nat.cast_nonneg Q)
    have : (0 : ℝ) ≤ |C| := abs_nonneg C
    linarith
  -- `#unknowns ≥ N − s k`
  have hIx : N - sI * k ≤ (Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(Ua MM.T Q k a)) : ℝ) := by
    rw [Fintype.card_sigma]
    simp only [N, Fintype.card_sigma, Fintype.card_coe]
    push_cast
    have : ∑ x : Idx m₁ m₂ m₃, (((MM.T.digitsOfArc Q ![true, true, false] x).card : ℝ) - k) ≤
        ∑ x : Idx m₁ m₂ m₃, ((Ua MM.T Q k x).card : ℝ) :=
      sum_le_sum fun x _ => by exact_mod_cast card_Ua_ge MM.T Q k hne x
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at this
    linarith
  have hCsp := finrank_Csp_ge MM.T Q dF k h3
  have hCsp' : (N - sI * k) * f₀ ≤ finrank ℂ (Csp MM.T Q dF k) := by
    calc (N - sI * k) * f₀ ≤ (Fintype.card (Σ a : Idx m₁ m₂ m₃, ↥(Ua MM.T Q k a)) : ℝ) * f₀ :=
          mul_le_mul_of_nonneg_right hIx (by linarith)
      _ ≤ _ := by rw [show f₀ = (fdim (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) dF : ℝ) from rfl]; exact_mod_cast hCsp
  -- the main inequality `(1 + θ) X < N − s k`
  have hmain : (1 + θ) * (N - ((4 * a - 1) * Q - C)) < N - sI * k := by
    have hC := le_abs_self C
    have hC' := neg_abs_le C
    have e1 : θ * N ≤ θ * (3 * a * Q + sI) := mul_le_mul_of_nonneg_left hNhi hθ.le
    have e2 : (sI : ℝ) * k ≤ sI * (ε * Q + 1) := mul_le_mul_of_nonneg_left hk (by linarith)
    have e3 : θ * (3 * a * Q) = (4 * a - 1) / 2 * Q := by rw [← hθa]; ring
    have e4 : (sI : ℝ) * (ε * Q) = (4 * a - 1) / 4 * Q := by rw [← hsε]; ring
    have e5 : (1 + θ) * C ≤ (1 + θ) * |C| := mul_le_mul_of_nonneg_left hC (by linarith)
    have e1' : θ * N ≤ (4 * a - 1) / 2 * Q + θ * sI := by rw [mul_add, e3] at e1; exact e1
    have e2' : (sI : ℝ) * k ≤ (4 * a - 1) / 4 * Q + sI := by rw [mul_add, e4, mul_one] at e2; exact e2
    have e6 : 0 ≤ θ * ((4 * a - 1) * Q) := by positivity
    have hK : K = θ * sI + 2 * sI + (1 + θ) * |C| + 1 := rfl
    nlinarith
  have hbig : M * (N - ((4 * a - 1) * Q - C)) < finrank ℂ (Csp MM.T Q dF k) := by
    have h1 : M * (N - ((4 * a - 1) * Q - C)) ≤ (1 + θ) * f₀ * (N - ((4 * a - 1) * Q - C)) :=
      mul_le_mul_of_nonneg_right hgood hX
    have h2 : (1 + θ) * f₀ * (N - ((4 * a - 1) * Q - C)) < (N - sI * k) * f₀ := by
      have := mul_lt_mul_of_pos_right hmain (show (0 : ℝ) < f₀ by linarith)
      linarith
    linarith
  exact exists_section_of MM.T S3.Rsp Q L dF k h3 d hdeg D hD C hO' hG' hX hbig

end Final

/-- **input (O) and the genericity of the responses**, for every matched minimum -/
def OutputsInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T),
    ∃ L, 2 * m₃ + 1 ≤ L ∧ OutputsHyp MM S3 L ∧ InputsGeneric MM S3 L

/-- **the assembler's field `orbit`** from (O) with the genericity of the responses (`OutputsInput`), the product
formula of B3.10 (`ProjEqInput`) and the active orbit (`ActiveOrbitInput'`, B3.14–B3.16 and B3.17(b)) -/
theorem orbit_field_of_outputs (hO : OutputsInput) (h10 : ProjEqInput) (h : ActiveOrbitInput') :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      ∃ Δ : Finset (Fin ED.n), IsPositiveActive MM S3 ED Δ :=
  orbit_field' (sectionsInput_of hO) h10 h

end S3.Orb

namespace S3.Orb

/-- **export for the `specialization` argument**: `∀ ED, ∃ Δ, PosActiveCore ∧ MultOne` -/
theorem posActiveCore_multOne (hs : SectionsInput) (h10 : ProjEqInput) (h : ActiveOrbitInput') :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      ∃ Δ : Finset (Fin ED.n), PosActiveCore MM S3 ED Δ ∧ MultOne MM S3 ED Δ := by
  intro m₁ m₂ m₃ MM S3 ED
  obtain ⟨L, dF, q₀, Q₀, ε, hε, hq₀, hL, hm⟩ := manySectionsInput_of hs MM S3
  obtain ⟨Δ, horb, hone⟩ := activeOrbitInput_of h10 h MM S3 ED
  obtain ⟨D, hD, hDQ⟩ := exists_denom MM
  exact ⟨Δ, posActiveCore_of' MM S3 ED Δ dF L (q₀ * D) Q₀ ε hε (Nat.mul_pos hq₀ hD) hL (manySections_mono D hm)
    (descentHyp' MM S3 dF L (q₀ * D) hL (fun Q h => hDQ Q (dvd_trans (dvd_mul_left _ _) h)))
    (horb dF L (q₀ * D) hL (Nat.mul_pos hq₀ hD)), hone⟩

end S3.Orb
