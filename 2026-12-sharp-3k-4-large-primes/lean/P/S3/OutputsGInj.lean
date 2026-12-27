import P.S3.OutputsGBasic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Circle.OGrid — Grid/Inj — BLUEPRINT B2.5 (minimuminputs.md l.37–49)

* `Vspace_inj_on_Omega` (i): a vector of `V_X` vanishing on `Ω` is zero when the digit set misses
  at least `R` residues (consecutive Vandermonde on the `R` run frequencies).
* `Vspace_eq_span`, `Vspace_mul_mem` (i, products): `V_X V_Y ⊆ V_{X+Y}`.
* `exists_Wspace_ne_zero` (ii): if at least `R` digits `u` have `u + 1` also a digit, each position
  of `Ω` carries a vector of `W_X` not vanishing there (the `P₀(ζZ) − ζⁿP₀(Z)` argument).
-/

open Complex Polynomial Finset Pointwise

noncomputable section

namespace Circle.OGrid

variable (Q : ℕ) [NeZero Q]

/-- the character `s ↦ ζ^{s u}` -/
def chi (u : ZMod Q) : ZMod Q → ℂ := fun s => zeta Q ^ (s.val * u.val)

theorem zeta_pow_cast_val_mul (a w : ℕ) : zeta Q ^ ((a : ZMod Q).val * w) = zeta Q ^ (a * w) := by
  apply zeta_pow_eq_of_cast; push_cast; rw [ZMod.natCast_zmod_val]

/-- a sum over `ZMod Q` of a function vanishing on `Ω` is a sum over the run `1, …, R` -/
theorem sum_eq_sum_run (R : ℕ) (hRQ : R < Q) (g : ZMod Q → ℂ) (hg : ∀ s ∈ Omega Q R, g s = 0) :
    ∑ s : ZMod Q, g s = ∑ n ∈ range R, g ((1 + n : ℕ) : ZMod Q) := by
  have h1 : ∑ s : ZMod Q, g s = ∑ k ∈ range Q, g (k : ZMod Q) := by
    rw [← sum_zmod Q (fun k => g (k : ZMod Q))]
    simp only [ZMod.natCast_zmod_val]
  have h2 := Finset.sum_Ico_eq_sum_range (fun k => g (k : ZMod Q)) 1 (R + 1)
  simp only [Nat.add_sub_cancel] at h2
  rw [h1, ← h2]
  · symm
    apply Finset.sum_subset
    · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
    · intro k hk hk'
      apply hg
      simp only [mem_Ico, mem_range, not_and, not_lt] at hk hk'
      simp only [Omega, Srun, Set.mem_compl_iff, Set.mem_setOf_eq, ZMod.val_natCast,
        Nat.mod_eq_of_lt hk, not_and, not_le]
      omega

theorem Vspace_inj_on_Omega (R : ℕ) (X0 : Finset (ZMod Q))
    (hmiss : R ≤ Q - X0.card) (f : ZMod Q → ℂ) (hf : f ∈ Vspace Q X0)
    (h0 : ∀ s ∈ Omega Q R, f s = 0) : f = 0 := by
  classical
  obtain ⟨x, rfl⟩ := hf
  rcases X0.eq_empty_or_nonempty with hX | hX
  · subst hX; funext s; simp [fourierOn_apply]
  have hRQ : R < Q := by
    have := hX.card_pos; have := card_le_univ X0; rw [ZMod.card] at this; omega
  set f := fourierOn Q X0 x
  -- coefficients vanish off the digit set
  have hc : ∀ v ∉ X0, ∑ n ∈ range R, f ((1 + n : ℕ) : ZMod Q) * zeta Q ^ (n * (-v).val) = 0 := by
    intro v hv
    have h := fourier_coeff Q X0 x v
    simp only [ext, hv, dite_false, mul_zero] at h
    rw [sum_eq_sum_run Q R hRQ _ (fun s hs => by rw [show fourierOn Q X0 x s = 0 from h0 s hs, zero_mul])] at h
    have : ∑ n ∈ range R, f ((1 + n : ℕ) : ZMod Q) * zeta Q ^ (((1 + n : ℕ) : ZMod Q).val * (-v).val)
        = zeta Q ^ (-v).val * ∑ n ∈ range R, f ((1 + n : ℕ) : ZMod Q) * zeta Q ^ (n * (-v).val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [zeta_pow_cast_val_mul, add_mul, one_mul, pow_add]; ring
    rw [this] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (zeta_ne_zero Q))
  have hW : R ≤ ((univ \ X0).image (fun v : ZMod Q => -v)).card := by
    rw [card_image_of_injective _ neg_injective, card_sdiff, Finset.inter_univ, Finset.card_univ,
      ZMod.card]
    exact hmiss
  have hzero := vandermonde_consec Q R (fun n => f ((1 + n : ℕ) : ZMod Q)) _ hW (by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    exact hc v (mem_sdiff.1 hv).2)
  funext s
  by_cases hs : s ∈ Omega Q R
  · exact h0 s hs
  · simp only [Omega, Srun, Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hs
    have := hzero (s.val - 1) (by omega)
    rwa [show 1 + (s.val - 1) = s.val by omega, ZMod.natCast_zmod_val] at this

omit [NeZero Q] in
theorem Vspace_eq_span (X0 : Finset (ZMod Q)) :
    Vspace Q X0 = Submodule.span ℂ (chi Q '' (X0 : Set (ZMod Q))) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have : fourierOn Q X0 x = ∑ u : X0, x u • chi Q u.1 := by
      funext s; simp [fourierOn_apply, chi, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u.1, u.2, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨Pi.single ⟨u, hu⟩ 1, ?_⟩
    funext s
    rw [fourierOn_apply, Finset.sum_eq_single ⟨u, hu⟩]
    · simp [chi]
    · intro b _ hb; simp [hb]
    · simp

theorem chi_mul (u v : ZMod Q) : chi Q u * chi Q v = chi Q (u + v) := by
  funext s; simp [chi, zeta_pow_val_mul_add]

theorem Vspace_mul_mem (X0 Y0 : Finset (ZMod Q)) (f g : ZMod Q → ℂ)
    (hf : f ∈ Vspace Q X0) (hg : g ∈ Vspace Q Y0) : f * g ∈ Vspace Q (X0 + Y0) := by
  rw [Vspace_eq_span] at hf hg ⊢
  have := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨u + v, by rw [Finset.coe_add]; exact Set.add_mem_add hu hv, (chi_mul Q u v).symm⟩

omit [NeZero Q] in
theorem chi_mem_Vspace (X0 : Finset (ZMod Q)) (u : ZMod Q) (hu : u ∈ X0) :
    chi Q u ∈ Vspace Q X0 := by
  rw [Vspace_eq_span]; exact Submodule.subset_span ⟨u, hu, rfl⟩

theorem exists_Wspace_ne_zero (R : ℕ) (X0 D : Finset (ZMod Q)) (hne : X0.Nonempty)
    (hD : ∀ u ∈ D, u ∈ X0 ∧ u + 1 ∈ X0) (hR : R ≤ D.card) (hRQ : R < Q)
    (n : ZMod Q) (hn : n ∈ Omega Q R) : ∃ w ∈ Wspace Q X0 R, w n ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  set E := Vspace Q X0
  let ev : ZMod Q → (E →ₗ[ℂ] ℂ) := fun s => (LinearMap.proj s).comp E.subtype
  have hker : ⨅ k : Fin R, LinearMap.ker (ev ((1 + k.1 : ℕ) : ZMod Q)) ≤ LinearMap.ker (ev n) := by
    intro y hy
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy
    apply hcon y.1 ⟨y.2, ?_⟩
    intro s hs
    obtain ⟨h1, h2⟩ := hs
    have := hy ⟨s.val - 1, by omega⟩
    simpa [ev, show 1 + (s.val - 1) = s.val by omega, ZMod.natCast_zmod_val] using this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hker)
  -- evaluate the relation on characters
  have hrel : ∀ u ∈ X0, zeta Q ^ (n.val * u.val) =
      ∑ k : Fin R, c k * zeta Q ^ ((1 + k.1) * u.val) := by
    intro u hu
    have := congrArg (fun φ : E →ₗ[ℂ] ℂ => φ ⟨chi Q u, chi_mem_Vspace Q X0 u hu⟩) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
    have e : ∀ s, ev s ⟨chi Q u, chi_mem_Vspace Q X0 u hu⟩ = zeta Q ^ (s.val * u.val) :=
      fun s => rfl
    simp only [e, zeta_pow_cast_val_mul] at this
    exact this.symm
  -- the shifted difference vanishes on `D`
  have hshift : ∀ u ∈ D, ∑ k ∈ range R, (if h : k < R then c ⟨k, h⟩ else 0) *
      (zeta Q ^ (1 + k) - zeta Q ^ n.val) * zeta Q ^ (k * u.val) = 0 := by
    intro u hu
    obtain ⟨hu0, hu1⟩ := hD u hu
    have e1 := hrel u hu0
    have e2 := hrel (u + 1) hu1
    have hsplit : ∀ j : ℕ, zeta Q ^ (j * (u + 1).val) = zeta Q ^ (j * u.val) * zeta Q ^ j := by
      intro j
      rw [← pow_add]; apply zeta_pow_eq_of_cast; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [hsplit] at e2
    simp_rw [hsplit] at e2
    have key : ∑ k : Fin R, c k * (zeta Q ^ (1 + k.1) - zeta Q ^ n.val) *
        zeta Q ^ ((1 + k.1) * u.val) = 0 := by
      simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      calc ∑ k : Fin R, c k * zeta Q ^ (1 + k.1) * zeta Q ^ ((1 + k.1) * u.val)
          = zeta Q ^ (n.val * u.val) * zeta Q ^ n.val := by
            rw [e2]; refine Finset.sum_congr rfl fun k _ => ?_; ring
        _ = _ := by
            rw [e1, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [← Fin.sum_univ_eq_sum_range]
    have hu' : zeta Q ^ u.val ≠ 0 := pow_ne_zero _ (zeta_ne_zero Q)
    apply (mul_eq_zero.1 (?_ : zeta Q ^ u.val * _ = 0)).resolve_left hu'
    rw [Finset.mul_sum, ← key]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [k.2, dite_true]
    rw [add_mul, one_mul, pow_add]; ring
  have hzero := vandermonde_consec Q R _ D hR hshift
  -- so all `c` vanish
  have hc0 : ∀ k : Fin R, c k = 0 := by
    intro k
    have := hzero k.1 k.2
    simp only [k.2, dite_true, Fin.eta] at this
    refine (mul_eq_zero.1 this).resolve_right ?_
    intro heq
    rw [sub_eq_zero] at heq
    have := (zeta_prim Q).pow_inj (by omega) (ZMod.val_lt n) heq
    simp only [Omega, Srun, Set.mem_compl_iff, Set.mem_setOf_eq, not_and, not_le] at hn
    have := hn (by omega)
    omega
  obtain ⟨u, hu⟩ := hne
  have := hrel u hu
  simp [hc0] at this
  exact zeta_ne_zero Q this.1

end Circle.OGrid
