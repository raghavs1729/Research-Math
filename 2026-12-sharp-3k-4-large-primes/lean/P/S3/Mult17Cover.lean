import P.S3.Mult17Point

/-!
# S3/Mult17Cover — multiplicity one of `F_l` in the numerator of `S_*` from a pointwise order-one statement,
# and the exact statements of the chart clauses of `GraphPointwise` (ii)

1. `num_split` (w2-a7.tex `prop:w2-sep`(a), "`F_i` occurs in the numerator of `S_*` with multiplicity one"): if the
   `F_l` are irreducible, pairwise non-associate, divide `Num`, and for each `l` some point `p` of `{F_l = 0}` has
   `∇Num(p) ≠ 0` (the pointwise statement `NumOrderOne`, for the local chart: near a generic chart point `S_* = ρ ∏ b_i` with
   `ρ` a unit and `b_i` of order one on `{F_i = 0}`, l.774–777), then `Num = (∏_l F_l) · Num₁` with `F_l ∤ Num₁`
   (`SepExtraIn.low`, clause 1). The algebraic transfer needed is only the easy direction: `F² ∣ Num` forces
   `∇Num = 0` on `{F = 0}`.
2. `PtSplit`, `PtVanish`, `PtTransversal`: the exact statements of `GraphPointwise` (ii)(a), (b), (c) at points
   `p = (z, x)` of an open set (owners: the local chart for (a), (c); (b) from the Gauss-linear-fibre step of
   `tangencyB39_proof`). The glue (ii)(d) is NOT proved here.
-/

open MvPolynomial Circle

noncomputable section

namespace S3.M17

variable {ι : Type*} [Fintype ι]

/-- **pointwise order one** of `Num` on `{F = 0}`: some zero of `F` where `Num` has nonzero gradient -/
def NumOrderOne (Num F : MvPolynomial ι ℂ) : Prop :=
  ∃ p : ι → ℂ, eval p F = 0 ∧ ∃ a, eval p (pderiv a Num) ≠ 0

theorem not_sq_dvd_of_orderOne {Num F : MvPolynomial ι ℂ} (h : NumOrderOne Num F) : ¬ F ^ 2 ∣ Num := by
  rintro ⟨G, rfl⟩
  obtain ⟨p, hF, a, ha⟩ := h
  apply ha
  simp [Derivation.leibniz, Derivation.leibniz_pow, hF]

/-- **multiplicity one of the `F_l` in `Num`** (`SepExtraIn.low`, clause 1) -/
theorem num_split (Num : MvPolynomial ι ℂ) (F : Fin 3 → MvPolynomial ι ℂ) (hirr : ∀ l, Irreducible (F l))
    (hna : ∀ l l', l ≠ l' → ¬ Associated (F l) (F l')) (hdvd : ∀ l, F l ∣ Num)
    (hord : ∀ l, NumOrderOne Num (F l)) :
    ∃ Num₁, Num = (∏ l, F l) * Num₁ ∧ ∀ l, ¬ F l ∣ Num₁ := by
  classical
  have hp : ∀ l, Prime (F l) := fun l => (hirr l).prime
  have hnd : ∀ l l', l ≠ l' → ¬ F l ∣ F l' := fun l l' h hd =>
    hna l l' h ((hirr l).associated_of_dvd (hirr l') hd)
  obtain ⟨A, hA⟩ := hdvd 0
  obtain ⟨B, hB⟩ : F 1 ∣ A := by
    have : F 1 ∣ F 0 * A := hA ▸ hdvd 1
    exact ((hp 1).dvd_or_dvd this).resolve_left (hnd 1 0 (by decide))
  obtain ⟨C, hC⟩ : F 2 ∣ B := by
    have : F 2 ∣ F 0 * (F 1 * B) := by rw [← hB, ← hA]; exact hdvd 2
    rcases (hp 2).dvd_or_dvd this with h | h
    · exact absurd h (hnd 2 0 (by decide))
    rcases (hp 2).dvd_or_dvd h with h | h
    · exact absurd h (hnd 2 1 (by decide))
    · exact h
  have hNum : Num = (∏ l, F l) * C := by
    rw [hA, hB, hC, Fin.prod_univ_three]; ring
  refine ⟨C, hNum, fun l hl => not_sq_dvd_of_orderOne (hord l) ?_⟩
  obtain ⟨D, hD⟩ := hl
  refine ⟨D * ∏ l' ∈ Finset.univ.erase l, F l', ?_⟩
  rw [hNum, hD, ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ l)]
  ring

/-! ## the chart clauses of `GraphPointwise` (ii), at points `p = (z, x)` -/

variable {m₁ m₂ m₃ : ℕ}

/-- **(ii)(a)** (owner the local chart; w2-a6 l.990–1000, Lemma w2-central(a)): on `U`, `x = y(p) + w(p)` with `y(p) ∈ H₀(p)`,
`w(p) ∉ H₀(p)`, and the kernel of `ι_x τ_z` is `H₀(p) ⊕ ℂ w(p)` -/
def PtSplit (T : Trio m₁ m₂ m₃) (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))
    (y w : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ p ∈ U, p.2 = y p + w p ∧ y p ∈ H₀ p ∧ w p ∉ H₀ p ∧
    H₀ p ⊔ Submodule.span ℂ {w p} = LinearMap.ker (Matrix.mulVecLin (contract (T.tauZ p.1) p.2))

/-- **(ii)(b)** (from the Gauss-linear-fibre step of `tangencyB39_proof`; w2-a6 l.1019–1021): `f_l(z, ·)` vanishes on
`H₀(p)` -/
def PtVanish (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (H₀ : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) : Prop :=
  ∀ p ∈ U, ∀ q ∈ H₀ p, evalZX (p.1, q) f = 0

/-- **(ii)(c)** (owner the local chart; w2-a6 l.1017–1019, `df_i ∝ ν_i` at the graph point, `ν_i(w) = b_i ≠ 0`):
`d_x f_l(z, y(p)) · w(p) ≠ 0` -/
def PtTransversal (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (U : Set (ℂ × (Idx m₁ m₂ m₃ → ℂ)))
    (y w : ℂ × (Idx m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ p ∈ U, ∑ a, evalZX (p.1, y p) (pderiv (some a) f) * w p a ≠ 0

end S3.M17
