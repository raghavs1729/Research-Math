import P.S3.Orbit15Polar
import P.S3.OrdOneProof
import P.S45.FieldDegree

/-!
# S3/Chart5SepP2 — the separation argument's (P2) `SepOn ED Δ 𝒴` from the polar pair (`lem:w2-polar`)

the separation argument (P/S45/SepFacConj.lean) needs (P2), w2-a7.tex l.783–785: "two members of `Δ`
[agreeing] on all positive fields, impossible by Lemma `lem:w2-polar`". `fieldK` and `SepOn` are copied here
verbatim as `fieldKC`, `SepOnC` (same bodies; `Pwx = MvPolynomial (ZX m₁ m₂ m₃) ℂ`).

**`sepOn_of_polarAt`**: let `𝒰 ⊆ H` satisfy the polar pair `PolarAt T Rsp 𝒰` (B3.14, corrected form; proved in
`Polar7Final` from `ScalarTest` at the gap planes), with `active 𝒰 = Δ`, `Δ` one Galois orbit and all `d_s ≥ 1`.
Then `SepOn ED Δ 𝒴` for `𝒴` = the polynomial fields of `𝒰` (`{Y | fieldK Y ∈ 𝒰}`, the positive fields).

Proof (the paper's "on one sheet a pole, on the other none"):
1. `PolarAt` gives a regular section `Y'` of `𝒰` with sums `≡ r g`, `g ≠ 0`, and (iii). By `polar_index` one index
   `i₀` has `λ_{i₀}(Y') ≡ g/s` (a pole), and every other `λ_t(Y')` is integral. `i₀ ∈ active 𝒰 = Δ`.
2. Take `s ≠ t` in `Δ` agreeing on `𝒴`, and `σ` with `σ λ_s = λ_{i₀}` (orbit). `σ λ_t = λ_{t'}` for some `t'`
   (`exists_conj`, `d_t ≥ 1`), and `t' ≠ i₀` (`Conj.inj`). On `𝒴` (fields over `ℂ(z,x)`):
   `λ_{t'} = σ λ_t = σ λ_s = λ_{i₀}`.
3. Agreement on `𝒴` passes to the `ℂ(s,v,t)`-span of the substituted fields (`lamΩ_eq_of_agree`), so
   `λ_{t'}(Y') = λ_{i₀}(Y')`: integral and a pole at once.
-/

open MvPolynomial Circle S3 S3.PV S3.O15

noncomputable section

namespace S3.P2

variable {m₁ m₂ m₃ : ℕ}

/-- verbatim copy of `Sep.fieldK` -/
def fieldKC (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃ :=
  fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)

/-- verbatim copy of `Sep.SepOn` (P2) -/
def SepOnC {T : Trio m₁ m₂ m₃} (ED : EigenData T) (Δ : Finset (Fin ED.n))
    (𝒴 : Set (Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)) : Prop :=
  ∀ s ∈ Δ, ∀ t ∈ Δ, (∀ Y ∈ 𝒴, ED.lam s (toBar (fieldKC Y)) = ED.lam t (toBar (fieldKC Y))) → s = t

/-- agreement on the polynomial fields of `𝒰` passes to the regular-section span -/
theorem lamΩ_eq_of_agree {T : Trio m₁ m₂ m₃} (ED : EigenData T)
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} {s t : Fin ED.n}
    (hst : ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, fieldKC Y ∈ 𝒰 →
      ED.lam s (toBar (fieldKC Y)) = ED.lam t (toBar (fieldKC Y)))
    (Y'' : Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃) (hY : Y'' ∈ Submodule.span (Kst m₁ m₂ m₃) (polarFields 𝒰)) :
    lamΩ ED s (fun a => φ (Y'' a)) = lamΩ ED t (fun a => φ (Y'' a)) := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hYU, rfl⟩ := hx
    have e : (fun a => φ (subVecE Y a)) = fun a => κ (toBar (fieldKC Y) a) := by
      funext a; rw [subVecE, φ_subVecE, toBar, κ_alg']; rfl
    rw [e, lamΩ_bar, lamΩ_bar, hst Y hYU]
  | zero => simp [lamΩ]
  | add x y _ _ hx hy =>
    have e : (fun a => φ ((x + y) a)) = fun a => 1 * φ (x a) + 1 * φ (y a) := by
      funext a; simp
    rw [e, lamΩ_lin, lamΩ_lin, hx, hy]
  | smul c x _ hx =>
    have e : (fun a => φ ((c • x) a)) = fun a => φ c * φ (x a) + 0 * φ (x a) := by
      funext a; simp
    rw [e, lamΩ_lin, lamΩ_lin, hx]

/-- **(P2) from the polar pair**: distinct members of the orbit `Δ = active 𝒰` differ on a positive field -/
theorem sepOn_of_polarAt {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {ED : EigenData T}
    {Δ : Finset (Fin ED.n)} {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)}
    (hd : ∀ s, 1 ≤ ED.d s) (hU : 𝒰 ≤ Hgen T) (hact : ED.active 𝒰 = ↑Δ) (horb : ED.IsOrbit ↑Δ)
    (hpol : PolarAt T Rsp 𝒰) : SepOnC ED Δ {Y | fieldKC Y ∈ 𝒰} := by
  classical
  obtain ⟨-, Y', hY', g, hg0, -, h3⟩ := polarAt_unpack hpol
  obtain ⟨i₀, -, hpole, hoth⟩ := polar_index ED hd 𝒰 hU Y' hY'.1 hg0 h3
  have hbig : 1 < val (lamΩ ED i₀ (fun a => φ (Y' a))) := not_integral_of_polar hg0 hpole
  -- `i₀ ∈ Δ`
  have hi₀ : i₀ ∈ Δ := by
    have : i₀ ∈ ED.active 𝒰 := by
      by_contra hna
      have hz : ∀ U ∈ 𝒰, ED.lam i₀ (toBar U) = 0 := fun U hUm => by
        by_contra hne; exact hna ⟨U, hUm, hne⟩
      rw [(span_facts ED 𝒰 hU Y' hY'.1).2 i₀ hz, map_zero] at hbig
      exact absurd hbig (not_lt.2 zero_le_one)
    rw [hact] at this; exact this
  intro s hs t ht hst
  by_contra hne
  obtain ⟨σ, hσ⟩ := Circle.S45.conj_of_orbit horb hs hi₀
  obtain ⟨z, hz, hz0⟩ := Circle.S45.exists_joint_vec ED t (by have := hd t; omega)
  obtain ⟨t', ht'⟩ := Circle.S45.exists_conj σ t hz hz0
  have hti : t' ≠ i₀ := fun h => hne (Circle.S45.Conj.inj hσ (h ▸ ht'))
  have hagree : ∀ Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ, fieldKC Y ∈ 𝒰 →
      ED.lam i₀ (toBar (fieldKC Y)) = ED.lam t' (toBar (fieldKC Y)) := fun Y hY => by
    rw [← Circle.S45.conj_apply_toBar hσ (hU hY), ← Circle.S45.conj_apply_toBar ht' (hU hY), hst Y hY]
  have heq := lamΩ_eq_of_agree ED hagree Y' hY'.1
  have hle := hoth t' hti
  rw [← heq] at hle
  exact absurd hbig (not_lt.2 hle)

end S3.P2

#print axioms S3.P2.sepOn_of_polarAt
