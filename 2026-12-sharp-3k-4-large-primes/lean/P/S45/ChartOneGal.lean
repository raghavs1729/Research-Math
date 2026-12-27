import P.S45.ChartOneBranchDefs

/-!
# S45/ChartOneGal — Galois-stable enlargements of a finite family, twisting and restricting branch homomorphisms

* `galClos f`: all roots in `K̄` of the minimal polynomials over `K = ℂ(z, x)` of the members of `f`; it contains
  `f` (`mem_galClos`), is stable under `K̄ ≃ₐ[K] K̄` (`gal_mem_galClos`), hence so is its subalgebra
  (`gal_mem_specAlg`).
* `twistHom ψ σ`: `ψ ∘ σ` on a Galois-stable subalgebra; same point (`twistHom_gco`).
* `restrictHom`: restriction along `specAlg f ≤ specAlg f'` when every member of `f` lies in `specAlg f'`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃

theorem aeval_mem_sub {σ A : Type*} [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A) {g : σ → A}
    (hg : ∀ i, g i ∈ S) (P : MvPolynomial σ ℂ) : MvPolynomial.aeval g P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact S.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact S.mul_mem hp (hg i)

/-- the list of the members of a family -/
def famList {k : ℕ} (f : Fin k → 𝕂) : List 𝕂 := List.ofFn f

/-- the family of a list -/
def listFam (L : List 𝕂) : Fin L.length → 𝕂 := fun i => L.get i

theorem mem_specAlg_listFam {L : List 𝕂} {x : 𝕂} (hx : x ∈ L) : x ∈ specAlg (listFam L) := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact f_mem _ i

/-- all conjugates of the members of `f` -/
def galClos {k : ℕ} (f : Fin k → 𝕂) : List 𝕂 :=
  (List.ofFn fun i => (((minpoly Kz (f i)).aroots 𝕂).toList)).flatten

theorem isIntegral_kbar (x : 𝕂) : IsIntegral Kz x := Algebra.IsIntegral.isIntegral x

theorem mem_galClos_iff {k : ℕ} (f : Fin k → 𝕂) (x : 𝕂) :
    x ∈ galClos f ↔ ∃ i, x ∈ (minpoly Kz (f i)).aroots 𝕂 := by
  simp only [galClos, List.mem_flatten, List.mem_ofFn', Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, Multiset.mem_toList.1 h⟩
  · rintro ⟨i, h⟩; exact ⟨_, ⟨i, rfl⟩, Multiset.mem_toList.2 h⟩

theorem mem_galClos {k : ℕ} (f : Fin k → 𝕂) (i : Fin k) : f i ∈ galClos f := by
  rw [mem_galClos_iff]
  refine ⟨i, ?_⟩
  rw [Polynomial.mem_aroots]
  exact ⟨minpoly.ne_zero (isIntegral_kbar _), minpoly.aeval _ _⟩

theorem gal_mem_galClos {k : ℕ} (f : Fin k → 𝕂) (σ : 𝕂 ≃ₐ[Kz] 𝕂) {x : 𝕂} (hx : x ∈ galClos f) :
    σ x ∈ galClos f := by
  rw [mem_galClos_iff] at hx ⊢
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  rw [Polynomial.mem_aroots] at hi ⊢
  refine ⟨hi.1, ?_⟩
  rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, hi.2]
  simp

/-- `σ` fixes the coordinates -/
theorem gal_gco (σ : 𝕂 ≃ₐ[Kz] 𝕂) (o : ZX m₁ m₂ m₃) : σ (gco o) = gco o := σ.commutes _

/-- `σ` as a `ℂ`-algebra map -/
def galC (σ : 𝕂 ≃ₐ[Kz] 𝕂) : 𝕂 →ₐ[ℂ] 𝕂 := (σ.toAlgHom).restrictScalars ℂ

theorem galC_apply (σ : 𝕂 ≃ₐ[Kz] 𝕂) (x : 𝕂) : galC σ x = σ x := rfl

theorem gal_mem_specAlg {k : ℕ} (f : Fin k → 𝕂) (σ : 𝕂 ≃ₐ[Kz] 𝕂) {r : 𝕂}
    (hr : r ∈ specAlg (listFam (galClos f))) : σ r ∈ specAlg (listFam (galClos f)) := by
  obtain ⟨P, rfl⟩ := hr
  show galC σ (evK _ P) ∈ _
  rw [evK, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine aeval_mem_sub _ ?_ P
  · intro o
    rcases o with o | i
    · simp only [Sum.elim_inl, galC_apply, gal_gco]; exact gco_mem _ o
    · simp only [Sum.elim_inr, galC_apply]
      exact mem_specAlg_listFam (gal_mem_galClos f σ (List.get_mem _ _))

/-- `σ` on the Galois-stable subalgebra -/
def galRes {k : ℕ} (f : Fin k → 𝕂) (σ : 𝕂 ≃ₐ[Kz] 𝕂) :
    specAlg (listFam (galClos f)) →ₐ[ℂ] specAlg (listFam (galClos f)) :=
  ((galC σ).comp (specAlg (listFam (galClos f))).val).codRestrict _ fun r => gal_mem_specAlg f σ r.2

/-- the twisted homomorphism `ψ ∘ σ` -/
def twistHom {k : ℕ} {f : Fin k → 𝕂} (ψ : specAlg (listFam (galClos f)) →ₐ[ℂ] ℂ) (σ : 𝕂 ≃ₐ[Kz] 𝕂) :
    specAlg (listFam (galClos f)) →ₐ[ℂ] ℂ := ψ.comp (galRes f σ)

theorem twistHom_apply {k : ℕ} {f : Fin k → 𝕂} (ψ : specAlg (listFam (galClos f)) →ₐ[ℂ] ℂ)
    (σ : 𝕂 ≃ₐ[Kz] 𝕂) (r : 𝕂) (hr : r ∈ specAlg (listFam (galClos f))) :
    twistHom ψ σ ⟨r, hr⟩ = ψ ⟨σ r, gal_mem_specAlg f σ hr⟩ := rfl

theorem twistHom_gco {k : ℕ} {f : Fin k → 𝕂} (ψ : specAlg (listFam (galClos f)) →ₐ[ℂ] ℂ)
    (σ : 𝕂 ≃ₐ[Kz] 𝕂) (o : ZX m₁ m₂ m₃) :
    twistHom ψ σ ⟨gco o, gco_mem _ o⟩ = ψ ⟨gco o, gco_mem _ o⟩ := by
  rw [twistHom_apply]; congr 1; exact Subtype.ext (gal_gco σ o)

/-- `specAlg f ≤ specAlg f'` when the members of `f` lie in `specAlg f'` -/
theorem specAlg_le {k k' : ℕ} {f : Fin k → 𝕂} {f' : Fin k' → 𝕂} (h : ∀ i, f i ∈ specAlg f') :
    specAlg f ≤ specAlg f' := by
  rintro _ ⟨P, rfl⟩
  refine aeval_mem_sub _ ?_ P
  intro o
  rcases o with o | i
  · exact gco_mem _ o
  · exact h i

/-- restriction of a homomorphism -/
def restrictHom {k k' : ℕ} {f : Fin k → 𝕂} {f' : Fin k' → 𝕂} (h : ∀ i, f i ∈ specAlg f')
    (ψ : specAlg f' →ₐ[ℂ] ℂ) : specAlg f →ₐ[ℂ] ℂ := ψ.comp (Subalgebra.inclusion (specAlg_le h))

theorem restrictHom_apply {k k' : ℕ} {f : Fin k → 𝕂} {f' : Fin k' → 𝕂} (h : ∀ i, f i ∈ specAlg f')
    (ψ : specAlg f' →ₐ[ℂ] ℂ) (r : 𝕂) (hr : r ∈ specAlg f) :
    restrictHom h ψ ⟨r, hr⟩ = ψ ⟨r, specAlg_le h hr⟩ := rfl

end S45

end Circle
