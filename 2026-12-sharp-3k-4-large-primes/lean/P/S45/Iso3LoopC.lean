import P.S45.Chart4Loop
import P.S3.Graph16Stmt

/-!
# S45/Iso3LoopC — values of the eigenform coefficients as specializations; continuation along paths

`S3.G16.BranchVal ED p Lam` (values at `p` satisfying all relations of `K̄`) is the same as a `ℂ`-algebra map
`specAlg (lamFam ED) → ℂ` at `p`, for the family `lamFam ED` of the coefficients `λ_s(e_a)`
(`Iso3.branchVal_of_hom`, `Iso3.hom_of_branchVal`). With `PathBranch` (library statement, `Chart4Loop`), a system
of values continues along every path avoiding a proper closed set (`Iso3.branch_continue`; used in `w2-a7.tex`
l.233–236).
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Iso3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} (ED : EigenData T)

/-- an enumeration of the pairs `(s, a)` -/
def lamIdx : Fin (Fintype.card (Fin ED.n × Idx m₁ m₂ m₃)) ≃ Fin ED.n × Idx m₁ m₂ m₃ :=
  (Fintype.equivFin _).symm

/-- the family of the coefficients `λ_s(e_a)` of the eigenforms -/
def lamFam : Fin (Fintype.card (Fin ED.n × Idx m₁ m₂ m₃)) → Kbar m₁ m₂ m₃ :=
  fun i => S3.G16.eigVals ED (Sum.inr (lamIdx ED i))

theorem elim_eq : (Sum.elim gco (lamFam ED) : ZX m₁ m₂ m₃ ⊕ Fin _ → Kbar m₁ m₂ m₃) =
    S3.G16.eigVals ED ∘ Sum.map id (lamIdx ED) := by
  funext x
  rcases x with o | i <;> rfl

/-- the values given by a specialization -/
def homLam (φ : specAlg (lamFam ED) →ₐ[ℂ] ℂ) : Fin ED.n → Idx m₁ m₂ m₃ → ℂ :=
  fun s a => φ ⟨lamFam ED ((lamIdx ED).symm (s, a)), f_mem _ _⟩

/-- a specialization at `p` gives a system of values at `p` -/
theorem branchVal_of_hom (φ : specAlg (lamFam ED) →ₐ[ℂ] ℂ) (p : ZX m₁ m₂ m₃ → ℂ)
    (hp : ∀ o, φ ⟨gco o, gco_mem _ o⟩ = p o) : S3.G16.BranchVal ED p (homLam ED φ) := by
  intro P hP
  let g : ZX m₁ m₂ m₃ ⊕ (Fin ED.n × Idx m₁ m₂ m₃) → specAlg (lamFam ED) :=
    Sum.elim (fun o => ⟨gco o, gco_mem _ o⟩) (fun sa => ⟨lamFam ED ((lamIdx ED).symm sa), f_mem _ _⟩)
  have h1 : ((specAlg (lamFam ED)).val.comp (MvPolynomial.aeval g)) P =
      MvPolynomial.aeval (fun x => (specAlg (lamFam ED)).val (g x)) P := by
    rw [MvPolynomial.comp_aeval]
  have h2 : (fun x => (specAlg (lamFam ED)).val (g x)) = S3.G16.eigVals ED := by
    funext x
    rcases x with o | sa
    · rfl
    · show lamFam ED ((lamIdx ED).symm sa) = _
      rw [lamFam, Equiv.apply_symm_apply]
  rw [h2, hP] at h1
  have h3 : MvPolynomial.aeval g P = 0 := Subtype.ext h1
  have h4 : (φ.comp (MvPolynomial.aeval g)) P = MvPolynomial.aeval (fun x => φ (g x)) P := by
    rw [MvPolynomial.comp_aeval]
  have h5 : (fun x => φ (g x)) = Sum.elim p (fun sa => homLam ED φ sa.1 sa.2) := by
    funext x
    rcases x with o | sa
    · exact hp o
    · rfl
  rw [h5, AlgHom.comp_apply, h3, map_zero] at h4
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact h4.symm

/-- a system of values at `p` is given by a specialization at `p` -/
theorem hom_of_branchVal {p : ZX m₁ m₂ m₃ → ℂ} {Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ}
    (h : S3.G16.BranchVal ED p Lam) :
    ∃ φ : specAlg (lamFam ED) →ₐ[ℂ] ℂ, (∀ o, φ ⟨gco o, gco_mem _ o⟩ = p o) ∧ homLam ED φ = Lam := by
  let ev : MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin (Fintype.card (Fin ED.n × Idx m₁ m₂ m₃))) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (Sum.elim p fun i => Lam (lamIdx ED i).1 (lamIdx ED i).2)
  have hker : ∀ P ∈ RingHom.ker ((evK (lamFam ED) :
      MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin _) ℂ →ₐ[ℂ] Kbar m₁ m₂ m₃) :
      MvPolynomial (ZX m₁ m₂ m₃ ⊕ Fin _) ℂ →+* Kbar m₁ m₂ m₃), ev P = 0 := by
    intro P hP
    have hP' : evK (lamFam ED) P = 0 := RingHom.mem_ker.1 hP
    have h1 : MvPolynomial.aeval (S3.G16.eigVals ED) (MvPolynomial.rename (Sum.map id (lamIdx ED)) P) = 0 := by
      rw [MvPolynomial.aeval_rename, ← elim_eq]; exact hP'
    have h2 := h _ h1
    rw [MvPolynomial.eval_rename] at h2
    have e : (Sum.elim p fun sa : Fin ED.n × Idx m₁ m₂ m₃ => Lam sa.1 sa.2) ∘ Sum.map id (lamIdx ED) =
        Sum.elim p fun i => Lam (lamIdx ED i).1 (lamIdx ED i).2 := by
      funext x
      rcases x with o | i <;> rfl
    rw [e] at h2
    exact h2
  let φ : specAlg (lamFam ED) →ₐ[ℂ] ℂ :=
    (Ideal.Quotient.liftₐ _ ev hker).comp (Ideal.quotientKerEquivRange (evK (lamFam ED))).symm.toAlgHom
  have hφ : ∀ P, φ ⟨evK (lamFam ED) P, evK_mem _ P⟩ = ev P := by
    intro P
    have h' : (Ideal.quotientKerEquivRange (evK (lamFam ED))).symm ⟨evK (lamFam ED) P, evK_mem _ P⟩ =
        Ideal.Quotient.mk _ P := by
      rw [AlgEquiv.symm_apply_eq]; exact Subtype.ext rfl
    show (Ideal.Quotient.liftₐ _ ev hker) ((Ideal.quotientKerEquivRange (evK (lamFam ED))).symm
      ⟨evK (lamFam ED) P, evK_mem _ P⟩) = _
    rw [h']
    rfl
  refine ⟨φ, fun o => ?_, ?_⟩
  · have e : (⟨gco o, gco_mem _ o⟩ : specAlg (lamFam ED)) =
        ⟨evK (lamFam ED) (X (Sum.inl o)), evK_mem _ _⟩ := Subtype.ext (by simp)
    rw [e, hφ]; simp [ev]
  · funext s a
    have e : (⟨lamFam ED ((lamIdx ED).symm (s, a)), f_mem _ _⟩ : specAlg (lamFam ED)) =
        ⟨evK (lamFam ED) (X (Sum.inr ((lamIdx ED).symm (s, a)))), evK_mem _ _⟩ := Subtype.ext (by simp)
    show φ ⟨lamFam ED ((lamIdx ED).symm (s, a)), f_mem _ _⟩ = Lam s a
    rw [e, hφ]; simp [ev]

/-- **continuation of the values of the eigenforms along paths** (from `PathBranch`): off a proper closed set,
a system of values at `γ 0` continues to systems of values at `γ τ`, continuous in `τ ∈ [0, 1]` -/
theorem branch_continue (hPB : PathBranch m₁ m₂ m₃) :
    ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
      ∀ γ : ℝ → (ZX m₁ m₂ m₃ → ℂ), Continuous γ →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval (γ τ) c ≠ 0) →
        ∀ Lam, S3.G16.BranchVal ED (γ 0) Lam →
          ∃ L : ℝ → Fin ED.n → Idx m₁ m₂ m₃ → ℂ, L 0 = Lam ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) 1, S3.G16.BranchVal ED (γ τ) (L τ)) ∧
            ∀ s a, ContinuousOn (fun τ => L τ s a) (Set.Icc 0 1) := by
  obtain ⟨c, hc0, hc⟩ := hPB _ (lamFam ED)
  refine ⟨c, hc0, fun γ hγ hoff Lam hLam => ?_⟩
  obtain ⟨φ₀, hφ₀, hL₀⟩ := hom_of_branchVal ED hLam
  obtain ⟨φ, h0, hpt, hcont⟩ := hc γ hγ hoff φ₀ hφ₀
  refine ⟨fun τ => homLam ED (φ τ), by show homLam ED (φ 0) = Lam; rw [h0, hL₀], fun τ hτ => branchVal_of_hom ED (φ τ) (γ τ) (hpt τ hτ),
    fun s a => hcont _⟩

end Iso3

end S45

end Circle
