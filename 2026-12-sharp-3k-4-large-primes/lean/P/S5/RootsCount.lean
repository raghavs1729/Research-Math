import P.S5.GenIrred
import P.S5.IrredMain

/-!
# S5/RootsCount — outline statement **B5.4** `roots_count`, proved

`f(T^Q, x)` irreducible (S5/IrredMain) and, for generic coefficients, the nonzero roots of
`P = f(T^Q, X(T))` are simple and `U − L` in number (S5/GenSimple); with windows within `c₀` of
`[Q b_a, Q e_a]`, `|U − Q·sup (j + β·e)| ≤ |c₀|·deg f` and `|L − Q·inf (j + β·b)| ≤ |c₀|·deg f`, so
`|#roots − Q·w(f)| ≤ 2|c₀| deg f` (focalroots.md l.12–14).
-/

open Polynomial Finset

noncomputable section

namespace Circle.S5

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `Σ_a β_a ≤ deg f` for a term `z^j x^β` of `f` -/
theorem sum_x_le_totalDegree (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (c : ZX m₁ m₂ m₃ →₀ ℕ)
    (hc : c ∈ f.support) : ∑ a : Idx m₁ m₂ m₃, c (some a) ≤ f.totalDegree := by
  have h := MvPolynomial.le_totalDegree hc
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  omega

/-- one term: integer windows against real endpoints -/
theorem wt_close (Q : ℕ) (p : Idx m₁ m₂ m₃ → ℤ) (r : Idx m₁ m₂ m₃ → ℝ) (c₀ : ℝ)
    (c : ZX m₁ m₂ m₃ →₀ ℕ)
    (h : ∀ a, c (some a) ≠ 0 → 0 ≤ p a ∧ |(p a : ℝ) - Q * r a| ≤ c₀) :
    |(wt Q (fun a => (p a).toNat) c : ℝ) - Q * monoWeight r 1 c| ≤
      |c₀| * ∑ a : Idx m₁ m₂ m₃, (c (some a) : ℝ) := by
  have e : (wt Q (fun a => (p a).toNat) c : ℝ) - Q * monoWeight r 1 c =
      ∑ a : Idx m₁ m₂ m₃, (c (some a) : ℝ) * (((p a).toNat : ℝ) - Q * r a) := by
    simp only [wt, monoWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_one, one_mul,
      mul_add, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    ring_nf
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  by_cases hc : c (some a) = 0
  · simp [hc]
  · obtain ⟨h0, h1⟩ := h a hc
    have ht : ((p a).toNat : ℝ) = (p a : ℝ) := by
      have := Int.toNat_of_nonneg h0
      exact_mod_cast this
    rw [abs_mul, ht, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self c₀)) (Nat.cast_nonneg _)

/-- extremes of perturbed functions on a finite set -/
theorem sup_inf_close {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (F : ι → ℕ) (G : ι → ℝ)
    (Q B : ℝ) (hQ : 0 ≤ Q) (h : ∀ i ∈ s, |(F i : ℝ) - Q * G i| ≤ B) :
    |((s.sup' hs F : ℕ) : ℝ) - Q * s.sup' hs G| ≤ B ∧
      |((s.inf' hs F : ℕ) : ℝ) - Q * s.inf' hs G| ≤ B := by
  obtain ⟨i₁, hi₁, e₁⟩ := Finset.exists_mem_eq_sup' hs F
  obtain ⟨i₂, hi₂, e₂⟩ := Finset.exists_mem_eq_sup' hs G
  obtain ⟨i₃, hi₃, e₃⟩ := Finset.exists_mem_eq_inf' hs F
  obtain ⟨i₄, hi₄, e₄⟩ := Finset.exists_mem_eq_inf' hs G
  have a1 := abs_le.mp (h i₁ hi₁)
  have a2 := abs_le.mp (h i₂ hi₂)
  have a3 := abs_le.mp (h i₃ hi₃)
  have a4 := abs_le.mp (h i₄ hi₄)
  have b1 : G i₁ ≤ s.sup' hs G := Finset.le_sup' G hi₁
  have b2 : (F i₂ : ℝ) ≤ (s.sup' hs F : ℕ) := by exact_mod_cast Finset.le_sup' F hi₂
  have b3 : s.inf' hs G ≤ G i₃ := Finset.inf'_le G hi₃
  have b4 : ((s.inf' hs F : ℕ) : ℝ) ≤ F i₄ := by exact_mod_cast Finset.inf'_le F hi₄
  have c1 := mul_le_mul_of_nonneg_left b1 hQ
  have c3 := mul_le_mul_of_nonneg_left b3 hQ
  rw [e₁, e₂, e₃, e₄] at *
  constructor
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith

/-- **B5.4** `roots_count` (outline statement, focalroots.md l.1–39, 66–111) -/
theorem roots_count (T : Trio m₁ m₂ m₃) (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hf : RootHyp T l f) (c₀ : ℝ) :
    ∃ C : ℝ, ∀ (Q : ℕ), Q.Prime → f.totalDegree < Q → ∀ lo hi, WindowNear T Q l c₀ lo hi →
      Irreducible (substTQ Q f) ∧
      Generically (σ := Idx m₁ m₂ m₃ × ℤ) (K := ℂ) fun ξ =>
        let P := rootPoly Q f (digitFamily lo hi (fun a u => ξ (a, u)))
        (∀ r ∈ nzRoots P, P.rootMultiplicity r = 1) ∧
        |((nzRoots P).card : ℝ) - Q * width T 1 f| ≤ C := by
  classical
  obtain ⟨hOL, hLP, hirrf, hhom, hdeg, -⟩ := id hf
  refine ⟨2 * (|c₀| * f.totalDegree), fun Q hQp hQf lo hi hwin => ?_⟩
  have : Fact Q.Prime := ⟨hQp⟩
  have hirr : Irreducible (substTQ Q f) := roots_count_irreducible hf hQf
  refine ⟨hirr, ?_⟩
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hirrf.ne_zero
  have hw : ∀ c ∈ f.support, ∀ a, c (some a) ≠ 0 → 0 ≤ lo a ∧ lo a ≤ hi a := fun c hc a ha =>
    ⟨(hwin a (hOL c hc a ha)).1, (hwin a (hOL c hc a ha)).2.1⟩
  set L := f.support.inf' hne (wt Q (fun a => (lo a).toNat))
  set U := f.support.sup' hne (wt Q (fun a => (hi a).toNat))
  have hgen := generic_simple_roots lo hi f hirr hLP.1 hhom hw L U
    (fun c hc => Finset.inf'_le _ hc) (Finset.exists_mem_eq_inf' hne _ |>.imp fun c h => ⟨h.1, h.2.symm⟩)
    (fun c hc => Finset.le_sup' _ hc) (Finset.exists_mem_eq_sup' hne _ |>.imp fun c h => ⟨h.1, h.2.symm⟩)
  refine hgen.mono fun ξ ⟨h1, h2⟩ => ⟨h1, ?_⟩
  show |((nzRoots _).card : ℝ) - Q * width T 1 f| ≤ _
  rw [h2]
  -- the count against `Q · w(f)`
  have hB : ∀ (p : Idx m₁ m₂ m₃ → ℤ) (r : Idx m₁ m₂ m₃ → ℝ),
      (∀ a, listOf a = l → 0 ≤ p a ∧ |(p a : ℝ) - Q * r a| ≤ c₀) →
      ∀ c ∈ f.support, |(wt Q (fun a => (p a).toNat) c : ℝ) - Q * monoWeight r 1 c| ≤
        |c₀| * f.totalDegree := by
    intro p r hp c hc
    refine (wt_close Q p r c₀ c fun a ha => hp a (hOL c hc a ha)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact_mod_cast sum_x_le_totalDegree f c hc
  obtain ⟨hU, -⟩ := sup_inf_close f.support hne (wt Q (fun a => (hi a).toNat))
    (monoWeight T.endOf 1) Q _ (Nat.cast_nonneg Q)
    (hB hi T.endOf fun a ha => ⟨le_trans (hwin a ha).1 (hwin a ha).2.1, (hwin a ha).2.2.2⟩)
  obtain ⟨-, hL⟩ := sup_inf_close f.support hne (wt Q (fun a => (lo a).toNat))
    (monoWeight T.startOf 1) Q _ (Nat.cast_nonneg Q)
    (hB lo T.startOf fun a ha => ⟨(hwin a ha).1, (hwin a ha).2.2.1⟩)
  have hLU : L ≤ U := by
    obtain ⟨c, hc⟩ := hne
    have h1 : L ≤ wt Q (fun a => (lo a).toNat) c := Finset.inf'_le _ hc
    have h2 : wt Q (fun a => (hi a).toNat) c ≤ U := Finset.le_sup' _ hc
    have h3 : wt Q (fun a => (lo a).toNat) c ≤ wt Q (fun a => (hi a).toNat) c := by
      unfold wt
      refine Nat.add_le_add_left (Finset.sum_le_sum fun a _ => ?_) _
      by_cases h0 : c (some a) = 0
      · simp [h0]
      · exact Nat.mul_le_mul_left _ (Int.toNat_le_toNat (hw c hc a h0).2)
    omega
  rw [Nat.cast_sub hLU, width, dif_pos hne]
  rw [abs_le] at hU hL ⊢
  constructor <;> linarith [hU.1, hU.2, hL.1, hL.2]

end Circle.S5
