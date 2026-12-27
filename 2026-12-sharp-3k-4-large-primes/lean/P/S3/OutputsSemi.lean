import P.Poly.GenericRank

/-!
# S3/OutputsSemi — polynomial functions and upper semicontinuity of the kernel dimension

Tools for input (O) (w1-rank.tex, Proposition `prop:outputs`, last sentence: "at every input `x` (generic or not)
at which its entries are defined, `rk 𝖢(x) ≤ Σ|𝔇_i| − (4a−1)Q + O(1)`"; proof: "the generic rank of a matrix of
rational functions is its maximal rank over the points where the entries are defined").

* `IsPolyFun f`: `f : (σ → ℂ) → ℂ` is the evaluation of one polynomial; closed under the ring operations,
  finite sums and substitution into a polynomial (`IsPolyFun.comp`).
* `IsPolyFun.generically_ne`: a polynomial function that is nonzero at one point is nonzero generically.
* `rank_le_of_generically`: a matrix whose entries are polynomial functions, of rank `≤ r` generically, has rank
  `≤ r` everywhere (`Circle.rank_eval_le_genRank`, `Circle.generically_rank_eval_eq_genRank`).
* `finrank_ker_ge_of_generically`: the same for the kernel dimension `≥ k` (rank–nullity).
-/

open MvPolynomial Matrix Module Circle

noncomputable section

namespace S3.Out

variable {σ : Type*}

/-- `f` is the evaluation of one polynomial -/
def IsPolyFun (f : (σ → ℂ) → ℂ) : Prop := ∃ q : MvPolynomial σ ℂ, ∀ c, f c = eval c q

namespace IsPolyFun

theorem const (a : ℂ) : IsPolyFun (σ := σ) (fun _ => a) := ⟨C a, fun c => by simp⟩

theorem var (i : σ) : IsPolyFun (fun c : σ → ℂ => c i) := ⟨X i, fun c => by simp⟩

theorem add {f g : (σ → ℂ) → ℂ} (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun (fun c => f c + g c) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun c => by simp [hp, hq]⟩

theorem mul {f g : (σ → ℂ) → ℂ} (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun (fun c => f c * g c) := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun c => by simp [hp, hq]⟩

theorem neg {f : (σ → ℂ) → ℂ} (hf : IsPolyFun f) : IsPolyFun (fun c => -f c) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun c => by simp [hp]⟩

theorem sub {f g : (σ → ℂ) → ℂ} (hf : IsPolyFun f) (hg : IsPolyFun g) : IsPolyFun (fun c => f c - g c) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, IsPolyFun (f i)) :
    IsPolyFun (fun c => ∑ i ∈ s, f i c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (σ := σ) 0
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

theorem of_eq {f g : (σ → ℂ) → ℂ} (hf : IsPolyFun f) (h : ∀ c, f c = g c) : IsPolyFun g := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun c => by rw [← h, hp]⟩

/-- substitution of polynomial functions into a polynomial -/
theorem comp {τ : Type*} (q : MvPolynomial τ ℂ) {g : τ → (σ → ℂ) → ℂ} (hg : ∀ j, IsPolyFun (g j)) :
    IsPolyFun (fun c => eval (fun j => g j c) q) := by
  choose g' hg' using hg
  refine ⟨aeval g' q, fun c => ?_⟩
  have hgc : (fun j => g j c) = fun j => eval c (g' j) := funext fun j => hg' j c
  show eval (fun j => g j c) q = _
  rw [hgc]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

/-- a polynomial function nonzero at one point is nonzero generically -/
theorem generically_ne {f : (σ → ℂ) → ℂ} (hf : IsPolyFun f) {c₀ : σ → ℂ} (h : f c₀ ≠ 0) :
    Generically (σ := σ) (K := ℂ) fun c => f c ≠ 0 := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨p, fun h0 => h (by rw [hp, h0, map_zero]), fun c hc => ?_⟩
  show f c ≠ 0
  rwa [hp]

end IsPolyFun

/-- a generic property holds somewhere -/
theorem Generically.exists {P : (σ → ℂ) → Prop} (h : Generically (σ := σ) (K := ℂ) P) : ∃ c, P c := by
  obtain ⟨p, hp, hP⟩ := h
  by_contra hne
  push Not at hne
  apply hp
  apply MvPolynomial.funext
  intro c
  by_contra h'
  exact hne c (hP c (by simpa using h'))

/-- finite conjunctions of generic properties -/
theorem generically_finset {ι : Type*} (s : Finset ι) {P : ι → (σ → ℂ) → Prop}
    (h : ∀ i ∈ s, Generically (σ := σ) (K := ℂ) (P i)) :
    Generically (σ := σ) (K := ℂ) fun c => ∀ i ∈ s, P i c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun c _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (h1.and h2).mono fun c hc i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hc.1
    · exact hc.2 i hi

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **upper semicontinuity of the rank**: polynomial entries, rank `≤ r` generically ⟹ everywhere -/
theorem rank_le_of_generically (G : (σ → ℂ) → Matrix ι κ ℂ) (hG : ∀ i j, IsPolyFun fun c => G c i j) (r : ℕ)
    (h : Generically (σ := σ) (K := ℂ) fun c => (G c).rank ≤ r) (c : σ → ℂ) : (G c).rank ≤ r := by
  choose M hM using hG
  set P : Matrix ι κ (MvPolynomial σ ℂ) := Matrix.of fun i j => M i j
  have hGP : ∀ c, G c = P.map (eval c) := fun c => by
    ext i j; simp [P, hM i j c]
  obtain ⟨c₀, h1, h2⟩ := Generically.exists ((generically_rank_eval_eq_genRank P).and h)
  rw [hGP] at h2
  rw [hGP]
  exact (rank_eval_le_genRank P c).trans (h1 ▸ h2)

/-- **upper semicontinuity of the kernel dimension** -/
theorem finrank_ker_ge_of_generically (G : (σ → ℂ) → Matrix ι κ ℂ) (hG : ∀ i j, IsPolyFun fun c => G c i j)
    (k : ℕ) (h : Generically (σ := σ) (K := ℂ) fun c => k ≤ finrank ℂ (LinearMap.ker (G c).mulVecLin))
    (c : σ → ℂ) : k ≤ finrank ℂ (LinearMap.ker (G c).mulVecLin) := by
  have hrn : ∀ c, (G c).rank + finrank ℂ (LinearMap.ker (G c).mulVecLin) = Fintype.card κ := fun c => by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]
  have := rank_le_of_generically G hG (Fintype.card κ - k)
    (h.mono fun c hc => by have := hrn c; omega) c
  have := hrn c
  have hk : k ≤ Fintype.card κ := by
    obtain ⟨c₀, hc₀⟩ := Generically.exists h
    have := hrn c₀; omega
  omega

end S3.Out
