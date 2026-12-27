import P.S45.ChartOneDefs
import P.S45.Chart4Loop

/-!
# S45/ChartOneGlue — branch homomorphisms along a half-open curve, from `PathBranch`

`curveHom_of_path`: with `c` the polynomial of `PathBranch` for `f`, every continuous curve `γ` on `(0, ε]` avoiding
`{c = 0}` carries a `CurveHom f γ ε` starting from any homomorphism `φ₀` at `γ ε` (gluing the continuations on
the pieces `[ε / 2^(n+1), ε / 2^n]`).
-/

open MvPolynomial Filter Topology

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- dependent choice along a chain of pieces -/
theorem chain_choice_aux {β : Type*} (P : ℕ → β → Prop) (Q : ℕ → (ℝ → β) → Prop)
    (E : ∀ n ψ, P n ψ → ∃ φ : ℝ → β, φ 0 = ψ ∧ Q n φ ∧ P (n + 1) (φ 1)) (b₀ : β) (h₀ : P 0 b₀) :
    ∃ Φ : ℕ → ℝ → β, ∀ n, Q n (Φ n) ∧ Φ (n + 1) 0 = Φ n 1 := by
  let st : ∀ n, {ψ // P n ψ} := fun n =>
    Nat.rec (motive := fun n => {ψ // P n ψ}) ⟨b₀, h₀⟩
      (fun n ih => ⟨Classical.choose (E n ih.1 ih.2) 1, (Classical.choose_spec (E n ih.1 ih.2)).2.2⟩) n
  refine ⟨fun n => Classical.choose (E n (st n).1 (st n).2), fun n => ⟨?_, ?_⟩⟩
  · exact (Classical.choose_spec (E n (st n).1 (st n).2)).2.1
  · exact (Classical.choose_spec (E (n + 1) (st (n + 1)).1 (st (n + 1)).2)).1

theorem dyad_pos {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 0 < ε / 2 ^ n := by positivity

theorem dyad_succ (ε : ℝ) (n : ℕ) : ε / 2 ^ (n + 1) = ε / 2 ^ n / 2 := by
  rw [pow_succ]; ring

theorem dyad_anti {ε : ℝ} (hε : 0 < ε) {m n : ℕ} (h : m ≤ n) : ε / 2 ^ n ≤ ε / 2 ^ m :=
  div_le_div_of_nonneg_left hε.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem dyad_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) : ε / 2 ^ n ≤ ε := by
  simpa using dyad_anti hε (Nat.zero_le n)

theorem dyad_piece_exists {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Set.Ioc 0 ε) :
    ∃ n, s ∈ Set.Ioc (ε / 2 ^ (n + 1)) (ε / 2 ^ n) := by
  classical
  have hex : ∃ n, ε / 2 ^ (n + 1) < s := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hs.1 hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, lt_of_le_of_lt (dyad_anti hε (Nat.le_succ n)) ?_⟩
    rw [one_div_pow, lt_div_iff₀ hε] at hn
    rw [div_lt_iff₀ (by positivity)]
    have : (0:ℝ) < 2 ^ n := by positivity
    calc ε = ε * (1 / 2 ^ n) * 2 ^ n := by field_simp
      _ < s * 2 ^ n := by gcongr; linarith [hn]
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | m
  · simpa using hs.2
  · have := Nat.find_min hex (show m < Nat.find hex by omega)
    exact not_lt.1 this

theorem dyad_piece_unique {ε s : ℝ} (hε : 0 < ε) {m n : ℕ}
    (hm : s ∈ Set.Ioc (ε / 2 ^ (m + 1)) (ε / 2 ^ m)) (hn : s ∈ Set.Ioc (ε / 2 ^ (n + 1)) (ε / 2 ^ n)) :
    m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [dyad_anti hε (show m + 1 ≤ n by omega), hm.1, hn.2]
  · linarith [dyad_anti hε (show n + 1 ≤ m by omega), hn.1, hm.2]

theorem curveHom_of_path (hP : PathBranch m₁ m₂ m₃) {k : ℕ} (f : Fin k → Kbar m₁ m₂ m₃) :
    ∃ c : MvPolynomial (ZX m₁ m₂ m₃) ℂ, c ≠ 0 ∧
      ∀ (γ : ℝ → ZX m₁ m₂ m₃ → ℂ) (ε : ℝ), 0 < ε → ContinuousOn γ (Set.Ioc 0 ε) →
        (∀ s ∈ Set.Ioc 0 ε, MvPolynomial.eval (γ s) c ≠ 0) →
        ∀ φ₀ : specAlg f →ₐ[ℂ] ℂ, (∀ o, φ₀ ⟨gco o, gco_mem f o⟩ = γ ε o) →
          Nonempty (CurveHom f γ ε) := by
  classical
  obtain ⟨c, hc0, H⟩ := hP k f
  refine ⟨c, hc0, fun γ ε hε hγ hγc φ₀ hφ₀ => ?_⟩
  set a : ℕ → ℝ := fun n => ε / 2 ^ n with ha
  -- the pieces as paths on `[0, 1]`
  let p : ℕ → ℝ → ZX m₁ m₂ m₃ → ℂ := fun n u =>
    γ (a n * (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) / 2))
  have hpin : ∀ n u, a n * (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) / 2) ∈ Set.Ioc 0 ε := by
    intro n u
    have h1 := (Set.projIcc (0 : ℝ) 1 zero_le_one u).2
    have h2 := dyad_pos hε n
    have h3 := dyad_le hε n
    constructor
    · exact mul_pos h2 (by linarith [h1.2])
    · calc _ ≤ a n * 1 := by gcongr; linarith [h1.1]
        _ ≤ ε := by simpa using h3
  have hpc : ∀ n, Continuous (p n) := by
    intro n
    refine hγ.comp_continuous ?_ (hpin n)
    exact continuous_const.mul (continuous_const.sub
      ((continuous_subtypeVal.comp continuous_projIcc).div_const _))
  have hp0 : ∀ n, p n 0 = γ (a n) := by
    intro n; simp [p]
  have hp1 : ∀ n, p n 1 = γ (a (n + 1)) := by
    intro n; simp only [p, Set.projIcc_right]; congr 1; simp only [ha, dyad_succ]; ring
  let P : ℕ → (specAlg f →ₐ[ℂ] ℂ) → Prop := fun n ψ => ∀ o, ψ ⟨gco o, gco_mem f o⟩ = γ (a n) o
  let Q : ℕ → (ℝ → (specAlg f →ₐ[ℂ] ℂ)) → Prop := fun n φ =>
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ o, φ u ⟨gco o, gco_mem f o⟩ = p n u o) ∧
      ∀ r : specAlg f, ContinuousOn (fun u => φ u r) (Set.Icc 0 1)
  have E : ∀ n ψ, P n ψ → ∃ φ : ℝ → (specAlg f →ₐ[ℂ] ℂ), φ 0 = ψ ∧ Q n φ ∧ P (n + 1) (φ 1) := by
    intro n ψ hψ
    obtain ⟨φ, h0, hco, hct⟩ := H (p n) (hpc n) (fun u _ => hγc _ (hpin n u)) ψ
      (by intro o; rw [hp0]; exact hψ o)
    refine ⟨φ, h0, ⟨hco, hct⟩, fun o => ?_⟩
    rw [hco 1 ⟨zero_le_one, le_refl _⟩ o, hp1]
  have h0 : P 0 φ₀ := by intro o; simpa [a] using hφ₀ o
  obtain ⟨Φ, hΦ⟩ := chain_choice_aux P Q E φ₀ h0
  -- the piece index
  let N : ℝ → ℕ := fun s =>
    if h : ∃ n, s ∈ Set.Ioc (a (n + 1)) (a n) then Classical.choose h else 0
  have hN : ∀ s n, s ∈ Set.Ioc (a (n + 1)) (a n) → N s = n := by
    intro s n hs
    have h : ∃ n, s ∈ Set.Ioc (a (n + 1)) (a n) := ⟨n, hs⟩
    simp only [N, dite_eq_left h]
    exact dyad_piece_unique hε (Classical.choose_spec h) hs
  have hNex : ∀ s ∈ Set.Ioc 0 ε, s ∈ Set.Ioc (a (N s + 1)) (a (N s)) := by
    intro s hs
    obtain ⟨n, hn⟩ := dyad_piece_exists hε hs
    rw [hN s n hn]; exact hn
  let hom : ℝ → (specAlg f →ₐ[ℂ] ℂ) := fun s => Φ (N s) (2 - 2 * s / a (N s))
  have hu : ∀ n s, s ∈ Set.Icc (a (n + 1)) (a n) → 2 - 2 * s / a n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n s hs
    have hpos := dyad_pos hε n
    have h1 : a (n + 1) = a n / 2 := dyad_succ ε n
    rw [h1] at hs
    constructor
    · rw [sub_nonneg, div_le_iff₀ hpos]; linarith [hs.2]
    · have : 1 ≤ 2 * s / a n := by rw [le_div_iff₀ hpos]; linarith [hs.1]
      linarith
  -- `hom = Φ n (…)` on the closed piece `n`
  have hEq : ∀ n s, s ∈ Set.Icc (a (n + 1)) (a n) → hom s = Φ n (2 - 2 * s / a n) := by
    intro n s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst h
      have hN1 : N (a (n + 1)) = n + 1 :=
        hN _ _ ⟨by simp only [ha, dyad_succ (n := n + 1)]; linarith [dyad_pos hε (n + 1)], le_refl _⟩
      simp only [hom, hN1]
      have hd : (2:ℝ) - 2 * a (n + 1) / a (n + 1) = 0 := by
        rw [mul_div_assoc, div_self (dyad_pos hε (n + 1)).ne']; norm_num
      rw [hd, (hΦ n).2]
      congr 1
      rw [show a (n + 1) = a n / 2 from dyad_succ ε n, show 2 * (a n / 2) = a n by ring,
        div_self (dyad_pos hε n).ne']; norm_num
    · simp only [hom, hN s n ⟨h, hs.2⟩]
  refine ⟨⟨hom, ?_, ?_⟩⟩
  · intro s hs o
    have hs' : s ∈ Set.Ioc 0 ε := ⟨hs.1, hs.2.le⟩
    have hI := hNex s hs'
    set n := N s
    have hIcc : s ∈ Set.Icc (a (n + 1)) (a n) := ⟨hI.1.le, hI.2⟩
    rw [hEq n s hIcc, (hΦ n).1.1 _ (hu n s hIcc) o]
    simp only [p, Set.projIcc_of_mem _ (hu n s hIcc)]
    congr 1
    rw [show a n * (1 - (2 - 2 * s / a n) / 2) = a n * (s / a n) by ring]
    exact mul_div_cancel₀ s (dyad_pos hε n).ne'
  · intro r
    have hcont : ∀ n, ContinuousOn (fun s => hom s r) (Set.Icc (a (n + 1)) (a n)) := by
      intro n
      have h1 : ContinuousOn (fun s => Φ n (2 - 2 * s / a n) r) (Set.Icc (a (n + 1)) (a n)) :=
        ((hΦ n).1.2 r).comp (Continuous.continuousOn (by fun_prop)) (fun s hs => hu n s hs)
      exact h1.congr (fun s hs => by simp only [hEq n s hs])
    intro s hs
    have hs' : s ∈ Set.Ioc 0 ε := ⟨hs.1, hs.2.le⟩
    obtain ⟨n, hI⟩ := dyad_piece_exists hε hs'
    refine ContinuousAt.continuousWithinAt ?_
    rcases eq_or_lt_of_le hI.2 with h | h
    · cases n with
      | zero => exfalso; simp at h; linarith [hs.2]
      | succ m =>
        have hU := (hcont (m + 1)).union_of_isClosed (hcont m) isClosed_Icc isClosed_Icc
        rw [Set.Icc_union_Icc_eq_Icc (dyad_anti hε (Nat.le_succ _)) (dyad_anti hε (Nat.le_succ _))] at hU
        refine hU.continuousAt (Icc_mem_nhds ?_ ?_)
        · rw [h, dyad_succ ε (m + 1)]; linarith [dyad_pos hε (m + 1)]
        · rw [h, dyad_succ ε m]; linarith [dyad_pos hε m]
    · exact (hcont n).continuousAt (Icc_mem_nhds hI.1 h)

end S45

end Circle
