import P.S3.DegreeC6

/-!
# S3/DegreeC4 — step 4 "elsewhere" (w2-a6 l.942–944), corrected form, and the corrected glue

**Statement finding (tree, not paper).** The tree's `Trio.Gmat` has entries `ζ^{j u} T^u / D'(u)` with
`j = jIndex ∈ {0, …, m−1}`; the paper (w2-a6 l.666–668) has `q^{(j−1)u}` with `0 ≤ j < m`. So `G_tree(T) = G_paper(qT)`
and the zeros of `det G_l` in the tree are `ζ^n`, `0 ≤ n < N_l − m_l` (not `1 ≤ n ≤ N_l − m_l`). In particular `T = 1`
is a zero of `det G`, it is not in `sPts ∪ band`, and the `GammaSet` condition at `s = Q` is vacuous there (the input
sums vanish identically at `T = 1`), so `Step4OAt` at `u = 1` is not supported by the source argument.

Corrected statements:
* `Step4O'`: regular at every `u ≠ 0`, `u ≠ 1`, other than the `T_n` of `𝒮` and of the band;
* `Step4One`: pole order `≤ j` at `u = 1` (same argument as for a band point: a simple zero of `det G`);
* `DgRoots`: the nonzero roots of `det G` are `1` and `ζ^n`, `n ∈ 𝒮 ∪ band` (Lemma `w2-inputs`(a) in the tree's
  indexing; the per-list statement is `Δl_eq` of the grid argument).

Proved here: `step4O'_of_roots : Step3 → DgRoots → Step4O'`, and the corrected glue
`secVanish_of_steps' : Step3 → Step4S → Step4O' → Step4One → Step4B → OrdBound → SectionVanish`
(with `poleCount_gen` for the polar set `band ∪ {1}`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

/-- step 4 elsewhere, corrected: `u = 1` excluded -/
def Step4O'At (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
    ∀ u : ℂˣ, (∀ n ∈ sPts MM.T Q L ∪ IK.band MM.T Q L, (u : ℂ) ≠ zeta Q ^ n) → (u : ℂ) ≠ 1 →
      PRegAt MM.T Q u (fSec MM.T Q c sec)

/-- pole order at most `j` at `T = 1` -/
def Step4OneAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
    PRegAt MM.T Q 1 (phiQ MM.T Q (lin 1) ^ j * fSec MM.T Q c sec)

/-- the nonzero roots of `det G` -/
def DgRootsAt (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ) : Prop :=
  ∀ u : ℂˣ, evalU u (Dg T Q) = 0 → (u : ℂ) = 1 ∨ ∃ n ∈ sPts T Q L ∪ IK.band T Q L, (u : ℂ) = zeta Q ^ n

def Step4O' (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => Step4O'At MM S3 ED dF L Q k)

def Step4One (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => Step4OneAt MM S3 ED dF L Q k)

def DgRoots (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun _ L Q _ _ => DgRootsAt MM.T Q L)

/-- **step 4 elsewhere (corrected) from step 3 and the root set of `det G`** -/
theorem step4O'_of_roots {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h3 : Step3 MM S3 ED) (hr : DgRoots MM S3) : Step4O' MM S3 ED := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₃, hQ₃⟩ := h3 dF L q₀ hq hL η hη
  obtain ⟨Q₄, hQ₄⟩ := hr dF L q₀ hq hL η hη
  refine ⟨max Q₃ Q₄, fun Q _ hQ hA hI k hk hg hne => ?_⟩
  intro s j hj1 hjn c hc sec hsec u hu hu1
  obtain ⟨E, P, hEP⟩ := hQ₃ Q (le_trans (le_max_left _ _) hQ) hA hI k hk hg hne s j hj1 hjn c hc sec hsec
  refine ⟨P, Dg MM.T Q ^ E, hEP, ?_⟩
  rw [map_pow]
  refine pow_ne_zero _ fun h0 => ?_
  rcases hQ₄ Q (le_trans (le_max_right _ _) hQ) hA hI k hk hg hne u h0 with h | ⟨n, hn, h⟩
  exacts [hu1 h, hu n hn h]

/-- **`SectionVanish` from the corrected steps** (polar set `band ∪ {1}`) -/
theorem secVanish_of_steps' {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h3 : Step3 MM S3 ED) (h4S : Step4S MM S3 ED) (h4O : Step4O' MM S3 ED) (h41 : Step4One MM S3 ED)
    (h4B : Step4B MM S3 ED) (h5 : OrdBound MM S3 ED) : SectionVanish MM S3 ED := by
  classical
  intro dF L q₀ hq hL η hη
  obtain ⟨C, hC⟩ := h5 dF L q₀ hq hL
  obtain ⟨Q₃, hQ₃⟩ := h3 dF L q₀ hq hL η hη
  obtain ⟨Q₄, hQ₄⟩ := h4S dF L q₀ hq hL η hη
  obtain ⟨Q₄', hQ₄'⟩ := h4B dF L q₀ hq hL η hη
  obtain ⟨Q₄o, hQ₄o⟩ := h4O dF L q₀ hq hL η hη
  obtain ⟨Q₄₁, hQ₄₁⟩ := h41 dF L q₀ hq hL η hη
  obtain ⟨Q₅, hQ₅⟩ := hC η hη
  obtain ⟨Qb, hQb⟩ := Orb.exists_big MM.T
  set Qη : ℕ := ⌈((L : ℝ) + C + 2) / η⌉₊
  refine ⟨max (max (max Q₃ Q₄) (max Q₄' Q₅)) (max (max Qb Q₄₁) (max Qη Q₄o)),
    fun Q _ hQ hA hI k hk hg hne => ?_⟩
  have le1 : ∀ {a b c : ℕ}, max a b ≤ c → a ≤ c := fun h => le_trans (le_max_left _ _) h
  have le2 : ∀ {a b c : ℕ}, max a b ≤ c → b ≤ c := fun h => le_trans (le_max_right _ _) h
  have hQ3 : Q₃ ≤ Q := le1 (le1 (le1 hQ))
  have hQ4 : Q₄ ≤ Q := le2 (le1 (le1 hQ))
  have hQ4' : Q₄' ≤ Q := le1 (le2 (le1 hQ))
  have hQ5 : Q₅ ≤ Q := le2 (le2 (le1 hQ))
  have hQb' : Qb ≤ Q := le1 (le1 (le2 hQ))
  have hQ41 : Q₄₁ ≤ Q := le2 (le1 (le2 hQ))
  have hQη : Qη ≤ Q := le1 (le2 (le2 hQ))
  have hQ4o : Q₄o ≤ Q := le2 (le2 (le2 hQ))
  have hdig : ∀ a, (MM.T.digitsOfArc Q clO a).Nonempty :=
    Orb.digits_nonempty MM.T Q clO hI (hQb Q hQb')
  have hkL : (L : ℝ) + C + 2 ≤ k := by
    have h1 : ((L : ℝ) + C + 2) / η ≤ Q := (Nat.le_ceil _).trans (Nat.cast_le.2 hQη)
    rw [div_le_iff₀ hη] at h1
    linarith
  have hkL' : L + C + 2 ≤ k := by exact_mod_cast hkL
  intro s hint j hj1 hjn c hc sec hsec
  obtain ⟨E, P, hEP⟩ := hQ₃ Q hQ3 hA hI k hk hg hne s j hj1 hjn c hc sec hsec
  obtain ⟨hP0, hPinf⟩ := hQ₅ Q hQ5 hA hI k hk hg hne s j hj1 hjn c hc sec hsec E P hEP
  set S : Finset ℂˣ := insert 1 ((IK.band MM.T Q L).image (zU Q)) with hS
  have hcard : S.card ≤ L + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans ?_))
    rw [IK.band, Nat.card_Ioc]; omega
  refine poleCount_gen MM.T Q hdig S _ j E C k P hEP (fun u hu => ?_) (fun u hu => ?_) hP0 hPinf ?_
  · have hu1 : u ≠ 1 := fun h => hu (h ▸ Finset.mem_insert_self _ _)
    have hub : ∀ n ∈ IK.band MM.T Q L, (u : ℂ) ≠ zeta Q ^ n := fun n hn hun =>
      hu (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨n, hn, (Units.ext hun).symm⟩))
    by_cases hSS : ∃ n ∈ sPts MM.T Q L, (u : ℂ) = zeta Q ^ n
    · obtain ⟨n, hn, hun⟩ := hSS
      have : u = zU Q n := Units.ext hun
      rw [this]; exact hQ₄ Q hQ4 hA hI k hk hg hne s hint j hj1 hjn c hc sec hsec n hn
    · push_neg at hSS
      refine hQ₄o Q hQ4o hA hI k hk hg hne s j hj1 hjn c hc sec hsec u (fun n hn => ?_)
        (fun h => hu1 (Units.ext h))
      rcases Finset.mem_union.1 hn with h | h
      exacts [hSS n h, hub n h]
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hQ₄₁ Q hQ41 hA hI k hk hg hne s j hj1 hjn c hc sec hsec
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hu
      exact hQ₄' Q hQ4' hA hI k hk hg hne s j hj1 hjn c hc sec hsec n hn
  · calc j * S.card + C ≤ j * (L + 1) + j * C := by
          have h1 := Nat.mul_le_mul_left j hcard
          have h2 : C ≤ j * C := Nat.le_mul_of_pos_left _ hj1
          omega
      _ < j * (L + C + 2) := by nlinarith
      _ ≤ j * k := Nat.mul_le_mul_left _ hkL'

end S3.O15
