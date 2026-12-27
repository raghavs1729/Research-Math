import P.Bridge.Windows.Remote3

/-!
# Remote points, finite part 4: the finite theorem (w5 4.7, the three cases)

`core`: with sides labelled `i, j, k` and a remote point on `i`: three remote parts are impossible;
with one remote part the sides `j`, `k` are integer translates of size `r + 3`; with remote parts on
`i, j` only, the sides `i`, `j` are. `fin_remote`: the same for sides indexed by `Fin 3`, with
avoidance in the order `0, 1, 2`. (On the grids this contradicts the first correction.)
-/

namespace BridgePlan.Windows.Remote

open Finset

lemma translate_of {A B A' B' R R' : Finset ℤ} {a b c d a' b' c' d' δ : ℤ} (hA : A = Finset.Icc a b)
    (hB : B = Finset.Icc c d) (hA' : A' = Finset.Icc a' b') (hB' : B' = Finset.Icc c' d')
    (hR : R = R'.map (addRightEmbedding δ))
    (h1 : a = a' + δ) (h2 : b = b' + δ) (h3 : c = c' + δ) (h4 : d = d' + δ) :
    A ∪ B ∪ R = (A' ∪ B' ∪ R').map (addRightEmbedding δ) := by
  rw [hA, hB, hA', hB', hR, Finset.map_union, Finset.map_union, map_add_right_Icc, map_add_right_Icc,
    h1, h2, h3, h4]

/-- **The three cases**, sides labelled `i, j, k`, a remote point on `i`. -/
theorem core {p Q lo₁ N₁ N₁' hi₁ lo₂ N₂ N₂' hi₂ loR hiR : ℤ}
    (g : Geom p Q lo₁ N₁ N₁' hi₁ lo₂ N₂ N₂' hi₂ loR hiR)
    {Ai Bi Ri Aj Bj Rj Ak Bk Rk : Finset ℤ}
    (hAi : InW Ai lo₁ hi₁) (hAj : InW Aj lo₁ hi₁) (hAk : InW Ak lo₁ hi₁)
    (hBi : InW Bi lo₂ hi₂) (hBj : InW Bj lo₂ hi₂) (hBk : InW Bk lo₂ hi₂)
    (hRi : InW Ri loR hiR) (hRj : InW Rj loR hiR) (hRk : InW Rk loR hiR)
    (hav : ∀ x ∈ Ai ∪ Bi ∪ Ri, ∀ y ∈ Aj ∪ Bj ∪ Rj, ∀ z ∈ Ak ∪ Bk ∪ Rk,
      x + y + z ≠ Q ∧ x + y + z ≠ Q + p)
    {ni nj nk r : ℤ} (hni : ni = Ai.card + Bi.card + Ri.card)
    (hnj : nj = Aj.card + Bj.card + Rj.card) (hnk : nk = Ak.card + Bk.card + Rk.card)
    (hr : r = p - (ni + nj + nk)) (di : r + 3 ≤ ni) (dj : r + 3 ≤ nj) (dk : r + 3 ≤ nk)
    (hRne : Ri.Nonempty) :
    (Rj = ∅ → Rk = ∅ → nj = r + 3 ∧
      ∃ d : ℤ, Aj ∪ Bj ∪ Rj = (Ak ∪ Bk ∪ Rk).map (addRightEmbedding d)) ∧
    (Rj.Nonempty → Rk = ∅ → ni = r + 3 ∧
      ∃ d : ℤ, Ai ∪ Bi ∪ Ri = (Aj ∪ Bj ∪ Rj).map (addRightEmbedding d)) ∧
    (Rj.Nonempty → Rk.Nonempty → False) := by
  have avj : ∀ x ∈ Aj ∪ Bj ∪ Rj, ∀ y ∈ Ai ∪ Bi ∪ Ri, ∀ z ∈ Ak ∪ Bk ∪ Rk,
      x + y + z ≠ Q ∧ x + y + z ≠ Q + p := fun x hx y hy z hz => by
    have := hav y hy x hx z hz; rw [show y + x + z = x + y + z by ring] at this; exact this
  have avk : ∀ x ∈ Ak ∪ Bk ∪ Rk, ∀ y ∈ Ai ∪ Bi ∪ Ri, ∀ z ∈ Aj ∪ Bj ∪ Rj,
      x + y + z ≠ Q ∧ x + y + z ≠ Q + p := fun x hx y hy z hz => by
    have := hav y hy z hz x hx; rw [show y + z + x = x + y + z by ring] at this; exact this
  obtain ⟨ai, bi, rsi, rei, wi, fAsi, fBsi, fAei, fBei⟩ :=
    side_facts g hAi hAj hAk hBi hBj hBk hRi hRj hRk hav
  obtain ⟨aj, bj, rsj, rej, wj, fAsj, fBsj, fAej, fBej⟩ :=
    side_facts g hAj hAi hAk hBj hBi hBk hRj hRi hRk avj
  obtain ⟨ak, bk, rsk, rek, wk, fAsk, fBsk, fAek, fBek⟩ :=
    side_facts g hAk hAi hAj hBk hBi hBj hRk hRi hRj avk
  have zi := card_eq Ai g.w5; have zi' := card_eq Bi g.w6
  have zj := card_eq Aj g.w5; have zj' := card_eq Bj g.w6
  have zk := card_eq Ak g.w5; have zk' := card_eq Bk g.w6
  have h1 := holes_nonneg Ai g.w5; have h2 := holes_nonneg Bi g.w6
  have h3 := holes_nonneg Aj g.w5; have h4 := holes_nonneg Bj g.w6
  have h5 := holes_nonneg Ak g.w5; have h6 := holes_nonneg Bk g.w6
  have remi := fun (h : Ri.Nonempty) =>
    (⟨rsi _ (Finset.min'_mem _ h), rei _ (Finset.max'_mem _ h), by
      have := card_le_span h; omega⟩ :
      Q + 1 ≤ Ri.min' h + sEff Aj N₁ + sEff Ak N₁ ∧
      Ri.max' h + fEff Bj N₂' + fEff Bk N₂' ≤ Q + p - 1 ∧
      (Ri.card : ℤ) - 1 ≤ Ri.max' h - Ri.min' h)
  have remj := fun (h : Rj.Nonempty) =>
    (⟨rsj _ (Finset.min'_mem _ h), rej _ (Finset.max'_mem _ h), by
      have := card_le_span h; omega⟩ :
      Q + 1 ≤ Rj.min' h + sEff Ai N₁ + sEff Ak N₁ ∧
      Rj.max' h + fEff Bi N₂' + fEff Bk N₂' ≤ Q + p - 1 ∧
      (Rj.card : ℤ) - 1 ≤ Rj.max' h - Rj.min' h)
  have remk := fun (h : Rk.Nonempty) =>
    (⟨rsk _ (Finset.min'_mem _ h), rek _ (Finset.max'_mem _ h), by
      have := card_le_span h; omega⟩ :
      Q + 1 ≤ Rk.min' h + sEff Ai N₁ + sEff Aj N₁ ∧
      Rk.max' h + fEff Bi N₂' + fEff Bj N₂' ≤ Q + p - 1 ∧
      (Rk.card : ℤ) - 1 ≤ Rk.max' h - Rk.min' h)
  have gi0 : 0 < (Ri.card : ℤ) := by have := Finset.card_pos.2 hRne; omega
  -- integer intervals from full windows
  have ivl : ∀ {P : Finset ℤ} {N N' : ℤ}, N < N' → P.filter (· ≤ N) = Finset.Icc (sEff P N) N →
      P.filter (N' ≤ ·) = Finset.Icc N' (fEff P N') → holes P N N' = 0 →
      P = Finset.Icc (sEff P N) (fEff P N') := fun hNN hs he hh => eq_Icc hNN hs he hh
  refine ⟨fun hj hk => ?_, fun hj hk => ?_, fun hj hk => ?_⟩
  · -- one remote part
    have gj : (Rj.card : ℤ) = 0 := by rw [hj]; rfl
    have gk : (Rk.card : ℤ) = 0 := by rw [hk]; rfl
    obtain ⟨ri1, ri2, ri3⟩ := remi hRne
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
      arith_one p Q (sEff Ai N₁) (fEff Ai N₁') (holes Ai N₁ N₁') (sEff Bi N₂) (fEff Bi N₂')
        (holes Bi N₂ N₂') Ri.card ni (sEff Aj N₁) (fEff Aj N₁') (holes Aj N₁ N₁') (sEff Bj N₂)
        (fEff Bj N₂') (holes Bj N₂ N₂') Rj.card nj (sEff Ak N₁) (fEff Ak N₁') (holes Ak N₁ N₁')
        (sEff Bk N₂) (fEff Bk N₂') (holes Bk N₂ N₂') Rk.card nk (Ri.min' hRne) (Ri.max' hRne)
        (by omega) (by omega) (by omega) h1 h2 h3 h4 h5 h6 ai aj ak (by linarith) (by linarith)
        (by linarith) ⟨ri1, ri2, ri3⟩ gi0 gj gk (by omega) (by omega) (by omega)
    have eAj := ivl g.w5 (fAsj (by omega)) (fAej (by omega)) e7
    have eBj := ivl g.w6 (fBsj (by omega)) (fBej (by omega)) e8
    have eAk := ivl g.w5 (fAsk (by omega)) (fAek (by omega)) e9
    have eBk := ivl g.w6 (fBsk (by omega)) (fBek (by omega)) e10
    refine ⟨by omega, sEff Aj N₁ - sEff Ak N₁, ?_⟩
    rw [hj, hk]
    exact translate_of eAj eBj eAk eBk (by rw [Finset.map_empty]) (by omega) (by omega) (by omega)
      (by omega)
  · -- two remote parts
    obtain ⟨ri1, ri2, ri3⟩ := remi hRne
    obtain ⟨rj1, rj2, rj3⟩ := remj hj
    have gk : (Rk.card : ℤ) = 0 := by rw [hk]; rfl
    have gj0 : 0 < (Rj.card : ℤ) := by have := Finset.card_pos.2 hj; omega
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ :=
      arith_two p Q (sEff Ai N₁) (fEff Ai N₁') (holes Ai N₁ N₁') (sEff Bi N₂) (fEff Bi N₂')
        (holes Bi N₂ N₂') Ri.card ni (sEff Aj N₁) (fEff Aj N₁') (holes Aj N₁ N₁') (sEff Bj N₂)
        (fEff Bj N₂') (holes Bj N₂ N₂') Rj.card nj (sEff Ak N₁) (fEff Ak N₁') (holes Ak N₁ N₁')
        (sEff Bk N₂) (fEff Bk N₂') (holes Bk N₂ N₂') Rk.card nk (Ri.min' hRne) (Ri.max' hRne)
        (Rj.min' hj) (Rj.max' hj)
        (by omega) (by omega) (by omega) h1 h2 h3 h4 h5 h6 ai aj ak (by linarith) (by linarith)
        (by linarith) ⟨ri1, ri2, ri3⟩ ⟨rj1, rj2, rj3⟩ gi0 gj0 gk (wk hRne hj)
        (by omega) (by omega) (by omega)
    have eAi := ivl g.w5 (fAsi (by omega)) (fAei (by omega)) e7
    have eBi := ivl g.w6 (fBsi (by omega)) (fBei (by omega)) e8
    have eAj := ivl g.w5 (fAsj (by omega)) (fAej (by omega)) e9
    have eBj := ivl g.w6 (fBsj (by omega)) (fBej (by omega)) e10
    obtain ⟨ρi, hρi⟩ := Finset.card_eq_one.1 (by omega : Ri.card = 1)
    obtain ⟨ρj, hρj⟩ := Finset.card_eq_one.1 (by omega : Rj.card = 1)
    have mi : Ri.min' hRne = ρi := by simp [hρi]
    have mj : Rj.min' hj = ρj := by simp [hρj]
    refine ⟨by omega, sEff Ai N₁ - sEff Aj N₁, ?_⟩
    rw [hρi, hρj]
    refine translate_of eAi eBi eAj eBj ?_ (by omega) (by omega) (by omega) (by omega)
    rw [Finset.map_singleton, addRightEmbedding_apply, Finset.singleton_inj]
    omega
  · -- three remote parts
    obtain ⟨ri1, ri2, ri3⟩ := remi hRne
    obtain ⟨rj1, rj2, rj3⟩ := remj hj
    obtain ⟨rk1, rk2, rk3⟩ := remk hk
    have gj0 : 0 < (Rj.card : ℤ) := by have := Finset.card_pos.2 hj; omega
    have gk0 : 0 < (Rk.card : ℤ) := by have := Finset.card_pos.2 hk; omega
    exact arith_three p Q (sEff Ai N₁) (fEff Ai N₁') (holes Ai N₁ N₁') (sEff Bi N₂) (fEff Bi N₂')
        (holes Bi N₂ N₂') Ri.card ni (sEff Aj N₁) (fEff Aj N₁') (holes Aj N₁ N₁') (sEff Bj N₂)
        (fEff Bj N₂') (holes Bj N₂ N₂') Rj.card nj (sEff Ak N₁) (fEff Ak N₁') (holes Ak N₁ N₁')
        (sEff Bk N₂) (fEff Bk N₂') (holes Bk N₂ N₂') Rk.card nk (Ri.min' hRne) (Ri.max' hRne)
        (Rj.min' hj) (Rj.max' hj) (Rk.min' hk) (Rk.max' hk)
        (by omega) (by omega) (by omega) h1 h2 h3 h4 h5 h6 ai aj ak (by linarith) (by linarith)
        (by linarith) ⟨ri1, ri2, ri3⟩ ⟨rj1, rj2, rj3⟩ ⟨rk1, rk2, rk3⟩ gi0 gj0 gk0
        (wk hRne hj) (wj hRne hk) (wi hj hk) (by omega) (by omega) (by omega)

/-- The side `i` as a set of integers. -/
def S (A B R : Fin 3 → Finset ℤ) (i : Fin 3) : Finset ℤ := A i ∪ B i ∪ R i

/-- **The finite theorem**: a remote point forces two integer translates of size `r + 3`. -/
theorem fin_remote {p Q lo₁ N₁ N₁' hi₁ lo₂ N₂ N₂' hi₂ loR hiR : ℤ}
    (g : Geom p Q lo₁ N₁ N₁' hi₁ lo₂ N₂ N₂' hi₂ loR hiR) (A B R : Fin 3 → Finset ℤ) (n : Fin 3 → ℤ)
    (hA : ∀ i, InW (A i) lo₁ hi₁) (hB : ∀ i, InW (B i) lo₂ hi₂) (hR : ∀ i, InW (R i) loR hiR)
    (hav : ∀ x ∈ S A B R 0, ∀ y ∈ S A B R 1, ∀ z ∈ S A B R 2, x + y + z ≠ Q ∧ x + y + z ≠ Q + p)
    (hn : ∀ i, n i = (A i).card + (B i).card + (R i).card)
    (hadm : ∀ i, p - (n 0 + n 1 + n 2) + 3 ≤ n i) (hrem : ∃ i, (R i).Nonempty) :
    ∃ i j, i ≠ j ∧ n i = p - (n 0 + n 1 + n 2) + 3 ∧
      ∃ d : ℤ, S A B R i = (S A B R j).map (addRightEmbedding d) := by
  -- avoidance in every order
  have perm : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ S A B R i, ∀ y ∈ S A B R j,
      ∀ z ∈ S A B R k, x + y + z ≠ Q ∧ x + y + z ≠ Q + p := by
    intro i j k hij hjk hik x hx y hy z hz
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk hik
    · exact hav x hx y hy z hz
    · have := hav x hx z hz y hy; rwa [show x + z + y = x + y + z by ring] at this
    · have := hav y hy x hx z hz; rwa [show y + x + z = x + y + z by ring] at this
    · have := hav z hz x hx y hy; rwa [show z + x + y = x + y + z by ring] at this
    · have := hav y hy z hz x hx; rwa [show y + z + x = x + y + z by ring] at this
    · have := hav z hz y hy x hx; rwa [show z + y + x = x + y + z by ring] at this
  obtain ⟨i, hi⟩ := hrem
  -- the labelling `i, j, k`
  have lab : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → (R i).Nonempty →
      p - (n 0 + n 1 + n 2) = p - (n i + n j + n k) →
      ∃ i j, i ≠ j ∧ n i = p - (n 0 + n 1 + n 2) + 3 ∧
        ∃ d : ℤ, S A B R i = (S A B R j).map (addRightEmbedding d) := by
    intro i j k hij hjk hik hi hsum
    have c := fun (j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
        (hsum : p - (n 0 + n 1 + n 2) = p - (n i + n j + n k)) =>
      core g (hA i) (hA j) (hA k) (hB i) (hB j) (hB k) (hR i) (hR j) (hR k)
        (perm i j k hij hjk hik) (hn i) (hn j) (hn k) hsum (hadm i) (hadm j) (hadm k) hi
    obtain ⟨c1, c2, c3⟩ := c j k hij hjk hik hsum
    obtain ⟨c1', c2', -⟩ := c k j hik hjk.symm hij (by rw [hsum]; ring)
    rcases (R j).eq_empty_or_nonempty with hj | hj <;> rcases (R k).eq_empty_or_nonempty with hk | hk
    · obtain ⟨e, d, hd⟩ := c1 hj hk; exact ⟨j, k, hjk, e, d, hd⟩
    · obtain ⟨e, d, hd⟩ := c2' hk hj; exact ⟨i, k, hik, e, d, hd⟩
    · obtain ⟨e, d, hd⟩ := c2 hj hk; exact ⟨i, j, hij, e, d, hd⟩
    · exact (c3 hj hk).elim
  fin_cases i
  · exact lab 0 1 2 (by decide) (by decide) (by decide) hi rfl
  · exact lab 1 0 2 (by decide) (by decide) (by decide) hi (by ring)
  · exact lab 2 0 1 (by decide) (by decide) (by decide) hi (by ring)

end BridgePlan.Windows.Remote
