import P.Bridge.Finite.LClass
import P.Bridge.Finite.E3Half
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Kneser structure and fibre losses (used in Lemma L, steps (i), (iv) and `l = m − 2`)

* `kneser_struct`: if the reductions of `A, B` modulo `n` have sizes adding to `n`, then the reduced
  sumset has at least `n − 1` elements, or it is a proper union of classes modulo `K = n / h`
  (`h ≥ 2`) of size `n − h`, and the reductions of `A`, `B` are unions of classes with critical images.
* `shift_loss`: if `F ⊆ T` and `F + n ⊆ T`, reduction modulo `n` loses at least `|F|` points.
* `fibre_lower`, `fiber_loss`: full fibres give `2h − 1` sums in `h` residues.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

theorem gcd_of_dvd' {N l : ℤ} (hN : 0 < N) (h : N ∣ l) : (Int.gcd N l : ℤ) = N := by
  exact_mod_cast Int.gcd_eq_left hN.le h

/-- The Kneser structure. -/
theorem kneser_struct (hK : KneserRes) {n : ℤ} {A B : Finset ℤ} (hn : 0 < n) (h0A : (0 : ℤ) ∈ A)
    (h0B : (0 : ℤ) ∈ B) (hsum : ((resid A n).card : ℤ) + (resid B n).card = n) :
    n - 1 ≤ ((resid (A + B) n).card : ℤ) ∨
    ∃ hk K : ℤ, 2 ≤ hk ∧ 0 < K ∧ n = hk * K ∧ ((resid (A + B) n).card : ℤ) = n - hk ∧
      ((resid A n).card : ℤ) = hk * (resid A K).card ∧
      ((resid B n).card : ℤ) = hk * (resid B K).card ∧
      ((resid A K).card : ℤ) + (resid B K).card = K ∧ ((resid (A + B) K).card : ℤ) = K - 1 ∧
      (∀ r, 0 ≤ r → r < n → r % K ∈ resid A K → r ∈ resid A n) ∧
      (∀ r, 0 ≤ r → r < n → r % K ∈ resid B K → r ∈ resid B n) := by
  have hD : resid (resid A n + resid B n) n = resid (A + B) n := resid_add A B n
  have hAb : ∀ x ∈ resid A n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hn hx
  have hBb : ∀ x ∈ resid B n, 0 ≤ x ∧ x < n := fun x hx => resid_bd hn hx
  have h0A' : (0 : ℤ) ∈ resid A n := mem_resid.2 ⟨0, h0A, by simp⟩
  have h0B' : (0 : ℤ) ∈ resid B n := mem_resid.2 ⟨0, h0B, by simp⟩
  obtain ⟨hk, hk0, hkl, hkd0, hkcl0, hkK0⟩ := hK n (resid A n) (resid B n) hn ⟨0, h0A'⟩ ⟨0, h0B'⟩
    hAb hBb
  have hkd : hk ∣ ((resid (A + B) n).card : ℤ) := by rw [← hD]; exact hkd0
  have hkcl : ∀ z ∈ resid (A + B) n, (z + n / hk) % n ∈ resid (A + B) n := by rw [← hD]; exact hkcl0
  have hkK : ((resid A n).card : ℤ) + (resid B n).card ≤ (resid (A + B) n).card + hk := by
    rw [← hD]; exact hkK0
  by_cases hk1 : hk = 1
  · left; rw [hk1] at hkK; omega
  have hDb : ∀ z ∈ resid (A + B) n, 0 ≤ z ∧ z < n := fun z hz => resid_bd hn hz
  have hDle : ((resid (A + B) n).card : ℤ) ≤ n := by
    have := card_le_card (show resid (A + B) n ⊆ Ico 0 n from fun z hz => mem_Ico.2 (hDb z hz))
    rw [Int.card_Ico] at this; omega
  by_cases hfull : ((resid (A + B) n).card : ℤ) = n
  · left; omega
  right
  obtain ⟨N, hN⟩ := hkl
  have hNpos : 0 < N := by
    rcases lt_trichotomy N 0 with h' | h' | h'
    · nlinarith
    · rw [h'] at hN; omega
    · exact h'
  have hlN : n / hk = N := by rw [hN]; exact Int.mul_ediv_cancel_left _ (by omega)
  have hNl : N ∣ n := ⟨hk, by rw [hN]; ring⟩
  rw [hlN] at hkcl
  have hDc : ((resid (A + B) n).card : ℤ) = n - hk := by
    obtain ⟨j, hj⟩ := hkd
    have h1 : hk * (N - 1) ≤ hk * j := by rw [← hj]; nlinarith
    have h2 : hk * j < hk * N := by rw [← hj, ← hN]; omega
    have h3 : N - 1 ≤ j := le_of_mul_le_mul_left h1 hk0
    have h4 : j < N := lt_of_mul_lt_mul_left h2 hk0.le
    rw [hj, show j = N - 1 by omega, hN]; ring
  have hU : resid (resid A n) N = resid A N := resid_resid A hNl
  have hV : resid (resid B n) N = resid B N := resid_resid B hNl
  have hW : resid (resid A N + resid B N) N = resid (A + B) N := resid_add A B N
  have hWD : resid (resid (A + B) n) N = resid (A + B) N := resid_resid (A + B) hNl
  have hUb : ∀ x ∈ resid A N, 0 ≤ x ∧ x < N := fun x hx => resid_bd hNpos hx
  have hVb : ∀ x ∈ resid B N, 0 ≤ x ∧ x < N := fun x hx => resid_bd hNpos hx
  have h0U : (0 : ℤ) ∈ resid A N := mem_resid.2 ⟨0, h0A, by simp⟩
  have h0V : (0 : ℤ) ∈ resid B N := mem_resid.2 ⟨0, h0B, by simp⟩
  have hpre := closed_preimage hNpos hn hNl hDb hkcl
  have hDW : ((resid (A + B) n).card : ℤ) = hk * (resid (A + B) N).card := by
    have hcl' : ∀ i : ℤ, ∀ v ∈ resid (A + B) n, (v + i * N) % n ∈ resid (A + B) n := by
      have := closed_gcd (L := resid (A + B) n) (m := n) (d := N) hn hDb hkcl
      rwa [gcd_of_dvd' hNpos hNl] at this
    have hcc := card_closed hNpos hNl hn hDb hcl'
    rw [show n / N = hk by rw [hN]; exact Int.mul_ediv_cancel _ hNpos.ne'] at hcc
    have hfeq : (resid (A + B) n).filter (· < N) = resid (A + B) N := by
      ext s
      constructor
      · intro hs
        obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
        have := hDb s hs1
        rw [← hWD]; exact mem_resid.2 ⟨s, hs1, Int.emod_eq_of_lt this.1 hs2⟩
      · intro hs
        have hsb := resid_bd hNpos hs
        refine mem_filter.2 ⟨hpre s hsb.1 (by nlinarith) ?_, hsb.2⟩
        rw [Int.emod_eq_of_lt hsb.1 hsb.2, hWD]; exact hs
    rw [hcc, hfeq]
  have hWc : ((resid (A + B) N).card : ℤ) = N - 1 := by
    have : hk * ((resid (A + B) N).card : ℤ) = hk * (N - 1) := by rw [← hDW, hDc, hN]; ring
    exact mul_left_cancel₀ hk0.ne' this
  obtain ⟨hk3, hk30, hk3N, -, hk3cl0, hk3K0⟩ := hK N (resid A N) (resid B N) hNpos ⟨0, h0U⟩
    ⟨0, h0V⟩ hUb hVb
  have hk3cl : ∀ z ∈ resid (A + B) N, (z + N / hk3) % N ∈ resid (A + B) N := by
    rw [← hW]; exact hk3cl0
  have hk3K : ((resid A N).card : ℤ) + (resid B N).card ≤ (resid (A + B) N).card + hk3 := by
    rw [← hW]; exact hk3K0
  have hk31 : hk3 = 1 := by
    by_contra hne
    obtain ⟨g, hg⟩ := hk3N
    have hgpos : 0 < g := by
      rcases lt_trichotomy g 0 with h' | h' | h'
      · nlinarith
      · rw [h'] at hg; omega
      · exact h'
    have hNg : N / hk3 = g := by rw [hg]; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hNg] at hk3cl
    have hgl : g ∣ n := ⟨hk3 * hk, by rw [hN, hg]; ring⟩
    have hclg : ∀ z ∈ resid (A + B) n, (z + g) % n ∈ resid (A + B) n := by
      intro z hz
      apply hpre _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hn)
      rw [Int.emod_emod_of_dvd _ hNl, hWD]
      have := hk3cl (z % N) (by rw [← hWD]; exact mem_resid.2 ⟨z, hz, rfl⟩)
      rwa [emod_add_emod'] at this
    have hcl' : ∀ i : ℤ, ∀ v ∈ resid (A + B) n, (v + i * g) % n ∈ resid (A + B) n := by
      have := closed_gcd (L := resid (A + B) n) (m := n) (d := g) hn hDb hclg
      rwa [gcd_of_dvd' hgpos hgl] at this
    have hcc := card_closed hgpos hgl hn hDb hcl'
    have hlg : n / g = hk * hk3 := by
      rw [hN, hg, show hk * (hk3 * g) = (hk * hk3) * g by ring]
      exact Int.mul_ediv_cancel _ hgpos.ne'
    rw [hlg, hDc, hN, hg] at hcc
    have : hk3 ∣ 1 := by
      have e1 : hk * (hk3 * g) - hk = hk * (hk3 * g - 1) := by ring
      rw [e1, mul_assoc] at hcc
      have e2 := mul_left_cancel₀ hk0.ne' hcc
      have : hk3 ∣ hk3 * g - 1 := ⟨_, e2⟩
      have := dvd_sub (dvd_mul_right hk3 g) this
      simpa using this
    have := Int.le_of_dvd one_pos this
    omega
  rw [hk31] at hk3K
  have hfA := card_le_hk_mul (resid A n) N hk n hNpos hk0 (by rw [hN]; ring) hAb
  have hfB := card_le_hk_mul (resid B n) N hk n hNpos hk0 (by rw [hN]; ring) hBb
  rw [hU] at hfA; rw [hV] at hfB
  have hsum' : ((resid A N).card : ℤ) + (resid B N).card = N := by nlinarith
  have hAeq : ((resid A n).card : ℤ) = hk * (resid A N).card := by nlinarith
  have hBeq : ((resid B n).card : ℤ) = hk * (resid B N).card := by nlinarith
  have hAfull := full_classes hNpos hk0 (by rw [hN]; ring) hAb (by rw [hU]; exact hAeq)
  have hBfull := full_classes hNpos hk0 (by rw [hN]; ring) hBb (by rw [hV]; exact hBeq)
  rw [hU] at hAfull; rw [hV] at hBfull
  exact ⟨hk, N, by omega, hNpos, hN, hDc, hAeq, hBeq, hsum', hWc, hAfull, hBfull⟩

/-- Reduction modulo `n` loses at least `|F|` points if `F ⊆ T` and `F + n ⊆ T`. -/
theorem shift_loss (T F : Finset ℤ) (n : ℤ) (hn : 0 < n) (hF : F ⊆ T) (hFn : ∀ z ∈ F, z + n ∈ T) :
    ((resid T n).card : ℤ) + F.card ≤ T.card := by
  set R := T.filter (fun t => ∀ t' ∈ T, t' % n = t % n → t ≤ t')
  have hR : (resid T n).card ≤ R.card := by
    have hsub : resid T n ⊆ R.image (· % n) := by
      intro s hs
      obtain ⟨t, ht, e⟩ := mem_resid.1 hs
      have hne : (T.filter (fun t' => t' % n = s)).Nonempty := ⟨t, mem_filter.2 ⟨ht, e⟩⟩
      have hm := (T.filter (fun t' => t' % n = s)).min'_mem hne
      obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
      refine mem_image.2 ⟨_, mem_filter.2 ⟨hm1, fun t' ht' e' =>
        min'_le _ _ (mem_filter.2 ⟨ht', by rw [e', hm2]⟩)⟩, hm2⟩
    exact le_trans (card_le_card hsub) card_image_le
  have hdisj : Disjoint R (F.image (· + n)) := by
    rw [disjoint_left]
    intro t htR htF
    obtain ⟨z, hz, rfl⟩ := mem_image.1 htF
    have := (mem_filter.1 htR).2 z (hF hz) (by rw [Int.add_emod_right])
    omega
  have hsub : R ∪ F.image (· + n) ⊆ T := union_subset (filter_subset _ _) (fun t ht => by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 ht; exact hFn z hz)
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective n)] at this
  have : (resid T n).card + F.card ≤ T.card := by omega
  exact_mod_cast this

/-- A full class of `A mod n` has at least `hk` integer representatives in `A`. -/
theorem fibre_lower (A : Finset ℤ) {n K hk X : ℤ} (hK0 : 0 < K) (hk0 : 0 < hk) (hn : n = hk * K)
    (hX : 0 ≤ X ∧ X < K) (hfull : ∀ r, 0 ≤ r → r < n → r % K = X → r ∈ resid A n) :
    hk ≤ ((A.filter (fun x => x % K = X)).card : ℤ) := by
  have hKn : K ∣ n := ⟨hk, by rw [hn]; ring⟩
  have hsub : (Ico 0 n).filter (fun r => r % K = X) ⊆ (A.filter (fun x => x % K = X)).image (· % n) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨hr0, hrl⟩ := mem_Ico.1 hr1
    obtain ⟨x', hx', e⟩ := mem_resid.1 (hfull r hr0 hrl hr2)
    exact mem_image.2 ⟨x', mem_filter.2 ⟨hx', by rw [← Int.emod_emod_of_dvd x' hKn, e, hr2]⟩, e⟩
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := A.filter (fun x => x % K = X)) (f := (· % n))
  have h3 := card_class (l := n) (c := X) hK0 hk0 (by rw [hn]; ring) hX.1 hX.2
  omega

/-- Two full classes give at least `2hk − 1` sums in their sum class. -/
theorem sum_fibre (A B : Finset ℤ) {n K hk X Y : ℤ} (hK0 : 0 < K) (hk0 : 0 < hk) (hn : n = hk * K)
    (hX : 0 ≤ X ∧ X < K) (hY : 0 ≤ Y ∧ Y < K)
    (hAf : ∀ r, 0 ≤ r → r < n → r % K = X → r ∈ resid A n)
    (hBf : ∀ r, 0 ≤ r → r < n → r % K = Y → r ∈ resid B n) :
    2 * hk - 1 ≤ (((A + B).filter (fun t => t % K = (X + Y) % K)).card : ℤ) := by
  have h1 := fibre_lower A hK0 hk0 hn hX hAf
  have h2 := fibre_lower B hK0 hk0 hn hY hBf
  have hne1 : (A.filter (fun x => x % K = X)).Nonempty := card_pos.1 (by omega)
  have hne2 : (B.filter (fun y => y % K = Y)).Nonempty := card_pos.1 (by omega)
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
  have hsub : A.filter (fun x => x % K = X) + B.filter (fun y => y % K = Y) ⊆
      (A + B).filter (fun t => t % K = (X + Y) % K) := by
    intro t ht
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 ht
    obtain ⟨hx'1, hx'2⟩ := mem_filter.1 hx'
    obtain ⟨hy'1, hy'2⟩ := mem_filter.1 hy'
    exact mem_filter.2 ⟨add_mem_add hx'1 hy'1, by rw [Int.add_emod, hx'2, hy'2]⟩
  have := card_le_card hsub
  have hc1 : 1 ≤ (A.filter (fun x => x % K = X)).card := card_pos.2 hne1
  omega

/-- The fibre loss count: classes `Λ` with two representatives, classes `C` (modulo `K ∣ n`,
disjoint from `Λ`) with `2hk − 1` points each. -/
theorem fiber_loss (T : Finset ℤ) {n K hk : ℤ} (hK0 : 0 < K) (hk0 : 0 < hk) (hn : n = hk * K)
    (Λ C : Finset ℤ) (hΛ : ∀ s ∈ Λ, 2 ≤ (fib T n s).card) (hCb : ∀ c ∈ C, 0 ≤ c ∧ c < K)
    (hdisj : ∀ s ∈ Λ, s % K ∉ C)
    (hCT : ∀ c ∈ C, 2 * hk - 1 ≤ ((T.filter (fun t => t % K = c)).card : ℤ)) :
    (Λ.card : ℤ) + C.card * (hk - 1) ≤ T.card - (resid T n).card := by
  have hKn : K ∣ n := ⟨hk, by rw [hn]; ring⟩
  have hnpos : 0 < n := by rw [hn]; positivity
  have hT1 : 2 * (Λ.card : ℤ) ≤ ((T.filter (fun t => t % n ∈ Λ)).card : ℤ) := by
    have e := card_eq_sum_card_fiberwise (s := T.filter (fun t => t % n ∈ Λ))
      (t := Λ) (f := fun t => t % n) (fun t ht => (mem_filter.1 ht).2)
    have hle : ∑ s ∈ Λ, 2 ≤ ∑ s ∈ Λ, ((T.filter (fun t => t % n ∈ Λ)).filter (fun t => t % n = s)).card := by
      apply sum_le_sum
      intro s hs
      have e2 : (T.filter (fun t => t % n ∈ Λ)).filter (fun t => t % n = s) = fib T n s := by
        ext t; simp only [mem_filter, fib]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hs⟩, h2⟩
      rw [e2]; exact hΛ s hs
    rw [sum_const, smul_eq_mul, ← e] at hle
    push_cast at hle ⊢; omega
  have hT2 : (C.card : ℤ) * (2 * hk - 1) ≤ ((T.filter (fun t => t % K ∈ C)).card : ℤ) := by
    have e := card_eq_sum_card_fiberwise (s := T.filter (fun t => t % K ∈ C))
      (t := C) (f := fun t => t % K) (fun t ht => (mem_filter.1 ht).2)
    have hle : ∑ c ∈ C, (2 * hk - 1) ≤ ∑ c ∈ C,
        (((T.filter (fun t => t % K ∈ C)).filter (fun t => t % K = c)).card : ℤ) := by
      apply sum_le_sum
      intro c hc
      have e2 : (T.filter (fun t => t % K ∈ C)).filter (fun t => t % K = c) =
          T.filter (fun t => t % K = c) := by
        ext t; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hc⟩, h2⟩
      rw [e2]; exact hCT c hc
    rw [sum_const, nsmul_eq_mul] at hle
    rw [e]; push_cast; linarith
  set T3 := T.filter (fun t => t % n ∉ Λ ∧ t % K ∉ C)
  have hsplit : (T.card : ℤ) = (T.filter (fun t => t % n ∈ Λ)).card +
      (T.filter (fun t => t % K ∈ C)).card + T3.card := by
    have e1 := card_filter_add_card_filter_not (s := T) (p := fun t => t % n ∈ Λ)
    have e2 := card_filter_add_card_filter_not (s := T.filter (fun t => t % n ∉ Λ))
      (p := fun t => t % K ∈ C)
    have e3 : (T.filter (fun t => t % n ∉ Λ)).filter (fun t => t % K ∈ C) =
        T.filter (fun t => t % K ∈ C) := by
      ext t; simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun hb => hdisj _ hb ?_⟩, h2⟩
        rwa [Int.emod_emod_of_dvd t hKn]
    have e4 : (T.filter (fun t => t % n ∉ Λ)).filter (fun t => ¬ t % K ∈ C) = T3 := by
      ext t; simp only [mem_filter, T3]; tauto
    rw [e3, e4] at e2
    push_cast; omega
  set R2 := (Ico 0 n).filter (fun r => r % K ∈ C)
  have hR2 : (R2.card : ℤ) = hk * C.card := by
    have e := card_eq_sum_card_fiberwise (s := R2) (t := C) (f := fun r => r % K)
      (fun r hr => (mem_filter.1 hr).2)
    have : ∀ c ∈ C, (R2.filter (fun r => r % K = c)).card = hk.toNat := by
      intro c hc
      have hcb := hCb c hc
      have e2 : R2.filter (fun r => r % K = c) = (Ico 0 n).filter (fun r => r % K = c) := by
        ext r; simp only [R2, mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hc⟩, h2⟩
      rw [e2]
      have := card_class (l := n) hK0 hk0 (by rw [hn]; ring) hcb.1 hcb.2
      omega
    rw [e, sum_congr rfl this, sum_const, smul_eq_mul]
    push_cast; rw [Int.toNat_of_nonneg hk0.le]; ring
  have hΛsub : Λ ⊆ resid T n := by
    intro s hs
    have := hΛ s hs
    obtain ⟨t, ht⟩ : (fib T n s).Nonempty := card_pos.1 (by omega)
    exact mem_resid.2 ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  have hDsub : resid T n ⊆ Λ ∪ R2 ∪ resid T3 n := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_resid.1 hs
    by_cases h1 : t % n ∈ Λ
    · exact mem_union_left _ (mem_union_left _ h1)
    · by_cases h2 : t % K ∈ C
      · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _
          (by omega), Int.emod_lt_of_pos _ hnpos⟩, ?_⟩))
        rw [Int.emod_emod_of_dvd t hKn]; exact h2
      · exact mem_union_right _ (mem_resid.2 ⟨t, mem_filter.2 ⟨ht, h1, h2⟩, rfl⟩)
  have hD3 : ((resid T n).card : ℤ) ≤ Λ.card + R2.card + (resid T3 n).card := by
    have h1 := card_le_card hDsub
    have h2 := card_union_le (Λ ∪ R2) (resid T3 n)
    have h3 := card_union_le Λ R2
    have : (resid T n).card ≤ Λ.card + R2.card + (resid T3 n).card := by omega
    exact_mod_cast this
  have hr3 : ((resid T3 n).card : ℤ) ≤ T3.card := by exact_mod_cast card_image_le
  have e5 : (C.card : ℤ) * (2 * hk - 1) = 2 * (hk * C.card) - C.card := by ring
  rw [e5] at hT2
  nlinarith

end BridgePlan.Finite
