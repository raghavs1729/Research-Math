import P.Bridge.Finite.LTS2
import P.Bridge.Finite.LTS3

/-!
# The two-singletons lemma (assembly)

`twoSing_proof` derives `TwoSingHyp` from Kneser's theorem alone, by the four cases
according to which of `α, β` lie in `K + K` (mod `n`): `ts_closed`, `ts_one` (twice,
the second time with the roles of the two sets exchanged) and `ts_two`.
-/

namespace BridgePlan.Finite

open Finset
open scoped Pointwise

theorem twoSing_proof (hK : KneserRes) : TwoSingHyp := by
  intro n α β K hn hKb hα0 hαn hβ0 hβn h0K hαK hβK hαβ huq hcard h2K
  have hmem : ∀ x ∈ K, ∀ y ∈ K, (x + y) % n ∈ resid (K + K) n :=
    fun x hx y hy => mem_resid.2 ⟨x + y, add_mem_add hx hy, rfl⟩
  by_cases ha : α ∈ resid (K + K) n
  · by_cases hb : β ∈ resid (K + K) n
    · exact ts_two hK hn hKb h0K hαK hβK ⟨hα0, hαn⟩ ⟨hβ0, hβn⟩ hαβ huq hcard h2K ha hb
    · refine ts_one hK hn hKb h0K hαK hβK ⟨hα0, hαn⟩ ⟨hβ0, hβn⟩ hαβ huq hcard ?_ ha
      intro x hx y hy
      have h := h2K x hx y hy
      rw [mem_insert, mem_insert] at h
      rcases h with h | h | h
      · rw [h]; exact mem_insert_self _ _
      · exact absurd (h ▸ hmem x hx y hy) hb
      · exact mem_insert_of_mem h
  · by_cases hb : β ∈ resid (K + K) n
    · have huq' : UniqRep n (insert β K) (insert α K) β α := by
        intro x' hx' y' hy' e
        have := huq y' hy' x' hx' (by rw [add_comm y' x', add_comm α β]; exact e)
        exact ⟨this.2, this.1⟩
      have hcard' : ((resid (insert β K + insert α K) n).card : ℤ) = 2 * K.card + 1 := by
        rw [add_comm]; exact hcard
      refine resHeight_swapC (ts_one hK hn hKb h0K hβK hαK ⟨hβ0, hβn⟩ ⟨hα0, hαn⟩ hαβ.symm huq'
        hcard' ?_ hb)
      intro x hx y hy
      have h := h2K x hx y hy
      rw [mem_insert, mem_insert] at h
      rcases h with h | h | h
      · exact absurd (h ▸ hmem x hx y hy) ha
      · rw [h]; exact mem_insert_self _ _
      · exact mem_insert_of_mem h
    · refine ts_closed hn hKb h0K hαK hβK ⟨hα0, hαn⟩ ⟨hβ0, hβn⟩ huq ?_
      intro x hx y hy
      have h := h2K x hx y hy
      rw [mem_insert, mem_insert] at h
      rcases h with h | h | h
      · exact absurd (h ▸ hmem x hx y hy) ha
      · exact absurd (h ▸ hmem x hx y hy) hb
      · exact h

end BridgePlan.Finite
