import P.Bridge.Finite.LNeighbour
import P.Bridge.Finite.LReproj

/-!
# Lemma L from its parts

`NoNbHyp` is the part of the proof of Lemma L with `1, m − 1 ∉ B` (w4b l.1054–1270: the cases
`l = m − 1`, (i)–(iv), and `l = m − 2`); the part with a neighbour of an endpoint in `B` is
`LD.neighbour`, with the reprojection `LD.reproj`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- **Lemma L** from Kneser, Prop Q and the case `1, m − 1 ∉ B`. -/
theorem lemmaL_of (hK : KneserRes) (hQ : PropQHyp) (hN : NoNbHyp) : LemmaL := by
  intro l m a b p A B ha hA hB h0A hlA h0B hmB hl1 hl2 hcA hcB hab hm hp hT hTp hres hdb hgcd hR hnf
  have h : LD l m a b p A B :=
    ⟨ha, hA, hB, h0A, hlA, h0B, hmB, hl1, hl2, hcA, hcB, hab, hm, hp, hT, hTp, hres, hdb, hgcd, hR⟩
  by_cases hnb : 1 ∈ B ∨ m - 1 ∈ B
  · exact absurd (h.neighbour (fun A' B' h' hr => h'.reproj hK hQ hr) hnb) hnf
  · push Not at hnb
    exact hN l m a b p A B h hnb.1 hnb.2 hnf

end BridgePlan.Finite
