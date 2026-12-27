import P.QB.Q36Count

/-!
# QB/Q36Phases2 — `Q36Phases` from simple roots and disjoint phases

`Q36Phases` (finitely many nonzero roots per phase, `Q·W/d` of them, phases disjoint) follows from
* `Q36PhaseSimple`: generically, the nonzero roots of each phase are simple (in the polynomial form `phPoly`);
* `Q36PhaseDisjoint`: generically, different phases have no common nonzero root;
with the extreme coefficients (`phase_extremes`, from `generic_low`/`generic_top`) and the count
(`phase_count`), for `Q` a multiple of the denominators of the endpoints (`exists_denom`) and large enough that
every arc has a digit. Source: `lem:w3-phases` (the exponents of `P_l` span exactly `(Q/d)𝒲(F) = QW/d`; roots
simple and distinct across phases for generic `X`).
-/

open MvPolynomial

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- **simple roots of the phases** (`lem:w3-phases`) -/
def Q36PhaseSimple : Prop := GenericInput fun QM _S3 _l Q d F x =>
  ∀ j, ∀ r ∈ nzRoots (phPoly QM.T Q d F j x), (phPoly QM.T Q d F j x).rootMultiplicity r = 1

/-- **disjoint phases** (`lem:w3-phases`) -/
def Q36PhaseDisjoint : Prop := GenericInput fun QM _S3 _l Q d F x =>
  ∀ j j' t, j ≠ j' → t ∈ phSet QM.T Q d F j x → t ∉ phSet QM.T Q d F j' x

lemma arc_len_pos (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃) : 0 < T.endOf v - T.startOf v := by
  rcases v with i | i | i
  · exact sub_pos.2 (T.A.pos i)
  · exact sub_pos.2 (T.B.pos i)
  · exact sub_pos.2 (T.C.pos i)

/-- **`Q36Phases` from simple roots and disjoint phases** -/
theorem q36Phases_of (hs : Q36PhaseSimple) (hdj : Q36PhaseDisjoint) : Q36Phases := by
  intro hQU m₁ m₂ m₃ QM S3 l hW d F hCD
  obtain ⟨q₁, Q₁, hq₁, h1⟩ := hs hQU QM S3 l hW d F hCD
  obtain ⟨q₂, Q₂, hq₂, h2⟩ := hdj hQU QM S3 l hW d F hCD
  obtain ⟨q₃, hq₃, hden⟩ := exists_denom QM.T QM.rational
  obtain ⟨hd, -, hFirr, -, hFhom, -, hwid⟩ := hCD
  obtain ⟨nF, hnF⟩ := hFhom
  have hFs : F.support.Nonempty := MvPolynomial.support_nonempty.2 hFirr.ne_zero
  set Q₄ := ∑ v : Idx m₁ m₂ m₃, ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊
  refine ⟨q₁ * q₂ * q₃, Q₁ + Q₂ + Q₄ + d, by positivity, fun Q hQ h4d hQ0 => ?_⟩
  obtain ⟨hQ12, hQ3⟩ := admissible_mul hQ
  obtain ⟨hQa, hQb⟩ := admissible_mul hQ12
  have hdQ : d ∣ Q := dvd_trans (Dvd.intro_left 4 rfl) h4d
  have hint := hden Q hQ3.2
  have hQd : 0 < Q / d := Nat.div_pos (by omega) hd
  have hle : ∀ a, plN QM.T Q (shiftN QM.T Q) a ≤ puN QM.T Q (shiftN QM.T Q) a := by
    intro a
    have h3 : ⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ ≤ Q₄ :=
      Finset.single_le_sum (f := fun v => ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h4 : (⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ : ℝ) ≤ Q := by exact_mod_cast (by omega : _ ≤ Q)
    have h5 := le_trans (Nat.le_ceil (1 / (QM.T.endOf a - QM.T.startOf a))) h4
    rw [div_le_iff₀ (arc_len_pos QM.T a)] at h5
    have hdig := exists_digit QM.T a (Q := Q) (by linarith)
    rw [fullDigits, Finset.mem_Icc] at hdig
    exact Int.toNat_le_toNat (by omega)
  refine (((h1 Q hQa h4d (by omega)).and (h2 Q hQb h4d (by omega))).and
    (Generically.forall_fintype fun j => phase_extremes QM.T hQd hle F hFs j)).mono
    fun ξ ⟨⟨hsim, hdisj⟩, hext⟩ => ?_
  have pc := fun j => phase_count QM.T hdQ hint hnF hFs j (fun a u => ξ (a, u)) (hext j).1 (hext j).2
    (hsim j)
  have hQdr : ((Q / d : ℕ) : ℝ) = Q / d := by
    rw [Nat.cast_div hdQ (by exact_mod_cast hd.ne')]
  refine ⟨fun j => (pc j).1, fun j => ?_, hdisj⟩
  rw [(pc j).2, hQdr, hwid]
  ring

end Circle.QB
