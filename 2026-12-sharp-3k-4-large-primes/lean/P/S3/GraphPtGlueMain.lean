import P.S3.GraphPtGlueCont
import P.S3.GraphPtGlueAlg
import P.S3.GraphPtGlueChart

/-!
# S3/GraphPtGlueMain — the glue of the seed: `SeedSelAt → PolarIdent → RootSeedB`

**`seedGlue_of`**: `SeedGlue MM S3 ED sℓ` under the inputs `HolFDeriv`, `BranchValExists`, `∀ s, 1 ≤ ED.d s`,
`SeedFacts` (one bundle ball with the facts of B3.5, per chart), `ChartNearZero` (per chart), `RGeneric`.

Proof. Base point: the point of `SeedFacts`. The bundle map is not contained in a hypersurface (`chart_dom`), so
it is Zariski dense near every bundle point (`dense_of_dom`); `SeedSelAt` gives a ball `r`. Fix `Y` and the polar
field `Y*` of `PolarIdent`. For `c ∈ ℕ` let `u_c` be the index selected for `Y + c Y*`; infinitely many `c` have
the same `u₀`; take `n + 1` of them (`S`), `O = orbit(u₀)`. At a point of the ball where the denominators of the
`n + 1` presentations and the polynomial of `BranchValExists` do not vanish, branch values `Lam` exist and
`∏_{u ∈ O} ((β_Y + c β_*) − (Lam_u(Y) + c Lam_u(Y*))) = 0` for the `c ∈ S`; by the pigeonhole (`two_roots`) one
`u ∈ O` has `β_Y = Lam_u(Y)` and `β_* = Lam_u(Y*)` (`gen_point`). Hence every presentation of the orbit polynomial
of `O` for `Y` and for `Y*` vanishes at `betaF` at these points, hence (`gen_all`) at EVERY bundle point with
`ν_i(w) ≠ 0`; in particular on the chart near `s = 0` (`chart_good`), where `PolarIdent` gives `u₀ ∈ orbit(sℓ)`,
i.e. `O = orbit(sℓ)`.

Not used: the continuation in `q` and the connectedness of `N ∩ {s ≠ 0}` (the spreading is done on the bundle),
`RightInvAt`, `twoK < rank ω`.
-/

open Circle Filter Topology

noncomputable section

namespace S3.GPt

open S3.O15 S3.G16

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- at a point with branch values where `n + 1` presentations for `Y + c Y*` vanish at the (linear) root, one
eigenform of `O` carries the roots of both `Y` and `Y*` -/
theorem gen_point {T : Trio m₁ m₂ m₃} (ED : EigenData T) (O : Finset (Fin ED.n)) (S : Finset ℕ)
    (hOS : O.card < S.card) (Y Ys : Idx m₁ m₂ m₃ → R) (p : ZX m₁ m₂ m₃ → ℂ)
    (Lam : Fin ED.n → Idx m₁ m₂ m₃ → ℂ) (hLam : BranchVal ED p Lam) (bf : (Idx m₁ m₂ m₃ → ℂ) → ℂ)
    (hbf : ∀ (g g' : Idx m₁ m₂ m₃ → ℂ) (c : ℂ), bf (fun a => g a + c * g' a) = bf g + c * bf g')
    (Qc : ℕ → Polynomial K) (Dc : ℕ → R) (Nc : ℕ → Polynomial R)
    (hQc : ∀ c ∈ S, (Qc c).map (algebraMap K Kb) = ∏ u ∈ O, (Polynomial.X - Polynomial.C
      (ED.lam u (toBar fun a => algebraMap _ K (Y a + MvPolynomial.C (c : ℂ) * Ys a)))))
    (hNc : ∀ c ∈ S, (Nc c).map (algebraMap _ K) = Polynomial.C (algebraMap _ K (Dc c)) * Qc c)
    (hDc : ∀ c ∈ S, MvPolynomial.eval p (Dc c) ≠ 0)
    (hroot : ∀ c ∈ S, ((Nc c).map (MvPolynomial.eval p)).eval
      (bf fun a => MvPolynomial.eval p (Y a + MvPolynomial.C (c : ℂ) * Ys a)) = 0) :
    ∃ u ∈ O, bf (fun a => MvPolynomial.eval p (Y a)) = ∑ a, Lam u a * MvPolynomial.eval p (Y a) ∧
      bf (fun a => MvPolynomial.eval p (Ys a)) = ∑ a, Lam u a * MvPolynomial.eval p (Ys a) := by
  refine two_roots O S hOS _ _ _ _ fun c hc => ?_
  have e := branchVal_orbit_eval ED O (fun a => Y a + MvPolynomial.C (c : ℂ) * Ys a) (Qc c) (hQc c hc)
    (Dc c) (Nc c) (hNc c hc) p Lam hLam (bf fun a => MvPolynomial.eval p (Y a + MvPolynomial.C (c : ℂ) * Ys a))
  rw [hroot c hc] at e
  have h3 := (mul_eq_zero.1 e).resolve_left (hDc c hc)
  have ea : (fun a => MvPolynomial.eval p (Y a + MvPolynomial.C (c : ℂ) * Ys a)) =
      fun a => MvPolynomial.eval p (Y a) + (c : ℂ) * MvPolynomial.eval p (Ys a) := by
    funext a; simp only [map_add, map_mul, MvPolynomial.eval_C]
  rw [← h3]
  refine Finset.prod_congr rfl fun u _ => ?_
  have es : ∑ a, Lam u a * MvPolynomial.eval p (Y a + MvPolynomial.C (c : ℂ) * Ys a) =
      ∑ a, Lam u a * MvPolynomial.eval p (Y a) + (c : ℂ) * ∑ a, Lam u a * MvPolynomial.eval p (Ys a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [map_add, map_mul, MvPolynomial.eval_C]; ring
  rw [es, ea, hbf]

/-- **the glue of the seed** -/
theorem seedGlue_of (hHol : HolFDeriv) (hbr : BranchValExists) (MM : MatchedMinimum m₁ m₂ m₃)
    (S3 : S3Data MM.T) (ED : EigenData MM.T) (sℓ : Fin ED.n) (hd : ∀ s, 1 ≤ ED.d s)
    (hfacts : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G → SeedFacts MM.T G)
    (hchart : ∀ G : FocalChart m₁ m₂ m₃, IsFocalChart MM.T S3.Rsp G → ChartSep G →
      ChartNearZero MM.T S3.Rsp G)
    (hrgen : RGeneric MM.T S3.Rsp) : SeedGlue MM S3 ED sℓ := by
  intro hsel hpol G hG hsep
  have hn := nonempty3_of_MM MM
  obtain ⟨t₀, v₀, w₀, r₀, hr₀, hPt, hw, hν, hB⟩ := hfacts G hG hsep
  have hch := hchart G hG hsep
  have hdom : ∀ P : R, P ≠ 0 → ∃ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v ∧ w ∈ G.Kker MM.T t v ∧
      MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) P ≠ 0 := fun P hP => chart_dom hG hch hrgen P hP
  obtain ⟨r, hr, hY⟩ := hsel G hG hsep t₀ v₀ w₀ hPt hw hν
    (fun ρ hρ => ⟨t₀, v₀, w₀, r₀, hr₀,
      ⟨by simpa using hρ, by simpa using hρ, by simpa using hρ, hPt, hw, hν⟩, hB⟩)
    (fun P hP ρ hρ => dense_of_dom hHol hn hG P (hdom P hP) hρ hPt hw hν)
  refine ⟨t₀, v₀, w₀, r, hr, hPt, hw, hν, ?_⟩
  intro t v w _ _ _ hPt' hK hν' i Y hYk Q D N hQ hN
  obtain ⟨Ys, hYs, cpol, hcpol, hpolar⟩ := hpol G hG hsep
  have hYck : ∀ c : ℕ, PolyKernelField MM.T (fun a => Y a + MvPolynomial.C (c : ℂ) * Ys a) :=
    fun c => polyKernel_add_mul hYk hYs c
  choose u hu using fun c : ℕ => hY _ (hYck c)
  obtain ⟨u₀, hinf⟩ := Finite.exists_infinite_fiber u
  obtain ⟨S, hSsub, hScard⟩ := (Set.infinite_coe_iff.1 hinf).exists_subset_card_eq (ED.n + 1)
  have hOS : (orbitFinset ED u₀).card < S.card := by
    rw [hScard]
    exact Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))
  choose Qc Dc Nc hDc hQc hNc using fun c : ℕ => presentation_exists ED hd u₀ _ (hYck c)
  obtain ⟨Dbr, hDbr, hbrv⟩ := hbr MM.T ED
  have hPne : Dbr * ∏ c ∈ S, Dc c ≠ 0 := mul_ne_zero hDbr (Finset.prod_ne_zero_iff.2 fun c _ => hDc c)
  -- the orbit of `u₀` carries the roots of `Y` and of `Y*` on the whole bundle
  have key : ∀ Z : Idx m₁ m₂ m₃ → R, (Z = Y ∨ Z = Ys) → ∀ (j : Fin 3) (Q' : Polynomial K) (D' : R)
      (N' : Polynomial R),
      Q'.map (algebraMap K Kb) = ∏ u' ∈ orbitFinset ED u₀,
        (Polynomial.X - Polynomial.C (ED.lam u' (toBar fun a => algebraMap _ K (Z a)))) →
      N'.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D') * Q' →
      ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → w ∈ G.Kker MM.T t v → G.nu t v w j ≠ 0 →
        (N'.map (MvPolynomial.eval (ptOf MM.T t (G.y t v + w)))).eval
          (betaF MM.T G t v w j fun a => MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) (Z a)) = 0 := by
    intro Z hZ j Q' D' N' hQ' hN'
    refine gen_all hHol hn hG _ (hdom _ hPne) Z N' j hr hPt hw hν ?_
    intro t v w hBN hPp
    rw [map_mul, map_prod] at hPp
    have hDbrp : MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) Dbr ≠ 0 := fun h => hPp (by rw [h, zero_mul])
    have hDcp : ∀ c ∈ S, MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) (Dc c) ≠ 0 := fun c hc h =>
      hPp (by rw [Finset.prod_eq_zero hc h, mul_zero])
    obtain ⟨Lam, hLam⟩ := hbrv _ hDbrp
    obtain ⟨u', hu'O, ha, hb⟩ := gen_point ED (orbitFinset ED u₀) S hOS Y Ys _ Lam hLam
      (betaF MM.T G t v w j) (betaF_add_mul MM.T G t v w j) Qc Dc Nc (fun c _ => hQc c) (fun c _ => hNc c)
      hDcp (fun c hc => by
        have huc : u c = u₀ := hSsub (Finset.mem_coe.2 hc)
        exact hu c t v w hBN.1 hBN.2.1 hBN.2.2.1 hBN.2.2.2.1 hBN.2.2.2.2.1 hBN.2.2.2.2.2 j (Qc c) (Dc c)
          (Nc c) (by rw [huc]; exact hQc c) (hNc c))
    have e := branchVal_orbit_eval ED (orbitFinset ED u₀) Z Q' hQ' D' N' hN' _ Lam hLam
      (betaF MM.T G t v w j fun a => MvPolynomial.eval (ptOf MM.T t (G.y t v + w)) (Z a))
    rw [← e]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hu'O ?_)
    rcases hZ with rfl | rfl
    · rw [ha, sub_self]
    · rw [hb, sub_self]
  -- the orbit of `u₀` is the orbit of `sℓ`
  obtain ⟨vt, Nn, vc, wc, βc, -, -, hvt, hvρ, hcd, hgood⟩ := chart_good hG hch hrgen cpol hcpol
  obtain ⟨Qs, Ds, Ns, hDs, hQs, hNs⟩ := presentation_exists ED hd u₀ Ys hYs
  have hu₀ : u₀ ∈ orbitFinset ED sℓ := by
    refine hpolar vt hvt hvρ Nn vc wc βc hcd u₀ Qs Ds Ns hDs hQs hNs fun q hq hs j => ?_
    obtain ⟨hνq, hpq⟩ := hgood q hq hs
    obtain ⟨hPtq, hKq, -, -⟩ := hcd.2.2.2.2.2.2.2 q hq hs
    have h := key Ys (Or.inr rfl) j Qs Ds Ns hQs hNs _ _ _ hPtq hKq (hνq j)
    rw [hpq] at h
    exact h
  have hO : orbitFinset ED u₀ = orbitFinset ED sℓ := orbitFinset_eq hu₀
  exact key Y (Or.inl rfl) i Q D N (by rw [hO]; exact hQ) hN t v w hPt' hK (hν' i)

end S3.GPt

#print axioms S3.GPt.seedGlue_of
