-- ===== SparseNum =====

/-!
# ENDPOINT (E6), I7: numeric shell of one sparse end (ENDPOINT l.85–97, TIPS (4), (5))

Pure integer consequences of the counted quantities (the counting is in `Endpoint3`): with index `h ≥ 3`
the summed charges are impossible (`index_two`); with `h = 2` the parity input closes the case
(`one_sparse`).
-/

namespace BridgePlan.HalfA.SparseNum


/-- W is the largest excess diameter. T is the sum of the three excesses.
η counts points of the sparse ends lost when the cut is halved. -/
structure Window (W T η : Int) : Prop where
  width : 3 ≤ W
  size : W + 3 ≤ T
  baseline : 7 ≤ T
  tail : 0 ≤ η ∧ 100*η ≤ W

/-- The H quantities count missing positions. The n quantities are sums
of low and high counts. Adding all three reflection inequalities cancels
the individual endpoint counts. -/
theorem both_sparse {W T η E F G n m k H I J : Int}
    (window : Window W T η) (excess : E+F+G = T)
    (charges : E ≤ m+k-I-J ∧ F ≤ n+k-H-J ∧ G ≤ n+m-H-I)
    (holes : n+m-2-2*η ≤ 2*J ∧ n+k-2-2*η ≤ 2*I ∧ m+k-2-2*η ≤ 2*H) :
    False := by
  cases window
  omega

/-- One sparse end. In order X, Y, Z the overfills of the *opposite*
pairs are d, f, g. H, I, J count high holes forced by the opposite
pairs. The terms u, v, w count upper deficits through N and i, j, k
count their tails in (N/2,N]. h is the index at the dense end. -/
structure Sparse where
  W : Int
  T : Int
  η : Int
  U : Int
  e : Int
  h : Int
  d : Int
  f : Int
  g : Int
  E : Int
  F : Int
  G : Int
  u : Int
  v : Int
  w : Int
  i : Int
  j : Int
  k : Int
  H : Int
  I : Int
  J : Int
  window : Window W T η
  index : 2 ≤ h
  nonneg : 0 ≤ d ∧ 0 ≤ f ∧ 0 ≤ g
  sizes : 0 ≤ e ∧ e % 2 = 0
  tied : e = 0 → 2 ≤ d ∧ 2 ≤ f ∧ 2 ≤ g
  total : d+f+g = 2*T-9-e
  pair : f+g ≤ T+E-6 ∧ d+g ≤ T+F-6 ∧ d+f ≤ T+G-6
  excess : E+F+G = T
  counts : u+v+w = U
  tails : i+j+k = η ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k
  candidates : E ≤ v+w ∧ F ≤ u+w ∧ G ≤ u+v
  holes : v-j+w-k-1 ≤ H ∧ u-i+w-k-1 ≤ I ∧ u-i+v-j-1 ≤ J
  charges : E ≤ 2+f/h+g/h+v+w-I-J ∧ F ≤ 2+d/h+g/h+u+w-H-J ∧
            G ≤ 2+d/h+f/h+u+v-H-I

namespace Sparse

def L (s : Sparse) := 2*s.U-s.T
def M (s : Sparse) := s.d%2+s.f%2+s.g%2

/-- With index two one may label the sides so the unique odd overfill,
if present, is f. In that case every deficit on X or Z loses one
candidate by parity. At least one is positive by the collision condition.
If all overfills are odd, b counts even deficits through N, including
all three zeros, and each loses two candidates. x,z count odd deficits
through N/2 on X,Z. Odd-odd sums and odd-zero sums are disjoint. -/
structure Parity (s : Sparse) where
  b : Int
  x : Int
  z : Int
  single : s.M = 1 → 3 ≤ s.u+s.w ∧ s.u+s.w ≤ s.L
  zeros : s.M = 3 → 3 ≤ b ∧ 2*b ≤ s.L
  odd : s.M = 3 → s.u-s.i-b ≤ x ∧ s.w-s.k-b ≤ z ∧
        s.u-s.i+s.w-s.k-b ≤ x+z
  disjoint : s.M = 3 → 0 < x → 0 < z → x+z-1+x ≤ s.I

theorem losses (s : Sparse) : 0 ≤ s.L := by
  unfold L
  have := s.candidates
  have := s.counts
  have := s.excess
  omega

/-- Summed charge including any improvement in the lower bound on I. -/
theorem budget (s : Sparse) {bonus : Int}
    (improve : s.u-s.i+s.w-s.k-1+bonus ≤ s.I) :
    s.L + 2*bonus ≤ 12-2*s.T+2*(s.d/s.h+s.f/s.h+s.g/s.h)+4*s.η := by
  unfold L
  have := s.charges
  have := s.holes
  have := s.tails
  have := s.counts
  have := s.excess
  omega

theorem floor_three {a h : Int} (ha : 0 ≤ a) (hh : 3 ≤ h) :
    3*(a/h) ≤ a ∧ (2 ≤ a → a/h ≤ a-2) := by
  have z := Int.ediv_nonneg ha (show 0 ≤ h by omega)
  have h₁ := Int.emod_add_mul_ediv a h
  have h₂ := Int.emod_nonneg a (show h ≠ 0 by omega)
  have h₃ := Int.mul_le_mul_of_nonneg_right hh z
  omega

theorem index_two (s : Sparse) : s.h = 2 := by
  have h₀ := s.index
  by_cases hh : 3 ≤ s.h
  · obtain ⟨a,b,c⟩ := s.nonneg
    obtain ⟨ad,ad'⟩ := floor_three a hh
    obtain ⟨af,af'⟩ := floor_three b hh
    obtain ⟨ag,ag'⟩ := floor_three c hh
    have bd := s.budget (bonus := 0) (by simpa using s.holes.2.1)
    have := s.losses
    unfold L at *
    have := s.total
    have := s.sizes
    have := s.window.tail
    have := s.window.size
    have := s.window.baseline
    by_cases h : s.e = 0
    · obtain ⟨d,f,g⟩ := s.tied h
      have := ad' d
      have := af' f
      have := ag' g
      omega
    · omega
  · omega

theorem odd_count (s : Sparse) : s.M = 1 ∨ s.M = 3 := by
  unfold M
  have := s.total
  have := s.sizes
  omega

theorem binary_budget (s : Sparse) {bonus : Int}
    (improve : s.u-s.i+s.w-s.k-1+bonus ≤ s.I) :
    s.L + 2*bonus ≤ 3-s.e-s.M+4*s.η := by
  have hb := s.budget improve
  rw [s.index_two] at hb
  unfold M
  have := s.total
  omega

theorem per_side {u v w f g E I J i j k T U L η : Int}
    (hc : E ≤ 2+f/2+g/2+v+w-I-J)
    (holes : u-i+w-k-1 ≤ I ∧ u-i+v-j-1 ≤ J)
    (pair : f+g ≤ T+E-6) (tails : i+j+k = η ∧ 0 ≤ j ∧ 0 ≤ k)
    (lower : U-u-L ≤ E) :
    3*u ≤ 2+T-U+L+4*η := by omega

theorem all_sides (s : Sparse) :
    3*s.u ≤ 2+s.T-s.U+s.L+4*s.η ∧
    3*s.v ≤ 2+s.T-s.U+s.L+4*s.η ∧
    3*s.w ≤ 2+s.T-s.U+s.L+4*s.η := by
  have ch := s.charges
  rw [s.index_two] at ch
  have := s.candidates
  have := s.holes
  have := s.counts
  have := s.excess
  have := s.tails
  have := s.pair
  exact ⟨per_side (i := s.i) (j := s.j) (k := s.k) ch.1 (by omega) (by omega) (by omega) (by unfold L; omega),
    per_side (i := s.j) (j := s.i) (k := s.k) ch.2.1 (by omega) (by omega) (by omega) (by unfold L; omega),
    per_side (i := s.k) (j := s.i) (k := s.j) ch.2.2 (by omega) (by omega) (by omega) (by unfold L; omega)⟩

theorem odd_lower {W T U η L u v w : Int} (h : Window W T η)
    (positive : 0 < η) (low : 0 ≤ L)
    (hl : L = 2*U-T) (hu : u+v+w = U)
    (vbound : 3*v ≤ 2+T-U+L+4*η)
    (wbound : 3*w ≤ 2+T-U+L+4*η) :
    W ≤ 10*u := by
  cases h
  omega

theorem one_sparse (s : Sparse) (input : s.h = 2 → Parity s) : False := by
  let p := input s.index_two
  have upper := s.binary_budget (bonus := 0) (by simpa using s.holes.2.1)
  have he := s.sizes.1
  have hl : s.L = 2*s.U-s.T := rfl
  have hl₀ := s.losses
  have wt := s.window.tail
  have ws := s.window.size
  obtain ⟨hu,hv,hw⟩ := s.all_sides
  rcases s.odd_count with odd | odd
  · have := p.single odd
    have := s.counts
    omega
  · have ev := p.zeros odd
    have hη : 0 < s.η := by omega
    have hx := odd_lower s.window hη hl₀ hl s.counts hv hw
    have hz := odd_lower (u := s.w) (v := s.u) (w := s.v)
      s.window hη hl₀ hl (by have := s.counts; omega) hu hv
    have := s.tails
    have := p.odd odd
    have := p.disjoint odd (by omega) (by omega)
    have bonus := s.binary_budget (bonus := p.x-p.b) (by omega)
    omega

end Sparse

/-! Selecting the common scale. The discarded scales are counted with
multiplicity, so the list bound requires no disjointness between causes. -/

def scale (W : Int) (t : Nat) := ((2 ^ t : Nat) : Int) * W

namespace Sparse

/-- The `h = 2` parity counts in the form they are derived (`Endpoint5`): for a single odd overfill the two
sides whose two parity tests disagree lose every deficit (ENDPOINT l.97 "If `M = 1` …"); for three odd
overfills the even deficits (`b`, all three zeros among them) lose two candidates each, `x`, `z` count odd
deficits through the halved cut on `X`, `Z`, and odd-odd and odd-zero sums are disjoint. -/
structure Parity2 (s : Sparse) where
  b : Int
  x : Int
  z : Int
  single : s.M = 1 → (s.d % 2 = 1 → s.v + s.w ≤ s.L) ∧ (s.f % 2 = 1 → s.u + s.w ≤ s.L) ∧
    (s.g % 2 = 1 → s.u + s.v ≤ s.L)
  zeros : s.M = 3 → 3 ≤ b ∧ 2 * b ≤ s.L
  odd : s.M = 3 → s.u - s.i - b ≤ x ∧ s.w - s.k - b ≤ z ∧ s.u - s.i + s.w - s.k - b ≤ x + z
  disjoint : s.M = 3 → 0 < x → 0 < z → x + z - 1 + x ≤ s.I

/-- **One sparse end** (ENDPOINT l.85–97) from `Parity2`. -/
theorem one_sparse2 (s : Sparse) (input : s.h = 2 → Parity2 s) : False := by
  let p := input s.index_two
  have upper := s.binary_budget (bonus := 0) (by simpa using s.holes.2.1)
  have he := s.sizes.1
  have hl : s.L = 2*s.U-s.T := rfl
  have hl₀ := s.losses
  have wt := s.window.tail
  have ws := s.window.size
  have wb := s.window.baseline
  have hc := s.counts
  obtain ⟨hu,hv,hw⟩ := s.all_sides
  rcases s.odd_count with odd | odd
  · obtain ⟨sd, sf, sg⟩ := p.single odd
    have hM : s.M = s.d % 2 + s.f % 2 + s.g % 2 := rfl
    by_cases h1 : s.d % 2 = 1
    · have := sd h1; omega
    · by_cases h2 : s.f % 2 = 1
      · have := sf h2; omega
      · have := sg (by omega); omega
  · have ev := p.zeros odd
    have hη : 0 < s.η := by omega
    have hx := odd_lower s.window hη hl₀ hl s.counts hv hw
    have hz := odd_lower (u := s.w) (v := s.u) (w := s.v)
      s.window hη hl₀ hl (by have := s.counts; omega) hu hv
    have := s.tails
    have := p.odd odd
    have := p.disjoint odd (by omega) (by omega)
    have bonus := s.binary_budget (bonus := p.x-p.b) (by omega)
    omega

end Sparse

/-- `one_sparse2` with all quantities as plain integers (no structure literal at the call site). -/
theorem one_sparse_flat {W T η U e h d f g E F G u v w i j k H I J b x z : Int}
    (window : Window W T η) (index : 2 ≤ h) (nonneg : 0 ≤ d ∧ 0 ≤ f ∧ 0 ≤ g)
    (sizes : 0 ≤ e ∧ e % 2 = 0) (tied : e = 0 → 2 ≤ d ∧ 2 ≤ f ∧ 2 ≤ g) (total : d+f+g = 2*T-9-e)
    (pair : f+g ≤ T+E-6 ∧ d+g ≤ T+F-6 ∧ d+f ≤ T+G-6) (excess : E+F+G = T) (counts : u+v+w = U)
    (tails : i+j+k = η ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k)
    (candidates : E ≤ v+w ∧ F ≤ u+w ∧ G ≤ u+v)
    (holes : v-j+w-k-1 ≤ H ∧ u-i+w-k-1 ≤ I ∧ u-i+v-j-1 ≤ J)
    (charges : E ≤ 2+f/h+g/h+v+w-I-J ∧ F ≤ 2+d/h+g/h+u+w-H-J ∧ G ≤ 2+d/h+f/h+u+v-H-I)
    (single : h = 2 → d%2+f%2+g%2 = 1 → (d % 2 = 1 → v + w ≤ 2*U-T) ∧ (f % 2 = 1 → u + w ≤ 2*U-T) ∧
      (g % 2 = 1 → u + v ≤ 2*U-T))
    (zeros : h = 2 → d%2+f%2+g%2 = 3 → 3 ≤ b ∧ 2 * b ≤ 2*U-T)
    (odd : h = 2 → d%2+f%2+g%2 = 3 → u - i - b ≤ x ∧ w - k - b ≤ z ∧ u - i + w - k - b ≤ x + z)
    (disjoint : h = 2 → d%2+f%2+g%2 = 3 → 0 < x → 0 < z → x + z - 1 + x ≤ I) : False :=
  Sparse.one_sparse2
    { W := W, T := T, η := η, U := U, e := e, h := h, d := d, f := f, g := g, E := E, F := F, G := G,
      u := u, v := v, w := w, i := i, j := j, k := k, H := H, I := I, J := J, window := window,
      index := index, nonneg := nonneg, sizes := sizes, tied := tied, total := total, pair := pair,
      excess := excess, counts := counts, tails := tails, candidates := candidates, holes := holes,
      charges := charges }
    (fun h2 => ⟨b, x, z, single h2, zeros h2, odd h2, disjoint h2⟩)

end BridgePlan.HalfA.SparseNum
