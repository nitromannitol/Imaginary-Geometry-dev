# Departure: paper (w3, 23 Dec). Supersedes the first note. Not compiled.

Hypotheses beyond Frames 88490e69 (both passed to c6, one commit; s2 reads before Lean starts):
(H1) some chord Uses the box label;
(H2) small.n = 1, patch P = F{1<re<9/2, |im|<1-η}, every c ∈ F.K finishes in P.
Used of F.K: compact, members SIMPLE, inside F{|im|<1, 0≤re≤2}. First-hit is not used.

## The split
In `Comparison 1` both partitions have the same physical gate and before.d.f∘core = alt.d.f∘core_alt,
so the derivative bound of clearW is a property of place(k) = alt.d.f∘gate alone. Per chord only
qualitative: core_x = d.f⁻¹∘alt.d.f∘core_alt, gate_x = d.f⁻¹∘place(k).

## Data fixed by (J, κ), not by the chord
c₀ ∈ K (central part of the chord of H1, `midArc/edgeArc`). N = F{19/8≤re≤9/2, |im|≤7/4};
u* = last visit of c₀ to F{2<re≤5, |im|≤7/4}; tail = c₀[u*, first hit of 12L] (Straight: never back
to re≤2; Staged: u* is before 8L). p* = fixed.launch = F(r,0); wall segment w* = F(r, [-3/2,3/2]);
α = path p* → right of w* → c₀(u*) → tail. Marks q_s = F(r, ±5/4).
N ∪ tail misses all front curves (crossing re≤2; exterior part misses re≥1/2,|im|≤2; OffTube broad 1).
## alt and the gates
alt region Ω = component (at the box) of half ∖ (flank near arcs ∪ λ at 12L ∪ α ∪ w*); chart φ with
φ(0) = F.point, φ(∞) = p* from re<r, |φ⁻¹(q_L)| = 1, b_R = |φ⁻¹(q_R)|.
Gate 1: thin band about the boundary of a neighbourhood of N ∪ tail, joined at 10L to the two flanks
(walls). V = launch side. p* is on the far side; front curves stay in V.
Gate E: fixed U-shaped band in F{-3/4<re≤r, |im|<5/4}, rails on w* between p* and q_s.
## Uniformity
N, B: N₀, B₀, r, two marks. H: levels ≤ 12L. δ_gate: Schwarz, |F'| ≥ c·(distance to the sides); the
modulus is width/length ≥ 8δ, so stretch a serves; flanks only at 10L (compact families, separated by
mixed/shields); E's gate is one physical set.
## Marks (least checked; harmonic measure from z₀ = F(r-1/2, 0))
b_R ∈ [δ,1/δ]: each of the arcs [0,q_L], [q_L,p*], [p*,q_R], [q_R,0] has measure ≥ c: the wall halves
by monotonicity in a fixed half disc, the flank arcs by a tube of fixed width to the flank at 10L
(Beurling). Avoidance of sBall(±b_s,δ): chords of the event stay in exterior ∪ crossing ∪ closure P,
away from a fixed neighbourhood of q_s; harmonic measure of the piece of w* there ≥ c.
## Room (beyond): z a front curve, survivor Ω∖z, tip→0, goal→∞, z₁ = F(9/4,0), b = Im g(z₁)
Cum: need δb ≤ |x(0_s)| and |x(q_s)| ≤ b/δ. Each side of z has measure ≥ c from z₁: a tube from z₁
above (below) the crossing down (up) through re=1 must hit z, from that side; needs no compactness.
[p*, q_s] is fixed. Four arcs ≥ c give the two inequalities.
Balls: route ℓ_y from the tip (finish of the crossing, y in a compact set) to p* inside P, in re>2.
 - near ∞: a fixed half disc at p*, no z; its preimage contains {|x| > M b}.
 - middle: ℓ_y away from z, Harnack to z₁, so the δ-ball is hyperbolically small, Koebe.
 - near 0: Wolff's lemma gives a short crosscut about a small half disc; its ends are on the crossing
   near the tip, and a COMPACT family of SIMPLE crossings has uniformly small sub-arcs between close
   points, so the part cut off is small, inside P. Without simplicity or compactness this fails.
## Lean
Root `departureLocal_of_geometry` on c6's new frames. Named pieces: (G) uniform gate bands;
(C) charts Borel in the key; (M) marks; (R) room, with three lemmas: harmonic measure along a tube,
Wolff crosscut (N10_9FinWolff.wolff), uniform local connectivity of compact simple families
(N74_1Mod.arc_modulus'); (T) transfer to each chord's
chart (soft). NOT in the Library: conformal rectangle uniform over a compact family (old check); a harmonic
measure or Beurling estimate (by name search: none).

## Arrival, tested for the same faults
No goal has to be cut off (both goals are F.point, in the common closure). Gates at ~10L lie beyond
the tube banks (-4L), so they miss every arrival arc: no fault of the first kind. arrivalW has no
beyond/room clause. Walk shape with the path touching its own wall: then r s = 0 (Clean forbids the
mark otherwise); the second gate is a small bay on the other flank.
