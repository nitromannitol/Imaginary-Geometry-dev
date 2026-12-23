# FreeModel (Lib/N11_4FreeModel.lean): pieces (w3, 23 Dec). Paper only, unread. Build on none before a reading.

Target: `theorem freeModel (J) (hJ : J.OK) (r) (N₀) (B₀)
(hx : ∃ x : DepChord, x.OK J .free r N₀ B₀) : FreeModel J r`; `departureDesign_free_of_chord` consumes it.
Only ONE chord `a` is built, so every constant about `a` alone (b, δ for marks and gate, H, N, B) comes
from continuity: no modulus or harmonic measure estimate for them. Uniformity is needed only over fronts
and rears (the two `beyond` clauses).

P1 domain (plane topology). K closed ⊇ halfᶜ: the lower side, the wall segment w* = F(r, [-3/2,3/2]),
   a path in N = F{19/8 ≤ re ≤ 9/2, |im| ≤ 7/4} from w* to the last visit of c₀ to F{2<re≤5, |im|≤7/4},
   the rest of c₀ up to level 12L (c₀ = central part of the chord of hx); U = component of Kᶜ at the box.
   Prove: every front misses w*, the path and the tail (crossing: re ≤ 2; exterior: off re ≥ 1/2,
   |im| ≤ 2; tail: Models' OffTube broad 1 and Straight); U is where the fixed domain's far side lies.
P2 chart (general, no IG). U simply connected, K locally connected, F.point and p* = F(r,0) accessible:
   a conformal a : half → U, continuous on closure half, a(0) = F.point, a(∞) = p*.
P3 gate and common part. A gate band about N ∪ tail, its launch side V, a chart of V (core), the cap
   point beyond a level d < 20L, fronts inside closure V and off the gate.
P4 reverse comparison: common part of `a.reverse` and `F.fixed` (U-shaped band in F{-3/4<re≤r, |im|<5/4},
   rails on w*), `E.shieldsAll F.rear`. s2's trap: U must end at the goal (cut out re ≥ r, |im| ≤ 8/5).
P5 room after a front (`small.beyond`), uniform over fronts: `window_equicontinuity` (Modulus piece).
P6 room after a rear segment (`longer.beyond a.reverse`), uniform over the compact family F.K.

Order: P1's Lean definitions of K and U first (everything else speaks about them); P2 and the Modulus
piece are free of them and can go out now.
