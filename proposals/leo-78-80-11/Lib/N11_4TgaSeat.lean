import IGBlueprint.Lib.N11_4SqgDefs
import IGBlueprint.Lib.N11_4FirstQuads

/-! # Node 11.4, `TrimGateStmt`: one chord between two flanks and a path, without labels

`N` holds what lies at the first end behind the gates (tubes, the path before its last crossing), `C` holds the tip, all arcs and all far levels. The arc `A` is the
last strand of the crossing, from `N` to the tip; the arc `B` is the strand of one flank from `N` to `C`. In the coordinates of the end; the dilation `c` leads back.
* `Seat`: what is asked of one side of the chord; `Seats`: of both sides, with the true hull `N₀`, which `A` and `B` leave at once.
* `FaceStep`: the two strands of one side lie on one face, so `N11_4Sqg.RefStep` gives a gate between them.
* `ShutStep`: two such gates, one on each side, cut the hull off from the tip and the goal. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tga
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Sqg (Pair Arc Faces RefGate lft rgt)

/-- **One side of the chord.** `X` is the flank on this side, `Y` the other one, `P` the path. -/
structure Seat (d : ChordData) (X Y P : Set Sph) (c : ℝ) (N C : Set Sph) (A B : Curve) (s : Side) : Prop where
  good : d.good
  region : IsComp (half \ (X ∪ Y ∪ P)) d.region
  chord : ∃ x : Curve, halfChord x ∧ x.Simple ∧ X = x.trace
  closedY : IsClosed Y
  closedP : IsClosed P
  own : bank d.f s ⊆ X ∪ P
  opp : bank d.f s.opp ⊆ Y ∪ P
  pos : 0 < c
  pair : Pair N C
  arcA : Arc N C A
  arcB : Arc N C B
  meet : A.trace ∩ B.trace ⊆ C
  railA : dilation c '' A.trace ⊆ P
  railB : dilation c '' B.trace ⊆ X
  offA : ∀ p ∈ A.trace, p ∉ N ∪ C → dilation c p ∉ X ∪ Y
  offB : ∀ p ∈ B.trace, p ∉ N ∪ C → dilation c p ∉ Y ∪ P
  cover : half ∩ (X ∪ P) ⊆ dilation c '' (N ∪ C ∪ A.trace ∪ B.trace)
  goal : d.goal ∈ dilation c '' C
  marks : ∀ v ∈ insert (0 : ℝ) d.w.marks, d.f (realPt v) ∉ dilation c '' ((A.trace ∪ B.trace) \ (N ∪ C))
  /-- the line on this side, from the tip on: `A` backwards, then `N`, then `B`, then `C` -/
  order : ∃ ρ σ : ℝ → ℝ, ContinuousOn ρ unitInterval ∧ StrictAntiOn ρ unitInterval ∧ ρ 1 = 0 ∧
    (∀ r ∈ unitInterval, d.f (realPt (s.sign * ρ r)) = dilation c (A.run r)) ∧
    ContinuousOn σ unitInterval ∧ StrictMonoOn σ unitInterval ∧ ρ 0 ≤ σ 0 ∧
    (∀ r ∈ unitInterval, d.f (realPt (s.sign * σ r)) = dilation c (B.run r)) ∧
    (∀ y ∈ Icc (ρ 0) (σ 0), d.f (realPt (s.sign * y)) ∈ dilation c '' N) ∧
    ∀ y, σ 1 ≤ y → d.f (realPt (s.sign * y)) ∈ dilation c '' C
  /-- the tip and the goal are joined over `C` -/
  far : ∃ D : Set Sph, IsPreconnected D ∧ D ⊆ closure half ∧ (∀ p ∈ D, d.f p ∈ dilation c '' C) ∧ pt 0 ∈ D ∧ pole ∈ D

/-- **Both sides.** The windows of the two sides have no common points, since both gates have a rail on `A`. -/
structure Seats (d : ChordData) (X : Side → Set Sph) (P : Set Sph) (c : ℝ) (N₀ : Set Sph) (N C : Side → Set Sph) (A : Curve) (B : Side → Curve) : Prop where
  seat : ∀ s, Seat d (X s) (X s.opp) P c (N s) (C s) A (B s) s
  closed : IsClosed N₀
  conn : IsPreconnected N₀
  line : ∃ p ∈ N₀, p ∉ half
  sub : ∀ s, N₀ ⊆ N s
  leaveA : ∀ r ∈ Ioc (0 : ℝ) 1, A.run r ∉ N₀
  leaveB : ∀ s, ∀ r ∈ Ioc (0 : ℝ) 1, (B s).run r ∉ N₀
  apart : closure half \ (N .left ∪ C .left) ⊆ N .right ∪ C .right

/-- The first gate lies on the left side of the chord. -/
def sd (i : Fin 2) : Side := if i = 0 then .left else .right

/-- Whether the crossing is the lower rail. -/
def ori (s : Side) : Bool := decide (s = .right)

/-- What the two gates leave on the side of the tip. -/
def tipSide (d : ChordData) (G : Fin 2 → ℂ → Sph) : Set Sph := connectedComponentIn (d.region \ ⋃ j, G j '' transverse) (G 0 ⟨-2, 1/2⟩)

/-- **The two gates of one chord.** -/
structure Shut (d : ChordData) (c : ℝ) (N₀ : Set Sph) (C : Side → Set Sph) (A : Curve) (B : Side → Curve) (G : Fin 2 → ℂ → Sph) : Prop where
  clear : ∀ i, ClearPic d (G i)
  disj : Disjoint (G 0 '' withRails) (G 1 '' withRails)
  sides : ∀ i, ∀ w ∈ rect, (G i w ∈ tipSide d G ↔ w.re < 0)
  rails : ∀ i, ∀ w ∈ withRails \ rect, G i w ∈ dilation c '' (A.trace ∪ (B (sd i)).trace)
  offN : ∀ i, Disjoint (G i '' withRails) (dilation c '' N₀)
  offC : ∀ i, Disjoint (G i '' withRails) (dilation c '' C (sd i))
  /-- the hull is not seen from the tip -/
  shut : Disjoint (closure (tipSide d G)) (dilation c '' N₀)
  /-- the tip is seen from the gates along `A`, off any set which does not meet `A` -/
  near : ∀ T : Set Sph, IsClosed T → (∀ i, Disjoint T (G i '' withRails)) → Disjoint T (dilation c '' A.trace) →
    ∀ᶠ w in 𝓝[half] (pt 0), d.f w ∈ connectedComponentIn (d.region \ ((⋃ j, G j '' transverse) ∪ T)) (G 0 ⟨-2, 1/2⟩)
  far : ∀ᶠ w in 𝓝[half] pole, d.f w ∈ tipSide d G
  /-- the two gates are seen from each other along `A`, off any such set -/
  base : ∀ T : Set Sph, IsClosed T → (∀ i, Disjoint T (G i '' withRails)) → Disjoint T (dilation c '' A.trace) →
    ∀ i, G i ⟨-2, 1/2⟩ ∈ connectedComponentIn (d.region \ ((⋃ j, G j '' transverse) ∪ T)) (G 0 ⟨-2, 1/2⟩)
  /-- each gate has a foot on `A` and the other one on the arc of its side -/
  foot : ∀ i, ∃ y ∈ ({0, 1} : Set ℝ), G i ⟨0, y⟩ ∈ dilation c '' A.trace ∧ G i ⟨0, 1 - y⟩ ∈ dilation c '' (B (sd i)).trace

/-- **T1. The two strands of one side lie on one face.** -/
def FaceStep : Prop := ∀ (d : ChordData) (X Y P : Set Sph) (c : ℝ) (N C : Set Sph) (A B : Curve) (s : Side), Seat d X Y P c N C A B s →
  Faces N C (lft (ori s) A B) (rgt (ori s) A B)

/-- **T2. Two gates, one on each side.** -/
def ShutStep : Prop := ∀ (d : ChordData) (X : Side → Set Sph) (P : Set Sph) (c : ℝ) (N₀ : Set Sph) (N C : Side → Set Sph) (A : Curve) (B : Side → Curve) (δ : ℝ)
  (g : Side → ℂ → Sph), Seats d X P c N₀ N C A B → 0 < δ → (∀ s, RefGate (N s) (C s) (lft (ori s) A (B s)) (rgt (ori s) A (B s)) δ (g s)) →
    Shut d c N₀ C A B fun i => dilation c ∘ g (sd i)

end IGBlueprint.Lib.N11_4Tga
