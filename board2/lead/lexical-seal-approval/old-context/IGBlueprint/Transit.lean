import IGBlueprint.S64Disk

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Three clocks. A cut parameter r increases from 0 to infinity
during one gap. Its image in the fixed representative of the
full lift is time r. Local half-capacity and global radial time
are read on exactly these prefixes. -/

structure Transit where
  d : Fusion
  C : Chamber
  F : SphereMap

namespace Transit

def valid (j : Transit) :=
  j.C ∈ j.d.joined.disks ∧ StripChart j.F j.C.U j.C.enter j.C.leave

def X (j : Transit) := j.d.X
def a (j : Transit) := j.C.first j.X
def b (j : Transit) := j.C.last j.X

def time (j : Transit) (r : ℝ≥0) := j.a + (j.b-j.a)*((r:ℝ)/(1+r))
def P (j : Transit) := coverIn j.d.u
def image (j : Transit) := j.P '' j.C.U

def V (j : Transit) (t : ℝ) :=
  activeRegion j.C.U j.C.leave (j.X.part j.a t).trace

def D (j : Transit) (t : ℝ) :=
  activeRegion half (pt j.d.u) (j.P '' (j.X.part 0 t).trace)

def survives (j : Transit) :=
  let I := Ico j.a j.b
  (∀ t ∈ I, j.P '' j.V t = j.D t ∩ j.image) ∧
    j.P '' (⋂ t ∈ I, j.V t) = (⋂ t ∈ I, j.D t) ∩ j.image

def raw (j : Transit) : HalfPath :=
  let G := InverseOn j.F (closure half)
  ⟨fun r => value (G (j.X.run (j.time r)))⟩

def atGlobal (j : Transit) (r s : ℝ≥0) :=
  (j.X.part 0 (j.time r)).map (coverDisk j.d.u) = j.d.r.arc s

def radialTime (j : Transit) (r : ℝ≥0) := Classical.epsilon (j.atGlobal r)
def cap (j : Transit) := j.raw.cap
def rawTime (j : Transit) (t : ℝ≥0) := Function.invFun j.cap t
def globalTime (j : Transit) (t : ℝ≥0) := j.radialTime (j.rawTime t)

def fromH (j : Transit) (r : ℝ≥0) := j.F ∘ j.raw.f r
def fromD (j : Transit) (r : ℝ≥0) :=
  diskToHalf j.d.u ∘ atInfinity (j.d.r.inv (j.radialTime r))

def inclusion (j : Transit) (r : ℝ≥0) (G : SphereMap) :=
  ContinuousOn G (closure half) ∧ MapsTo G (closure half) (closure disc) ∧
    MapsTo G half disc ∧ DifferentiableOn ℂ (localCoord G) H ∧
    EqOn (j.fromD r ∘ G) (j.P ∘ j.fromH r) (closure half)

def inc (j : Transit) (r : ℝ≥0) := Classical.epsilon (j.inclusion r)

/-- The two extensions distinguish accesses even if either one
has collisions. The rest of the traversal admits the common lift. -/
def accessible (j : Transit) (r : ℝ≥0) (w : ℝ) :=
  let G := j.inc r
  let a := j.fromH r
  j.inclusion r G ∧ InjOn (fun x => (a x,G x)) (closure half) ∧
  ChordChart a (j.V (j.time r)) (a (pt 0)) j.C.leave ∧
    {x ∈ closure half | a x = j.C.leave} = {pole} ∧
    a (realPt w) = j.X.run (j.time r) ∧
    G (realPt w) = cpt (j.d.r.W (j.radialTime r)) ∧
    ∃ A : Curve, A.start = realPt w ∧ A.finish = pole ∧ A.trace ⊆ closure half ∧
      A.map a = j.X.part (j.time r) j.b

def growth (j : Transit) :=
  j.a < j.b ∧ j.C.covered j.X ∧ j.survives ∧
  j.raw.valid ∧ StrictMono j.cap ∧ Continuous j.cap ∧ Function.Surjective j.cap ∧
  StrictMono j.radialTime ∧ Continuous j.radialTime ∧
  (∀ r, ∃! s, j.atGlobal r s) ∧
  ∃ W, Continuous W ∧ j.raw.driven W ∧ ∀ r,
    j.raw.hydro r (j.cap r) (j.raw.f r) ∧ j.accessible r (W r)

end Transit

/-- 64.8. Every gap can be used. First and last are first
visits to the two lifted ends in global inward order. -/
theorem n64_8 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      (∀ s, BackwardsOn d.X (d.joined s)) ∧
      d.betweenJoins d.J ∧ d.joined.ordered d.X ∧
      ∀ C F, let j := Transit.mk d C F
             j.valid → j.growth := by
  sorry

end IGBlueprint
