import IGBlueprint.HighSlit
import IGBlueprint.WallArrivalData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A complete marked arm. If there is a second stage the orientation
flags and start are determined by color and the first landing gap. -/
structure MatchedArm where
  incoming : Ray
  gap : ℝ
  restart : Option (Word × Stage)
  path : Curve
  finalGap : ℝ

instance : MeasurableSpace MatchedArm := observed fun a : MatchedArm =>
  (a.incoming,a.gap,a.restart,a.path,a.finalGap)

namespace ArmInput

def asLeft (a : ArmInput) (s : Side) := s.select a a.mirrored
def flipMap (s : Side) : SphereMap := s.select id mirror

/-- In this frame a wrong landing can be continued with the old
opening as target and the old right interval on the left of zero. -/
def launch (a : ArmInput) (s : Side) :=
  let b := a.asLeft s
  if b.large then b.exchangedPositive else b

def restore (a : ArmInput) (s : Side) : SphereMap :=
  flipMap s ∘ if (a.asLeft s).large then antiExchange else id

def slit (a : ArmInput) := Classical.epsilon fun l : ArmSlit => l.valid a

def contactGap (a : ArmInput) (s : Side) :=
  let x := a.land s
  if x ∈ s.ray then -a.w.cum s |x| * lam a.K else
    let r := a.w.cum s.opp |x|
    (2+r)*lam a.K - if r < 0 then 0 else period a.k

def arm (a : ArmInput) (s : Side) : MatchedArm :=
  let g := a.contactGap s
  let i := a.incoming s
  let c := a.initial s
  if a.land s ∈ s.ray then ⟨i,g,none,c,g⟩ else
    let b := a.launch s
    let l := b.slit
    let z := c.join ((l.tail b).map (a.restore s))
    ⟨i,g,some (l.word b,l.second b),z,-a.w.cum s |(value z.finish).re| * lam a.K⟩

def reentry (a : ArmInput) (s : Side) :=
  let b := a.launch s
  let l := b.slit
  let y := l.stage b
  let t := l.hit b
  let x := (y.η t).re
  b.wrong ∧ b.w.cum .right b.x < 0 ∧ b.first.map (a.restore s) = a.initial s ∧
    l.valid b ∧ (l.steps b).valid ∧ (l.word b).ready ∧
    IsLeast (l.matchTimes b) t ∧ 0 < t ∧ l.q < x ∧
    lam a.k-period a.k-(1+l.cum b x)*lam a.k =
      if (a.asLeft s).large then -crit a.K*lam a.K-(a.arm s).finalGap else (a.arm s).finalGap

/-- The color fixes which access faces the old interval. For the
reflected color negate the signed difference as in the wall test. -/
def atLanding (a : ArmInput) (s : Side) :=
  let i := a.incoming s
  let x := a.land s
  let v := Passage.ray hWin a.z i a.k s.θ
  let e := s.opp
  Ray.closedAt hWin a.z i (a.initial s) ∧ (a.initial s).finish = realPt x ∧
  v.wallGap a.k x (a.b.value x) e (e.sign*a.contactGap s) ∧
    (x ∈ s.ray ∨ x ∈ s.opp.ray ∧ (a.w.cum s.opp |x| < 0 ∨
      crit a.K < a.w.cum s.opp |x|) ∧ a.reentry s)

def matchesShore (a : ArmInput) (s : Side) (extra : Finset ℝ) :=
  let c := (a.arm s).path
  a.atLanding s ∧ c.Simple ∧ c.start = pt a.z ∧ c.finish ∈ s.physicalRay ∧
  c.openTrace ⊆ half ∪ s.opp.physicalRay ∧
  Disjoint c.trace (insert pole (realPt '' (a.w.breaks ∪ extra : Finset ℝ)))

def arms (a : ArmInput) := (a.arm Side.left,a.arm Side.right)

end ArmInput

def atLabel (K : ℝ) (w : Word) (z : ℂ) (g : HField) : ArmInput := ⟨K,w,z,-g⟩

def exchangeSigned (K : ℝ) (g : HField) := -exchangeField (dual K) (-g)

def matchingPair (K : ℝ) (w : Word) (z : ℂ) (g : HField) :=
  (atLabel K w z g).arms

end IGBlueprint
