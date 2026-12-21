import IGBlueprint.S53Past

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def packedDeck (j : ℤ) (x : Sph) :=
  if x ∈ ({pt (-1),pt 1} : Region) then x else packed (deck j (unpack x))

namespace ThinCut

def driver (c : ThinCut) :=
  let h := c.l.signedGap c.p c.h
  (sampleStage (c.K,criticalPair c.K,h)).W (c.cut.halfCut.cap 1)

def newEdge (c : ThinCut) (s : Side) := c.cut.endImage s
def oldEdge (c : ThinCut) (s : Side) := s.sign * c.cut.halfCut.extent s 1
def flank (c : ThinCut) (j : ℤ) := packedDeck j ∘ c.C ∘ c.cut.hydroChart

def shore (c : ThinCut) (j : ℤ) (s : Side) :=
  let b := wallLines c.p c.d
  (s.select b.1 b.2).packedLine.map (packedDeck j)

def foot (c : ThinCut) (j : ℤ) (s : Side) :=
  packedDeck j (c.C (realPt (c.oldEdge s)))

def tail (c : ThinCut) (j : ℤ) (s : Side) :=
  (c.shore j s).between (c.foot j s) (pt 1)

/-- At equality of the neighboring lines this selects the
farther outward foot. The common end is always admitted. -/
def joinsAt (c : ThinCut) (j : ℤ) (v : Sph) :=
  let A := c.tail j .right
  let B := c.tail (j+1) .left
  v ∈ A.trace ∩ B.trace ∧ (v = pt 1 ↔ 2*lam c.p.q ≤ c.p.r) ∧
    (c.p.r = period c.p.q/2 →
      c.shore j .right = c.shore (j+1) .left ∧
      (v = A.start ∨ v = B.start)) ∧
    ∀ x ∈ A.trace ∩ B.trace, A.precedes v x ∧ B.precedes v x

def feet (c : ThinCut) :=
  c.driver ∈ Icc (c.newEdge .left) (c.newEdge .right) ∧
  (∀ s, c.oldEdge s ∈ s.ray ∧
    (∀ x ∈ s.ray, realPt x ∈ c.cut.trace ↔ |x| ≤ |c.oldEdge s|)) ∧
  ∀ j : ℤ,
    c.flank j (realPt c.driver) = packedDeck j (c.C c.cut.finish) ∧
    ∀ s, c.foot j s ∈ (c.shore j s).openTrace ∧
      c.flank j (realPt (c.newEdge s)) = c.foot j s ∧
      (c.shore j s).trace ∩ packedDeck j '' c.raw.trace = (c.tail j s).trace

end ThinCut

structure OuterView where
  time : ℝ
  f : SphereMap
  w : ℝ
  v : ℝ
deriving Inhabited

namespace OuterView

def g (o : OuterView) := localCoord (InverseOn o.f disc)

def Φ (o : OuterView) (Z : ℂ) :=
  Z - logRatio D (localCoord o.f) (-o.time) (o.g (Complex.exp Z))

/-- The lifted inverse takes the value at the outer end in the
packed log plane even when its imaginary part diverges. -/
def impression (o : OuterView) (x : ℝ) :=
  if o.f (cpt x) = pole then pt 1 else
    packed (x*Complex.I + limUnder (𝓝[D] (cis x)) (logRatio D (localCoord o.f) (-o.time)))

def arc (o : OuterView) (s t : ℝ) :=
  Curve.ofFun fun u => o.impression (s + u*(t-s))

def starts (o : OuterView) (j : ℤ) := o.w + j*fullTurn
def vertex (o : OuterView) (j : ℤ) := o.v + (j+1)*fullTurn

/-- Analytic transition on the fresh flank, with its own
access at each real parameter. Degenerate intervals are legal. -/
def fresh (o : OuterView) (c : ThinCut) (j : ℤ) (s : Side) (x : ℝ) :=
  let I := uIcc c.driver (c.newEdge s)
  let F := unpack ∘ c.flank j ∘ pt
  ∃ a : ℝ → ℝ, StrictMonoOn a I ∧ ContinuousOn a I ∧
    a c.driver = o.starts j ∧ a (c.newEdge s) = x ∧
    ∀ t ∈ I, o.impression (a t) = c.flank j (realPt t) ∧
      Tendsto (o.Φ ∘ F) (𝓝[H] (t : ℂ)) (𝓝 (a t * Complex.I))

def circleAt (o : OuterView) (c : ThinCut) (j : ℤ) :=
  let α := o.starts j
  let β := o.vertex j
  let γ := o.starts (j+1)
  let v := o.impression β
  c.joinsAt j v ∧
  ∃ x ∈ Icc α β, ∃ y ∈ Icc β γ,
    o.fresh c j .right x ∧
    o.arc x β = (c.shore j .right).between (c.foot j .right) v ∧
    o.arc β y = ((c.shore (j+1) .left).between (c.foot (j+1) .left) v).rev ∧
    o.fresh c (j+1) .left y

def valid (o : OuterView) (c : ThinCut) :=
  c.valid ∧ c.feet ∧ normalizedDisk c.U o.time o.f ∧
    ContinuousOn o.f (closure disc) ∧ Continuous o.impression ∧
    o.w - o.v ∈ Icc 0 fullTurn ∧ ∀ j, o.circleAt c j

end OuterView

end IGBlueprint
