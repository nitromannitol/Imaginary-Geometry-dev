import IGBlueprint.S35TargetsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Target projection and order in prime ends. A capacity path is
already specified, including its order. Compare its domains with
those of the original directed curve up to first visit. -/

def activeRegion (U : Region) (x : Sph) (past : Region) : Region :=
  if x ∈ past then ∅ else {z ∈ U \ past | x ∈ closure (connectedComponentIn (U \ past) z)}

def erasureClock (T : ℝ → ℝ) :=
  ContinuousOn T unitInterval ∧ MonotoneOn T unitInterval ∧ T '' unitInterval = unitInterval

def flatInterior (T : ℝ → ℝ) (t : ℝ) :=
  ∃ s ∈ unitInterval, ∃ u ∈ unitInterval, s < t ∧ t < u ∧ T s = T u

namespace Curve

def remaining (a : Curve) (U : Region) (t : ℝ) := U \ (a.part 0 t).trace

def survivor (a : Curve) (U : Region) (x : Sph) (t : ℝ) :=
  activeRegion U x (a.part 0 t).trace

def collapse (a : Curve) (U : Region) (x : Sph) (b : Curve) (T : ℝ → ℝ) :=
  erasureClock T ∧ a.finish = x ∧ b.finish = x ∧
  ∀ s ∈ unitInterval,
    a.survivor U x s = b.survivor U x (T s) ∧
    (¬flatInterior T s → a.run s = b.run (T s)) ∧
    ∀ t ∈ unitInterval, T s = T t ↔ a.survivor U x s = a.survivor U x t

def projectsTo (a : Curve) (U : Region) (x : Sph) (b : Curve) :=
  x ∈ a.trace ∧ (if x = a.start then b = const x else ∃ T, (a.through {x}).collapse U x b T)

def inRegion (a : Curve) (V : Region) := {t ∈ unitInterval | a.run t ∈ V}
def firstIn (a : Curve) (V : Region) := sInf (a.inRegion V)
def lastIn (a : Curve) (V : Region) := sSup (a.inRegion V)
def inBlock (a : Curve) (V : Region) := a.part (a.firstIn V) (a.lastIn V)

def singleBlock (a : Curve) (V : Region) :=
  (a.inRegion V).Nonempty ∧
    closure (a.inRegion V) = Icc (a.firstIn V) (a.lastIn V) ∧ (a.inBlock V).trace = closure V

def blocks (a : Curve) (U : Region) :=
  ∀ s ∈ unitInterval, ∀ V, IsComp (a.remaining U s) V →
    a.singleBlock V ∧
    ∀ W, IsComp (a.remaining U s) W → W ≠ V →
      Disjoint (Ioo (a.firstIn V) (a.lastIn V)) (Ioo (a.firstIn W) (a.lastIn W))

def fillsBefore (a : Curve) (U : Region) (x : Sph) :=
  ∀ s ∈ Ico (0 : ℝ) 1, ∀ V, IsComp (a.remaining U s) V → V ≠ a.survivor U x s →
    a.lastIn V ≤ a.firstIn (a.survivor U x s)

def visitOrder (a : Curve) (z : SeedList) : LeafOrder :=
  fun i j => a.firstTime {pt (z i)} < a.firstTime {pt (z j)}

def denseVisits (a : Curve) (z : SeedList) :=
  (∀ i, ∃! t, t ∈ a.times (pt (z i))) ∧
    unitInterval ⊆ closure (range fun i => a.firstTime {pt (z i)})

end Curve

def inHalf (z : SeedList) := denseList hWin z ∧ Function.Injective z

abbrev HGraph := HField → Curve

/-- Signed half-plane fields, opening at 0, closing at infinity. -/
def FillingGraph (K : ℝ) (w : Word) (G : HGraph) :=
  let J := w.field K
  Measurable G ∧ Recovers J G id ∧
  (∀ᵐ h ∂J, (G h).start = pt 0 ∧ (G h).finish = pole ∧ (G h).times pole = {1} ∧
    (G h).trace = closure half ∧ (G h).blocks half ∧ (G h).fillsBefore half pole) ∧
  (∀ v ∈ closure half, ∀ᵐ h ∂J, (G h).projectsTo half v (targetBranch K w v h)) ∧
  ∀ z : SeedList, inHalf z → ∀ᵐ h ∂J, (G h).denseVisits z

def physicalFilling (K : ℝ) (w : Word) (G : HGraph) (f : SphereMap) (U : Window) :=
  let J := w.field K
  let Y := fun h => (G h).map f
  AEMeasurable (areaPath U ∘ Y) J ∧
  (∀ᵐ h ∂J, (Y h).fillsByArea U) ∧ Recovers J Y id ∧
  (∀ a, Lift (points U) (localCoord (InverseOn f half)) a →
    Recovers J Y (fieldIn U f a K) ∧ Recovers J (fieldIn U f a K) Y) ∧
  ∀ v ∈ closure half, ∀ᵐ h ∂J,
    (Y h).projectsTo (onSphere U) (f v) ((targetBranch K w v h).map f)

end IGBlueprint
