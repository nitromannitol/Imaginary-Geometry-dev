import IGBlueprint.S37Inherited

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Faces of a proper conical slit, in coordinates centered on its seed.
Cuts on bordering lifts 0 and 1 record the actual two incidences.
A response consists of cofinal directed prefixes and a completion bit.
A completed response includes its endpoint, even at a repeated point. -/

structure Response where
  pieces : OpenPath
  closed : Bool
deriving Inhabited

instance : MeasurableSpace Response := observed (fun f : Response => (f.pieces,f.closed))

def Response.initial (f : Response) := {a | ∃ i, Curve.Prefix a (f.pieces i)}
def Response.endsAt (f : Response) (c : Curve) :=
  f.closed = true ∧ c ∈ f.initial ∧ ∀ a ∈ f.initial, a.Prefix c

def Response.valid (f : Response) (U : Window) :=
  (∀ n m, n ≤ m → (f.pieces n).Prefix (f.pieces m)) ∧
  (∀ n, (f.pieces n).finiteTrace ⊆ points U ∧ pole ∉ (f.pieces n).trace) ∧
  if f.closed then ∃ c, f.endsAt c else
    ∀ K ⊆ points U, IsCompact K → ∃ n, ∀ j, n ≤ j →
      Disjoint ((f.pieces j).after (f.pieces n)).finiteTrace K

def Ray.betweenCuts (U : Window) (a : Ray) (u : Option ℝ) (v : ℝ) :=
  match u with
  | none => Ray.front U 0 a v
  | some t => (Ray.atClock U a v).portion t v

def Ray.inFace (U : Window) (a : Ray) (C : Window) :=
  {v | Ray.live U a v ∧ Ray.atPoint U 0 a v ∈ points C}

def Ray.visitTimes (U : Window) (a : Ray) (C : Window) :=
  closure (Ray.inFace U a C) ∩ {v | Ray.live U a v}

def Ray.recordsFace (U : Window) (a : Ray) (C : Window) (f : Response) :=
  let T := Ray.visitTimes U a C
  let u := if BddBelow T then some (sInf T) else none
  OrdConnected T ∧
    (f.closed = true ↔ ∃ t, IsGreatest T t) ∧
    f.initial = {c | ∃ t ∈ T, Curve.Prefix c (Ray.betweenCuts U a u t)}

/-- Pinch parameters are in the times of the two different lifts.
None denotes the seed on entry or the last open interval on exit. -/
structure SlitFace where
  C : Window
  opens : Option (ℝ × ℝ)
  closes : Option (ℝ × ℝ)
deriving Inhabited

def pinchAt (U : Window) (a : Ray) (t : ℝ × ℝ) :=
  Ray.live U a t.1 ∧ Ray.live U a t.2 ∧
    Ray.logPath U a t.1 = deck 1 (Ray.logPath U a t.2)

namespace SlitFace

def time (e : Side) (t : ℝ × ℝ) := e.select t.2 t.1

def earlier (u : ℝ × ℝ) (v : ℝ × ℝ) := u.1 < v.1 ∧ u.2 < v.2

def between (d : SlitFace) (e : Side) (s : ℝ) :=
  (∀ u, d.opens = some u → time e u < s) ∧
  (∀ v, d.closes = some v → s < time e v)

def arm (d : SlitFace) (U : Window) (a : Ray) (e : Side) :=
  {c | ∃ s, Ray.live U a s ∧ d.between e s ∧
    c = Ray.betweenCuts U a (d.opens.map (time e)) s}

def inOrder (d b : SlitFace) :=
  ∃ s t, d.closes = some s ∧ b.opens = some t ∧ (s = t ∨ earlier s t)

def sealed (d : SlitFace) (p : Seed) (U : Window) (a : Ray) (v : ℝ × ℝ)
    (l : Lens) :=
  let w := Passage.logLine U a p 0
  l.valid ∧ l.calibrated (w 0) (w 1) ∧ l.scaled ∧
  l.walls ((w 0).packedTo v.1) ((w 1).packedTo v.2) ∧
  (∀ u, d.opens = some u → l.entry = packed (Ray.logPath U a u.1)) ∧
  (d.opens = none → l.entry = pt (-1)) ∧ l.exit = packed (Ray.logPath U a v.1) ∧
  InjOn Complex.exp (points l.dom) ∧ BirthFree U a l ∧ points d.C = l.physical ∩ points U
where
  BirthFree (V : Window) (x : Ray) (b : Lens) := Disjoint b.physical (Ray.rangeAt V 0 x)

def valid (d : SlitFace) (p : Seed) (U : Window) (a : Ray) :=
  IsComp (points U \ Ray.rangeAt U 0 a) (points d.C) ∧
  (∀ u, d.opens = some u → pinchAt U a u) ∧
  (∀ v, d.closes = some v → pinchAt U a v ∧
    (∀ u, d.opens = some u → earlier u v) ∧ ∃ l, d.sealed p U a v l) ∧
  (¬∃ r, pinchAt U a r ∧ d.between .right r.1 ∧ d.between .left r.2) ∧
  (d.closes = none → points d.C =
    {z ∈ points U | ∀ s, Ray.live U a s → z ∈ (Ray.atClock U a s).exterior s})

end SlitFace

end IGBlueprint
