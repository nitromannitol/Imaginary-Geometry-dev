import IGBlueprint.S63Graphs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Compare in a common half-disk. Its base is the shared
genuine boundary. Its outer semicircle is the transverse arc.
Observe inside a relatively compact part away from the arc.
Orientation left models signed reflection of one of the disks. -/

structure SharedEnd where
  f : SphereMap
  arg : ℂ → ℝ
  ori : Side

namespace SharedEnd

def orient (E : SharedEnd) := E.ori.toRight
def place (E : SharedEnd) := E.orient ∘ E.f
def inv (E : SharedEnd) := InverseOn E.place (EndChart.base 2)
def room (E : SharedEnd) (O : Region) := E.place '' (O ∩ EndChart.base 2)

def field (E : SharedEnd) (a : Arrival) :=
  let h := E.ori.select (flipField a.angleField) a.angleField
  coordField (hCap 2) (localCoord E.f) E.arg (chi a.k) h

def germ (E : SharedEnd) (a : Arrival) (x : ℝ) :=
  let t := (value (E.place (realPt x))).re
  E.ori.sign * a.angleData.value t

def valid (E : SharedEnd) :=
  let U := onSphere (hCap 2)
  let V := EndChart.base 2
  ContinuousOn E.f V ∧ InjOn E.f V ∧
  DifferentiableOn ℂ (localCoord E.f) (halfDisk 2) ∧
  MapsTo E.f U half ∧ MapsTo E.f (pt '' (Metric.sphere (0 : ℂ) 2 ∩ H)) half ∧
  Lift (halfDisk 2) (localCoord E.f) E.arg ∧
  (∀ x ∈ Ioo (-2 : ℝ) 2, E.f (realPt x) ∈ range realPt ∧
    Tendsto E.arg (𝓝[halfDisk 2] (x : ℂ)) (𝓝 0)) ∧
  ∃ C : Curve, C.start = pole ∧ C.finish = E.place (north 2) ∧
    C.openTrace ⊆ half \ E.place '' V

def compatible (E F : SharedEnd) (O : Region) (a b : Arrival) :=
  E.valid ∧ F.valid ∧ E.field a = F.field b ∧
  IsOpen O ∧ closure O ∩ closure half ⊆ pt '' Metric.ball (0 : ℂ) 2 ∧
  (∃ z ∈ O ∩ half, E.place z = pt a.z ∧ F.place z = pt b.z) ∧
  ∀ x ∈ Ioo (-2 : ℝ) 2,
    (value (E.place (realPt x))).re ∉ a.b.changes →
    (value (F.place (realPt x))).re ∉ b.b.changes → E.germ a x = F.germ b x

def stop (E : SharedEnd) (O : Region) (A : Curve) :=
  (A.through (E.room O)ᶜ).map E.inv

def integer (E : SharedEnd) (a : Arrival) := E.ori.select (1-a.index) a.index

def beforeEnd (E : SharedEnd) (O : Region) (a : Arrival) :=
  a.regularHit ∧ a.stem.trace ⊆ E.room O

def agrees (E F : SharedEnd) (O : Region) (a b : Arrival) :=
  (∀ i j,
    let X := Ray.geometry hWin a.z a.ray i
    let Y := Ray.geometry hWin b.z b.ray j
    ¬ X.trace ⊆ E.room O → ¬ Y.trace ⊆ F.room O → E.stop O X = F.stop O Y) ∧
  (E.beforeEnd O a ↔ F.beforeEnd O b) ∧
  (E.beforeEnd O a →
    E.integer a = F.integer b ∧ a.turns = b.turns ∧
    ∀ j ≤ a.turns+1,
      E.stop O (((List.range j).map a.copy).foldl Curve.join a.stem) =
      F.stop O (((List.range j).map b.copy).foldl Curve.join b.stem)) ∧
  (a.regularHit → b.regularHit → E.stop O a.completed = F.stop O b.completed)

end SharedEnd

/-- 63.6. Each original field is tested in its own law. The
matches may be chosen after imposing both sets of tests. -/
theorem n63_6 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (K : ℝ)
    (w v : Word) (p q : ℂ) (θ φ : ℝ) (g h : Ω → HField)
    (hK : narrow K) (hw : w.returnRange K) (hv : v.returnRange K)
    (hp : p ∈ H) (hq : q ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2))
    (hf : φ ∈ Icc (π/2) (3*π/2)) (hg : HasLawOn P g (w.field K))
    (hh : HasLawOn P h (v.field K)) :
    ∀ᵐ x ∂P, ∀ (E F : SharedEnd) (O : Region),
      let a := outwardArrival K w p θ (g x)
      let b := outwardArrival K v q φ (h x)
      E.compatible F O a b → E.agrees F O a b := by
  sorry

end IGBlueprint
