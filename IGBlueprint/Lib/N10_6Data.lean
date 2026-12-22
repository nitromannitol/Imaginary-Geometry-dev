import IGBlueprint.S10LastData
import IGBlueprint.Bands
import IGBlueprint.Updates

/-!
# Node 10.6: the definitions shared by its pieces

The records at the cut, the stop and the three estimates that the pieces of node 10.6 pass to each
other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_6

/-- The words of node 10.6: fixed weights, ready, protected on the left, light on the right. -/
def Input106 (k : ℝ) (l r : List ℝ) (w : Word) :=
  w.hasWeights l r ∧ w.ready ∧ w.protects k .left ∧ -2 < w.total .right

/-- All marks lie within `b` and the outer radius is at least twice as large. -/
def Radius106 (w : Word) (b R : ℝ) :=
  0 < b ∧ (∀ x ∈ w.marks, |x| ≤ b) ∧ 2 ≤ R

/-- At time `t` the two gaps are comparable and their sum lies between the two radii. -/
def Hit106 (a : Stage) (b R ε : ℝ) (t : ℝ≥0) :=
  let x := a.W t - a.imageOf .left (-b) t
  let y := a.imageOf .right b t - a.W t
  (t : ℝ≥0∞) < a.life ∧ b*R^((1:ℝ)/4) ≤ x+y ∧ x+y ≤ b*Real.sqrt R ∧
  comparableGaps ε x y

/-- A record at the cut: comparable gaps, and all sites near the two extremes. -/
def Near106 (l r : List ℝ) (b R ε : ℝ) (z : CutPair) (v : Word) :=
  v.hasWeights l r ∧ v.ready ∧ comparableGaps ε z.2.1 z.2.2 ∧
  b*R^((1:ℝ)/4) ≤ z.2.1 + z.2.2 ∧
  (∀ x ∈ v.sites .left, |x+z.2.1| ≤ 2*b) ∧
  (∀ x ∈ v.sites .right, |x-z.2.2| ≤ 2*b)

/-- The two extremes at the stop together with the word seen from there. -/
def record106 (w : Word) (S : PrefixStop) (b : ℝ) (a : Stage) :=
  (S.extremes b a,a.reword w (S.time a))

/-- A stop that reaches a good record before the outer radius, except on a cheap event. -/
def Cut106 (k : ℝ) (l r : List ℝ) (w : Word) (b R ε H : ℝ) (S : PrefixStop) :=
  let μ := stageLaw k w
  let E := S.before (R*b)
  S.Valid ∧ NullMeasurableSet E μ ∧
  μ.real {a | a.life = ⊤ ∧ a ∉ E} ≤ H ∧
  ∀ᵐ a ∂μ.restrict E, 0 < S.time a ∧
    Near106 l r b R ε (S.extremes b a) (a.reword w (S.time a))

/-- The future after the stop is a fresh curve of the word seen from there. -/
def Restart106 (k : ℝ) (w : Word) (b R : ℝ) (S : PrefixStop) :=
  let Q := (stageLaw k w).restrict (S.before (R*b))
  Given Q (record106 w S b) (fun a => a.liftedFuture (S.time a))
    (fun z => chordal k z.2) ∧
  AEMeasurable (freshChord k w) (Q.map (S.extremes b))

/-- The path without a good time has polynomially small mass. -/
def Errors106 (k : ℝ) (l r : List ℝ) (ε C c : ℝ) :=
  ∀ w, Input106 k l r w → ∀ b R, Radius106 w b R →
    (stageLaw k w).real {a | a.life = ⊤ ∧ ¬ ∃ t, Hit106 a b R ε t} ≤ C*R^(-c)

/-- Moving the sites to the two extremes costs a polynomially small distance. -/
def Price106 (k : ℝ) (l r : List ℝ) (ε C c : ℝ) :=
  ∀ w, Input106 k l r w → ∀ b R, Radius106 w b R →
    ∀ z v, Near106 l r b R ε z v →
      tv (chordal k v) (freshChord k w z) ≤ C*R^(-c)

end IGBlueprint.Lib.N10_6
