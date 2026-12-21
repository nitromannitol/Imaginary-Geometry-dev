import IGBlueprint.Outward

/-! The literal unfolding of the frozen outward assertions in a
preceding acyclic module. All five equivalences are definitional and
are checked against S42Continuation in its complete import context. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Spec

def recordsOnly (q : Curve) :=
  ∀ e : Side, ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, s < t →
    ∀ x ∈ e.ray, ∀ y ∈ e.ray, q.run s = realPt x → q.run t = realPt y → |x| < |y|

def avoidsVertices (c : Outward) (k : ℝ) (u : BoundaryPlan) :=
  ∀ i, u[c.index]? = some i → c.state.runs k i.θ →
    let a := c.state.strand k i.θ
    ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ min (i.test c.log a) a.life →
      a.η t ∉ Complex.ofReal '' (c.state.turn k i.θ).marks

def heights (c : Outward) (k : ℝ) (b : Steps) (u : BoundaryPlan) :=
  let d := c.state
  (∀ x ∉ d.w.marks, ∀ y ∉ b.changes, d.chart (realPt x) = realPt y →
    realPt y ∉ d.past.trace → d.w.heights k x - d.last*chi k = b.value y) ∧
  ∀ i ∈ u, ∀ s : Side, ∀ x ∈ s.ray, x ∉ (d.turn k i.θ).sites s →
    d.chart (realPt x) ∈ d.past.trace → avoid k ≤ (d.turn k i.θ).cum s |x|

def works (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) :=
  let c := Outward.result k b u h
  let q := c.state.past
  c.ended u ∧ q.start = pt 0 ∧ q.trace ⊆ closure half ∧
    (q.Nontrivial → q.Simple) ∧ recordsOnly q ∧
    (u.complete → q.finish = pole) ∧
    ∀ n, let a := Outward.atStage k b u h n
         avoidsVertices a k u ∧ (a.state.done = false → heights a k b u)

/-- Exact active law, including finite thresholds. Test the ambient
law off the entire record as well. The projection assertion includes
the avoidance event, even on samples where no record is disclosed. -/
def cutLaw (k : ℝ) (b : Steps) (f : HField → Outward) :=
  let P := b.law
  let Q := P.restrict {h | (f h).state.done = false}
  let Z := Outward.info ∘ f
  let Y := fun h => (Z h, (f h).state.w,(f h).state.last)
  let A := fun h => H \ (f h).state.past.finiteTrace
  Recovers P id Z ∧
    Given Q Y (fun h => shift (f h).state.h ((f h).state.last * chi k))
      (fun z => z.2.1.field k) ∧
    (∃ M, GreenGiven P (readSigma P Z) id M A ∧ ∀ᵐ h ∂P, HarmonicDist (M h) (A h)) ∧
    ∀ (n : ℕ) (v : Fin n → HTest), OrthonormalTests v →
      let safe := fun h => ∀ i, tsupport (v i) ⊆ A h
      Recovers P (remainder v b.mean) (fun h => if safe h then some (Z h) else none)


end IGBlueprint.Lib.N42_1Spec
