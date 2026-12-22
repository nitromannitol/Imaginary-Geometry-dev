import IGBlueprint.Lib.N27_3ShoreChartLaw
import IGBlueprint.Lib.N27_3CapWitness
import IGBlueprint.Lib.N27_3BoundsDefs

/-! The four records of the shore geometry of node 27.3: the inverted chart, the
image of the incoming line, the boundary data of the chart and the initial arcs. -/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open InteractingSLE

variable {k : ℝ} {g : GatePair}

/-- The forward chart of the record, inverted in the incoming line's own coordinate. -/
structure Uniformized (a : Stage) (K : ShoreKey k g) (φ : ℂ → ℂ) (r : ℝ) : Prop where
  ready : (chartWord K).ready
  collar : CollarMap φ r
  pos : 0 < r
  lim : ∀ w ∈ H ∪ Complex.ofReal '' Ioo (-r) r,
    Tendsto (fun z => keyF K (z + (g.y : ℂ))) (𝓝[H] (φ w)) (𝓝 w)
  deriv : ∀ w ∈ H, HasDerivAt (fun z => keyF K (z + (g.y : ℂ)))
    (Complex.exp (QuantumZipper.logDerivFwd (keyDrv K) (keyTime K)
      (φ w + ((g.y - g.x : ℝ) : ℂ)))) (φ w)
  logCont : ContinuousOn (fun z => QuantumZipper.logDerivFwd (keyDrv K) (keyTime K)
    (z + ((g.y - g.x : ℝ) : ℂ))) (φ '' H)
  argReal : ∀ v ∈ Ioo (-r) r, Tendsto (fun z => (QuantumZipper.logDerivFwd (keyDrv K)
    (keyTime K) (z + ((g.y - g.x : ℝ) : ℂ))).im) (𝓝[H] (φ v)) (𝓝 0)
  unzip : ∀ w ∈ H, a.unzip (keyTime K) (w + (keyShift K : ℂ)) =
    φ w + ((g.y - g.x : ℝ) : ℂ)

/-- The image of the incoming line: an arc from `0` to `yhit`, simple inside `H`. -/
structure HitArc (γ : ℝ → ℂ) (t yhit : ℝ) : Prop where
  pos : 0 < t
  cont : ContinuousOn γ (Ioo 0 t)
  inj : InjOn γ (Ioo 0 t)
  mapsH : MapsTo γ (Ioo 0 t) H
  start : Tendsto γ (𝓝[>] 0) (𝓝 0)
  finish : Tendsto γ (𝓝[<] t) (𝓝 (yhit : ℂ))

/-- The boundary data of the chart near the image of the incoming start and near the
landing point, seen from the side `s`, with the one-force weight `m`. -/
structure ChartHeights (K : ShoreKey k g) (s : Side) (m yhit : ℝ) : Prop where
  side : 0 < s.sign * yhit
  nearStart : ∀ᶠ v in 𝓝[≠] (0 : ℝ),
    (keyWord K).heights k (v + keyShift K) + tilt k g =
      if v < 0 then -lam k else lam k
  nearHit : ∀ᶠ v in 𝓝 yhit,
    (keyWord K).heights k (v + keyShift K) + tilt k g = s.sign * lam k * (1 + m)

/-- The initial arcs of the incoming curve are the preimages of the initial arcs
of `γ`. -/
def InitialArcs (d : Curve) (φ : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  ∀ u ∈ Ioo 0 t, ∃ v ∈ Ioc (0 : ℝ) 1,
    d.run 0 = pt 0 ∧ d.run v = pt (φ (γ u)) ∧ InjOn d.run (Icc 0 v) ∧
    d.run '' Icc 0 v = pt '' insert 0 ((fun w => φ (γ w)) '' Ioc 0 u)

end IGBlueprint.Lib.N27_3
