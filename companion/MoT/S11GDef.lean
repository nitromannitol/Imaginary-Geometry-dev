import IGBlueprint.Chordal

/-! # Words for piece 11-G (the germ of the forced chord)

A chord of law `adjLaw k l r` is the path of a stage `a` of law `stageLaw k (.adjacent l r)` (this is the
definition of `adjLaw`). The stage carries the driver `a.W`, the force points `a.V s i` and the trace `a.η`,
all in capacity time. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal
open IGBlueprint

namespace MoT.S11G

/-- The past up to capacity time `t`: the σ-algebra of the driver, of all force points and of the trace on
`[0, t]`. -/
@[instance_reducible] def past (t : ℝ≥0) : MeasurableSpace Stage :=
  ⨆ s : {s : ℝ≥0 // s ≤ t},
    MeasurableSpace.comap (fun a : Stage => (a.W s.1, (fun i j => a.V i j s.1), a.η s.1)) inferInstance

/-- The initial germ: what is known at every positive time. -/
@[instance_reducible] def germ : MeasurableSpace Stage := ⨅ t : {t : ℝ≥0 // 0 < t}, past t.1

/-- The rescaled chord `c/ε` in its own capacity time `u ∈ [0, ∞]`: at `u < ∞` it is at `η(ε² u)/ε`, and at
`u = ∞` it is at the point `∞` of the sphere. -/
def zoom (a : Stage) (ε : ℝ) (u : ℝ≥0∞) : Sph :=
  if u = ⊤ then pole else pt (a.η (ε ^ 2 * u.toReal).toNNReal / ε)

/-- The uniform spherical distance, over the compactified time `[0, ∞]`, between `c/ε` and the same curve
stopped at its time `t/ε²` (the time `t` of `c`). -/
def cutError (a : Stage) (t : ℝ≥0) (ε : ℝ) : ℝ :=
  ⨆ u : ℝ≥0∞, sdist (zoom a ε u) (zoom a ε (min u (ENNReal.ofReal (t / ε ^ 2))))

end MoT.S11G
