import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Laws

/-! Copies from `IGBlueprint/Curves.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev Sph := OnePoint ℂ
def pole : Sph := OnePoint.infty
def pt (z : ℂ) : Sph := OnePoint.some z

def value (p : Sph) : ℂ := p.elim 0 id

/-- Great-circle distance under stereographic projection to the unit sphere. -/
def sdist (x y : Sph) : ℝ :=
  let g := fun z : ℂ => Real.sqrt (1 + ‖z‖ ^ 2)
  2 * Real.arcsin (x.elim (y.elim 0 (fun w => 1 / g w))
    (fun z => y.elim (1 / g z) (fun w => ‖z - w‖ / (g z * g w))))

abbrev RawCurve := C(unitInterval, Sph)

def matchCost (f g : RawCurve) : ℝ :=
  sInf {r | ∃ e : unitInterval ≃o unitInterval,
    r = sSup (range fun u => sdist (f u) (g (e u)))}

def Curve := Quot (fun f g : RawCurve => matchCost f g = 0)

namespace Curve

def ofRaw : RawCurve → Curve := Quot.mk (fun f g : RawCurve => matchCost f g = 0)

/-- Invalid inputs are never used to represent a trace. -/
def ofFun (f : ℝ → Sph) : Curve :=
  ofRaw (Classical.epsilon (fun p : RawCurve => ∀ u, p u = f u))

def fd (a b : Curve) : ℝ := matchCost (Quot.out a) (Quot.out b)

/-- Borel structure for the uniform Fréchet metric. -/
instance : MeasurableSpace Curve :=
  MeasurableSpace.generateFrom {A | ∃ a r, A = {b | fd a b < r}}

end Curve

end IGBlueprint

end

end
