import IGBlueprint.Lenses

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace PlaneRay

def freshTip (e : PlaneRay) (t : ℝ) :=
  e.η t ≠ 0 ∧ e.η t ∉ e.η '' Iio t

def outerArc (e : PlaneRay) (t : ℝ) (s : Side) :=
  Curve.ofFun fun u => e.inv t (cpt (e.v t + u*(e.X t - s.select 0 fullTurn)))

def banksAt (e : PlaneRay) (t : ℝ) :=
  let R := {v | v < t ∧ ∃ u < v, e.η u = e.η v}
  e.X t ∈ Ioo 0 fullTurn ∧
  ((R = ∅ ∧ ∀ s, e.outerArc t s = e.prefixTo t) ∨
    ∃ v u s, IsGreatest R v ∧ IsGreatest {r | r < v ∧ e.η r = e.η v} u ∧
      e.inv t (cpt (e.v t)) = pt (e.η u) ∧
      e.outerArc t s = e.portion u t ∧ e.outerArc t s.opp = e.portion v t)

end PlaneRay

end IGBlueprint
