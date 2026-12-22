import IGBlueprint.S63GraphsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Fusion

def rootRay (d : Fusion) (θ : ℝ) : Arrival :=
  let k := dual d.K
  let c := d.side.rootHeight d.K-period k
  ⟨k,θ,StepConstant c,Complex.I,shift d.unsigned (-period k)⟩

def intrinsic (d : Fusion) :=
  rootBanks d.K d.side Complex.I d.unsigned

def turned (d : Fusion) :=
  let k := dual d.K
  d.oneTurn ∧ d.marked ∧
  (coverShift 1 d.rMinus = d.rPlus ↔ d.side = .right) ∧
  (coverShift (-1) d.rMinus = d.rPlus ↔ d.side = .left) ∧
  (∀ s I T, d.oldLap s I T → s = d.side) ∧
  ∀ θ, let a := d.rootRay θ
       let c := d.side.select (-lam d.K) (lam d.K-period k) + θ*chi k
       (∀ x, a.angleData.value x = c) ∧ boundaryValue a.angleField univ c

def firstLanding (d : Fusion) (θ : ℝ) :=
  let a := d.rootRay θ
  let b := outwardArrival d.K d.w d.u θ d.g
  let q := a.stem.map d.chart
  a.regularHit ∧ q.finish ∈ half \ {d.past.finish} ∧
  (∃ c ∈ radialComparisons d.K d.w d.u, d.before c ∧ ∃ s, d.outerCollar c s a.x) ∧
  (∃ i, (q.map exchange).StrictPrefix (Ray.geometry hWin b.z b.ray i)) ∧
  ∀ s : Side, θ = s.θ+π →
    let A := (d.intrinsic s).map (coverOut Complex.I)
    A.through (frontier half) = a.stem

end Fusion

end IGBlueprint
