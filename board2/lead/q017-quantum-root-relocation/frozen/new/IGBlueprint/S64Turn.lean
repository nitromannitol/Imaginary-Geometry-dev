import IGBlueprint.S63Graphs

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

/-- 64.1. Translation by +1 in ℓ takes the older visit at −1
to the terminal one. The sign remains significant at K = 6. -/
theorem n64_1 (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, (fusedAt K w g u).turned := by
  sorry

/-- 64.3. The compact prefix in the parent includes the point
of landing. The list of targets and the angle are prescribed. -/
theorem n64_3 (K : ℝ) (w : Word) (z : SeedList) (θ : ℝ)
    (hK : narrow K) (hw : w.branching K) (hz : range z ⊆ H) (ht : θ ∈ strictAngles) :
    ∀ᵐ g ∂w.field K, ∀ i,
      let d := fusedAt K w g (z i)
      d.firstLanding θ ∧ ∀ s : Side, d.firstLanding (s.θ+π) := by
  sorry

end IGBlueprint
