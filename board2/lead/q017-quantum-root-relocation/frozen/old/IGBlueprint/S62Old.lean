import IGBlueprint.S62Chords

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Arrival

/-- Continuous inverse charts at all old accesses. Each
half-collar embeds there separately. The other physical image
of a point need not be absent from the same slit. -/
def oldCollars (a : Arrival) :=
  let F := a.stem.hydroChart
  a.atSeam a.seam ∧ ∀ s, ∀ x ∈ uIoo a.seam (a.port s),
    ∃ δ > 0, InjOn F (pt '' (Metric.closedBall (x : ℂ) δ ∩ closure H))

def oldLifts (a : Arrival) :=
  let P := coverOut (-a.z⁻¹)
  ∃ (L : BankPair) (t : Side → ℝ),
    ((L .left).map (coverShift 1) = L .right ∨
      (L .left).map (coverShift (-1)) = L .right) ∧
    (∀ s, (L s).Simple ∧ (L s).start = pt 0 ∧ (L s).openTrace ⊆ half ∧
      ContinuousOn P (L s).trace ∧ (L s).map P = a.stem ∧
      t s ∈ Ico 0 1 ∧ ((L s).part (t s) 1).map P = a.bankArc a.seam s) ∧
    let A := fun s => (L s).part (t s) 1
    (A .left).trace ∩ (A .right).trace = {(A .left).start} ∧
    (A .left).start = (A .right).start

def nearEnd (a : Arrival) := a.chosen.sign*(a.seam-a.port a.chosen)

def oldFacing (a : Arrival) (j : ℕ) :=
  let C := a.inSlit j
  let q := a.copy j
  let E := Ioo (-a.width) a.nearEnd
  let T := fun x => if j < a.turns then a.width*x/(x+a.width) else x
  Disjoint C.realTrace (Ioc a.nearEnd 0 \ {0}) ∧
  realPt a.nearEnd ∉ C.trace ∧
  (∀ x ∈ E, (a.word j).cum .left |T x| = -2+(j+1 : ℝ)*period a.k/lam a.k) ∧
  (∀ p ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo p 1,
    ∀ x ∈ E, ∀ y ∈ E, C.run p = realPt x → C.run t = realPt y → y < x) ∧
  (j < a.turns → q.start = realPt a.x ∧ q.finish = q.start ∧
    InjOn q.run (Ico (0 : ℝ) 1) ∧ InjOn q.run (Ioc (0 : ℝ) 1))

end Arrival

/-- 62.7. Normalize to the eastern launch. The first clause
about the old banks does not require a chord construction. -/
theorem n62_7 (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) :
    ∀ᵐ g ∂w.field K,
      let a := outwardArrival K w u θ g
      a.regularHit → a.oldCollars ∧ a.oldLifts ∧
        (w.returnRange K → ∀ j ≤ a.turns, a.oldFacing j) := by
  sorry

end IGBlueprint
