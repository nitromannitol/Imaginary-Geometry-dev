import IGBlueprint.S62ChordsData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Use x = 0 for the temporary closing in the common-root chart.
The sided profile and the color are two different indices.
The positive profile is Side.right. Color L is also Side.right
in the outward frame and thus has physical angle π/2. -/

def rootBanks (K : ℝ) (s : Side) (u : ℂ) (h : HField) :=
  geometricBanks K (s.rootWord K) (-u⁻¹) (rootSigned K 0 h)

def rootPhysical (K : ℝ) (s : Side) (u : ℂ) (h : HField) :=
  (rootBanks K s u h).projected (coverOut (-u⁻¹))

def rootArrival (K : ℝ) (s : Side) (u : ℂ) (e : Side) (h : HField) : Arrival :=
  ⟨dual K,e.θ+π,StepConstant (s.rootHeight K),u,h⟩

def rootNative (K : ℝ) (s : Side) (u : ℂ) (e : Side) (h : HField) : Arrival :=
  let P := period (dual K)
  ⟨dual K,e.θ+π,StepConstant (s.rootHeight K-P),u,shift h (-P)⟩

def cornerTest := rootArrival (16/3) .right Complex.I .right
def cornerLaw := Side.right.rootLaw (16/3)

def succeeds (h : HField) (e : Side) :=
  (cornerTest h).singleCompletion e =
    rootPhysical (16/3) .right Complex.I h .right

def bothHalves :=
  cornerLaw {h | (cornerTest h).jumps = (0,lam 3)} = 1/2 ∧
  cornerLaw {h | (cornerTest h).jumps = (lam 3,0)} = 1/2

def fiveRootTest (e : Side) (h : HField) :=
  let a := rootNative 5 .right Complex.I e h
  let X := rootPhysical 5 .right Complex.I h e
  let P := period (dual 5)
  a.jumpLaw ∧ a.completed = X ∧ a.chosen = .left ∧
    (e = .right →
      a.c = P/4 ∧ a.index = 1 ∧ a.jumps = (P,P/2) ∧
      a.turns = 0 ∧ (∀ s, (a.singleWord s).legal) ∧
      a.singleCompletion .left = X ∧ a.singleCompletion .right ≠ X) ∧
    (e = .left →
      a.c = 3*P/4 ∧ a.index = 2 ∧ a.jumps = (3*P/2,0) ∧
      a.turns = 1 ∧ (a.inSlit 0).start = pt 0 ∧ (a.inSlit 0).finish = realPt (-a.width) ∧
      2 ≤ X.visits (realPt a.x) ∧ (a.singleWord .left).legal ∧
      (a.singleCompletion .left).visits (realPt a.x) = 1 ∧ a.singleCompletion .left ≠ X)

end IGBlueprint
