import IGBlueprint.Arms

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! In the translated exponential chart the marked lower point is
zero, the old seed infinity and the old target -1. The unused side is
then normalized by sending w to zero and the marked point to infinity. -/

def critical (K : ℝ) := adjLaw K (crit K) (crit K)

def stripCounter (K : ℝ) := inChart (translate (-1) ∘ exchange) (critical K)

def beforeZero (c : Curve) := c.through {pt 0}
def afterZero (c : Curve) := c.after (beforeZero c)

def residual (K : ℝ) (a : Curve) :=
  let w : Word := ⟨[(0,crit K)],[(0,0),((oldEnd a)⁻¹,crit K)]⟩
  chordIn (incomingChart a ∘ translate (oldEnd a) ∘ exchange) K w

def interiorBoundary (c : Curve) (z : Sph) (a : Curve) :=
  ∃ U, IsComp (half \ c.trace) U ∧ z ∈ closure U ∧ frontier U ∩ half = a.trace ∩ half

def critSplit (c : Curve) (a : Arms) :=
  pt 0 ∈ c.trace ∧ landed a.1 ∧ a.2.start = a.1.finish ∧ a.2.finish = pt 0 ∧
  interiorBoundary (beforeZero c) (realPt (-1)) a.1 ∧
  interiorBoundary (afterZero c) pole a.2 ∧
  frontierOrder (escaping a.1) (alongRay .right) (beforeZero c) ∧
  frontierOrder ((futureLeft a).map (translate (-(oldEnd a.1 : ℂ))))
    (alongRay .right) ((afterZero c).map (toFuture a))

def independentPieces (μ : Measure Curve) (D₀ : Set Chamber) (K : Chamber → Measure Curve) :=
  (∀ C ∈ D₀, HasLawOn μ C.piece (K C)) ∧
  ∀ n : ℕ, ∀ f : Fin n → Chamber, Function.Injective f → (∀ i, f i ∈ D₀) →
    iIndepFun (fun i => (f i).piece) μ

/-- 17.1. The actual entry and exit points and the original connectors
are included. Independence is joint over both sides of the cut. -/
theorem n17_1 (K : ℝ) (hK : narrow K) :
    let P := stripCounter K
    ∃ F : Curve → Arms, HasLawOn P F (stripArms (dual K)) ∧
      Recovers P beforeZero (Prod.fst ∘ F) ∧
      (∀ᵐ c ∂P, critSplit c (F c)) ∧
      Given P (fun c => (beforeZero c,(F c).1)) afterZero (residual K ∘ Prod.snd) ∧
      Conditional P F id (fun a μ => independentPieces μ (pastGaps a ∪ actualFuture a)
        (fun C => inChart C.chart (critical K))) := by
  sorry

end IGBlueprint
