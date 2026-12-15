import IGBlueprint.LandingCharts

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Physical θ ∈ [π/2,3π/2]. Both the boundary data and field
are centered in the outward chart before inserting θ-π. -/
def outwardArrival (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (g : HField) : Arrival :=
  ⟨dual K,θ-π,w.outerSteps K,-u⁻¹,centeredOut (dual K) g⟩

namespace Arrival

def pieces (a : Arrival) :=
  (∀ j ≤ a.turns, (a.word j).legal ∧
    (a.copy j).start = realPt a.x ∧
    (a.copy j).finish = (if j < a.turns then realPt a.x else pole)) ∧
  (a.index ≤ 0 → a.chosen = .right ∧ (a.turns : ℤ) = -a.index) ∧
  (1 ≤ a.index → a.chosen = .left ∧ (a.turns : ℤ) = a.index-1) ∧
  a.completed.start = pt a.z ∧ a.completed.finish = pole

def conditionalSlit (A : HField → Arrival) (narrowRange : Prop) (J : Measure HField) :=
  ∀ᵐ g ∂J, let a := A g
           a.jumpLaw ∧ a.atSeam a.seam ∧
           HasLawOn J (fun h => (A h).unzipped) a.slitData.law ∧
           HasLawOn J (fun h => (A h).viewed .right) (a.viewedData .right).law ∧
           (narrowRange → a.pieces ∧
             ∀ j ≤ a.turns, PathOf a.k (a.word j) J
               (fun h => (A h).layer j) (fun h => (A h).chord j))

end Arrival

def returnLaw (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) :=
  let A := outwardArrival K w u θ
  let P := (w.field K).restrict {g | (A g).regularHit}
  Conditional P (Arrival.record ∘ A) id (fun _ => Arrival.conditionalSlit A (w.returnRange K)) ∧
  (w.returnRange K →
    Recovers P (fun g => ((A g).record,(A g).unzipped)) (fun g => (A g).completed) ∧
    ∀ᵐ g ∂P, let a := A g
             a.pieces ∧ (6 ≤ K → a.turns = 0 ∧ a.completed.Simple))

/-- 62.5. All layers are functions of a single unzipped field.
Only the middle range of cumulatives requires the chord graphs. -/
theorem n62_5 (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (hK : narrow K)
    (hw : w.branching K) (hu : u ∈ H) (ht : θ ∈ Icc (π/2) (3*π/2)) :
    returnLaw K w u θ := by
  sorry

end IGBlueprint
