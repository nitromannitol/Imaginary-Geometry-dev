import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HighCodes
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Fillings
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S18Data

/-! Copies from `IGBlueprint/HighOrder.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev ArmPair := MatchedArm × MatchedArm

def prolonged (a : MatchedArm) :=
  cayley '' a.path.trace ∪
    (fun r : ℝ => r*cayley a.path.finish) '' Icc 1 2

def openingSide (a : ArmPair) : Region :=
  let E := Metric.ball (0 : ℂ) 2 \ (prolonged a.1 ∪ prolonged a.2)
  half ∩ cayley ⁻¹' connectedComponentIn E (-1)

def matchingOrder (K : ℝ) (w : Word) (g : HField) (z : SeedList) : LeafOrder :=
  fun i j => pt (z i) ∈ openingSide (matchingPair K w (z j) g)

def highPast (K : ℝ) (w : Word) (g : HField) (z : ℂ) (c : Curve) :=
  let T := c.firstTime {pt z}
  let W := matchingPair K w z g
  c.times (pt z) = {T} ∧ (c.part 0 T).trace = closure (openingSide W) ∧
    half ∩ frontier (c.part 0 T).trace = half ∩ (W.1.path.trace ∪ W.2.path.trace)

def agreesWithOrder (U : Window) (f : SphereMap) (z : SeedList)
    (o : LeafOrder) (v : ℝ → Sph) :=
  ∃ c : Curve, c.start = f (pt 0) ∧ c.finish = f pole ∧
    c.trace = closure (onSphere U) ∧ areaClock U c v ∧
    ∃ t : ℕ → ℝ, (∀ i, t i ∈ Ioo 0 (areaLength U) ∧ v (t i) = f (pt (z i))) ∧
      ∀ i j, o i j ↔ t i < t j

def highOrder (K : ℝ) (w : Word) (G : HGraph) :=
  let P := w.field K
  Measurable G ∧ Recovers P G id ∧
    (∀ᵐ g ∂P, (G g).start = pt 0 ∧ (G g).finish = pole ∧ (G g).trace = closure half) ∧
    (∀ z ∈ H, ∀ᵐ g ∂P, highPast K w g z (G g)) ∧
    ∀ z, inHalf z → ∀ᵐ g ∂P, let r := matchingOrder K w g z
      strictDense r ∧ (G g).denseVisits z ∧ (G g).visitOrder z = r

def highFill (K : ℝ) (w : Word) := Classical.epsilon (highOrder K w)

def realizesHigh (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  let P := w.field K
  let c := fun g => (highFill K w g).map f
  let a := areaPath U ∘ c
  AEMeasurable a P ∧ Recovers P a id ∧ (∀ᵐ g ∂P, (c g).fillsByArea U) ∧
  (∀ α, Lift (points U) (localCoord (InverseOn f half)) α →
    let F := fieldIn U f α K
    Recovers P F a ∧ Recovers P a F) ∧
  ∀ z, inHalf z → ∀ᵐ g ∂P,
    let o := matchingOrder K w g z
    agreesWithOrder U f z o (a g) ∧ ∀ v, agreesWithOrder U f z o v → v = a g

def reverseHigh (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  let j := w.complement K
  let P := w.field K
  HasLawOn P (exchangeSigned K) (j.field K) ∧
    ∀ᵐ g ∂P,
      let a := highFill K w g
      let b := highFill K j (exchangeSigned K g)
      b.map exchange = a.rev ∧
        ∀ t, areaPath U (b.map (f ∘ exchange)) t =
          areaPath U (a.map f) (areaLength U - t)

end IGBlueprint

end

end
