import IGBlueprint.HighOrder

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def highConclusion (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  highOrder K w (highFill K w) ∧
    (∀ G, highOrder K w G → G =ᵐ[w.field K] highFill K w) ∧
    realizesHigh K w U f ∧ reverseHigh K w U f

/-- 44.1. The filling is in the original forward chart. The order of
any prescribed dense family fixes the entire physical area path. -/
theorem n44_1 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (hK : 8 ≤ K) (hw : w.twoEnded K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) : highConclusion K w U f := by
  sorry

def highProjections (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  let G := highFill K w
  let P := w.field K
  physicalFilling K w G f U ∧
    (∀ᵐ h ∂P, (G h).times pole = {1}) ∧
    (∀ v ∈ closure half, ∀ᵐ h ∂P, (G h).projectsTo half v (targetBranch K w v h)) ∧
    (w.filling K → G =ᵐ[P] graphPath K w ∧ filledTargets K w)

/-- 44.2. Each target can have its own null set. -/
theorem n44_2 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (hK : 8 ≤ K) (hw : w.twoEnded K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) :
    highProjections K w U f ∧ highConclusion K w U f ∧
      highProjections K (w.complement K) U (f ∘ exchange) := by
  sorry

def betweenArms (K : ℝ) (w : Word) (z : ℂ) (h : HField) :=
  let p := matchingPair K w z h
  let L := p.1.path
  let R := p.2.path
  let c := highFill K w h
  let E := linePiece (value L.finish).re (value R.finish).re
  let A := openingSide p
  L.finish ≠ R.finish ∧ L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
  L.Simple ∧ R.Simple ∧ (L.rev.join R).Simple ∧ Crosscut half (L.rev.join R) ∧
    JordanDisk A ∧ frontier A = E.trace ∪ L.trace ∪ R.trace ∧
    (c.through {pt z}).trace = closure A ∧ ∃! t, t ∈ c.times (pt z)

/-- 44.3. The complementary interval includes both endpoints.
Jordan assertions transport under the closed Jordan chart f. -/
theorem n44_3 (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (hK : 8 ≤ K) (hw : w.filling K) (hn : w.nonneg) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) :
    let B := fun j F => highConclusion K j U F ∧ highProjections K j U F ∧
      ∀ z ∈ H, ∀ᵐ h ∂j.field K, betweenArms K j z h
    B w f ∧ B (w.complement K) (f ∘ exchange) := by
  sorry

end IGBlueprint
