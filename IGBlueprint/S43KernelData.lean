import IGBlueprint.HighCodes
import IGBlueprint.S26Reflection

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- No singular harmonic remainder at an exceptional access. In
each component the complete corrected mean is the bounded Poisson
solution for a finite list. The signed chart uses χ(K). -/
def poissonPieces (K : ℝ) (A : Set ℂ) (M : HField) :=
  HarmonicDist M A ∧ ∀ V, IsComp A V →
    ∃ (f : SphereMap) (α : ℂ → ℝ) (b : Steps),
      Extended f half (pt '' V) ∧ Lift H (localCoord f) α ∧ b.valid ∧
      coordField hWin (localCoord f) α (chi K) M = regular hWin b.mean

def inheritsOn (U A : Set ℂ) (old M : HField) :=
  ∀ r f, bankChart U r f → MapsTo f (halfDisk r) A →
    ∀ s ∈ Ioo 0 r, oddAcross s (hvalue (M-old) ∘ f)

def outsidePair (Y : MatchedArm × MatchedArm) :=
  H \ (Y.1.path.finiteTrace ∪ Y.2.path.finiteTrace)

def jointArms (K : ℝ) (w : Word) (z : ℂ) :=
  let P := w.field K
  let G := matchingPair K w z
  let A := outsidePair ∘ G
  ∃ M : HField → HField, GreenGiven P (readSigma P G) id M A ∧
    (∀ᵐ h ∂P, poissonPieces K (A h) (M h) ∧
      inheritsOn H (A h) (regular hWin (w.mean K)) (M h)) ∧
    ∀ e : Side,
      let B := fun h => e.select (G h).1 (G h).2
      let U := fun h => H \ (B h).path.finiteTrace
      ∃ T : HField → HField, GreenGiven P (readSigma P B) id T U ∧
        (∀ᵐ h ∂P, HarmonicDist (T h) (U h) ∧ inheritsOn (U h) (A h) (T h) (M h))

end IGBlueprint
