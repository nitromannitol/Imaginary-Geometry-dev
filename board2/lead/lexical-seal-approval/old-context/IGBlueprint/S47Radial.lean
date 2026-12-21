import IGBlueprint.Candidates

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A regular arc on the exterior of the planar fill. The
other bank of the test disk cuts into the occupied side.
The sign is determined locally by that side. -/
def exposedArc (X : Curve) (s : Side) (a : Curve) :=
  let F := planarFill X.trace
  a.Simple ∧ a.trace ⊆ disc \ {X.finish} ∧ a.trace ⊆ frontier F ∧
  ∃ U f, StripChart f U a.start a.finish ∧ bank f s = a.openTrace ∧ U ⊆ interior F ∧
    ∃ B : Region, IsOpen B ∧ a.openTrace ⊆ B ∧ F ∩ B = closure U ∩ B

def originalPieces (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (g : HField) (X : Curve) :=
  ∀ s a, exposedArc X s a →
    let k := dual K
    let G := centeredOut k g
    ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1,
      ∃ i n, let Y := halfRay k s.θ (w.outerSteps K) (z i) G
             let b := (Ray.geometry hWin (z i) Y n).map (roundOut u)
             ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1, b.part r t = a.part p q

def preFusion (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (g : HField) :=
  let r := radialTarget K w u g
  let a := w.circular K u
  (8 ≤ K → ∀ t, ¬ r.allFused a t) ∧
  ∀ t, r.beforeFusion a t →
    r.untouched a t ∧ (r.freshBall t → r.stableAt t ∧ originalPieces K w u z g (r.arc t))

def beforeSelection (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (E : Set Candidate) :=
  (∀ d ∈ E, d.disintegrates K w u) ∧
  ∀ᵐ g ∂w.field K, ∀ d ∈ E, d.available K w g →
    d.comparison K w u g ∧ originalPieces K w u z g (d.cut K w u g) ∧
    ∀ t, d.represents K w u g t → (radialTarget K w u g).beforeFusion (w.circular K u) t →
      (d.banks K w u g).inCover u (d.cut K w u g)

/-- 47.2. The comparison family is fixed before sampling. E can
include words not subsequently chosen as radial comparisons. -/
theorem n47_2 (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (E : Set Candidate)
    (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) (hz : denseList hWin z)
    (hc : E.Countable) (he : ∀ d ∈ E, d.valid K w) :
    (∀ᵐ g ∂w.field K, preFusion K w u z g) ∧
    ∃ B, comparisons K w u B ∧ beforeSelection K w u z (E ∪ B) := by
  sorry

end IGBlueprint
