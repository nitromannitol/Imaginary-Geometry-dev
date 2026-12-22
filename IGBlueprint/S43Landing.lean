import IGBlueprint.HalfRays
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.S27Arrival
import IGBlueprint.S28Graph
import IGBlueprint.S25Interior
import IGBlueprint.Lib.N43_2FinTop

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 43.1. The earlier point r and the neighborhood are arbitrary
within a single excursion. The own capacity is the chordal one. -/
theorem n43_1 (k θ : ℝ) (b : Steps) (z : ℕ → ℂ) (hk : flowing k) (hb : b.valid)
    (hr : (b.word k 0 θ).ready) (hz : denseList hWin z) :
    (∀ n, HalfVersion k θ b (z n) (halfRay k θ b (z n))) ∧
    (∀ᵐ h ∂b.law, (boundarySample k θ b h).interiorPieces id
      (geometries hWin z (fun n => halfRay k θ b (z n) h))) ∧
    conditionalHelpers k θ := by
  exact (Lib.N43_1Fin.n43_1_of n27_3 n28_3) k θ b z hk hb hr hz

/-- 43.2. A harmonic-null subset of an open step has Lebesgue-null
preimage on the real axis. The last clause excludes the pole for a
constant half-plane height in the indicated variance regime. -/
theorem n43_2 (k θ : ℝ) (b : Steps) (z : ℂ) (hk : flowing k) (hb : b.valid)
    (hz : z ∈ H) :
    let R := halfRay k θ b z
    let c := halfPath k θ b z
    HalfVersion k θ b z R ∧ (∀ᵐ h ∂b.law, Ray.closedAt hWin z (R h) (c h)) ∧
    (∀ U a d f, StripChart f U a d →
      (∀ᵐ h ∂b.law, directedLimit atTop (fun n => (Ray.geometry hWin z (R h) n).map f)
        ((c h).map f)) ∧
      ∀ A : Set ℝ, Disjoint A (b.changes : Set ℝ) → volume A = 0 →
        ∀ᵐ h ∂b.law, f (c h).finish ∉ f '' (realPt '' A)) ∧
    (2 < k → b.level → ∀ᵐ h ∂b.law, (c h).finish ≠ pole) := by
  exact Lib.N43_2Fin.n43_2 n25_6 k θ b z hk hb hz

end IGBlueprint
