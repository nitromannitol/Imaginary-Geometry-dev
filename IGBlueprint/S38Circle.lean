import IGBlueprint.S38CircleData
import IGBlueprint.Lib.N38_3FinTop
import IGBlueprint.Lib.N38_6Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 38.3. A left adjacent force has gap 2π in the disk. -/
theorem n38_3 (K ρ μ w : ℝ) (hK : 4 < K) (hr : crit K < ρ) :
    ∀ᵐ r ∂OneRadial K ρ μ w fullTurn,
      let A := r.firstCircle true
      let B := r.firstCircle false
      (avoid K ≤ ρ → A = ∅) ∧
      (ρ < avoid K → dimH A = ENNReal.ofReal (forcedDim K ρ)) ∧
      (K < 8 → dimH B = ENNReal.ofReal (2-8/K)) ∧
      (8 ≤ K → hasArc B ∧ ∃ z ∈ B, 2 ≤ r.path.visits (pt z)) := by
  exact Lib.N38_3Fin.n38_3 K ρ μ w hK hr

/-- 38.6. In reciprocal coordinates the angular drift changes
sign. The initial disk gap includes both endpoints. -/
theorem n38_6 (K ρ μ : ℝ) (M : ℕ) (hK : 4 < K) (hr : crit K < ρ)
    (hm : ∀ᵐ a ∂wpLaw K ρ μ, planeMultiplicity a M) :
    (∀ w, ∀ v ∈ Icc (0 : ℝ) fullTurn,
      ∀ᵐ r ∂OneRadial K ρ (-μ) w v, diskMultiplicity r M) ∧
    ∀ s, ∀ᵐ a ∂wpLaw K ρ μ,
      a.freshTip s ∧ accesses (a.inv s) (pt (a.η s)) = {cpt (a.w s)} := by
  exact Lib.N38_6Fin.n38_6 K ρ μ M hK hr hm

end IGBlueprint
