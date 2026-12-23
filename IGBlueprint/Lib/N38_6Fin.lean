import IGBlueprint.Lib.N38_6FinDC
import IGBlueprint.Lib.N38_6FinIn
import IGBlueprint.Lib.N38_6FinStart

/-!
# Node 38.6: transfer of a maximal visit bound

The frozen statement, with `diskMultiplicity`, `planeMultiplicity` and `freshTip` written out. All steps are proved; neither
38.3 nor 24.4 is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib

/-- **38.6.** -/
theorem n38_6 (K ρ μ : ℝ) (M : ℕ) (hK : 4 < K) (hr : crit K < ρ)
    (hm : ∀ᵐ a ∂wpLaw K ρ μ, (∀ x ∈ (({pt 0,pole} : Region)ᶜ), a.path.visits x ≤ (M : ℕ∞)) ∧
      ∃ x ∈ (({pt 0,pole} : Region)ᶜ), a.path.visits x = (M : ℕ∞)) :
    (∀ w, ∀ v ∈ Icc (0 : ℝ) fullTurn, ∀ᵐ r ∂OneRadial K ρ (-μ) w v,
      ((∀ x ∈ disc \ {pt 0}, r.path.visits x ≤ (M : ℕ∞)) ∧ ∃ x ∈ disc \ {pt 0}, r.path.visits x = (M : ℕ∞)) ∧
        ∀ z ∈ unitCircle, z ≠ cpt (r.W 0) → r.path.visits z ≤ (↑(M-1 : ℕ) : ℕ∞)) ∧
    ∀ s, ∀ᵐ a ∂wpLaw K ρ μ,
      (a.η s ≠ 0 ∧ a.η s ∉ a.η '' Iio s) ∧ accesses (a.inv s) (pt (a.η s)) = {cpt (a.w s)} :=
  n38_6_of freshStep accessStep diskCount planeCount inwardStep gapStep startStep backStep K ρ μ M hK hr hm

end IGBlueprint.Lib.N38_6Fin
