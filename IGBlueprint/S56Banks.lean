import IGBlueprint.S56BanksData
import IGBlueprint.Lib.N56_3Fin
import IGBlueprint.Lib.N56_14Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 56.3. Shrinking on both open parameters retains precisely
the tests with the contact strictly before the two exits. -/
theorem n56_3 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ,
      let a := sheets p (θ 0) (γ x 0) i
      let b := sheets p (θ 1) (γ x 1) j
      a.chartLaw p.q b ∧ b.chartLaw p.q a := by
  exact Lib.N56_3Fin.n56_3 p P θ h γ hp hk hg

/-- 56.14. For the physical plus logarithm the disk coordinate
is minus the exterior superscript. No use of a dimension formula
outside the indicated open height range. -/
theorem n56_14 (K ρ β : ℝ) (j : ℕ) (hK : 4 < K) (hr : crit K < ρ) (hj : 1 ≤ j) :
    let μ := -(inwardSeed K ((ρ+2)*lam K) (-β)).μ
    let k := dual K
    let Δ := forcedHeight K ρ j
    μ = -β/Real.sqrt K ∧ K*μ = -Real.sqrt K*β ∧
    (K = 8 → β = 1 → K*μ = -Real.sqrt 8 ∧ K*β = 8) ∧
    Δ = j*((ρ+2)*lam K) - period k/2 ∧
    (Δ ∈ Ioo 0 (2*lam K) → oneSidedDimension k Δ = circleDimension K ρ j) ∧
    (K < 8 → otherHeight K ρ 1 ∈ Ioo 0 (2*lam K) ∧
      oneSidedDimension k (otherHeight K ρ 1) = 2-8/K) ∧
    otherHeight 8 2 2 = 4*lam 8 := by
  exact Lib.N56_14Fin.n56_14 K ρ β j hK hr hj

end IGBlueprint
