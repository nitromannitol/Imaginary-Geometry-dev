import IGBlueprint.Lib.N4_1AmbientLaunchReferenceCancellation

/-! On a successful comparison the original full conditional mean is
its common reference scalar minus the actual tested point correction. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω} {Z : Ω → Curve} {E : Set Ω}
    {M₀ Mloc Jref : Ω → ℝ} {j : Curve → ℝ} {m : ℝ} {d : Ω → ℝ}

theorem ambient_launch_success_mean (hPQ : P≪Q) (hMean : Mloc=ᵐ[Q] fun ω => m-Jref ω-d ω)
    (hLocal : ∀ᵐ ω ∂P,ω∈E → Mloc ω=M₀ ω)
    (hRef : ∀ᵐ ω ∂Q,ω∈E → Jref ω=j (Z ω)) :
    ∀ᵐ ω ∂P, ω∈E → M₀ ω=m-j (Z ω)-d ω := by
  filter_upwards [hPQ.ae_le hMean,hLocal,hPQ.ae_le hRef] with ω hm hl hr hω
  rw [←hl hω,hm,hr hω]

end IGBlueprint.Lib.N4_1
