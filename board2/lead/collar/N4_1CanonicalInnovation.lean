import IGBlueprint.Lib.N4_1ProtectedStoppedControls

/-! The image Brownian innovation is read from finitely many stopped
scalar chart observations and their initial values. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω ι : Type} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}

def imageInnovation (q : ℝ) (b : ι → ℝ) (U : ℝ≥0 → Ω → ℝ)
    (V : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (U t ω-U 0 ω-∑ i,(-b i/2)*(V i t ω-V i 0 ω))/Real.sqrt q

theorem stopped_imageInnovation {U : ℝ≥0 → Ω → ℝ} {V : ι → ℝ≥0 → Ω → ℝ}
    (hU : StoppedScalarRead 𝓕 σ U) (hV : ∀ i, StoppedScalarRead 𝓕 σ (V i))
    (q : ℝ) (b : ι → ℝ) :
    StoppedScalarRead 𝓕 σ (imageInnovation q b U V) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    have h0 : Measurable[𝓕 t] (U 0) := (hU.adapted 0).measurable.mono (𝓕.mono (bot_le : (0:ℝ≥0)≤t)) le_rfl
    have hV0 (i : ι) : Measurable[𝓕 t] (V i 0) :=
      ((hV i).adapted 0).measurable.mono (𝓕.mono (bot_le : (0:ℝ≥0)≤t)) le_rfl
    exact (((hU.adapted t).measurable.sub h0).sub (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (((hV i).adapted t).measurable.sub (hV0 i)))).div_const _ |>.stronglyMeasurable
  · intro ω
    exact (((hU.continuous ω).sub continuous_const).sub (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((hV i).continuous ω).sub continuous_const))).div_const _
  · intro t ω
    unfold imageInnovation
    rw [hU.frozen t ω]
    simp_rw [fun i => (hV i).frozen t ω]

@[simp] theorem imageInnovation_zero (q : ℝ) (b : ι → ℝ) (U : ℝ≥0 → Ω → ℝ)
    (V : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) : imageInnovation q b U V 0 ω=0 := by simp [imageInnovation]

theorem StoppedScalarRead.inv_of_ne {Y : ℝ≥0 → Ω → ℝ} (h : StoppedScalarRead 𝓕 σ Y)
    (hne : ∀ t ω, Y t ω≠0) : StoppedScalarRead 𝓕 σ (fun t ω => (Y t ω)⁻¹) :=
  ⟨fun t => ((h.adapted t).measurable.inv).stronglyMeasurable,
    fun ω => (h.continuous ω).inv₀ (fun t => hne t ω),fun t ω => congrArg Inv.inv (h.frozen t ω)⟩

end IGBlueprint.Lib.N4_1
