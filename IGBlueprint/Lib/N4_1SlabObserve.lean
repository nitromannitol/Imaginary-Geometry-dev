import IGBlueprint.Lib.N4_1SlabRead
import IGBlueprint.Lib.N4_1SlabMotion

/-! Adaptedness of the image innovation follows directly from observations
at the stopped time and time zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0} {p : ∀ ω, SharedSlab ι (σ ω)}

theorem adapted_of_observations (q : ℝ) (b : ι → ℝ)
    (hs : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (ha : StronglyAdapted 𝓕 fun t ω => (p ω).a (cut (σ ω) t))
    (hh : StronglyAdapted 𝓕 fun t ω => (p ω).curvature q (cut (σ ω) t))
    (hc : StronglyAdapted 𝓕 fun t ω => (p ω).s (cut (σ ω) t))
    (hw : StronglyAdapted 𝓕 fun t ω => (p ω).W ((p ω).s (cut (σ ω) t)))
    (hv : ∀ i, StronglyAdapted 𝓕 fun t ω => (p ω).V ((p ω).s (cut (σ ω) t)) i) :
    AdaptedChart 𝓕 p q b := by
  refine ⟨hs,ha,hh,?_,hc⟩
  intro t
  have h0 : Measurable[𝓕 t] fun ω => (p ω).W 0 := by
    simpa [cut,SharedSlab.start] using
      (hw 0).measurable.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl
  have h1 (i : ι) : Measurable[𝓕 t] fun ω => (p ω).V 0 i := by
    simpa [cut,SharedSlab.start] using
      (hv i 0).measurable.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl
  simp only [innovation_read]
  exact (((hw t).measurable.sub h0).sub (Finset.measurable_sum _ fun i _ =>
    measurable_const.mul ((hv i t).measurable.sub (h1 i)))).div_const _ |>.stronglyMeasurable

end IGBlueprint.Lib.N4_1.SharedSlab
