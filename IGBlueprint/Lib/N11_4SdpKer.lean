import IGBlueprint.Lib.N11_4RdpPrb

/-!
# Node 11.4, the departure of a walk at a boxed end: the kernels

`dep_push`: exterior kernel and log factor, taken from the coordinates of the box to those of the strip. `push_law`: the law; `push_near`:
the closeness.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib

section
variable {Y Y' X X' Z : Type} [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Z]

/-- A weight on an image. -/
theorem weight_map (μ : Measure Y) {f : Y → X} (hf : Measurable f) {g : X → ℝ} (hg : Measurable g) :
    weight (μ.map f) g = (weight μ fun y => g (f y)).map f := by
  have hm : Measurable fun x => ENNReal.ofReal (g x) := hg.ennreal_ofReal
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hf hS]
  unfold weight
  rw [withDensity_apply _ hS, withDensity_apply _ (hf hS), Measure.restrict_map hf hS, lintegral_map hm hf]

/-- The image of a product with a kernel, coordinate by coordinate; `f'` is a left inverse of `f`. -/
theorem prod_push (β : Measure Y) [SFinite β] (K : Kernel Y X) [IsSFiniteKernel K] (K' : Kernel Y' X') [IsSFiniteKernel K'] {f : Y → Y'}
    (hf : Measurable f) {r : X → X'} (hr : Measurable r) (h : ∀ q, K' (f q) = (K q).map r) :
    β.map f ⊗ₘ K' = (β ⊗ₘ K).map (Prod.map f r) := by
  have m := hf.prodMap hr
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply m hS, Measure.compProd_apply hS, Measure.compProd_apply (m hS), lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  refine lintegral_congr fun q => ?_
  rw [h, Measure.map_apply hr (measurable_prodMk_left hS)]
  rfl

/-- A kernel, set to zero off a Borel set. -/
def cutK (E : Kernel Z X) {S : Set Z} (hS : MeasurableSet S) : Kernel Z X :=
  open Classical in Kernel.piecewise hS E 0

theorem cutK_in (E : Kernel Z X) {S : Set Z} (hS : MeasurableSet S) {z : Z} (hz : z ∈ S) : cutK E hS z = E z := by
  classical
  unfold cutK; rw [Kernel.piecewise_apply]; exact ite_eq_left hz
theorem cutK_out (E : Kernel Z X) {S : Set Z} (hS : MeasurableSet S) {z : Z} (hz : z ∉ S) : cutK E hS z = 0 := by
  classical
  unfold cutK; rw [Kernel.piecewise_apply, ite_eq_right hz]; rfl

instance (E : Kernel Z X) [IsFiniteKernel E] {S : Set Z} (hS : MeasurableSet S) : IsFiniteKernel (cutK E hS) := by
  classical
  unfold cutK; infer_instance

end

end IGBlueprint.Lib.N11_4Sdp
