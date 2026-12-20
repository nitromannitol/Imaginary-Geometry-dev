import IGBlueprint.Lib.N24_4Fourier
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Approximate a measurable phase test by finite Fourier sums.
The error will be uniform in the clock by the fixed phase marginal. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4
open N20_0
local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

theorem phase_L1_dense {ν : Measure (AddCircle fullTurn)} [IsProbabilityMeasure ν] [ν.Regular]
    {f : AddCircle fullTurn → ℂ} (hf : Integrable f ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ Submodule.span ℂ (range (@fourier fullTurn)),
      (∫ x, ‖f x - g x‖ ∂ν) ≤ ε := by
  obtain ⟨h,_,h₁,hc,hi⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let H : C(AddCircle fullTurn,ℂ) := ⟨h,hc⟩
  let V := Submodule.span ℂ (range (@fourier fullTurn))
  have hHV : H ∈ V.topologicalClosure := by
    unfold V
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp
    (show H ∈ closure (V : Set C(AddCircle fullTurn,ℂ)) from hHV) _ (half_pos hε)
  refine ⟨g,hg,?_⟩
  have hg' : Integrable g ν := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace g)
  have hbd : ∀ x, ‖h x - g x‖ ≤ ε / 2 := by
    intro x
    rw [← dist_eq_norm]
    exact (show dist (H x) (g x) ≤ dist H g from ContinuousMap.dist_apply_le_dist x).trans hd.le
  calc
    _ ≤ ∫ x, ‖f x - h x‖ + ε/2 ∂ν := by
      refine integral_mono (hf.sub hg').norm ((hf.sub hi).norm.add (integrable_const _)) ?_
      exact fun x => (norm_sub_le_norm_sub_add_norm_sub (f x) (h x) (g x)).trans
        (add_le_add le_rfl (hbd x))
    _ ≤ ε := by
      rw [integral_add (show Integrable (fun x => ‖f x - h x‖) ν from (hf.sub hi).norm) (integrable_const _)]
      simp only [integral_const,probReal_univ,one_smul]
      linarith

end IGBlueprint.Lib.N24_4
