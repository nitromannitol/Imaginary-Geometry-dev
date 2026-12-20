import IGBlueprint.Lib.N5_2WeightRead
import InteractingSLE.Spec.Sec4.ZeroMarksAvoid

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Finset
open scoped Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData

/-- Genuine one-sided heights are preserved by a continuous, strictly
increasing real chart, even if the original equality omitted finitely
many candidate positions. -/
theorem one_sided_chart_heights {b d : Steps} (hb : b.valid)
    {U S : Set ℝ} (hU : IsOpen U) (hS : S.Finite) {f : ℝ → ℝ}
    (hc : ContinuousOn f U) (hm : StrictMonoOn f U) {height : ℝ}
    (he : ∀ y∈U,y∉S → d.value y=b.value (f y)+height) {x : ℝ} (hx : x∈U) :
    leftLim d.value x=leftLim b.value (f x)+height ∧
      rightLim d.value x=rightLim b.value (f x)+height := by
  obtain ⟨δ,hδ,hbδ⟩ := Supp7.exists_pos_eq_lims hb (f x)
  have hN : ∀ᶠ y in 𝓝 x,y∈U ∧ dist (f y) (f x)<δ := by
    filter_upwards [hU.mem_nhds hx,(hc.continuousAt (hU.mem_nhds hx)).tendsto (Metric.ball_mem_nhds _ hδ)] with y hUy hy
    exact ⟨hUy,hy⟩
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.1 hN
  refine ⟨Sec4.leftLim_eq_of_forall_notMem hS.toFinset (show x-ε<x by linarith) ?_,
    Sec4.rightLim_eq_of_forall_notMem hS.toFinset (show x<x+ε by linarith) ?_⟩
  · intro y hy hyS
    have hyN := hε' (show dist y x<ε by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hy.1,hy.2])
    have hyf := hm hyN.1 hx hy.2
    have hεb : f x-f y<δ := by
      have h := hyN.2
      rw [Real.dist_eq,abs_of_neg (sub_neg.2 hyf)] at h
      linarith
    have hb' := (hbδ (f x-f y) (sub_pos.2 hyf) hεb).2.2.2
    rw [sub_sub_cancel] at hb'
    rw [he y hyN.1 (fun h=>hyS (hS.mem_toFinset.2 h)),hb']
  · intro y hy hyS
    have hyN := hε' (show dist y x<ε by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hy.1,hy.2])
    have hyf := hm hx hyN.1 hy.1
    have hεb : f y-f x<δ := by
      have h := hyN.2
      rw [Real.dist_eq,abs_of_pos (sub_pos.2 hyf)] at h
      exact h
    have hb' := (hbδ (f y-f x) (sub_pos.2 hyf) hεb).2.2.1
    rw [add_sub_cancel] at hb'
    rw [he y hyN.1 (fun h=>hyS (hS.mem_toFinset.2 h)),hb']

/-- For piecewise-constant data the finite candidate condition is redundant
once the two actual one-sided limits differ. -/
theorem mem_jumpSet_iff_lims_ne {b : Steps} (hb : b.valid) (y : ℝ) :
    y∈jumpSet b.value b.changes ↔ leftLim b.value y≠rightLim b.value y := by
  unfold jumpSet
  rw [Finset.mem_filter]
  refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩
  by_contra hJ
  have hL : leftLim b.value y=b.value y := by
    unfold leftLim
    have he : b.value =ᶠ[𝓝[<] y] fun _=>b.value y := nhdsWithin_le_nhds (hb y hJ)
    exact Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' he.symm)
  have hR : rightLim b.value y=b.value y := by
    unfold rightLim
    have he : b.value =ᶠ[𝓝[>] y] fun _=>b.value y := nhdsWithin_le_nhds (hb y hJ)
    exact Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' he.symm)
  exact h (hL.trans hR.symm)

end IGBlueprint.Lib.N5_2
