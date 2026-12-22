import IGBlueprint.Lib.N25_6FiniteAimedPhase
import IGBlueprint.Lib.N25_6AimedEndpointExtension

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- Changing from the pole chart to the finite receiving coordinate
preserves the reflected launch, its real-circle bank, and its exact
normalized leading value. -/
theorem finite_launch_extension {g G : ℂ→ℂ} {R : ℝ} (hR : 0<R)
    (hG : DifferentiableOn ℂ G (ball 0 R))
    (hGe : EqOn G g (ball 0 R∩H))
    (hGr : ∀ w∈ball 0 R,w.im=0→‖G w‖=1) :
    ∃ r>0,∃ J : ℂ→ℂ,DifferentiableOn ℂ J (ball 0 r)∧
      EqOn J (g∘poleReceive) (ball 0 r∩H)∧
      (∀ w∈ball 0 r,w.im=0→‖J w‖=1)∧J 0=G 0 := by
  have hpC : ContinuousAt poleReceive (0:ℂ) :=
    continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  obtain ⟨d,hd,hB⟩ := Metric.eventually_nhds_iff.1
    (hpC.tendsto.eventually (show ball (0:ℂ) R∈𝓝 (poleReceive 0) by
      simpa [poleReceive] using ball_mem_nhds (0:ℂ) hR))
  let r:=min d (1/2)
  have hr : 0<r:=lt_min hd (by norm_num)
  have hSub : MapsTo poleReceive (ball 0 r) (ball 0 R) :=
    fun v hv=>hB (ball_subset_ball (min_le_left _ _) hv)
  have hNon (v:ℂ) (hv:v∈ball 0 r) : 1-v≠0 := by
    intro h
    have he : v=1 := (sub_eq_zero.1 h).symm
    rw [he,mem_ball_zero_iff,norm_one] at hv
    exact (not_lt_of_ge (show r≤1 from (min_le_right _ _).trans (by norm_num))) hv
  have hD : DifferentiableOn ℂ poleReceive (ball 0 r) :=
    differentiableOn_id.div ((differentiableOn_const _).sub differentiableOn_id) hNon
  refine ⟨r,hr,G∘poleReceive,hG.comp hD hSub,?_,?_,by simp [poleReceive]⟩
  · intro v hv
    exact hGe ⟨hSub hv.1,poleReceive_mem_H hv.2⟩
  · intro v hv hvi
    apply hGr _ (hSub hv)
    unfold poleReceive
    rw [Complex.div_im]
    simp [hvi,Complex.sub_im]

end IGBlueprint.Lib.N25_6
