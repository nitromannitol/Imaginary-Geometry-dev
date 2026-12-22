import IGBlueprint.Lib.N25_6CircleSlitCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper N21_3

/-- The inverse reciprocal coordinate is analytic across the physical
receiving real line, because that whole line is separated from the
old compact front. It supplies the inner-obstacle collar in the
reciprocal disk with exact positive physical half-neighborhood. -/
theorem receiver_slit_collar {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {a : ℝ} {x : ℂ} (hx : x.im=a)
    (hxExt : x∈e.exterior s)
    {A : Set ℂ} (hA : ∀ w∈ball (0:ℂ) 1,w∈A↔e.inv s (pt w)∈lowerHemisphere a) :
    let J := fun z=>e.jCoord s (x+z)
    let P := fun w=>chart (e.inv s) w-x
    ∃ r>0,DifferentiableOn ℂ J (ball 0 r)∧InjOn J (ball 0 r)∧
      J 0=e.jCoord s x∧MapsTo J (ball 0 r∩H) (ball 0 1\A)∧
      (∀ z∈ball 0 r,z.im=0→J z∈A)∧
      (∀ z∈ball 0 r∩H,P (J z)=z)∧
      (∀ w∈puncDisc,J (P w)=w)∧
      ContinuousAt P (e.jCoord s x)∧P (e.jCoord s x)=0 := by
  intro J P
  have hExtOpen : IsOpen (e.exterior s) := hf.1.1.2.1.1.preimage OnePoint.continuous_coe
  obtain ⟨r,hr,hrExt⟩:=Metric.eventually_nhds_iff.1
    ((continuous_const.add continuous_id).continuousAt.eventually
      (by simpa using hExtOpen.mem_nhds hxExt : e.exterior s∈𝓝 (x+0)))
  have hExt : ∀ z∈ball (0:ℂ) r,x+z∈e.exterior s:=fun z hz=>hrExt hz
  have hJd : ∀ z∈ball (0:ℂ) r,J z∈puncDisc := fun z hz=>jCoord_mem hf (hExt z hz)
  have hRead : ∀ z∈ball (0:ℂ) r, e.inv s (pt (J z))=pt (x+z) := by
    intro z hz
    rw [chart_spec hf (hJd z hz),chart_jCoord hf (hExt z hz)]
  have hPleft : ∀ z∈ball (0:ℂ) r,P (J z)=z := by
    intro z hz
    change chart (e.inv s) (e.jCoord s (x+z))-x=z
    rw [chart_jCoord hf (hExt z hz)];ring
  have hPx : P (e.jCoord s x)=0 := by
    change chart (e.inv s) (e.jCoord s x)-x=0
    rw [chart_jCoord hf hxExt,sub_self]
  have hPc : ContinuousAt P (e.jCoord s x) :=
    ((isConformalBijection_chart hf).1.continuousOn.continuousAt
      (puncDisc.isOpen.mem_nhds (jCoord_mem hf hxExt))).sub_const x
  refine ⟨r,hr,?_,?_,by simp [J],?_,?_,fun z hz=>hPleft z hz.1,?_,hPc,hPx⟩
  · intro z hz
    exact ((hasDerivAt_jCoord hf (hExt z hz)).differentiableAt.comp z
      ((differentiableAt_const _).add differentiableAt_id)).differentiableWithinAt
  · intro z hz w hw he
    rw [←hPleft z hz,←hPleft w hw,he]
  · intro z hz
    refine ⟨(hJd z hz.1).1,?_⟩
    rw [hA _ (hJd z hz.1).1,hRead z hz.1,pt_mem_lowerHemisphere,add_im,hx]
    exact not_le_of_gt (lt_add_of_pos_right _ hz.2)
  · intro z hz hzr
    rw [hA _ (hJd z hz).1,hRead z hz,pt_mem_lowerHemisphere,add_im,hx,hzr,add_zero]
  · intro w hw
    change e.jCoord s (x+(chart (e.inv s) w-x))=w
    rw [show x+(chart (e.inv s) w-x)=chart (e.inv s) w by ring,jCoord_chart hf hw]

end IGBlueprint.Lib.N25_6
