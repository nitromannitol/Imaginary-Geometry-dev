import IGBlueprint.Lib.N42_1Spec
import IGBlueprint.Lib.N42_1MarkOrigin
import IGBlueprint.Lib.N42_1GenericHeights
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N5_2

/-! The actual initial outward cursor has the exact original boundary
heights, marked vertices, and ordered free real rays. Its past is the
single point zero. -/

set_option autoImplicit false
noncomputable section

open Set Topology InteractingSLE
open scoped Classical

namespace IGBlueprint.Lib.N42_1InitialGeometry

open N42_1RayProfile N42_1MarkOrigin

/-- The initialized chart is literally the identity. -/
theorem initial_chart (k : ℝ) (b : Steps) (h : HField) :
    (Outward.initial k b h).state.chart=id := by
  change translate (0:ℂ)=id
  simpa using N7_1L.translate_zero

/-- The entire initialized trace is the original root. -/
theorem initial_trace (k : ℝ) (b : Steps) (h : HField) :
    (Outward.initial k b h).state.past.trace={realPt 0} := by
  change (Curve.ofFun fun _=>realPt 0).trace=_
  rw [N5_2.trace_ofFun continuous_const.continuousOn]
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩;simp
  · intro hz;rw [mem_singleton_iff] at hz;exact ⟨0,unitInterval.zero_mem,hz.symm⟩

/-- All original rays are initially fresh and keep their exact signed
coordinates. -/
theorem initial_profile (k : ℝ) (b : Steps) (h : HField) :
    Profile (Outward.initial k b h).state.toCursor := by
  let c := Outward.initial k b h
  have hc := initial_chart k b h
  have ht := initial_trace k b h
  refine ⟨?_,?_,?_,?_⟩
  · change MapsTo c.state.chart half half;rw [hc];exact mapsTo_id _
  · change c.state.chart (realPt 0)∈c.state.past.trace;rw [hc,ht];simp
  · intro s x hx hfree
    refine ⟨x,hx,by change c.state.chart (realPt x)=_; rw [hc];rfl,?_⟩
    intro z hz hztr
    change realPt z∈c.state.past.trace at hztr
    rw [ht,mem_singleton_iff] at hztr
    have hz0 := N61_1.realPt_injective hztr
    exact False.elim (by simp [hz0,Side.ray] at hz)
  · intro s x x' hx hx' hlt hfree
    change c.state.chart (realPt x')∉c.state.past.trace ∧ _
    rw [hc,ht]
    refine ⟨?_,?_⟩
    · intro hz
      have he := N61_1.realPt_injective (mem_singleton_iff.1 hz)
      simp [he,Side.ray] at hx'
    · simpa [realPt,pt,value] using hlt

/-- Every initially visible nonzero word vertex is an original change. -/
theorem initial_origin (k : ℝ) (b : Steps) (h : HField) :
    MarkOrigin b (Outward.initial k b h).state.toCursor := by
  intro x hx hfree
  change x∈(b.word k 0 0).marks at hx
  have hx0 : x≠0 := by
    intro hz
    apply hfree
    change (Outward.initial k b h).state.chart (realPt x)∈(Outward.initial k b h).state.past.trace
    rw [initial_chart,initial_trace,hz];simp
  have he := N42_1PhysicalMarks.word_mark_physical hx
  rw [zero_add,mem_insert_iff] at he
  exact ⟨x,he.resolve_left hx0,by change (Outward.initial k b h).state.chart (realPt x)=_;rw [initial_chart];rfl⟩

/-- The complete frozen initial boundary height assertion. No old bank
exists at a nonzero real ray point. -/
theorem initial_heights {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    (u : BoundaryPlan) (h : HField) : N42_1Spec.heights (Outward.initial k b h) k b u := by
  let c := Outward.initial k b h
  have hc := initial_chart k b h
  have ht := initial_trace k b h
  refine ⟨?_,?_⟩
  · intro x hx y hy hxy hfree
    change c.state.chart (realPt x)=realPt y at hxy
    rw [hc] at hxy
    have hxy' : x=y := N61_1.realPt_injective hxy
    have hy0 : y≠0 := fun he=>hfree (by rw [ht,he];simp)
    change (b.word k 0 0).heights k x - 0*chi k=b.value y
    rw [hxy',zero_mul,sub_zero,N42_1WordField.word_heights]
    simpa using Exist.forceBoundaryData_flowLine_seed hk.1 hb 0 0 hy0 (by simpa using hy)
  · intro i hi s x hs hx hPast
    change c.state.chart (realPt x)∈c.state.past.trace at hPast
    rw [hc,ht,mem_singleton_iff] at hPast
    have hx0 := N61_1.realPt_injective hPast
    simp [hx0,Side.ray] at hs

end IGBlueprint.Lib.N42_1InitialGeometry

#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_chart
#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_trace
#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_profile
#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_origin
#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_heights
