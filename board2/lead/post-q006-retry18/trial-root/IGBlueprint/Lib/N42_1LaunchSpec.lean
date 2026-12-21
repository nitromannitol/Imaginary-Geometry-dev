import IGBlueprint.Lib.N42_1LaunchCarrier
import IGBlueprint.Lib.N42_1FlowAdvance
import IGBlueprint.Lib.N42_1EventExact

/-! Convert the jointly Borel launch carrier to the complete actual
geometric inputs for the literal outward step. Conversely the
fixed-record actual flow law gives the same Borel carrier. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1LaunchSpec
open N42_1OutwardCode N42_1EventRead N42_1RecordAgreement N42_1ChartRead
open N42_1GeomCarrier N42_1LaunchCarrier N42_1SampleGeometry N42_1SegmentGeometry
open N42_1FlowAdvance N42_1FreshBorel

theorem eval_matches {r : RecordCode} {c : Outward} (hr : Matches r c) :
    EqOn (eval r.2.2.2.2.2.2) c.state.chart (closure half) := by
  intro z hz
  rw [eval,dif_pos hz]
  exact hr.2.2.2.2.2.2 ⟨z,hz⟩

theorem turn_matches {k : ℝ} {i : BoundaryTurn} {r : RecordCode} {c : Outward}
    (hr : Matches r c) : turnWord k i r=c.state.turn k i.θ :=
  N42_1EventExact.turn_eq (p:=(r,c.state.h)) hr

/-- Every stage in the exact Borel launch carrier is geometrically
good for the same physical old trace, including finite natural ends. -/
theorem flowGood_of_carrier {k : ℝ} {i : BoundaryTurn} {r : RecordCode} {c : Outward}
    (hr : Matches r c) {a : Stage} (ha : carrier k i (r,a)) :
    FlowGood k c.state i.θ a := by
  obtain ⟨hg,hv,hf⟩ := ha
  obtain ⟨hReg,hLife,hβ,hSimple,hInj,hRec⟩ := good_spec hg
  have hMarks := vertex_of_test hReg.2.1 hInj hv
  have ht := turn_matches (k:=k) (i:=i) hr
  rw [ht] at hReg hβ hMarks
  refine ⟨hReg,hLife,hβ,hSimple,hInj,hRec,hMarks,?_⟩
  intro t htpos htl x he
  obtain ⟨n,hn⟩ := exists_cut_ge htl
  obtain ⟨hStart,hEnd,hClosed,hPole,hS,hR⟩ := finite_piece_of_core hReg.2.1 hInj hRec
    (cut_pos hLife n) (cut_le a n)
  have hq := curve_eq hReg.2.1 n
  rw [←hq] at hStart hClosed hS
  have hF := (freshTest_iff hClosed hS hStart).1 (hf n)
  have hmem : realPt x∈(curve n a).trace := by
    rw [hq,N4_6PrefixGeom.trace_segment_generated hReg.2.1]
    exact ⟨a.η t,⟨t,⟨bot_le,hn⟩,rfl⟩,congrArg pt he⟩
  have hx0 : realPt x≠realPt 0 := by
    intro hz
    have hz' : a.η t=a.η 0 := by
      rw [he,hReg.2.1.1.1]
      exact OnePoint.coe_injective hz
    exact htpos.ne' (hInj htl (show (0:ℝ≥0∞)≤a.life from bot_le) hz')
  have h := hF (realPt x) hmem hx0
  rw [eval_matches hr (hClosed hmem),hr.2.2.2.1] at h
  exact h

/-- Given the genuine old geometry, the actual fixed-word field
sampler lands in the same jointly measurable carrier. -/
theorem ae_carrier {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan} (hperm : b.permits k u)
    {i : BoundaryTurn} (hi : i∈u) {c : Outward} (hc : Geometry k b u c)
    (hlive : c.state.done=false) {r : RecordCode} (hr : Matches r c)
    (hw : (turnWord k i r).ready) :
    ∀ᵐ g∂(turnWord k i r).field k,carrier k i (r,sampleStage (k,turnWord k i r,g)) := by
  have hGood := ae_sample_good hk hw
  have hTurn := turn_matches (k:=k) (i:=i) hr
  obtain ⟨hChart,hProfile,hOrigin,hOrdered,hHeight⟩ := hc.live hlive
  have hGeom := ae_sample_geometry hk hperm hi hProfile hHeight hOrdered (hTurn ▸ hw)
  rw [←hTurn] at hGeom
  filter_upwards [hGood,hGeom] with g hg ha
  let a := sampleStage (k,turnWord k i r,g)
  have hData := ha
  obtain ⟨hReg,hLife,hβ,hSimple,hInj,hRec,hMarks,hF⟩ := hData
  refine ⟨hg,?_,?_⟩
  · intro n s j hj x hx hHit
    have hq := curve_eq hReg.2.1 n
    change realPt x∈(curve n a).trace at hHit
    rw [hq,N4_6PrefixGeom.trace_segment_generated hReg.2.1,Stage.track] at hHit
    obtain ⟨_,⟨t,ht,rfl⟩,he⟩ := hHit
    have he' : a.η t=(x:ℂ) := OnePoint.coe_injective he
    have ht0 : 0<t := by
      refine pos_iff_ne_zero.2 fun h=>hx ?_
      rw [h,hReg.2.1.1.1] at he'
      exact Complex.ofReal_eq_zero.1 he'.symm
    have htl : (t:ℝ≥0∞)≤a.life := (ENNReal.coe_le_coe.2 ht.2).trans (cut_le a n)
    have hm : x∈(turnWord k i r).marks := by
      have hentry : x∈(turnWord k i r).sites s :=
        ⟨((turnWord k i r).atSide s |>.getD j (0,0)).2,by
          change ((turnWord k i r).atSide s).getD j (0,0)∈_
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
          exact List.getElem_mem _⟩
      obtain ⟨ρ,hentry'⟩ := hentry
      exact (N61_1.entry_props hw.1 hentry').1
    rw [←hTurn] at hMarks
    exact hMarks t ht0 htl ⟨x,hm,he'.symm⟩
  · intro n
    obtain ⟨hStart,hEnd,hClosed,hPole,hS,hRec⟩ := finite_piece ha (cut_pos hLife n) (cut_le a n)
    have hFresh := finite_fresh ha hChart (cut_le a n)
    change freshTest (r.2.2.2.2.2.2,curve n a,r.2.2.2.1)
    rw [curve_eq hReg.2.1 n,hr.2.2.2.1]
    apply (freshTest_iff hClosed hS hStart).2
    intro z hz hne
    rw [eval_matches hr (hClosed hz)]
    exact hFresh z hz hne

end IGBlueprint.Lib.N42_1LaunchSpec

#print axioms IGBlueprint.Lib.N42_1LaunchSpec.flowGood_of_carrier
#print axioms IGBlueprint.Lib.N42_1LaunchSpec.ae_carrier
