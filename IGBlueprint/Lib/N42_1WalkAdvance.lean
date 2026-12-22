import IGBlueprint.Lib.N42_1FlowAdvance
import IGBlueprint.Lib.N42_1ConnectorHeights
import IGBlueprint.Lib.N42_1ConnectorOpen
import IGBlueprint.Lib.N42_1RayRecords

/-! The deterministic inactive connector follows the selected entirely
fresh boundary ray. Finite advances keep the domain open and carry
the signed word and chart by the literal real translation. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1WalkAdvance
open N42_1FlowAdvance N42_1LiveChart N42_1RayProfile N42_1MarkOrigin
open N42_1HeightInvariant N42_1RawRecords N42_1FreshJoin N42_1RecordOperations
open N42_1ConnectorOpen N42_1GenericHeights N42_1ConnectorProfile
open N42_1ConnectorHeights N42_1RayRecords

theorem finite_advance {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {u : BoundaryPlan} (hu : u.valid) {c : Outward} (hc : Geometry k b u c)
    {i : BoundaryTurn} (hi : i∈u) (hlive : c.state.done=false)
    (hn : ¬(c.state.turn k i.θ).ready)
    (hfin : min (i.walk c.log (Outward.forward (c.state.turn k i.θ) i.atTie))
      (Outward.lengthToVertex (c.state.turn k i.θ) (Outward.forward (c.state.turn k i.θ) i.atTie))≠⊤) :
    Geometry k b u (c.goAlong k i) ∧ c.state.past.trace⊆(c.goAlong k i).state.past.trace := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  let τ := i.walk c.log s
  let r := (min τ L).toReal
  let y := s.sign*r
  let q := linePiece 0 y
  let d := c.goAlong k i
  have hr : 0≤r := ENNReal.toReal_nonneg
  have hL : ENNReal.ofReal r≤L := (ENNReal.ofReal_toReal hfin).trans_le (min_le_right _ _)
  obtain ⟨hC,hProfile,hOrigin,hw,hHeight⟩ := hc.live hlive
  have hFreshRay := selected_ray_fresh hk hi hHeight hProfile hw hn
  have hdW : d.state.w=w.atNewRoot k y := by
    dsimp [d,Outward.goAlong,Outward.push,w,s,L,τ,r,y]
    rw [if_neg hfin]
  have hdC : d.state.chart=c.state.chart∘translate (y:ℂ) := by
    dsimp [d,Outward.goAlong,Outward.push,w,s,L,τ,r,y]
    rw [if_neg hfin]
  have hdP : d.state.past=c.state.past.join (q.map c.state.chart) := by
    dsimp [d,Outward.goAlong,Outward.push,w,s,L,τ,r,y,q]
    rw [if_neg hfin]
  have hdθ : d.state.last=i.θ := rfl
  have hdLive : d.state.done=false := by
    change decide (min τ L=⊤)=false
    exact decide_eq_false hfin
  have hqTrace : q.trace=realPt '' uIcc 0 y := line_trace y
  have hqClosed : q.trace⊆closure half := by
    rw [hqTrace]
    rintro _ ⟨x,hx,rfl⟩
    exact N1_1.pt_mem_cl (by simp)
  have hqPole : pole∉q.trace := by
    rw [hqTrace]
    rintro ⟨x,hx,he⟩
    exact OnePoint.coe_ne_infty _ he
  have hq0 : q.start=realPt 0 := by
    rw [show q=linePiece 0 y from rfl,←linePiece_eq,N4_3Rep.start_ofRaw]
    exact congrArg realPt (zero_mul y)
  have hqEnd : q.finish=realPt y := by
    rw [show q=linePiece 0 y from rfl,←linePiece_eq,N4_3Rep.finish_ofRaw]
    exact congrArg realPt (one_mul y)
  have hqS : q.Nontrivial→q.Simple := by
    intro hnt
    have hy0 : y≠0 := by
      intro he
      apply (Set.not_nontrivial_iff.2 (Set.subsingleton_singleton (a:=realPt 0))) 
      rw [Curve.Nontrivial,hqTrace,he,uIcc_self,image_singleton] at hnt
      exact hnt
    rw [show q=linePiece 0 y from rfl,←linePiece_eq]
    exact N4_5B.simple_ofRaw (rawLine_injective hy0)
  have hFresh : ∀ z∈q.trace,z≠realPt 0→c.state.chart z∉c.state.past.trace := by
    intro z hz h0
    rw [hqTrace] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact hFreshRay x (connector_interval_ray hr hx (fun he=>h0 (congrArg realPt he)))
  obtain ⟨hStart,hEnd,hTrace,hClosed,hSimple,hRecords⟩ :=
    fresh_join hC hProfile hc.start hc.closed hc.simple hc.records
      hqClosed hq0 hqS (line_records y) hFresh
  rw [←hdP] at hStart hEnd hTrace hClosed hSimple hRecords
  have hTrace' : d.state.past.trace=c.state.past.trace∪(c.state.chart∘realPt) '' uIcc 0 y := by
    rw [hTrace,hqTrace,Set.image_image]
    rfl
  have hSubset : c.state.past.trace⊆d.state.past.trace := by rw [hTrace];exact subset_union_left
  have hTransMaps := N5_2L.translate_half (a:=(y:ℂ)) (by simp)
  have hTransClosed := N5_2L.translate_closure (a:=(y:ℂ)) (by simp)
  have hTransFree : ∀ z∈half,translate (y:ℂ) z∉q.trace := by
    intro z hz h
    rw [hqTrace] at h
    obtain ⟨x,hx,he⟩ := h
    exact N15_6P.realPt_not_half x (he.symm ▸ hTransMaps hz)
  have hTip : translate (y:ℂ) (pt 0)=q.finish := by
    rw [hqEnd]
    change pt (0+(y:ℂ))=pt (y:ℂ)
    rw [zero_add]
  have hPole : translate (y:ℂ) pole=pole := rfl
  have hNewChart : LiveChart d.state.toCursor :=
    compose_live hC hProfile (N5_2.continuous_translate _).continuousOn hTransClosed
      hTransMaps (N5_2L.translate_injective _).injOn hTransFree hTip hPole
      hqClosed hqPole hFresh hdC hTrace hEnd
  have hNewProfile : N42_1RayProfile.Profile d.state.toCursor :=
    connector_profile hProfile s hr hFreshRay hdC hTrace'
  have hNewOrigin : MarkOrigin b d.state.toCursor :=
    connector_origin k i.θ y hOrigin hdW hdC hTrace'
  have hNewWord : d.state.w.ordered := by rw [hdW];exact N5_2.word_ordered _ _ _ _
  have hReads := connector_readings hk hProfile hw hn i.atTie hr hL hdW hdC hTrace'
  have hH := generic_heights_after hk hi hu hHeight hw hNewWord hdθ hSubset hReads
  have hB : {x : ℝ | x+y∈w.marks}.Finite :=
    (N5_3.marks_finite w).preimage (show Function.Injective (fun x : ℝ=>x+y) from fun _ _ h=>add_right_cancel h).injOn
  have hNewHeight := heights_of_generic hk hb hB hNewProfile hNewChart.continuous hNewWord hH
  exact ⟨⟨hStart,hClosed,hSimple,hRecords,fun h=>False.elim (by rw [hdLive] at h;contradiction),
    fun _=>⟨hNewChart,hNewProfile,hNewOrigin,hNewWord,hNewHeight⟩⟩,hSubset⟩

end IGBlueprint.Lib.N42_1WalkAdvance

#print axioms IGBlueprint.Lib.N42_1WalkAdvance.finite_advance
