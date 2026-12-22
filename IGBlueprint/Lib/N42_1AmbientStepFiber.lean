import IGBlueprint.Lib.N42_1TurnBridge
import IGBlueprint.Lib.N42_1RefineObservation
import IGBlueprint.Lib.N42_1AmbientHarmonic
import IGBlueprint.Lib.N42_1SampledDomain
import IGBlueprint.Lib.N42_1ConstantFiber
import IGBlueprint.Lib.N42_1StateInvariant

/-! The full next ambient conditional law in a fixed actual prior
record fiber. The active experiment is exactly its turned replayed
field, the new observation is its actual closed event, and the old
passive components survive on the very same ambient probability law. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1AmbientStepFiber
open N42_1RefineObservation N42_1ConstantFiber N42_1PriorFiber N42_1OutwardCode
open N42_1RecordAgreement N42_1RecordUpdate N42_1Iteration N42_1EventRead N42_1RecordReplay
open N42_1ReplayInvariant N42_1FlowAdvance N42_1AdvanceField N42_1AdvanceFlow
open N42_1ActiveDomain N42_1AmbientFiber N42_1AmbientHarmonic N42_1SampledDomain
open N42_1LaunchSpec N42_1StateInvariant N21_2

variable {P : Measure HField} [IsProbabilityMeasure P]

/-- Both scalar Gaussian law and harmonicity on the actual code's
surviving region, in its standard Borel conditional kernel. -/
def FiberLaw (P : Measure HField) [IsFiniteMeasure P] (F : HField→RecordCode) (g : HField) : Prop :=
  let K := condDistrib id F P
  let M := kernelMean hWin K (F g)
  let A := N4_5K.offTr (F g).2.2.2.1
  (∀ φ : HTest,∃ m : ℝ,(K (F g)).map (fun y=>y φ)=gaussianReal m (greenCov A φ φ).toNNReal) ∧
    IsHarmonicDistOn M A

theorem constant_fiber {r r' : RecordCode} {M : HField} {F : HField→RecordCode}
    (hF : ∀ g,F g=r') (hA : N4_5K.offTr r'.2.2.2.1=N4_5K.offTr r.2.2.2.1)
    (hOld : ∀ φ : HTest,P.map (fun g=>g φ)=gaussianReal (M φ) (greenCov (N4_5K.offTr r.2.2.2.1) φ φ).toNNReal)
    (hH : IsHarmonicDistOn M (N4_5K.offTr r.2.2.2.1)) :
    ∀ᵐ g∂P,FiberLaw P F g := by
  rw [funext hF]
  have hG := constant_mean (P:=P) M r' (fun φ=>⟨_,hOld φ⟩)
  filter_upwards [hG,condDistrib_const_id (P:=P) r'] with g hg hK
  unfold FiberLaw
  dsimp only
  rw [hA,hg,hK]
  exact ⟨fun φ=>⟨M φ,hOld φ⟩,hH⟩

/-- Fixed prior live fiber and actual ready next instruction. -/
theorem flow_fiber {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hu : u.valid) (hperm : b.permits k u) {c : Outward} {r : RecordCode} {i : BoundaryTurn}
    (hState : GoodState k b u (r,c.state.h) c)
    (hReplay : r=replayList k b (N42_1ListCode.decode r.1))
    (he : ¬ended u r) (hidx : u[r.2.1]?=some i) (hw : (turnWord k i r).ready)
    {M : HField} (hOld : ∀ φ : HTest,P.map (fun g=>g φ)=gaussianReal (M φ)
      (greenCov (N4_5K.offTr r.2.2.2.1) φ φ).toNNReal)
    (hH : IsHarmonicDistOn M (N4_5K.offTr r.2.2.2.1))
    (hActive : P.map (fun g=>normalized k b (r,g))=(previous r).2.1.field k) :
    ∀ᵐ g∂P,FiberLaw P (fun g=>refineRecord k b u (r,g)) g := by
  have hr := hState.matched.1
  have hLive : c.state.done=false := by
    have hn : r.2.2.2.2.2.1≠true := fun h=>he (Or.inl h)
    rw [hr.2.2.2.2.2.1] at hn
    exact Bool.eq_false_iff.2 hn
  obtain ⟨hC,hProfile,_,_,_⟩ := hState.geometry.live hLive
  have hShape := hState.shape hLive
  obtain ⟨C,D,hCH,hDH,hDis,hDomain,hf⟩ := active_passive hC hProfile hShape.1
  let f := localCoord c.state.chart
  obtain ⟨α,hα,hAffine⟩ := normalized_shape hShape hC hProfile i.θ
  let T : HField→HField := pullAdd hWin f α
  let w := turnWord k i r
  let test := i.test (decodeLog r.1)
  let Z := N42_1SampleClosed.event k w test
  have hi : i∈u := List.mem_of_getElem? hidx
  have ht : Measurable test := (hu.2.1 i hi).1.comp measurable_prodMk_left
  have hRule := (hu.2.1 i hi).2.2 (decodeLog r.1)
  have hZ : Measurable Z := N42_1SampleClosed.measurable_event k w ht
  obtain ⟨hT,_⟩ := active_measurable hCH hf hα.continuousOn hZ
  have hTmap : P.map T=w.field k := by
    have heq : T=(fun g=>shift g ((i.θ-r.2.2.1)*chi k))∘(fun g=>normalized k b (r,g)) := by
      funext g
      change pullAdd hWin (localCoord c.state.chart) α g=_
      rw [←hAffine g]
      rw [Function.comp_apply]
      unfold normalized
      rw [N21_2.shift_shift_window]
      congr 2
      ring
    have hs : Measurable (fun g : HField=>shift g ((i.θ-r.2.2.1)*chi k)) := N25_2.measurable_add_fld _
    have hn : Measurable (fun g : HField=>normalized k b (r,g)) := (measurable_normalized k b).comp measurable_prodMk_left
    rw [heq,←Measure.map_map hs hn,
      hActive,turned_field_map hk.1 i r]
  have hDold : (N4_5K.offTr r.2.2.2.1:Set ℂ)=points C∪points D := by
    change H\r.2.2.2.1.finiteTrace=_
    rw [hr.2.2.2.1,hDomain]
  have hOld' (φ : HTest) : P.map (fun g=>g φ)=gaussianReal (M φ) (greenCov (points C∪points D) φ φ).toNNReal := by
    rw [←hDold];exact hOld φ
  have hMD : IsHarmonicDistOn M (points D) := by
    obtain ⟨a,ha,hRep⟩ := hH
    have hsub : points D⊆(N4_5K.offTr r.2.2.2.1:Set ℂ) := by rw [hDold];exact subset_union_right
    exact ⟨a,fun z hz=>ha z (hsub hz),fun φ hφ=>hRep φ (hφ.trans hsub)⟩
  have hB : ∀ᵐ g∂P,(∀ φ : HTest,∃ m : ℝ,
        (condDistrib id (fun g=>update k (r,embed i (Z (T g)))) P
          (update k (r,embed i (Z (T g))))).map (fun y=>y φ)=
        gaussianReal m (greenCov (f '' (N4_5K.offTr (N42_1LaunchClosedLaw.curve (Z (T g))) : Set ℂ)∪points D) φ φ).toNNReal) ∧
      IsHarmonicDistOn (kernelMean hWin (condDistrib id (fun g=>update k (r,embed i (Z (T g)))) P)
          (update k (r,embed i (Z (T g)))))
        (f '' (N4_5K.offTr (N42_1LaunchClosedLaw.curve (Z (T g))) : Set ℂ)∪points D) :=
    turn_bridge (P:=P) (b:=b) ⟨hk.1,hk.2.le⟩ (hu.2.1 i hi) hw hReplay hCH hDH hDis hOld' hMD hf hα hTmap
  have hEq : (fun g=>refineRecord k b u (r,g))=fun g=>update k (r,embed i (Z (T g))) := by
    funext g
    rw [refine_flow he hidx hw,show T g=shift (N42_1Replay.replay k b (r.1,g)) (i.θ*chi k) from (hAffine g).symm]
  have hDomain' := sampled_domain hk hperm hi hr hState.geometry hLive hState.log hw hf hDomain hDis
  rw [←hTmap] at hDomain'
  rw [hEq]
  filter_upwards [hB,ae_of_ae_map hT.aemeasurable hDomain'] with g hb hdom
  unfold FiberLaw
  change (∀ φ : HTest,∃ m : ℝ,
        (condDistrib id (fun g=>update k (r,embed i (Z (T g)))) P
          (update k (r,embed i (Z (T g))))).map (fun y=>y φ)=
        gaussianReal m (greenCov (N4_5K.offTr (update k (r,embed i (Z (T g)))).2.2.2.1) φ φ).toNNReal) ∧
      IsHarmonicDistOn (kernelMean hWin (condDistrib id (fun g=>update k (r,embed i (Z (T g)))) P)
          (update k (r,embed i (Z (T g))))) (N4_5K.offTr (update k (r,embed i (Z (T g)))).2.2.2.1)
  rw [hdom]
  exact hb

/-- Full one-step ambient fiber property, with actual ended, inactive,
and ready active instructions. -/
theorem refine_fiber {k : ℝ} (hk : flowing k) {b : Steps} {u : BoundaryPlan}
    (hu : u.valid) (hperm : b.permits k u) {c : Outward} {r : RecordCode}
    (hState : GoodState k b u (r,c.state.h) c)
    (hReplay : r=replayList k b (N42_1ListCode.decode r.1))
    {M : HField} (hOld : ∀ φ : HTest,P.map (fun g=>g φ)=gaussianReal (M φ)
      (greenCov (N4_5K.offTr r.2.2.2.1) φ φ).toNNReal)
    (hH : IsHarmonicDistOn M (N4_5K.offTr r.2.2.2.1))
    (hActive : r.2.2.2.2.2.1=false→P.map (fun g=>normalized k b (r,g))=(previous r).2.1.field k) :
    ∀ᵐ g∂P,FiberLaw P (fun g=>refineRecord k b u (r,g)) g := by
  by_cases he : ended u r
  · exact constant_fiber (refine_ended he) rfl hOld hH
  have hLive : r.2.2.2.2.2.1=false := by
    cases h : r.2.2.2.2.2.1 with
    | false=>rfl
    | true=>exact (he (Or.inl h)).elim
  have hr := hState.matched.1
  have hcLive : c.state.done=false := hr.2.2.2.2.2.1.symm.trans hLive
  obtain ⟨hC,hProfile,_,hWord,_⟩ := hState.geometry.live hcLive
  have hn : r.2.1<u.length := lt_of_not_ge fun h=>he (Or.inr h)
  let i := u[r.2.1]
  have hi : u[r.2.1]?=some i := List.getElem?_eq_getElem hn
  have ho : (turnWord k i r).ordered := by rw [turn_matches (k:=k) (i:=i) hr];exact N42_1Angle.turn_ordered hWord _
  by_cases hw : (turnWord k i r).ready
  · exact flow_fiber hk hu hperm hState hReplay he hi hw hOld hH (hActive hLive)
  · have hD := walk_domain (k:=k) (i:=i) hr hC hProfile hState.log
    have hA : N4_5K.offTr (update k (r,walkEvent k i r)).2.2.2.1=N4_5K.offTr r.2.2.2.1 := by
      apply TopologicalSpace.Opens.ext
      change (N4_5K.offTr (update k (r,walkEvent k i r)).2.2.2.1:Set ℂ)=H\r.2.2.2.1.finiteTrace
      rwa [hr.2.2.2.1]
    exact constant_fiber (refine_walk he hi ho hw) hA hOld hH

end IGBlueprint.Lib.N42_1AmbientStepFiber

#print axioms IGBlueprint.Lib.N42_1AmbientStepFiber.constant_fiber
#print axioms IGBlueprint.Lib.N42_1AmbientStepFiber.flow_fiber
#print axioms IGBlueprint.Lib.N42_1AmbientStepFiber.refine_fiber
