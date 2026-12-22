import IGBlueprint.Lib.N42_1PriorFiber
import IGBlueprint.Lib.N42_1RefinedDomain
import IGBlueprint.Lib.N42_1StepGeometry
import IGBlueprint.Lib.N42_1EventExact

/-! No new random observation is made when the state is already ended
or the current instruction is a deterministic real connector. The old
conditional field kernel therefore retains its full Gaussian law. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ConstantFiber
open N21_2 N2_2Integrand N42_1RecordUpdate N42_1OutwardCode N42_1RecordAgreement
open N42_1StepGeometry N42_1ExecuteExact N42_1RefinedDomain N42_1LiveChart
open N42_1EventRead N42_1EventExact N42_1FreshJoin N42_1RecordOperations

/-- The conditional field kernel at a constant record is exactly the
original probability law of that fiber. -/
theorem condDistrib_const_id {R : Type} [MeasurableSpace R]
    {P : Measure HField} [IsProbabilityMeasure P] (r : R) :
    ∀ᵐ g∂P,condDistrib id (fun _ : HField=>r) P r=P := by
  let K : Kernel R HField := Kernel.const R P
  have hK : Given P (fun _ : HField=>r) id K := by
    refine ⟨measurable_const.aemeasurable,measurable_id.aemeasurable,K.measurable.aemeasurable,
      ae_of_all _ fun _=>inferInstance,?_⟩
    intro A B hA hB
    by_cases hr : r∈A <;> simp [K,hr,lintegral_const]
  have he := given_kernel_unique (given_condDistrib (P:=P) (H:=fun _ : HField=>r) (F:=id)
    measurable_const.aemeasurable measurable_id.aemeasurable) hK
  simpa only [K,Kernel.const_apply] using he

/-- For a Gaussian field probability the canonical mean of a constant
observation is precisely the prior mean. -/
theorem constant_mean {R : Type} [MeasurableSpace R]
    {P : Measure HField} [IsProbabilityMeasure P] (M : HField) (r : R)
    (h : ∀ φ : HTest,∃ v : ℝ≥0,P.map (fun y=>y φ)=gaussianReal (M φ) v) :
    ∀ᵐ g∂P,kernelMean hWin (condDistrib id (fun _ : HField=>r) P) r=M := by
  filter_upwards [condDistrib_const_id (P:=P) r] with g hg
  apply N25_2.fld_ext
  intro φ
  let K := condDistrib id (fun _ : HField=>r) P
  have hAll (ψ : HTest) : ∃ v : ℝ≥0,(K r).map (fun y=>y ψ)=gaussianReal (M ψ) v := by rw [hg];exact h ψ
  obtain ⟨v,hφ⟩ := hAll φ
  obtain ⟨c,hc⟩ := exists_comb_tendsto_all φ
  exact kernelMean_test (fun j=>by obtain ⟨v,hj⟩:=hAll (comb hWin j);exact ⟨_,v,hj⟩)
    φ hφ c hc (fun n=>by obtain ⟨v,hn⟩:=hAll (comb hWin (c n)-φ);exact ⟨_,v,hn⟩)

/-- The new trace only adds real points and possibly infinity. The event is kept abstract so
that its code is never unfolded here. -/
private theorem domain_of_event {k : ℝ} {c : Outward} {r : RecordCode} {e : EventCode} {s : Side}
    {t : ℝ≥0∞} (hr : Matches r c) (hC : LiveChart c.state.toCursor)
    (hProfile : N42_1RayProfile.Profile c.state.toCursor)
    (hDur : duration (r,e)=t) (hKind : e.2.1.1=false) (hS : side e=s)
    (hFull : t=⊤ → (alongRay s).trace⊆closure half ∧
      c.state.past.finish=((alongRay s).map c.state.chart).start)
    (hFin : t≠⊤ → (linePiece 0 (s.sign*t.toReal)).trace⊆closure half ∧
      c.state.past.finish=((linePiece 0 (s.sign*t.toReal)).map c.state.chart).start) :
    (N4_5K.offTr (update k (r,e)).2.2.2.1 : Set ℂ)=H\c.state.past.finiteTrace := by
  have hY : distance (r,e)=s.sign*t.toReal := by simp only [distance,hS,hDur]
  obtain ⟨q,hq⟩ : ∃ q,piece (r,e)=q := ⟨_,rfl⟩
  have hQ : q.trace⊆closure half ∧ c.state.past.finish=(q.map c.state.chart).start ∧ Disjoint q.trace half := by
    by_cases he : t=⊤
    · have hqe : q=alongRay s := by
        rw [← hq]
        simp only [piece,hKind,hDur,if_pos he,hS,Bool.false_eq_true,if_false]
      rw [hqe]
      refine ⟨(hFull he).1,(hFull he).2,Set.disjoint_left.2 ?_⟩
      intro z hz hzh
      rcases N42_1RayRecords.ray_trace_cases s hz with h|h|⟨x,hx,h⟩
      · exact N15_6P.realPt_not_half 0 (h ▸ hzh)
      · rw [h] at hzh
        obtain ⟨x,hx,he⟩ := hzh
        exact OnePoint.coe_ne_infty _ he
      · exact N15_6P.realPt_not_half x (h ▸ hzh)
    · have hqe : q=linePiece 0 (s.sign*t.toReal) := by
        rw [← hq]
        simp only [piece,hKind,hDur,if_neg he,hY,Bool.false_eq_true,if_false]
        exact linePiece_eq _
      rw [hqe]
      refine ⟨(hFin he).1,(hFin he).2,Set.disjoint_left.2 ?_⟩
      intro z hz hzh
      rw [N42_1RawRecords.line_trace] at hz
      obtain ⟨x,_,rfl⟩ := hz
      exact N15_6P.realPt_not_half x hzh
  have hU : ∀ p : Input,(update k p).2.2.2.1=(update 0 p).2.2.2.1 := fun _ => by simp only [update]
  have hNew : (update k (r,e)).2.2.2.1.trace=c.state.past.trace∪c.state.chart '' q.trace := by
    rw [hU,joined_eq hr hC.continuous hq hQ.1 hQ.2.1,
      N42_1JoinGeometry.trace_join hQ.2.1,N19_2.trace_map_eq hQ.1 hC.continuous]
  exact unchanged_domain hC hProfile hQ.1 hQ.2.2 hNew

/-- The connector code's physical complement is unchanged. Its full
or finite local piece consists entirely of real points (and possibly
infinity), so the old profile excludes all new interior points. -/
theorem walk_domain {k : ℝ} {c : Outward} {r : RecordCode} {i : BoundaryTurn}
    (hr : Matches r c) (hC : LiveChart c.state.toCursor) (hProfile : N42_1RayProfile.Profile c.state.toCursor)
    (hl : ∀ e∈c.log,continuousEvent e) :
    (N4_5K.offTr (update k (r,walkEvent k i r)).2.2.2.1 : Set ℂ)=H\c.state.past.finiteTrace := by
  let w := c.state.turn k i.θ
  let s := Outward.forward w i.atTie
  let L := Outward.lengthToVertex w s
  let τ := i.walk c.log s
  have hE : walkEvent k i r=encodeEvent ⟨i.θ,none,some s,min τ L,decide (L≤τ),decide (τ≤L)⟩ :=
    walkEvent_eq (p:=(r,c.state.h)) hr hl
  have hRead := walkReads (k:=k) (i:=i) hC
  refine domain_of_event (s:=s) (t:=min τ L) hr hC hProfile ?_ ?_ ?_
    (fun he => hRead.1 he) (fun he => hRead.2 he)
  · rw [hE];rfl
  · rw [hE];rfl
  · rw [hE];cases s <;> rfl

end IGBlueprint.Lib.N42_1ConstantFiber

#print axioms IGBlueprint.Lib.N42_1ConstantFiber.condDistrib_const_id
#print axioms IGBlueprint.Lib.N42_1ConstantFiber.constant_mean
#print axioms IGBlueprint.Lib.N42_1ConstantFiber.walk_domain
